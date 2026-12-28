theory Opdr_CheckerCover
  imports Opdr_DporRec
begin

text \<open>
  The checker restores every enabled process outside the sleep set before
  it follows wakeup roots. A race inserted into a child that has not been
  explored yet therefore cannot drop a continuation. After this restoration
  the search follows the same processes as sleep-set search, for any
  wakeup tree, and covers every Mazurkiewicz class whose maximal run
  fits in the fuel.
\<close>

text \<open>
  Обзор файла. Покрывающий поиск проверщика перед обходом корней
  восстанавливает каждый разрешённый процесс вне множества сна.
  Подготовка \<open>cover_ready\<close> всегда сеет такие процессы, даже если дерево
  уже частично заполнено. Поэтому гонка, вставленная в ещё не
  исследованного ребёнка, не может отбросить продолжение. После этого
  восстановления поиск \<open>cover_explore\<close> для любого дерева пробуждения
  идёт по тем же процессам, что и поиск со множествами сна, и покрывает
  классы Мазуркевича, чей максимальный прогон укладывается в топливо.
\<close>

text \<open>
  Подготовка дерева проверщика: сначала удаляются корни спящих процессов,
  затем в дерево сеются все процессы из \<open>wake_seed_list\<close>. В отличие от
  \<open>wake_ready\<close>, посев выполняется всегда, а не только для открытого
  дерева. Так проверщик возвращает в дерево каждый разрешённый процесс вне
  сна, даже если ранее вставленное обращение оставило частичного ребёнка.
\<close>
definition cover_ready :: "program \<Rightarrow> state \<Rightarrow> pid set \<Rightarrow> wtree \<Rightarrow> wtree" where
  "cover_ready P s Sleep W =
     wt_seed (wake_seed_list P s Sleep) (wt_remove_sleeping Sleep W)"

text \<open>
  Каждый разрешённый процесс вне сна становится корнем дерева
  \<open>cover_ready\<close>, независимо от формы исходного дерева. Это условие
  полноты корней, на котором держится совпадение с поиском со
  множествами сна.
\<close>
lemma cover_ready_root:
  assumes en: "enabled P p s" and awake: "p \<notin> Sleep"
  shows "p \<in> wt_roots (cover_ready P s Sleep W)"
proof -
  have "p \<in> set (wake_seed_list P s Sleep)"
    using en awake wake_seed_list_set by simp
  then show ?thesis by (simp add: cover_ready_def wt_seed_root)
qed

text \<open>
  Покрывающий поиск проверщика с топливом. Функция \<open>cover_explore\<close> устроена
  как \<open>dpor_explore\<close>: она находит гонки, вставляет обращения в дерево,
  рекурсивно исследует ребёнка и передаёт гонки предкам. Отличие в
  подготовке дерева: вместо \<open>wake_ready\<close> вызывается \<open>cover_ready\<close>,
  который всегда восстанавливает бодрствующие разрешённые процессы.
  Результат — пара из множества трасс и списка гонок.
\<close>
fun cover_explore ::
  "nat \<Rightarrow> program \<Rightarrow> state \<Rightarrow> pid set \<Rightarrow> wtree \<Rightarrow> vc_event list \<Rightarrow> clock_state \<Rightarrow>
    pid list set \<times> (nat \<times> pid list) list"
and cover_loop ::
  "nat \<Rightarrow> nat \<Rightarrow> program \<Rightarrow> state \<Rightarrow> pid set \<Rightarrow> wtree \<Rightarrow> vc_event list \<Rightarrow>
    clock_state \<Rightarrow> pid set \<Rightarrow> pid list set \<times> (nat \<times> pid list) list"
where
  "cover_explore 0 P s Sleep W es C =
     (if terminal P s then ({[]}, []) else ({}, []))"
| "cover_explore (Suc fuel) P s Sleep W es C =
     (if terminal P s then ({[]}, [])
      else cover_loop (n_procs P) fuel P s Sleep (cover_ready P s Sleep W) es C {})"
| "cover_loop 0 fuel P s Sleep W es C Done = ({}, [])"
| "cover_loop (Suc n) fuel P s Sleep W es C Done =
     (case dpor_next P s Sleep W Done of
        None \<Rightarrow> ({}, [])
      | Some p \<Rightarrow>
          (let a = the (next_op P p s);
               found = race_items es p a;
               W1 = insert_races_at (length es) found W;
               child = extend_event p a es C;
               rec = cover_explore fuel P
                       (exec_op p a s)
                       (sleep_update P s a Sleep)
                       (wt_child W1 p)
                       (fst child) (snd child);
               W2 = insert_races_at (length es) (snd rec) W1;
               rest = cover_loop n fuel P s (insert p Sleep) W2 es C (insert p Done)
           in ((#) p ` fst rec \<union> fst rest,
               found @ ancestor_races (length es) (snd rec) @ snd rest)))"

text \<open>
  Покрывающий поиск из начального состояния: первая компонента
  \<open>cover_explore\<close> с пустым сном, пустым деревом, пустым списком событий
  и нулевыми часами.
\<close>
definition cover_search :: "nat \<Rightarrow> program \<Rightarrow> state \<Rightarrow> pid list set" where
  "cover_search fuel P s =
     fst (cover_explore fuel P s {} wt_empty [] clock0)"

text \<open>
  В терминальном состоянии покрывающий поиск возвращает множество из
  одной пустой трассы. База согласована с поиском со множествами сна.
\<close>
lemma cover_explore_terminal:
  assumes fin: "terminal P s"
  shows "fst (cover_explore fuel P s Sleep W es C) = {[]}"
proof (cases fuel)
  case 0
  then show ?thesis using fin by simp
next
  case (Suc fuel')
  then show ?thesis using fin by simp
qed

text \<open>
  Если все разрешённые процессы вне сна являются корнями и
  \<open>dpor_next\<close> не находит кандидата, то процесс с допустимым номером
  не может быть одновременно разрешён, бодрствовать и ещё не входить
  в \<open>Done\<close>. Иначе он попал бы в список кандидатов.
\<close>
lemma cover_next_none:
  assumes ready: "\<forall>p. enabled P p s \<and> p \<notin> Sleep \<longrightarrow> p \<in> wt_roots W"
    and none: "dpor_next P s Sleep W Done = None"
    and bound: "p < n_procs P"
  shows "\<not> (enabled P p s \<and> p \<notin> Sleep \<and> p \<notin> Done)"
proof
  assume cand: "enabled P p s \<and> p \<notin> Sleep \<and> p \<notin> Done"
  then have en: "enabled P p s" and awake: "p \<notin> Sleep" and nd: "p \<notin> Done"
    by simp_all
  have root: "p \<in> wt_roots W" using ready en awake by simp
  have mem: "p \<in> set [q\<leftarrow>proc_order P.
      q \<notin> Done \<and> enabled P q s \<and> q \<notin> Sleep \<and> q \<in> wt_roots W]"
  proof -
    have "p \<in> set (proc_order P)" using bound by (simp add: proc_order_def)
    then show ?thesis using nd en awake root by simp
  qed
  have nonempty: "[q\<leftarrow>proc_order P.
      q \<notin> Done \<and> enabled P q s \<and> q \<notin> Sleep \<and> q \<in> wt_roots W] \<noteq> []"
  proof
    assume empty: "[q\<leftarrow>proc_order P.
        q \<notin> Done \<and> enabled P q s \<and> q \<notin> Sleep \<and> q \<in> wt_roots W] = []"
    have "p \<in> set [q\<leftarrow>proc_order P.
        q \<notin> Done \<and> enabled P q s \<and> q \<notin> Sleep \<and> q \<in> wt_roots W]"
      by (rule mem)
    then show False using empty by simp
  qed
  then obtain r rs where
    "[q\<leftarrow>proc_order P.
        q \<notin> Done \<and> enabled P q s \<and> q \<notin> Sleep \<and> q \<in> wt_roots W] = r # rs"
    by (cases "[q\<leftarrow>proc_order P.
        q \<notin> Done \<and> enabled P q s \<and> q \<notin> Sleep \<and> q \<in> wt_roots W]") auto
  then have "dpor_next P s Sleep W Done = Some r"
    by (simp add: dpor_next_def)
  then show False using none by simp
qed

text \<open>
  Если \<open>dpor_next\<close> не находит кандидата, а корни полны, то среди ещё
  не обработанных процессов нет разрешённого бодрствующего. Тогда и
  поиск со множествами сна по оставшемуся списку ничего не найдёт.
\<close>
lemma cover_no_candidates:
  assumes ready: "\<forall>p. enabled P p s \<and> p \<notin> Sleep \<longrightarrow> p \<in> wt_roots W"
    and none: "dpor_next P s Sleep W Done = None"
    and sub: "Done \<subseteq> {..<n_procs P}"
  shows "\<forall>p\<in>set [q\<leftarrow>proc_order P. q \<notin> Done]. \<not> (enabled P p s \<and> p \<notin> Sleep)"
proof (rule ballI)
  fix p
  assume "p \<in> set [q\<leftarrow>proc_order P. q \<notin> Done]"
  then have bound: "p < n_procs P" and nd: "p \<notin> Done"
    by (auto simp: proc_order_def)
  have "\<not> (enabled P p s \<and> p \<notin> Sleep \<and> p \<notin> Done)"
    by (rule cover_next_none[OF ready none bound])
  then show "\<not> (enabled P p s \<and> p \<notin> Sleep)" using nd by simp
qed

text \<open>
  Если корни полны и \<open>dpor_next\<close> выбирает процесс \<open>p\<close>, то список ещё
  не обработанных процессов разбивается как префикс, затем \<open>p\<close>, затем
  суффикс, причём ни один процесс префикса не является одновременно
  разрешённым и бодрствующим. Поиск со множествами сна пропускает такой
  префикс, поэтому оба поиска берут один и тот же следующий процесс.
\<close>
lemma cover_next_split:
  assumes ready: "\<forall>p. enabled P p s \<and> p \<notin> Sleep \<longrightarrow> p \<in> wt_roots W"
    and nxt: "dpor_next P s Sleep W Done = Some p"
  shows "\<exists>pref suff.
      [q\<leftarrow>proc_order P. q \<notin> Done] = pref @ p # suff \<and>
      (\<forall>q\<in>set pref. \<not> (enabled P q s \<and> q \<notin> Sleep))"
proof -
  let ?rest = "[q\<leftarrow>proc_order P. q \<notin> Done]"
  let ?Q = "\<lambda>q. enabled P q s \<and> q \<notin> Sleep \<and> q \<in> wt_roots W"
  let ?cands = "[q\<leftarrow>proc_order P.
      q \<notin> Done \<and> enabled P q s \<and> q \<notin> Sleep \<and> q \<in> wt_roots W]"
  have cands_eq: "?cands = filter ?Q ?rest" by simp
  have nonempty: "?cands \<noteq> []"
  proof
    assume "?cands = []"
    then have "dpor_next P s Sleep W Done = None" by (simp add: dpor_next_def)
    then show False using nxt by simp
  qed
  have hd: "hd ?cands = p"
  proof -
    obtain r rs where cands: "?cands = r # rs"
    proof (cases ?cands)
      case Nil
      then show ?thesis using nonempty by simp
    next
      case (Cons r rs)
      then show ?thesis by (rule that)
    qed
    have "dpor_next P s Sleep W Done = Some r"
      using cands by (simp add: dpor_next_def)
    then have "r = p" using nxt by simp
    then show ?thesis using cands by simp
  qed
  have p_cands: "p \<in> set ?cands"
  proof -
    have "hd ?cands \<in> set ?cands"
    proof (cases ?cands)
      case Nil
      then show ?thesis using nonempty by simp
    next
      case Cons
      then show ?thesis by simp
    qed
    then show ?thesis using hd by simp
  qed
  have p_rest: "p \<in> set ?rest"
  proof -
    have filt: "p \<in> set (filter ?Q ?rest)"
      unfolding cands_eq[symmetric]
      by (rule p_cands)
    have sub: "set (filter ?Q ?rest) \<subseteq> set ?rest"
    proof (rule subsetI)
      fix x
      assume "x \<in> set (filter ?Q ?rest)"
      then show "x \<in> set ?rest" by (induct ?rest) auto
    qed
    show ?thesis by (rule subsetD[OF sub filt])
  qed
  obtain pref suff where split0: "?rest = pref @ p # suff" and no_p: "p \<notin> set pref"
  proof -
    have ex: "\<exists>pref suff. ?rest = pref @ p # suff \<and> p \<notin> set pref"
      by (rule split_list_first[OF p_rest])
    show ?thesis
    proof (rule exE[OF ex])
      fix pref0
      assume "\<exists>suff. ?rest = pref0 @ p # suff \<and> p \<notin> set pref0"
      then show ?thesis
      proof (rule exE)
        fix suff0
        assume both: "?rest = pref0 @ p # suff0 \<and> p \<notin> set pref0"
        have "?rest = pref0 @ p # suff0" using both by simp
        moreover have "p \<notin> set pref0" using both by simp
        ultimately show ?thesis by (rule that)
      qed
    qed
  qed
  have skip: "\<forall>q\<in>set pref. \<not> (enabled P q s \<and> q \<notin> Sleep)"
  proof (rule ballI)
    fix q
    assume qpref: "q \<in> set pref"
    show "\<not> (enabled P q s \<and> q \<notin> Sleep)"
    proof
      assume ea: "enabled P q s \<and> q \<notin> Sleep"
      have en: "enabled P q s" and awake: "q \<notin> Sleep" using ea by simp_all
      have root: "q \<in> wt_roots W" using ready en awake by simp
      have filt_ne: "filter ?Q ?rest \<noteq> []"
        unfolding cands_eq[symmetric]
        by (rule nonempty)
      have filt_hd: "hd (filter ?Q ?rest) = p"
        unfolding cands_eq[symmetric]
        by (rule hd)
      have "\<not> ?Q q"
        by (rule filter_prefix_not_hd[OF split0 no_p filt_ne filt_hd qpref])
      then show False using en awake root by simp
    qed
  qed
  show ?thesis
  proof (rule exI[where x = pref])
    show "\<exists>suff.
        [q\<leftarrow>proc_order P. q \<notin> Done] = pref @ p # suff \<and>
        (\<forall>q\<in>set pref. \<not> (enabled P q s \<and> q \<notin> Sleep))"
    proof (rule exI[where x = suff])
      show "[q\<leftarrow>proc_order P. q \<notin> Done] = pref @ p # suff \<and>
          (\<forall>q\<in>set pref. \<not> (enabled P q s \<and> q \<notin> Sleep))"
        using split0 skip by simp
    qed
  qed
qed

text \<open>
  После подготовки \<open>cover_ready\<close> каждый разрешённый процесс вне сна
  является корнем. Это инвариант, который цикл сохраняет при вставке
  гонок и при расширении множества сна.
\<close>
lemma cover_ready_roots:
  "\<forall>p. enabled P p s \<and> p \<notin> Sleep \<longrightarrow> p \<in> wt_roots (cover_ready P s Sleep W)"
proof (intro allI impI)
  fix p
  assume "enabled P p s \<and> p \<notin> Sleep"
  then have en: "enabled P p s" and awake: "p \<notin> Sleep" by simp_all
  show "p \<in> wt_roots (cover_ready P s Sleep W)"
    by (rule cover_ready_root[OF en awake])
qed

text \<open>
  Полнота корней сохраняется при добавлении процесса в множество сна:
  условие для оставшихся бодрствующих процессов следует из прежнего
  условия.
\<close>
lemma cover_roots_sleep:
  assumes ready: "\<forall>p. enabled P p s \<and> p \<notin> Sleep \<longrightarrow> p \<in> wt_roots W"
  shows "\<forall>p. enabled P p s \<and> p \<notin> insert q Sleep \<longrightarrow> p \<in> wt_roots W"
proof (intro allI impI)
  fix p
  assume "enabled P p s \<and> p \<notin> insert q Sleep"
  then have "enabled P p s \<and> p \<notin> Sleep" by simp
  then show "p \<in> wt_roots W" using ready by simp
qed

text \<open>
  Вставка гонок сохраняет полноту корней: множество корней при вставке
  только расширяется.
\<close>
lemma cover_roots_insert:
  assumes ready: "\<forall>p. enabled P p s \<and> p \<notin> Sleep \<longrightarrow> p \<in> wt_roots W"
  shows "\<forall>p. enabled P p s \<and> p \<notin> Sleep \<longrightarrow>
      p \<in> wt_roots (insert_races_at d rs W)"
proof (intro allI impI)
  fix p
  assume ea: "enabled P p s \<and> p \<notin> Sleep"
  have root: "p \<in> wt_roots W" using ready ea by simp
  have "wt_roots W \<subseteq> wt_roots (insert_races_at d rs W)"
    by (rule insert_races_at_mono_roots)
  then show "p \<in> wt_roots (insert_races_at d rs W)" using root by blast
qed

text \<open>
  Развёртка шага цикла \<open>cover_loop\<close>, когда \<open>dpor_next\<close> выбирает процесс
  \<open>p\<close>. Лемма нужна, чтобы в доказательствах явно работать с найденными
  гонками, обновлённым деревом и рекурсивным вызовом.
\<close>
lemma cover_loop_some:
  assumes nxt: "dpor_next P s Sleep W Done = Some p"
  shows "cover_loop (Suc n) fuel P s Sleep W es C Done =
    (let a = the (next_op P p s);
         found = race_items es p a;
         W1 = insert_races_at (length es) found W;
         child = extend_event p a es C;
         rec = cover_explore fuel P
                 (exec_op p a s)
                 (sleep_update P s a Sleep)
                 (wt_child W1 p)
                 (fst child) (snd child);
         W2 = insert_races_at (length es) (snd rec) W1;
         rest = cover_loop n fuel P s (insert p Sleep) W2 es C (insert p Done)
     in ((#) p ` fst rec \<union> fst rest,
         found @ ancestor_races (length es) (snd rec) @ snd rest))"
  using nxt by simp

text \<open>
  Если рекурсивный покрывающий поиск совпадает с поиском со множествами
  сна, корни полны, а счётчик \<open>n\<close> покрывает ещё не обработанные
  процессы, то первая компонента \<open>cover_loop\<close> совпадает с
  \<open>sleep_from\<close> по оставшемуся списку процессов. Индукция по \<open>n\<close>
  использует разбиение списка кандидатов и сохранение полноты корней
  после вставки гонок и сна.
\<close>
lemma cover_loop_eq_sleep:
  assumes ih: "\<And>s' Sleep' W' es' C'.
      fst (cover_explore fuel P s' Sleep' W' es' C') = sleep_explore fuel P s' Sleep'"
    and ready: "\<forall>p. enabled P p s \<and> p \<notin> Sleep \<longrightarrow> p \<in> wt_roots W"
    and bound: "n_procs P \<le> card Done + n"
    and sub: "Done \<subseteq> {..<n_procs P}"
  shows "fst (cover_loop n fuel P s Sleep W es C Done) =
      sleep_from fuel P s Sleep [q\<leftarrow>proc_order P. q \<notin> Done]"
  using ready bound sub
proof (induct n arbitrary: Sleep W Done)
  case 0
  have prems0: "(\<forall>p. enabled P p s \<and> p \<notin> Sleep \<longrightarrow> p \<in> wt_roots W) \<and>
      n_procs P \<le> card Done + 0 \<and>
      Done \<subseteq> {..<n_procs P}"
    using 0 by simp
  have none: "dpor_next P s Sleep W Done = None"
  proof (rule ccontr)
    assume "dpor_next P s Sleep W Done \<noteq> None"
    then obtain p where nxt: "dpor_next P s Sleep W Done = Some p"
      by (cases "dpor_next P s Sleep W Done") auto
    have nd: "p \<notin> Done" using dpor_next_some_root[OF nxt] by simp
    have p_bound: "p < n_procs P"
    proof -
      have "enabled P p s" using dpor_next_some_root[OF nxt] by simp
      then show ?thesis by (rule enabled_imp_pid_bound)
    qed
    have p_in: "p \<in> {..<n_procs P}" using p_bound by simp
    have sub0: "Done \<subseteq> {..<n_procs P}" using prems0 by simp
    have fin: "finite {..<n_procs P}" by simp
    have "Done \<subset> {..<n_procs P}"
    proof (rule psubsetI)
      show "Done \<subseteq> {..<n_procs P}" by (rule sub0)
      show "Done \<noteq> {..<n_procs P}"
      proof
        assume "Done = {..<n_procs P}"
        then have "p \<in> Done" using p_in by simp
        then show False using nd by simp
      qed
    qed
    then have "card Done < card {..<n_procs P}"
      by (rule psubset_card_mono[OF fin])
    then have "card Done < n_procs P" by simp
    then show False using prems0 by simp
  qed
  have loop0: "fst (cover_loop 0 fuel P s Sleep W es C Done) = {}"
    by simp
  have ready0: "\<forall>p. enabled P p s \<and> p \<notin> Sleep \<longrightarrow> p \<in> wt_roots W"
    using prems0 by simp
  have sub0: "Done \<subseteq> {..<n_procs P}" using prems0 by simp
  have nocand: "\<forall>p\<in>set [q\<leftarrow>proc_order P. q \<notin> Done]. \<not> (enabled P p s \<and> p \<notin> Sleep)"
    by (rule cover_no_candidates[OF ready0 none sub0])
  have "sleep_from fuel P s Sleep [q\<leftarrow>proc_order P. q \<notin> Done] = {}"
    by (rule sleep_from_no_candidates[OF nocand])
  then show ?case using loop0 by simp
next
  case (Suc n)
  show ?case
  proof (cases "dpor_next P s Sleep W Done")
    case None
    have loopn: "fst (cover_loop (Suc n) fuel P s Sleep W es C Done) = {}"
      using None by simp
    have readyS: "\<forall>p. enabled P p s \<and> p \<notin> Sleep \<longrightarrow> p \<in> wt_roots W"
      using Suc.prems by simp
    have subS: "Done \<subseteq> {..<n_procs P}" using Suc.prems by simp
    have nocand: "\<forall>p\<in>set [q\<leftarrow>proc_order P. q \<notin> Done]. \<not> (enabled P p s \<and> p \<notin> Sleep)"
      by (rule cover_no_candidates[OF readyS None subS])
    have "sleep_from fuel P s Sleep [q\<leftarrow>proc_order P. q \<notin> Done] = {}"
      by (rule sleep_from_no_candidates[OF nocand])
    then show ?thesis using loopn by simp
  next
    case (Some p)
    have en: "enabled P p s" and awake: "p \<notin> Sleep" and nd: "p \<notin> Done"
      using dpor_next_some_root[OF Some] by simp_all
    let ?a = "the (next_op P p s)"
    let ?found = "race_items es p ?a"
    let ?W1 = "insert_races_at (length es) ?found W"
    let ?child = "extend_event p ?a es C"
    let ?rec = "cover_explore fuel P (exec_op p ?a s)
        (sleep_update P s ?a Sleep) (wt_child ?W1 p) (fst ?child) (snd ?child)"
    let ?W2 = "insert_races_at (length es) (snd ?rec) ?W1"
    let ?rest = "cover_loop n fuel P s (insert p Sleep) ?W2 es C (insert p Done)"
    have unfold: "fst (cover_loop (Suc n) fuel P s Sleep W es C Done) =
        (#) p ` fst ?rec \<union> fst ?rest"
    proof -
      have "cover_loop (Suc n) fuel P s Sleep W es C Done =
          (let a = the (next_op P p s);
               found = race_items es p a;
               W1 = insert_races_at (length es) found W;
               child = extend_event p a es C;
               rec = cover_explore fuel P
                       (exec_op p a s)
                       (sleep_update P s a Sleep)
                       (wt_child W1 p)
                       (fst child) (snd child);
               W2 = insert_races_at (length es) (snd rec) W1;
               rest = cover_loop n fuel P s (insert p Sleep) W2 es C (insert p Done)
           in ((#) p ` fst rec \<union> fst rest,
               found @ ancestor_races (length es) (snd rec) @ snd rest))"
        by (rule cover_loop_some[OF Some])
      then show ?thesis by (simp add: Let_def)
    qed
    have readyS: "\<forall>p. enabled P p s \<and> p \<notin> Sleep \<longrightarrow> p \<in> wt_roots W"
      using Suc.prems by simp
    obtain pref suff where split: "[q\<leftarrow>proc_order P. q \<notin> Done] = pref @ p # suff"
      and skip: "\<forall>q\<in>set pref. \<not> (enabled P q s \<and> q \<notin> Sleep)"
    proof -
      have ex: "\<exists>pref suff.
          [q\<leftarrow>proc_order P. q \<notin> Done] = pref @ p # suff \<and>
          (\<forall>q\<in>set pref. \<not> (enabled P q s \<and> q \<notin> Sleep))"
        by (rule cover_next_split[OF readyS Some])
      show ?thesis
      proof (rule exE[OF ex])
        fix pref0
        assume "\<exists>suff. [q\<leftarrow>proc_order P. q \<notin> Done] = pref0 @ p # suff \<and>
            (\<forall>q\<in>set pref0. \<not> (enabled P q s \<and> q \<notin> Sleep))"
        then show ?thesis
        proof (rule exE)
          fix suff0
          assume both: "[q\<leftarrow>proc_order P. q \<notin> Done] = pref0 @ p # suff0 \<and>
              (\<forall>q\<in>set pref0. \<not> (enabled P q s \<and> q \<notin> Sleep))"
          have "[q\<leftarrow>proc_order P. q \<notin> Done] = pref0 @ p # suff0" using both by simp
          moreover have "\<forall>q\<in>set pref0. \<not> (enabled P q s \<and> q \<notin> Sleep)" using both by simp
          ultimately show ?thesis by (rule that)
        qed
      qed
    qed
    have sleep_split: "sleep_from fuel P s Sleep [q\<leftarrow>proc_order P. q \<notin> Done] =
        (#) p ` sleep_explore fuel P (exec_op p ?a s) (sleep_update P s ?a Sleep) \<union>
        sleep_from fuel P s (insert p Sleep) (pref @ suff)"
    proof -
      have "sleep_from fuel P s Sleep (pref @ p # suff) =
          sleep_from fuel P s Sleep (p # suff)"
        by (rule sleep_from_skip_prefix[OF skip])
      moreover have "sleep_from fuel P s Sleep (p # suff) =
          (#) p ` sleep_explore fuel P (exec_op p ?a s) (sleep_update P s ?a Sleep) \<union>
          sleep_from fuel P s (insert p Sleep) suff"
        by (rule sleep_from_take[OF en awake])
      moreover have "sleep_from fuel P s (insert p Sleep) (pref @ suff) =
          sleep_from fuel P s (insert p Sleep) suff"
      proof -
        have skip': "\<forall>q\<in>set pref. \<not> (enabled P q s \<and> q \<notin> insert p Sleep)"
        proof (rule ballI)
          fix q
          assume "q \<in> set pref"
          then have "\<not> (enabled P q s \<and> q \<notin> Sleep)" using skip by simp
          then show "\<not> (enabled P q s \<and> q \<notin> insert p Sleep)" by simp
        qed
        show ?thesis by (rule sleep_from_skip_prefix[OF skip'])
      qed
      ultimately show ?thesis using split by simp
    qed
    have no_p: "p \<notin> set pref"
    proof -
      have dist: "distinct [q\<leftarrow>proc_order P. q \<notin> Done]"
        by (rule filtered_proc_order_distinct)
      have "distinct (pref @ p # suff)" using dist split by simp
      then show ?thesis by simp
    qed
    have rest_eq: "[q\<leftarrow>proc_order P. q \<notin> insert p Done] = pref @ suff"
      by (rule filter_insert_done[OF split no_p filtered_proc_order_distinct])
    have child_eq: "fst ?rec =
        sleep_explore fuel P (exec_op p ?a s) (sleep_update P s ?a Sleep)"
      by (rule ih)
    have ready1: "\<forall>q. enabled P q s \<and> q \<notin> Sleep \<longrightarrow> q \<in> wt_roots ?W1"
      by (rule cover_roots_insert[OF readyS])
    have ready2: "\<forall>q. enabled P q s \<and> q \<notin> Sleep \<longrightarrow> q \<in> wt_roots ?W2"
      by (rule cover_roots_insert[OF ready1])
    have ready_rest: "\<forall>q. enabled P q s \<and> q \<notin> insert p Sleep \<longrightarrow> q \<in> wt_roots ?W2"
      by (rule cover_roots_sleep[OF ready2])
    have p_bound: "p < n_procs P" by (rule enabled_imp_pid_bound[OF en])
    have sub': "insert p Done \<subseteq> {..<n_procs P}"
    proof (rule subsetI)
      fix q
      assume qin: "q \<in> insert p Done"
      show "q \<in> {..<n_procs P}"
      proof (cases "q = p")
        case True
        then show ?thesis using p_bound by simp
      next
        case False
        then have "q \<in> Done" using qin by simp
        then have "q \<in> {..<n_procs P}" using Suc.prems by auto
        then show ?thesis .
      qed
    qed
    have card_bound: "n_procs P \<le> card (insert p Done) + n"
    proof -
      have fin: "finite Done"
      proof -
        have "Done \<subseteq> {..<n_procs P}" using Suc.prems by simp
        then show ?thesis by (rule finite_subset) simp
      qed
      have "card (insert p Done) = Suc (card Done)"
        using nd fin by simp
      then show ?thesis using Suc.prems by simp
    qed
    have rest_ih: "fst ?rest =
        sleep_from fuel P s (insert p Sleep) [q\<leftarrow>proc_order P. q \<notin> insert p Done]"
      by (rule Suc.hyps[OF ready_rest card_bound sub'])
    have "fst (cover_loop (Suc n) fuel P s Sleep W es C Done) =
        (#) p ` sleep_explore fuel P (exec_op p ?a s) (sleep_update P s ?a Sleep) \<union>
        sleep_from fuel P s (insert p Sleep) (pref @ suff)"
      using unfold child_eq rest_ih rest_eq by simp
    then show ?thesis using sleep_split by simp
  qed
qed

text \<open>
  Первая компонента \<open>cover_explore\<close> совпадает с \<open>sleep_explore\<close> для
  любого дерева пробуждения. Подготовка \<open>cover_ready\<close> восстанавливает
  полные корни, поэтому равенство циклов применимо без предположения
  об открытости дерева. Это главное отличие от поиска, который сеет
  только открытое дерево.
\<close>
lemma cover_explore_eq_sleep:
  "fst (cover_explore fuel P s Sleep W es C) = sleep_explore fuel P s Sleep"
proof (induct fuel arbitrary: s Sleep W es C)
  case 0
  show ?case
  proof (cases "terminal P s")
    case True
    then have "fst (cover_explore 0 P s Sleep W es C) = {[]}"
      by (rule cover_explore_terminal)
    moreover have "sleep_explore 0 P s Sleep = {[]}"
      using True by (simp add: sleep_explore_terminal)
    ultimately show ?thesis by simp
  next
    case False
    then have "cover_explore 0 P s Sleep W es C = ({}, [])" by simp
    moreover have "sleep_explore 0 P s Sleep = {}" using False by simp
    ultimately show ?thesis by simp
  qed
next
  case (Suc fuel)
  show ?case
  proof (cases "terminal P s")
    case True
    then have "fst (cover_explore (Suc fuel) P s Sleep W es C) = {[]}"
      by (rule cover_explore_terminal)
    moreover have "sleep_explore (Suc fuel) P s Sleep = {[]}"
      using True by (simp add: sleep_explore_terminal)
    ultimately show ?thesis by simp
  next
    case False
    have ready: "\<forall>p. enabled P p s \<and> p \<notin> Sleep \<longrightarrow>
        p \<in> wt_roots (cover_ready P s Sleep W)"
      by (rule cover_ready_roots)
    have unfold: "cover_explore (Suc fuel) P s Sleep W es C =
        cover_loop (n_procs P) fuel P s Sleep (cover_ready P s Sleep W) es C {}"
      using False by simp
    have ih: "\<And>s' Sleep' W' es' C'.
        fst (cover_explore fuel P s' Sleep' W' es' C') = sleep_explore fuel P s' Sleep'"
      by (rule Suc.hyps)
    have bound: "n_procs P \<le> card ({}::pid set) + n_procs P" by simp
    have sub: "({}::pid set) \<subseteq> {..<n_procs P}" by simp
    have loop_eq: "fst (cover_loop (n_procs P) fuel P s Sleep (cover_ready P s Sleep W) es C {}) =
        sleep_from fuel P s Sleep [q\<leftarrow>proc_order P. q \<notin> {}]"
      by (rule cover_loop_eq_sleep[OF ih ready bound sub])
    have filt: "[q\<leftarrow>proc_order P. q \<notin> {}] = proc_order P" by simp
    have "fst (cover_explore (Suc fuel) P s Sleep W es C) =
        sleep_from fuel P s Sleep (proc_order P)"
      using unfold loop_eq filt by simp
    moreover have "sleep_explore (Suc fuel) P s Sleep = sleep_from fuel P s Sleep (proc_order P)"
      using False by simp
    ultimately show ?thesis by simp
  qed
qed

text \<open>
  Покрывающий поиск проверщика покрывает каждый класс Мазуркевича, чей
  максимальный прогон укладывается в топливо. Покрытие следует из
  совпадения с поиском со множествами сна.
\<close>
theorem cover_search_covers:
  assumes fuel: "length w \<le> fuel"
    and max: "maximal_run P s w"
  shows "\<exists>w'. w' \<in> cover_search fuel P s \<and> trace_equiv P s w w'"
proof -
  have eq: "fst (cover_explore fuel P s {} wt_empty [] clock0) = sleep_explore fuel P s {}"
    by (rule cover_explore_eq_sleep)
  have "\<exists>w'. w' \<in> sleep_explore fuel P s {} \<and> trace_equiv P s w w'"
    by (rule sleep_explore_covers[OF max fuel])
  then obtain w' where mem: "w' \<in> sleep_explore fuel P s {}" and eqv: "trace_equiv P s w w'"
    by blast
  have "w' \<in> cover_search fuel P s"
    using mem eq by (simp add: cover_search_def)
  then show ?thesis using eqv by blast
qed

end
