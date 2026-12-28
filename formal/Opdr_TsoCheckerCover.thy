theory Opdr_TsoCheckerCover
  imports Opdr_TsoDpor
begin

text \<open>
  The TSO checker restores every enabled actor outside the sleep set
  before it follows wakeup roots. Actors are processes and their flush
  actors. A race inserted into a child that has not been explored yet
  therefore cannot drop a continuation. After this restoration the search
  follows the same actors as sleep-set search, for any wakeup tree, and
  covers every Mazurkiewicz class whose maximal run fits in the fuel.
\<close>

text \<open>
  Файл описывает поиск покрытия проверщика TSO. Перед обходом дерево
  восстанавливает все разрешённые акторы вне sleep-множества, поэтому
  гонка, записанная в ещё не исследованного ребёнка, не может
  отбросить продолжение. Обход возвращает множество трасс и список
  гонок. Далее доказывается, что при восстановленных корнях цикл
  следует тем же акторам, что и поиск со sleep-множествами, при любом
  дереве пробуждения. Отсюда поиск покрытия встречает каждый класс
  Мазуркевича, чей максимальный прогон укладывается в топливо.
\<close>

section \<open>Восстановление корней и обход покрытия\<close>

text \<open>
  Подготовка дерева покрытия: удаляются спящие корни, затем сеются
  все разрешённые бодрствующие акторы. В отличие от
  \<open>tso_wake_ready\<close>, посев выполняется всегда, а не только для
  открытого дерева. Так каждый допустимый актор снова становится
  корнем.
\<close>

definition tso_cover_ready ::
  "program \<Rightarrow> tso_state \<Rightarrow> tactor set \<Rightarrow> tso_wtree \<Rightarrow> tso_wtree"
where
  "tso_cover_ready P s Sleep W =
     tso_wt_seed (tso_wake_seed_list P s Sleep) (tso_wt_remove_sleeping Sleep W)"

text \<open>
  После подготовки каждый разрешённый бодрствующий актор является
  корнем. Лемма даёт инвариант, на котором держится равенство с
  поиском со sleep-множествами.
\<close>

lemma tso_cover_ready_root:
  assumes en: "tso_enabled P actor s" and awake: "actor \<notin> Sleep"
  shows "actor \<in> tso_wt_roots (tso_cover_ready P s Sleep W)"
proof -
  have "actor \<in> set (tso_wake_seed_list P s Sleep)"
    using en awake tso_wake_seed_list_set by simp
  then show ?thesis by (simp add: tso_cover_ready_def tso_wt_seed_root)
qed

text \<open>
  Взаимный обход покрытия. \<open>tso_cover_explore\<close> возвращает пару из
  множества трасс и списка гонок; в терминальном состоянии трасса
  пуста, иначе запускается цикл после подготовки дерева.
  \<open>tso_cover_loop\<close> выбирает следующего актора, записывает гонки
  текущей глубины, исследует ребёнка, добавляет гонки из ребёнка и
  продолжает цикл с расширенными sleep-множеством и множеством
  обработанных акторов.
\<close>

fun tso_cover_explore ::
  "nat \<Rightarrow> program \<Rightarrow> tso_state \<Rightarrow> tactor set \<Rightarrow> tso_wtree \<Rightarrow>
    tso_vc_event list \<Rightarrow> tso_clock_state \<Rightarrow>
    tactor list set \<times> (nat \<times> tactor list) list"
and tso_cover_loop ::
  "nat \<Rightarrow> nat \<Rightarrow> program \<Rightarrow> tso_state \<Rightarrow> tactor set \<Rightarrow> tso_wtree \<Rightarrow>
    tso_vc_event list \<Rightarrow> tso_clock_state \<Rightarrow> tactor set \<Rightarrow>
    tactor list set \<times> (nat \<times> tactor list) list"
where
  "tso_cover_explore 0 P s Sleep W es C =
     (if tso_terminal P s then ({[]}, []) else ({}, []))"
| "tso_cover_explore (Suc fuel) P s Sleep W es C =
     (if tso_terminal P s then ({[]}, [])
      else tso_cover_loop (tso_n_actors P) fuel P s Sleep
             (tso_cover_ready P s Sleep W) es C {})"
| "tso_cover_loop 0 fuel P s Sleep W es C Done = ({}, [])"
| "tso_cover_loop (Suc n) fuel P s Sleep W es C Done =
     (case tso_dpor_next P s Sleep W Done of
        None \<Rightarrow> ({}, [])
      | Some actor \<Rightarrow>
          (let found = tso_race_items P es s actor;
               W1 = tso_insert_races_at (length es) found W;
               child = tso_extend_event P s actor es C;
               rec = tso_cover_explore fuel P
                       (tso_exec P actor s)
                       (tso_sleep_update P s actor Sleep)
                       (tso_wt_child W1 actor)
                       (fst child) (snd child);
               W2 = tso_insert_races_at (length es) (snd rec) W1;
               rest = tso_cover_loop n fuel P s (insert actor Sleep) W2 es C
                        (insert actor Done)
           in ((#) actor ` fst rec \<union> fst rest,
               found @ tso_ancestor_races (length es) (snd rec) @ snd rest)))"

text \<open>
  Полный поиск покрытия: обход из данного состояния с пустым
  sleep-множеством, пустым деревом, пустой историей и нулевыми
  часами; возвращается только множество трасс.
\<close>

definition tso_cover_search :: "nat \<Rightarrow> program \<Rightarrow> tso_state \<Rightarrow> tactor list set" where
  "tso_cover_search fuel P s =
     fst (tso_cover_explore fuel P s {} tso_wt_empty [] tso_clock0)"

text \<open>
  В терминальном состоянии первая компонента обхода равна множеству
  из одной пустой трассы. Лемма фиксирует базовый случай независимо
  от топлива.
\<close>

lemma tso_cover_explore_terminal:
  assumes fin: "tso_terminal P s"
  shows "fst (tso_cover_explore fuel P s Sleep W es C) = {[]}"
proof (cases fuel)
  case 0
  then show ?thesis using fin by simp
next
  case (Suc fuel')
  then show ?thesis using fin by simp
qed

section \<open>Порядок акторов и разбор списка кандидатов\<close>

text \<open>
  Порядок акторов не содержит повторов: списки процессов и сбросов
  различны внутри себя и не пересекаются. Различность нужна для
  подсчёта обработанных акторов.
\<close>

lemma tso_actor_order_distinct:
  "distinct (tso_actor_order P)"
proof -
  have procs: "distinct (map AProc [0..<n_procs P])"
    by (simp add: distinct_map inj_on_def)
  have flushes: "distinct (map AFlush [0..<n_procs P])"
    by (simp add: distinct_map inj_on_def)
  have disjoint: "set (map AProc [0..<n_procs P]) \<inter>
      set (map AFlush [0..<n_procs P]) = {}"
    by auto
  show ?thesis
    using procs flushes disjoint by (simp add: tso_actor_order_def distinct_append)
qed

text \<open>
  Мощность множества акторов порядка равна числу акторов. Лемма
  следует из различности и длины списка.
\<close>

lemma tso_actor_order_card:
  "card (set (tso_actor_order P)) = tso_n_actors P"
  using tso_actor_order_distinct tso_actor_order_length
  by (simp add: distinct_card)

text \<open>
  Фильтрация порядка акторов множеством уже обработанных сохраняет
  различность. Лемма нужна при разбиении оставшегося списка.
\<close>

lemma tso_filtered_actor_order_distinct:
  "distinct [actor\<leftarrow>tso_actor_order P. actor \<notin> Done]"
  using tso_actor_order_distinct by (simp add: distinct_filter)

text \<open>
  Если список разбит как \<open>pref @ actor # suff\<close>, актор не входит в
  префикс, фильтр непуст и его голова равна этому актору, то ни один
  элемент префикса не удовлетворяет предикату фильтра. Лемма
  показывает, что выбранный кандидат — первый подходящий элемент.
\<close>

lemma tso_filter_prefix_not_hd:
  assumes split: "xs = pref @ actor # suff"
    and no_actor: "actor \<notin> set pref"
    and nonempty: "filter Q xs \<noteq> []"
    and hd: "hd (filter Q xs) = actor"
    and qpref: "other \<in> set pref"
  shows "\<not> Q other"
proof
  assume Qother: "Q other"
  have Qactor: "Q actor"
  proof -
    have "actor \<in> set (filter Q xs)"
    proof -
      have "filter Q xs \<noteq> []" by (rule nonempty)
      then have "hd (filter Q xs) \<in> set (filter Q xs)"
        by (cases "filter Q xs") simp_all
      then show ?thesis using hd by simp
    qed
    then show ?thesis by simp
  qed
  have filt: "filter Q xs = filter Q pref @ actor # filter Q suff"
    using split Qactor by simp
  have "filter Q pref \<noteq> []"
  proof
    assume "filter Q pref = []"
    then have "other \<notin> set (filter Q pref)" by simp
    then have "\<not> Q other" using qpref by simp
    then show False using Qother by simp
  qed
  then have "hd (filter Q xs) = hd (filter Q pref)"
    using filt by (cases "filter Q pref") simp_all
  then have "hd (filter Q pref) = actor" using hd by simp
  then have "actor \<in> set (filter Q pref)"
    using \<open>filter Q pref \<noteq> []\<close> by (cases "filter Q pref") simp_all
  then have "actor \<in> set pref" by simp
  then show False using no_actor by simp
qed

text \<open>
  Если все разрешённые бодрствующие акторы являются корнями и выбор
  следующего актора пуст, то актор из порядка не может быть
  одновременно разрешённым, бодрствующим и необработанным. Иначе он
  попал бы в список кандидатов.
\<close>

lemma tso_cover_next_none:
  assumes ready: "\<forall>actor. tso_enabled P actor s \<and> actor \<notin> Sleep \<longrightarrow>
      actor \<in> tso_wt_roots W"
    and none: "tso_dpor_next P s Sleep W Done = None"
    and bound: "actor \<in> set (tso_actor_order P)"
  shows "\<not> (tso_enabled P actor s \<and> actor \<notin> Sleep \<and> actor \<notin> Done)"
proof
  assume cand: "tso_enabled P actor s \<and> actor \<notin> Sleep \<and> actor \<notin> Done"
  then have en: "tso_enabled P actor s" and awake: "actor \<notin> Sleep"
    and nd: "actor \<notin> Done"
    by simp_all
  have root: "actor \<in> tso_wt_roots W" using ready en awake by simp
  have mem: "actor \<in> set [other\<leftarrow>tso_actor_order P.
      other \<notin> Done \<and> tso_enabled P other s \<and>
      other \<notin> Sleep \<and> other \<in> tso_wt_roots W]"
    using bound nd en awake root by simp
  have nonempty: "[other\<leftarrow>tso_actor_order P.
      other \<notin> Done \<and> tso_enabled P other s \<and>
      other \<notin> Sleep \<and> other \<in> tso_wt_roots W] \<noteq> []"
  proof
    assume empty: "[other\<leftarrow>tso_actor_order P.
        other \<notin> Done \<and> tso_enabled P other s \<and>
        other \<notin> Sleep \<and> other \<in> tso_wt_roots W] = []"
    have "actor \<in> set [other\<leftarrow>tso_actor_order P.
        other \<notin> Done \<and> tso_enabled P other s \<and>
        other \<notin> Sleep \<and> other \<in> tso_wt_roots W]"
      by (rule mem)
    then show False using empty by simp
  qed
  then obtain r rs where
    "[other\<leftarrow>tso_actor_order P.
        other \<notin> Done \<and> tso_enabled P other s \<and>
        other \<notin> Sleep \<and> other \<in> tso_wt_roots W] = r # rs"
    by (cases "[other\<leftarrow>tso_actor_order P.
        other \<notin> Done \<and> tso_enabled P other s \<and>
        other \<notin> Sleep \<and> other \<in> tso_wt_roots W]") auto
  then have "tso_dpor_next P s Sleep W Done = Some r"
    by (simp add: tso_dpor_next_def)
  then show False using none by simp
qed

text \<open>
  При тех же условиях среди ещё не обработанных акторов порядка нет
  разрешённого бодрствующего актора. Лемма готовит случай пустого
  продолжения цикла.
\<close>

lemma tso_cover_no_candidates:
  assumes ready: "\<forall>actor. tso_enabled P actor s \<and> actor \<notin> Sleep \<longrightarrow>
      actor \<in> tso_wt_roots W"
    and none: "tso_dpor_next P s Sleep W Done = None"
    and sub: "Done \<subseteq> set (tso_actor_order P)"
  shows "\<forall>actor\<in>set [other\<leftarrow>tso_actor_order P. other \<notin> Done].
      \<not> (tso_enabled P actor s \<and> actor \<notin> Sleep)"
proof (rule ballI)
  fix actor
  assume "actor \<in> set [other\<leftarrow>tso_actor_order P. other \<notin> Done]"
  then have bound: "actor \<in> set (tso_actor_order P)" and nd: "actor \<notin> Done"
    by auto
  have "\<not> (tso_enabled P actor s \<and> actor \<notin> Sleep \<and> actor \<notin> Done)"
    by (rule tso_cover_next_none[OF ready none bound])
  then show "\<not> (tso_enabled P actor s \<and> actor \<notin> Sleep)" using nd by simp
qed

text \<open>
  Если корни восстановлены и выбор вернул актора, оставшийся список
  разбивается на префикс, этого актора и суффикс, причём ни один
  актор префикса не является разрешённым и бодрствующим. Так цикл
  покрытия совпадает с пропуском тех же акторов, что и поиск со
  sleep-множествами.
\<close>

lemma tso_cover_next_split:
  assumes ready: "\<forall>actor. tso_enabled P actor s \<and> actor \<notin> Sleep \<longrightarrow>
      actor \<in> tso_wt_roots W"
    and nxt: "tso_dpor_next P s Sleep W Done = Some actor"
  shows "\<exists>pref suff.
      [other\<leftarrow>tso_actor_order P. other \<notin> Done] = pref @ actor # suff \<and>
      (\<forall>other\<in>set pref. \<not> (tso_enabled P other s \<and> other \<notin> Sleep))"
proof -
  let ?rest = "[other\<leftarrow>tso_actor_order P. other \<notin> Done]"
  let ?Q = "\<lambda>other. tso_enabled P other s \<and> other \<notin> Sleep \<and>
      other \<in> tso_wt_roots W"
  let ?cands = "[other\<leftarrow>tso_actor_order P.
      other \<notin> Done \<and> tso_enabled P other s \<and>
      other \<notin> Sleep \<and> other \<in> tso_wt_roots W]"
  have cands_eq: "?cands = filter ?Q ?rest" by simp
  have nonempty: "?cands \<noteq> []"
  proof
    assume "?cands = []"
    then have "tso_dpor_next P s Sleep W Done = None"
      by (simp add: tso_dpor_next_def)
    then show False using nxt by simp
  qed
  have hd: "hd ?cands = actor"
  proof -
    obtain r rs where cands: "?cands = r # rs"
    proof (cases ?cands)
      case Nil
      then show ?thesis using nonempty by simp
    next
      case (Cons r rs)
      then show ?thesis by (rule that)
    qed
    have "tso_dpor_next P s Sleep W Done = Some r"
      using cands by (simp add: tso_dpor_next_def)
    then have "r = actor" using nxt by simp
    then show ?thesis using cands by simp
  qed
  have actor_cands: "actor \<in> set ?cands"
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
  have actor_rest: "actor \<in> set ?rest"
  proof -
    have filt: "actor \<in> set (filter ?Q ?rest)"
      unfolding cands_eq[symmetric]
      by (rule actor_cands)
    have sub: "set (filter ?Q ?rest) \<subseteq> set ?rest"
    proof (rule subsetI)
      fix x
      assume "x \<in> set (filter ?Q ?rest)"
      then show "x \<in> set ?rest" by (induct ?rest) auto
    qed
    show ?thesis by (rule subsetD[OF sub filt])
  qed
  obtain pref suff where split0: "?rest = pref @ actor # suff"
    and no_actor: "actor \<notin> set pref"
  proof -
    have ex: "\<exists>pref suff. ?rest = pref @ actor # suff \<and> actor \<notin> set pref"
      by (rule split_list_first[OF actor_rest])
    show ?thesis
    proof (rule exE[OF ex])
      fix pref0
      assume "\<exists>suff. ?rest = pref0 @ actor # suff \<and> actor \<notin> set pref0"
      then show ?thesis
      proof (rule exE)
        fix suff0
        assume both: "?rest = pref0 @ actor # suff0 \<and> actor \<notin> set pref0"
        have "?rest = pref0 @ actor # suff0" using both by simp
        moreover have "actor \<notin> set pref0" using both by simp
        ultimately show ?thesis by (rule that)
      qed
    qed
  qed
  have skip: "\<forall>other\<in>set pref. \<not> (tso_enabled P other s \<and> other \<notin> Sleep)"
  proof (rule ballI)
    fix other
    assume qpref: "other \<in> set pref"
    show "\<not> (tso_enabled P other s \<and> other \<notin> Sleep)"
    proof
      assume ea: "tso_enabled P other s \<and> other \<notin> Sleep"
      have en: "tso_enabled P other s" and awake: "other \<notin> Sleep" using ea by simp_all
      have root: "other \<in> tso_wt_roots W" using ready en awake by simp
      have filt_ne: "filter ?Q ?rest \<noteq> []"
        unfolding cands_eq[symmetric]
        by (rule nonempty)
      have filt_hd: "hd (filter ?Q ?rest) = actor"
        unfolding cands_eq[symmetric]
        by (rule hd)
      have "\<not> ?Q other"
        by (rule tso_filter_prefix_not_hd[OF split0 no_actor filt_ne filt_hd qpref])
      then show False using en awake root by simp
    qed
  qed
  show ?thesis
  proof (rule exI[where x = pref])
    show "\<exists>suff.
        [other\<leftarrow>tso_actor_order P. other \<notin> Done] = pref @ actor # suff \<and>
        (\<forall>other\<in>set pref. \<not> (tso_enabled P other s \<and> other \<notin> Sleep))"
    proof (rule exI[where x = suff])
      show "[other\<leftarrow>tso_actor_order P. other \<notin> Done] = pref @ actor # suff \<and>
          (\<forall>other\<in>set pref. \<not> (tso_enabled P other s \<and> other \<notin> Sleep))"
        using split0 skip by simp
    qed
  qed
qed

text \<open>
  После подготовки все разрешённые бодрствующие акторы являются
  корнями. Это универсальная форма \<open>tso_cover_ready_root\<close>.
\<close>

lemma tso_cover_ready_roots:
  "\<forall>actor. tso_enabled P actor s \<and> actor \<notin> Sleep \<longrightarrow>
      actor \<in> tso_wt_roots (tso_cover_ready P s Sleep W)"
proof (intro allI impI)
  fix actor
  assume "tso_enabled P actor s \<and> actor \<notin> Sleep"
  then have en: "tso_enabled P actor s" and awake: "actor \<notin> Sleep" by simp_all
  show "actor \<in> tso_wt_roots (tso_cover_ready P s Sleep W)"
    by (rule tso_cover_ready_root[OF en awake])
qed

text \<open>
  Если корни покрывают разрешённых бодрствующих акторов, то после
  добавления актора в sleep-множество оставшиеся разрешённые
  бодрствующие акторы по-прежнему являются корнями.
\<close>

lemma tso_cover_roots_sleep:
  assumes ready: "\<forall>actor. tso_enabled P actor s \<and> actor \<notin> Sleep \<longrightarrow>
      actor \<in> tso_wt_roots W"
  shows "\<forall>actor. tso_enabled P actor s \<and> actor \<notin> insert other Sleep \<longrightarrow>
      actor \<in> tso_wt_roots W"
proof (intro allI impI)
  fix actor
  assume "tso_enabled P actor s \<and> actor \<notin> insert other Sleep"
  then have "tso_enabled P actor s \<and> actor \<notin> Sleep" by simp
  then show "actor \<in> tso_wt_roots W" using ready by simp
qed

text \<open>
  Вставка гонок сохраняет покрытие корнями: если разрешённые
  бодрствующие акторы были корнями, они остаются корнями после
  \<open>tso_insert_races_at\<close>.
\<close>

lemma tso_cover_roots_insert:
  assumes ready: "\<forall>actor. tso_enabled P actor s \<and> actor \<notin> Sleep \<longrightarrow>
      actor \<in> tso_wt_roots W"
  shows "\<forall>actor. tso_enabled P actor s \<and> actor \<notin> Sleep \<longrightarrow>
      actor \<in> tso_wt_roots (tso_insert_races_at d rs W)"
proof (intro allI impI)
  fix actor
  assume ea: "tso_enabled P actor s \<and> actor \<notin> Sleep"
  have root: "actor \<in> tso_wt_roots W" using ready ea by simp
  have "tso_wt_roots W \<subseteq> tso_wt_roots (tso_insert_races_at d rs W)"
    by (rule tso_insert_races_at_mono_roots)
  then show "actor \<in> tso_wt_roots (tso_insert_races_at d rs W)"
    using root by blast
qed

section \<open>Согласование цикла покрытия с поиском со sleep-множествами\<close>

text \<open>
  Если ни один актор префикса не является разрешённым и
  бодрствующим, обход \<open>tso_sleep_from\<close> по префиксу и суффиксу
  совпадает с обходом по суффиксу. Лемма позволяет отбросить
  пропущенный префикс цикла.
\<close>

lemma tso_sleep_from_skip_prefix:
  assumes skip: "\<forall>actor\<in>set pref. \<not> (tso_enabled P actor s \<and> actor \<notin> Sleep)"
  shows "tso_sleep_from fuel P s Sleep (pref @ suff) =
      tso_sleep_from fuel P s Sleep suff"
  using skip
proof (induct pref)
  case Nil
  then show ?case by simp
next
  case (Cons actor pref)
  have neg: "\<not> (tso_enabled P actor s \<and> actor \<notin> Sleep)" using Cons.prems by simp
  have "tso_sleep_from fuel P s Sleep (actor # pref @ suff) =
      tso_sleep_from fuel P s Sleep (pref @ suff)"
    by (rule tso_sleep_from_skip[OF neg])
  then have "tso_sleep_from fuel P s Sleep ((actor # pref) @ suff) =
      tso_sleep_from fuel P s Sleep (pref @ suff)"
    by simp
  moreover have "tso_sleep_from fuel P s Sleep (pref @ suff) =
      tso_sleep_from fuel P s Sleep suff"
    by (rule Cons.hyps) (use Cons.prems in simp)
  ultimately show ?case by simp
qed

text \<open>
  Если среди акторов списка нет разрешённого бодрствующего, обход
  \<open>tso_sleep_from\<close> пуст. Лемма соответствует пустому результату
  цикла, когда кандидатов больше нет.
\<close>

lemma tso_sleep_from_no_candidates:
  assumes none: "\<forall>actor\<in>set actors. \<not> (tso_enabled P actor s \<and> actor \<notin> Sleep)"
  shows "tso_sleep_from fuel P s Sleep actors = {}"
  using none
proof (induct actors)
  case Nil
  then show ?case by simp
next
  case (Cons actor actors)
  have neg: "\<not> (tso_enabled P actor s \<and> actor \<notin> Sleep)" using Cons.prems by simp
  have "tso_sleep_from fuel P s Sleep (actor # actors) =
      tso_sleep_from fuel P s Sleep actors"
    by (rule tso_sleep_from_skip[OF neg])
  moreover have "tso_sleep_from fuel P s Sleep actors = {}"
    by (rule Cons.hyps) (use Cons.prems in simp)
  ultimately show ?case by simp
qed

text \<open>
  Если оставшийся список разбит как \<open>pref @ actor # suff\<close> и список
  различен, то после добавления актора в множество обработанных
  остаётся \<open>pref @ suff\<close>. Лемма описывает список следующего шага
  цикла.
\<close>

lemma tso_filter_insert_done:
  assumes split: "[other\<leftarrow>tso_actor_order P. other \<notin> Done] = pref @ actor # suff"
    and no_actor: "actor \<notin> set pref"
    and dist: "distinct [other\<leftarrow>tso_actor_order P. other \<notin> Done]"
  shows "[other\<leftarrow>tso_actor_order P. other \<notin> insert actor Done] = pref @ suff"
proof -
  have rest_dist: "distinct (pref @ actor # suff)" using dist split by simp
  have actor_suff: "actor \<notin> set suff" using rest_dist by simp
  have pref_np: "\<forall>other\<in>set pref. other \<noteq> actor" using no_actor by auto
  have suff_np: "\<forall>other\<in>set suff. other \<noteq> actor" using actor_suff by auto
  have left: "[other\<leftarrow>tso_actor_order P. other \<notin> insert actor Done] =
      [other\<leftarrow>[r\<leftarrow>tso_actor_order P. r \<notin> Done]. other \<noteq> actor]"
  proof -
    have gen: "\<And>xs. [other\<leftarrow>xs. other \<notin> insert actor Done] =
        [other\<leftarrow>[r\<leftarrow>xs. r \<notin> Done]. other \<noteq> actor]"
    proof -
      fix xs
      show "[other\<leftarrow>xs. other \<notin> insert actor Done] =
          [other\<leftarrow>[r\<leftarrow>xs. r \<notin> Done]. other \<noteq> actor]"
      proof (induct xs)
        case Nil
        then show ?case by simp
      next
        case (Cons r rs)
        show ?case
        proof (cases "r = actor")
          case True
          then show ?thesis using Cons.hyps by simp
        next
          case False
          then show ?thesis using Cons.hyps by (cases "r \<in> Done") simp_all
        qed
      qed
    qed
    show ?thesis by (rule gen)
  qed
  have "[other\<leftarrow>pref @ actor # suff. other \<noteq> actor] = pref @ suff"
  proof -
    have "[other\<leftarrow>pref. other \<noteq> actor] = pref"
      using pref_np by (simp add: filter_id_conv)
    moreover have "[other\<leftarrow>suff. other \<noteq> actor] = suff"
      using suff_np by (simp add: filter_id_conv)
    ultimately show ?thesis by simp
  qed
  then show ?thesis using left split by simp
qed

text \<open>
  Если выбор вернул актора, шаг цикла раскрывается в запись гонок,
  рекурсивный обход ребёнка и продолжение с обновлёнными
  множествами. Лемма даёт удобную форму уравнения цикла.
\<close>

lemma tso_cover_loop_some:
  assumes nxt: "tso_dpor_next P s Sleep W Done = Some actor"
  shows "tso_cover_loop (Suc n) fuel P s Sleep W es C Done =
    (let found = tso_race_items P es s actor;
         W1 = tso_insert_races_at (length es) found W;
         child = tso_extend_event P s actor es C;
         rec = tso_cover_explore fuel P
                 (tso_exec P actor s)
                 (tso_sleep_update P s actor Sleep)
                 (tso_wt_child W1 actor)
                 (fst child) (snd child);
         W2 = tso_insert_races_at (length es) (snd rec) W1;
         rest = tso_cover_loop n fuel P s (insert actor Sleep) W2 es C
                  (insert actor Done)
     in ((#) actor ` fst rec \<union> fst rest,
         found @ tso_ancestor_races (length es) (snd rec) @ snd rest))"
  using nxt by simp

text \<open>
  Если рекурсивный обход уже совпадает с поиском со
  sleep-множествами, корни восстановлены, обработанных акторов
  вместе с оставшимся счётчиком хватает на всех акторов и множество
  обработанных лежит в порядке акторов, то первая компонента цикла
  совпадает с \<open>tso_sleep_from\<close> по ещё не обработанным акторам.
  Индукция по счётчику разбирает пустой выбор и выбор актора.
\<close>

lemma tso_cover_loop_eq_sleep:
  assumes ih: "\<And>s' Sleep' W' es' C'.
      fst (tso_cover_explore fuel P s' Sleep' W' es' C') =
        tso_sleep_explore fuel P s' Sleep'"
    and ready: "\<forall>actor. tso_enabled P actor s \<and> actor \<notin> Sleep \<longrightarrow>
        actor \<in> tso_wt_roots W"
    and bound: "tso_n_actors P \<le> card Done + n"
    and sub: "Done \<subseteq> set (tso_actor_order P)"
  shows "fst (tso_cover_loop n fuel P s Sleep W es C Done) =
      tso_sleep_from fuel P s Sleep [actor\<leftarrow>tso_actor_order P. actor \<notin> Done]"
  using ready bound sub
proof (induct n arbitrary: Sleep W Done)
  case 0
  have prems0: "(\<forall>actor. tso_enabled P actor s \<and> actor \<notin> Sleep \<longrightarrow>
        actor \<in> tso_wt_roots W) \<and>
      tso_n_actors P \<le> card Done + 0 \<and>
      Done \<subseteq> set (tso_actor_order P)"
    using 0 by simp
  have none: "tso_dpor_next P s Sleep W Done = None"
  proof (rule ccontr)
    assume "tso_dpor_next P s Sleep W Done \<noteq> None"
    then obtain actor where nxt: "tso_dpor_next P s Sleep W Done = Some actor"
      by (cases "tso_dpor_next P s Sleep W Done") auto
    have nd: "actor \<notin> Done" using tso_dpor_next_some_root[OF nxt] by simp
    have actor_bound: "actor \<in> set (tso_actor_order P)"
    proof -
      have "tso_enabled P actor s" using tso_dpor_next_some_root[OF nxt] by simp
      then have "tso_actor_pid actor < n_procs P"
        by (rule tso_enabled_imp_pid_bound)
      then show ?thesis by (simp add: tso_actor_order_set)
    qed
    have sub0: "Done \<subseteq> set (tso_actor_order P)" using prems0 by simp
    have fin: "finite (set (tso_actor_order P))" by simp
    have "Done \<subset> set (tso_actor_order P)"
    proof (rule psubsetI)
      show "Done \<subseteq> set (tso_actor_order P)" by (rule sub0)
      show "Done \<noteq> set (tso_actor_order P)"
      proof
        assume "Done = set (tso_actor_order P)"
        then have "actor \<in> Done" using actor_bound by simp
        then show False using nd by simp
      qed
    qed
    then have "card Done < card (set (tso_actor_order P))"
      by (rule psubset_card_mono[OF fin])
    then have "card Done < tso_n_actors P" by (simp add: tso_actor_order_card)
    then show False using prems0 by simp
  qed
  have loop0: "fst (tso_cover_loop 0 fuel P s Sleep W es C Done) = {}"
    by simp
  have ready0: "\<forall>actor. tso_enabled P actor s \<and> actor \<notin> Sleep \<longrightarrow>
      actor \<in> tso_wt_roots W"
    using prems0 by simp
  have sub0: "Done \<subseteq> set (tso_actor_order P)" using prems0 by simp
  have nocand: "\<forall>actor\<in>set [other\<leftarrow>tso_actor_order P. other \<notin> Done].
      \<not> (tso_enabled P actor s \<and> actor \<notin> Sleep)"
    by (rule tso_cover_no_candidates[OF ready0 none sub0])
  have "tso_sleep_from fuel P s Sleep [actor\<leftarrow>tso_actor_order P. actor \<notin> Done] = {}"
    by (rule tso_sleep_from_no_candidates[OF nocand])
  then show ?case using loop0 by simp
next
  case (Suc n)
  show ?case
  proof (cases "tso_dpor_next P s Sleep W Done")
    case None
    have loopn: "fst (tso_cover_loop (Suc n) fuel P s Sleep W es C Done) = {}"
      using None by simp
    have readyS: "\<forall>actor. tso_enabled P actor s \<and> actor \<notin> Sleep \<longrightarrow>
        actor \<in> tso_wt_roots W"
      using Suc.prems by simp
    have subS: "Done \<subseteq> set (tso_actor_order P)" using Suc.prems by simp
    have nocand: "\<forall>actor\<in>set [other\<leftarrow>tso_actor_order P. other \<notin> Done].
        \<not> (tso_enabled P actor s \<and> actor \<notin> Sleep)"
      by (rule tso_cover_no_candidates[OF readyS None subS])
    have "tso_sleep_from fuel P s Sleep [actor\<leftarrow>tso_actor_order P. actor \<notin> Done] = {}"
      by (rule tso_sleep_from_no_candidates[OF nocand])
    then show ?thesis using loopn by simp
  next
    case (Some actor)
    have en: "tso_enabled P actor s" and awake: "actor \<notin> Sleep"
      and nd: "actor \<notin> Done"
      using tso_dpor_next_some_root[OF Some] by simp_all
    let ?found = "tso_race_items P es s actor"
    let ?W1 = "tso_insert_races_at (length es) ?found W"
    let ?child = "tso_extend_event P s actor es C"
    let ?rec = "tso_cover_explore fuel P (tso_exec P actor s)
        (tso_sleep_update P s actor Sleep) (tso_wt_child ?W1 actor)
        (fst ?child) (snd ?child)"
    let ?W2 = "tso_insert_races_at (length es) (snd ?rec) ?W1"
    let ?rest = "tso_cover_loop n fuel P s (insert actor Sleep) ?W2 es C
        (insert actor Done)"
    have unfold: "fst (tso_cover_loop (Suc n) fuel P s Sleep W es C Done) =
        (#) actor ` fst ?rec \<union> fst ?rest"
    proof -
      have "tso_cover_loop (Suc n) fuel P s Sleep W es C Done =
          (let found = tso_race_items P es s actor;
               W1 = tso_insert_races_at (length es) found W;
               child = tso_extend_event P s actor es C;
               rec = tso_cover_explore fuel P
                       (tso_exec P actor s)
                       (tso_sleep_update P s actor Sleep)
                       (tso_wt_child W1 actor)
                       (fst child) (snd child);
               W2 = tso_insert_races_at (length es) (snd rec) W1;
               rest = tso_cover_loop n fuel P s (insert actor Sleep) W2 es C
                        (insert actor Done)
           in ((#) actor ` fst rec \<union> fst rest,
               found @ tso_ancestor_races (length es) (snd rec) @ snd rest))"
        by (rule tso_cover_loop_some[OF Some])
      then show ?thesis by (simp add: Let_def)
    qed
    have readyS: "\<forall>other. tso_enabled P other s \<and> other \<notin> Sleep \<longrightarrow>
        other \<in> tso_wt_roots W"
      using Suc.prems by simp
    obtain pref suff where
      split: "[other\<leftarrow>tso_actor_order P. other \<notin> Done] = pref @ actor # suff"
      and skip: "\<forall>other\<in>set pref. \<not> (tso_enabled P other s \<and> other \<notin> Sleep)"
    proof -
      have ex: "\<exists>pref suff.
          [other\<leftarrow>tso_actor_order P. other \<notin> Done] = pref @ actor # suff \<and>
          (\<forall>other\<in>set pref. \<not> (tso_enabled P other s \<and> other \<notin> Sleep))"
        by (rule tso_cover_next_split[OF readyS Some])
      show ?thesis
      proof (rule exE[OF ex])
        fix pref0
        assume "\<exists>suff. [other\<leftarrow>tso_actor_order P. other \<notin> Done] =
            pref0 @ actor # suff \<and>
            (\<forall>other\<in>set pref0. \<not> (tso_enabled P other s \<and> other \<notin> Sleep))"
        then show ?thesis
        proof (rule exE)
          fix suff0
          assume both: "[other\<leftarrow>tso_actor_order P. other \<notin> Done] =
              pref0 @ actor # suff0 \<and>
              (\<forall>other\<in>set pref0. \<not> (tso_enabled P other s \<and> other \<notin> Sleep))"
          have "[other\<leftarrow>tso_actor_order P. other \<notin> Done] = pref0 @ actor # suff0"
            using both by simp
          moreover have "\<forall>other\<in>set pref0.
              \<not> (tso_enabled P other s \<and> other \<notin> Sleep)"
            using both by simp
          ultimately show ?thesis by (rule that)
        qed
      qed
    qed
    have sleep_split:
      "tso_sleep_from fuel P s Sleep [other\<leftarrow>tso_actor_order P. other \<notin> Done] =
        (#) actor ` tso_sleep_explore fuel P (tso_exec P actor s)
              (tso_sleep_update P s actor Sleep) \<union>
        tso_sleep_from fuel P s (insert actor Sleep) (pref @ suff)"
    proof -
      have "tso_sleep_from fuel P s Sleep (pref @ actor # suff) =
          tso_sleep_from fuel P s Sleep (actor # suff)"
        by (rule tso_sleep_from_skip_prefix[OF skip])
      moreover have "tso_sleep_from fuel P s Sleep (actor # suff) =
          (#) actor ` tso_sleep_explore fuel P (tso_exec P actor s)
                (tso_sleep_update P s actor Sleep) \<union>
          tso_sleep_from fuel P s (insert actor Sleep) suff"
        by (rule tso_sleep_from_take[OF en awake])
      moreover have "tso_sleep_from fuel P s (insert actor Sleep) (pref @ suff) =
          tso_sleep_from fuel P s (insert actor Sleep) suff"
      proof -
        have skip': "\<forall>other\<in>set pref.
            \<not> (tso_enabled P other s \<and> other \<notin> insert actor Sleep)"
        proof (rule ballI)
          fix other
          assume "other \<in> set pref"
          then have "\<not> (tso_enabled P other s \<and> other \<notin> Sleep)" using skip by simp
          then show "\<not> (tso_enabled P other s \<and> other \<notin> insert actor Sleep)"
            by simp
        qed
        show ?thesis by (rule tso_sleep_from_skip_prefix[OF skip'])
      qed
      ultimately show ?thesis using split by simp
    qed
    have no_actor: "actor \<notin> set pref"
    proof -
      have dist: "distinct [other\<leftarrow>tso_actor_order P. other \<notin> Done]"
        by (rule tso_filtered_actor_order_distinct)
      have "distinct (pref @ actor # suff)" using dist split by simp
      then show ?thesis by simp
    qed
    have rest_eq:
      "[other\<leftarrow>tso_actor_order P. other \<notin> insert actor Done] = pref @ suff"
      by (rule tso_filter_insert_done[OF split no_actor
            tso_filtered_actor_order_distinct])
    have child_eq: "fst ?rec =
        tso_sleep_explore fuel P (tso_exec P actor s)
          (tso_sleep_update P s actor Sleep)"
      by (rule ih)
    have ready1: "\<forall>other. tso_enabled P other s \<and> other \<notin> Sleep \<longrightarrow>
        other \<in> tso_wt_roots ?W1"
      by (rule tso_cover_roots_insert[OF readyS])
    have ready2: "\<forall>other. tso_enabled P other s \<and> other \<notin> Sleep \<longrightarrow>
        other \<in> tso_wt_roots ?W2"
      by (rule tso_cover_roots_insert[OF ready1])
    have ready_rest: "\<forall>other. tso_enabled P other s \<and>
        other \<notin> insert actor Sleep \<longrightarrow> other \<in> tso_wt_roots ?W2"
      by (rule tso_cover_roots_sleep[OF ready2])
    have actor_bound: "actor \<in> set (tso_actor_order P)"
    proof -
      have "tso_actor_pid actor < n_procs P"
        by (rule tso_enabled_imp_pid_bound[OF en])
      then show ?thesis by (simp add: tso_actor_order_set)
    qed
    have sub': "insert actor Done \<subseteq> set (tso_actor_order P)"
    proof (rule subsetI)
      fix other
      assume oin: "other \<in> insert actor Done"
      show "other \<in> set (tso_actor_order P)"
      proof (cases "other = actor")
        case True
        then show ?thesis using actor_bound by simp
      next
        case False
        then have "other \<in> Done" using oin by simp
        then have "other \<in> set (tso_actor_order P)" using Suc.prems by auto
        then show ?thesis .
      qed
    qed
    have card_bound: "tso_n_actors P \<le> card (insert actor Done) + n"
    proof -
      have fin: "finite Done"
      proof -
        have "Done \<subseteq> set (tso_actor_order P)" using Suc.prems by simp
        then show ?thesis by (rule finite_subset) simp
      qed
      have "card (insert actor Done) = Suc (card Done)"
        using nd fin by simp
      then show ?thesis using Suc.prems by simp
    qed
    have rest_ih: "fst ?rest =
        tso_sleep_from fuel P s (insert actor Sleep)
          [other\<leftarrow>tso_actor_order P. other \<notin> insert actor Done]"
      by (rule Suc.hyps[OF ready_rest card_bound sub'])
    have "fst (tso_cover_loop (Suc n) fuel P s Sleep W es C Done) =
        (#) actor ` tso_sleep_explore fuel P (tso_exec P actor s)
              (tso_sleep_update P s actor Sleep) \<union>
        tso_sleep_from fuel P s (insert actor Sleep) (pref @ suff)"
      using unfold child_eq rest_ih rest_eq by simp
    then show ?thesis using sleep_split by simp
  qed
qed

text \<open>
  Первая компонента обхода покрытия совпадает с поиском со
  sleep-множествами при любом дереве, истории событий и часах.
  Подготовка восстанавливает корни, после чего применяется равенство
  цикла. Дерево влияет на список гонок, но не на множество найденных
  трасс.
\<close>

lemma tso_cover_explore_eq_sleep:
  "fst (tso_cover_explore fuel P s Sleep W es C) = tso_sleep_explore fuel P s Sleep"
proof (induct fuel arbitrary: s Sleep W es C)
  case 0
  show ?case
  proof (cases "tso_terminal P s")
    case True
    then have "fst (tso_cover_explore 0 P s Sleep W es C) = {[]}"
      by (rule tso_cover_explore_terminal)
    moreover have "tso_sleep_explore 0 P s Sleep = {[]}"
      using True by (simp add: tso_sleep_explore_terminal)
    ultimately show ?thesis by simp
  next
    case False
    then have "tso_cover_explore 0 P s Sleep W es C = ({}, [])" by simp
    moreover have "tso_sleep_explore 0 P s Sleep = {}" using False by simp
    ultimately show ?thesis by simp
  qed
next
  case (Suc fuel)
  show ?case
  proof (cases "tso_terminal P s")
    case True
    then have "fst (tso_cover_explore (Suc fuel) P s Sleep W es C) = {[]}"
      by (rule tso_cover_explore_terminal)
    moreover have "tso_sleep_explore (Suc fuel) P s Sleep = {[]}"
      using True by (simp add: tso_sleep_explore_terminal)
    ultimately show ?thesis by simp
  next
    case False
    have ready: "\<forall>actor. tso_enabled P actor s \<and> actor \<notin> Sleep \<longrightarrow>
        actor \<in> tso_wt_roots (tso_cover_ready P s Sleep W)"
      by (rule tso_cover_ready_roots)
    have unfold: "tso_cover_explore (Suc fuel) P s Sleep W es C =
        tso_cover_loop (tso_n_actors P) fuel P s Sleep
          (tso_cover_ready P s Sleep W) es C {}"
      using False by simp
    have ih: "\<And>s' Sleep' W' es' C'.
        fst (tso_cover_explore fuel P s' Sleep' W' es' C') =
          tso_sleep_explore fuel P s' Sleep'"
      by (rule Suc.hyps)
    have bound: "tso_n_actors P \<le> card ({}::tactor set) + tso_n_actors P"
      by simp
    have sub: "({}::tactor set) \<subseteq> set (tso_actor_order P)" by simp
    have loop_eq:
      "fst (tso_cover_loop (tso_n_actors P) fuel P s Sleep
          (tso_cover_ready P s Sleep W) es C {}) =
        tso_sleep_from fuel P s Sleep [actor\<leftarrow>tso_actor_order P. actor \<notin> {}]"
      by (rule tso_cover_loop_eq_sleep[OF ih ready bound sub])
    have filt: "[actor\<leftarrow>tso_actor_order P. actor \<notin> {}] = tso_actor_order P"
      by simp
    have "fst (tso_cover_explore (Suc fuel) P s Sleep W es C) =
        tso_sleep_from fuel P s Sleep (tso_actor_order P)"
      using unfold loop_eq filt by simp
    moreover have "tso_sleep_explore (Suc fuel) P s Sleep =
        tso_sleep_from fuel P s Sleep (tso_actor_order P)"
      using False by simp
    ultimately show ?thesis by simp
  qed
qed

text \<open>
  Поиск покрытия встречает каждый класс Мазуркевича, чей
  максимальный представитель укладывается в топливо. Теорема следует
  из равенства с \<open>tso_sleep_explore\<close> и покрытия sleep-поиска.
\<close>

theorem tso_cover_search_covers:
  assumes fuel: "length w \<le> fuel"
    and max: "tso_maximal_run P s w"
  shows "\<exists>w'. w' \<in> tso_cover_search fuel P s \<and> tso_trace_equiv P s w w'"
proof -
  have eq: "fst (tso_cover_explore fuel P s {} tso_wt_empty [] tso_clock0) =
      tso_sleep_explore fuel P s {}"
    by (rule tso_cover_explore_eq_sleep)
  have "\<exists>w'. w' \<in> tso_sleep_explore fuel P s {} \<and> tso_trace_equiv P s w w'"
    by (rule tso_sleep_explore_covers[OF max fuel])
  then obtain w' where mem: "w' \<in> tso_sleep_explore fuel P s {}"
    and eqv: "tso_trace_equiv P s w w'"
    by blast
  have "w' \<in> tso_cover_search fuel P s"
    using mem eq by (simp add: tso_cover_search_def)
  then show ?thesis using eqv by blast
qed

end
