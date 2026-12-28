theory Opdr_DporSearch
  imports Opdr_WakeupSearch
begin

text \<open>
  Remaining source sets and race-inserting wakeup search.
  After a process enters the sleep set, the awake roots need not form a
  source set for every run: a run postponed by a sleeping process is
  already represented by that sleeping process. The remaining source
  condition asks the awake roots to start every run that sleep has not
  postponed. Race insertion follows the checker: a race discovered under
  the current node is inserted into the current wakeup tree, and a longer
  reversal leaves a partial child tree.
  When every race reversal of the program has length one, the race-inserting
  search coincides with sleep-set search and therefore covers every
  Mazurkiewicz class whose maximal run fits in the fuel.
\<close>

text \<open>
  Обзор файла. Сначала вводятся отложенность прогона сном
  \<open>sleep_postponed\<close> и оставшееся исходное условие \<open>remaining_source\<close>:
  бодрствующие корни должны начинать каждый прогон, который сон ещё не
  отложил. Затем задаются поиск гонок \<open>race_items\<close>, вставка обращений
  в текущий узел \<open>insert_races_at\<close> и поиск \<open>dpor_explore\<close>, который
  возвращает найденные трассы и список гонок. Доказывается, что
  найденные трассы являются максимальными прогонами. Во второй половине
  условие \<open>singleton_races\<close> требует, чтобы каждое обращение имело
  длину один. Тогда вставка не портит открытость детей, поиск совпадает
  с поиском со множествами сна и покрывает классы Мазуркевича, чей
  максимальный прогон укладывается в топливо.
\<close>


section \<open>Отложенные прогоны и оставшееся исходное условие\<close>

text \<open>
  Прогон \<open>w\<close> отложен сном, если существует спящий процесс \<open>q\<close> и
  эквивалентная трасса, начинающаяся с \<open>q\<close>. Такой прогон уже
  представлен спящим процессом: поиск не обязан начинать его
  бодрствующим корнем.
\<close>
definition sleep_postponed :: "program \<Rightarrow> state \<Rightarrow> pid set \<Rightarrow> pid list \<Rightarrow> bool" where
  "sleep_postponed P s Sleep w \<longleftrightarrow>
     (\<exists>q\<in>Sleep. \<exists>w'. trace_equiv P s w w' \<and> w' \<noteq> [] \<and> hd w' = q)"


text \<open>
  Множество \<open>S\<close> удовлетворяет оставшемуся исходному условию, если
  каждый непустой прогон либо отложен сном, либо эквивалентен трассе,
  которая начинается с бодрствующего процесса из \<open>S\<close>. После того как
  часть процессов ушла в сон, от бодрствующих корней требуется
  покрывать только ещё не отложенные прогоны.
\<close>
definition remaining_source :: "program \<Rightarrow> state \<Rightarrow> pid set \<Rightarrow> pid set \<Rightarrow> bool" where
  "remaining_source P s Sleep S \<longleftrightarrow>
     (\<forall>w. run P s w \<noteq> None \<longrightarrow> w \<noteq> [] \<longrightarrow>
        sleep_postponed P s Sleep w \<or>
        (\<exists>p\<in>S. p \<notin> Sleep \<and>
           (\<exists>w'. trace_equiv P s w w' \<and> w' \<noteq> [] \<and> hd w' = p)))"


text \<open>
  Объединение бодрствующей части \<open>S\<close> со множеством сна: процессы из
  \<open>S\<close>, которые не спят, вместе со всеми спящими процессами. Через это
  множество оставшееся исходное условие сводится к обычному исходному
  множеству.
\<close>
definition sleep_union :: "pid set \<Rightarrow> pid set \<Rightarrow> pid set" where
  "sleep_union S Sleep = {p \<in> S. p \<notin> Sleep} \<union> Sleep"


text \<open>
  Если непустой прогон начинается со спящего процесса, то он отложен
  сном: сам прогон эквивалентен себе и начинается с этого процесса.
\<close>
lemma sleep_postponed_hd:
  assumes qS: "q \<in> Sleep" and nonempty: "w \<noteq> []" and hd: "hd w = q"
  shows "sleep_postponed P s Sleep w"
proof -
  have eqv: "trace_equiv P s w w" by (rule trace_equiv_refl)
  show ?thesis
    unfolding sleep_postponed_def
  proof (rule bexI[where x = q])
    show "\<exists>w'. trace_equiv P s w w' \<and> w' \<noteq> [] \<and> hd w' = q"
      using eqv nonempty hd by blast
    show "q \<in> Sleep" by (rule qS)
  qed
qed


text \<open>
  При пустом множестве сна оставшееся исходное условие совпадает с
  обычным исходным множеством: откладывать нечего.
\<close>
lemma remaining_source_empty_sleep:
  "remaining_source P s {} S \<longleftrightarrow> source_set P s S"
  by (auto simp: remaining_source_def sleep_postponed_def source_set_def)


text \<open>
  Оставшееся исходное условие монотонно: если оно выполнено для \<open>S\<close>
  и \<open>S\<close> содержится в \<open>T\<close>, то оно выполнено и для \<open>T\<close>.
\<close>
lemma remaining_source_mono:
  assumes src: "remaining_source P s Sleep S" and sub: "S \<subseteq> T"
  shows "remaining_source P s Sleep T"
  using src sub by (auto simp: remaining_source_def)


text \<open>
  Обычное исходное множество удовлетворяет оставшемуся исходному
  условию при любом сне. Если выбранный стартовый процесс спит, прогон
  отложен; иначе он начинается бодрствующим процессом из множества.
\<close>
lemma source_set_remaining:
  assumes src: "source_set P s S"
  shows "remaining_source P s Sleep S"
proof (unfold remaining_source_def, intro allI impI)
  fix w
  assume run: "run P s w \<noteq> None" and nonempty: "w \<noteq> []"
  obtain p w' where pS: "p \<in> S" and eqv: "trace_equiv P s w w'"
    and w'ne: "w' \<noteq> []" and hd: "hd w' = p"
    using src run nonempty by (auto simp: source_set_def)
  show "sleep_postponed P s Sleep w \<or>
      (\<exists>p\<in>S. p \<notin> Sleep \<and>
         (\<exists>w'. trace_equiv P s w w' \<and> w' \<noteq> [] \<and> hd w' = p))"
  proof (cases "p \<in> Sleep")
    case True
    then have "sleep_postponed P s Sleep w"
      using pS eqv w'ne hd by (auto simp: sleep_postponed_def)
    then show ?thesis by simp
  next
    case False
    then show ?thesis using pS eqv w'ne hd by blast
  qed
qed


text \<open>
  Оставшееся исходное условие для \<open>S\<close> равносильно тому, что
  \<open>sleep_union S Sleep\<close> является исходным множеством. Спящие процессы
  закрывают отложенные прогоны, а бодрствующая часть \<open>S\<close> — остальные.
\<close>
lemma remaining_source_iff_source_union:
  "remaining_source P s Sleep S \<longleftrightarrow> source_set P s (sleep_union S Sleep)"
proof
  assume rem: "remaining_source P s Sleep S"
  show "source_set P s (sleep_union S Sleep)"
  proof (unfold source_set_def, intro allI impI)
    fix w
    assume run: "run P s w \<noteq> None" and nonempty: "w \<noteq> []"
    have "sleep_postponed P s Sleep w \<or>
        (\<exists>p\<in>S. p \<notin> Sleep \<and>
           (\<exists>w'. trace_equiv P s w w' \<and> w' \<noteq> [] \<and> hd w' = p))"
      using rem run nonempty by (simp add: remaining_source_def)
    then show "\<exists>p\<in>sleep_union S Sleep.
        \<exists>w'. trace_equiv P s w w' \<and> w' \<noteq> [] \<and> hd w' = p"
    proof
      assume "sleep_postponed P s Sleep w"
      then obtain q w' where qS: "q \<in> Sleep" and eqv: "trace_equiv P s w w'"
        and w'ne: "w' \<noteq> []" and hd: "hd w' = q"
        by (auto simp: sleep_postponed_def)
      have "q \<in> sleep_union S Sleep" using qS by (simp add: sleep_union_def)
      then show ?thesis using eqv w'ne hd by blast
    next
      assume "\<exists>p\<in>S. p \<notin> Sleep \<and>
          (\<exists>w'. trace_equiv P s w w' \<and> w' \<noteq> [] \<and> hd w' = p)"
      then obtain p w' where pS: "p \<in> S" and awake: "p \<notin> Sleep"
        and eqv: "trace_equiv P s w w'" and w'ne: "w' \<noteq> []" and hd: "hd w' = p"
        by blast
      have "p \<in> sleep_union S Sleep" using pS awake by (simp add: sleep_union_def)
      then show ?thesis using eqv w'ne hd by blast
    qed
  qed
next
  assume src: "source_set P s (sleep_union S Sleep)"
  show "remaining_source P s Sleep S"
  proof (unfold remaining_source_def, intro allI impI)
    fix w
    assume run: "run P s w \<noteq> None" and nonempty: "w \<noteq> []"
    obtain p w' where punion: "p \<in> sleep_union S Sleep"
      and eqv: "trace_equiv P s w w'" and w'ne: "w' \<noteq> []" and hd: "hd w' = p"
      using src run nonempty by (auto simp: source_set_def)
    show "sleep_postponed P s Sleep w \<or>
        (\<exists>p\<in>S. p \<notin> Sleep \<and>
           (\<exists>w'. trace_equiv P s w w' \<and> w' \<noteq> [] \<and> hd w' = p))"
    proof (cases "p \<in> Sleep")
      case True
      then have "sleep_postponed P s Sleep w"
        using eqv w'ne hd by (auto simp: sleep_postponed_def)
      then show ?thesis by simp
    next
      case False
      then have "p \<in> S" using punion by (simp add: sleep_union_def)
      then show ?thesis using False eqv w'ne hd by blast
    qed
  qed
qed


text \<open>
  Множество всех разрешённых процессов удовлетворяет оставшемуся
  исходному условию: оно является исходным множеством, а исходное
  множество влечёт оставшееся условие.
\<close>
lemma enabled_remaining_source:
  "remaining_source P s Sleep {p. enabled P p s}"
  by (rule source_set_remaining[OF enabled_source_set])


text \<open>
  Добавление процесса в множество сохраняет оставшееся исходное
  условие. Это частный случай монотонности.
\<close>
lemma remaining_source_insert:
  assumes "remaining_source P s Sleep S"
  shows "remaining_source P s Sleep (insert p S)"
  by (rule remaining_source_mono[OF assms]) blast


text \<open>
  Если \<open>S\<close> — исходное множество, то оно удовлетворяет оставшемуся
  условию и после добавления процесса в сон. Исходное множество
  покрывает все прогоны, поэтому расширение сна его не ломает.
\<close>
lemma remaining_after_sleep:
  assumes "source_set P s S"
  shows "remaining_source P s (insert p Sleep) S"
  by (rule source_set_remaining[OF assms])


text \<open>
  В начальном состоянии программы \<open>prog_conflict_writes\<close> разрешены
  в точности процессы 0 и 1. Лемма нужна, чтобы получить исходное
  множество \<open>{0, 1}\<close>.
\<close>
lemma conflict_writes_enabled_set:
  "{p. enabled prog_conflict_writes p initial_state} = {0, 1}"
proof (rule set_eqI)
  fix q
  show "q \<in> {p. enabled prog_conflict_writes p initial_state} \<longleftrightarrow> q \<in> {0, 1}"
  proof
    assume "q \<in> {p. enabled prog_conflict_writes p initial_state}"
    then have en: "enabled prog_conflict_writes q initial_state" by simp
    have "q < n_procs prog_conflict_writes" by (rule enabled_imp_pid_bound[OF en])
    then have "q < 2" by (simp add: prog_conflict_writes_def)
    then show "q \<in> {0, 1}" by auto
  next
    assume "q \<in> {0, 1}"
    then have "q = 0 \<or> q = 1" by simp
    then show "q \<in> {p. enabled prog_conflict_writes p initial_state}"
    proof
      assume "q = 0"
      then show ?thesis using conflict_writes_enabled0 by simp
    next
      assume "q = 1"
      then show ?thesis using conflict_writes_enabled1 by simp
    qed
  qed
qed


text \<open>
  В начальном состоянии \<open>prog_conflict_writes\<close> множество \<open>{1}\<close>
  удовлетворяет оставшемуся исходному условию при сне \<open>{0}\<close>.
  Объединение \<open>{1}\<close> и \<open>{0}\<close> даёт исходное множество \<open>{0, 1}\<close>.
  Это согласуется с тем, что одно \<open>{1}\<close> исходным множеством не
  является: класс, начинающийся с процесса 0, уже отложен сном.
\<close>
theorem conflict_writes_remaining_source:
  "remaining_source prog_conflict_writes initial_state {0} {1}"
proof -
  have src: "source_set prog_conflict_writes initial_state {0, 1}"
  proof -
    have "source_set prog_conflict_writes initial_state
        {p. enabled prog_conflict_writes p initial_state}"
      by (rule enabled_source_set)
    then show ?thesis using conflict_writes_enabled_set by simp
  qed
  have union: "sleep_union {1} {0} = {0, 1}"
    by (auto simp: sleep_union_def)
  have "source_set prog_conflict_writes initial_state (sleep_union {1} {0})"
    using src union by simp
  then show ?thesis
    by (simp add: remaining_source_iff_source_union)
qed


section \<open>Гонки, вставка обращений и выбор следующего процесса\<close>

text \<open>
  Список гонок текущего шага: для каждого индекса, где \<open>next_race\<close>
  видит гонку процесса \<open>q\<close> с операцией \<open>a\<close>, записывается пара из
  индекса и последовательности обращения. Поиск вставляет эти
  обращения в дерево пробуждения.
\<close>
definition race_items :: "vc_event list \<Rightarrow> pid \<Rightarrow> op \<Rightarrow> (nat \<times> pid list) list" where
  "race_items es q a =
     map (\<lambda>i. (i, reversal_seq es i q))
       (filter (\<lambda>i. next_race es i q a) [0..<length es])"


text \<open>
  Вставка в дерево тех обращений из списка, чей индекс равен глубине
  \<open>d\<close>. Обращения с другим индексом пропускаются: они относятся к
  предкам и будут вставлены выше. Так гонка, найденная под текущим
  узлом, попадает в текущее дерево, а более длинный возврат оставляет
  частичное дочернее дерево.
\<close>
fun insert_races_at :: "nat \<Rightarrow> (nat \<times> pid list) list \<Rightarrow> wtree \<Rightarrow> wtree" where
  "insert_races_at _ [] W = W"
| "insert_races_at d (r # rs) W =
     insert_races_at d rs (if fst r = d then wt_insert (snd r) W else W)"


text \<open>
  Из списка гонок оставляются только те, чей индекс не равен текущей
  глубине \<open>d\<close>. Эти гонки нужно передать предку: они обнаружены ниже,
  но относятся к более раннему узлу.
\<close>
definition ancestor_races :: "nat \<Rightarrow> (nat \<times> pid list) list \<Rightarrow> (nat \<times> pid list) list" where
  "ancestor_races d rs = filter (\<lambda>r. fst r \<noteq> d) rs"


text \<open>
  Следующий процесс для обхода: первый в порядке \<open>proc_order\<close>, который
  ещё не входит в \<open>Done\<close>, разрешён, не спит и является корнем дерева.
  Если такого процесса нет, возвращается \<open>None\<close>.
\<close>
definition dpor_next ::
  "program \<Rightarrow> state \<Rightarrow> pid set \<Rightarrow> wtree \<Rightarrow> pid set \<Rightarrow> pid option" where
  "dpor_next P s Sleep W Done =
     (case [p\<leftarrow>proc_order P.
              p \<notin> Done \<and> enabled P p s \<and> p \<notin> Sleep \<and> p \<in> wt_roots W] of
        [] \<Rightarrow> None
      | p # _ \<Rightarrow> Some p)"


text \<open>
  Расширение списка событий и часов одним шагом процесса \<open>p\<close> с
  операцией \<open>a\<close>. Новое событие получает следующий номер времени и
  векторные часы после \<open>clock_step\<close>. Поиск передаёт обновлённые
  события и часы в рекурсивный вызов.
\<close>
definition extend_event ::
  "pid \<Rightarrow> op \<Rightarrow> vc_event list \<Rightarrow> clock_state \<Rightarrow> vc_event list \<times> clock_state" where
  "extend_event p a es C =
     (let t = Suc (length es);
          stp = clock_step p a t C
      in (es @ [VcEvent p a t (snd stp)], fst stp))"


text \<open>
  Вставка гонок только расширяет множество корней. Каждая локальная
  вставка добавляет голову обращения и не удаляет прежние корни.
\<close>
lemma insert_races_at_mono_roots:
  "wt_roots W \<subseteq> wt_roots (insert_races_at d rs W)"
proof (induct rs arbitrary: W)
  case Nil
  then show ?case by simp
next
  case (Cons r rs)
  have step: "wt_roots W \<subseteq> wt_roots (if fst r = d then wt_insert (snd r) W else W)"
  proof (cases "fst r = d")
    case True
    then show ?thesis by (simp add: wt_roots_insert_subset)
  next
    case False
    then show ?thesis by simp
  qed
  have ih: "wt_roots (if fst r = d then wt_insert (snd r) W else W) \<subseteq>
      wt_roots (insert_races_at d rs (if fst r = d then wt_insert (snd r) W else W))"
    by (rule Cons.hyps)
  have unfold: "insert_races_at d (r # rs) W =
      insert_races_at d rs (if fst r = d then wt_insert (snd r) W else W)"
    by simp
  have "wt_roots W \<subseteq>
      wt_roots (insert_races_at d rs (if fst r = d then wt_insert (snd r) W else W))"
    by (rule subset_trans[OF step ih])
  then show ?case using unfold by simp
qed


text \<open>
  Если корни дерева удовлетворяют оставшемуся исходному условию, то
  после вставки гонок они тоже ему удовлетворяют: множество корней
  только растёт.
\<close>
lemma insert_races_at_remaining:
  assumes "remaining_source P s Sleep (wt_roots W)"
  shows "remaining_source P s Sleep (wt_roots (insert_races_at d rs W))"
  by (rule remaining_source_mono[OF assms insert_races_at_mono_roots])


text \<open>
  Если индекс \<open>i\<close> задаёт следующую гонку, то пара из этого индекса и
  соответствующего обращения входит в \<open>race_items\<close>.
\<close>
lemma race_items_reversal:
  assumes race: "next_race es i q a" and i: "i < length es"
  shows "(i, reversal_seq es i q) \<in> set (race_items es q a)"
proof -
  have "i \<in> set [0..<length es]" using i by simp
  then have "i \<in> set (filter (\<lambda>j. next_race es j q a) [0..<length es])"
    using race by simp
  then show ?thesis by (auto simp: race_items_def)
qed


text \<open>
  Если \<open>dpor_next\<close> возвращает процесс \<open>p\<close>, то \<open>p\<close> является корнем,
  разрешён, не спит и ещё не входит в \<open>Done\<close>. Это свойства выбранного
  кандидата.
\<close>
lemma dpor_next_some_root:
  assumes nxt: "dpor_next P s Sleep W Done = Some p"
  shows "p \<in> wt_roots W \<and> enabled P p s \<and> p \<notin> Sleep \<and> p \<notin> Done"
proof -
  let ?cands = "[p\<leftarrow>proc_order P.
      p \<notin> Done \<and> enabled P p s \<and> p \<notin> Sleep \<and> p \<in> wt_roots W]"
  have defn: "dpor_next P s Sleep W Done =
      (case ?cands of [] \<Rightarrow> None | q # _ \<Rightarrow> Some q)"
    by (simp add: dpor_next_def)
  have nonempty: "?cands \<noteq> []"
  proof
    assume "?cands = []"
    then have "dpor_next P s Sleep W Done = None" using defn by simp
    then show False using nxt by simp
  qed
  obtain q qs where cands: "?cands = q # qs" using nonempty by (cases ?cands) auto
  have "p = q" using nxt defn cands by simp
  then have "p \<in> set ?cands" using cands by simp
  then show ?thesis by simp
qed


section \<open>Поиск со вставкой гонок\<close>

text \<open>
  Поиск со вставкой гонок. Функция \<open>dpor_explore\<close> в терминальном
  состоянии возвращает пустую трассу и пустой список гонок. Иначе она
  готовит дерево через \<open>wake_ready\<close> и обходит корни функцией
  \<open>dpor_loop\<close>. Для выбранного процесса поиск находит гонки текущего
  шага, вставляет локальные обращения, расширяет события и часы,
  рекурсивно исследует ребёнка, вставляет возвращённые локальные
  гонки и передаёт предкам негоночные обращения. После исследования
  процесс добавляется в сон. Результат — пара из множества трасс и
  списка гонок.
\<close>
fun dpor_explore ::
  "nat \<Rightarrow> program \<Rightarrow> state \<Rightarrow> pid set \<Rightarrow> wtree \<Rightarrow> vc_event list \<Rightarrow> clock_state \<Rightarrow>
    pid list set \<times> (nat \<times> pid list) list"
and dpor_loop ::
  "nat \<Rightarrow> nat \<Rightarrow> program \<Rightarrow> state \<Rightarrow> pid set \<Rightarrow> wtree \<Rightarrow> vc_event list \<Rightarrow>
    clock_state \<Rightarrow> pid set \<Rightarrow> pid list set \<times> (nat \<times> pid list) list"
where
  "dpor_explore 0 P s Sleep W es C =
     (if terminal P s then ({[]}, []) else ({}, []))"
| "dpor_explore (Suc fuel) P s Sleep W es C =
     (if terminal P s then ({[]}, [])
      else dpor_loop (n_procs P) fuel P s Sleep (wake_ready P s Sleep W) es C {})"
| "dpor_loop 0 fuel P s Sleep W es C Done = ({}, [])"
| "dpor_loop (Suc n) fuel P s Sleep W es C Done =
     (case dpor_next P s Sleep W Done of
        None \<Rightarrow> ({}, [])
      | Some p \<Rightarrow>
          (let a = the (next_op P p s);
               found = race_items es p a;
               W1 = insert_races_at (length es) found W;
               child = extend_event p a es C;
               rec = dpor_explore fuel P
                       (exec_op p a s)
                       (sleep_update P s a Sleep)
                       (wt_child W1 p)
                       (fst child) (snd child);
               W2 = insert_races_at (length es) (snd rec) W1;
               rest = dpor_loop n fuel P s (insert p Sleep) W2 es C (insert p Done)
           in ((#) p ` fst rec \<union> fst rest,
               found @ ancestor_races (length es) (snd rec) @ snd rest)))"


text \<open>
  Поиск из начального состояния: первая компонента \<open>dpor_explore\<close> с
  пустым сном, пустым деревом, пустым списком событий и нулевыми
  часами. Это множество трасс, которые находит поиск со вставкой
  гонок.
\<close>
definition dpor_search ::
  "nat \<Rightarrow> program \<Rightarrow> state \<Rightarrow> pid list set" where
  "dpor_search fuel P s =
     fst (dpor_explore fuel P s {} wt_empty [] clock0)"


text \<open>
  Технические развёртки поиска: терминальное состояние, нулевой
  счётчик цикла и оба исхода \<open>dpor_next\<close>. Они нужны, чтобы в
  доказательствах явно раскрывать определения.
\<close>

lemma dpor_explore_terminal:
  assumes fin: "terminal P s"
  shows "fst (dpor_explore fuel P s Sleep W es C) = {[]}"
proof (cases fuel)
  case 0
  then show ?thesis using fin by simp
next
  case (Suc fuel')
  then show ?thesis using fin by simp
qed


text \<open>При нулевом счётчике цикл возвращает пустое множество трасс и пустой список гонок.\<close>
lemma dpor_loop_zero:
  "dpor_loop 0 fuel P s Sleep W es C Done = ({}, [])"
  by simp


text \<open>Если \<open>dpor_next\<close> не находит кандидата, цикл сразу завершается пустым результатом.\<close>
lemma dpor_loop_none:
  assumes "dpor_next P s Sleep W Done = None"
  shows "dpor_loop (Suc n) fuel P s Sleep W es C Done = ({}, [])"
  using assms by simp


text \<open>
  Развёртка шага цикла, когда \<open>dpor_next\<close> выбирает процесс \<open>p\<close>:
  находятся гонки, обновляется дерево, исследуется ребёнок и затем
  братья со сном.
\<close>
lemma dpor_loop_some:
  assumes nxt: "dpor_next P s Sleep W Done = Some p"
  shows "dpor_loop (Suc n) fuel P s Sleep W es C Done =
    (let a = the (next_op P p s);
         found = race_items es p a;
         W1 = insert_races_at (length es) found W;
         child = extend_event p a es C;
         rec = dpor_explore fuel P
                 (exec_op p a s)
                 (sleep_update P s a Sleep)
                 (wt_child W1 p)
                 (fst child) (snd child);
         W2 = insert_races_at (length es) (snd rec) W1;
         rest = dpor_loop n fuel P s (insert p Sleep) W2 es C (insert p Done)
     in ((#) p ` fst rec \<union> fst rest,
         found @ ancestor_races (length es) (snd rec) @ snd rest))"
  using nxt by simp


text \<open>
  Если рекурсивный поиск возвращает только успешные прогоны, то и
  цикл возвращает только успешные прогоны из текущего состояния.
  Выбранный процесс разрешён, поэтому шаг продолжается прогоном
  ребёнка.
\<close>
lemma dpor_loop_run:
  assumes ih: "\<And>s' Sleep' W' es' C' w.
      w \<in> fst (dpor_explore fuel P s' Sleep' W' es' C') \<Longrightarrow>
      run P s' w \<noteq> None"
    and mem: "w \<in> fst (dpor_loop n fuel P s Sleep W es C Done)"
  shows "run P s w \<noteq> None"
  using mem
proof (induct n arbitrary: Sleep W Done w)
  case 0
  then show ?case by (simp add: dpor_loop_zero)
next
  case (Suc n)
  show ?case
  proof (cases "dpor_next P s Sleep W Done")
    case None
    then have "dpor_loop (Suc n) fuel P s Sleep W es C Done = ({}, [])"
      by (rule dpor_loop_none)
    then show ?thesis using Suc.prems by simp
  next
    case (Some p)
    let ?a = "the (next_op P p s)"
    let ?found = "race_items es p ?a"
    let ?W1 = "insert_races_at (length es) ?found W"
    let ?child = "extend_event p ?a es C"
    let ?rec = "dpor_explore fuel P (exec_op p ?a s)
        (sleep_update P s ?a Sleep) (wt_child ?W1 p) (fst ?child) (snd ?child)"
    let ?W2 = "insert_races_at (length es) (snd ?rec) ?W1"
    let ?rest = "dpor_loop n fuel P s (insert p Sleep) ?W2 es C (insert p Done)"
    have unfold: "dpor_loop (Suc n) fuel P s Sleep W es C Done =
        ((#) p ` fst ?rec \<union> fst ?rest,
         ?found @ ancestor_races (length es) (snd ?rec) @ snd ?rest)"
    proof -
      have "dpor_loop (Suc n) fuel P s Sleep W es C Done =
          (let a = the (next_op P p s);
               found = race_items es p a;
               W1 = insert_races_at (length es) found W;
               child = extend_event p a es C;
               rec = dpor_explore fuel P
                       (exec_op p a s)
                       (sleep_update P s a Sleep)
                       (wt_child W1 p)
                       (fst child) (snd child);
               W2 = insert_races_at (length es) (snd rec) W1;
               rest = dpor_loop n fuel P s (insert p Sleep) W2 es C (insert p Done)
           in ((#) p ` fst rec \<union> fst rest,
               found @ ancestor_races (length es) (snd rec) @ snd rest))"
        by (rule dpor_loop_some[OF Some])
      then show ?thesis by (simp add: Let_def)
    qed
    have mem': "w \<in> (#) p ` fst ?rec \<union> fst ?rest"
      using Suc.prems unfold by simp
    show ?thesis
    proof (cases "w \<in> (#) p ` fst ?rec")
      case True
      then obtain v where w: "w = p # v" and vmem: "v \<in> fst ?rec" by auto
      have en: "enabled P p s" using dpor_next_some_root[OF Some] by simp
      have child_run: "run P (exec_op p ?a s) v \<noteq> None"
        by (rule ih[OF vmem])
      have "run P s (p # v) \<noteq> None"
        using run_cons_enabled[OF en] child_run by simp
      then show ?thesis using w by simp
    next
      case False
      then have rest_mem: "w \<in> fst ?rest" using mem' by simp
      have ih_loop: "\<And>Sleep W Done w.
          w \<in> fst (dpor_loop n fuel P s Sleep W es C Done) \<Longrightarrow> run P s w \<noteq> None"
        using Suc.hyps by blast
      show ?thesis by (rule ih_loop[OF rest_mem])
    qed
  qed
qed


text \<open>
  Каждая трасса, найденная \<open>dpor_explore\<close>, является успешным прогоном
  из текущего состояния. Индукция по топливу сводит шаг к циклу.
\<close>
lemma dpor_explore_run:
  assumes mem: "w \<in> fst (dpor_explore fuel P s Sleep W es C)"
  shows "run P s w \<noteq> None"
  using mem
proof (induct fuel arbitrary: s Sleep W es C w)
  case 0
  have mem0: "w \<in> fst (dpor_explore 0 P s Sleep W es C)" using 0 by simp
  show ?case
  proof (cases "terminal P s")
    case True
    then have "fst (dpor_explore 0 P s Sleep W es C) = {[]}"
      by (rule dpor_explore_terminal)
    then have "w = []" using mem0 by simp
    then show ?thesis by simp
  next
    case False
    then have "dpor_explore 0 P s Sleep W es C = ({}, [])" by simp
    then show ?thesis using mem0 by simp
  qed
next
  case (Suc fuel)
  show ?case
  proof (cases "terminal P s")
    case True
    then have "fst (dpor_explore (Suc fuel) P s Sleep W es C) = {[]}"
      by (rule dpor_explore_terminal)
    then have "w = []" using Suc.prems by simp
    then show ?thesis by simp
  next
    case False
    have unfold: "dpor_explore (Suc fuel) P s Sleep W es C =
        dpor_loop (n_procs P) fuel P s Sleep (wake_ready P s Sleep W) es C {}"
      using False by simp
    have loop_mem: "w \<in> fst (dpor_loop (n_procs P) fuel P s Sleep
        (wake_ready P s Sleep W) es C {})"
      using Suc.prems unfold by simp
    have ih: "\<And>s' Sleep' W' es' C' w.
        w \<in> fst (dpor_explore fuel P s' Sleep' W' es' C') \<Longrightarrow>
        run P s' w \<noteq> None"
    proof -
      fix s' Sleep' W' es' C' w
      assume "w \<in> fst (dpor_explore fuel P s' Sleep' W' es' C')"
      then show "run P s' w \<noteq> None" by (rule Suc.hyps)
    qed
    show ?thesis by (rule dpor_loop_run[OF ih loop_mem])
  qed
qed


text \<open>
  Каждая трасса из \<open>dpor_search\<close> является успешным прогоном из
  начального состояния.
\<close>
lemma dpor_search_run:
  assumes "w \<in> dpor_search fuel P s"
  shows "run P s w \<noteq> None"
  using assms by (simp add: dpor_search_def dpor_explore_run)


text \<open>
  Если дерево открыто и сон пуст, то корни подготовленного дерева
  удовлетворяют оставшемуся исходному условию: все разрешённые
  процессы становятся корнями, а они образуют исходное множество.
\<close>
lemma wake_ready_open_remaining:
  assumes openW: "wt_open W" and sleep0: "Sleep = {}"
  shows "remaining_source P s Sleep (wt_roots (wake_ready P s Sleep W))"
proof -
  have roots: "\<forall>p. enabled P p s \<and> p \<notin> Sleep \<longrightarrow>
      p \<in> wt_roots (wake_ready P s Sleep W)"
  proof (intro allI impI)
    fix p
    assume "enabled P p s \<and> p \<notin> Sleep"
    then have en: "enabled P p s" and awake: "p \<notin> Sleep" by simp_all
    show "p \<in> wt_roots (wake_ready P s Sleep W)"
      by (rule wake_ready_open_root[OF openW en awake])
  qed
  have "{p. enabled P p s} \<subseteq> wt_roots (wake_ready P s Sleep W)"
  proof (rule subsetI)
    fix p
    assume "p \<in> {p. enabled P p s}"
    then have en: "enabled P p s" by simp
    have awake: "p \<notin> Sleep" using sleep0 by simp
    show "p \<in> wt_roots (wake_ready P s Sleep W)"
      using roots en awake by simp
  qed
  then have "source_set P s (wt_roots (wake_ready P s Sleep W))"
    by (rule source_set_mono[OF enabled_source_set])
  then show ?thesis by (rule source_set_remaining)
qed


text \<open>
  Если корни удовлетворяют оставшемуся исходному условию, то после
  вставки списка \<open>race_items\<close> они тоже ему удовлетворяют.
  Дополнительные посылки о гонке и глубине отмечают предполагаемое
  применение, а само доказательство опирается на монотонность корней
  при вставке.
\<close>
lemma race_insert_preserves_remaining:
  assumes rem: "remaining_source P s Sleep (wt_roots W)"
    and race: "next_race es i q a"
    and i: "i < length es"
    and local: "i = d"
  shows "remaining_source P s Sleep
      (wt_roots (insert_races_at d (race_items es q a) W))"
  by (rule insert_races_at_remaining[OF rem])


text \<open>
  Если обращение начинается с процесса \<open>p\<close> и дерево является узлом,
  то после вставки этого обращения \<open>p\<close> становится корнем.
\<close>
lemma reversal_insert_root:
  assumes seq: "reversal_seq es i q = p # rest"
    and node: "W = WNode ch"
  shows "p \<in> wt_roots (wt_insert (reversal_seq es i q) W)"
  using seq node by (simp add: wt_roots_def)


text \<open>
  Если оставшееся исходное условие выполнено, прогон успешен, непуст
  и не отложен сном, то существует бодрствующий процесс из множества,
  с которого начинается эквивалентная трасса. Это рабочая форма
  определения \<open>remaining_source\<close>.
\<close>
lemma remaining_source_ex_start:
  assumes rem: "remaining_source P s Sleep S"
    and run: "run P s w \<noteq> None"
    and nonempty: "w \<noteq> []"
    and live: "\<not> sleep_postponed P s Sleep w"
  shows "\<exists>p\<in>S. p \<notin> Sleep \<and>
      (\<exists>w'. trace_equiv P s w w' \<and> w' \<noteq> [] \<and> hd w' = p)"
  using rem run nonempty live by (auto simp: remaining_source_def)


text \<open>
  Если рекурсивный поиск возвращает только максимальные прогоны, то и
  цикл возвращает только максимальные прогоны. Шаг разрешённого
  процесса сохраняет максимальность продолжения.
\<close>
lemma dpor_loop_maximal:
  assumes ih: "\<And>s' Sleep' W' es' C' w.
      w \<in> fst (dpor_explore fuel P s' Sleep' W' es' C') \<Longrightarrow>
      maximal_run P s' w"
    and mem: "w \<in> fst (dpor_loop n fuel P s Sleep W es C Done)"
  shows "maximal_run P s w"
  using mem
proof (induct n arbitrary: Sleep W Done w)
  case 0
  then show ?case by (simp add: dpor_loop_zero)
next
  case (Suc n)
  show ?case
  proof (cases "dpor_next P s Sleep W Done")
    case None
    then have "dpor_loop (Suc n) fuel P s Sleep W es C Done = ({}, [])"
      by (rule dpor_loop_none)
    then show ?thesis using Suc.prems by simp
  next
    case (Some p)
    let ?a = "the (next_op P p s)"
    let ?found = "race_items es p ?a"
    let ?W1 = "insert_races_at (length es) ?found W"
    let ?child = "extend_event p ?a es C"
    let ?rec = "dpor_explore fuel P (exec_op p ?a s)
        (sleep_update P s ?a Sleep) (wt_child ?W1 p) (fst ?child) (snd ?child)"
    let ?W2 = "insert_races_at (length es) (snd ?rec) ?W1"
    let ?rest = "dpor_loop n fuel P s (insert p Sleep) ?W2 es C (insert p Done)"
    have unfold: "dpor_loop (Suc n) fuel P s Sleep W es C Done =
        ((#) p ` fst ?rec \<union> fst ?rest,
         ?found @ ancestor_races (length es) (snd ?rec) @ snd ?rest)"
    proof -
      have "dpor_loop (Suc n) fuel P s Sleep W es C Done =
          (let a = the (next_op P p s);
               found = race_items es p a;
               W1 = insert_races_at (length es) found W;
               child = extend_event p a es C;
               rec = dpor_explore fuel P
                       (exec_op p a s)
                       (sleep_update P s a Sleep)
                       (wt_child W1 p)
                       (fst child) (snd child);
               W2 = insert_races_at (length es) (snd rec) W1;
               rest = dpor_loop n fuel P s (insert p Sleep) W2 es C (insert p Done)
           in ((#) p ` fst rec \<union> fst rest,
               found @ ancestor_races (length es) (snd rec) @ snd rest))"
        by (rule dpor_loop_some[OF Some])
      then show ?thesis by (simp add: Let_def)
    qed
    have mem': "w \<in> (#) p ` fst ?rec \<union> fst ?rest"
      using Suc.prems unfold by simp
    show ?thesis
    proof (cases "w \<in> (#) p ` fst ?rec")
      case True
      then obtain v where w: "w = p # v" and vmem: "v \<in> fst ?rec" by auto
      have en: "enabled P p s" using dpor_next_some_root[OF Some] by simp
      have max_child: "maximal_run P (exec_op p ?a s) v"
        by (rule ih[OF vmem])
      obtain sf where run_child: "run P (exec_op p ?a s) v = Some sf"
        and fin: "terminal P sf"
        using max_child by (auto simp: maximal_run_def)
      have step: "step P p s = Some (exec_op p ?a s)"
        using enabled_next_the[OF en] by simp
      have "run P s (p # v) = Some sf" using step run_child by simp
      then have "maximal_run P s (p # v)" using fin by (simp add: maximal_run_def)
      then show ?thesis using w by simp
    next
      case False
      then have rest_mem: "w \<in> fst ?rest" using mem' by simp
      have ih_loop: "\<And>Sleep W Done w.
          w \<in> fst (dpor_loop n fuel P s Sleep W es C Done) \<Longrightarrow> maximal_run P s w"
        using Suc.hyps by blast
      show ?thesis by (rule ih_loop[OF rest_mem])
    qed
  qed
qed


text \<open>
  Каждая трасса, найденная \<open>dpor_explore\<close>, является максимальным
  прогоном. Поиск останавливается только в терминальных состояниях
  или когда топливо кончилось без продолжения.
\<close>
lemma dpor_explore_maximal:
  assumes mem: "w \<in> fst (dpor_explore fuel P s Sleep W es C)"
  shows "maximal_run P s w"
  using mem
proof (induct fuel arbitrary: s Sleep W es C w)
  case 0
  have mem0: "w \<in> fst (dpor_explore 0 P s Sleep W es C)" using 0 by simp
  show ?case
  proof (cases "terminal P s")
    case True
    then have "fst (dpor_explore 0 P s Sleep W es C) = {[]}"
      by (rule dpor_explore_terminal)
    then have wnil: "w = []" using mem0 by simp
    have "maximal_run P s []" using True by (simp add: maximal_run_def terminal_def)
    then show ?thesis using wnil by simp
  next
    case False
    then have "dpor_explore 0 P s Sleep W es C = ({}, [])" by simp
    then show ?thesis using mem0 by simp
  qed
next
  case (Suc fuel)
  show ?case
  proof (cases "terminal P s")
    case True
    then have "fst (dpor_explore (Suc fuel) P s Sleep W es C) = {[]}"
      by (rule dpor_explore_terminal)
    then have wnil: "w = []" using Suc.prems by simp
    have "maximal_run P s []" using True by (simp add: maximal_run_def terminal_def)
    then show ?thesis using wnil by simp
  next
    case False
    have unfold: "dpor_explore (Suc fuel) P s Sleep W es C =
        dpor_loop (n_procs P) fuel P s Sleep (wake_ready P s Sleep W) es C {}"
      using False by simp
    have loop_mem: "w \<in> fst (dpor_loop (n_procs P) fuel P s Sleep
        (wake_ready P s Sleep W) es C {})"
      using Suc.prems unfold by simp
    have ih: "\<And>s' Sleep' W' es' C' w.
        w \<in> fst (dpor_explore fuel P s' Sleep' W' es' C') \<Longrightarrow>
        maximal_run P s' w"
    proof -
      fix s' Sleep' W' es' C' w
      assume "w \<in> fst (dpor_explore fuel P s' Sleep' W' es' C')"
      then show "maximal_run P s' w" by (rule Suc.hyps)
    qed
    show ?thesis by (rule dpor_loop_maximal[OF ih loop_mem])
  qed
qed


text \<open>
  Каждая трасса из \<open>dpor_search\<close> является максимальным прогоном.
\<close>
lemma dpor_search_maximal:
  assumes "w \<in> dpor_search fuel P s"
  shows "maximal_run P s w"
  using assms by (simp add: dpor_search_def dpor_explore_maximal)


section \<open>Одиночные обращения и полнота корней\<close>

text \<open>
  Программа имеет только одиночные гонки, если в любом успешном
  воспроизведении каждое обращение следующей гонки имеет длину один.
  Тогда вставка обращения добавляет один корень и не оставляет
  частичного ребёнка.
\<close>
definition singleton_races :: "program \<Rightarrow> bool" where
  "singleton_races P \<longleftrightarrow>
     (\<forall>s w es i q a.
        replay0 P s w = Some es \<longrightarrow>
        next_race es i q a \<longrightarrow>
        length (reversal_seq es i q) = 1)"


text \<open>
  Корни дерева полны, если каждый разрешённый процесс вне сна является
  корнем и ребёнок каждого процесса открыт. Это инвариант, при котором
  поиск со вставкой одиночных гонок может совпасть с поиском со
  множествами сна.
\<close>
definition roots_complete :: "program \<Rightarrow> state \<Rightarrow> pid set \<Rightarrow> wtree \<Rightarrow> bool" where
  "roots_complete P s Sleep W \<longleftrightarrow>
     (\<forall>p. enabled P p s \<and> p \<notin> Sleep \<longrightarrow> p \<in> wt_roots W) \<and>
     (\<forall>p. wt_open (wt_child W p))"


text \<open>
  Длина обращения на единицу больше длины списка независимых индексов:
  к префиксу добавляется гоняющийся процесс.
\<close>
lemma reversal_seq_length_Suc:
  "length (reversal_seq es i q) = Suc (length (notdep_indices es i))"
  by (simp add: reversal_seq_def)


text \<open>
  Если длина обращения равна одному, то обращение равно списку из
  одного гоняющегося процесса \<open>q\<close>: независимый префикс пуст.
\<close>
lemma singleton_reversal_eq:
  assumes "length (reversal_seq es i q) = 1"
  shows "reversal_seq es i q = [q]"
proof -
  have "length (notdep_indices es i) = 0"
    using assms reversal_seq_length_Suc[of es i q] by simp
  then have "notdep_indices es i = []" by simp
  then show ?thesis by (simp add: reversal_seq_def)
qed


text \<open>Список длины один равен списку из своей головы.\<close>
lemma length_one_eq_hd:
  assumes "length seq = 1"
  shows "seq = [hd seq]"
  using assms by (cases seq) auto


text \<open>
  Если у дерева все дети открыты, то после вставки одиночной
  последовательности все дети снова открыты.
\<close>
lemma wt_insert_singleton_open_children:
  assumes kids: "\<forall>r. wt_open (wt_child W r)"
  shows "\<forall>r. wt_open (wt_child (wt_insert [q] W) r)"
proof (rule allI)
  fix r
  show "wt_open (wt_child (wt_insert [q] W) r)"
    by (rule wt_insert_singleton_children_open[OF kids])
qed


text \<open>
  Если все дети открыты и все вставляемые последовательности имеют
  длину один, то после пакетной вставки все дети остаются открытыми.
\<close>
lemma insert_races_at_open_children:
  assumes kids: "\<forall>r. wt_open (wt_child W r)"
    and sing: "\<forall>seq\<in>snd ` set rs. length seq = 1"
  shows "\<forall>r. wt_open (wt_child (insert_races_at d rs W) r)"
  using kids sing
proof (induct rs arbitrary: W)
  case Nil
  then show ?case by simp
next
  case (Cons race rs)
  have kids0: "\<forall>r. wt_open (wt_child W r)" using Cons.prems by simp
  have sing0: "\<forall>seq\<in>snd ` set (race # rs). length seq = 1" using Cons.prems by simp
  have kids1: "\<forall>r. wt_open (wt_child (if fst race = d then wt_insert (snd race) W else W) r)"
  proof (cases "fst race = d")
    case False
    then show ?thesis using kids0 by simp
  next
    case True
    have len: "length (snd race) = 1"
    proof -
      have "snd race \<in> snd ` set (race # rs)" by simp
      then show ?thesis using sing0 by blast
    qed
    then have seq: "snd race = [hd (snd race)]"
      by (rule length_one_eq_hd)
    have "\<forall>r. wt_open (wt_child (wt_insert [hd (snd race)] W) r)"
      by (rule wt_insert_singleton_open_children[OF kids0])
    then show ?thesis using True seq by simp
  qed
  have sing1: "\<forall>seq\<in>snd ` set rs. length seq = 1"
    using sing0 by auto
  have "\<forall>r. wt_open (wt_child (insert_races_at d rs
      (if fst race = d then wt_insert (snd race) W else W)) r)"
    by (rule Cons.hyps[OF kids1 sing1])
  then show ?case by simp
qed


text \<open>
  Подготовка открытого дерева даёт полноту корней: все разрешённые
  бодрствующие процессы становятся корнями, а дети открыты.
\<close>
lemma wake_ready_roots_complete:
  assumes openW: "wt_open W"
  shows "roots_complete P s Sleep (wake_ready P s Sleep W)"
proof (unfold roots_complete_def, intro conjI allI impI)
  fix p
  assume "enabled P p s \<and> p \<notin> Sleep"
  then have en: "enabled P p s" and awake: "p \<notin> Sleep" by simp_all
  show "p \<in> wt_roots (wake_ready P s Sleep W)"
    by (rule wake_ready_open_root[OF openW en awake])
next
  fix p
  show "wt_open (wt_child (wake_ready P s Sleep W) p)"
    by (rule wake_ready_child_open[OF openW])
qed


text \<open>
  Если корни полны и вставляемые последовательности одиночны, то
  после вставки гонок корни остаются полными: корни только
  добавляются, а открытость детей сохраняется.
\<close>
lemma roots_complete_insert_races:
  assumes rc: "roots_complete P s Sleep W"
    and sing: "\<forall>seq\<in>snd ` set rs. length seq = 1"
  shows "roots_complete P s Sleep (insert_races_at d rs W)"
proof (unfold roots_complete_def, intro conjI allI impI)
  fix p
  assume en: "enabled P p s \<and> p \<notin> Sleep"
  have "p \<in> wt_roots W" using rc en by (simp add: roots_complete_def)
  then show "p \<in> wt_roots (insert_races_at d rs W)"
    using insert_races_at_mono_roots by blast
next
  fix p
  have kids: "\<forall>r. wt_open (wt_child W r)" using rc by (simp add: roots_complete_def)
  have "\<forall>r. wt_open (wt_child (insert_races_at d rs W) r)"
    by (rule insert_races_at_open_children[OF kids sing])
  then show "wt_open (wt_child (insert_races_at d rs W) p)" by simp
qed


text \<open>Воспроизведение пустого прогона даёт пустой список событий.\<close>
lemma replay0_nil: "replay0 P s [] = Some []"
  by (simp add: replay0_def)


text \<open>
  Если программа имеет только одиночные гонки и список событий получен
  воспроизведением, то все обращения в \<open>race_items\<close> имеют длину один.
\<close>
lemma race_items_singleton:
  assumes sing: "singleton_races P"
    and rep: "replay0 P s0 path = Some es"
  shows "\<forall>seq\<in>snd ` set (race_items es q a). length seq = 1"
proof (rule ballI)
  fix seq
  assume "seq \<in> snd ` set (race_items es q a)"
  then obtain i where mem: "(i, seq) \<in> set (race_items es q a)" by auto
  have "i \<in> set (filter (\<lambda>j. next_race es j q a) [0..<length es]) \<and>
      seq = reversal_seq es i q"
    using mem by (auto simp: race_items_def)
  then have race: "next_race es i q a" and seq: "seq = reversal_seq es i q" by simp_all
  have "length (reversal_seq es i q) = 1"
  proof -
    have "\<forall>s w es i q a.
        replay0 P s w = Some es \<longrightarrow>
        next_race es i q a \<longrightarrow>
        length (reversal_seq es i q) = 1"
      using sing by (simp add: singleton_races_def)
    then show ?thesis using rep race by blast
  qed
  then show "length seq = 1" using seq by simp
qed


text \<open>
  Если корни полны и \<open>dpor_next\<close> не находит кандидата, то процесс с
  допустимым номером не может быть разрешён, бодрствовать и ещё не
  входить в \<open>Done\<close>.
\<close>
lemma dpor_next_none_complete:
  assumes rc: "roots_complete P s Sleep W"
    and none: "dpor_next P s Sleep W Done = None"
    and bound: "p < n_procs P"
  shows "\<not> (enabled P p s \<and> p \<notin> Sleep \<and> p \<notin> Done)"
proof
  assume cand: "enabled P p s \<and> p \<notin> Sleep \<and> p \<notin> Done"
  then have en: "enabled P p s" and awake: "p \<notin> Sleep" and nd: "p \<notin> Done" by simp_all
  have root: "p \<in> wt_roots W" using rc en awake by (simp add: roots_complete_def)
  have "p \<in> set (proc_order P)" using bound by (simp add: proc_order_def)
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
    have "p \<notin> set [q\<leftarrow>proc_order P.
        q \<notin> Done \<and> enabled P q s \<and> q \<notin> Sleep \<and> q \<in> wt_roots W]"
      using empty by simp
    then show False using mem by simp
  qed
  have "dpor_next P s Sleep W Done \<noteq> None"
  proof -
    obtain r rs where
      "[q\<leftarrow>proc_order P.
          q \<notin> Done \<and> enabled P q s \<and> q \<notin> Sleep \<and> q \<in> wt_roots W] = r # rs"
      using nonempty by (cases "[q\<leftarrow>proc_order P.
          q \<notin> Done \<and> enabled P q s \<and> q \<notin> Sleep \<and> q \<in> wt_roots W]") auto
    then show ?thesis by (simp add: dpor_next_def)
  qed
  then show False using none by simp
qed


text \<open>
  Индекс любой пары из \<open>race_items\<close> строго меньше длины списка
  событий: гонки ищутся только среди уже произошедших событий.
\<close>
lemma race_items_index_lt:
  assumes "(i, seq) \<in> set (race_items es q a)"
  shows "i < length es"
  using assms by (auto simp: race_items_def)


text \<open>
  Если ни одна гонка списка не относится к глубине \<open>d\<close>, то
  \<open>insert_races_at\<close> не меняет дерево.
\<close>
lemma insert_races_at_nonlocal:
  assumes "\<forall>r\<in>set rs. fst r \<noteq> d"
  shows "insert_races_at d rs W = W"
  using assms
proof (induct rs arbitrary: W)
  case Nil
  then show ?case by simp
next
  case (Cons r rs)
  have "fst r \<noteq> d" using Cons.prems by simp
  then have "insert_races_at d (r # rs) W = insert_races_at d rs W" by simp
  moreover have "insert_races_at d rs W = W"
    by (rule Cons.hyps) (use Cons.prems in simp)
  ultimately show ?case by simp
qed


text \<open>
  Вставка списка \<open>race_items es q a\<close> на глубине \<open>length es\<close> не меняет
  дерево. Индекс каждой найденной гонки строго меньше длины текущего
  списка событий, поэтому ни одна такая гонка не относится к текущей
  глубине. Эти гонки возвращаются предку; в текущий узел вставляются
  гонки, чей индекс равен длине пути до этого узла.
\<close>
lemma race_items_insert_id:
  "insert_races_at (length es) (race_items es q a) W = W"
proof (rule insert_races_at_nonlocal)
  show "\<forall>r\<in>set (race_items es q a). fst r \<noteq> length es"
  proof (rule ballI)
    fix r
    assume "r \<in> set (race_items es q a)"
    obtain i seq where r: "r = (i, seq)" by (cases r) auto
    have mem: "(i, seq) \<in> set (race_items es q a)" using \<open>r \<in> set (race_items es q a)\<close> r by simp
    have "i < length es" by (rule race_items_index_lt[OF mem])
    then show "fst r \<noteq> length es" using r by simp
  qed
qed


text \<open>
  Если ни один процесс префикса нельзя взять — он выключен или спит, —
  то \<open>sleep_from\<close> по префиксу и хвосту совпадает с \<open>sleep_from\<close> по
  одному хвосту. Поиск пропускает такой префикс.
\<close>
lemma sleep_from_skip_prefix:
  assumes skip: "\<forall>p\<in>set pref. \<not> (enabled P p s \<and> p \<notin> Sleep)"
  shows "sleep_from fuel P s Sleep (pref @ suff) = sleep_from fuel P s Sleep suff"
  using skip
proof (induct pref)
  case Nil
  then show ?case by simp
next
  case (Cons p pref)
  have neg: "\<not> (enabled P p s \<and> p \<notin> Sleep)" using Cons.prems by simp
  have "sleep_from fuel P s Sleep (p # pref @ suff) =
      sleep_from fuel P s Sleep (pref @ suff)"
    by (rule sleep_from_skip[OF neg])
  then have "sleep_from fuel P s Sleep ((p # pref) @ suff) =
      sleep_from fuel P s Sleep (pref @ suff)"
    by simp
  moreover have "sleep_from fuel P s Sleep (pref @ suff) =
      sleep_from fuel P s Sleep suff"
    by (rule Cons.hyps) (use Cons.prems in simp)
  ultimately show ?case by simp
qed


text \<open>
  Воспроизведение пустого пути из начальных часов успешно и возвращает
  пустой список событий, исходное состояние и нулевые часы.
\<close>
lemma replay_clock0_nil:
  "replay P s clock0 0 [] = Some ([], s, clock0)"
  by simp


text \<open>
  Если путь успешно воспроизведён, процесс разрешён и его следующая
  операция равна \<open>a\<close>, то воспроизведение пути с добавленным процессом
  совпадает с расширением событий и часов через \<open>extend_event\<close>.
  Лемма связывает шаг поиска с корректностью часов.
\<close>
lemma extend_event_replay:
  assumes rep: "replay P s0 clock0 0 path = Some (es, s, C)"
    and en: "enabled P p s"
    and np: "next_op P p s = Some a"
  shows "replay P s0 clock0 0 (path @ [p]) =
      Some (fst (extend_event p a es C), exec_op p a s, snd (extend_event p a es C))"
proof -
  have len: "length es = length path"
  proof -
    have "replay P s0 clock0 0 path = Some (es, s, C)" by (rule rep)
    then show ?thesis by (simp add: replay_length)
  qed
  have enop: "enabled_op P p a s" using en np by (simp add: enabled_def)
  have step: "replay P s C (length path) [p] =
      Some ([VcEvent p a (Suc (length path)) (snd (clock_step p a (Suc (length path)) C))],
            exec_op p a s,
            fst (clock_step p a (Suc (length path)) C))"
    using np enop by (simp add: split: prod.splits)
  have app: "replay P s0 clock0 0 (path @ [p]) =
      Some (es @ [VcEvent p a (Suc (length path)) (snd (clock_step p a (Suc (length path)) C))],
            exec_op p a s,
            fst (clock_step p a (Suc (length path)) C))"
  proof -
    have "replay P s0 clock0 0 (path @ [p]) =
        (case replay P s0 clock0 0 path of
           None \<Rightarrow> None
         | Some (es0, s1, C1) \<Rightarrow>
             (case replay P s1 C1 (0 + length path) [p] of
                None \<Rightarrow> None
              | Some (es1, s2, C2) \<Rightarrow> Some (es0 @ es1, s2, C2)))"
      by (rule replay_append)
    then show ?thesis using rep step by simp
  qed
  have ext: "extend_event p a es C =
      (es @ [VcEvent p a (Suc (length es)) (snd (clock_step p a (Suc (length es)) C))],
       fst (clock_step p a (Suc (length es)) C))"
    by (simp add: extend_event_def Let_def split: prod.splits)
  show ?thesis using app ext len by simp
qed


text \<open>
  Успешное полное воспроизведение даёт то же список событий, что и
  \<open>replay0\<close>.
\<close>
lemma replay0_of_replay:
  assumes "replay P s clock0 0 path = Some (es, s', C)"
  shows "replay0 P s path = Some es"
  using assms by (simp add: replay0_def)


text \<open>
  Полнота корней сохраняется при добавлении процесса в сон: условие
  проверяется только для оставшихся бодрствующих процессов.
\<close>
lemma roots_complete_sleep:
  assumes "roots_complete P s Sleep W"
  shows "roots_complete P s (insert q Sleep) W"
  using assms by (auto simp: roots_complete_def)


text \<open>
  Если все обращения списка одиночны, то и после отбора гонок предков
  они остаются одиночными.
\<close>
lemma ancestor_races_singleton:
  assumes "\<forall>seq\<in>snd ` set rs. length seq = 1"
  shows "\<forall>seq\<in>snd ` set (ancestor_races d rs). length seq = 1"
  using assms by (auto simp: ancestor_races_def)


text \<open>Пустое дерево открыто. Начальный вызов поиска стартует с открытого дерева.\<close>
lemma wt_empty_open: "wt_open wt_empty"
  by (rule wt_open_empty)


text \<open>Список \<open>proc_order\<close> не содержит повторов: это отрезок номеров процессов.\<close>
lemma proc_order_distinct: "distinct (proc_order P)"
  by (simp add: proc_order_def)


text \<open>
  Если список разбит как префикс, затем \<open>p\<close>, затем суффикс, \<open>p\<close> не
  входит в префикс, а голова отфильтрованного списка равна \<open>p\<close>, то
  ни один элемент префикса не удовлетворяет фильтру. Иначе голова
  фильтра стояла бы раньше \<open>p\<close>. Лемма нужна, чтобы показать: процессы
  перед выбранным кандидатом нельзя взять.
\<close>
lemma filter_prefix_not_hd:
  assumes split: "xs = pref @ p # suff"
    and no_p: "p \<notin> set pref"
    and nonempty: "filter Q xs \<noteq> []"
    and hd: "hd (filter Q xs) = p"
    and qpref: "q \<in> set pref"
  shows "\<not> Q q"
proof
  assume Qq: "Q q"
  have Qp: "Q p"
  proof -
    have "p \<in> set (filter Q xs)"
    proof -
      have "filter Q xs \<noteq> []" by (rule nonempty)
      then have "hd (filter Q xs) \<in> set (filter Q xs)" by (cases "filter Q xs") simp_all
      then show ?thesis using hd by simp
    qed
    then show ?thesis by simp
  qed
  have filt: "filter Q xs = filter Q pref @ p # filter Q suff"
    using split Qp by simp
  have "filter Q pref \<noteq> []"
  proof
    assume "filter Q pref = []"
    then have "q \<notin> set (filter Q pref)" by simp
    then have "\<not> Q q" using qpref by simp
    then show False using Qq by simp
  qed
  then have "hd (filter Q xs) = hd (filter Q pref)"
    using filt by (cases "filter Q pref") simp_all
  then have "hd (filter Q pref) = p" using hd by simp
  then have "p \<in> set (filter Q pref)"
    using \<open>filter Q pref \<noteq> []\<close> by (cases "filter Q pref") simp_all
  then have "p \<in> set pref" by simp
  then show False using no_p by simp
qed


text \<open>
  Если корни полны и \<open>dpor_next\<close> выбирает процесс \<open>p\<close>, то список ещё
  не обработанных процессов разбивается как префикс, \<open>p\<close> и суффикс,
  причём ни один процесс префикса не является разрешённым и
  бодрствующим. Поиск со множествами сна пропускает этот префикс.
\<close>
lemma dpor_next_split:
  assumes rc: "roots_complete P s Sleep W"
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
      have root: "q \<in> wt_roots W"
      proof -
        have both: "(\<forall>r. enabled P r s \<and> r \<notin> Sleep \<longrightarrow> r \<in> wt_roots W) \<and>
            (\<forall>r. wt_open (wt_child W r))"
          using rc by (simp add: roots_complete_def)
        have "\<forall>r. enabled P r s \<and> r \<notin> Sleep \<longrightarrow> r \<in> wt_roots W"
          using both by (rule conjunct1)
        then show ?thesis using en awake by simp
      qed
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
  Если ни один процесс списка нельзя взять, то \<open>sleep_from\<close> по этому
  списку пуст.
\<close>
lemma sleep_from_no_candidates:
  assumes none: "\<forall>p\<in>set ps. \<not> (enabled P p s \<and> p \<notin> Sleep)"
  shows "sleep_from fuel P s Sleep ps = {}"
  using none
proof (induct ps)
  case Nil
  then show ?case by simp
next
  case (Cons p ps)
  have neg: "\<not> (enabled P p s \<and> p \<notin> Sleep)" using Cons.prems by simp
  have "sleep_from fuel P s Sleep (p # ps) = sleep_from fuel P s Sleep ps"
    by (rule sleep_from_skip[OF neg])
  moreover have "sleep_from fuel P s Sleep ps = {}"
    by (rule Cons.hyps) (use Cons.prems in simp)
  ultimately show ?case by simp
qed


text \<open>
  Если корни полны, \<open>dpor_next\<close> не находит кандидата и \<open>Done\<close>
  содержит только допустимые номера, то среди ещё не обработанных
  процессов нет разрешённого бодрствующего.
\<close>
lemma remaining_no_candidates:
  assumes rc: "roots_complete P s Sleep W"
    and none: "dpor_next P s Sleep W Done = None"
    and sub: "Done \<subseteq> {..<n_procs P}"
  shows "\<forall>p\<in>set [q\<leftarrow>proc_order P. q \<notin> Done]. \<not> (enabled P p s \<and> p \<notin> Sleep)"
proof (rule ballI)
  fix p
  assume "p \<in> set [q\<leftarrow>proc_order P. q \<notin> Done]"
  then have bound: "p < n_procs P" and nd: "p \<notin> Done"
    by (auto simp: proc_order_def)
  have "\<not> (enabled P p s \<and> p \<notin> Sleep \<and> p \<notin> Done)"
    by (rule dpor_next_none_complete[OF rc none bound])
  then show "\<not> (enabled P p s \<and> p \<notin> Sleep)" using nd by simp
qed


text \<open>
  Если список ещё не обработанных процессов разбит как префикс, \<open>p\<close> и
  суффикс, список без повторов и \<open>p\<close> не входит в префикс, то после
  добавления \<open>p\<close> в \<open>Done\<close> остаётся префикс вместе с суффиксом.
  Так цикл переходит к братьям выбранного процесса.
\<close>
lemma filter_insert_done:
  assumes split: "[q\<leftarrow>proc_order P. q \<notin> Done] = pref @ p # suff"
    and no_p: "p \<notin> set pref"
    and dist: "distinct [q\<leftarrow>proc_order P. q \<notin> Done]"
  shows "[q\<leftarrow>proc_order P. q \<notin> insert p Done] = pref @ suff"
proof -
  have rest_dist: "distinct (pref @ p # suff)" using dist split by simp
  have p_suff: "p \<notin> set suff" using rest_dist by simp
  have pref_np: "\<forall>q\<in>set pref. q \<noteq> p" using no_p by auto
  have suff_np: "\<forall>q\<in>set suff. q \<noteq> p" using p_suff by auto
  have left: "[q\<leftarrow>proc_order P. q \<notin> insert p Done] =
      [q\<leftarrow>[r\<leftarrow>proc_order P. r \<notin> Done]. q \<noteq> p]"
  proof -
    have gen: "\<And>xs. [q\<leftarrow>xs. q \<notin> insert p Done] = [q\<leftarrow>[r\<leftarrow>xs. r \<notin> Done]. q \<noteq> p]"
    proof -
      fix xs
      show "[q\<leftarrow>xs. q \<notin> insert p Done] = [q\<leftarrow>[r\<leftarrow>xs. r \<notin> Done]. q \<noteq> p]"
      proof (induct xs)
        case Nil
        then show ?case by simp
      next
        case (Cons r rs)
        show ?case
        proof (cases "r = p")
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
  have "[q\<leftarrow>pref @ p # suff. q \<noteq> p] = pref @ suff"
  proof -
    have "[q\<leftarrow>pref. q \<noteq> p] = pref" using pref_np by (simp add: filter_id_conv)
    moreover have "[q\<leftarrow>suff. q \<noteq> p] = suff" using suff_np by (simp add: filter_id_conv)
    ultimately show ?thesis by simp
  qed
  then show ?thesis using left split by simp
qed


section \<open>Совпадение с поиском со множествами сна при одиночных гонках\<close>

text \<open>
  Если рекурсивный поиск возвращает только одиночные обращения,
  программа имеет только одиночные гонки и текущие события получены
  воспроизведением, то цикл тоже возвращает только одиночные
  обращения. Это нужно, чтобы вставка возвращённых гонок сохраняла
  полноту корней.
\<close>
lemma dpor_loop_races_singleton:
  assumes ih: "\<And>s' Sleep' W' es' C' path' s0'.
      replay P s0' clock0 0 path' = Some (es', s', C') \<Longrightarrow>
      \<forall>seq\<in>snd ` set (snd (dpor_explore fuel P s' Sleep' W' es' C')). length seq = 1"
    and sing: "singleton_races P"
    and rep: "replay P s0 clock0 0 path = Some (es, s, C)"
  shows "\<forall>seq\<in>snd ` set (snd (dpor_loop n fuel P s Sleep W es C Done)). length seq = 1"
  using rep
proof (induct n arbitrary: Sleep W Done)
  case 0
  then show ?case by (simp add: dpor_loop_zero)
next
  case (Suc n)
  show ?case
  proof (cases "dpor_next P s Sleep W Done")
    case None
    then have "dpor_loop (Suc n) fuel P s Sleep W es C Done = ({}, [])"
      by (rule dpor_loop_none)
    then show ?thesis by simp
  next
    case (Some p)
    have en: "enabled P p s" using dpor_next_some_root[OF Some] by simp
    have np: "next_op P p s = Some (the (next_op P p s))"
      using enabled_next_the[OF en] by simp
    let ?a = "the (next_op P p s)"
    let ?found = "race_items es p ?a"
    let ?W1 = "insert_races_at (length es) ?found W"
    let ?child = "extend_event p ?a es C"
    let ?rec = "dpor_explore fuel P (exec_op p ?a s)
        (sleep_update P s ?a Sleep) (wt_child ?W1 p) (fst ?child) (snd ?child)"
    let ?W2 = "insert_races_at (length es) (snd ?rec) ?W1"
    let ?rest = "dpor_loop n fuel P s (insert p Sleep) ?W2 es C (insert p Done)"
    have unfold: "snd (dpor_loop (Suc n) fuel P s Sleep W es C Done) =
        ?found @ ancestor_races (length es) (snd ?rec) @ snd ?rest"
    proof -
      have "dpor_loop (Suc n) fuel P s Sleep W es C Done =
          (let a = the (next_op P p s);
               found = race_items es p a;
               W1 = insert_races_at (length es) found W;
               child = extend_event p a es C;
               rec = dpor_explore fuel P
                       (exec_op p a s)
                       (sleep_update P s a Sleep)
                       (wt_child W1 p)
                       (fst child) (snd child);
               W2 = insert_races_at (length es) (snd rec) W1;
               rest = dpor_loop n fuel P s (insert p Sleep) W2 es C (insert p Done)
           in ((#) p ` fst rec \<union> fst rest,
               found @ ancestor_races (length es) (snd rec) @ snd rest))"
        by (rule dpor_loop_some[OF Some])
      then show ?thesis by (simp add: Let_def)
    qed
    have r0: "replay0 P s0 path = Some es" by (rule replay0_of_replay[OF Suc.prems])
    have found_sing: "\<forall>seq\<in>snd ` set ?found. length seq = 1"
      by (rule race_items_singleton[OF sing r0])
    have child_rep: "replay P s0 clock0 0 (path @ [p]) =
        Some (fst ?child, exec_op p ?a s, snd ?child)"
      by (rule extend_event_replay[OF Suc.prems en np])
    have child_sing: "\<forall>seq\<in>snd ` set (snd ?rec). length seq = 1"
      by (rule ih[OF child_rep])
    have anc_sing: "\<forall>seq\<in>snd ` set (ancestor_races (length es) (snd ?rec)). length seq = 1"
      by (rule ancestor_races_singleton[OF child_sing])
    have rest_sing: "\<forall>seq\<in>snd ` set (snd ?rest). length seq = 1"
      by (rule Suc.hyps[OF Suc.prems])
    have "\<forall>seq\<in>snd ` set (?found @ ancestor_races (length es) (snd ?rec) @ snd ?rest).
        length seq = 1"
      using found_sing anc_sing rest_sing by auto
    then show ?thesis using unfold by simp
  qed
qed


text \<open>
  При одиночных гонках и корректном воспроизведении все обращения,
  которые возвращает \<open>dpor_explore\<close>, имеют длину один.
\<close>
lemma dpor_explore_races_singleton:
  assumes sing: "singleton_races P"
    and rep: "replay P s0 clock0 0 path = Some (es, s, C)"
  shows "\<forall>seq\<in>snd ` set (snd (dpor_explore fuel P s Sleep W es C)). length seq = 1"
  using rep
proof (induct fuel arbitrary: s Sleep W es C path s0)
  case 0
  show ?case
  proof (cases "terminal P s")
    case True
    then show ?thesis by simp
  next
    case False
    then show ?thesis by simp
  qed
next
  case (Suc fuel)
  show ?case
  proof (cases "terminal P s")
    case True
    then show ?thesis by simp
  next
    case False
    have unfold: "dpor_explore (Suc fuel) P s Sleep W es C =
        dpor_loop (n_procs P) fuel P s Sleep (wake_ready P s Sleep W) es C {}"
      using False by simp
    have ih: "\<And>s' Sleep' W' es' C' path' s0'.
        replay P s0' clock0 0 path' = Some (es', s', C') \<Longrightarrow>
        \<forall>seq\<in>snd ` set (snd (dpor_explore fuel P s' Sleep' W' es' C')). length seq = 1"
    proof -
      fix s' Sleep' W' es' C' path' s0'
      assume rep': "replay P s0' clock0 0 path' = Some (es', s', C')"
      show "\<forall>seq\<in>snd ` set (snd (dpor_explore fuel P s' Sleep' W' es' C')). length seq = 1"
        by (rule Suc.hyps[OF rep'])
    qed
    have "\<forall>seq\<in>snd ` set (snd (dpor_loop (n_procs P) fuel P s Sleep
        (wake_ready P s Sleep W) es C {})). length seq = 1"
      by (rule dpor_loop_races_singleton[OF ih sing Suc.prems])
    then show ?thesis using unfold by simp
  qed
qed


text \<open>
  Список процессов из \<open>proc_order\<close>, ещё не входящих в \<open>Done\<close>, не
  содержит повторов.
\<close>
lemma filtered_proc_order_distinct:
  "distinct [q\<leftarrow>proc_order P. q \<notin> Done]"
  using proc_order_distinct by (simp add: distinct_filter)


text \<open>
  Если рекурсивный поиск из открытого дерева совпадает с поиском со
  множествами сна, корни полны, гонки одиночны, события получены
  воспроизведением и счётчик покрывает ещё не обработанные процессы,
  то первая компонента \<open>dpor_loop\<close> совпадает с \<open>sleep_from\<close>.
  Одиночные гонки текущего шага не меняют дерево на текущей глубине,
  ребёнок остаётся открытым, а возвращённые обращения сохраняют
  полноту корней.
\<close>
lemma dpor_loop_eq_sleep:
  assumes ih: "\<And>s' Sleep' W' es' C' path' s0'.
      wt_open W' \<Longrightarrow>
      replay P s0' clock0 0 path' = Some (es', s', C') \<Longrightarrow>
      fst (dpor_explore fuel P s' Sleep' W' es' C') = sleep_explore fuel P s' Sleep'"
    and rc: "roots_complete P s Sleep W"
    and sing: "singleton_races P"
    and rep: "replay P s0 clock0 0 path = Some (es, s, C)"
    and bound: "n_procs P \<le> card Done + n"
    and sub: "Done \<subseteq> {..<n_procs P}"
  shows "fst (dpor_loop n fuel P s Sleep W es C Done) =
      sleep_from fuel P s Sleep [q\<leftarrow>proc_order P. q \<notin> Done]"
  using rc rep bound sub
proof (induct n arbitrary: Sleep W Done)
  case 0
  have prems0: "roots_complete P s Sleep W \<and>
      replay P s0 clock0 0 path = Some (es, s, C) \<and>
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
  have loop0: "fst (dpor_loop 0 fuel P s Sleep W es C Done) = {}"
    by (simp add: dpor_loop_zero)
  have rc0: "roots_complete P s Sleep W" using prems0 by simp
  have sub0: "Done \<subseteq> {..<n_procs P}" using prems0 by simp
  have nocand: "\<forall>p\<in>set [q\<leftarrow>proc_order P. q \<notin> Done]. \<not> (enabled P p s \<and> p \<notin> Sleep)"
    by (rule remaining_no_candidates[OF rc0 none sub0])
  have "sleep_from fuel P s Sleep [q\<leftarrow>proc_order P. q \<notin> Done] = {}"
    by (rule sleep_from_no_candidates[OF nocand])
  then show ?case using loop0 by simp
next
  case (Suc n)
  show ?case
  proof (cases "dpor_next P s Sleep W Done")
    case None
    have loopn: "fst (dpor_loop (Suc n) fuel P s Sleep W es C Done) = {}"
      using None by (simp add: dpor_loop_none)
    have rcS: "roots_complete P s Sleep W" using Suc.prems by simp
    have subS: "Done \<subseteq> {..<n_procs P}" using Suc.prems by simp
    have nocand: "\<forall>p\<in>set [q\<leftarrow>proc_order P. q \<notin> Done]. \<not> (enabled P p s \<and> p \<notin> Sleep)"
      by (rule remaining_no_candidates[OF rcS None subS])
    have "sleep_from fuel P s Sleep [q\<leftarrow>proc_order P. q \<notin> Done] = {}"
      by (rule sleep_from_no_candidates[OF nocand])
    then show ?thesis using loopn by simp
  next
    case (Some p)
    have en: "enabled P p s" and awake: "p \<notin> Sleep" and nd: "p \<notin> Done"
      using dpor_next_some_root[OF Some] by simp_all
    have np: "next_op P p s = Some (the (next_op P p s))"
      using enabled_next_the[OF en] by simp
    let ?a = "the (next_op P p s)"
    let ?found = "race_items es p ?a"
    let ?W1 = "insert_races_at (length es) ?found W"
    let ?child = "extend_event p ?a es C"
    let ?rec = "dpor_explore fuel P (exec_op p ?a s)
        (sleep_update P s ?a Sleep) (wt_child ?W1 p) (fst ?child) (snd ?child)"
    let ?W2 = "insert_races_at (length es) (snd ?rec) ?W1"
    let ?rest = "dpor_loop n fuel P s (insert p Sleep) ?W2 es C (insert p Done)"
    have W1: "?W1 = W" by (rule race_items_insert_id)
    have unfold: "fst (dpor_loop (Suc n) fuel P s Sleep W es C Done) =
        (#) p ` fst ?rec \<union> fst ?rest"
    proof -
      have "dpor_loop (Suc n) fuel P s Sleep W es C Done =
          (let a = the (next_op P p s);
               found = race_items es p a;
               W1 = insert_races_at (length es) found W;
               child = extend_event p a es C;
               rec = dpor_explore fuel P
                       (exec_op p a s)
                       (sleep_update P s a Sleep)
                       (wt_child W1 p)
                       (fst child) (snd child);
               W2 = insert_races_at (length es) (snd rec) W1;
               rest = dpor_loop n fuel P s (insert p Sleep) W2 es C (insert p Done)
           in ((#) p ` fst rec \<union> fst rest,
               found @ ancestor_races (length es) (snd rec) @ snd rest))"
        by (rule dpor_loop_some[OF Some])
      then show ?thesis by (simp add: Let_def)
    qed
    have rcS: "roots_complete P s Sleep W" using Suc.prems by simp
    obtain pref suff where split: "[q\<leftarrow>proc_order P. q \<notin> Done] = pref @ p # suff"
      and skip: "\<forall>q\<in>set pref. \<not> (enabled P q s \<and> q \<notin> Sleep)"
    proof -
      have ex: "\<exists>pref suff.
          [q\<leftarrow>proc_order P. q \<notin> Done] = pref @ p # suff \<and>
          (\<forall>q\<in>set pref. \<not> (enabled P q s \<and> q \<notin> Sleep))"
        by (rule dpor_next_split[OF rcS Some])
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
    have child_open: "wt_open (wt_child ?W1 p)"
    proof -
      have kids: "\<forall>r. wt_open (wt_child W r)"
      proof -
        have both: "(\<forall>r. enabled P r s \<and> r \<notin> Sleep \<longrightarrow> r \<in> wt_roots W) \<and>
            (\<forall>r. wt_open (wt_child W r))"
          using rcS by (simp add: roots_complete_def)
        show ?thesis using both by (rule conjunct2)
      qed
      have "wt_open (wt_child W p)" using kids by simp
      then show ?thesis using W1 by simp
    qed
    have repS: "replay P s0 clock0 0 path = Some (es, s, C)" using Suc.prems by simp
    have child_rep: "replay P s0 clock0 0 (path @ [p]) =
        Some (fst ?child, exec_op p ?a s, snd ?child)"
      by (rule extend_event_replay[OF repS en np])
    have child_eq: "fst ?rec =
        sleep_explore fuel P (exec_op p ?a s) (sleep_update P s ?a Sleep)"
      by (rule ih[OF child_open child_rep])
    have r0: "replay0 P s0 path = Some es" by (rule replay0_of_replay[OF repS])
    have found_sing: "\<forall>seq\<in>snd ` set ?found. length seq = 1"
      by (rule race_items_singleton[OF sing r0])
    have child_sing: "\<forall>seq\<in>snd ` set (snd ?rec). length seq = 1"
      by (rule dpor_explore_races_singleton[OF sing child_rep])
    have rc1: "roots_complete P s Sleep ?W1" using rcS W1 by simp
    have rc2: "roots_complete P s Sleep ?W2"
      by (rule roots_complete_insert_races[OF rc1 child_sing])
    have rc_rest: "roots_complete P s (insert p Sleep) ?W2"
      by (rule roots_complete_sleep[OF rc2])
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
    have rep_rest: "replay P s0 clock0 0 path = Some (es, s, C)" by (rule repS)
    have rest_ih: "fst ?rest =
        sleep_from fuel P s (insert p Sleep) [q\<leftarrow>proc_order P. q \<notin> insert p Done]"
      by (rule Suc.hyps[OF rc_rest rep_rest card_bound sub'])
    have "fst (dpor_loop (Suc n) fuel P s Sleep W es C Done) =
        (#) p ` sleep_explore fuel P (exec_op p ?a s) (sleep_update P s ?a Sleep) \<union>
        sleep_from fuel P s (insert p Sleep) (pref @ suff)"
      using unfold child_eq rest_ih rest_eq by simp
    then show ?thesis using sleep_split by simp
  qed
qed


text \<open>
  Если дерево открыто, программа имеет только одиночные гонки и
  события получены корректным воспроизведением, то первая компонента
  \<open>dpor_explore\<close> совпадает с \<open>sleep_explore\<close>. Подготовка открытого
  дерева даёт полноту корней, после чего применимо равенство циклов.
\<close>
lemma dpor_explore_eq_sleep:
  assumes openW: "wt_open W"
    and sing: "singleton_races P"
    and rep: "replay P s0 clock0 0 path = Some (es, s, C)"
  shows "fst (dpor_explore fuel P s Sleep W es C) = sleep_explore fuel P s Sleep"
  using openW rep
proof (induct fuel arbitrary: s Sleep W es C path s0)
  case 0
  show ?case
  proof (cases "terminal P s")
    case True
    then have "fst (dpor_explore 0 P s Sleep W es C) = {[]}"
      by (rule dpor_explore_terminal)
    moreover have "sleep_explore 0 P s Sleep = {[]}"
      using True by (simp add: sleep_explore_terminal)
    ultimately show ?thesis by simp
  next
    case False
    then have "dpor_explore 0 P s Sleep W es C = ({}, [])" by simp
    moreover have "sleep_explore 0 P s Sleep = {}" using False by simp
    ultimately show ?thesis by simp
  qed
next
  case (Suc fuel)
  show ?case
  proof (cases "terminal P s")
    case True
    then have "fst (dpor_explore (Suc fuel) P s Sleep W es C) = {[]}"
      by (rule dpor_explore_terminal)
    moreover have "sleep_explore (Suc fuel) P s Sleep = {[]}"
      using True by (simp add: sleep_explore_terminal)
    ultimately show ?thesis by simp
  next
    case False
    have openS: "wt_open W" using Suc.prems by simp
    have ready: "roots_complete P s Sleep (wake_ready P s Sleep W)"
      by (rule wake_ready_roots_complete[OF openS])
    have unfold: "dpor_explore (Suc fuel) P s Sleep W es C =
        dpor_loop (n_procs P) fuel P s Sleep (wake_ready P s Sleep W) es C {}"
      using False by simp
    have ih: "\<And>s' Sleep' W' es' C' path' s0'.
        wt_open W' \<Longrightarrow>
        replay P s0' clock0 0 path' = Some (es', s', C') \<Longrightarrow>
        fst (dpor_explore fuel P s' Sleep' W' es' C') = sleep_explore fuel P s' Sleep'"
    proof -
      fix s' Sleep' W' es' C' path' s0'
      assume "wt_open W'" and "replay P s0' clock0 0 path' = Some (es', s', C')"
      then show "fst (dpor_explore fuel P s' Sleep' W' es' C') = sleep_explore fuel P s' Sleep'"
        by (rule Suc.hyps)
    qed
    have repS: "replay P s0 clock0 0 path = Some (es, s, C)" using Suc.prems by simp
    have bound: "n_procs P \<le> card ({}::pid set) + n_procs P" by simp
    have sub: "({}::pid set) \<subseteq> {..<n_procs P}" by simp
    have loop_eq: "fst (dpor_loop (n_procs P) fuel P s Sleep (wake_ready P s Sleep W) es C {}) =
        sleep_from fuel P s Sleep [q\<leftarrow>proc_order P. q \<notin> {}]"
      by (rule dpor_loop_eq_sleep[OF ih ready sing repS bound sub])
    have filt: "[q\<leftarrow>proc_order P. q \<notin> {}] = proc_order P" by simp
    have "fst (dpor_explore (Suc fuel) P s Sleep W es C) =
        sleep_from fuel P s Sleep (proc_order P)"
      using unfold loop_eq filt by simp
    moreover have "sleep_explore (Suc fuel) P s Sleep = sleep_from fuel P s Sleep (proc_order P)"
      using False by simp
    ultimately show ?thesis by simp
  qed
qed


text \<open>
  Если программа имеет только одиночные гонки, то \<open>dpor_search\<close>
  покрывает каждый класс Мазуркевича, чей максимальный прогон
  укладывается в топливо. Начальное дерево открыто, поиск совпадает
  с поиском со множествами сна, а тот уже покрывает такие классы.
\<close>
theorem dpor_search_covers_singleton:
  assumes sing: "singleton_races P"
    and fuel: "length w \<le> fuel"
    and max: "maximal_run P s w"
  shows "\<exists>w'. w' \<in> dpor_search fuel P s \<and> trace_equiv P s w w'"
proof -
  have rep: "replay P s clock0 0 [] = Some ([], s, clock0)"
    by (rule replay_clock0_nil)
  have eq: "fst (dpor_explore fuel P s {} wt_empty [] clock0) = sleep_explore fuel P s {}"
    by (rule dpor_explore_eq_sleep[OF wt_empty_open sing rep])
  have "\<exists>w'. w' \<in> sleep_explore fuel P s {} \<and> trace_equiv P s w w'"
    by (rule sleep_explore_covers[OF max fuel])
  then obtain w' where mem: "w' \<in> sleep_explore fuel P s {}" and eqv: "trace_equiv P s w w'"
    by blast
  have "w' \<in> dpor_search fuel P s"
    using mem eq by (simp add: dpor_search_def)
  then show ?thesis using eqv by blast
qed

end
