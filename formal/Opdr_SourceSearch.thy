theory Opdr_SourceSearch
  imports Opdr_Cover
begin

text \<open>
  Source-set search for the acyclic sequential-consistency fragment.
  At each state the explorer follows only processes from a supplied source
  set. If that set is a source set at every reachable state, the search
  still meets every Mazurkiewicz class. Race reversal lemmas record why a
  conflicting pair is dependent and why an intervening non-happens-before
  event is independent of the earlier race event.
\<close>

text \<open>
  Структура файла. Сначала леммы о гонках и последовательностях
  разворота: конфликтующая пара зависима, промежуточное событие без
  happens-before независимо от раннего события гонки, а голова разворота
  определяется списком \<open>notdep_indices\<close>. Затем лемма \<open>source_set_ex_head\<close>
  извлекает из исходного множества голову эквивалентного максимального
  запуска. Далее функция \<open>source_dfs\<close> ищет в глубину, следуя только
  процессам из заданного источника. В конце доказывается покрытие: если
  источник является исходным множеством в каждом состоянии, поиск
  встречает представителя каждого класса Мазуркевича, длина которого
  укладывается в топливо.
\<close>

section \<open>Гонки и последовательности разворота\<close>

text \<open>
  Если события с индексами \<open>i\<close> и \<open>j\<close> образуют гонку, их операции
  зависимы. Лемма следует из того, что гонка требует конфликта, и нужна,
  чтобы гоночную пару нельзя было переставить как независимые шаги.
\<close>
lemma races_imp_dependent:
  assumes "races es i j"
  shows "\<not> independent_ops (ev_op (es ! i)) (ev_op (es ! j))"
  using races_imp_conflict[OF assms] by (simp add: independent_ops_def)

text \<open>
  Соседняя гонка даёт зависимые шаги: процессы различны, а операции
  конфликтуют. Лемма нужна, чтобы соседнюю гонку нельзя было считать
  смежным независимым обменом.
\<close>
lemma races_consecutive_dependent:
  assumes "races es i (Suc i)"
  shows "\<not> independent_steps (ev_pid (es ! i)) (ev_op (es ! i))
           (ev_pid (es ! Suc i)) (ev_op (es ! Suc i))"
  using assms races_imp_diff_pid races_imp_dependent
  by (simp add: independent_steps_def)

text \<open>
  Если между событиями гонки \<open>i\<close> и \<open>j\<close> стоит событие \<open>k\<close>, которое не
  связано happens-before с событием \<open>i\<close>, то шаги \<open>i\<close> и \<open>k\<close> независимы.
  Лемма нужна при построении разворота: события, не зависящие от ранней
  гонки, можно переставлять относительно неё.
\<close>
lemma notdep_before_race_independent:
  assumes race: "races es i j"
    and ik: "i < k" and kj: "k < j"
    and nhb: "\<not> hb es i k"
  shows "independent_steps (ev_pid (es ! i)) (ev_op (es ! i))
           (ev_pid (es ! k)) (ev_op (es ! k))"
proof -
  have jlen: "j < length es" using race by (rule races_bounds[THEN conjunct2])
  have klen: "k < length es" using kj jlen by simp
  have "ev_pid (es ! i) \<noteq> ev_pid (es ! k) \<and>
        independent_ops (ev_op (es ! i)) (ev_op (es ! k))"
    by (rule not_hb_imp_independent_events[OF ik klen nhb])
  then show ?thesis by (simp add: independent_steps_def)
qed

text \<open>
  Если после индекса \<open>i\<close> нет событий, не связанных happens-before с
  \<open>i\<close>, последовательность разворота состоит из одного процесса \<open>q\<close>.
  Лемма нужна для случая, когда разворот не содержит промежуточных
  независимых событий.
\<close>
lemma reversal_seq_nil_notdep:
  assumes "notdep_indices es i = []"
  shows "reversal_seq es i q = [q]"
  using assms by (simp add: reversal_seq_def)

text \<open>
  Если список независимых индексов начинается с \<open>k\<close>, голова
  последовательности разворота — процесс события \<open>k\<close>. Лемма нужна,
  чтобы связать первый шаг разворота с конкретным событием трассы.
\<close>
lemma reversal_seq_hd_notdep:
  assumes "notdep_indices es i = k # ks"
  shows "hd (reversal_seq es i q) = ev_pid (es ! k)"
  using assms by (simp add: reversal_seq_def)

text \<open>
  Если \<open>S\<close> — исходное множество и \<open>w\<close> — непустой максимальный запуск,
  то существует эквивалентный непустой запуск с головой из \<open>S\<close>.
  Лемма переносит определение исходного множества на максимальные
  запуски и нужна шагу покрытия поиска по источнику.
\<close>
lemma source_set_ex_head:
  assumes src: "source_set P s S"
    and max: "maximal_run P s w"
    and nonempty: "w \<noteq> []"
  shows "\<exists>q \<in> S. \<exists>w'. trace_equiv P s w w' \<and> w' \<noteq> [] \<and> hd w' = q"
proof -
  obtain sf where "run P s w = Some sf" using max by (auto simp: maximal_run_def)
  then have "run P s w \<noteq> None" by simp
  then show ?thesis using src nonempty by (auto simp: source_set_def)
qed

section \<open>Поиск по исходному множеству\<close>

text \<open>
  Функция \<open>source_dfs\<close> ищет в глубину с ограничением топлива. Из
  терминального состояния возвращается пустой запуск. Иначе поиск
  объединяет продолжения всех разрешённых процессов, которые входят в
  источник \<open>Src s\<close>. Множества сна здесь нет: отсечение идёт только по
  исходному множеству. Функция нужна, чтобы показать покрытие одними
  исходными множествами, без сна.
\<close>
fun source_dfs :: "nat \<Rightarrow> program \<Rightarrow> state \<Rightarrow> (state \<Rightarrow> pid set) \<Rightarrow> pid list set" where
  "source_dfs 0 P s Src =
     (if terminal P s then {[]} else {})"
| "source_dfs (Suc fuel) P s Src =
     (if terminal P s then {[]}
      else \<Union>p \<in> {p. p < n_procs P \<and> enabled P p s \<and> p \<in> Src s}.
             (#) p ` source_dfs fuel P (exec_op p (the (next_op P p s)) s) Src)"

text \<open>
  Группа лемм, разворачивающих \<open>source_dfs\<close> в терминальном и
  нулевом случаях. Они нужны как базовые случаи индукции по топливу.
\<close>

text \<open>
  Из терминального состояния \<open>source_dfs\<close> при любом топливе возвращает
  только пустой запуск.
\<close>
lemma source_dfs_terminal:
  assumes "terminal P s"
  shows "source_dfs fuel P s Src = {[]}"
  by (cases fuel) (simp_all add: assms)

text \<open>
  При нулевом топливе из нетерминального состояния \<open>source_dfs\<close>
  ничего не находит.
\<close>
lemma source_dfs_nonterminal_zero:
  assumes "\<not> terminal P s"
  shows "source_dfs 0 P s Src = {}"
  using assms by simp

text \<open>
  Если процесс разрешён, входит в источник, состояние не терминально и
  хвост найден дочерним поиском, то последовательность \<open>p # v\<close>
  принадлежит родительскому поиску. Лемма нужна, чтобы собирать
  покрытие из дочернего свидетеля.
\<close>
lemma source_dfs_mem:
  assumes en: "enabled P p s"
    and src: "p \<in> Src s"
    and mem: "v \<in> source_dfs fuel P (exec_op p (the (next_op P p s)) s) Src"
    and nt: "\<not> terminal P s"
  shows "p # v \<in> source_dfs (Suc fuel) P s Src"
proof -
  have bound: "p < n_procs P" by (rule enabled_imp_pid_bound[OF en])
  have "p # v \<in> (#) p ` source_dfs fuel P (exec_op p (the (next_op P p s)) s) Src"
    using mem by simp
  then have "p # v \<in>
      (\<Union>q \<in> {q. q < n_procs P \<and> enabled P q s \<and> q \<in> Src s}.
         (#) q ` source_dfs fuel P (exec_op q (the (next_op P q s)) s) Src)"
    using bound en src by blast
  then show ?thesis using nt by simp
qed

text \<open>
  Всякая последовательность, найденная \<open>source_dfs\<close>, является успешным
  запуском. Лемма нужна, чтобы результаты поиска имели семантический
  смысл.
\<close>
lemma source_dfs_run:
  assumes "w \<in> source_dfs fuel P s Src"
  shows "run P s w \<noteq> None"
  using assms
proof (induct fuel arbitrary: P s Src w)
  case (0 P s Src w)
  then show ?case by (cases "terminal P s") auto
next
  case (Suc fuel P s Src w)
  show ?case
  proof (cases "terminal P s")
    case True
    then have "w = []" using Suc.prems by simp
    then show ?thesis by simp
  next
    case False
    have "w \<in> (\<Union>p \<in> {p. p < n_procs P \<and> enabled P p s \<and> p \<in> Src s}.
             (#) p ` source_dfs fuel P (exec_op p (the (next_op P p s)) s) Src)"
      using Suc.prems False by simp
    then obtain p v where w: "w = p # v"
      and en: "enabled P p s"
      and child: "v \<in> source_dfs fuel P (exec_op p (the (next_op P p s)) s) Src"
      by blast
    have step: "step P p s = Some (exec_op p (the (next_op P p s)) s)"
      using enabled_next_the[OF en] by simp
    have "run P (exec_op p (the (next_op P p s)) s) v \<noteq> None"
      by (rule Suc.hyps[OF child])
    then show ?thesis using w step by simp
  qed
qed

text \<open>
  Всякая последовательность, найденная \<open>source_dfs\<close>, является
  максимальным запуском. Лемма нужна, чтобы поиск возвращал полные
  исполнения, а не оборванные префиксы.
\<close>
lemma source_dfs_maximal:
  assumes "w \<in> source_dfs fuel P s Src"
  shows "maximal_run P s w"
  using assms
proof (induct fuel arbitrary: P s Src w)
  case (0 P s Src w)
  then show ?case
    by (cases "terminal P s") (auto simp: maximal_run_def)
next
  case (Suc fuel P s Src w)
  show ?case
  proof (cases "terminal P s")
    case True
    then have "w = []" using Suc.prems by simp
    then show ?thesis using True by (simp add: maximal_run_def)
  next
    case False
    have "w \<in> (\<Union>p \<in> {p. p < n_procs P \<and> enabled P p s \<and> p \<in> Src s}.
             (#) p ` source_dfs fuel P (exec_op p (the (next_op P p s)) s) Src)"
      using Suc.prems False by simp
    then obtain p v where w: "w = p # v"
      and en: "enabled P p s"
      and child: "v \<in> source_dfs fuel P (exec_op p (the (next_op P p s)) s) Src"
      by blast
    have child_max: "maximal_run P (exec_op p (the (next_op P p s)) s) v"
      by (rule Suc.hyps[OF child])
    obtain sf where run_child: "run P (exec_op p (the (next_op P p s)) s) v = Some sf"
      and fin: "terminal P sf"
      using child_max by (auto simp: maximal_run_def)
    have step: "step P p s = Some (exec_op p (the (next_op P p s)) s)"
      using enabled_next_the[OF en] by simp
    have "run P s (p # v) = Some sf" using step run_child by simp
    then show ?thesis using w fin by (simp add: maximal_run_def)
  qed
qed

section \<open>Покрытие классов Мазуркевича\<close>

text \<open>
  Если источник является исходным множеством в каждом состоянии, длина
  максимального запуска укладывается в топливо, то поиск находит
  эквивалентный запуск. Лемма — основное покрытие поиска по источнику:
  на каждом шаге исходное множество даёт голову эквивалентного
  продолжения, после чего применяется индукция по топливу.
\<close>
lemma source_dfs_covers:
  assumes src: "\<forall>s'. source_set P s' (Src s')"
    and fuel: "length w \<le> fuel"
    and max: "maximal_run P s w"
  shows "\<exists>w'. w' \<in> source_dfs fuel P s Src \<and> trace_equiv P s w w'"
proof -
  have gen: "\<forall>s w. length w \<le> fuel \<longrightarrow> maximal_run P s w \<longrightarrow>
      (\<exists>w'. w' \<in> source_dfs fuel P s Src \<and> trace_equiv P s w w')"
    for fuel
  proof (induct fuel)
    case 0
    show ?case
    proof (intro allI impI)
      fix s w
      assume fuel0: "length w \<le> 0"
        and max0: "maximal_run P s w"
      have wnil: "w = []" using fuel0 by simp
      have "terminal P s" using max0 wnil by (simp add: maximal_run_def terminal_def)
      have mem0: "[] \<in> source_dfs 0 P s Src"
        using \<open>terminal P s\<close> by (simp add: source_dfs_terminal)
      show "\<exists>w'. w' \<in> source_dfs 0 P s Src \<and> trace_equiv P s w w'"
      proof (rule exI[where x = "[]"])
        show "[] \<in> source_dfs 0 P s Src \<and> trace_equiv P s w []"
          using mem0 wnil trace_equiv_refl by simp
      qed
    qed
  next
    case (Suc fuel)
    show ?case
    proof (intro allI impI)
      fix s w
      assume fuelS: "length w \<le> Suc fuel"
        and maxS: "maximal_run P s w"
      show "\<exists>w'. w' \<in> source_dfs (Suc fuel) P s Src \<and> trace_equiv P s w w'"
      proof (cases "terminal P s")
        case True
        then have wnil: "w = []" using maxS by (simp add: terminal_maximal_nil)
        have memS: "[] \<in> source_dfs (Suc fuel) P s Src"
          using True by (simp add: source_dfs_terminal)
        show ?thesis
        proof (rule exI[where x = "[]"])
          show "[] \<in> source_dfs (Suc fuel) P s Src \<and> trace_equiv P s w []"
            using memS wnil trace_equiv_refl by simp
        qed
      next
        case False
        obtain p rest where w: "w = p # rest"
          using maxS False by (cases w) (auto simp: maximal_run_def terminal_def)
        have src_s: "source_set P s (Src s)" using src by simp
        have nonempty: "w \<noteq> []" using w by simp
        obtain q w' where qS: "q \<in> Src s"
          and eqv: "trace_equiv P s w w'"
          and w'ne: "w' \<noteq> []"
          and hd: "hd w' = q"
          using source_set_ex_head[OF src_s maxS nonempty] by blast
        have max': "maximal_run P s w'"
          by (rule trace_equiv_maximal[OF maxS eqv])
        obtain rest' where w': "w' = q # rest'"
          using w'ne hd by (cases w') auto
        have enq: "enabled P q s" using maximal_run_step[OF max'[unfolded w']] by simp
        have step: "step P q s = Some (exec_op q (the (next_op P q s)) s)"
          using enabled_next_the[OF enq] by simp
        have len_eq: "length w' = length w" using trace_equiv_length[OF eqv] by simp
        have fuel_child: "length rest' \<le> fuel"
          using fuelS len_eq w' by simp
        have max_child: "maximal_run P (exec_op q (the (next_op P q s)) s) rest'"
          using maximal_run_step[OF max'[unfolded w']] by simp
        have ih: "\<exists>v. v \<in> source_dfs fuel P
              (exec_op q (the (next_op P q s)) s) Src \<and>
            trace_equiv P (exec_op q (the (next_op P q s)) s) rest' v"
          using Suc.hyps fuel_child max_child by blast
        obtain v where child_mem: "v \<in> source_dfs fuel P
            (exec_op q (the (next_op P q s)) s) Src"
          and child_eqv: "trace_equiv P (exec_op q (the (next_op P q s)) s) rest' v"
          using ih by blast
        have mem: "q # v \<in> source_dfs (Suc fuel) P s Src"
          by (rule source_dfs_mem[OF enq qS child_mem False])
        have eqv_child: "trace_equiv P s (q # rest') (q # v)"
          by (rule trace_equiv_cons[OF step child_eqv])
        have whole: "trace_equiv P s w (q # v)"
        proof -
          have "trace_equiv P s w' (q # v)" using eqv_child w' by simp
          then show ?thesis by (rule trace_equiv_trans[OF eqv])
        qed
        show ?thesis
        proof (rule exI[where x = "q # v"])
          show "q # v \<in> source_dfs (Suc fuel) P s Src \<and> trace_equiv P s w (q # v)"
            using mem whole by simp
        qed
      qed
    qed
  qed
  show ?thesis using gen fuel max by blast
qed

text \<open>
  Поиск, источником которого служит множество всех разрешённых процессов,
  покрывает каждый максимальный запуск, длина которого укладывается в
  топливо. Теорема следует из того, что разрешённые процессы образуют
  исходное множество в каждом состоянии.
\<close>
theorem source_dfs_covers_enabled:
  assumes fuel: "length w \<le> fuel"
    and max: "maximal_run P s w"
  shows "\<exists>w'. w' \<in> source_dfs fuel P s (\<lambda>s'. {p. enabled P p s'}) \<and>
              trace_equiv P s w w'"
proof -
  have "\<forall>s'. source_set P s' {p. enabled P p s'}"
    by (simp add: enabled_source_set)
  then show ?thesis
    by (rule source_dfs_covers[OF _ fuel max])
qed

text \<open>
  Для программы без переходов достаточно топлива, не меньшего числа
  оставшихся инструкций: поиск по источнику покрывает каждый
  максимальный запуск. Следствие снимает явное ограничение на длину
  запуска, заменяя его оценкой \<open>jump_free_run_bounded\<close>.
\<close>
corollary source_dfs_covers_jump_free:
  assumes jf: "jump_free P"
    and pc: "\<forall>q < n_procs P. pc_of s q \<le> length (code P q)"
    and src: "\<forall>s'. source_set P s' (Src s')"
    and fuel: "rem_steps P s \<le> fuel"
    and max: "maximal_run P s w"
  shows "\<exists>w'. w' \<in> source_dfs fuel P s Src \<and> trace_equiv P s w w'"
proof -
  obtain sf where run: "run P s w = Some sf"
    using max by (auto simp: maximal_run_def)
  have "length w \<le> rem_steps P s"
    by (rule jump_free_run_bounded[OF jf run pc])
  then have "length w \<le> fuel" using fuel by simp
  then show ?thesis by (rule source_dfs_covers[OF src _ max])
qed

end
