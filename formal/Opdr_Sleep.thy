theory Opdr_Sleep
  imports Opdr_Traces
begin

text \<open>
  Sleep sets follow \<open>update_sleep\<close> in \<open>src/main.rs\<close>.
  After process \<open>p\<close> executes operation \<open>a\<close>, a sleeping process \<open>q\<close> stays
  asleep when it has no next operation, or when its next operation is
  independent of \<open>a\<close>. The next operation is read in the state before the
  step, which is the program counter used by the checker.
\<close>

text \<open>
  Теория задаёт обновление sleep set и показывает, что отложенный процесс
  независим от только что исполненного шага. Поэтому ветвь, где спящий
  процесс исполняется сразу после этого шага, эквивалентна ветви, где он
  был выбран раньше.
\<close>

text \<open>
  \<open>sleep_update\<close> оставляет процесс спящим, если у него нет следующей
  операции или его следующая операция независима от только что исполненной.
  Конфликтующий процесс просыпается.
\<close>
definition sleep_update :: "program \<Rightarrow> state \<Rightarrow> op \<Rightarrow> pid set \<Rightarrow> pid set" where
  "sleep_update P s a Sleep =
     {q \<in> Sleep.
        case next_op P q s of
          None \<Rightarrow> True
        | Some b \<Rightarrow> independent_ops b a}"

text \<open>Обновление только сужает sleep set: новые процессы в него не добавляются.\<close>
lemma sleep_update_subset:
  "sleep_update P s a Sleep \<subseteq> Sleep"
  by (auto simp: sleep_update_def)

text \<open>Пустой sleep set остаётся пустым.\<close>
lemma sleep_update_empty:
  "sleep_update P s a {} = {}"
  by (simp add: sleep_update_def)

text \<open>Обновление монотонно по исходному sleep set.\<close>
lemma sleep_update_mono:
  assumes "Sleep \<subseteq> Sleep'"
  shows "sleep_update P s a Sleep \<subseteq> sleep_update P s a Sleep'"
  using assms by (auto simp: sleep_update_def)

text \<open>Завершённый спящий процесс остаётся спящим.\<close>
lemma sleep_update_finished:
  assumes "q \<in> Sleep" and "next_op P q s = None"
  shows "q \<in> sleep_update P s a Sleep"
  using assms by (simp add: sleep_update_def)

text \<open>
  Если процесс остался спящим и у него есть следующая операция, эта операция
  независима от только что исполненной.
\<close>
lemma sleep_update_independent:
  assumes "q \<in> sleep_update P s a Sleep"
    and "next_op P q s = Some b"
  shows "independent_ops b a"
  using assms by (simp add: sleep_update_def)

text \<open>Конфликтующий спящий процесс просыпается.\<close>
lemma sleep_update_wakes_conflict:
  assumes "q \<in> Sleep"
    and "next_op P q s = Some b"
    and "conflict b a"
  shows "q \<notin> sleep_update P s a Sleep"
  using assms by (simp add: sleep_update_def independent_ops_def)

text \<open>Независимый спящий процесс остаётся спящим.\<close>
lemma sleep_update_keeps_independent:
  assumes "q \<in> Sleep"
    and "next_op P q s = Some b"
    and "independent_ops b a"
  shows "q \<in> sleep_update P s a Sleep"
  using assms by (simp add: sleep_update_def)

text \<open>
  Отложенный процесс и только что исполненный шаг независимы как шаги:
  процессы различны, операции независимы.
\<close>
lemma sleep_postpones_independent:
  assumes sleep: "q \<in> sleep_update P s a Sleep"
    and np: "next_op P p s = Some a"
    and nq: "next_op P q s = Some b"
    and pq: "p \<noteq> q"
  shows "independent_steps p a q b"
proof -
  have "independent_ops b a"
    by (rule sleep_update_independent[OF sleep nq])
  then have "independent_ops a b"
    by (rule independent_ops_sym)
  then show ?thesis using pq by (simp add: independent_steps_def)
qed

text \<open>
  После шага процесса \<open>p\<close> следующая операция другого процесса не меняется.
\<close>
lemma sleep_next_op_after:
  assumes pq: "p \<noteq> q"
    and np: "next_op P p s = Some a"
  shows "next_op P q (exec_op p a s) = next_op P q s"
  using pq np by (simp add: next_op_frame)

text \<open>
  Отложенный разрешённый процесс остаётся разрешённым после независимого шага.
\<close>
lemma sleep_enabled_after:
  assumes sleep: "q \<in> sleep_update P s a Sleep"
    and np: "next_op P p s = Some a"
    and nq: "next_op P q s = Some b"
    and pq: "p \<noteq> q"
    and enq: "enabled P q s"
  shows "enabled P q (exec_op p a s)"
proof -
  have ind: "independent_ops a b"
    using sleep_postpones_independent[OF sleep np nq pq]
    by (simp add: independent_steps_def)
  have qp: "q \<noteq> p" using pq by simp
  show ?thesis
    by (rule enabled_frame[OF qp ind np nq enq])
qed

text \<open>
  Ромб для отложенного процесса: шаг спящего процесса и только что
  исполненный шаг можно поменять местами.
\<close>
theorem sleep_diamond:
  assumes sleep: "q \<in> sleep_update P s a Sleep"
    and np: "next_op P p s = Some a"
    and nq: "next_op P q s = Some b"
    and pq: "p \<noteq> q"
    and enp: "enabled P p s"
    and enq: "enabled P q s"
  shows "enabled P q (exec_op p a s) \<and>
         enabled P p (exec_op q b s) \<and>
         exec_op q b (exec_op p a s) = exec_op p a (exec_op q b s)"
proof -
  have ind: "independent_ops a b"
    using sleep_postpones_independent[OF sleep np nq pq]
    by (simp add: independent_steps_def)
  show ?thesis
    by (rule diamond[OF pq np nq enp enq ind])
qed

text \<open>
  Пара \<open>[p, q]\<close>, где \<open>q\<close> остался спящим после \<open>p\<close>, допускает соседнюю
  перестановку.
\<close>
theorem sleep_swap:
  assumes sleep: "q \<in> sleep_update P s a Sleep"
    and np: "next_op P p s = Some a"
    and nq: "next_op P q s = Some b"
    and pq: "p \<noteq> q"
    and enp: "enabled P p s"
    and enq: "enabled P q s"
  shows "adjacent_swap P s [p, q] [q, p]"
proof -
  have ind: "independent_steps p a q b"
    by (rule sleep_postpones_independent[OF sleep np nq pq])
  have "adjacent_swap P s ([] @ [p, q] @ []) ([] @ [q, p] @ [])"
  proof (rule adjacent_swap.swap)
    show "run P s [] = Some s" by simp
    show "next_op P p s = Some a" by (rule np)
    show "next_op P q s = Some b" by (rule nq)
    show "independent_steps p a q b" by (rule ind)
    show "enabled P p s" by (rule enp)
    show "enabled P q s" by (rule enq)
  qed
  then show ?thesis by simp
qed

text \<open>
  Такая перестановка даёт эквивалентность трасс \<open>[p, q]\<close> и \<open>[q, p]\<close>.
\<close>
theorem sleep_swap_trace_equiv:
  assumes sleep: "q \<in> sleep_update P s a Sleep"
    and np: "next_op P p s = Some a"
    and nq: "next_op P q s = Some b"
    and pq: "p \<noteq> q"
    and enp: "enabled P p s"
    and enq: "enabled P q s"
  shows "trace_equiv P s [p, q] [q, p]"
proof -
  have adj: "adjacent_swap P s [p, q] [q, p]"
    by (rule sleep_swap[OF sleep np nq pq enp enq])
  show ?thesis
    unfolding trace_equiv_def
    by (rule r_into_rtranclp[where r = "adjacent_swap P s", OF adj])
qed

text \<open>
  Переставленные запуски отложенной пары дают одно конечное состояние.
\<close>
theorem sleep_swap_same_outcome:
  assumes sleep: "q \<in> sleep_update P s a Sleep"
    and np: "next_op P p s = Some a"
    and nq: "next_op P q s = Some b"
    and pq: "p \<noteq> q"
    and enp: "enabled P p s"
    and enq: "enabled P q s"
    and run_pq: "run P s [p, q] = Some sf"
  shows "run P s [q, p] = Some sf"
proof -
  have "adjacent_swap P s [p, q] [q, p]"
    by (rule sleep_swap[OF sleep np nq pq enp enq])
  then show ?thesis using run_pq by (rule adjacent_swap_run)
qed

text \<open>
  If \<open>q\<close> stays asleep after \<open>p\<close>, the continuation that executes \<open>q\<close>
  immediately is Mazurkiewicz-equivalent to the continuation that executes
  \<open>q\<close> before \<open>p\<close>. Exploring only non-sleeping processes therefore does not
  lose this pair: the swapped order belongs to the branch that chose \<open>q\<close>
  earlier.
\<close>

text \<open>
  Если \<open>q\<close> остался спящим после \<open>p\<close>, продолжение \<open>w @ [p, q] @ v\<close>
  эквивалентно продолжению \<open>w @ [q, p] @ v\<close>. Поиск, который не выбирает
  спящий процесс, не теряет этот класс: переставленный порядок принадлежит
  ветви, где \<open>q\<close> был выбран раньше.
\<close>
theorem sleep_postponed_continuation:
  assumes run_w: "run P s0 w = Some s"
    and sleep: "q \<in> sleep_update P s a Sleep"
    and np: "next_op P p s = Some a"
    and nq: "next_op P q s = Some b"
    and pq: "p \<noteq> q"
    and enp: "enabled P p s"
    and enq: "enabled P q s"
  shows "trace_equiv P s0 (w @ [p, q] @ v) (w @ [q, p] @ v)"
proof -
  have ind: "independent_steps p a q b"
    by (rule sleep_postpones_independent[OF sleep np nq pq])
  have adj: "adjacent_swap P s0 (w @ [p, q] @ v) (w @ [q, p] @ v)"
  proof (rule adjacent_swap.swap)
    show "run P s0 w = Some s" by (rule run_w)
    show "next_op P p s = Some a" by (rule np)
    show "next_op P q s = Some b" by (rule nq)
    show "independent_steps p a q b" by (rule ind)
    show "enabled P p s" by (rule enp)
    show "enabled P q s" by (rule enq)
  qed
  show ?thesis
    unfolding trace_equiv_def
    by (rule r_into_rtranclp[where r = "adjacent_swap P s0", OF adj])
qed

text \<open>
  Отложенное продолжение и его перестановка дают одно конечное состояние.
\<close>
theorem sleep_postponed_same_outcome:
  assumes run_w: "run P s0 w = Some s"
    and sleep: "q \<in> sleep_update P s a Sleep"
    and np: "next_op P p s = Some a"
    and nq: "next_op P q s = Some b"
    and pq: "p \<noteq> q"
    and enp: "enabled P p s"
    and enq: "enabled P q s"
    and run_pq: "run P s0 (w @ [p, q] @ v) = Some sf"
  shows "run P s0 (w @ [q, p] @ v) = Some sf"
proof -
  have "trace_equiv P s0 (w @ [p, q] @ v) (w @ [q, p] @ v)"
    by (rule sleep_postponed_continuation[OF run_w sleep np nq pq enp enq])
  then show ?thesis using run_pq by (rule trace_equiv_same_outcome)
qed

end
