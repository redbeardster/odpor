theory Opdr_Examples
  imports Opdr_Traces
begin

text \<open>
  Small executable checks that the formal semantics matches the intended
  SC behaviour of the checker on tiny programs.
\<close>

text \<open>
  Небольшие исполнимые проверки семантики SC: независимые записи и чтения
  коммутируют, конфликтующие записи дают разные исходы, независимая пара
  допускает соседнюю перестановку.
\<close>

text \<open>
  Два процесса пишут в разные ячейки. Эти записи независимы.
\<close>
definition prog_two_writes :: program where
  "prog_two_writes =
     \<lparr> n_procs = 2,
       n_vars = 2,
       n_regs = 1,
       n_mutexes = 0,
       code = (\<lambda>p. if p = 0 then [WriteConst 0 1]
                   else if p = 1 then [WriteConst 1 1]
                   else []) \<rparr>"

text \<open>
  Два процесса пишут разные значения в одну ячейку. Порядок записей меняет
  конечную память.
\<close>
definition prog_racy_writes :: program where
  "prog_racy_writes =
     \<lparr> n_procs = 2,
       n_vars = 1,
       n_regs = 1,
       n_mutexes = 0,
       code = (\<lambda>p. if p = 0 then [WriteConst 0 1]
                   else if p = 1 then [WriteConst 0 2]
                   else []) \<rparr>"

text \<open>
  Два процесса читают одну ячейку. Чтения независимы и коммутируют.
\<close>
definition prog_two_reads :: program where
  "prog_two_reads =
     \<lparr> n_procs = 2,
       n_vars = 1,
       n_regs = 1,
       n_mutexes = 0,
       code = (\<lambda>p. if p < 2 then [Read 0 0] else []) \<rparr>"

text \<open>
  Условная запись в функцию совпадает с обновлением функции. Лемма упрощает
  вычисление конечных состояний примеров.
\<close>
lemma collapse_upd:
  "(\<lambda>a. if a = x then v else f a) = f(x := v)"
  by (rule ext) simp

text \<open>Записи в разные ячейки независимы.\<close>
lemma two_writes_independent:
  "independent_ops (WriteConst 0 1) (WriteConst 1 1)"
  by (simp add: independent_ops_def conflict_def)

text \<open>Записи разных значений в одну ячейку зависимы.\<close>
lemma racy_writes_dependent:
  "\<not> independent_ops (WriteConst 0 1) (WriteConst 0 2)"
  by (simp add: independent_ops_def conflict_def)

text \<open>Два чтения одной ячейки независимы.\<close>
lemma two_reads_independent:
  "independent_ops (Read 0 0) (Read 0 0)"
  by (simp add: independent_ops_def conflict_def)

text \<open>Независимые записи дают одно конечное состояние в обоих порядках.\<close>
lemma two_writes_commute:
  "run prog_two_writes initial_state [0, 1] =
   run prog_two_writes initial_state [1, 0]"
  by (simp add: prog_two_writes_def initial_state_def step_def next_op_def
        enabled_def op_wf_def collapse_upd fun_upd_twist)

text \<open>После обеих независимых записей обе ячейки равны единице.\<close>
lemma two_writes_final_memory:
  "mem_of (the (run prog_two_writes initial_state [0, 1])) 0 = 1 \<and>
   mem_of (the (run prog_two_writes initial_state [0, 1])) 1 = 1"
  by (simp add: prog_two_writes_def initial_state_def step_def next_op_def
        enabled_def op_wf_def)

text \<open>
  Конфликтующие записи дают разные конечные состояния: последняя запись
  определяет значение ячейки.
\<close>
lemma racy_writes_different_outcomes:
  "run prog_racy_writes initial_state [0, 1] \<noteq>
   run prog_racy_writes initial_state [1, 0]"
proof -
  have "mem_of (the (run prog_racy_writes initial_state [0, 1])) 0 = 2"
    by (simp add: prog_racy_writes_def initial_state_def step_def next_op_def
          enabled_def op_wf_def)
  moreover have "mem_of (the (run prog_racy_writes initial_state [1, 0])) 0 = 1"
    by (simp add: prog_racy_writes_def initial_state_def step_def next_op_def
          enabled_def op_wf_def)
  ultimately show ?thesis by auto
qed

text \<open>Два чтения одной ячейки дают одно состояние в обоих порядках.\<close>
lemma two_reads_commute:
  "run prog_two_reads initial_state [0, 1] =
   run prog_two_reads initial_state [1, 0]"
  by (simp add: prog_two_reads_def initial_state_def step_def next_op_def
        enabled_def op_wf_def collapse_upd fun_upd_twist)

text \<open>
  Независимые записи допускают соседнюю перестановку. Это конкретный случай
  порождающего отношения классов Мазуркевича.
\<close>
lemma two_writes_swap:
  "adjacent_swap prog_two_writes initial_state [0, 1] [1, 0]"
proof -
  have "run prog_two_writes initial_state [] = Some initial_state" by simp
  moreover have "next_op prog_two_writes 0 initial_state = Some (WriteConst 0 1)"
    by (simp add: prog_two_writes_def initial_state_def next_op_def)
  moreover have "next_op prog_two_writes 1 initial_state = Some (WriteConst 1 1)"
    by (simp add: prog_two_writes_def initial_state_def next_op_def)
  moreover have "independent_steps 0 (WriteConst 0 1) 1 (WriteConst 1 1)"
    by (simp add: independent_steps_def independent_ops_def conflict_def)
  moreover have "enabled prog_two_writes 0 initial_state"
    by (simp add: prog_two_writes_def initial_state_def enabled_def next_op_def
          op_wf_def)
  moreover have "enabled prog_two_writes 1 initial_state"
    by (simp add: prog_two_writes_def initial_state_def enabled_def next_op_def
          op_wf_def)
  ultimately show ?thesis
    using adjacent_swap.swap[where u = "[]" and v = "[]"] by simp
qed

end
