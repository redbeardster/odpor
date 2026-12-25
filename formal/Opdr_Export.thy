theory Opdr_Export
  imports Opdr_Spinlock Opdr_Tso Opdr_Independence
begin

text \<open>
  Executable counterparts of the unbounded predicates used by the checker.
  A process is enabled only when its identifier is below \<open>n_procs\<close>, so the
  finite quantifiers agree with the formal predicates.
\<close>

definition terminal_exec :: "program \<Rightarrow> state \<Rightarrow> bool" where
  "terminal_exec P s \<longleftrightarrow> (\<forall>p < n_procs P. \<not> enabled P p s)"

definition finished_exec :: "program \<Rightarrow> state \<Rightarrow> bool" where
  "finished_exec P s \<longleftrightarrow> (\<forall>p < n_procs P. pc_of s p = length (code P p))"

definition tso_terminal_exec :: "program \<Rightarrow> tso_state \<Rightarrow> bool" where
  "tso_terminal_exec P s \<longleftrightarrow>
     (\<forall>p < n_procs P. \<not> tso_enabled P (AProc p) s) \<and>
     (\<forall>p < n_procs P. tbuf_of s p = [])"

definition tso_finished_exec :: "program \<Rightarrow> tso_state \<Rightarrow> bool" where
  "tso_finished_exec P s \<longleftrightarrow>
     (\<forall>p < n_procs P. tpc_of s p = length (code P p)) \<and>
     (\<forall>p < n_procs P. tbuf_of s p = [])"

lemma terminal_exec_iff:
  "terminal_exec P s \<longleftrightarrow> (\<forall>p. \<not> enabled P p s)"
proof
  assume exec: "terminal_exec P s"
  show "\<forall>p. \<not> enabled P p s"
  proof
    fix p
    show "\<not> enabled P p s"
    proof (cases "p < n_procs P")
      case True
      then show ?thesis using exec by (simp add: terminal_exec_def)
    next
      case False
      then show ?thesis by (auto simp: enabled_def next_op_def)
    qed
  qed
next
  assume "\<forall>p. \<not> enabled P p s"
  then show "terminal_exec P s" by (simp add: terminal_exec_def)
qed

lemma finished_exec_iff:
  "finished_exec P s \<longleftrightarrow> finished P s"
  by (simp add: finished_exec_def finished_def)

definition mk_program ::
  "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (pid \<Rightarrow> op list) \<Rightarrow> program"
where
  "mk_program np nv nr nm c =
     \<lparr> n_procs = np, n_vars = nv, n_regs = nr, n_mutexes = nm, code = c \<rparr>"

definition nat_zero :: nat where
  "nat_zero = 0"

definition nat_suc :: "nat \<Rightarrow> nat" where
  "nat_suc = Suc"

definition int_of_nat_exec :: "nat \<Rightarrow> int" where
  "int_of_nat_exec = int"

definition int_neg_exec :: "int \<Rightarrow> int" where
  "int_neg_exec = uminus"

definition int_eq_exec :: "int \<Rightarrow> int \<Rightarrow> bool" where
  "int_eq_exec = (=)"

definition nat_eq_exec :: "nat \<Rightarrow> nat \<Rightarrow> bool" where
  "nat_eq_exec = (=)"

export_code
  nat_zero nat_suc nat_eq_exec int_of_nat_exec int_neg_exec int_eq_exec
  mk_program
  step run enabled next_op exec_op initial_state
  terminal_exec finished_exec
  conflict independent_ops
  tso_step tso_run tso_enabled tso_next_op tso_exec_op tso_flush
  initial_tso_state tso_terminal_exec tso_finished_exec
  prog_spinlock prog_spinlock_n prog_mutex_deadlock prog_mutex_cycle
  n_procs n_vars n_regs n_mutexes code
  pc_of mem_of reg_of owner_of
  tpc_of tmem_of treg_of towner_of tbuf_of
  Read WriteConst WriteRegAdd Cas Lock Unlock JumpIfZero Fence
  AProc AFlush
  in OCaml module_name Opdr file_prefix opdr_export

end
