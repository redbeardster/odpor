theory Opdr_Spinlock
  imports Opdr_Traces
begin

text \<open>
  The CAS spinlock of \<open>src/main.rs\<close> can spin while the lock is held, so a
  finished execution may be arbitrarily long. A fixed \<open>max_steps\<close> therefore
  misses some finished executions. The opposite lock order of two mutexes
  reaches a deadlock: no process is enabled and neither thread has finished.
\<close>

definition spinlock_body :: "op list" where
  "spinlock_body =
     [Cas 0 0 1 0,
      JumpIfZero 0 0,
      Read 1 1,
      WriteRegAdd 1 1 1,
      WriteConst 0 0]"

definition prog_spinlock :: program where
  "prog_spinlock =
     \<lparr> n_procs = 2,
       n_vars = 2,
       n_regs = 2,
       n_mutexes = 0,
       code = (\<lambda>p. if p < 2 then spinlock_body else []) \<rparr>"

definition prog_mutex_deadlock :: program where
  "prog_mutex_deadlock =
     \<lparr> n_procs = 2,
       n_vars = 0,
       n_regs = 0,
       n_mutexes = 2,
       code = (\<lambda>p. if p = 0 then [Lock 0, Lock 1, Unlock 1, Unlock 0]
                   else if p = 1 then [Lock 1, Lock 0, Unlock 0, Unlock 1]
                   else []) \<rparr>"

definition finished :: "program \<Rightarrow> state \<Rightarrow> bool" where
  "finished P s \<longleftrightarrow> (\<forall>p < n_procs P. pc_of s p = length (code P p))"

lemma prog_spinlock_wf: "program_wf prog_spinlock"
  unfolding program_wf_def prog_spinlock_def spinlock_body_def op_wf_def
  by auto

lemma prog_mutex_deadlock_wf: "program_wf prog_mutex_deadlock"
  unfolding program_wf_def prog_mutex_deadlock_def op_wf_def
  by auto

lemmas spinlock_simps =
  prog_spinlock_def spinlock_body_def initial_state_def
  step_def next_op_def op_wf_def

lemma state_eqI:
  assumes "pc_of s = pc_of t"
    and "mem_of s = mem_of t"
    and "reg_of s = reg_of t"
    and "owner_of s = owner_of t"
  shows "s = t"
  using assms by (cases s, cases t) simp

lemma spinlock_acquire_run:
  "run prog_spinlock initial_state [0, 0] \<noteq> None"
  by (simp add: spinlock_simps)

definition spin_held :: state where
  "spin_held = the (run prog_spinlock initial_state [0, 0])"

lemma spin_held_run:
  "run prog_spinlock initial_state [0, 0] = Some spin_held"
proof -
  obtain s where "run prog_spinlock initial_state [0, 0] = Some s"
    using spinlock_acquire_run by auto
  then show ?thesis by (simp add: spin_held_def)
qed

lemma spin_held_fields:
  "pc_of spin_held 0 = 2 \<and>
   pc_of spin_held 1 = 0 \<and>
   mem_of spin_held 0 = 1 \<and>
   mem_of spin_held 1 = 0 \<and>
   reg_of spin_held 0 0 = 1 \<and>
   reg_of spin_held 1 0 = 0 \<and>
   (\<forall>p r. p \<noteq> 0 \<or> r \<noteq> 0 \<longrightarrow> p \<noteq> 1 \<or> r \<noteq> 0 \<longrightarrow> reg_of spin_held p r = 0) \<and>
   owner_of spin_held = owner_of initial_state"
  by (simp add: spin_held_def spinlock_simps)

lemma spinlock_terminating_run:
  "run prog_spinlock initial_state [0, 0, 0, 0, 0, 1, 1, 1, 1, 1] \<noteq> None"
  by (simp add: spinlock_simps)

lemma spinlock_terminating_counter:
  "mem_of (the (run prog_spinlock initial_state [0, 0, 0, 0, 0, 1, 1, 1, 1, 1])) 1 = 2"
  by (simp add: spinlock_simps)

lemma spinlock_terminating_finished:
  "finished prog_spinlock
     (the (run prog_spinlock initial_state [0, 0, 0, 0, 0, 1, 1, 1, 1, 1]))"
  by (auto simp: finished_def spinlock_simps)

fun spin_wait :: "nat \<Rightarrow> pid list" where
  "spin_wait 0 = []"
| "spin_wait (Suc n) = spin_wait n @ [1, 1]"

lemma spin_wait_length: "length (spin_wait n) = 2 * n"
  by (induct n) simp_all

lemma spin_held_fail_cas:
  "step prog_spinlock 1 spin_held =
     Some (spin_held \<lparr> pc_of := (pc_of spin_held)(1 := 1),
                      reg_of := (reg_of spin_held)(1 := (reg_of spin_held 1)(0 := 0)) \<rparr>)"
proof -
  have pc: "pc_of spin_held 1 = 0" and mem: "mem_of spin_held 0 = 1"
    using spin_held_fields by simp_all
  show ?thesis
    using pc mem
    by (simp add: prog_spinlock_def spinlock_body_def step_def next_op_def op_wf_def)
qed

lemma spin_held_jump_back:
  "step prog_spinlock 1
      (spin_held \<lparr> pc_of := (pc_of spin_held)(1 := 1),
                  reg_of := (reg_of spin_held)(1 := (reg_of spin_held 1)(0 := 0)) \<rparr>) =
     Some spin_held"
proof -
  let ?after = "spin_held \<lparr> pc_of := (pc_of spin_held)(1 := 1),
                          reg_of := (reg_of spin_held)(1 := (reg_of spin_held 1)(0 := 0)) \<rparr>"
  have pc: "pc_of ?after 1 = 1" by simp
  have reg: "reg_of ?after 1 0 = 0" by simp
  have jumped: "step prog_spinlock 1 ?after =
      Some (?after \<lparr> pc_of := (pc_of ?after)(1 := 0) \<rparr>)"
    using pc reg
    by (simp add: prog_spinlock_def spinlock_body_def step_def next_op_def op_wf_def)
  have restored: "?after \<lparr> pc_of := (pc_of ?after)(1 := 0) \<rparr> = spin_held"
  proof (rule state_eqI)
    show "pc_of (?after \<lparr> pc_of := (pc_of ?after)(1 := 0) \<rparr>) = pc_of spin_held"
    proof (rule ext)
      fix p
      show "pc_of (?after \<lparr> pc_of := (pc_of ?after)(1 := 0) \<rparr>) p = pc_of spin_held p"
      proof (cases "p = 1")
        case True
        then show ?thesis using spin_held_fields by simp
      next
        case False
        then show ?thesis by simp
      qed
    qed
    show "mem_of (?after \<lparr> pc_of := (pc_of ?after)(1 := 0) \<rparr>) = mem_of spin_held" by simp
    show "reg_of (?after \<lparr> pc_of := (pc_of ?after)(1 := 0) \<rparr>) = reg_of spin_held"
    proof (rule ext)
      fix p
      show "reg_of (?after \<lparr> pc_of := (pc_of ?after)(1 := 0) \<rparr>) p = reg_of spin_held p"
      proof (rule ext)
        fix r
        show "reg_of (?after \<lparr> pc_of := (pc_of ?after)(1 := 0) \<rparr>) p r = reg_of spin_held p r"
        proof (cases "p = 1 \<and> r = 0")
          case True
          then show ?thesis using spin_held_fields by simp
        next
          case False
          then show ?thesis by (auto simp: fun_upd_def)
        qed
      qed
    qed
    show "owner_of (?after \<lparr> pc_of := (pc_of ?after)(1 := 0) \<rparr>) = owner_of spin_held" by simp
  qed
  show ?thesis using jumped restored by simp
qed

lemma spinlock_spin_returns:
  "run prog_spinlock spin_held [1, 1] = Some spin_held"
  using spin_held_fail_cas spin_held_jump_back by simp

lemma spinlock_spin_run:
  "run prog_spinlock initial_state ([0, 0] @ spin_wait n) = Some spin_held"
proof (induct n)
  case 0
  show ?case using spin_held_run by simp
next
  case (Suc n)
  have assoc: "[0, 0] @ spin_wait (Suc n) = ([0, 0] @ spin_wait n) @ [1, 1]"
    by simp
  have "run prog_spinlock initial_state ([0, 0] @ spin_wait (Suc n)) =
      (case run prog_spinlock initial_state ([0, 0] @ spin_wait n) of
         None \<Rightarrow> None
       | Some s' \<Rightarrow> run prog_spinlock s' [1, 1])"
    unfolding assoc by (rule run_append)
  then show ?case using Suc.hyps spinlock_spin_returns by simp
qed

lemma spinlock_spin_not_finished:
  "\<not> finished prog_spinlock spin_held"
proof -
  have "pc_of spin_held 0 = 2" using spin_held_fields by simp
  moreover have "length (code prog_spinlock 0) = 5"
    by (simp add: prog_spinlock_def spinlock_body_def)
  ultimately have ne: "pc_of spin_held 0 \<noteq> length (code prog_spinlock 0)" by simp
  show ?thesis
  proof
    assume "finished prog_spinlock spin_held"
    then have "pc_of spin_held 0 = length (code prog_spinlock 0)"
      by (simp add: finished_def prog_spinlock_def)
    then show False using ne by simp
  qed
qed

theorem spinlock_unfinished_runs_unbounded:
  "\<exists>w s. run prog_spinlock initial_state w = Some s \<and>
      length w > n \<and> \<not> finished prog_spinlock s"
proof -
  let ?w = "[0, 0] @ spin_wait (Suc n)"
  have "run prog_spinlock initial_state ?w = Some spin_held"
    by (rule spinlock_spin_run)
  moreover have "length ?w > n" by (simp add: spin_wait_length)
  moreover have "\<not> finished prog_spinlock spin_held"
    by (rule spinlock_spin_not_finished)
  ultimately show ?thesis by blast
qed

definition spinlock_long_finish :: "nat \<Rightarrow> pid list" where
  "spinlock_long_finish n =
     [0, 0] @ spin_wait n @ [0, 0, 0, 1, 1, 1, 1, 1]"

lemma spinlock_long_finish_length:
  "length (spinlock_long_finish n) = 10 + 2 * n"
  by (simp add: spinlock_long_finish_def spin_wait_length)

lemma spinlock_finish_from_held:
  "run prog_spinlock spin_held [0, 0, 0, 1, 1, 1, 1, 1] =
     run prog_spinlock initial_state [0, 0, 0, 0, 0, 1, 1, 1, 1, 1]"
proof -
  have held: "run prog_spinlock initial_state [0, 0] = Some spin_held"
    by (rule spin_held_run)
  have "run prog_spinlock initial_state ([0, 0] @ [0, 0, 0, 1, 1, 1, 1, 1]) =
      (case run prog_spinlock initial_state [0, 0] of
         None \<Rightarrow> None
       | Some s' \<Rightarrow> run prog_spinlock s' [0, 0, 0, 1, 1, 1, 1, 1])"
    by (rule run_append)
  then show ?thesis using held by simp
qed

lemma spinlock_long_finish_run:
  "run prog_spinlock initial_state (spinlock_long_finish n) =
     run prog_spinlock initial_state [0, 0, 0, 0, 0, 1, 1, 1, 1, 1]"
proof -
  have spin: "run prog_spinlock initial_state ([0, 0] @ spin_wait n) = Some spin_held"
    by (rule spinlock_spin_run)
  have assoc: "spinlock_long_finish n =
      ([0, 0] @ spin_wait n) @ [0, 0, 0, 1, 1, 1, 1, 1]"
    by (simp add: spinlock_long_finish_def)
  have "run prog_spinlock initial_state (spinlock_long_finish n) =
      (case run prog_spinlock initial_state ([0, 0] @ spin_wait n) of
         None \<Rightarrow> None
       | Some s' \<Rightarrow> run prog_spinlock s' [0, 0, 0, 1, 1, 1, 1, 1])"
    unfolding assoc by (rule run_append)
  then show ?thesis using spin spinlock_finish_from_held by simp
qed

theorem spinlock_finished_runs_unbounded:
  "\<exists>w s. run prog_spinlock initial_state w = Some s \<and>
      finished prog_spinlock s \<and> length w > n \<and> mem_of s 1 = 2"
proof -
  let ?w = "spinlock_long_finish (Suc n)"
  let ?short = "[0, 0, 0, 0, 0, 1, 1, 1, 1, 1]"
  have run_eq: "run prog_spinlock initial_state ?w =
      run prog_spinlock initial_state ?short"
    by (rule spinlock_long_finish_run)
  have some: "run prog_spinlock initial_state ?short \<noteq> None"
    by (rule spinlock_terminating_run)
  then obtain s where run: "run prog_spinlock initial_state ?w = Some s"
    using run_eq by auto
  have fin: "finished prog_spinlock s"
    using run run_eq spinlock_terminating_finished by simp
  have len: "length ?w > n" by (simp add: spinlock_long_finish_length)
  have mem: "mem_of s 1 = 2"
    using run run_eq spinlock_terminating_counter by simp
  show ?thesis using run fin len mem by blast
qed

theorem max_steps_misses_spinlock_finish:
  "\<exists>w s. run prog_spinlock initial_state w = Some s \<and>
      finished prog_spinlock s \<and> length w > max_steps"
  using spinlock_finished_runs_unbounded[where n = max_steps] by blast

lemmas deadlock_simps =
  prog_mutex_deadlock_def initial_state_def step_def next_op_def op_wf_def

lemma mutex_deadlock_run:
  "run prog_mutex_deadlock initial_state [0, 1] \<noteq> None"
  by (simp add: deadlock_simps)

theorem mutex_deadlock_reached:
  "\<exists>s. run prog_mutex_deadlock initial_state [0, 1] = Some s \<and>
      \<not> enabled prog_mutex_deadlock 0 s \<and>
      \<not> enabled prog_mutex_deadlock 1 s \<and>
      \<not> finished prog_mutex_deadlock s"
proof -
  let ?s = "the (run prog_mutex_deadlock initial_state [0, 1])"
  have run: "run prog_mutex_deadlock initial_state [0, 1] = Some ?s"
  proof -
    obtain s where "run prog_mutex_deadlock initial_state [0, 1] = Some s"
      using mutex_deadlock_run by auto
    then show ?thesis by simp
  qed
  have en0: "\<not> enabled prog_mutex_deadlock 0 ?s"
    by (simp add: deadlock_simps enabled_def)
  have en1: "\<not> enabled prog_mutex_deadlock 1 ?s"
    by (simp add: deadlock_simps enabled_def)
  have fin: "\<not> finished prog_mutex_deadlock ?s"
    by (auto simp: finished_def deadlock_simps)
  show ?thesis using run en0 en1 fin by blast
qed

end
