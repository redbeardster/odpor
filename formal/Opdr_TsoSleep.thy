theory Opdr_TsoSleep
  imports Opdr_TsoClocks
begin

text \<open>
  Sleep sets for TSO actors follow \<open>update_sleep\<close> in \<open>src/main.rs\<close>.
  An actor with no current action stays asleep. A local read keeps every
  sleeping actor asleep. Otherwise a sleeping actor stays asleep when its
  current action is independent of the executed action. The action is read
  in the state before the step, which is the buffer and program counter
  used by the checker.
\<close>

definition tso_has_action :: "program \<Rightarrow> tactor \<Rightarrow> tso_state \<Rightarrow> bool" where
  "tso_has_action P actor s \<longleftrightarrow>
     (case actor of
        AProc p \<Rightarrow> tso_next_op P p s \<noteq> None
      | AFlush p \<Rightarrow> p < n_procs P \<and> tbuf_of s p \<noteq> [])"

definition tso_exec :: "program \<Rightarrow> tactor \<Rightarrow> tso_state \<Rightarrow> tso_state" where
  "tso_exec P actor s =
     (case actor of
        AProc p \<Rightarrow> tso_exec_op p (the (tso_next_op P p s)) s
      | AFlush p \<Rightarrow> tso_flush p s)"

lemma tso_enabled_imp_has_action:
  "tso_enabled P actor s \<Longrightarrow> tso_has_action P actor s"
  by (cases actor) (auto simp: tso_enabled_def tso_has_action_def flush_enabled_iff
        split: option.splits)

lemma tso_enabled_step_exec:
  assumes "tso_enabled P actor s"
  shows "tso_step P actor s = Some (tso_exec P actor s)"
  using assms
  by (cases actor) (auto simp: tso_enabled_def tso_step_def tso_exec_def split: option.splits)

lemma tso_step_exec_eq:
  assumes step: "tso_step P actor s = Some s'"
  shows "s' = tso_exec P actor s"
proof -
  have en: "tso_enabled P actor s" using step by (auto simp: tso_enabled_iff_step)
  have "tso_step P actor s = Some (tso_exec P actor s)"
    by (rule tso_enabled_step_exec[OF en])
  then show ?thesis using step by simp
qed

definition tso_sleep_update ::
  "program \<Rightarrow> tso_state \<Rightarrow> tactor \<Rightarrow> tactor set \<Rightarrow> tactor set"
where
  "tso_sleep_update P s actor Sleep =
     {q \<in> Sleep.
        if \<not> tso_has_action P q s then True
        else if q = actor then False
        else tso_independent P s q actor}"

lemma tso_sleep_update_subset:
  "tso_sleep_update P s actor Sleep \<subseteq> Sleep"
  by (auto simp: tso_sleep_update_def)

lemma tso_sleep_update_empty:
  "tso_sleep_update P s actor {} = {}"
  by (simp add: tso_sleep_update_def)

lemma tso_sleep_update_mono:
  assumes "Sleep \<subseteq> Sleep'"
  shows "tso_sleep_update P s actor Sleep \<subseteq> tso_sleep_update P s actor Sleep'"
  using assms by (auto simp: tso_sleep_update_def)

lemma tso_sleep_update_no_action:
  assumes "q \<in> Sleep" and "\<not> tso_has_action P q s"
  shows "q \<in> tso_sleep_update P s actor Sleep"
  using assms by (simp add: tso_sleep_update_def)

lemma tso_sleep_update_independent:
  assumes "q \<in> tso_sleep_update P s actor Sleep"
    and "tso_has_action P q s"
    and "q \<noteq> actor"
  shows "tso_independent P s q actor"
  using assms by (simp add: tso_sleep_update_def)

lemma tso_sleep_update_wakes_conflict:
  assumes "q \<in> Sleep"
    and "tso_has_action P q s"
    and "q \<noteq> actor"
    and "tso_conflict P s q actor"
  shows "q \<notin> tso_sleep_update P s actor Sleep"
  using assms by (simp add: tso_sleep_update_def tso_independent_def)

lemma tso_sleep_update_keeps_independent:
  assumes "q \<in> Sleep"
    and "tso_has_action P q s"
    and "tso_independent P s q actor"
  shows "q \<in> tso_sleep_update P s actor Sleep"
  using assms by (auto simp: tso_sleep_update_def tso_independent_def)

lemma tso_sleep_postpones_independent:
  assumes sleep: "q \<in> tso_sleep_update P s actor Sleep"
    and has: "tso_has_action P q s"
    and ne: "q \<noteq> actor"
  shows "tso_independent P s actor q"
proof -
  have "tso_independent P s q actor"
    by (rule tso_sleep_update_independent[OF sleep has ne])
  then show ?thesis by (rule tso_independent_sym)
qed

lemma tso_next_frame_actor:
  assumes ne: "AProc q \<noteq> actor"
  shows "tso_next_op P q (tso_exec P actor s) = tso_next_op P q s"
proof (cases actor)
  case (AProc p)
  have "q \<noteq> p" using ne AProc by auto
  then show ?thesis using AProc by (simp add: tso_exec_def tso_next_frame_proc)
next
  case (AFlush p)
  then show ?thesis by (simp add: tso_exec_def tso_next_frame_flush)
qed

lemma tso_flush_head_frame:
  assumes ne: "AFlush q \<noteq> actor"
    and buf: "tbuf_of s q \<noteq> []"
  shows "tbuf_of (tso_exec P actor s) q \<noteq> []"
proof (cases actor)
  case (AProc p)
  show ?thesis
  proof (cases "p = q")
    case False
    then show ?thesis using buf AProc by (simp add: tso_exec_def tso_exec_frame_buf)
  next
    case True
    obtain a where "True" by simp
    have "tbuf_of (tso_exec_op p (the (tso_next_op P p s)) s) p =
        tbuf_of s p \<or>
        (\<exists>e. tbuf_of (tso_exec_op p (the (tso_next_op P p s)) s) p = tbuf_of s p @ [e])"
      by (cases "the (tso_next_op P p s)") (auto simp: tso_exec_buf_self split: if_splits)
    then show ?thesis using buf AProc True by (auto simp: tso_exec_def)
  qed
next
  case (AFlush p)
  have "q \<noteq> p" using ne AFlush by auto
  then show ?thesis using buf AFlush by (simp add: tso_exec_def tso_flush_other_buf)
qed

lemma tso_has_action_after_independent:
  assumes ind: "tso_independent P s actor q"
    and enq: "tso_enabled P q s"
    and step: "tso_step P actor s = Some s'"
  shows "tso_has_action P q s'"
proof -
  have enq': "tso_enabled P q s'" by (rule tso_enabled_after[OF ind step enq])
  then show ?thesis by (rule tso_enabled_imp_has_action)
qed

lemma tso_sleep_enabled_after:
  assumes sleep: "q \<in> tso_sleep_update P s actor Sleep"
    and enA: "tso_enabled P actor s"
    and enq: "tso_enabled P q s"
    and ne: "q \<noteq> actor"
  shows "tso_enabled P q (tso_exec P actor s)"
proof -
  have has: "tso_has_action P q s" by (rule tso_enabled_imp_has_action[OF enq])
  have ind: "tso_independent P s actor q"
    by (rule tso_sleep_postpones_independent[OF sleep has ne])
  have step: "tso_step P actor s = Some (tso_exec P actor s)"
    by (rule tso_enabled_step_exec[OF enA])
  show ?thesis by (rule tso_enabled_after[OF ind step enq])
qed

theorem tso_sleep_diamond:
  assumes sleep: "q \<in> tso_sleep_update P s actor Sleep"
    and enA: "tso_enabled P actor s"
    and enq: "tso_enabled P q s"
    and ne: "q \<noteq> actor"
  shows "\<exists>sA sB sAB sBA.
      tso_step P actor s = Some sA \<and>
      tso_step P q s = Some sB \<and>
      tso_step P q sA = Some sBA \<and>
      tso_step P actor sB = Some sAB \<and>
      sAB = sBA"
proof -
  have has: "tso_has_action P q s" by (rule tso_enabled_imp_has_action[OF enq])
  have ind: "tso_independent P s actor q"
    by (rule tso_sleep_postpones_independent[OF sleep has ne])
  show ?thesis by (rule tso_diamond[OF ind enA enq])
qed

theorem tso_sleep_swap:
  assumes sleep: "q \<in> tso_sleep_update P s actor Sleep"
    and enA: "tso_enabled P actor s"
    and enq: "tso_enabled P q s"
    and ne: "q \<noteq> actor"
  shows "tso_adjacent_swap P s [actor, q] [q, actor]"
proof -
  have has: "tso_has_action P q s" by (rule tso_enabled_imp_has_action[OF enq])
  have ind: "tso_independent P s actor q"
    by (rule tso_sleep_postpones_independent[OF sleep has ne])
  have "tso_adjacent_swap P s ([] @ [actor, q] @ []) ([] @ [q, actor] @ [])"
  proof (rule tso_adjacent_swap.swap)
    show "tso_run P s [] = Some s" by simp
    show "tso_independent P s actor q" by (rule ind)
    show "tso_enabled P actor s" by (rule enA)
    show "tso_enabled P q s" by (rule enq)
  qed
  then show ?thesis by simp
qed

theorem tso_sleep_swap_trace_equiv:
  assumes sleep: "q \<in> tso_sleep_update P s actor Sleep"
    and enA: "tso_enabled P actor s"
    and enq: "tso_enabled P q s"
    and ne: "q \<noteq> actor"
  shows "tso_trace_equiv P s [actor, q] [q, actor]"
proof -
  have adj: "tso_adjacent_swap P s [actor, q] [q, actor]"
    by (rule tso_sleep_swap[OF sleep enA enq ne])
  show ?thesis
    unfolding tso_trace_equiv_def
    by (rule r_into_rtranclp[where r = "tso_adjacent_swap P s", OF adj])
qed

theorem tso_sleep_postponed_continuation:
  assumes run_w: "tso_run P s0 w = Some s"
    and sleep: "q \<in> tso_sleep_update P s actor Sleep"
    and enA: "tso_enabled P actor s"
    and enq: "tso_enabled P q s"
    and ne: "q \<noteq> actor"
  shows "tso_trace_equiv P s0 (w @ [actor, q] @ v) (w @ [q, actor] @ v)"
proof -
  have has: "tso_has_action P q s" by (rule tso_enabled_imp_has_action[OF enq])
  have ind: "tso_independent P s actor q"
    by (rule tso_sleep_postpones_independent[OF sleep has ne])
  have adj: "tso_adjacent_swap P s0 (w @ [actor, q] @ v) (w @ [q, actor] @ v)"
  proof (rule tso_adjacent_swap.swap)
    show "tso_run P s0 w = Some s" by (rule run_w)
    show "tso_independent P s actor q" by (rule ind)
    show "tso_enabled P actor s" by (rule enA)
    show "tso_enabled P q s" by (rule enq)
  qed
  show ?thesis
    unfolding tso_trace_equiv_def
    by (rule r_into_rtranclp[where r = "tso_adjacent_swap P s0", OF adj])
qed

theorem tso_sleep_postponed_same_outcome:
  assumes run_w: "tso_run P s0 w = Some s"
    and sleep: "q \<in> tso_sleep_update P s actor Sleep"
    and enA: "tso_enabled P actor s"
    and enq: "tso_enabled P q s"
    and ne: "q \<noteq> actor"
    and run_aq: "tso_run P s0 (w @ [actor, q] @ v) = Some sf"
  shows "tso_run P s0 (w @ [q, actor] @ v) = Some sf"
proof -
  have "tso_trace_equiv P s0 (w @ [actor, q] @ v) (w @ [q, actor] @ v)"
    by (rule tso_sleep_postponed_continuation[OF run_w sleep enA enq ne])
  then show ?thesis using run_aq by (rule tso_trace_equiv_same_outcome)
qed

end
