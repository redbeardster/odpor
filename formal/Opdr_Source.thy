theory Opdr_Source
  imports Opdr_Dpor
begin

text \<open>
  Source sets and wakeup trees for the acyclic sequential-consistency
  fragment. A wakeup tree stores whole reversal sequences, matching
  \<open>WakeupTree\<close> in \<open>src/main.rs\<close>: \<open>insert\<close>, \<open>is_covered\<close>, and
  \<open>remove_sleeping_root\<close>. A source set is a set of processes that can
  start every continuation up to Mazurkiewicz equivalence.
\<close>

datatype wtree = WLeaf | WNode "pid \<Rightarrow> wtree option"

definition wt_empty :: wtree where
  "wt_empty = WNode (\<lambda>_. None)"

fun wt_insert :: "pid list \<Rightarrow> wtree \<Rightarrow> wtree" where
  "wt_insert _ WLeaf = WLeaf"
| "wt_insert [] (WNode _) = WLeaf"
| "wt_insert (p # ps) (WNode ch) =
     WNode (ch(p := Some (wt_insert ps (case ch p of None \<Rightarrow> wt_empty | Some t \<Rightarrow> t))))"

fun wt_covered :: "wtree \<Rightarrow> pid list \<Rightarrow> bool" where
  "wt_covered WLeaf _ = True"
| "wt_covered (WNode _) [] = False"
| "wt_covered (WNode ch) (p # ps) =
     (case ch p of None \<Rightarrow> False | Some t \<Rightarrow> wt_covered t ps)"

fun wt_remove_sleeping :: "pid set \<Rightarrow> wtree \<Rightarrow> wtree" where
  "wt_remove_sleeping _ WLeaf = WLeaf"
| "wt_remove_sleeping Sleep (WNode ch) =
     WNode (\<lambda>p. if p \<in> Sleep then None else ch p)"

lemma wt_covered_leaf: "wt_covered WLeaf seq"
  by simp

lemma wt_empty_not_covered: "\<not> wt_covered wt_empty seq"
  by (cases seq) (simp_all add: wt_empty_def)

lemma wt_insert_leaf: "wt_insert seq WLeaf = WLeaf"
  by simp

lemma wt_insert_nil: "wt_insert [] (WNode ch) = WLeaf"
  by simp

lemma wt_covered_insert:
  "wt_covered (wt_insert seq t) seq"
proof (induct seq arbitrary: t)
  case Nil
  then show ?case by (cases t) simp_all
next
  case (Cons p ps)
  show ?case
  proof (cases t)
    case WLeaf
    then show ?thesis by simp
  next
    case (WNode ch)
    let ?child = "case ch p of None \<Rightarrow> wt_empty | Some u \<Rightarrow> u"
    have "wt_covered (wt_insert ps ?child) ps"
      by (rule Cons.hyps)
    then show ?thesis using WNode by simp
  qed
qed

lemma wt_covered_insert_mono:
  assumes "wt_covered t seq'"
  shows "wt_covered (wt_insert seq t) seq'"
  using assms
proof (induct seq arbitrary: t seq')
  case Nil
  then show ?case by (cases t) simp_all
next
  case (Cons p ps)
  show ?case
  proof (cases t)
    case WLeaf
    then show ?thesis using Cons.prems by simp
  next
    case (WNode ch)
    show ?thesis
    proof (cases seq')
      case Nil
      then show ?thesis using Cons.prems WNode by simp
    next
      case (Cons q qs)
      show ?thesis
      proof (cases "q = p")
        case True
        have child: "wt_covered (case ch p of None \<Rightarrow> wt_empty | Some u \<Rightarrow> u) qs"
        proof (cases "ch p")
          case None
          then have "\<not> wt_covered (WNode ch) (p # qs)" by simp
          then show ?thesis using Cons.prems WNode Cons True by simp
        next
          case (Some u)
          then show ?thesis using Cons.prems WNode Cons True by simp
        qed
        have "wt_covered (wt_insert ps (case ch p of None \<Rightarrow> wt_empty | Some u \<Rightarrow> u)) qs"
          by (rule Cons.hyps[OF child])
        then show ?thesis using WNode Cons True by simp
      next
        case False
        then show ?thesis using Cons.prems WNode Cons by (cases "ch q") simp_all
      qed
    qed
  qed
qed

lemma wt_remove_sleeping_leaf:
  "wt_remove_sleeping Sleep WLeaf = WLeaf"
  by simp

lemma wt_covered_remove_sleeping:
  assumes cov: "wt_covered t seq"
    and awake: "seq = [] \<or> hd seq \<notin> Sleep"
  shows "wt_covered (wt_remove_sleeping Sleep t) seq"
proof (cases t)
  case WLeaf
  then show ?thesis by simp
next
  case (WNode ch)
  show ?thesis
  proof (cases seq)
    case Nil
    then show ?thesis using cov WNode by simp
  next
    case (Cons p ps)
    have "p \<notin> Sleep" using awake Cons by simp
    then show ?thesis using cov WNode Cons by (cases "ch p") simp_all
  qed
qed

lemma wt_remove_sleeping_root:
  assumes "p \<in> Sleep"
  shows "\<not> wt_covered (wt_remove_sleeping Sleep (WNode ch)) (p # ps)"
  using assms by simp

definition wt_seed :: "pid list \<Rightarrow> wtree \<Rightarrow> wtree" where
  "wt_seed ps t = fold (\<lambda>p t. wt_insert [p] t) ps t"

lemma wt_seed_preserves:
  assumes "wt_covered t seq"
  shows "wt_covered (wt_seed ps t) seq"
  using assms
proof (induct ps arbitrary: t)
  case Nil
  then show ?case by (simp add: wt_seed_def)
next
  case (Cons q qs)
  have "wt_covered (wt_insert [q] t) seq"
    by (rule wt_covered_insert_mono[OF Cons.prems])
  then have "wt_covered (wt_seed qs (wt_insert [q] t)) seq"
    by (rule Cons.hyps)
  then show ?case by (simp add: wt_seed_def)
qed

lemma wt_seed_covers:
  assumes "p \<in> set ps"
  shows "wt_covered (wt_seed ps t) [p]"
  using assms
proof (induct ps arbitrary: t)
  case Nil
  then show ?case by simp
next
  case (Cons q qs)
  show ?case
  proof (cases "p \<in> set qs")
    case True
    then have "wt_covered (wt_seed qs (wt_insert [q] t)) [p]"
      by (rule Cons.hyps)
    then show ?thesis by (simp add: wt_seed_def)
  next
    case False
    then have pq: "p = q" using Cons.prems by simp
    have "wt_covered (wt_insert [q] t) [p]"
      using pq by (simp add: wt_covered_insert)
    then have "wt_covered (wt_seed qs (wt_insert [q] t)) [p]"
      by (rule wt_seed_preserves)
    then show ?thesis by (simp add: wt_seed_def)
  qed
qed

definition wakeup_insert_reversal :: "wtree \<Rightarrow> vc_event list \<Rightarrow> nat \<Rightarrow> pid \<Rightarrow> wtree" where
  "wakeup_insert_reversal t es i q = wt_insert (reversal_seq es i q) t"

theorem wakeup_covers_reversal:
  "wt_covered (wakeup_insert_reversal t es i q) (reversal_seq es i q)"
  by (simp add: wakeup_insert_reversal_def wt_covered_insert)

theorem wakeup_keeps_reversal_tail:
  assumes "reversal_seq es i q = p # rest"
  shows "wt_covered (wakeup_insert_reversal t es i q) (p # rest)"
proof -
  have "wt_covered (wakeup_insert_reversal t es i q) (reversal_seq es i q)"
    by (rule wakeup_covers_reversal)
  then show ?thesis using assms by simp
qed

theorem backtrack_stores_only_head:
  assumes "reversal_seq es i q = p # rest"
  shows "backtrack_add bt d (reversal_seq es i q) d = insert p (bt d)"
  using assms by (simp add: backtrack_add_def)

definition source_set :: "program \<Rightarrow> state \<Rightarrow> pid set \<Rightarrow> bool" where
  "source_set P s S \<longleftrightarrow>
     (\<forall>w. run P s w \<noteq> None \<longrightarrow> w \<noteq> [] \<longrightarrow>
        (\<exists>p \<in> S. \<exists>w'. trace_equiv P s w w' \<and> w' \<noteq> [] \<and> hd w' = p))"

lemma run_nonempty_hd_enabled:
  assumes "run P s (p # ps) = Some s'"
  shows "enabled P p s"
  using assms by (auto simp: enabled_iff_step split: option.splits)

lemma trace_equiv_refl: "trace_equiv P s w w"
  unfolding trace_equiv_def by (rule rtranclp.rtrancl_refl)

theorem enabled_source_set:
  "source_set P s {p. enabled P p s}"
proof (unfold source_set_def, intro allI impI)
  fix w
  assume run: "run P s w \<noteq> None" and nonempty: "w \<noteq> []"
  obtain p ps where w: "w = p # ps" using nonempty by (cases w) auto
  obtain s' where "run P s (p # ps) = Some s'"
    using run w by auto
  then have en: "enabled P p s" by (rule run_nonempty_hd_enabled)
  have eqv: "trace_equiv P s w w" by (rule trace_equiv_refl)
  show "\<exists>p\<in>{p. enabled P p s}. \<exists>w'. trace_equiv P s w w' \<and> w' \<noteq> [] \<and> hd w' = p"
  proof (rule bexI[where x = p])
    show "\<exists>w'. trace_equiv P s w w' \<and> w' \<noteq> [] \<and> hd w' = p"
      using eqv w by auto
    show "p \<in> {p. enabled P p s}" using en by simp
  qed
qed

theorem source_set_mono:
  assumes src: "source_set P s S" and sub: "S \<subseteq> T"
  shows "source_set P s T"
proof (unfold source_set_def, intro allI impI)
  fix w
  assume run: "run P s w \<noteq> None" and nonempty: "w \<noteq> []"
  obtain p w' where pS: "p \<in> S" and eqv: "trace_equiv P s w w'"
    and w': "w' \<noteq> []" and hd: "hd w' = p"
    using src run nonempty by (auto simp: source_set_def)
  have "p \<in> T" using pS sub by blast
  then show "\<exists>p\<in>T. \<exists>w'. trace_equiv P s w w' \<and> w' \<noteq> [] \<and> hd w' = p"
    using eqv w' hd by blast
qed

theorem source_set_covers_start:
  assumes src: "source_set P s S"
    and run: "run P s w = Some s'"
    and nonempty: "w \<noteq> []"
  shows "\<exists>p \<in> S. \<exists>w'. trace_equiv P s w w' \<and> w' \<noteq> [] \<and> hd w' = p"
  using src run nonempty by (auto simp: source_set_def)

definition prog_source :: program where
  "prog_source =
     \<lparr> n_procs = 3,
       n_vars = 3,
       n_regs = 1,
       n_mutexes = 0,
       code = (\<lambda>p. if p = 0 then [WriteConst 0 1]
                   else if p = 1 then [Read 1 0, Read 0 0]
                   else if p = 2 then [Read 2 0, Read 0 0]
                   else []) \<rparr>"

lemma prog_source_first_reads_independent:
  "independent_ops (Read 1 0) (Read 2 0)"
  by (simp add: independent_ops_def conflict_def)

lemma prog_source_q_enabled:
  "enabled prog_source 1 initial_state"
  by (simp add: prog_source_def initial_state_def enabled_def next_op_def op_wf_def)

lemma prog_source_r_enabled:
  "enabled prog_source 2 initial_state"
  by (simp add: prog_source_def initial_state_def enabled_def next_op_def op_wf_def)

lemma prog_source_p_enabled:
  "enabled prog_source 0 initial_state"
  by (simp add: prog_source_def initial_state_def enabled_def next_op_def op_wf_def)

lemma prog_source_qr_swap:
  "adjacent_swap prog_source initial_state [2, 1] [1, 2]"
proof -
  have "adjacent_swap prog_source initial_state ([] @ [2, 1] @ []) ([] @ [1, 2] @ [])"
  proof (rule adjacent_swap.swap)
    show "run prog_source initial_state [] = Some initial_state" by simp
    show "next_op prog_source 2 initial_state = Some (Read 2 0)"
      by (simp add: prog_source_def initial_state_def next_op_def)
    show "next_op prog_source 1 initial_state = Some (Read 1 0)"
      by (simp add: prog_source_def initial_state_def next_op_def)
    show "independent_steps 2 (Read 2 0) 1 (Read 1 0)"
      by (simp add: independent_steps_def independent_ops_def conflict_def)
    show "enabled prog_source 2 initial_state" by (rule prog_source_r_enabled)
    show "enabled prog_source 1 initial_state" by (rule prog_source_q_enabled)
  qed
  then show ?thesis by simp
qed

theorem prog_source_r_starts_as_q:
  "trace_equiv prog_source initial_state [2, 1] [1, 2]"
  unfolding trace_equiv_def
  by (rule r_into_rtranclp[where r = "adjacent_swap prog_source initial_state",
        OF prog_source_qr_swap])

theorem prog_source_pq_covers_r_start:
  "\<exists>w'. trace_equiv prog_source initial_state [2, 1] w' \<and> w' \<noteq> [] \<and> hd w' \<in> {0, 1}"
proof -
  have "trace_equiv prog_source initial_state [2, 1] [1, 2]"
    by (rule prog_source_r_starts_as_q)
  then show ?thesis by auto
qed

end
