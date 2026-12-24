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

lemma races_imp_dependent:
  assumes "races es i j"
  shows "\<not> independent_ops (ev_op (es ! i)) (ev_op (es ! j))"
  using races_imp_conflict[OF assms] by (simp add: independent_ops_def)

lemma races_consecutive_dependent:
  assumes "races es i (Suc i)"
  shows "\<not> independent_steps (ev_pid (es ! i)) (ev_op (es ! i))
           (ev_pid (es ! Suc i)) (ev_op (es ! Suc i))"
  using assms races_imp_diff_pid races_imp_dependent
  by (simp add: independent_steps_def)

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

lemma reversal_seq_nil_notdep:
  assumes "notdep_indices es i = []"
  shows "reversal_seq es i q = [q]"
  using assms by (simp add: reversal_seq_def)

lemma reversal_seq_hd_notdep:
  assumes "notdep_indices es i = k # ks"
  shows "hd (reversal_seq es i q) = ev_pid (es ! k)"
  using assms by (simp add: reversal_seq_def)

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

fun source_dfs :: "nat \<Rightarrow> program \<Rightarrow> state \<Rightarrow> (state \<Rightarrow> pid set) \<Rightarrow> pid list set" where
  "source_dfs 0 P s Src =
     (if terminal P s then {[]} else {})"
| "source_dfs (Suc fuel) P s Src =
     (if terminal P s then {[]}
      else \<Union>p \<in> {p. p < n_procs P \<and> enabled P p s \<and> p \<in> Src s}.
             (#) p ` source_dfs fuel P (exec_op p (the (next_op P p s)) s) Src)"

lemma source_dfs_terminal:
  assumes "terminal P s"
  shows "source_dfs fuel P s Src = {[]}"
  by (cases fuel) (simp_all add: assms)

lemma source_dfs_nonterminal_zero:
  assumes "\<not> terminal P s"
  shows "source_dfs 0 P s Src = {}"
  using assms by simp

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

lemma source_dfs_covers:
  assumes jf: "jump_free P"
    and pc: "\<forall>q < n_procs P. pc_of s q \<le> length (code P q)"
    and src: "\<forall>s'. source_set P s' (Src s')"
    and fuel: "rem_steps P s \<le> fuel"
    and max: "maximal_run P s w"
  shows "\<exists>w'. w' \<in> source_dfs fuel P s Src \<and> trace_equiv P s w w'"
proof -
  have gen: "\<forall>s w. rem_steps P s \<le> fuel \<longrightarrow> maximal_run P s w \<longrightarrow>
      (\<forall>q < n_procs P. pc_of s q \<le> length (code P q)) \<longrightarrow>
      jump_free P \<longrightarrow>
      (\<exists>w'. w' \<in> source_dfs fuel P s Src \<and> trace_equiv P s w w')"
    for fuel
  proof (induct fuel)
    case 0
    show ?case
    proof (intro allI impI)
      fix s w
      assume fuel0: "rem_steps P s \<le> 0"
        and max0: "maximal_run P s w"
        and pc0: "\<forall>q < n_procs P. pc_of s q \<le> length (code P q)"
        and jf0: "jump_free P"
      have "terminal P s"
      proof (rule ccontr)
        assume nt: "\<not> terminal P s"
        have "0 < rem_steps P s"
          by (rule jump_free_nonterminal_rem_pos[OF jf0 pc0 nt])
        then show False using fuel0 by simp
      qed
      then have wnil: "w = []" using max0 by (simp add: terminal_maximal_nil)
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
      assume fuelS: "rem_steps P s \<le> Suc fuel"
        and maxS: "maximal_run P s w"
        and pcS: "\<forall>q < n_procs P. pc_of s q \<le> length (code P q)"
        and jfS: "jump_free P"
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
        have pc_child: "\<forall>r < n_procs P.
            pc_of (exec_op q (the (next_op P q s)) s) r \<le> length (code P r)"
          by (rule jump_free_step_pc_bound[OF jfS step pcS])
        have rem_child: "rem_steps P (exec_op q (the (next_op P q s)) s) < rem_steps P s"
          by (rule rem_steps_step[OF jfS step pcS])
        have fuel_child: "rem_steps P (exec_op q (the (next_op P q s)) s) \<le> fuel"
          using rem_child fuelS by simp
        have max_child: "maximal_run P (exec_op q (the (next_op P q s)) s) rest'"
          using maximal_run_step[OF max'[unfolded w']] by simp
        have ih: "\<exists>v. v \<in> source_dfs fuel P
              (exec_op q (the (next_op P q s)) s) Src \<and>
            trace_equiv P (exec_op q (the (next_op P q s)) s) rest' v"
          using Suc.hyps fuel_child max_child pc_child jfS by blast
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
  show ?thesis using gen fuel max pc jf by blast
qed

theorem source_dfs_covers_enabled:
  assumes jf: "jump_free P"
    and pc: "\<forall>q < n_procs P. pc_of s q \<le> length (code P q)"
    and fuel: "rem_steps P s \<le> fuel"
    and max: "maximal_run P s w"
  shows "\<exists>w'. w' \<in> source_dfs fuel P s (\<lambda>s'. {p. enabled P p s'}) \<and>
              trace_equiv P s w w'"
proof -
  have "\<forall>s'. source_set P s' {p. enabled P p s'}"
    by (simp add: enabled_source_set)
  then show ?thesis
    by (rule source_dfs_covers[OF jf pc _ fuel max])
qed

end
