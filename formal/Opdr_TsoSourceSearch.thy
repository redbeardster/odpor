theory Opdr_TsoSourceSearch
  imports Opdr_TsoSource
begin

text \<open>
  Source-set search for TSO. At each state the explorer follows only
  actors from a supplied source set. If that set is a source set at every
  reachable state, the search still meets every Mazurkiewicz class whose
  maximal representative fits in the fuel.
\<close>

fun tso_source_dfs ::
  "nat \<Rightarrow> program \<Rightarrow> tso_state \<Rightarrow> (tso_state \<Rightarrow> tactor set) \<Rightarrow> tactor list set"
where
  "tso_source_dfs 0 P s Src =
     (if tso_terminal P s then {[]} else {})"
| "tso_source_dfs (Suc fuel) P s Src =
     (if tso_terminal P s then {[]}
      else \<Union>actor \<in> {actor. tso_actor_pid actor < n_procs P \<and>
                          tso_enabled P actor s \<and> actor \<in> Src s}.
             (#) actor ` tso_source_dfs fuel P (tso_exec P actor s) Src)"

lemma tso_source_dfs_terminal:
  assumes "tso_terminal P s"
  shows "tso_source_dfs fuel P s Src = {[]}"
  by (cases fuel) (simp_all add: assms)

lemma tso_source_dfs_mem:
  assumes en: "tso_enabled P actor s"
    and src: "actor \<in> Src s"
    and mem: "v \<in> tso_source_dfs fuel P (tso_exec P actor s) Src"
    and nt: "\<not> tso_terminal P s"
  shows "actor # v \<in> tso_source_dfs (Suc fuel) P s Src"
proof -
  have bound: "tso_actor_pid actor < n_procs P"
    by (rule tso_enabled_imp_pid_bound[OF en])
  have "actor # v \<in> (#) actor ` tso_source_dfs fuel P (tso_exec P actor s) Src"
    using mem by simp
  then have "actor # v \<in>
      (\<Union>other \<in> {other. tso_actor_pid other < n_procs P \<and>
                       tso_enabled P other s \<and> other \<in> Src s}.
         (#) other ` tso_source_dfs fuel P (tso_exec P other s) Src)"
    using bound en src by blast
  then show ?thesis using nt by simp
qed

lemma tso_source_dfs_run:
  assumes "w \<in> tso_source_dfs fuel P s Src"
  shows "tso_run P s w \<noteq> None"
  using assms
proof (induct fuel arbitrary: P s Src w)
  case (0 P s Src w)
  then show ?case by (cases "tso_terminal P s") auto
next
  case (Suc fuel P s Src w)
  show ?case
  proof (cases "tso_terminal P s")
    case True
    then have "w = []" using Suc.prems by simp
    then show ?thesis by simp
  next
    case False
    have "w \<in> (\<Union>actor \<in> {actor. tso_actor_pid actor < n_procs P \<and>
                              tso_enabled P actor s \<and> actor \<in> Src s}.
             (#) actor ` tso_source_dfs fuel P (tso_exec P actor s) Src)"
      using Suc.prems False by simp
    then obtain actor v where w: "w = actor # v"
      and en: "tso_enabled P actor s"
      and child: "v \<in> tso_source_dfs fuel P (tso_exec P actor s) Src"
      by blast
    have step: "tso_step P actor s = Some (tso_exec P actor s)"
      by (rule tso_enabled_step_exec[OF en])
    have "tso_run P (tso_exec P actor s) v \<noteq> None"
      by (rule Suc.hyps[OF child])
    then show ?thesis using w step by simp
  qed
qed

lemma tso_source_dfs_maximal:
  assumes "w \<in> tso_source_dfs fuel P s Src"
  shows "tso_maximal_run P s w"
  using assms
proof (induct fuel arbitrary: P s Src w)
  case (0 P s Src w)
  then show ?case
    by (cases "tso_terminal P s") (auto simp: tso_maximal_run_def)
next
  case (Suc fuel P s Src w)
  show ?case
  proof (cases "tso_terminal P s")
    case True
    then have "w = []" using Suc.prems by simp
    then show ?thesis using True by (simp add: tso_maximal_run_def)
  next
    case False
    have "w \<in> (\<Union>actor \<in> {actor. tso_actor_pid actor < n_procs P \<and>
                              tso_enabled P actor s \<and> actor \<in> Src s}.
             (#) actor ` tso_source_dfs fuel P (tso_exec P actor s) Src)"
      using Suc.prems False by simp
    then obtain actor v where w: "w = actor # v"
      and en: "tso_enabled P actor s"
      and child: "v \<in> tso_source_dfs fuel P (tso_exec P actor s) Src"
      by blast
    have child_max: "tso_maximal_run P (tso_exec P actor s) v"
      by (rule Suc.hyps[OF child])
    obtain sf where run_child: "tso_run P (tso_exec P actor s) v = Some sf"
      and fin: "tso_terminal P sf"
      using child_max by (auto simp: tso_maximal_run_def)
    have step: "tso_step P actor s = Some (tso_exec P actor s)"
      by (rule tso_enabled_step_exec[OF en])
    have "tso_run P s (actor # v) = Some sf" using step run_child by simp
    then show ?thesis using w fin by (simp add: tso_maximal_run_def)
  qed
qed

lemma tso_source_dfs_covers:
  assumes src: "\<forall>s'. tso_source_set P s' (Src s')"
    and fuel: "length w \<le> fuel"
    and max: "tso_maximal_run P s w"
  shows "\<exists>w'. w' \<in> tso_source_dfs fuel P s Src \<and> tso_trace_equiv P s w w'"
proof -
  have gen: "\<forall>s w. length w \<le> fuel \<longrightarrow> tso_maximal_run P s w \<longrightarrow>
      (\<exists>w'. w' \<in> tso_source_dfs fuel P s Src \<and> tso_trace_equiv P s w w')"
    for fuel
  proof (induct fuel)
    case 0
    show ?case
    proof (intro allI impI)
      fix s w
      assume fuel0: "length w \<le> 0"
        and max0: "tso_maximal_run P s w"
      have wnil: "w = []" using fuel0 by simp
      have "tso_terminal P s" using max0 wnil by (simp add: tso_maximal_run_def)
      have mem0: "[] \<in> tso_source_dfs 0 P s Src"
        using \<open>tso_terminal P s\<close> by (simp add: tso_source_dfs_terminal)
      show "\<exists>w'. w' \<in> tso_source_dfs 0 P s Src \<and> tso_trace_equiv P s w w'"
      proof (rule exI[where x = "[]"])
        show "[] \<in> tso_source_dfs 0 P s Src \<and> tso_trace_equiv P s w []"
          using mem0 wnil tso_trace_equiv_refl by simp
      qed
    qed
  next
    case (Suc fuel)
    show ?case
    proof (intro allI impI)
      fix s w
      assume fuelS: "length w \<le> Suc fuel"
        and maxS: "tso_maximal_run P s w"
      show "\<exists>w'. w' \<in> tso_source_dfs (Suc fuel) P s Src \<and> tso_trace_equiv P s w w'"
      proof (cases "tso_terminal P s")
        case True
        then have wnil: "w = []" using maxS by (simp add: tso_terminal_maximal_nil)
        have memS: "[] \<in> tso_source_dfs (Suc fuel) P s Src"
          using True by (simp add: tso_source_dfs_terminal)
        show ?thesis
        proof (rule exI[where x = "[]"])
          show "[] \<in> tso_source_dfs (Suc fuel) P s Src \<and> tso_trace_equiv P s w []"
            using memS wnil tso_trace_equiv_refl by simp
        qed
      next
        case False
        obtain actor rest where w: "w = actor # rest"
          using maxS False by (cases w) (auto simp: tso_maximal_run_def tso_terminal_def)
        have src_s: "tso_source_set P s (Src s)" using src by simp
        have nonempty: "w \<noteq> []" using w by simp
        obtain other w' where otherS: "other \<in> Src s"
          and eqv: "tso_trace_equiv P s w w'"
          and w'ne: "w' \<noteq> []"
          and hd: "hd w' = other"
          using tso_source_set_ex_head[OF src_s maxS nonempty] by blast
        have max': "tso_maximal_run P s w'"
          by (rule tso_trace_equiv_maximal[OF maxS eqv])
        obtain rest' where w': "w' = other # rest'"
          using w'ne hd by (cases w') auto
        have enq: "tso_enabled P other s"
          using tso_maximal_run_step[OF max'[unfolded w']] by simp
        have step: "tso_step P other s = Some (tso_exec P other s)"
          by (rule tso_enabled_step_exec[OF enq])
        have len_eq: "length w' = length w"
          using tso_trace_equiv_length[OF eqv] by simp
        have fuel_child: "length rest' \<le> fuel"
          using fuelS len_eq w' by simp
        have max_child: "tso_maximal_run P (tso_exec P other s) rest'"
          using tso_maximal_run_step[OF max'[unfolded w']] by simp
        have ih: "\<exists>v. v \<in> tso_source_dfs fuel P (tso_exec P other s) Src \<and>
            tso_trace_equiv P (tso_exec P other s) rest' v"
          using Suc.hyps fuel_child max_child by blast
        obtain v where child_mem: "v \<in> tso_source_dfs fuel P (tso_exec P other s) Src"
          and child_eqv: "tso_trace_equiv P (tso_exec P other s) rest' v"
          using ih by blast
        have mem: "other # v \<in> tso_source_dfs (Suc fuel) P s Src"
          by (rule tso_source_dfs_mem[OF enq otherS child_mem False])
        have eqv_child: "tso_trace_equiv P s (other # rest') (other # v)"
          by (rule tso_trace_equiv_cons[OF step child_eqv])
        have whole: "tso_trace_equiv P s w (other # v)"
        proof -
          have "tso_trace_equiv P s w' (other # v)" using eqv_child w' by simp
          then show ?thesis by (rule tso_trace_equiv_trans[OF eqv])
        qed
        show ?thesis
        proof (rule exI[where x = "other # v"])
          show "other # v \<in> tso_source_dfs (Suc fuel) P s Src \<and>
              tso_trace_equiv P s w (other # v)"
            using mem whole by simp
        qed
      qed
    qed
  qed
  show ?thesis using gen fuel max by blast
qed

theorem tso_source_dfs_covers_enabled:
  assumes fuel: "length w \<le> fuel"
    and max: "tso_maximal_run P s w"
  shows "\<exists>w'. w' \<in> tso_source_dfs fuel P s (\<lambda>s'. {actor. tso_enabled P actor s'}) \<and>
              tso_trace_equiv P s w w'"
proof -
  have "\<forall>s'. tso_source_set P s' {actor. tso_enabled P actor s'}"
    by (simp add: tso_enabled_source_set)
  then show ?thesis
    by (rule tso_source_dfs_covers[OF _ fuel max])
qed

corollary tso_source_dfs_covers_jump_free:
  assumes jf: "jump_free P"
    and pc: "\<forall>q < n_procs P. tpc_of s q \<le> length (code P q)"
    and src: "\<forall>s'. tso_source_set P s' (Src s')"
    and fuel: "tso_measure P s \<le> fuel"
    and max: "tso_maximal_run P s w"
  shows "\<exists>w'. w' \<in> tso_source_dfs fuel P s Src \<and> tso_trace_equiv P s w w'"
proof -
  obtain sf where run: "tso_run P s w = Some sf"
    using max by (auto simp: tso_maximal_run_def)
  have "length w \<le> tso_measure P s"
    by (rule tso_jump_free_run_bounded[OF jf run pc])
  then have "length w \<le> fuel" using fuel by simp
  then show ?thesis by (rule tso_source_dfs_covers[OF src _ max])
qed

end
