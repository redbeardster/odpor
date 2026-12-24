theory Opdr_Search
  imports Opdr_Source
begin

text \<open>
  Depth-first search with sleep sets for the acyclic sequential-consistency
  fragment. The explorer follows the checker loop: from a nonterminal state
  it tries every enabled process outside the sleep set, in process order,
  recurses with the updated sleep set, and then inserts the explored process
  into the parent sleep set. Fuel bounds the recursion; for jump-free
  programs the remaining instruction count is a sufficient fuel.
\<close>

definition terminal :: "program \<Rightarrow> state \<Rightarrow> bool" where
  "terminal P s \<longleftrightarrow> (\<forall>p. \<not> enabled P p s)"

lemma enabled_imp_pid_bound:
  assumes "enabled P p s"
  shows "p < n_procs P"
  using assms by (auto simp: enabled_def next_op_some_iff split: option.splits)

lemma terminal_iff_no_step:
  "terminal P s \<longleftrightarrow> (\<forall>p. step P p s = None)"
  by (auto simp: terminal_def enabled_iff_step)

lemma enabled_next_the:
  assumes "enabled P p s"
  shows "next_op P p s = Some (the (next_op P p s)) \<and>
         step P p s = Some (exec_op p (the (next_op P p s)) s)"
  using assms by (auto simp: enabled_def step_def split: option.splits)

definition proc_order :: "program \<Rightarrow> pid list" where
  "proc_order P = [0..<n_procs P]"

fun sleep_explore :: "nat \<Rightarrow> program \<Rightarrow> state \<Rightarrow> pid set \<Rightarrow> pid list set"
and sleep_from :: "nat \<Rightarrow> program \<Rightarrow> state \<Rightarrow> pid set \<Rightarrow> pid list \<Rightarrow> pid list set"
where
  "sleep_explore 0 P s Sleep =
     (if terminal P s then {[]} else {})"
| "sleep_explore (Suc fuel) P s Sleep =
     (if terminal P s then {[]}
      else sleep_from fuel P s Sleep (proc_order P))"
| "sleep_from fuel P s Sleep [] = {}"
| "sleep_from fuel P s Sleep (p # ps) =
     (if enabled P p s \<and> p \<notin> Sleep then
        (#) p ` sleep_explore fuel P
              (exec_op p (the (next_op P p s)) s)
              (sleep_update P s (the (next_op P p s)) Sleep)
        \<union> sleep_from fuel P s (insert p Sleep) ps
      else sleep_from fuel P s Sleep ps)"

lemma sleep_explore_terminal:
  assumes "terminal P s"
  shows "sleep_explore fuel P s Sleep = {[]}"
  by (cases fuel) (simp_all add: assms)

lemma sleep_explore_nonterminal_zero:
  assumes "\<not> terminal P s"
  shows "sleep_explore 0 P s Sleep = {}"
  using assms by simp

lemma run_cons_enabled:
  assumes "enabled P p s"
  shows "run P s (p # w) =
           run P (exec_op p (the (next_op P p s)) s) w"
  using enabled_next_the[OF assms] by simp

lemma sleep_from_skip:
  assumes neg: "\<not> (enabled P p s \<and> p \<notin> Sleep)"
  shows "sleep_from fuel P s Sleep (p # ps) = sleep_from fuel P s Sleep ps"
proof -
  have unfold: "sleep_from fuel P s Sleep (p # ps) =
      (if enabled P p s \<and> p \<notin> Sleep then
         (#) p ` sleep_explore fuel P
               (exec_op p (the (next_op P p s)) s)
               (sleep_update P s (the (next_op P p s)) Sleep)
         \<union> sleep_from fuel P s (insert p Sleep) ps
       else sleep_from fuel P s Sleep ps)"
    by simp
  have "\<not> (enabled P p s \<and> p \<notin> Sleep)" by (rule neg)
  then have "sleep_from fuel P s Sleep (p # ps) = sleep_from fuel P s Sleep ps"
    using unfold by (simp only: if_False)
  then show ?thesis .
qed

lemma sleep_from_take:
  assumes en: "enabled P p s" and awake: "p \<notin> Sleep"
  shows "sleep_from fuel P s Sleep (p # ps) =
           (#) p ` sleep_explore fuel P
                 (exec_op p (the (next_op P p s)) s)
                 (sleep_update P s (the (next_op P p s)) Sleep)
           \<union> sleep_from fuel P s (insert p Sleep) ps"
proof -
  have "sleep_from fuel P s Sleep (p # ps) =
      (if enabled P p s \<and> p \<notin> Sleep then
         (#) p ` sleep_explore fuel P
               (exec_op p (the (next_op P p s)) s)
               (sleep_update P s (the (next_op P p s)) Sleep)
         \<union> sleep_from fuel P s (insert p Sleep) ps
       else sleep_from fuel P s Sleep ps)"
    by simp
  then show ?thesis using en awake by simp
qed

lemma sleep_from_run:
  assumes ih: "\<And>P s Sleep w. w \<in> sleep_explore fuel P s Sleep \<Longrightarrow> run P s w \<noteq> None"
    and mem: "w \<in> sleep_from fuel P s Sleep ps"
  shows "run P s w \<noteq> None"
  using mem
proof (induct ps arbitrary: Sleep w)
  case Nil
  then show ?case by simp
next
  case (Cons p ps)
  show ?case
  proof (cases "enabled P p s \<and> p \<notin> Sleep")
    case False
    have "sleep_from fuel P s Sleep (p # ps) = sleep_from fuel P s Sleep ps"
      by (rule sleep_from_skip[OF False])
    then have "w \<in> sleep_from fuel P s Sleep ps" using Cons.prems by simp
    then show ?thesis by (rule Cons.hyps)
  next
    case True
    then have en: "enabled P p s" and awake: "p \<notin> Sleep" by simp_all
    let ?s' = "exec_op p (the (next_op P p s)) s"
    let ?Sl = "sleep_update P s (the (next_op P p s)) Sleep"
    have from_eq: "sleep_from fuel P s Sleep (p # ps) =
        (#) p ` sleep_explore fuel P ?s' ?Sl \<union>
        sleep_from fuel P s (insert p Sleep) ps"
      by (rule sleep_from_take[OF en awake])
    show ?thesis
    proof (cases "w \<in> (#) p ` sleep_explore fuel P ?s' ?Sl")
      case True
      then obtain w' where w: "w = p # w'" and mem': "w' \<in> sleep_explore fuel P ?s' ?Sl"
        by auto
      have rest: "run P ?s' w' \<noteq> None" by (rule ih[OF mem'])
      have "run P s (p # w') = run P ?s' w'"
        by (rule run_cons_enabled[OF en])
      then show ?thesis using w rest by simp
    next
      case False
      have "w \<in> (#) p ` sleep_explore fuel P ?s' ?Sl \<or>
            w \<in> sleep_from fuel P s (insert p Sleep) ps"
        using Cons.prems from_eq by auto
      then have "w \<in> sleep_from fuel P s (insert p Sleep) ps" using False by blast
      then show ?thesis by (rule Cons.hyps)
    qed
  qed
qed

lemma sleep_explore_run:
  "w \<in> sleep_explore fuel P s Sleep \<Longrightarrow> run P s w \<noteq> None"
proof (induct fuel arbitrary: P s Sleep w)
  case 0
  then show ?case by (cases "terminal P s") auto
next
  case (Suc fuel)
  show ?case
  proof (cases "terminal P s")
    case True
    then have "w = []" using Suc.prems by simp
    then show ?thesis by simp
  next
    case False
    then have "w \<in> sleep_from fuel P s Sleep (proc_order P)"
      using Suc.prems by simp
    have ih: "\<And>P s Sleep w.
        w \<in> sleep_explore fuel P s Sleep \<Longrightarrow> run P s w \<noteq> None"
      using Suc.hyps by blast
    show ?thesis
      by (rule sleep_from_run[OF ih \<open>w \<in> sleep_from fuel P s Sleep (proc_order P)\<close>])
  qed
qed

lemma sleep_from_maximal:
  assumes ih: "\<And>P s Sleep w. w \<in> sleep_explore fuel P s Sleep \<Longrightarrow>
                 \<exists>s'. run P s w = Some s' \<and> terminal P s'"
    and mem: "w \<in> sleep_from fuel P s Sleep ps"
  shows "\<exists>s'. run P s w = Some s' \<and> terminal P s'"
  using mem
proof (induct ps arbitrary: Sleep w)
  case Nil
  then show ?case by simp
next
  case (Cons p ps)
  show ?case
  proof (cases "enabled P p s \<and> p \<notin> Sleep")
    case False
    have "sleep_from fuel P s Sleep (p # ps) = sleep_from fuel P s Sleep ps"
      by (rule sleep_from_skip[OF False])
    then have "w \<in> sleep_from fuel P s Sleep ps" using Cons.prems by simp
    then show ?thesis by (rule Cons.hyps)
  next
    case True
    then have en: "enabled P p s" and awake: "p \<notin> Sleep" by simp_all
    let ?s' = "exec_op p (the (next_op P p s)) s"
    let ?Sl = "sleep_update P s (the (next_op P p s)) Sleep"
    have from_eq: "sleep_from fuel P s Sleep (p # ps) =
        (#) p ` sleep_explore fuel P ?s' ?Sl \<union>
        sleep_from fuel P s (insert p Sleep) ps"
      by (rule sleep_from_take[OF en awake])
    show ?thesis
    proof (cases "w \<in> (#) p ` sleep_explore fuel P ?s' ?Sl")
      case True
      then obtain w' where w: "w = p # w'" and mem': "w' \<in> sleep_explore fuel P ?s' ?Sl"
        by auto
      obtain sf where rest: "run P ?s' w' = Some sf" and fin: "terminal P sf"
        using ih[OF mem'] by blast
      have "run P s (p # w') = run P ?s' w'"
        by (rule run_cons_enabled[OF en])
      then show ?thesis using w rest fin by simp
    next
      case False
      have "w \<in> (#) p ` sleep_explore fuel P ?s' ?Sl \<or>
            w \<in> sleep_from fuel P s (insert p Sleep) ps"
        using Cons.prems from_eq by auto
      then have "w \<in> sleep_from fuel P s (insert p Sleep) ps" using False by blast
      then show ?thesis by (rule Cons.hyps)
    qed
  qed
qed

lemma sleep_explore_maximal:
  "w \<in> sleep_explore fuel P s Sleep \<Longrightarrow>
     \<exists>s'. run P s w = Some s' \<and> terminal P s'"
proof (induct fuel arbitrary: P s Sleep w)
  case 0
  then have mem: "w \<in> sleep_explore 0 P s Sleep" by simp
  show ?case
  proof (cases "terminal P s")
    case True
    then have "w = []" using mem by simp
    then show ?thesis using True by auto
  next
    case False
    have "sleep_explore 0 P s Sleep = {}" using False by (simp add: terminal_def)
    then have "w \<in> {}" using mem by simp
    then show ?thesis by simp
  qed
next
  case (Suc fuel)
  then have mem: "w \<in> sleep_explore (Suc fuel) P s Sleep" by simp
  show ?case
  proof (cases "terminal P s")
    case True
    then have "w = []" using mem by simp
    then show ?thesis using True by auto
  next
    case False
    then have "w \<in> sleep_from fuel P s Sleep (proc_order P)"
      using mem by simp
    have ih: "\<And>P s Sleep w.
        w \<in> sleep_explore fuel P s Sleep \<Longrightarrow>
        \<exists>s'. run P s w = Some s' \<and> terminal P s'"
      using Suc.hyps by blast
    show ?thesis
      by (rule sleep_from_maximal[OF ih \<open>w \<in> sleep_from fuel P s Sleep (proc_order P)\<close>])
  qed
qed

lemma pc_bound_initial:
  "\<forall>q < n_procs P. pc_of initial_state q \<le> length (code P q)"
  by (simp add: initial_state_def)

lemma jump_free_step_rem_le:
  assumes jf: "jump_free P"
    and step: "step P p s = Some s'"
    and pc: "\<forall>q < n_procs P. pc_of s q \<le> length (code P q)"
  shows "rem_steps P s' < rem_steps P s"
  by (rule rem_steps_step[OF jf step pc])

lemma sleep_from_fuel_mono:
  assumes ih: "\<And>s Sleep. sleep_explore fuel P s Sleep \<subseteq> sleep_explore (Suc fuel) P s Sleep"
  shows "sleep_from fuel P s Sleep ps \<subseteq> sleep_from (Suc fuel) P s Sleep ps"
proof (induct ps arbitrary: Sleep)
  case Nil
  then show ?case by simp
next
  case (Cons p ps)
  show ?case
  proof (cases "enabled P p s \<and> p \<notin> Sleep")
    case False
    have skip_f: "sleep_from fuel P s Sleep (p # ps) = sleep_from fuel P s Sleep ps"
      by (rule sleep_from_skip[OF False])
    have skip_s: "sleep_from (Suc fuel) P s Sleep (p # ps) =
                  sleep_from (Suc fuel) P s Sleep ps"
      by (rule sleep_from_skip[OF False])
    show ?thesis using Cons.hyps skip_f skip_s by simp
  next
    case True
    then have en: "enabled P p s" and awake: "p \<notin> Sleep" by simp_all
    have take_f: "sleep_from fuel P s Sleep (p # ps) =
        (#) p ` sleep_explore fuel P
              (exec_op p (the (next_op P p s)) s)
              (sleep_update P s (the (next_op P p s)) Sleep)
        \<union> sleep_from fuel P s (insert p Sleep) ps"
      by (rule sleep_from_take[OF en awake])
    have take_s: "sleep_from (Suc fuel) P s Sleep (p # ps) =
        (#) p ` sleep_explore (Suc fuel) P
              (exec_op p (the (next_op P p s)) s)
              (sleep_update P s (the (next_op P p s)) Sleep)
        \<union> sleep_from (Suc fuel) P s (insert p Sleep) ps"
      by (rule sleep_from_take[OF en awake])
    have "sleep_explore fuel P
            (exec_op p (the (next_op P p s)) s)
            (sleep_update P s (the (next_op P p s)) Sleep)
          \<subseteq> sleep_explore (Suc fuel) P
            (exec_op p (the (next_op P p s)) s)
            (sleep_update P s (the (next_op P p s)) Sleep)"
      by (rule ih)
    moreover have "sleep_from fuel P s (insert p Sleep) ps \<subseteq>
                   sleep_from (Suc fuel) P s (insert p Sleep) ps"
      by (rule Cons.hyps)
    ultimately show ?thesis using take_f take_s by auto
  qed
qed

lemma sleep_explore_fuel_mono:
  "sleep_explore fuel P s Sleep \<subseteq> sleep_explore (Suc fuel) P s Sleep"
proof (induct fuel arbitrary: P s Sleep)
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
    have "sleep_from fuel P s Sleep (proc_order P) \<subseteq>
          sleep_from (Suc fuel) P s Sleep (proc_order P)"
      by (rule sleep_from_fuel_mono[OF Suc.hyps])
    then show ?thesis using False by simp
  qed
qed

lemma sleep_explore_fuel_le:
  assumes "fuel \<le> fuel'"
  shows "sleep_explore fuel P s Sleep \<subseteq> sleep_explore fuel' P s Sleep"
  using assms
proof (induct "fuel' - fuel" arbitrary: fuel fuel')
  case 0
  then have "fuel = fuel'" by simp
  then show ?case by simp
next
  case (Suc d)
  then have "fuel < fuel'" by simp
  then obtain fuel'' where "fuel' = Suc fuel''" and "fuel \<le> fuel''"
    by (cases fuel') auto
  then have "sleep_explore fuel P s Sleep \<subseteq> sleep_explore fuel'' P s Sleep"
    using Suc.hyps by simp
  moreover have "sleep_explore fuel'' P s Sleep \<subseteq> sleep_explore (Suc fuel'') P s Sleep"
    by (rule sleep_explore_fuel_mono)
  ultimately show ?case using \<open>fuel' = Suc fuel''\<close> by blast
qed

definition maximal_run :: "program \<Rightarrow> state \<Rightarrow> pid list \<Rightarrow> bool" where
  "maximal_run P s w \<longleftrightarrow>
     (\<exists>s'. run P s w = Some s' \<and> terminal P s')"

lemma sleep_explore_maximal_run:
  assumes "w \<in> sleep_explore fuel P s Sleep"
  shows "maximal_run P s w"
  using sleep_explore_maximal[OF assms] by (auto simp: maximal_run_def)

lemma jump_free_terminal_or_step:
  assumes "\<not> terminal P s"
  shows "\<exists>p. enabled P p s"
  using assms by (auto simp: terminal_def)

lemma jump_free_nonterminal_rem_pos:
  assumes jf: "jump_free P"
    and pc: "\<forall>q < n_procs P. pc_of s q \<le> length (code P q)"
    and nt: "\<not> terminal P s"
  shows "0 < rem_steps P s"
proof -
  obtain p where en: "enabled P p s" using nt by (auto simp: terminal_def)
  obtain s' where step: "step P p s = Some s'"
    using en by (auto simp: enabled_iff_step)
  have "rem_steps P s' < rem_steps P s"
    by (rule rem_steps_step[OF jf step pc])
  then show ?thesis by simp
qed

lemma sleep_from_cong:
  assumes eq: "\<And>p Sleep'. p \<in> set ps \<Longrightarrow> enabled P p s \<Longrightarrow>
      sleep_explore fuel P (exec_op p (the (next_op P p s)) s) Sleep' =
      sleep_explore fuel' P (exec_op p (the (next_op P p s)) s) Sleep'"
  shows "sleep_from fuel P s Sleep ps = sleep_from fuel' P s Sleep ps"
  using eq
proof (induct ps arbitrary: Sleep)
  case Nil
  then show ?case by simp
next
  case (Cons p ps)
  have eq_tail: "\<And>q Sleep'. q \<in> set ps \<Longrightarrow> enabled P q s \<Longrightarrow>
      sleep_explore fuel P (exec_op q (the (next_op P q s)) s) Sleep' =
      sleep_explore fuel' P (exec_op q (the (next_op P q s)) s) Sleep'"
    using Cons.prems by simp
  show ?case
  proof (cases "enabled P p s \<and> p \<notin> Sleep")
    case False
    have skip_f: "sleep_from fuel P s Sleep (p # ps) = sleep_from fuel P s Sleep ps"
      by (rule sleep_from_skip[OF False])
    have skip_s: "sleep_from fuel' P s Sleep (p # ps) = sleep_from fuel' P s Sleep ps"
      by (rule sleep_from_skip[OF False])
    show ?thesis using Cons.hyps[OF eq_tail] skip_f skip_s by simp
  next
    case True
    then have en: "enabled P p s" and awake: "p \<notin> Sleep" by simp_all
    have take_f: "sleep_from fuel P s Sleep (p # ps) =
        (#) p ` sleep_explore fuel P
              (exec_op p (the (next_op P p s)) s)
              (sleep_update P s (the (next_op P p s)) Sleep)
        \<union> sleep_from fuel P s (insert p Sleep) ps"
      by (rule sleep_from_take[OF en awake])
    have take_s: "sleep_from fuel' P s Sleep (p # ps) =
        (#) p ` sleep_explore fuel' P
              (exec_op p (the (next_op P p s)) s)
              (sleep_update P s (the (next_op P p s)) Sleep)
        \<union> sleep_from fuel' P s (insert p Sleep) ps"
      by (rule sleep_from_take[OF en awake])
    have "sleep_explore fuel P
            (exec_op p (the (next_op P p s)) s)
            (sleep_update P s (the (next_op P p s)) Sleep) =
          sleep_explore fuel' P
            (exec_op p (the (next_op P p s)) s)
            (sleep_update P s (the (next_op P p s)) Sleep)"
      by (rule Cons.prems) (simp_all add: en)
    moreover have "sleep_from fuel P s (insert p Sleep) ps =
                   sleep_from fuel' P s (insert p Sleep) ps"
      by (rule Cons.hyps[OF eq_tail])
    ultimately show ?thesis using take_f take_s by simp
  qed
qed

lemma sleep_explore_saturated:
  assumes jf: "jump_free P"
    and pc: "\<forall>q < n_procs P. pc_of s q \<le> length (code P q)"
    and fuel: "rem_steps P s \<le> fuel"
  shows "sleep_explore fuel P s Sleep = sleep_explore (rem_steps P s) P s Sleep"
  using jf pc fuel
proof (induct "rem_steps P s" arbitrary: s Sleep fuel rule: less_induct)
  case less
  show ?case
  proof (cases "terminal P s")
    case True
    then show ?thesis by (cases fuel; cases "rem_steps P s") simp_all
  next
    case False
    have pos: "0 < rem_steps P s"
      by (rule jump_free_nonterminal_rem_pos[OF less.prems(1,2) False])
    then obtain n where rem: "rem_steps P s = Suc n" by (cases "rem_steps P s") auto
    have fuel_pos: "0 < fuel" using less.prems(3) pos by simp
    then obtain fuel' where fuel_eq: "fuel = Suc fuel'" by (cases fuel) auto
    have n_le_fuel': "n \<le> fuel'" using less.prems(3) rem fuel_eq by simp
    have explore_fuel: "sleep_explore fuel P s Sleep =
        sleep_from fuel' P s Sleep (proc_order P)"
      using False fuel_eq by simp
    have explore_rem: "sleep_explore (rem_steps P s) P s Sleep =
        sleep_from n P s Sleep (proc_order P)"
      using False rem by simp
    have child_eq:
      "\<And>p Sleep'. enabled P p s \<Longrightarrow>
         sleep_explore fuel' P (exec_op p (the (next_op P p s)) s) Sleep' =
         sleep_explore n P (exec_op p (the (next_op P p s)) s) Sleep'"
    proof -
      fix p Sleep'
      assume en: "enabled P p s"
      obtain s' where step: "step P p s = Some s'"
        using en by (auto simp: enabled_iff_step)
      have s'_eq: "s' = exec_op p (the (next_op P p s)) s"
        using enabled_next_the[OF en] step by simp
      have pc': "\<forall>q < n_procs P. pc_of s' q \<le> length (code P q)"
        by (rule jump_free_step_pc_bound[OF less.prems(1) step less.prems(2)])
      have rem': "rem_steps P s' < rem_steps P s"
        by (rule rem_steps_step[OF less.prems(1) step less.prems(2)])
      have rem_le_n: "rem_steps P s' \<le> n" using rem' rem by simp
      have left: "sleep_explore fuel' P s' Sleep' =
          sleep_explore (rem_steps P s') P s' Sleep'"
        by (rule less.hyps[OF rem' less.prems(1) pc' ]) (use rem_le_n n_le_fuel' in simp)
      have right: "sleep_explore n P s' Sleep' =
          sleep_explore (rem_steps P s') P s' Sleep'"
        by (rule less.hyps[OF rem' less.prems(1) pc' rem_le_n])
      show "sleep_explore fuel' P (exec_op p (the (next_op P p s)) s) Sleep' =
            sleep_explore n P (exec_op p (the (next_op P p s)) s) Sleep'"
        using left right s'_eq by simp
    qed
    have "sleep_from fuel' P s Sleep (proc_order P) =
          sleep_from n P s Sleep (proc_order P)"
      by (rule sleep_from_cong) (rule child_eq)
    then show ?thesis using explore_fuel explore_rem by simp
  qed
qed

end
