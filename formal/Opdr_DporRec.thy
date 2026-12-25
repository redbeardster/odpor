theory Opdr_DporRec
  imports Opdr_DporAux
begin

text \<open>
  Recursive covering invariant for wakeup trees.
  At each nonterminal state the ready tree covers every run that sleep
  has not postponed, and every awake root leads to a child tree that
  covers the continuations after the sleep update. If every reachable
  state has a maximal continuation and every maximal run fits in the
  fuel, an open tree satisfies the invariant. Jump-free programs with
  enough remaining instructions are a special case. A singleton
  insertion turns the child of the inserted process into a leaf, which
  is the length-one case of the same invariant.
\<close>

definition run_bound :: "program \<Rightarrow> state \<Rightarrow> nat \<Rightarrow> bool" where
  "run_bound P s fuel \<longleftrightarrow> (\<forall>w. maximal_run P s w \<longrightarrow> length w \<le> fuel)"

fun covers_fuel ::
  "nat \<Rightarrow> program \<Rightarrow> state \<Rightarrow> pid set \<Rightarrow> wtree \<Rightarrow> bool"
where
  "covers_fuel 0 P s Sleep W = terminal P s"
| "covers_fuel (Suc n) P s Sleep W =
     (terminal P s \<or>
      (let W' = wake_ready P s Sleep W in
         seq_tree_covers P s Sleep W' \<and>
         (\<forall>p. p \<in> awake_roots P s Sleep W' \<longrightarrow>
            covers_fuel n P
              (exec_op p (the (next_op P p s)) s)
              (sleep_update P s (the (next_op P p s)) Sleep)
              (wt_child W' p))))"

lemma run_bound_terminal:
  assumes fin: "terminal P s"
  shows "run_bound P s fuel"
proof (unfold run_bound_def, intro allI impI)
  fix w
  assume "maximal_run P s w"
  then have "w = []" using fin by (simp add: terminal_maximal_nil)
  then show "length w \<le> fuel" by simp
qed

lemma maximal_run_cons:
  assumes en: "enabled P p s"
    and np: "next_op P p s = Some a"
    and max: "maximal_run P (exec_op p a s) w"
  shows "maximal_run P s (p # w)"
proof -
  obtain sf where run: "run P (exec_op p a s) w = Some sf" and fin: "terminal P sf"
    using max by (auto simp: maximal_run_def)
  have step: "step P p s = Some (exec_op p a s)"
    using enabled_next_the[OF en] np by simp
  have "run P s (p # w) = Some sf" using step run by simp
  then show ?thesis using fin by (simp add: maximal_run_def)
qed

lemma run_bound_step:
  assumes bound: "run_bound P s (Suc n)"
    and en: "enabled P p s"
    and np: "next_op P p s = Some a"
  shows "run_bound P (exec_op p a s) n"
proof (unfold run_bound_def, intro allI impI)
  fix w
  assume max: "maximal_run P (exec_op p a s) w"
  have max': "maximal_run P s (p # w)"
    by (rule maximal_run_cons[OF en np max])
  have allb: "\<forall>w. maximal_run P s w \<longrightarrow> length w \<le> Suc n"
    using bound by (simp add: run_bound_def)
  have "length (p # w) \<le> Suc n" using allb max' by blast
  then show "length w \<le> n" by simp
qed

lemma jump_free_run_bound:
  assumes jf: "jump_free P"
    and pc: "\<forall>q < n_procs P. pc_of s q \<le> length (code P q)"
    and fuel: "rem_steps P s \<le> fuel"
  shows "run_bound P s fuel"
proof (unfold run_bound_def, intro allI impI)
  fix w
  assume max: "maximal_run P s w"
  obtain sf where run: "run P s w = Some sf"
    using max by (auto simp: maximal_run_def)
  have "length w \<le> rem_steps P s"
    by (rule jump_free_run_bounded[OF jf run pc])
  then show "length w \<le> fuel" using fuel by simp
qed

definition always_terminates :: "program \<Rightarrow> state \<Rightarrow> bool" where
  "always_terminates P s \<longleftrightarrow>
     (\<forall>w s'. run P s w = Some s' \<longrightarrow> (\<exists>v. maximal_run P s' v))"

lemma always_terminates_self:
  assumes allterm: "always_terminates P s"
  shows "\<exists>w. maximal_run P s w"
proof -
  have reached: "run P s [] = Some s" by simp
  have "\<forall>w s'. run P s w = Some s' \<longrightarrow> (\<exists>v. maximal_run P s' v)"
    using allterm by (simp add: always_terminates_def)
  then show ?thesis using reached by blast
qed

lemma always_terminates_step:
  assumes allterm: "always_terminates P s"
    and step: "step P p s = Some s'"
  shows "always_terminates P s'"
proof (unfold always_terminates_def, intro allI impI)
  fix w s''
  assume reached: "run P s' w = Some s''"
  have from_s: "run P s (p # w) = Some s''" using step reached by simp
  have "\<forall>u t. run P s u = Some t \<longrightarrow> (\<exists>v. maximal_run P t v)"
    using allterm by (simp add: always_terminates_def)
  then show "\<exists>v. maximal_run P s'' v" using from_s by blast
qed

lemma jump_free_run_pc_bound:
  assumes jf: "jump_free P"
    and run: "run P s w = Some s'"
    and pc: "\<forall>q < n_procs P. pc_of s q \<le> length (code P q)"
  shows "\<forall>q < n_procs P. pc_of s' q \<le> length (code P q)"
  using run pc
proof (induct w arbitrary: s)
  case Nil
  then show ?case by simp
next
  case (Cons p ps)
  obtain s1 where step: "step P p s = Some s1" and rest: "run P s1 ps = Some s'"
    using Cons.prems by (auto split: option.splits)
  have pc1: "\<forall>q < n_procs P. pc_of s1 q \<le> length (code P q)"
    by (rule jump_free_step_pc_bound[OF jf step Cons.prems(2)])
  show ?case by (rule Cons.hyps[OF rest pc1])
qed

lemma jump_free_maximal_exists:
  assumes jf: "jump_free P"
    and pc: "\<forall>q < n_procs P. pc_of s q \<le> length (code P q)"
  shows "\<exists>w. maximal_run P s w"
  using pc
proof (induct "rem_steps P s" arbitrary: s rule: less_induct)
  case (less s)
  show ?case
  proof (cases "terminal P s")
    case True
    have "maximal_run P s []" using True by (simp add: maximal_run_def terminal_def)
    then show ?thesis by blast
  next
    case False
    then obtain p where en: "enabled P p s" by (auto simp: terminal_def)
    have np: "next_op P p s = Some (the (next_op P p s))"
      using enabled_next_the[OF en] by simp
    have step: "step P p s = Some (exec_op p (the (next_op P p s)) s)"
      using enabled_next_the[OF en] by simp
    have pc_step: "\<forall>q < n_procs P.
        pc_of (exec_op p (the (next_op P p s)) s) q \<le> length (code P q)"
      by (rule jump_free_step_pc_bound[OF jf step less.prems])
    have dec: "rem_steps P (exec_op p (the (next_op P p s)) s) < rem_steps P s"
      by (rule rem_steps_step[OF jf step less.prems])
    have "\<exists>w. maximal_run P (exec_op p (the (next_op P p s)) s) w"
      by (rule less.hyps[OF dec pc_step])
    then obtain w where max: "maximal_run P (exec_op p (the (next_op P p s)) s) w"
      by blast
    have "maximal_run P s (p # w)"
      by (rule maximal_run_cons[OF en np max])
    then show ?thesis by blast
  qed
qed

lemma jump_free_always_terminates:
  assumes jf: "jump_free P"
    and pc: "\<forall>q < n_procs P. pc_of s q \<le> length (code P q)"
  shows "always_terminates P s"
proof (unfold always_terminates_def, intro allI impI)
  fix w s'
  assume run: "run P s w = Some s'"
  have pc': "\<forall>q < n_procs P. pc_of s' q \<le> length (code P q)"
    by (rule jump_free_run_pc_bound[OF jf run pc])
  show "\<exists>v. maximal_run P s' v"
    by (rule jump_free_maximal_exists[OF jf pc'])
qed

lemma run_bound_zero_terminal:
  assumes allterm: "always_terminates P s"
    and bound: "run_bound P s 0"
  shows "terminal P s"
proof (rule ccontr)
  assume live: "\<not> terminal P s"
  then obtain p where en: "enabled P p s" by (auto simp: terminal_def)
  have np: "next_op P p s = Some (the (next_op P p s))"
    using enabled_next_the[OF en] by simp
  have step: "step P p s = Some (exec_op p (the (next_op P p s)) s)"
    using enabled_next_the[OF en] by simp
  have term_child: "always_terminates P (exec_op p (the (next_op P p s)) s)"
    by (rule always_terminates_step[OF allterm step])
  obtain w where max: "maximal_run P (exec_op p (the (next_op P p s)) s) w"
    using always_terminates_self[OF term_child] by blast
  have max': "maximal_run P s (p # w)"
    by (rule maximal_run_cons[OF en np max])
  have allb: "\<forall>w. maximal_run P s w \<longrightarrow> length w \<le> 0"
    using bound by (simp add: run_bound_def)
  have "length (p # w) \<le> 0" using allb max' by blast
  then show False by simp
qed

lemma jump_free_run_bound_zero_terminal:
  assumes jf: "jump_free P"
    and pc: "\<forall>q < n_procs P. pc_of s q \<le> length (code P q)"
    and bound: "run_bound P s 0"
  shows "terminal P s"
  by (rule run_bound_zero_terminal[OF jump_free_always_terminates[OF jf pc] bound])

lemma covers_fuel_terminal:
  assumes "terminal P s"
  shows "covers_fuel fuel P s Sleep W"
  using assms by (cases fuel) simp_all

lemma covers_fuel_ready:
  assumes cov: "covers_fuel (Suc n) P s Sleep W"
    and live: "\<not> terminal P s"
  shows "seq_tree_covers P s Sleep (wake_ready P s Sleep W) \<and>
     (\<forall>p. p \<in> awake_roots P s Sleep (wake_ready P s Sleep W) \<longrightarrow>
        covers_fuel n P
          (exec_op p (the (next_op P p s)) s)
          (sleep_update P s (the (next_op P p s)) Sleep)
          (wt_child (wake_ready P s Sleep W) p))"
  using cov live by (simp add: Let_def)

lemma open_covers_fuel:
  assumes allterm: "always_terminates P s"
    and openW: "wt_open W"
    and bound: "run_bound P s fuel"
  shows "covers_fuel fuel P s Sleep W"
  using allterm openW bound
proof (induct fuel arbitrary: s Sleep W)
  case 0
  have term0: "always_terminates P s" using 0 by simp
  have bound0: "run_bound P s 0" using 0 by simp
  have "terminal P s"
    by (rule run_bound_zero_terminal[OF term0 bound0])
  then show ?case by simp
next
  case (Suc n)
  have alltermS: "always_terminates P s" using Suc.prems by simp
  have openS: "wt_open W" using Suc.prems by simp
  have boundS: "run_bound P s (Suc n)" using Suc.prems by simp
  show ?case
  proof (cases "terminal P s")
    case True
    then show ?thesis by simp
  next
    case False
    have ready: "seq_tree_covers P s Sleep (wake_ready P s Sleep W)"
      by (rule open_seq_tree_covers[OF openS])
    have kids: "\<forall>p. p \<in> awake_roots P s Sleep (wake_ready P s Sleep W) \<longrightarrow>
        covers_fuel n P
          (exec_op p (the (next_op P p s)) s)
          (sleep_update P s (the (next_op P p s)) Sleep)
          (wt_child (wake_ready P s Sleep W) p)"
    proof (intro allI impI)
      fix p
      assume pin: "p \<in> awake_roots P s Sleep (wake_ready P s Sleep W)"
      have en: "enabled P p s" using pin by (simp add: awake_roots_def)
      have awake: "p \<notin> Sleep" using pin by (simp add: awake_roots_def)
      have np: "next_op P p s = Some (the (next_op P p s))"
        using enabled_next_the[OF en] by simp
      have step: "step P p s = Some (exec_op p (the (next_op P p s)) s)"
        using enabled_next_the[OF en] by simp
      have term_child: "always_terminates P (exec_op p (the (next_op P p s)) s)"
        by (rule always_terminates_step[OF alltermS step])
      have leaf: "wt_child (wake_ready P s Sleep W) p = WLeaf"
        by (rule wake_ready_open_child_leaf[OF openS en awake])
      have open_child: "wt_open (wt_child (wake_ready P s Sleep W) p)"
        using leaf by simp
      have bound_child: "run_bound P (exec_op p (the (next_op P p s)) s) n"
        by (rule run_bound_step[OF boundS en np])
      show "covers_fuel n P
          (exec_op p (the (next_op P p s)) s)
          (sleep_update P s (the (next_op P p s)) Sleep)
          (wt_child (wake_ready P s Sleep W) p)"
        by (rule Suc.hyps[OF term_child open_child bound_child])
    qed
    show ?thesis using False ready kids by (simp add: Let_def)
  qed
qed

lemma jump_free_open_covers_fuel:
  assumes jf: "jump_free P"
    and pc: "\<forall>q < n_procs P. pc_of s q \<le> length (code P q)"
    and openW: "wt_open W"
    and bound: "run_bound P s fuel"
  shows "covers_fuel fuel P s Sleep W"
  by (rule open_covers_fuel[OF jump_free_always_terminates[OF jf pc] openW bound])

definition ready_covers ::
  "nat \<Rightarrow> program \<Rightarrow> state \<Rightarrow> pid set \<Rightarrow> wtree \<Rightarrow> bool"
where
  "ready_covers n P s Sleep W \<longleftrightarrow>
     seq_tree_covers P s Sleep W \<and>
     (\<forall>p. p \<in> awake_roots P s Sleep W \<longrightarrow>
        covers_fuel n P
          (exec_op p (the (next_op P p s)) s)
          (sleep_update P s (the (next_op P p s)) Sleep)
          (wt_child W p))"

lemma covers_fuel_Suc_ready:
  "covers_fuel (Suc n) P s Sleep W \<longleftrightarrow>
     terminal P s \<or> ready_covers n P s Sleep (wake_ready P s Sleep W)"
  by (simp add: ready_covers_def Let_def)

lemma open_ready_covers:
  assumes allterm: "always_terminates P s"
    and openW: "wt_open W"
    and bound: "run_bound P s (Suc n)"
    and live: "\<not> terminal P s"
  shows "ready_covers n P s Sleep (wake_ready P s Sleep W)"
proof -
  have cov: "covers_fuel (Suc n) P s Sleep W"
    by (rule open_covers_fuel[OF allterm openW bound])
  have "seq_tree_covers P s Sleep (wake_ready P s Sleep W) \<and>
     (\<forall>p. p \<in> awake_roots P s Sleep (wake_ready P s Sleep W) \<longrightarrow>
        covers_fuel n P
          (exec_op p (the (next_op P p s)) s)
          (sleep_update P s (the (next_op P p s)) Sleep)
          (wt_child (wake_ready P s Sleep W) p))"
    by (rule covers_fuel_ready[OF cov live])
  then show ?thesis by (simp add: ready_covers_def)
qed

lemma ready_covers_imp_tree_covers:
  assumes cov: "ready_covers n P s Sleep W"
  shows "tree_covers P s Sleep W"
proof -
  have seq: "seq_tree_covers P s Sleep W" using cov by (simp add: ready_covers_def)
  show ?thesis by (rule seq_tree_covers_imp_tree_covers[OF seq])
qed

lemma wt_roots_insert_singleton_cases:
  assumes root: "p \<in> wt_roots (wt_insert [r] W)"
  shows "p \<in> wt_roots W \<or> p = r"
proof (cases W)
  case WLeaf
  have "wt_insert [r] W = WLeaf" using WLeaf by simp
  then have "p \<in> wt_roots W" using root WLeaf by (simp add: wt_roots_def)
  then show ?thesis by simp
next
  case (WNode ch)
  have root': "p \<in> wt_roots (wt_insert [r] (WNode ch))"
    using root WNode by simp
  show ?thesis
  proof (cases "p = r")
    case True
    then show ?thesis by simp
  next
    case False
    have ins: "wt_insert [r] (WNode ch) =
        WNode (ch(r := Some (wt_insert [] (case ch r of None \<Rightarrow> wt_empty | Some t \<Rightarrow> t))))"
      by simp
    have "ch p \<noteq> None"
    proof -
      have "p \<in> wt_roots (WNode (ch(r := Some (wt_insert []
          (case ch r of None \<Rightarrow> wt_empty | Some t \<Rightarrow> t)))))"
        using root' ins by simp
      then have "(ch(r := Some (wt_insert []
          (case ch r of None \<Rightarrow> wt_empty | Some t \<Rightarrow> t)))) p \<noteq> None"
        by (simp add: wt_roots_def)
      then show ?thesis using False by simp
    qed
    then have "p \<in> wt_roots W" using WNode by (simp add: wt_roots_def)
    then show ?thesis by simp
  qed
qed

lemma awake_root_insert_other:
  assumes pin: "p \<in> awake_roots P s Sleep (wt_insert [r] W)"
    and ne: "p \<noteq> r"
  shows "p \<in> awake_roots P s Sleep W"
proof -
  have root: "p \<in> wt_roots (wt_insert [r] W)" using pin by (simp add: awake_roots_def)
  have en: "enabled P p s" using pin by (simp add: awake_roots_def)
  have awake: "p \<notin> Sleep" using pin by (simp add: awake_roots_def)
  have "p \<in> wt_roots W \<or> p = r"
    by (rule wt_roots_insert_singleton_cases[OF root])
  then have root0: "p \<in> wt_roots W" using ne by blast
  show ?thesis using root0 en awake by (simp add: awake_roots_def)
qed

lemma ready_covers_insert_singleton:
  assumes allterm: "always_terminates P s"
    and bound: "run_bound P s (Suc n)"
    and cov: "ready_covers n P s Sleep W"
  shows "ready_covers n P s Sleep (wt_insert [r] W)"
proof -
  have seq0: "seq_tree_covers P s Sleep W" using cov by (simp add: ready_covers_def)
  have kids0: "\<forall>p. p \<in> awake_roots P s Sleep W \<longrightarrow>
      covers_fuel n P
        (exec_op p (the (next_op P p s)) s)
        (sleep_update P s (the (next_op P p s)) Sleep)
        (wt_child W p)"
    using cov by (simp add: ready_covers_def)
  have seq: "seq_tree_covers P s Sleep (wt_insert [r] W)"
    by (rule seq_tree_covers_insert[OF seq0])
  have kids: "\<forall>p. p \<in> awake_roots P s Sleep (wt_insert [r] W) \<longrightarrow>
      covers_fuel n P
        (exec_op p (the (next_op P p s)) s)
        (sleep_update P s (the (next_op P p s)) Sleep)
        (wt_child (wt_insert [r] W) p)"
  proof (intro allI impI)
    fix p
    assume pin: "p \<in> awake_roots P s Sleep (wt_insert [r] W)"
    show "covers_fuel n P
        (exec_op p (the (next_op P p s)) s)
        (sleep_update P s (the (next_op P p s)) Sleep)
        (wt_child (wt_insert [r] W) p)"
    proof (cases "p = r")
      case True
      have en: "enabled P p s" using pin by (simp add: awake_roots_def)
      have np: "next_op P p s = Some (the (next_op P p s))"
        using enabled_next_the[OF en] by simp
      have step: "step P p s = Some (exec_op p (the (next_op P p s)) s)"
        using enabled_next_the[OF en] by simp
      have term_child: "always_terminates P (exec_op p (the (next_op P p s)) s)"
        by (rule always_terminates_step[OF allterm step])
      have leaf: "wt_child (wt_insert [r] W) p = WLeaf"
        using True by (simp add: wt_insert_singleton_makes_leaf)
      have open_child: "wt_open (wt_child (wt_insert [r] W) p)"
        using leaf by simp
      have bound_child: "run_bound P (exec_op p (the (next_op P p s)) s) n"
        by (rule run_bound_step[OF bound en np])
      have "covers_fuel n P
          (exec_op p (the (next_op P p s)) s)
          (sleep_update P s (the (next_op P p s)) Sleep)
          (wt_child (wt_insert [r] W) p)"
        by (rule open_covers_fuel[OF term_child open_child bound_child])
      then show ?thesis by simp
    next
      case False
      have pin0: "p \<in> awake_roots P s Sleep W"
        by (rule awake_root_insert_other[OF pin False])
      have child_cov: "covers_fuel n P
          (exec_op p (the (next_op P p s)) s)
          (sleep_update P s (the (next_op P p s)) Sleep)
          (wt_child W p)"
        using kids0 pin0 by blast
      have ne: "r \<noteq> p" using False by simp
      have same: "wt_child (wt_insert [r] W) p = wt_child W p"
        by (rule wt_insert_other_child[OF ne])
      show ?thesis using child_cov same by simp
    qed
  qed
  show ?thesis using seq kids by (simp add: ready_covers_def)
qed

lemma ready_covers_insert_races_singletons:
  assumes allterm: "always_terminates P s"
    and bound: "run_bound P s (Suc n)"
    and ones: "\<forall>x\<in>set rs. fst x = d \<longrightarrow> length (snd x) = 1"
    and cov: "ready_covers n P s Sleep W"
  shows "ready_covers n P s Sleep (insert_races_at d rs W)"
  using ones cov
proof (induct rs arbitrary: W)
  case Nil
  then show ?case by simp
next
  case (Cons x xs)
  have ones_xs: "\<forall>y\<in>set xs. fst y = d \<longrightarrow> length (snd y) = 1"
    using Cons.prems(1) by simp
  show ?case
  proof (cases "fst x = d")
    case False
    have cov_xs: "ready_covers n P s Sleep (insert_races_at d xs W)"
      by (rule Cons.hyps[OF ones_xs Cons.prems(2)])
    then show ?thesis using False by simp
  next
    case True
    have len: "length (snd x) = 1" using Cons.prems(1) True by simp
    have seq: "snd x = [hd (snd x)]" by (rule length_one_eq_hd[OF len])
    have cov1: "ready_covers n P s Sleep (wt_insert [hd (snd x)] W)"
      by (rule ready_covers_insert_singleton[OF allterm bound Cons.prems(2)])
    have "ready_covers n P s Sleep (insert_races_at d xs (wt_insert [hd (snd x)] W))"
      by (rule Cons.hyps[OF ones_xs cov1])
    then show ?thesis using True seq by simp
  qed
qed

text \<open>
  In the present formal model a seeded child is a leaf, and insertion into
  a leaf leaves a leaf. Every enabled process outside the sleep set is
  therefore explored with an open child, and the race-inserting search
  follows sleep-set search from an open tree. The checker seeds a
  non-leaf empty child, so a later reversal of length at least two can
  leave a partial child there.
\<close>

definition seeded_shape ::
  "program \<Rightarrow> state \<Rightarrow> pid set \<Rightarrow> wtree \<Rightarrow> bool"
where
  "seeded_shape P s Sleep W \<longleftrightarrow>
     (\<forall>p. enabled P p s \<and> p \<notin> Sleep \<longrightarrow>
        p \<in> wt_roots W \<and> wt_child W p = WLeaf)"

lemma wt_child_insert_leaf:
  assumes leaf: "wt_child W q = WLeaf"
  shows "wt_child (wt_insert seq W) q = WLeaf"
  using leaf
proof (induct seq arbitrary: W)
  case Nil
  show ?case
  proof (cases W)
    case WLeaf
    then show ?thesis by simp
  next
    case (WNode ch)
    have "wt_insert [] W = WLeaf" using WNode by simp
    then have "wt_child (wt_insert [] W) q = wt_child WLeaf q" by simp
    then show ?thesis by simp
  qed
next
  case (Cons p ps)
  show ?case
  proof (cases W)
    case WLeaf
    then show ?thesis by simp
  next
    case (WNode ch)
    show ?thesis
    proof (cases "q = p")
      case True
      have child_p: "wt_child W p = WLeaf" using Cons.prems True by simp
      have ins_child: "wt_child (wt_insert (p # ps) W) p =
          wt_insert ps (wt_child W p)"
        using WNode by (cases "ch p") simp_all
      have "wt_insert ps WLeaf = WLeaf" by (rule wt_insert_leaf_any)
      then have "wt_child (wt_insert (p # ps) W) p = WLeaf"
        using ins_child child_p by simp
      then show ?thesis using True by simp
    next
      case False
      have same: "wt_child (wt_insert (p # ps) W) q = wt_child W q"
      proof (cases "ch q")
        case None
        then show ?thesis using WNode False by simp
      next
        case (Some t)
        then show ?thesis using WNode False by simp
      qed
      then show ?thesis using Cons.prems by simp
    qed
  qed
qed

lemma seeded_shape_insert:
  assumes shape: "seeded_shape P s Sleep W"
  shows "seeded_shape P s Sleep (wt_insert seq W)"
proof (unfold seeded_shape_def, intro allI impI)
  fix p
  assume ea: "enabled P p s \<and> p \<notin> Sleep"
  have root: "p \<in> wt_roots W" and leaf: "wt_child W p = WLeaf"
    using shape ea by (auto simp: seeded_shape_def)
  have root': "p \<in> wt_roots (wt_insert seq W)"
    using root wt_roots_insert_subset by blast
  have leaf': "wt_child (wt_insert seq W) p = WLeaf"
    by (rule wt_child_insert_leaf[OF leaf])
  show "p \<in> wt_roots (wt_insert seq W) \<and>
      wt_child (wt_insert seq W) p = WLeaf"
    using root' leaf' by simp
qed

lemma seeded_shape_insert_races:
  assumes shape: "seeded_shape P s Sleep W"
  shows "seeded_shape P s Sleep (insert_races_at d rs W)"
  using shape
proof (induct rs arbitrary: W)
  case Nil
  then show ?case by simp
next
  case (Cons r rs)
  have step: "seeded_shape P s Sleep
      (if fst r = d then wt_insert (snd r) W else W)"
  proof (cases "fst r = d")
    case True
    have "seeded_shape P s Sleep (wt_insert (snd r) W)"
      by (rule seeded_shape_insert[OF Cons.prems])
    then show ?thesis using True by simp
  next
    case False
    then show ?thesis using Cons.prems by simp
  qed
  have "seeded_shape P s Sleep (insert_races_at d rs
      (if fst r = d then wt_insert (snd r) W else W))"
    by (rule Cons.hyps[OF step])
  then show ?case by simp
qed

lemma seeded_shape_sleep:
  assumes shape: "seeded_shape P s Sleep W"
  shows "seeded_shape P s (insert q Sleep) W"
proof (unfold seeded_shape_def, intro allI impI)
  fix p
  assume ea: "enabled P p s \<and> p \<notin> insert q Sleep"
  then have ea0: "enabled P p s \<and> p \<notin> Sleep" by simp
  show "p \<in> wt_roots W \<and> wt_child W p = WLeaf"
    using shape ea0 by (simp add: seeded_shape_def)
qed

lemma wake_ready_seeded:
  assumes openW: "wt_open W"
  shows "seeded_shape P s Sleep (wake_ready P s Sleep W)"
proof (unfold seeded_shape_def, intro allI impI)
  fix p
  assume ea: "enabled P p s \<and> p \<notin> Sleep"
  then have en: "enabled P p s" and awake: "p \<notin> Sleep" by simp_all
  have root: "p \<in> wt_roots (wake_ready P s Sleep W)"
    by (rule wake_ready_open_root[OF openW en awake])
  have leaf: "wt_child (wake_ready P s Sleep W) p = WLeaf"
    by (rule wake_ready_open_child_leaf[OF openW en awake])
  show "p \<in> wt_roots (wake_ready P s Sleep W) \<and>
      wt_child (wake_ready P s Sleep W) p = WLeaf"
    using root leaf by simp
qed

lemma seeded_next_none:
  assumes shape: "seeded_shape P s Sleep W"
    and none: "dpor_next P s Sleep W Done = None"
    and bound: "p < n_procs P"
  shows "\<not> (enabled P p s \<and> p \<notin> Sleep \<and> p \<notin> Done)"
proof
  assume cand: "enabled P p s \<and> p \<notin> Sleep \<and> p \<notin> Done"
  then have en: "enabled P p s" and awake: "p \<notin> Sleep" and nd: "p \<notin> Done"
    by simp_all
  have root: "p \<in> wt_roots W"
    using shape en awake by (simp add: seeded_shape_def)
  have mem: "p \<in> set [q\<leftarrow>proc_order P.
      q \<notin> Done \<and> enabled P q s \<and> q \<notin> Sleep \<and> q \<in> wt_roots W]"
  proof -
    have "p \<in> set (proc_order P)" using bound by (simp add: proc_order_def)
    then show ?thesis using nd en awake root by simp
  qed
  have nonempty: "[q\<leftarrow>proc_order P.
      q \<notin> Done \<and> enabled P q s \<and> q \<notin> Sleep \<and> q \<in> wt_roots W] \<noteq> []"
  proof
    assume empty: "[q\<leftarrow>proc_order P.
        q \<notin> Done \<and> enabled P q s \<and> q \<notin> Sleep \<and> q \<in> wt_roots W] = []"
    have "p \<in> set [q\<leftarrow>proc_order P.
        q \<notin> Done \<and> enabled P q s \<and> q \<notin> Sleep \<and> q \<in> wt_roots W]"
      by (rule mem)
    then show False using empty by simp
  qed
  then obtain r rs where
    "[q\<leftarrow>proc_order P.
        q \<notin> Done \<and> enabled P q s \<and> q \<notin> Sleep \<and> q \<in> wt_roots W] = r # rs"
    by (cases "[q\<leftarrow>proc_order P.
        q \<notin> Done \<and> enabled P q s \<and> q \<notin> Sleep \<and> q \<in> wt_roots W]") auto
  then have "dpor_next P s Sleep W Done = Some r"
    by (simp add: dpor_next_def)
  then show False using none by simp
qed

lemma seeded_no_candidates:
  assumes shape: "seeded_shape P s Sleep W"
    and none: "dpor_next P s Sleep W Done = None"
    and sub: "Done \<subseteq> {..<n_procs P}"
  shows "\<forall>p\<in>set [q\<leftarrow>proc_order P. q \<notin> Done]. \<not> (enabled P p s \<and> p \<notin> Sleep)"
proof (rule ballI)
  fix p
  assume "p \<in> set [q\<leftarrow>proc_order P. q \<notin> Done]"
  then have bound: "p < n_procs P" and nd: "p \<notin> Done"
    by (auto simp: proc_order_def)
  have "\<not> (enabled P p s \<and> p \<notin> Sleep \<and> p \<notin> Done)"
    by (rule seeded_next_none[OF shape none bound])
  then show "\<not> (enabled P p s \<and> p \<notin> Sleep)" using nd by simp
qed

lemma seeded_next_split:
  assumes shape: "seeded_shape P s Sleep W"
    and nxt: "dpor_next P s Sleep W Done = Some p"
  shows "\<exists>pref suff.
      [q\<leftarrow>proc_order P. q \<notin> Done] = pref @ p # suff \<and>
      (\<forall>q\<in>set pref. \<not> (enabled P q s \<and> q \<notin> Sleep))"
proof -
  let ?rest = "[q\<leftarrow>proc_order P. q \<notin> Done]"
  let ?Q = "\<lambda>q. enabled P q s \<and> q \<notin> Sleep \<and> q \<in> wt_roots W"
  let ?cands = "[q\<leftarrow>proc_order P.
      q \<notin> Done \<and> enabled P q s \<and> q \<notin> Sleep \<and> q \<in> wt_roots W]"
  have cands_eq: "?cands = filter ?Q ?rest" by simp
  have nonempty: "?cands \<noteq> []"
  proof
    assume "?cands = []"
    then have "dpor_next P s Sleep W Done = None" by (simp add: dpor_next_def)
    then show False using nxt by simp
  qed
  have hd: "hd ?cands = p"
  proof -
    obtain r rs where cands: "?cands = r # rs"
    proof (cases ?cands)
      case Nil
      then show ?thesis using nonempty by simp
    next
      case (Cons r rs)
      then show ?thesis by (rule that)
    qed
    have "dpor_next P s Sleep W Done = Some r"
      using cands by (simp add: dpor_next_def)
    then have "r = p" using nxt by simp
    then show ?thesis using cands by simp
  qed
  have p_cands: "p \<in> set ?cands"
  proof -
    have "hd ?cands \<in> set ?cands"
    proof (cases ?cands)
      case Nil
      then show ?thesis using nonempty by simp
    next
      case Cons
      then show ?thesis by simp
    qed
    then show ?thesis using hd by simp
  qed
  have p_rest: "p \<in> set ?rest"
  proof -
    have filt: "p \<in> set (filter ?Q ?rest)"
      unfolding cands_eq[symmetric]
      by (rule p_cands)
    have sub: "set (filter ?Q ?rest) \<subseteq> set ?rest"
    proof (rule subsetI)
      fix x
      assume "x \<in> set (filter ?Q ?rest)"
      then show "x \<in> set ?rest" by (induct ?rest) auto
    qed
    show ?thesis by (rule subsetD[OF sub filt])
  qed
  obtain pref suff where split0: "?rest = pref @ p # suff" and no_p: "p \<notin> set pref"
  proof -
    have ex: "\<exists>pref suff. ?rest = pref @ p # suff \<and> p \<notin> set pref"
      by (rule split_list_first[OF p_rest])
    show ?thesis
    proof (rule exE[OF ex])
      fix pref0
      assume "\<exists>suff. ?rest = pref0 @ p # suff \<and> p \<notin> set pref0"
      then show ?thesis
      proof (rule exE)
        fix suff0
        assume both: "?rest = pref0 @ p # suff0 \<and> p \<notin> set pref0"
        have "?rest = pref0 @ p # suff0" using both by simp
        moreover have "p \<notin> set pref0" using both by simp
        ultimately show ?thesis by (rule that)
      qed
    qed
  qed
  have skip: "\<forall>q\<in>set pref. \<not> (enabled P q s \<and> q \<notin> Sleep)"
  proof (rule ballI)
    fix q
    assume qpref: "q \<in> set pref"
    show "\<not> (enabled P q s \<and> q \<notin> Sleep)"
    proof
      assume ea: "enabled P q s \<and> q \<notin> Sleep"
      have en: "enabled P q s" and awake: "q \<notin> Sleep" using ea by simp_all
      have root: "q \<in> wt_roots W"
        using shape en awake by (simp add: seeded_shape_def)
      have filt_ne: "filter ?Q ?rest \<noteq> []"
        unfolding cands_eq[symmetric]
        by (rule nonempty)
      have filt_hd: "hd (filter ?Q ?rest) = p"
        unfolding cands_eq[symmetric]
        by (rule hd)
      have "\<not> ?Q q"
        by (rule filter_prefix_not_hd[OF split0 no_p filt_ne filt_hd qpref])
      then show False using en awake root by simp
    qed
  qed
  show ?thesis
  proof (rule exI[where x = pref])
    show "\<exists>suff.
        [q\<leftarrow>proc_order P. q \<notin> Done] = pref @ p # suff \<and>
        (\<forall>q\<in>set pref. \<not> (enabled P q s \<and> q \<notin> Sleep))"
    proof (rule exI[where x = suff])
      show "[q\<leftarrow>proc_order P. q \<notin> Done] = pref @ p # suff \<and>
          (\<forall>q\<in>set pref. \<not> (enabled P q s \<and> q \<notin> Sleep))"
        using split0 skip by simp
    qed
  qed
qed

lemma dpor_loop_eq_sleep_seeded:
  assumes ih: "\<And>s' Sleep' W' es' C' path' s0'.
      wt_open W' \<Longrightarrow>
      replay P s0' clock0 0 path' = Some (es', s', C') \<Longrightarrow>
      fst (dpor_explore fuel P s' Sleep' W' es' C') = sleep_explore fuel P s' Sleep'"
    and shape: "seeded_shape P s Sleep W"
    and rep: "replay P s0 clock0 0 path = Some (es, s, C)"
    and bound: "n_procs P \<le> card Done + n"
    and sub: "Done \<subseteq> {..<n_procs P}"
  shows "fst (dpor_loop n fuel P s Sleep W es C Done) =
      sleep_from fuel P s Sleep [q\<leftarrow>proc_order P. q \<notin> Done]"
  using shape rep bound sub
proof (induct n arbitrary: Sleep W Done)
  case 0
  have prems0: "seeded_shape P s Sleep W \<and>
      replay P s0 clock0 0 path = Some (es, s, C) \<and>
      n_procs P \<le> card Done + 0 \<and>
      Done \<subseteq> {..<n_procs P}"
    using 0 by simp
  have none: "dpor_next P s Sleep W Done = None"
  proof (rule ccontr)
    assume "dpor_next P s Sleep W Done \<noteq> None"
    then obtain p where nxt: "dpor_next P s Sleep W Done = Some p"
      by (cases "dpor_next P s Sleep W Done") auto
    have nd: "p \<notin> Done" using dpor_next_some_root[OF nxt] by simp
    have p_bound: "p < n_procs P"
    proof -
      have "enabled P p s" using dpor_next_some_root[OF nxt] by simp
      then show ?thesis by (rule enabled_imp_pid_bound)
    qed
    have p_in: "p \<in> {..<n_procs P}" using p_bound by simp
    have sub0: "Done \<subseteq> {..<n_procs P}" using prems0 by simp
    have fin: "finite {..<n_procs P}" by simp
    have "Done \<subset> {..<n_procs P}"
    proof (rule psubsetI)
      show "Done \<subseteq> {..<n_procs P}" by (rule sub0)
      show "Done \<noteq> {..<n_procs P}"
      proof
        assume "Done = {..<n_procs P}"
        then have "p \<in> Done" using p_in by simp
        then show False using nd by simp
      qed
    qed
    then have "card Done < card {..<n_procs P}"
      by (rule psubset_card_mono[OF fin])
    then have "card Done < n_procs P" by simp
    then show False using prems0 by simp
  qed
  have loop0: "fst (dpor_loop 0 fuel P s Sleep W es C Done) = {}"
    by (simp add: dpor_loop_zero)
  have shape0: "seeded_shape P s Sleep W" using prems0 by simp
  have sub0: "Done \<subseteq> {..<n_procs P}" using prems0 by simp
  have nocand: "\<forall>p\<in>set [q\<leftarrow>proc_order P. q \<notin> Done]. \<not> (enabled P p s \<and> p \<notin> Sleep)"
    by (rule seeded_no_candidates[OF shape0 none sub0])
  have "sleep_from fuel P s Sleep [q\<leftarrow>proc_order P. q \<notin> Done] = {}"
    by (rule sleep_from_no_candidates[OF nocand])
  then show ?case using loop0 by simp
next
  case (Suc n)
  show ?case
  proof (cases "dpor_next P s Sleep W Done")
    case None
    have loopn: "fst (dpor_loop (Suc n) fuel P s Sleep W es C Done) = {}"
      using None by (simp add: dpor_loop_none)
    have shapeS: "seeded_shape P s Sleep W" using Suc.prems by simp
    have subS: "Done \<subseteq> {..<n_procs P}" using Suc.prems by simp
    have nocand: "\<forall>p\<in>set [q\<leftarrow>proc_order P. q \<notin> Done]. \<not> (enabled P p s \<and> p \<notin> Sleep)"
      by (rule seeded_no_candidates[OF shapeS None subS])
    have "sleep_from fuel P s Sleep [q\<leftarrow>proc_order P. q \<notin> Done] = {}"
      by (rule sleep_from_no_candidates[OF nocand])
    then show ?thesis using loopn by simp
  next
    case (Some p)
    have en: "enabled P p s" and awake: "p \<notin> Sleep" and nd: "p \<notin> Done"
      using dpor_next_some_root[OF Some] by simp_all
    have np: "next_op P p s = Some (the (next_op P p s))"
      using enabled_next_the[OF en] by simp
    let ?a = "the (next_op P p s)"
    let ?found = "race_items es p ?a"
    let ?W1 = "insert_races_at (length es) ?found W"
    let ?child = "extend_event p ?a es C"
    let ?rec = "dpor_explore fuel P (exec_op p ?a s)
        (sleep_update P s ?a Sleep) (wt_child ?W1 p) (fst ?child) (snd ?child)"
    let ?W2 = "insert_races_at (length es) (snd ?rec) ?W1"
    let ?rest = "dpor_loop n fuel P s (insert p Sleep) ?W2 es C (insert p Done)"
    have W1: "?W1 = W" by (rule race_items_insert_id)
    have unfold: "fst (dpor_loop (Suc n) fuel P s Sleep W es C Done) =
        (#) p ` fst ?rec \<union> fst ?rest"
    proof -
      have "dpor_loop (Suc n) fuel P s Sleep W es C Done =
          (let a = the (next_op P p s);
               found = race_items es p a;
               W1 = insert_races_at (length es) found W;
               child = extend_event p a es C;
               rec = dpor_explore fuel P
                       (exec_op p a s)
                       (sleep_update P s a Sleep)
                       (wt_child W1 p)
                       (fst child) (snd child);
               W2 = insert_races_at (length es) (snd rec) W1;
               rest = dpor_loop n fuel P s (insert p Sleep) W2 es C (insert p Done)
           in ((#) p ` fst rec \<union> fst rest,
               found @ ancestor_races (length es) (snd rec) @ snd rest))"
        by (rule dpor_loop_some[OF Some])
      then show ?thesis by (simp add: Let_def)
    qed
    have shapeS: "seeded_shape P s Sleep W" using Suc.prems by simp
    obtain pref suff where split: "[q\<leftarrow>proc_order P. q \<notin> Done] = pref @ p # suff"
      and skip: "\<forall>q\<in>set pref. \<not> (enabled P q s \<and> q \<notin> Sleep)"
    proof -
      have ex: "\<exists>pref suff.
          [q\<leftarrow>proc_order P. q \<notin> Done] = pref @ p # suff \<and>
          (\<forall>q\<in>set pref. \<not> (enabled P q s \<and> q \<notin> Sleep))"
        by (rule seeded_next_split[OF shapeS Some])
      show ?thesis
      proof (rule exE[OF ex])
        fix pref0
        assume "\<exists>suff. [q\<leftarrow>proc_order P. q \<notin> Done] = pref0 @ p # suff \<and>
            (\<forall>q\<in>set pref0. \<not> (enabled P q s \<and> q \<notin> Sleep))"
        then show ?thesis
        proof (rule exE)
          fix suff0
          assume both: "[q\<leftarrow>proc_order P. q \<notin> Done] = pref0 @ p # suff0 \<and>
              (\<forall>q\<in>set pref0. \<not> (enabled P q s \<and> q \<notin> Sleep))"
          have "[q\<leftarrow>proc_order P. q \<notin> Done] = pref0 @ p # suff0" using both by simp
          moreover have "\<forall>q\<in>set pref0. \<not> (enabled P q s \<and> q \<notin> Sleep)" using both by simp
          ultimately show ?thesis by (rule that)
        qed
      qed
    qed
    have sleep_split: "sleep_from fuel P s Sleep [q\<leftarrow>proc_order P. q \<notin> Done] =
        (#) p ` sleep_explore fuel P (exec_op p ?a s) (sleep_update P s ?a Sleep) \<union>
        sleep_from fuel P s (insert p Sleep) (pref @ suff)"
    proof -
      have "sleep_from fuel P s Sleep (pref @ p # suff) =
          sleep_from fuel P s Sleep (p # suff)"
        by (rule sleep_from_skip_prefix[OF skip])
      moreover have "sleep_from fuel P s Sleep (p # suff) =
          (#) p ` sleep_explore fuel P (exec_op p ?a s) (sleep_update P s ?a Sleep) \<union>
          sleep_from fuel P s (insert p Sleep) suff"
        by (rule sleep_from_take[OF en awake])
      moreover have "sleep_from fuel P s (insert p Sleep) (pref @ suff) =
          sleep_from fuel P s (insert p Sleep) suff"
      proof -
        have skip': "\<forall>q\<in>set pref. \<not> (enabled P q s \<and> q \<notin> insert p Sleep)"
        proof (rule ballI)
          fix q
          assume "q \<in> set pref"
          then have "\<not> (enabled P q s \<and> q \<notin> Sleep)" using skip by simp
          then show "\<not> (enabled P q s \<and> q \<notin> insert p Sleep)" by simp
        qed
        show ?thesis by (rule sleep_from_skip_prefix[OF skip'])
      qed
      ultimately show ?thesis using split by simp
    qed
    have no_p: "p \<notin> set pref"
    proof -
      have dist: "distinct [q\<leftarrow>proc_order P. q \<notin> Done]"
        by (rule filtered_proc_order_distinct)
      have "distinct (pref @ p # suff)" using dist split by simp
      then show ?thesis by simp
    qed
    have rest_eq: "[q\<leftarrow>proc_order P. q \<notin> insert p Done] = pref @ suff"
      by (rule filter_insert_done[OF split no_p filtered_proc_order_distinct])
    have child_leaf: "wt_child ?W1 p = WLeaf"
    proof -
      have "wt_child W p = WLeaf"
        using shapeS en awake by (simp add: seeded_shape_def)
      then show ?thesis using W1 by simp
    qed
    have child_open: "wt_open (wt_child ?W1 p)" using child_leaf by simp
    have repS: "replay P s0 clock0 0 path = Some (es, s, C)" using Suc.prems by simp
    have child_rep: "replay P s0 clock0 0 (path @ [p]) =
        Some (fst ?child, exec_op p ?a s, snd ?child)"
      by (rule extend_event_replay[OF repS en np])
    have child_eq: "fst ?rec =
        sleep_explore fuel P (exec_op p ?a s) (sleep_update P s ?a Sleep)"
      by (rule ih[OF child_open child_rep])
    have shape1: "seeded_shape P s Sleep ?W1" using shapeS W1 by simp
    have shape2: "seeded_shape P s Sleep ?W2"
      by (rule seeded_shape_insert_races[OF shape1])
    have shape_rest: "seeded_shape P s (insert p Sleep) ?W2"
      by (rule seeded_shape_sleep[OF shape2])
    have p_bound: "p < n_procs P" by (rule enabled_imp_pid_bound[OF en])
    have sub': "insert p Done \<subseteq> {..<n_procs P}"
    proof (rule subsetI)
      fix q
      assume qin: "q \<in> insert p Done"
      show "q \<in> {..<n_procs P}"
      proof (cases "q = p")
        case True
        then show ?thesis using p_bound by simp
      next
        case False
        then have "q \<in> Done" using qin by simp
        then have "q \<in> {..<n_procs P}" using Suc.prems by auto
        then show ?thesis .
      qed
    qed
    have card_bound: "n_procs P \<le> card (insert p Done) + n"
    proof -
      have fin: "finite Done"
      proof -
        have "Done \<subseteq> {..<n_procs P}" using Suc.prems by simp
        then show ?thesis by (rule finite_subset) simp
      qed
      have "card (insert p Done) = Suc (card Done)"
        using nd fin by simp
      then show ?thesis using Suc.prems by simp
    qed
    have rep_rest: "replay P s0 clock0 0 path = Some (es, s, C)" by (rule repS)
    have rest_ih: "fst ?rest =
        sleep_from fuel P s (insert p Sleep) [q\<leftarrow>proc_order P. q \<notin> insert p Done]"
      by (rule Suc.hyps[OF shape_rest rep_rest card_bound sub'])
    have "fst (dpor_loop (Suc n) fuel P s Sleep W es C Done) =
        (#) p ` sleep_explore fuel P (exec_op p ?a s) (sleep_update P s ?a Sleep) \<union>
        sleep_from fuel P s (insert p Sleep) (pref @ suff)"
      using unfold child_eq rest_ih rest_eq by simp
    then show ?thesis using sleep_split by simp
  qed
qed

lemma dpor_explore_eq_sleep_open:
  assumes openW: "wt_open W"
    and rep: "replay P s0 clock0 0 path = Some (es, s, C)"
  shows "fst (dpor_explore fuel P s Sleep W es C) = sleep_explore fuel P s Sleep"
  using openW rep
proof (induct fuel arbitrary: s Sleep W es C path s0)
  case 0
  show ?case
  proof (cases "terminal P s")
    case True
    then have "fst (dpor_explore 0 P s Sleep W es C) = {[]}"
      by (rule dpor_explore_terminal)
    moreover have "sleep_explore 0 P s Sleep = {[]}"
      using True by (simp add: sleep_explore_terminal)
    ultimately show ?thesis by simp
  next
    case False
    then have "dpor_explore 0 P s Sleep W es C = ({}, [])" by simp
    moreover have "sleep_explore 0 P s Sleep = {}" using False by simp
    ultimately show ?thesis by simp
  qed
next
  case (Suc fuel)
  show ?case
  proof (cases "terminal P s")
    case True
    then have "fst (dpor_explore (Suc fuel) P s Sleep W es C) = {[]}"
      by (rule dpor_explore_terminal)
    moreover have "sleep_explore (Suc fuel) P s Sleep = {[]}"
      using True by (simp add: sleep_explore_terminal)
    ultimately show ?thesis by simp
  next
    case False
    have openS: "wt_open W" using Suc.prems by simp
    have shape: "seeded_shape P s Sleep (wake_ready P s Sleep W)"
      by (rule wake_ready_seeded[OF openS])
    have unfold: "dpor_explore (Suc fuel) P s Sleep W es C =
        dpor_loop (n_procs P) fuel P s Sleep (wake_ready P s Sleep W) es C {}"
      using False by simp
    have ih: "\<And>s' Sleep' W' es' C' path' s0'.
        wt_open W' \<Longrightarrow>
        replay P s0' clock0 0 path' = Some (es', s', C') \<Longrightarrow>
        fst (dpor_explore fuel P s' Sleep' W' es' C') = sleep_explore fuel P s' Sleep'"
    proof -
      fix s' Sleep' W' es' C' path' s0'
      assume "wt_open W'" and "replay P s0' clock0 0 path' = Some (es', s', C')"
      then show "fst (dpor_explore fuel P s' Sleep' W' es' C') = sleep_explore fuel P s' Sleep'"
        by (rule Suc.hyps)
    qed
    have repS: "replay P s0 clock0 0 path = Some (es, s, C)" using Suc.prems by simp
    have bound: "n_procs P \<le> card ({}::pid set) + n_procs P" by simp
    have sub: "({}::pid set) \<subseteq> {..<n_procs P}" by simp
    have loop_eq: "fst (dpor_loop (n_procs P) fuel P s Sleep (wake_ready P s Sleep W) es C {}) =
        sleep_from fuel P s Sleep [q\<leftarrow>proc_order P. q \<notin> {}]"
      by (rule dpor_loop_eq_sleep_seeded[OF ih shape repS bound sub])
    have filt: "[q\<leftarrow>proc_order P. q \<notin> {}] = proc_order P" by simp
    have "fst (dpor_explore (Suc fuel) P s Sleep W es C) =
        sleep_from fuel P s Sleep (proc_order P)"
      using unfold loop_eq filt by simp
    moreover have "sleep_explore (Suc fuel) P s Sleep = sleep_from fuel P s Sleep (proc_order P)"
      using False by simp
    ultimately show ?thesis by simp
  qed
qed

theorem dpor_search_covers:
  assumes fuel: "length w \<le> fuel"
    and max: "maximal_run P s w"
  shows "\<exists>w'. w' \<in> dpor_search fuel P s \<and> trace_equiv P s w w'"
proof -
  have rep: "replay P s clock0 0 [] = Some ([], s, clock0)"
    by (rule replay_clock0_nil)
  have eq: "fst (dpor_explore fuel P s {} wt_empty [] clock0) = sleep_explore fuel P s {}"
    by (rule dpor_explore_eq_sleep_open[OF wt_empty_open rep])
  have "\<exists>w'. w' \<in> sleep_explore fuel P s {} \<and> trace_equiv P s w w'"
    by (rule sleep_explore_covers[OF max fuel])
  then obtain w' where mem: "w' \<in> sleep_explore fuel P s {}" and eqv: "trace_equiv P s w w'"
    by blast
  have "w' \<in> dpor_search fuel P s"
    using mem eq by (simp add: dpor_search_def)
  then show ?thesis using eqv by blast
qed

end
