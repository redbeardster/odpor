theory Opdr_SourceSleep
  imports Opdr_SourceSearch
begin

text \<open>
  Source sets and sleep sets together. A process is followed only when it
  belongs to the source set and is awake. Coverage holds when the awake
  source set is a source set for every state and sleep set. Wakeup-tree
  seeds and reversal insertion preserve that property. A non-empty
  reversal starts with an event that is enabled at the ancestor state.
  When the reversal is the racing process alone and its operation is not
  a mutex operation, that process is enabled at the ancestor state.
\<close>

definition awake_source :: "program \<Rightarrow> state \<Rightarrow> pid set \<Rightarrow> pid set \<Rightarrow> bool" where
  "awake_source P s Sleep S \<longleftrightarrow> source_set P s {p \<in> S. p \<notin> Sleep}"

lemma awake_source_empty_sleep:
  assumes "source_set P s S"
  shows "awake_source P s {} S"
  using assms by (simp add: awake_source_def)

lemma enabled_awake_source:
  "awake_source P s {} {p. enabled P p s}"
  by (simp add: awake_source_def enabled_source_set)

lemma awake_source_mono:
  assumes src: "awake_source P s Sleep S" and sub: "S \<subseteq> T"
  shows "awake_source P s Sleep T"
proof -
  have sub': "{p \<in> S. p \<notin> Sleep} \<subseteq> {p \<in> T. p \<notin> Sleep}" using sub by blast
  have "source_set P s {p \<in> S. p \<notin> Sleep}" using src by (simp add: awake_source_def)
  then have "source_set P s {p \<in> T. p \<notin> Sleep}"
    by (rule source_set_mono[OF _ sub'])
  then show ?thesis by (simp add: awake_source_def)
qed

fun source_sleep_explore ::
  "nat \<Rightarrow> program \<Rightarrow> state \<Rightarrow> pid set \<Rightarrow> (state \<Rightarrow> pid set) \<Rightarrow> pid list set"
and source_sleep_from ::
  "nat \<Rightarrow> program \<Rightarrow> state \<Rightarrow> pid set \<Rightarrow> (state \<Rightarrow> pid set) \<Rightarrow> pid list \<Rightarrow> pid list set"
where
  "source_sleep_explore 0 P s Sleep Src =
     (if terminal P s then {[]} else {})"
| "source_sleep_explore (Suc fuel) P s Sleep Src =
     (if terminal P s then {[]}
      else source_sleep_from fuel P s Sleep Src (proc_order P))"
| "source_sleep_from fuel P s Sleep Src [] = {}"
| "source_sleep_from fuel P s Sleep Src (p # ps) =
     (if enabled P p s \<and> p \<notin> Sleep \<and> p \<in> Src s then
        (#) p ` source_sleep_explore fuel P
              (exec_op p (the (next_op P p s)) s)
              (sleep_update P s (the (next_op P p s)) Sleep)
              Src
        \<union> source_sleep_from fuel P s (insert p Sleep) Src ps
      else source_sleep_from fuel P s Sleep Src ps)"

lemma source_sleep_explore_terminal:
  assumes "terminal P s"
  shows "source_sleep_explore fuel P s Sleep Src = {[]}"
  by (cases fuel) (simp_all add: assms)

lemma source_sleep_from_skip:
  assumes neg: "\<not> (enabled P p s \<and> p \<notin> Sleep \<and> p \<in> Src s)"
  shows "source_sleep_from fuel P s Sleep Src (p # ps) =
    source_sleep_from fuel P s Sleep Src ps"
proof -
  have unfold: "source_sleep_from fuel P s Sleep Src (p # ps) =
      (if enabled P p s \<and> p \<notin> Sleep \<and> p \<in> Src s then
         (#) p ` source_sleep_explore fuel P
               (exec_op p (the (next_op P p s)) s)
               (sleep_update P s (the (next_op P p s)) Sleep)
               Src
         \<union> source_sleep_from fuel P s (insert p Sleep) Src ps
       else source_sleep_from fuel P s Sleep Src ps)"
    by simp
  show ?thesis using unfold neg by (simp only: if_False)
qed

lemma source_sleep_from_take:
  assumes en: "enabled P p s" and awake: "p \<notin> Sleep" and src: "p \<in> Src s"
  shows "source_sleep_from fuel P s Sleep Src (p # ps) =
    (#) p ` source_sleep_explore fuel P
          (exec_op p (the (next_op P p s)) s)
          (sleep_update P s (the (next_op P p s)) Sleep)
          Src
    \<union> source_sleep_from fuel P s (insert p Sleep) Src ps"
proof -
  have "enabled P p s \<and> p \<notin> Sleep \<and> p \<in> Src s" using en awake src by simp
  then show ?thesis by simp
qed

lemma source_sleep_from_run:
  assumes ih: "\<And>P s Sleep Src w.
      w \<in> source_sleep_explore fuel P s Sleep Src \<Longrightarrow> run P s w \<noteq> None"
    and mem: "w \<in> source_sleep_from fuel P s Sleep Src ps"
  shows "run P s w \<noteq> None"
  using mem
proof (induct ps arbitrary: Sleep w)
  case Nil
  then show ?case by simp
next
  case (Cons p ps)
  show ?case
  proof (cases "enabled P p s \<and> p \<notin> Sleep \<and> p \<in> Src s")
    case False
    have neg: "\<not> (enabled P p s \<and> p \<notin> Sleep \<and> p \<in> Src s)" using False by simp
    have skip: "source_sleep_from fuel P s Sleep Src (p # ps) =
        source_sleep_from fuel P s Sleep Src ps"
    proof (rule source_sleep_from_skip)
      show "\<not> (enabled P p s \<and> p \<notin> Sleep \<and> p \<in> Src s)" by (rule neg)
    qed
    have "w \<in> source_sleep_from fuel P s Sleep Src ps"
      using Cons.prems skip by simp
    then show ?thesis by (rule Cons.hyps)
  next
    case True
    then have en: "enabled P p s" and awake: "p \<notin> Sleep" and src: "p \<in> Src s"
      by simp_all
    have take: "source_sleep_from fuel P s Sleep Src (p # ps) =
        (#) p ` source_sleep_explore fuel P
              (exec_op p (the (next_op P p s)) s)
              (sleep_update P s (the (next_op P p s)) Sleep)
              Src
        \<union> source_sleep_from fuel P s (insert p Sleep) Src ps"
    proof (rule source_sleep_from_take)
      show "enabled P p s" by (rule en)
      show "p \<notin> Sleep" by (rule awake)
      show "p \<in> Src s" by (rule src)
    qed
    have mem': "w \<in> (#) p ` source_sleep_explore fuel P
          (exec_op p (the (next_op P p s)) s)
          (sleep_update P s (the (next_op P p s)) Sleep)
          Src
        \<union> source_sleep_from fuel P s (insert p Sleep) Src ps"
      using Cons.prems take by simp
    show ?thesis
    proof (cases "w \<in> source_sleep_from fuel P s (insert p Sleep) Src ps")
      case True
      then show ?thesis by (rule Cons.hyps)
    next
      case False
      then obtain v where w: "w = p # v"
        and child: "v \<in> source_sleep_explore fuel P
          (exec_op p (the (next_op P p s)) s)
          (sleep_update P s (the (next_op P p s)) Sleep)
          Src"
        using mem' by auto
      have step: "step P p s = Some (exec_op p (the (next_op P p s)) s)"
        using enabled_next_the[OF en] by simp
      have "run P (exec_op p (the (next_op P p s)) s) v \<noteq> None"
        by (rule ih[OF child])
      then show ?thesis using w step by simp
    qed
  qed
qed

lemma source_sleep_explore_run:
  "w \<in> source_sleep_explore fuel P s Sleep Src \<Longrightarrow> run P s w \<noteq> None"
proof (induct fuel arbitrary: P s Sleep Src w)
  case (0 P s Sleep Src w)
  then show ?case by (cases "terminal P s") auto
next
  case (Suc fuel P s Sleep Src w)
  show ?case
  proof (cases "terminal P s")
    case True
    then have "w = []" using Suc.prems by simp
    then show ?thesis by simp
  next
    case False
    have mem: "w \<in> source_sleep_from fuel P s Sleep Src (proc_order P)"
      using Suc.prems False by simp
    have ih: "\<And>P s Sleep Src w.
        w \<in> source_sleep_explore fuel P s Sleep Src \<Longrightarrow> run P s w \<noteq> None"
      using Suc.hyps by blast
    show ?thesis by (rule source_sleep_from_run[OF ih mem])
  qed
qed

lemma source_sleep_from_maximal:
  assumes ih: "\<And>P s Sleep Src w.
      w \<in> source_sleep_explore fuel P s Sleep Src \<Longrightarrow>
        \<exists>s'. run P s w = Some s' \<and> terminal P s'"
    and mem: "w \<in> source_sleep_from fuel P s Sleep Src ps"
  shows "\<exists>s'. run P s w = Some s' \<and> terminal P s'"
  using mem
proof (induct ps arbitrary: Sleep w)
  case Nil
  then show ?case by simp
next
  case (Cons p ps)
  show ?case
  proof (cases "enabled P p s \<and> p \<notin> Sleep \<and> p \<in> Src s")
    case False
    have neg: "\<not> (enabled P p s \<and> p \<notin> Sleep \<and> p \<in> Src s)" using False by simp
    have skip: "source_sleep_from fuel P s Sleep Src (p # ps) =
        source_sleep_from fuel P s Sleep Src ps"
    proof (rule source_sleep_from_skip)
      show "\<not> (enabled P p s \<and> p \<notin> Sleep \<and> p \<in> Src s)" by (rule neg)
    qed
    have "w \<in> source_sleep_from fuel P s Sleep Src ps"
      using Cons.prems skip by simp
    then show ?thesis by (rule Cons.hyps)
  next
    case True
    then have en: "enabled P p s" and awake: "p \<notin> Sleep" and src: "p \<in> Src s"
      by simp_all
    have take: "source_sleep_from fuel P s Sleep Src (p # ps) =
        (#) p ` source_sleep_explore fuel P
              (exec_op p (the (next_op P p s)) s)
              (sleep_update P s (the (next_op P p s)) Sleep)
              Src
        \<union> source_sleep_from fuel P s (insert p Sleep) Src ps"
    proof (rule source_sleep_from_take)
      show "enabled P p s" by (rule en)
      show "p \<notin> Sleep" by (rule awake)
      show "p \<in> Src s" by (rule src)
    qed
    have mem': "w \<in> (#) p ` source_sleep_explore fuel P
          (exec_op p (the (next_op P p s)) s)
          (sleep_update P s (the (next_op P p s)) Sleep)
          Src
        \<union> source_sleep_from fuel P s (insert p Sleep) Src ps"
      using Cons.prems take by simp
    show ?thesis
    proof (cases "w \<in> source_sleep_from fuel P s (insert p Sleep) Src ps")
      case True
      then show ?thesis by (rule Cons.hyps)
    next
      case False
      then obtain v where w: "w = p # v"
        and child: "v \<in> source_sleep_explore fuel P
          (exec_op p (the (next_op P p s)) s)
          (sleep_update P s (the (next_op P p s)) Sleep)
          Src"
        using mem' by auto
      obtain sf where run_child:
          "run P (exec_op p (the (next_op P p s)) s) v = Some sf"
        and fin: "terminal P sf"
        using ih[OF child] by blast
      have step: "step P p s = Some (exec_op p (the (next_op P p s)) s)"
        using enabled_next_the[OF en] by simp
      have "run P s (p # v) = Some sf" using step run_child by simp
      then show ?thesis using w fin by blast
    qed
  qed
qed

lemma source_sleep_explore_maximal:
  assumes "w \<in> source_sleep_explore fuel P s Sleep Src"
  shows "maximal_run P s w"
proof -
  have gen: "\<And>P s Sleep Src w.
      w \<in> source_sleep_explore fuel P s Sleep Src \<Longrightarrow>
        \<exists>s'. run P s w = Some s' \<and> terminal P s'"
  proof (induct fuel)
    case (0 P s Sleep Src w)
    then show ?case by (cases "terminal P s") (auto simp: maximal_run_def)
  next
    case (Suc fuel P s Sleep Src w)
    show ?case
    proof (cases "terminal P s")
      case True
      then have "w = []" using Suc.prems by simp
      then show ?thesis using True by (simp add: maximal_run_def)
    next
      case False
      have mem: "w \<in> source_sleep_from fuel P s Sleep Src (proc_order P)"
        using Suc.prems False by simp
      have ih: "\<And>P s Sleep Src w.
          w \<in> source_sleep_explore fuel P s Sleep Src \<Longrightarrow>
            \<exists>s'. run P s w = Some s' \<and> terminal P s'"
        using Suc.hyps by blast
      show ?thesis by (rule source_sleep_from_maximal[OF ih mem])
    qed
  qed
  then show ?thesis using assms by (auto simp: maximal_run_def)
qed

definition source_sleep_before ::
  "program \<Rightarrow> state \<Rightarrow> pid set \<Rightarrow> (state \<Rightarrow> pid set) \<Rightarrow> pid \<Rightarrow> pid set"
where
  "source_sleep_before P s Sleep Src p =
     Sleep \<union> {q. q < p \<and> enabled P q s \<and> q \<notin> Sleep \<and> q \<in> Src s}"

lemma source_sleep_before_awake:
  assumes "p \<notin> Sleep"
  shows "p \<notin> source_sleep_before P s Sleep Src p"
  using assms by (auto simp: source_sleep_before_def)

lemma source_sleep_before_step:
  assumes kq: "k < q"
  shows "source_sleep_before P s Sleep Src q =
    source_sleep_before P s
      (if enabled P k s \<and> k \<notin> Sleep \<and> k \<in> Src s then insert k Sleep else Sleep)
      Src q"
proof (rule set_eqI)
  fix r
  let ?Sleep' = "if enabled P k s \<and> k \<notin> Sleep \<and> k \<in> Src s then insert k Sleep else Sleep"
  show "r \<in> source_sleep_before P s Sleep Src q \<longleftrightarrow>
      r \<in> source_sleep_before P s ?Sleep' Src q"
  proof (cases "r = k")
    case True
    show ?thesis
    proof (cases "enabled P k s \<and> k \<notin> Sleep \<and> k \<in> Src s")
      case take: True
      have "?Sleep' = insert k Sleep" using take by simp
      then show ?thesis using True kq take by (auto simp: source_sleep_before_def)
    next
      case False
      have neg: "\<not> (enabled P k s \<and> k \<notin> Sleep \<and> k \<in> Src s)" using False by blast
      have "?Sleep' = Sleep" by (simp only: if_not_P[OF neg])
      then show ?thesis using True neg kq by (auto simp: source_sleep_before_def)
    qed
  next
    case False
    show ?thesis
    proof (cases "enabled P k s \<and> k \<notin> Sleep \<and> k \<in> Src s")
      case True
      have "?Sleep' = insert k Sleep" using True by simp
      then show ?thesis using False by (auto simp: source_sleep_before_def)
    next
      case take: False
      have neg: "\<not> (enabled P k s \<and> k \<notin> Sleep \<and> k \<in> Src s)" using take by blast
      have "?Sleep' = Sleep" by (simp only: if_not_P[OF neg])
      then show ?thesis by simp
    qed
  qed
qed

definition source_sleep_reach ::
  "program \<Rightarrow> state \<Rightarrow> pid set \<Rightarrow> (state \<Rightarrow> pid set) \<Rightarrow> nat \<Rightarrow> pid \<Rightarrow> pid set"
where
  "source_sleep_reach P s Sleep Src k q =
     Sleep \<union> {r. k \<le> r \<and> r < q \<and> enabled P r s \<and> r \<notin> Sleep \<and> r \<in> Src s}"

lemma source_sleep_reach_self:
  "source_sleep_reach P s Sleep Src q q = Sleep"
  by (auto simp: source_sleep_reach_def)

lemma source_sleep_reach_zero:
  "source_sleep_reach P s Sleep Src 0 q = source_sleep_before P s Sleep Src q"
  by (auto simp: source_sleep_reach_def source_sleep_before_def)

lemma source_sleep_reach_awake:
  assumes "q \<notin> Sleep"
  shows "q \<notin> source_sleep_reach P s Sleep Src k q"
  using assms by (auto simp: source_sleep_reach_def)

lemma source_sleep_reach_step:
  assumes kq: "k < q"
  shows "source_sleep_reach P s Sleep Src k q =
    source_sleep_reach P s
      (if enabled P k s \<and> k \<notin> Sleep \<and> k \<in> Src s then insert k Sleep else Sleep)
      Src (Suc k) q"
proof (rule set_eqI)
  fix r
  let ?Sleep' = "if enabled P k s \<and> k \<notin> Sleep \<and> k \<in> Src s then insert k Sleep else Sleep"
  show "r \<in> source_sleep_reach P s Sleep Src k q \<longleftrightarrow>
      r \<in> source_sleep_reach P s ?Sleep' Src (Suc k) q"
  proof (cases "enabled P k s \<and> k \<notin> Sleep \<and> k \<in> Src s")
    case True
    have "?Sleep' = insert k Sleep" using True by simp
    then show ?thesis using True kq by (auto simp: source_sleep_reach_def)
  next
    case False
    have neg: "\<not> (enabled P k s \<and> k \<notin> Sleep \<and> k \<in> Src s)" using False by blast
    have sleep_eq: "?Sleep' = Sleep" by (simp only: if_not_P[OF neg])
    show ?thesis
    proof
      assume left: "r \<in> source_sleep_reach P s Sleep Src k q"
      show "r \<in> source_sleep_reach P s ?Sleep' Src (Suc k) q"
      proof (cases "r \<in> Sleep")
        case True
        then show ?thesis using sleep_eq by (simp add: source_sleep_reach_def)
      next
        case False
        have extra: "k \<le> r \<and> r < q \<and> enabled P r s \<and> r \<notin> Sleep \<and> r \<in> Src s"
          using left False by (simp add: source_sleep_reach_def)
        have "r \<noteq> k"
        proof
          assume "r = k"
          then show False using extra neg by blast
        qed
        then have "Suc k \<le> r" using extra by simp
        then show ?thesis using extra sleep_eq by (simp add: source_sleep_reach_def)
      qed
    next
      assume right: "r \<in> source_sleep_reach P s ?Sleep' Src (Suc k) q"
      show "r \<in> source_sleep_reach P s Sleep Src k q"
      proof (cases "r \<in> Sleep")
        case True
        then show ?thesis by (simp add: source_sleep_reach_def)
      next
        case False
        have extra: "Suc k \<le> r \<and> r < q \<and> enabled P r s \<and> r \<notin> Sleep \<and> r \<in> Src s"
          using right False sleep_eq by (simp add: source_sleep_reach_def)
        then have "k \<le> r" by simp
        then show ?thesis using extra by (simp add: source_sleep_reach_def)
      qed
    qed
  qed
qed

lemma source_sleep_from_ge:
  assumes kq: "k \<le> q"
    and qn: "q < n"
    and en: "enabled P q s"
    and awake: "q \<notin> Sleep"
    and src: "q \<in> Src s"
    and child: "v \<in> source_sleep_explore fuel P
      (exec_op q (the (next_op P q s)) s)
      (sleep_update P s (the (next_op P q s))
        (source_sleep_reach P s Sleep Src k q))
      Src"
  shows "q # v \<in> source_sleep_from fuel P s Sleep Src [k..<n]"
proof -
  have gen: "\<forall>d. \<forall>k Sleep. q - k = d \<longrightarrow> k \<le> q \<longrightarrow> q \<notin> Sleep \<longrightarrow>
      v \<in> source_sleep_explore fuel P
        (exec_op q (the (next_op P q s)) s)
        (sleep_update P s (the (next_op P q s))
          (source_sleep_reach P s Sleep Src k q))
        Src \<longrightarrow>
      q # v \<in> source_sleep_from fuel P s Sleep Src [k..<n]"
  proof (rule allI)
    fix d
    show "\<forall>k Sleep. q - k = d \<longrightarrow> k \<le> q \<longrightarrow> q \<notin> Sleep \<longrightarrow>
        v \<in> source_sleep_explore fuel P
          (exec_op q (the (next_op P q s)) s)
          (sleep_update P s (the (next_op P q s))
            (source_sleep_reach P s Sleep Src k q))
          Src \<longrightarrow>
        q # v \<in> source_sleep_from fuel P s Sleep Src [k..<n]"
    proof (induct d)
    case 0
    show ?case
    proof (intro allI impI)
      fix k Sleep
      assume d0: "q - k = 0" and kq': "k \<le> q" and awake': "q \<notin> Sleep"
        and child': "v \<in> source_sleep_explore fuel P
          (exec_op q (the (next_op P q s)) s)
          (sleep_update P s (the (next_op P q s))
            (source_sleep_reach P s Sleep Src k q))
          Src"
      have k_eq: "k = q" using d0 kq' by simp
      have reach: "source_sleep_reach P s Sleep Src k q = Sleep"
        using k_eq by (simp add: source_sleep_reach_self)
      have child'': "v \<in> source_sleep_explore fuel P
          (exec_op q (the (next_op P q s)) s)
          (sleep_update P s (the (next_op P q s)) Sleep)
          Src"
        using child' reach by simp
      have range: "[k..<n] = q # [Suc q..<n]"
        using k_eq qn by (simp add: upt_rec)
      have take: "source_sleep_from fuel P s Sleep Src (q # [Suc q..<n]) =
          (#) q ` source_sleep_explore fuel P
                (exec_op q (the (next_op P q s)) s)
                (sleep_update P s (the (next_op P q s)) Sleep)
                Src
          \<union> source_sleep_from fuel P s (insert q Sleep) Src [Suc q..<n]"
      proof (rule source_sleep_from_take)
        show "enabled P q s" by (rule en)
        show "q \<notin> Sleep" by (rule awake')
        show "q \<in> Src s" by (rule src)
      qed
      have "q # v \<in> (#) q ` source_sleep_explore fuel P
            (exec_op q (the (next_op P q s)) s)
            (sleep_update P s (the (next_op P q s)) Sleep)
            Src"
        using child'' by simp
      then show "q # v \<in> source_sleep_from fuel P s Sleep Src [k..<n]"
        using range take by simp
    qed
  next
    case (Suc d)
    show ?case
    proof (intro allI impI)
      fix k Sleep
      assume dS: "q - k = Suc d" and kq': "k \<le> q" and awake': "q \<notin> Sleep"
        and child': "v \<in> source_sleep_explore fuel P
          (exec_op q (the (next_op P q s)) s)
          (sleep_update P s (the (next_op P q s))
            (source_sleep_reach P s Sleep Src k q))
          Src"
      have k_lt: "k < q" using dS kq' by simp
      have range: "[k..<n] = k # [Suc k..<n]"
        using k_lt qn by (simp add: upt_rec)
      let ?Sleep' = "if enabled P k s \<and> k \<notin> Sleep \<and> k \<in> Src s
        then insert k Sleep else Sleep"
      have reach: "source_sleep_reach P s Sleep Src k q =
          source_sleep_reach P s ?Sleep' Src (Suc k) q"
        by (rule source_sleep_reach_step[OF k_lt])
      have awake'': "q \<notin> ?Sleep'" using awake' k_lt by auto
      have child'': "v \<in> source_sleep_explore fuel P
          (exec_op q (the (next_op P q s)) s)
          (sleep_update P s (the (next_op P q s))
            (source_sleep_reach P s ?Sleep' Src (Suc k) q))
          Src"
        using child' reach by simp
      have d_next: "q - Suc k = d" using dS k_lt by simp
      have "Suc k \<le> q" using k_lt by simp
      have ih: "q # v \<in> source_sleep_from fuel P s ?Sleep' Src [Suc k..<n]"
        using Suc.hyps d_next \<open>Suc k \<le> q\<close> awake'' child'' by blast
      show "q # v \<in> source_sleep_from fuel P s Sleep Src [k..<n]"
      proof (cases "enabled P k s \<and> k \<notin> Sleep \<and> k \<in> Src s")
        case True
        then have en_k: "enabled P k s" and awake_k: "k \<notin> Sleep" and src_k: "k \<in> Src s"
          by simp_all
        have take: "source_sleep_from fuel P s Sleep Src (k # [Suc k..<n]) =
            (#) k ` source_sleep_explore fuel P
                  (exec_op k (the (next_op P k s)) s)
                  (sleep_update P s (the (next_op P k s)) Sleep)
                  Src
            \<union> source_sleep_from fuel P s (insert k Sleep) Src [Suc k..<n]"
        proof (rule source_sleep_from_take)
          show "enabled P k s" by (rule en_k)
          show "k \<notin> Sleep" by (rule awake_k)
          show "k \<in> Src s" by (rule src_k)
        qed
        have "?Sleep' = insert k Sleep" using True by simp
        then have "q # v \<in> source_sleep_from fuel P s (insert k Sleep) Src [Suc k..<n]"
          using ih by simp
        then show ?thesis using range take by simp
      next
        case False
        have neg: "\<not> (enabled P k s \<and> k \<notin> Sleep \<and> k \<in> Src s)" using False by blast
        have skip: "source_sleep_from fuel P s Sleep Src (k # [Suc k..<n]) =
            source_sleep_from fuel P s Sleep Src [Suc k..<n]"
        proof (rule source_sleep_from_skip)
          show "\<not> (enabled P k s \<and> k \<notin> Sleep \<and> k \<in> Src s)" by (rule neg)
        qed
        have "?Sleep' = Sleep" by (simp only: if_not_P[OF neg])
        then have "q # v \<in> source_sleep_from fuel P s Sleep Src [Suc k..<n]"
          using ih by simp
        then show ?thesis using range skip by simp
      qed
    qed
  qed
  qed
  show ?thesis using gen kq awake child by blast
qed

lemma source_sleep_explore_mem:
  assumes nt: "\<not> terminal P s"
    and en: "enabled P q s"
    and awake: "q \<notin> Sleep"
    and src: "q \<in> Src s"
    and child: "v \<in> source_sleep_explore fuel P
      (exec_op q (the (next_op P q s)) s)
      (sleep_update P s (the (next_op P q s))
        (source_sleep_before P s Sleep Src q))
      Src"
  shows "q # v \<in> source_sleep_explore (Suc fuel) P s Sleep Src"
proof -
  have bound: "q < n_procs P" by (rule enabled_imp_pid_bound[OF en])
  have child': "v \<in> source_sleep_explore fuel P
      (exec_op q (the (next_op P q s)) s)
      (sleep_update P s (the (next_op P q s))
        (source_sleep_reach P s Sleep Src 0 q))
      Src"
    using child by (simp add: source_sleep_reach_zero)
  have "q # v \<in> source_sleep_from fuel P s Sleep Src [0..<n_procs P]"
    by (rule source_sleep_from_ge[OF _ bound en awake src child']) simp
  then show ?thesis using nt by (simp add: proc_order_def)
qed

lemma source_sleep_covers:
  assumes jf: "jump_free P"
    and pc: "\<forall>r < n_procs P. pc_of s r \<le> length (code P r)"
    and src: "\<forall>s' Sleep'. awake_source P s' Sleep' (Src s')"
    and sleep0: "Sleep = {}"
    and fuel: "rem_steps P s \<le> fuel"
    and max: "maximal_run P s w"
  shows "\<exists>w'. w' \<in> source_sleep_explore fuel P s Sleep Src \<and> trace_equiv P s w w'"
proof -
  have gen: "\<forall>s Sleep w.
      rem_steps P s \<le> fuel \<longrightarrow> maximal_run P s w \<longrightarrow>
      (\<forall>r < n_procs P. pc_of s r \<le> length (code P r)) \<longrightarrow>
      jump_free P \<longrightarrow>
      (\<exists>w'. w' \<in> source_sleep_explore fuel P s Sleep Src \<and> trace_equiv P s w w')"
    for fuel
  proof (induct fuel)
    case 0
    show ?case
    proof (intro allI impI)
      fix s Sleep w
      assume fuel0: "rem_steps P s \<le> 0"
        and max0: "maximal_run P s w"
        and pc0: "\<forall>r < n_procs P. pc_of s r \<le> length (code P r)"
        and jf0: "jump_free P"
      have "terminal P s"
      proof (rule ccontr)
        assume nt: "\<not> terminal P s"
        have "0 < rem_steps P s"
          by (rule jump_free_nonterminal_rem_pos[OF jf0 pc0 nt])
        then show False using fuel0 by simp
      qed
      then have wnil: "w = []" using max0 by (simp add: terminal_maximal_nil)
      have mem0: "[] \<in> source_sleep_explore 0 P s Sleep Src"
        using \<open>terminal P s\<close> by (simp add: source_sleep_explore_terminal)
      show "\<exists>w'. w' \<in> source_sleep_explore 0 P s Sleep Src \<and> trace_equiv P s w w'"
      proof (rule exI[where x = "[]"])
        show "[] \<in> source_sleep_explore 0 P s Sleep Src \<and> trace_equiv P s w []"
          using mem0 wnil trace_equiv_refl by simp
      qed
    qed
  next
    case (Suc fuel)
    show ?case
    proof (intro allI impI)
      fix s Sleep w
      assume fuelS: "rem_steps P s \<le> Suc fuel"
        and maxS: "maximal_run P s w"
        and pcS: "\<forall>r < n_procs P. pc_of s r \<le> length (code P r)"
        and jfS: "jump_free P"
      show "\<exists>w'. w' \<in> source_sleep_explore (Suc fuel) P s Sleep Src \<and>
          trace_equiv P s w w'"
      proof (cases "terminal P s")
        case True
        then have wnil: "w = []" using maxS by (simp add: terminal_maximal_nil)
        have memS: "[] \<in> source_sleep_explore (Suc fuel) P s Sleep Src"
          using True by (simp add: source_sleep_explore_terminal)
        show ?thesis
        proof (rule exI[where x = "[]"])
          show "[] \<in> source_sleep_explore (Suc fuel) P s Sleep Src \<and>
              trace_equiv P s w []"
            using memS wnil trace_equiv_refl by simp
        qed
      next
        case False
        obtain p rest where w: "w = p # rest"
          using maxS False by (cases w) (auto simp: maximal_run_def terminal_def)
        have awake_src: "awake_source P s Sleep (Src s)" using src by simp
        have src_set: "source_set P s {q \<in> Src s. q \<notin> Sleep}"
          using awake_src by (simp add: awake_source_def)
        have nonempty: "w \<noteq> []" using w by simp
        obtain q w' where qS: "q \<in> {q \<in> Src s. q \<notin> Sleep}"
          and eqv: "trace_equiv P s w w'"
          and w'ne: "w' \<noteq> []"
          and hd: "hd w' = q"
          using source_set_ex_head[OF src_set maxS nonempty] by blast
        have q_src: "q \<in> Src s" and q_awake: "q \<notin> Sleep" using qS by simp_all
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
        let ?Sleepq = "source_sleep_before P s Sleep Src q"
        let ?childSleep = "sleep_update P s (the (next_op P q s)) ?Sleepq"
        have ih: "\<exists>v. v \<in> source_sleep_explore fuel P
              (exec_op q (the (next_op P q s)) s) ?childSleep Src \<and>
            trace_equiv P (exec_op q (the (next_op P q s)) s) rest' v"
          using Suc.hyps fuel_child max_child pc_child jfS by blast
        obtain v where child_mem: "v \<in> source_sleep_explore fuel P
            (exec_op q (the (next_op P q s)) s) ?childSleep Src"
          and child_eqv: "trace_equiv P (exec_op q (the (next_op P q s)) s) rest' v"
          using ih by blast
        have mem: "q # v \<in> source_sleep_explore (Suc fuel) P s Sleep Src"
          by (rule source_sleep_explore_mem[OF False enq q_awake q_src child_mem])
        have eqv_child: "trace_equiv P s (q # rest') (q # v)"
          by (rule trace_equiv_cons[OF step child_eqv])
        have whole: "trace_equiv P s w (q # v)"
        proof -
          have "trace_equiv P s w' (q # v)" using eqv_child w' by simp
          then show ?thesis by (rule trace_equiv_trans[OF eqv])
        qed
        show ?thesis
        proof (rule exI[where x = "q # v"])
          show "q # v \<in> source_sleep_explore (Suc fuel) P s Sleep Src \<and>
              trace_equiv P s w (q # v)"
            using mem whole by simp
        qed
      qed
    qed
  qed
  show ?thesis using gen fuel max pc jf sleep0 by blast
qed

definition wt_roots :: "wtree \<Rightarrow> pid set" where
  "wt_roots t = (case t of WLeaf \<Rightarrow> UNIV | WNode ch \<Rightarrow> {p. ch p \<noteq> None})"

lemma wt_roots_leaf: "wt_roots WLeaf = UNIV"
  by (simp add: wt_roots_def)

lemma wt_roots_node: "wt_roots (WNode ch) = {p. ch p \<noteq> None}"
  by (simp add: wt_roots_def)

lemma wt_roots_insert_subset:
  "wt_roots t \<subseteq> wt_roots (wt_insert seq t)"
proof (induct seq arbitrary: t)
  case Nil
  then show ?case by (cases t) (auto simp: wt_roots_def)
next
  case (Cons p ps)
  show ?case
  proof (cases t)
    case WLeaf
    then show ?thesis by (simp add: wt_roots_def)
  next
    case (WNode ch)
    let ?child = "case ch p of None \<Rightarrow> wt_empty | Some u \<Rightarrow> u"
    have sub: "wt_roots ?child \<subseteq> wt_roots (wt_insert ps ?child)"
      by (rule Cons.hyps)
    have "wt_roots (WNode ch) \<subseteq> wt_roots (WNode (ch(p := Some (wt_insert ps ?child))))"
    proof (rule subsetI)
      fix q
      assume "q \<in> wt_roots (WNode ch)"
      then have "ch q \<noteq> None" by (simp add: wt_roots_def)
      show "q \<in> wt_roots (WNode (ch(p := Some (wt_insert ps ?child))))"
      proof (cases "q = p")
        case True
        then show ?thesis by (simp add: wt_roots_def)
      next
        case False
        then show ?thesis using \<open>ch q \<noteq> None\<close> by (simp add: wt_roots_def)
      qed
    qed
    then show ?thesis using WNode by simp
  qed
qed

lemma wt_roots_insert_head:
  assumes "seq = p # ps"
    and "t = WNode ch"
  shows "p \<in> wt_roots (wt_insert seq t)"
  using assms by (simp add: wt_roots_def)

lemma wt_seed_root:
  assumes "p \<in> set ps"
  shows "p \<in> wt_roots (wt_seed ps t)"
proof -
  have "wt_covered (wt_seed ps t) [p]" by (rule wt_seed_covers[OF assms])
  then show ?thesis
  proof (cases "wt_seed ps t")
    case WLeaf
    then show ?thesis by (simp add: wt_roots_def)
  next
    case (WNode ch)
    have "wt_covered (WNode ch) [p]" using \<open>wt_covered (wt_seed ps t) [p]\<close> WNode by simp
    then have "ch p \<noteq> None" by (cases "ch p") simp_all
    then show ?thesis using WNode by (simp add: wt_roots_def)
  qed
qed

lemma wt_seed_roots_enabled:
  assumes seed: "set ps = {p. enabled P p s \<and> p \<notin> Sleep}"
  shows "{p \<in> wt_roots (wt_seed ps wt_empty). p \<notin> Sleep} =
    {p. enabled P p s \<and> p \<notin> Sleep}"
proof (rule set_eqI)
  fix q
  show "q \<in> {p \<in> wt_roots (wt_seed ps wt_empty). p \<notin> Sleep} \<longleftrightarrow>
      q \<in> {p. enabled P p s \<and> p \<notin> Sleep}"
  proof
    assume "q \<in> {p. enabled P p s \<and> p \<notin> Sleep}"
    then have "q \<in> set ps" using seed by simp
    then have "q \<in> wt_roots (wt_seed ps wt_empty)" by (rule wt_seed_root)
    then show "q \<in> {p \<in> wt_roots (wt_seed ps wt_empty). p \<notin> Sleep}"
      using \<open>q \<in> {p. enabled P p s \<and> p \<notin> Sleep}\<close> by simp
  next
    assume qin: "q \<in> {p \<in> wt_roots (wt_seed ps wt_empty). p \<notin> Sleep}"
    have empty_roots: "wt_roots wt_empty = {}"
      by (simp add: wt_roots_def wt_empty_def)
    have roots_sub: "wt_roots (wt_seed ps wt_empty) \<subseteq> set ps"
    proof (induct ps)
      case Nil
      then show ?case by (simp add: wt_seed_def empty_roots)
    next
      case (Cons r rs)
      have "wt_roots (wt_seed (r # rs) wt_empty) =
          wt_roots (wt_seed rs (wt_insert [r] wt_empty))"
        by (simp add: wt_seed_def)
      have sub_ins: "wt_roots (wt_insert [r] wt_empty) \<subseteq> {r}"
      proof -
        have "wt_insert [r] wt_empty =
            WNode ((\<lambda>_. None)(r := Some (wt_insert [] wt_empty)))"
          by (simp add: wt_empty_def)
        then show ?thesis by (simp add: wt_roots_def)
      qed
      have "wt_roots (wt_seed rs (wt_insert [r] wt_empty)) \<subseteq> insert r (set rs)"
      proof -
        have gen: "\<forall>t A. wt_roots t \<subseteq> A \<longrightarrow> wt_roots (wt_seed rs t) \<subseteq> A \<union> set rs"
        proof (induct rs)
          case Nil
          then show ?case by (simp add: wt_seed_def)
        next
          case (Cons u us)
          show ?case
          proof (intro allI impI)
            fix t A
            assume sub: "wt_roots t \<subseteq> A"
            have ins_sub: "wt_roots (wt_insert [u] t) \<subseteq> insert u A"
            proof (cases t)
              case WLeaf
              have "wt_roots t = UNIV" using WLeaf by (simp add: wt_roots_def)
              then have "UNIV \<subseteq> A" using sub by simp
              then show ?thesis using WLeaf by (auto simp: wt_roots_def)
            next
              case (WNode ch)
              have "wt_roots (wt_insert [u] (WNode ch)) \<subseteq> insert u (wt_roots (WNode ch))"
              proof -
                have ins: "wt_insert [u] (WNode ch) =
                    WNode (ch(u := Some (wt_insert [] (case ch u of None \<Rightarrow> wt_empty | Some x \<Rightarrow> x))))"
                  by simp
                show ?thesis using ins by (auto simp: wt_roots_def)
              qed
              then show ?thesis using sub WNode by blast
            qed
            have "wt_roots (wt_seed us (wt_insert [u] t)) \<subseteq> insert u A \<union> set us"
              using Cons.hyps ins_sub by blast
            then show "wt_roots (wt_seed (u # us) t) \<subseteq> A \<union> set (u # us)"
              by (simp add: wt_seed_def)
          qed
        qed
        have "wt_roots (wt_insert [r] wt_empty) \<subseteq> {r}" by (rule sub_ins)
        then have "wt_roots (wt_seed rs (wt_insert [r] wt_empty)) \<subseteq> {r} \<union> set rs"
          using gen by blast
        then show ?thesis by simp
      qed
      then show ?case using Cons.hyps by (simp add: wt_seed_def)
    qed
    have "q \<in> set ps" using qin roots_sub by blast
    then show "q \<in> {p. enabled P p s \<and> p \<notin> Sleep}" using seed qin by simp
  qed
qed

theorem wakeup_seed_awake_source:
  assumes seed: "set ps = {p. enabled P p s}"
    and sleep0: "Sleep = {}"
  shows "awake_source P s Sleep (wt_roots (wt_seed ps wt_empty))"
proof -
  have seed': "set ps = {p. enabled P p s \<and> p \<notin> Sleep}"
    using seed sleep0 by simp
  have roots: "{p \<in> wt_roots (wt_seed ps wt_empty). p \<notin> Sleep} =
      {p. enabled P p s \<and> p \<notin> Sleep}"
    by (rule wt_seed_roots_enabled[OF seed'])
  have "{p. enabled P p s \<and> p \<notin> Sleep} = {p. enabled P p s}"
    using sleep0 by simp
  then have "source_set P s {p \<in> wt_roots (wt_seed ps wt_empty). p \<notin> Sleep}"
    using roots enabled_source_set by simp
  then show ?thesis by (simp add: awake_source_def)
qed

theorem wakeup_insert_preserves_awake_source:
  assumes src: "awake_source P s Sleep (wt_roots t)"
  shows "awake_source P s Sleep (wt_roots (wt_insert seq t))"
  by (rule awake_source_mono[OF src wt_roots_insert_subset])

theorem wakeup_reversal_preserves_awake_source:
  assumes src: "awake_source P s Sleep (wt_roots t)"
  shows "awake_source P s Sleep (wt_roots (wakeup_insert_reversal t es i q))"
  using src by (simp add: wakeup_insert_reversal_def wakeup_insert_preserves_awake_source)

lemma wakeup_reversal_root:
  assumes seq: "reversal_seq es i q = p # rest"
    and node: "t = WNode ch"
  shows "p \<in> wt_roots (wakeup_insert_reversal t es i q)"
proof -
  have "wakeup_insert_reversal t es i q = wt_insert (p # rest) (WNode ch)"
    using seq node by (simp add: wakeup_insert_reversal_def)
  then show ?thesis by (simp add: wt_roots_def)
qed

definition open_race :: "vc_event list \<Rightarrow> nat \<Rightarrow> pid \<Rightarrow> op \<Rightarrow> bool" where
  "open_race es i q a \<longleftrightarrow>
     next_race es i q a \<and>
     (\<nexists>k. i < k \<and> k < length es \<and> hb es i k \<and>
          (ev_pid (es ! k) = q \<or> conflict (ev_op (es ! k)) a))"

lemma open_race_imp_next_race:
  "open_race es i q a \<Longrightarrow> next_race es i q a"
  by (simp add: open_race_def)

lemma notdep_indices_set:
  "set (notdep_indices es i) = {k. i < k \<and> k < length es \<and> \<not> hb es i k}"
  by (auto simp: notdep_indices_def)

lemma notdep_indices_sorted:
  "sorted_wrt (<) (notdep_indices es i)"
  by (simp add: notdep_indices_def sorted_wrt_filter)

lemma notdep_hd_least:
  assumes nd: "notdep_indices es i = k # ks"
  shows "i < k \<and> k < length es \<and> \<not> hb es i k \<and>
    (\<forall>m. i < m \<and> m < k \<longrightarrow> hb es i m)"
proof -
  have k_in: "k \<in> set (notdep_indices es i)" using nd by simp
  have bounds: "i < k \<and> k < length es \<and> \<not> hb es i k"
    by (rule notdep_indices_bounds[OF k_in])
  have sorted: "sorted_wrt (<) (notdep_indices es i)"
    by (rule notdep_indices_sorted)
  have later: "\<forall>m. i < m \<and> m < k \<longrightarrow> hb es i m"
  proof (intro allI impI)
    fix m
    assume m: "i < m \<and> m < k"
    show "hb es i m"
    proof (rule ccontr)
      assume nhb: "\<not> hb es i m"
      have m_len: "m < length es" using m bounds by simp
      have m_in: "m \<in> set (notdep_indices es i)"
        using m m_len nhb by (simp add: notdep_indices_set)
      then obtain t where t: "t < length (notdep_indices es i)"
        and mt: "notdep_indices es i ! t = m"
        by (auto simp: in_set_conv_nth)
      have "t \<noteq> 0"
      proof
        assume "t = 0"
        then have "m = k" using mt nd by simp
        then show False using m by simp
      qed
      then have tpos: "0 < t" by simp
      have "m \<in> set ks"
      proof -
        have "t - Suc 0 < length ks" using t nd tpos by simp
        moreover have "ks ! (t - Suc 0) = m" using mt nd tpos by simp
        ultimately show ?thesis by (auto simp: in_set_conv_nth)
      qed
      have sorted_cons: "sorted_wrt (<) (k # ks)"
        using sorted nd by (simp only: )
      then have "\<forall>x \<in> set ks. k < x" by simp
      then have "k < m" using \<open>m \<in> set ks\<close> by blast
      then show False using m by simp
    qed
  qed
  show ?thesis using bounds later by simp
qed

lemma notdep_hd_independent_between:
  assumes r0: "replay0 P s0 w = Some es"
    and nd: "notdep_indices es i = k # ks"
    and im: "i \<le> m" and mk: "m < k"
  shows "ev_pid (es ! m) \<noteq> ev_pid (es ! k) \<and>
    independent_ops (ev_op (es ! m)) (ev_op (es ! k))"
proof -
  have least: "i < k \<and> k < length es \<and> \<not> hb es i k \<and>
      (\<forall>m. i < m \<and> m < k \<longrightarrow> hb es i m)"
    by (rule notdep_hd_least[OF nd])
  have k_len: "k < length es" using least by simp
  have nhb: "\<not> hb es m k"
  proof (cases "m = i")
    case True
    then show ?thesis using least by simp
  next
    case False
    have im': "i < m" using im False by simp
    have "hb es i m" using least im' mk by simp
    moreover have "\<not> hb es i k" using least by simp
    ultimately show ?thesis using hb.hb_tr by blast
  qed
  have m_lt: "m < k" by (rule mk)
  show ?thesis by (rule not_hb_imp_independent_events[OF m_lt k_len nhb])
qed

lemma replay0_before:
  assumes r0: "replay0 P s0 w = Some es" and i: "i < length w"
  shows "\<exists>spre.
    run P s0 (take i w) = Some spre \<and>
    ev_pid (es ! i) = w ! i \<and>
    next_op P (w ! i) spre = Some (ev_op (es ! i)) \<and>
    enabled P (w ! i) spre"
proof -
  obtain sf C' where rep: "replay P s0 clock0 0 w = Some (es, sf, C')"
    using replay0_some_replay[OF r0] by blast
  show ?thesis by (rule replay_nth_step[OF rep i])
qed

lemma run_pc_stable:
  assumes run_u: "run P s u = Some s'" and absent: "q \<notin> set u"
  shows "pc_of s' q = pc_of s q"
  using run_u absent
proof (induct u arbitrary: s)
  case Nil
  then show ?case by simp
next
  case (Cons p ps)
  obtain a where nxt: "next_op P p s = Some a"
    and en: "enabled_op P p a s"
    and rest: "run P (exec_op p a s) ps = Some s'"
    using Cons.prems by (auto simp: step_def split: option.splits if_splits)
  have pq: "q \<noteq> p" using Cons.prems by simp
  have "pc_of (exec_op p a s) q = pc_of s q"
    by (rule exec_frame_pc[OF pq])
  have abs_ps: "q \<notin> set ps" using Cons.prems by simp
  have "pc_of s' q = pc_of (exec_op p a s) q"
    by (rule Cons.hyps[OF rest abs_ps])
  then show ?case using \<open>pc_of (exec_op p a s) q = pc_of s q\<close> by simp
qed

lemma next_op_pc_eq:
  assumes "pc_of s' q = pc_of s q"
  shows "next_op P q s' = next_op P q s"
  using assms by (simp add: next_op_def)

lemma enabled_back_independent:
  assumes r0: "replay0 P s0 w = Some es"
    and ik: "i \<le> k" and kw: "k < length w"
    and ind: "\<forall>m. i \<le> m \<and> m < k \<longrightarrow>
      ev_pid (es ! m) \<noteq> ev_pid (es ! k) \<and>
      independent_ops (ev_op (es ! m)) (ev_op (es ! k))"
  shows "\<exists>spre. run P s0 (take i w) = Some spre \<and>
    enabled P (w ! k) spre"
proof -
  have pid_k: "ev_pid (es ! k) = w ! k"
    by (rule replay0_nth_pid[OF r0 kw])
  obtain sk where
      run_k: "run P s0 (take k w) = Some sk"
    and np_k: "next_op P (w ! k) sk = Some (ev_op (es ! k))"
    and en_k: "enabled P (w ! k) sk"
  proof (rule exE[OF replay0_before[OF r0 kw]])
    fix sk
    assume four: "run P s0 (take k w) = Some sk \<and>
        ev_pid (es ! k) = w ! k \<and>
        next_op P (w ! k) sk = Some (ev_op (es ! k)) \<and>
        enabled P (w ! k) sk"
    have run_four: "run P s0 (take k w) = Some sk" using four by (rule conjunct1)
    have rest1: "ev_pid (es ! k) = w ! k \<and>
        next_op P (w ! k) sk = Some (ev_op (es ! k)) \<and>
        enabled P (w ! k) sk"
      using four by (rule conjunct2)
    have rest2: "next_op P (w ! k) sk = Some (ev_op (es ! k)) \<and>
        enabled P (w ! k) sk"
      using rest1 by (rule conjunct2)
    show ?thesis
    proof (rule that)
      show "run P s0 (take k w) = Some sk" by (rule run_four)
      show "next_op P (w ! k) sk = Some (ev_op (es ! k))"
        using rest2 by (rule conjunct1)
      show "enabled P (w ! k) sk" using rest2 by (rule conjunct2)
    qed
  qed
  have gen: "\<forall>d. \<forall>j. k - j = d \<longrightarrow> i \<le> j \<longrightarrow> j \<le> k \<longrightarrow>
      (\<exists>sj. run P s0 (take j w) = Some sj \<and> enabled P (w ! k) sj)"
  proof (rule allI)
    fix d
    show "\<forall>j. k - j = d \<longrightarrow> i \<le> j \<longrightarrow> j \<le> k \<longrightarrow>
        (\<exists>sj. run P s0 (take j w) = Some sj \<and> enabled P (w ! k) sj)"
    proof (induct d)
      case 0
      show ?case
      proof (intro allI impI)
        fix j
        assume d0: "k - j = 0" and jk: "j \<le> k"
        have jk_eq: "j = k" using d0 jk by simp
        have run_j: "run P s0 (take j w) = Some sk" using run_k jk_eq by simp
        have en_j: "enabled P (w ! k) sk" by (rule en_k)
        show "\<exists>sj. run P s0 (take j w) = Some sj \<and> enabled P (w ! k) sj"
        proof (rule exI[where x = sk])
          show "run P s0 (take j w) = Some sk \<and> enabled P (w ! k) sk"
          proof (rule conjI)
            show "run P s0 (take j w) = Some sk" by (rule run_j)
            show "enabled P (w ! k) sk" by (rule en_j)
          qed
        qed
      qed
    next
      case (Suc d)
      show ?case
      proof (intro allI impI)
        fix j
        assume dS: "k - j = Suc d" and ij: "i \<le> j" and jk: "j \<le> k"
        have j_lt: "j < k" using dS jk by simp
        have jw: "j < length w" using j_lt kw by simp
        obtain sj where
            run_j: "run P s0 (take j w) = Some sj"
          and np_j: "next_op P (w ! j) sj = Some (ev_op (es ! j))"
          and en_j: "enabled P (w ! j) sj"
          and pid_j: "ev_pid (es ! j) = w ! j"
        proof (rule exE[OF replay0_before[OF r0 jw]])
          fix sj
          assume four: "run P s0 (take j w) = Some sj \<and>
              ev_pid (es ! j) = w ! j \<and>
              next_op P (w ! j) sj = Some (ev_op (es ! j)) \<and>
              enabled P (w ! j) sj"
          have run_four: "run P s0 (take j w) = Some sj"
            using four by (rule conjunct1)
          have rest1: "ev_pid (es ! j) = w ! j \<and>
              next_op P (w ! j) sj = Some (ev_op (es ! j)) \<and>
              enabled P (w ! j) sj"
            using four by (rule conjunct2)
          have pid_four: "ev_pid (es ! j) = w ! j"
            using rest1 by (rule conjunct1)
          have rest2: "next_op P (w ! j) sj = Some (ev_op (es ! j)) \<and>
              enabled P (w ! j) sj"
            using rest1 by (rule conjunct2)
          show ?thesis
          proof (rule that)
            show "run P s0 (take j w) = Some sj" by (rule run_four)
            show "next_op P (w ! j) sj = Some (ev_op (es ! j))"
              using rest2 by (rule conjunct1)
            show "enabled P (w ! j) sj" using rest2 by (rule conjunct2)
            show "ev_pid (es ! j) = w ! j" by (rule pid_four)
          qed
        qed
        have d_next: "k - Suc j = d" using dS j_lt by simp
        have i_Suc: "i \<le> Suc j" using ij by simp
        have Suc_k: "Suc j \<le> k" using j_lt by simp
        have ih: "\<forall>j. k - j = d \<longrightarrow> i \<le> j \<longrightarrow> j \<le> k \<longrightarrow>
            (\<exists>sj. run P s0 (take j w) = Some sj \<and> enabled P (w ! k) sj)"
          by (rule Suc.hyps)
        have ih_Suc: "k - Suc j = d \<longrightarrow> i \<le> Suc j \<longrightarrow> Suc j \<le> k \<longrightarrow>
            (\<exists>sj. run P s0 (take (Suc j) w) = Some sj \<and> enabled P (w ! k) sj)"
          using ih by (rule spec[where x = "Suc j"])
        have ih1: "i \<le> Suc j \<longrightarrow> Suc j \<le> k \<longrightarrow>
            (\<exists>sj. run P s0 (take (Suc j) w) = Some sj \<and> enabled P (w ! k) sj)"
          using ih_Suc d_next by (rule mp)
        have ih2: "Suc j \<le> k \<longrightarrow>
            (\<exists>sj. run P s0 (take (Suc j) w) = Some sj \<and> enabled P (w ! k) sj)"
          using ih1 i_Suc by (rule mp)
        have ex_Suc: "\<exists>sj. run P s0 (take (Suc j) w) = Some sj \<and>
            enabled P (w ! k) sj"
          using ih2 Suc_k by (rule mp)
        obtain sj' where
            run_Suc: "run P s0 (take (Suc j) w) = Some sj'"
          and en_Suc: "enabled P (w ! k) sj'"
        proof (rule exE[OF ex_Suc])
          fix sj'
          assume both: "run P s0 (take (Suc j) w) = Some sj' \<and>
              enabled P (w ! k) sj'"
          show ?thesis
          proof (rule that)
            show "run P s0 (take (Suc j) w) = Some sj'"
              using both by (rule conjunct1)
            show "enabled P (w ! k) sj'" using both by (rule conjunct2)
          qed
        qed
        have take_Suc: "take (Suc j) w = take j w @ [w ! j]"
          using jw by (simp add: take_Suc_conv_app_nth)
        have step_j: "step P (w ! j) sj =
            Some (exec_op (w ! j) (ev_op (es ! j)) sj)"
          using np_j en_j by (simp add: step_def enabled_def)
        have sj'_eq: "sj' = exec_op (w ! j) (ev_op (es ! j)) sj"
        proof -
          have run_app_j: "run P s0 (take j w @ [w ! j]) = Some sj'"
            using run_Suc take_Suc by simp
          have app_j: "run P s0 (take j w @ [w ! j]) =
              (case run P s0 (take j w) of
                 None \<Rightarrow> None
               | Some s' \<Rightarrow> run P s' [w ! j])"
            by (rule run_append)
          have " (case run P s0 (take j w) of
                   None \<Rightarrow> None
                 | Some s' \<Rightarrow> run P s' [w ! j]) = Some sj'"
            using app_j run_app_j by simp
          then have run_one: "run P sj [w ! j] = Some sj'"
            using run_j by simp
          have step_run: "run P sj [w ! j] =
              (case step P (w ! j) sj of
                 None \<Rightarrow> None
               | Some s' \<Rightarrow> run P s' [])"
            by (simp add: run.simps)
          have "step P (w ! j) sj = Some sj'"
          proof -
            have " (case step P (w ! j) sj of
                     None \<Rightarrow> None
                   | Some s' \<Rightarrow> run P s' []) = Some sj'"
              using step_run run_one by simp
            then show ?thesis by (cases "step P (w ! j) sj") simp_all
          qed
          then show ?thesis using step_j by simp
        qed
        have ind_j: "ev_pid (es ! j) \<noteq> ev_pid (es ! k) \<and>
            independent_ops (ev_op (es ! j)) (ev_op (es ! k))"
          using ind ij j_lt by simp
        have diff: "w ! k \<noteq> w ! j" using ind_j pid_j pid_k by simp
        have absent: "w ! k \<notin> set (drop j (take k w))"
        proof
          assume "w ! k \<in> set (drop j (take k w))"
          then obtain t where t: "t < length (drop j (take k w))"
            and eq: "drop j (take k w) ! t = w ! k"
            by (auto simp: in_set_conv_nth)
          have idx: "j + t < k" using t j_lt kw by simp
          have jt_w: "j + t < length w" using idx kw by simp
          have "j \<le> length (take k w)" using j_lt kw by simp
          then have "drop j (take k w) ! t = take k w ! (j + t)"
            by (rule nth_drop)
          then have take_eq: "take k w ! (j + t) = w ! k" using eq by simp
          have "take k w ! (j + t) = w ! (j + t)"
            by (rule nth_take[OF idx])
          then have "w ! (j + t) = w ! k" using take_eq by simp
          then have pid_m: "ev_pid (es ! (j + t)) = ev_pid (es ! k)"
            using replay0_nth_pid[OF r0 jt_w] pid_k by simp
          have ge: "j \<le> j + t" by simp
          have lt: "j + t < k" by (rule idx)
          have "ev_pid (es ! (j + t)) \<noteq> ev_pid (es ! k)"
            using ind ij ge lt by simp
          then show False using pid_m by simp
        qed
        have suffix: "run P sj (drop j (take k w)) = Some sk"
        proof -
          have jk_le: "j \<le> k" using j_lt by simp
          have drop_take_eq: "drop j (take k w) = take (k - j) (drop j w)"
            by (rule drop_take)
          have "take k w = take (j + (k - j)) w" using jk_le by simp
          also have "\<dots> = take j w @ take (k - j) (drop j w)"
            by (rule take_add)
          also have "\<dots> = take j w @ drop j (take k w)"
            using drop_take_eq by simp
          finally have take_split: "take k w = take j w @ drop j (take k w)" .
          have run_app: "run P s0 (take j w @ drop j (take k w)) = Some sk"
            using run_k take_split by simp
          have app: "run P s0 (take j w @ drop j (take k w)) =
              (case run P s0 (take j w) of
                 None \<Rightarrow> None
               | Some s' \<Rightarrow> run P s' (drop j (take k w)))"
            by (rule run_append)
          have " (case run P s0 (take j w) of
                   None \<Rightarrow> None
                 | Some s' \<Rightarrow> run P s' (drop j (take k w))) = Some sk"
            using app run_app by simp
          then show ?thesis using run_j by simp
        qed
        have pc_eq: "pc_of sk (w ! k) = pc_of sj (w ! k)"
          by (rule run_pc_stable[OF suffix absent])
        have np_same: "next_op P (w ! k) sk = next_op P (w ! k) sj"
          by (rule next_op_pc_eq[OF pc_eq])
        have np_here: "next_op P (w ! k) sj = Some (ev_op (es ! k))"
        proof -
          have "next_op P (w ! k) sk = Some (ev_op (es ! k))" by (rule np_k)
          then show ?thesis using np_same by simp
        qed
        have en_after: "enabled P (w ! k)
            (exec_op (w ! j) (ev_op (es ! j)) sj)"
          using en_Suc sj'_eq by simp
        have ind_ops: "independent_ops (ev_op (es ! j)) (ev_op (es ! k))"
          using ind_j by simp
        have en_sj: "enabled P (w ! k) sj"
          by (rule enabled_frame_back[OF diff ind_ops np_j np_here en_after])
        show "\<exists>sj. run P s0 (take j w) = Some sj \<and> enabled P (w ! k) sj"
        proof (rule exI[where x = sj])
          show "run P s0 (take j w) = Some sj \<and> enabled P (w ! k) sj"
          proof (rule conjI)
            show "run P s0 (take j w) = Some sj" by (rule run_j)
            show "enabled P (w ! k) sj" by (rule en_sj)
          qed
        qed
      qed
    qed
  qed
  have ki: "k - i = k - i" by simp
  have gen_i: "\<forall>j. k - j = k - i \<longrightarrow> i \<le> j \<longrightarrow> j \<le> k \<longrightarrow>
      (\<exists>sj. run P s0 (take j w) = Some sj \<and> enabled P (w ! k) sj)"
    using gen by (rule spec[where x = "k - i"])
  have gen_ii: "k - i = k - i \<longrightarrow> i \<le> i \<longrightarrow> i \<le> k \<longrightarrow>
      (\<exists>sj. run P s0 (take i w) = Some sj \<and> enabled P (w ! k) sj)"
    using gen_i by (rule spec[where x = i])
  have gen1: "i \<le> i \<longrightarrow> i \<le> k \<longrightarrow>
      (\<exists>sj. run P s0 (take i w) = Some sj \<and> enabled P (w ! k) sj)"
    using gen_ii ki by (rule mp)
  have ii: "i \<le> i" by simp
  have gen2: "i \<le> k \<longrightarrow>
      (\<exists>sj. run P s0 (take i w) = Some sj \<and> enabled P (w ! k) sj)"
    using gen1 ii by (rule mp)
  show ?thesis using gen2 ik by (rule mp)
qed

lemma notdep_hd_enabled_before:
  assumes r0: "replay0 P s0 w = Some es"
    and nd: "notdep_indices es i = k # ks"
  shows "\<exists>spre. run P s0 (take i w) = Some spre \<and>
    enabled P (ev_pid (es ! k)) spre"
proof -
  have len: "length es = length w" by (rule replay0_length[OF r0])
  have least: "i < k \<and> k < length es \<and> \<not> hb es i k \<and>
      (\<forall>m. i < m \<and> m < k \<longrightarrow> hb es i m)"
    by (rule notdep_hd_least[OF nd])
  have i_lt_k: "i < k" using least by (rule conjunct1)
  have ik: "i \<le> k" using i_lt_k by simp
  have rest_least: "k < length es \<and> \<not> hb es i k \<and>
      (\<forall>m. i < m \<and> m < k \<longrightarrow> hb es i m)"
    using least by (rule conjunct2)
  have k_es: "k < length es" using rest_least by (rule conjunct1)
  have kw: "k < length w" using k_es len by simp
  have ind: "\<forall>m. i \<le> m \<and> m < k \<longrightarrow>
      ev_pid (es ! m) \<noteq> ev_pid (es ! k) \<and>
      independent_ops (ev_op (es ! m)) (ev_op (es ! k))"
  proof (intro allI impI)
    fix m
    assume m_bounds: "i \<le> m \<and> m < k"
    have im: "i \<le> m" using m_bounds by (rule conjunct1)
    have mk: "m < k" using m_bounds by (rule conjunct2)
    show "ev_pid (es ! m) \<noteq> ev_pid (es ! k) \<and>
        independent_ops (ev_op (es ! m)) (ev_op (es ! k))"
      by (rule notdep_hd_independent_between[OF r0 nd im mk])
  qed
  have pid_k: "ev_pid (es ! k) = w ! k" by (rule replay0_nth_pid[OF r0 kw])
  have back_en: "\<exists>spre. run P s0 (take i w) = Some spre \<and> enabled P (w ! k) spre"
    by (rule enabled_back_independent[OF r0 ik kw ind])
  show ?thesis
  proof (rule exE[OF back_en])
    fix spre
    assume both: "run P s0 (take i w) = Some spre \<and> enabled P (w ! k) spre"
    have run_pre: "run P s0 (take i w) = Some spre" using both by (rule conjunct1)
    have en_w: "enabled P (w ! k) spre" using both by (rule conjunct2)
    have en_pid: "enabled P (ev_pid (es ! k)) spre" using en_w pid_k by simp
    show ?thesis
    proof (rule exI[where x = spre])
      show "run P s0 (take i w) = Some spre \<and>
          enabled P (ev_pid (es ! k)) spre"
      proof (rule conjI)
        show "run P s0 (take i w) = Some spre" by (rule run_pre)
        show "enabled P (ev_pid (es ! k)) spre" by (rule en_pid)
      qed
    qed
  qed
qed

definition mutex_operation :: "op \<Rightarrow> bool" where
  "mutex_operation a \<longleftrightarrow> (case a of Lock _ \<Rightarrow> True | Unlock _ \<Rightarrow> True | _ \<Rightarrow> False)"

lemma enabled_op_nonmutex:
  assumes nm: "\<not> mutex_operation a" and wf: "op_wf P a"
  shows "enabled_op P p a s"
proof (cases a)
  case (Lock m)
  then show ?thesis using nm by (simp add: mutex_operation_def)
next
  case (Unlock m)
  then show ?thesis using nm by (simp add: mutex_operation_def)
next
  case (Read x r)
  then show ?thesis using wf by simp
next
  case (WriteConst x v)
  then show ?thesis using wf by simp
next
  case (WriteRegAdd x r d)
  then show ?thesis using wf by simp
next
  case (Cas x e n r)
  then show ?thesis using wf by simp
next
  case (JumpIfZero r t)
  then show ?thesis using wf by simp
next
  case Fence
  then show ?thesis using wf by simp
qed

lemma next_race_no_later_actor:
  assumes nr: "next_race es i q a"
    and empty: "notdep_indices es i = []"
    and im: "i < m" and mlen: "m < length es"
  shows "ev_pid (es ! m) \<noteq> q"
proof -
  have hb_im: "hb es i m"
  proof (rule ccontr)
    assume nhb: "\<not> hb es i m"
    have "m \<in> set (notdep_indices es i)"
      using im mlen nhb by (simp add: notdep_indices_set)
    then show False using empty by simp
  qed
  have nr_parts: "i < length es \<and> ev_pid (es ! i) \<noteq> q \<and>
      conflict (ev_op (es ! i)) a \<and>
      \<not> closed_by_later_conflict es i \<and>
      (\<nexists>m. i < m \<and> m < length es \<and> ev_pid (es ! m) = q \<and> hb es i m)"
    using nr by (simp add: next_race_def)
  have no_later: "\<nexists>m. i < m \<and> m < length es \<and> ev_pid (es ! m) = q \<and> hb es i m"
  proof -
    have r1: "ev_pid (es ! i) \<noteq> q \<and>
        conflict (ev_op (es ! i)) a \<and>
        \<not> closed_by_later_conflict es i \<and>
        (\<nexists>m. i < m \<and> m < length es \<and> ev_pid (es ! m) = q \<and> hb es i m)"
      using nr_parts by (rule conjunct2)
    have r2: "conflict (ev_op (es ! i)) a \<and>
        \<not> closed_by_later_conflict es i \<and>
        (\<nexists>m. i < m \<and> m < length es \<and> ev_pid (es ! m) = q \<and> hb es i m)"
      using r1 by (rule conjunct2)
    have r3: "\<not> closed_by_later_conflict es i \<and>
        (\<nexists>m. i < m \<and> m < length es \<and> ev_pid (es ! m) = q \<and> hb es i m)"
      using r2 by (rule conjunct2)
    show ?thesis using r3 by (rule conjunct2)
  qed
  show ?thesis
  proof
    assume pid_m: "ev_pid (es ! m) = q"
    have "\<exists>m. i < m \<and> m < length es \<and> ev_pid (es ! m) = q \<and> hb es i m"
    proof (rule exI[where x = m])
      show "i < m \<and> m < length es \<and> ev_pid (es ! m) = q \<and> hb es i m"
      proof (intro conjI)
        show "i < m" by (rule im)
        show "m < length es" by (rule mlen)
        show "ev_pid (es ! m) = q" by (rule pid_m)
        show "hb es i m" by (rule hb_im)
      qed
    qed
    then show False using no_later by simp
  qed
qed

lemma reversal_nil_actor_enabled:
  assumes r0: "replay0 P s0 w = Some es"
    and nr: "next_race es i q a"
    and empty: "notdep_indices es i = []"
    and run_w: "run P s0 w = Some sf"
    and en_q: "enabled P q sf"
    and np_q: "next_op P q sf = Some a"
    and nm: "\<not> mutex_operation a"
  shows "\<exists>spre. run P s0 (take i w) = Some spre \<and> enabled P q spre"
proof -
  have len: "length es = length w" by (rule replay0_length[OF r0])
  have nr_parts: "i < length es \<and> ev_pid (es ! i) \<noteq> q \<and>
      conflict (ev_op (es ! i)) a \<and>
      \<not> closed_by_later_conflict es i \<and>
      (\<nexists>m. i < m \<and> m < length es \<and> ev_pid (es ! m) = q \<and> hb es i m)"
    using nr by (simp add: next_race_def)
  have i_len: "i < length es" using nr_parts by (rule conjunct1)
  have pid_diff: "ev_pid (es ! i) \<noteq> q"
  proof -
    have rest: "ev_pid (es ! i) \<noteq> q \<and>
        conflict (ev_op (es ! i)) a \<and>
        \<not> closed_by_later_conflict es i \<and>
        (\<nexists>m. i < m \<and> m < length es \<and> ev_pid (es ! m) = q \<and> hb es i m)"
      using nr_parts by (rule conjunct2)
    show ?thesis using rest by (rule conjunct1)
  qed
  have iw: "i < length w" using i_len len by simp
  obtain spre where
      run_pre: "run P s0 (take i w) = Some spre"
    and pid_i: "ev_pid (es ! i) = w ! i"
  proof (rule exE[OF replay0_before[OF r0 iw]])
    fix spre
    assume four: "run P s0 (take i w) = Some spre \<and>
        ev_pid (es ! i) = w ! i \<and>
        next_op P (w ! i) spre = Some (ev_op (es ! i)) \<and>
        enabled P (w ! i) spre"
    have run_four: "run P s0 (take i w) = Some spre"
      using four by (rule conjunct1)
    have rest1: "ev_pid (es ! i) = w ! i \<and>
        next_op P (w ! i) spre = Some (ev_op (es ! i)) \<and>
        enabled P (w ! i) spre"
      using four by (rule conjunct2)
    have pid_four: "ev_pid (es ! i) = w ! i" using rest1 by (rule conjunct1)
    show ?thesis
    proof (rule that)
      show "run P s0 (take i w) = Some spre" by (rule run_four)
      show "ev_pid (es ! i) = w ! i" by (rule pid_four)
    qed
  qed
  have absent: "q \<notin> set (drop i w)"
  proof
    assume "q \<in> set (drop i w)"
    then obtain t where t: "t < length (drop i w)" and eq: "drop i w ! t = q"
      by (auto simp: in_set_conv_nth)
    have idx: "i + t < length w" using t iw by simp
    have i_le: "i \<le> length w" using iw by simp
    then have drop_eq: "drop i w ! t = w ! (i + t)" by (rule nth_drop)
    have w_eq: "w ! (i + t) = q" using eq drop_eq by simp
    have pid_m: "ev_pid (es ! (i + t)) = q"
      using replay0_nth_pid[OF r0 idx] w_eq by simp
    show False
    proof (cases "t = 0")
      case True
      then have "i + t = i" by simp
      then have "ev_pid (es ! i) = q" using pid_m by simp
      then show False using pid_diff by simp
    next
      case False
      then have i_lt: "i < i + t" by simp
      have m_len: "i + t < length es" using idx len by simp
      have "ev_pid (es ! (i + t)) \<noteq> q"
        by (rule next_race_no_later_actor[OF nr empty i_lt m_len])
      then show False using pid_m by simp
    qed
  qed
  have suffix: "run P spre (drop i w) = Some sf"
  proof -
    have run_app: "run P s0 (take i w @ drop i w) = Some sf"
      using run_w by simp
    have app: "run P s0 (take i w @ drop i w) =
        (case run P s0 (take i w) of
           None \<Rightarrow> None
         | Some s' \<Rightarrow> run P s' (drop i w))"
      by (rule run_append)
    have " (case run P s0 (take i w) of
             None \<Rightarrow> None
           | Some s' \<Rightarrow> run P s' (drop i w)) = Some sf"
      using app run_app by simp
    then show ?thesis using run_pre by simp
  qed
  have pc_eq: "pc_of sf q = pc_of spre q"
    by (rule run_pc_stable[OF suffix absent])
  have np_same: "next_op P q sf = next_op P q spre"
    by (rule next_op_pc_eq[OF pc_eq])
  have np_pre: "next_op P q spre = Some a"
  proof -
    have "next_op P q sf = Some a" by (rule np_q)
    then show ?thesis using np_same by simp
  qed
  have en_op_sf: "enabled_op P q a sf"
  proof -
    have en_sf: "enabled P q sf" by (rule en_q)
    have "case next_op P q sf of None \<Rightarrow> False | Some b \<Rightarrow> enabled_op P q b sf"
      using en_sf by (simp add: enabled_def)
    then show ?thesis using np_q by simp
  qed
  have wf: "op_wf P a"
  proof (cases a)
    case (Lock m)
    then show ?thesis using nm by (simp add: mutex_operation_def)
  next
    case (Unlock m)
    then show ?thesis using nm by (simp add: mutex_operation_def)
  next
    case (Read x r)
    then show ?thesis using en_op_sf by simp
  next
    case (WriteConst x v)
    then show ?thesis using en_op_sf by simp
  next
    case (WriteRegAdd x r d)
    then show ?thesis using en_op_sf by simp
  next
    case (Cas x e n r)
    then show ?thesis using en_op_sf by simp
  next
    case (JumpIfZero r t)
    then show ?thesis using en_op_sf by simp
  next
    case Fence
    then show ?thesis using en_op_sf by simp
  qed
  have en_op: "enabled_op P q a spre" by (rule enabled_op_nonmutex[OF nm wf])
  have en_spre: "enabled P q spre"
  proof -
    have "case next_op P q spre of None \<Rightarrow> False | Some b \<Rightarrow> enabled_op P q b spre"
      using np_pre en_op by simp
    then show ?thesis by (simp add: enabled_def)
  qed
  show ?thesis
  proof (rule exI[where x = spre])
    show "run P s0 (take i w) = Some spre \<and> enabled P q spre"
    proof (rule conjI)
      show "run P s0 (take i w) = Some spre" by (rule run_pre)
      show "enabled P q spre" by (rule en_spre)
    qed
  qed
qed

lemma reversal_head_enabled_nil:
  assumes r0: "replay0 P s0 w = Some es"
    and nr: "next_race es i q a"
    and run_w: "run P s0 w = Some sf"
    and en_q: "enabled P q sf"
    and np_q: "next_op P q sf = Some a"
    and head: "reversal_seq es i q = p # rest"
    and empty: "notdep_indices es i = []"
    and nm: "\<not> mutex_operation a"
  shows "\<exists>spre. run P s0 (take i w) = Some spre \<and> enabled P p spre"
proof -
  have seq: "reversal_seq es i q = [q]"
    by (rule reversal_seq_nil_notdep[OF empty])
  have pq: "p = q"
  proof -
    have "p # rest = [q]" using head seq by simp
    then show ?thesis by simp
  qed
  have exq: "\<exists>spre. run P s0 (take i w) = Some spre \<and> enabled P q spre"
    by (rule reversal_nil_actor_enabled[OF r0 nr empty run_w en_q np_q nm])
  show ?thesis
  proof (rule exE[OF exq])
    fix spre
    assume both: "run P s0 (take i w) = Some spre \<and> enabled P q spre"
    have run_pre: "run P s0 (take i w) = Some spre" using both by (rule conjunct1)
    have en_q': "enabled P q spre" using both by (rule conjunct2)
    have en_p: "enabled P p spre" using en_q' pq by simp
    show ?thesis
    proof (rule exI[where x = spre])
      show "run P s0 (take i w) = Some spre \<and> enabled P p spre"
      proof (rule conjI)
        show "run P s0 (take i w) = Some spre" by (rule run_pre)
        show "enabled P p spre" by (rule en_p)
      qed
    qed
  qed
qed

lemma reversal_head_enabled_cons:
  assumes r0: "replay0 P s0 w = Some es"
    and head: "reversal_seq es i q = p # rest"
    and nd: "notdep_indices es i = k # ks"
  shows "\<exists>spre. run P s0 (take i w) = Some spre \<and> enabled P p spre"
proof -
  have hd_eq: "hd (reversal_seq es i q) = ev_pid (es ! k)"
    by (rule reversal_seq_hd_notdep[OF nd])
  have pk: "p = ev_pid (es ! k)"
  proof -
    have "hd (p # rest) = p" by simp
    moreover have "reversal_seq es i q = p # rest" by (rule head)
    ultimately show ?thesis using hd_eq by simp
  qed
  have exk: "\<exists>spre. run P s0 (take i w) = Some spre \<and>
      enabled P (ev_pid (es ! k)) spre"
    by (rule notdep_hd_enabled_before[OF r0 nd])
  show ?thesis
  proof (rule exE[OF exk])
    fix spre
    assume both: "run P s0 (take i w) = Some spre \<and>
        enabled P (ev_pid (es ! k)) spre"
    have run_pre: "run P s0 (take i w) = Some spre" using both by (rule conjunct1)
    have en_k: "enabled P (ev_pid (es ! k)) spre" using both by (rule conjunct2)
    have en_p: "enabled P p spre" using en_k pk by simp
    show ?thesis
    proof (rule exI[where x = spre])
      show "run P s0 (take i w) = Some spre \<and> enabled P p spre"
      proof (rule conjI)
        show "run P s0 (take i w) = Some spre" by (rule run_pre)
        show "enabled P p spre" by (rule en_p)
      qed
    qed
  qed
qed

theorem reversal_head_enabled_before:
  assumes r0: "replay0 P s0 w = Some es"
    and nr: "next_race es i q a"
    and run_w: "run P s0 w = Some sf"
    and en_q: "enabled P q sf"
    and np_q: "next_op P q sf = Some a"
    and head: "reversal_seq es i q = p # rest"
    and ready: "notdep_indices es i \<noteq> [] \<or> \<not> mutex_operation a"
  shows "\<exists>spre. run P s0 (take i w) = Some spre \<and> enabled P p spre"
proof (cases "notdep_indices es i")
  case Nil
  have nm: "\<not> mutex_operation a"
  proof (rule disjE[OF ready])
    assume nonempty: "notdep_indices es i \<noteq> []"
    show ?thesis using nonempty Nil by simp
  next
    assume nm0: "\<not> mutex_operation a"
    show ?thesis by (rule nm0)
  qed
  show ?thesis
    by (rule reversal_head_enabled_nil[OF r0 nr run_w en_q np_q head Nil nm])
next
  case (Cons k ks)
  show ?thesis
    by (rule reversal_head_enabled_cons[OF r0 head Cons])
qed

end
