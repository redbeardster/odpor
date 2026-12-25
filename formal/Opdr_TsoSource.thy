theory Opdr_TsoSource
  imports Opdr_TsoCover
begin

text \<open>
  Source sets and wakeup trees for TSO actor sequences.
  A wakeup tree is indexed by process and flush actors. A source set is a
  set of actors that can start every continuation up to Mazurkiewicz
  equivalence of TSO traces.
\<close>

datatype tso_wtree = TsoWLeaf | TsoWNode "tactor \<Rightarrow> tso_wtree option"

definition tso_wt_empty :: tso_wtree where
  "tso_wt_empty = TsoWNode (\<lambda>_. None)"

fun tso_wt_insert :: "tactor list \<Rightarrow> tso_wtree \<Rightarrow> tso_wtree" where
  "tso_wt_insert _ TsoWLeaf = TsoWLeaf"
| "tso_wt_insert [] (TsoWNode _) = TsoWLeaf"
| "tso_wt_insert (actor # actors) (TsoWNode ch) =
     TsoWNode (ch(actor := Some (tso_wt_insert actors
       (case ch actor of None \<Rightarrow> tso_wt_empty | Some t \<Rightarrow> t))))"

fun tso_wt_covered :: "tso_wtree \<Rightarrow> tactor list \<Rightarrow> bool" where
  "tso_wt_covered TsoWLeaf _ = True"
| "tso_wt_covered (TsoWNode _) [] = False"
| "tso_wt_covered (TsoWNode ch) (actor # actors) =
     (case ch actor of None \<Rightarrow> False | Some t \<Rightarrow> tso_wt_covered t actors)"

fun tso_wt_remove_sleeping :: "tactor set \<Rightarrow> tso_wtree \<Rightarrow> tso_wtree" where
  "tso_wt_remove_sleeping _ TsoWLeaf = TsoWLeaf"
| "tso_wt_remove_sleeping Sleep (TsoWNode ch) =
     TsoWNode (\<lambda>actor. if actor \<in> Sleep then None else ch actor)"

lemma tso_wt_covered_leaf: "tso_wt_covered TsoWLeaf seq"
  by simp

lemma tso_wt_empty_not_covered: "\<not> tso_wt_covered tso_wt_empty seq"
  by (cases seq) (simp_all add: tso_wt_empty_def)

lemma tso_wt_insert_leaf: "tso_wt_insert seq TsoWLeaf = TsoWLeaf"
  by simp

lemma tso_wt_insert_nil: "tso_wt_insert [] (TsoWNode ch) = TsoWLeaf"
  by simp

lemma tso_wt_covered_insert:
  "tso_wt_covered (tso_wt_insert seq t) seq"
proof (induct seq arbitrary: t)
  case Nil
  then show ?case by (cases t) simp_all
next
  case (Cons actor actors)
  show ?case
  proof (cases t)
    case TsoWLeaf
    then show ?thesis by simp
  next
    case (TsoWNode ch)
    let ?child = "case ch actor of None \<Rightarrow> tso_wt_empty | Some u \<Rightarrow> u"
    have "tso_wt_covered (tso_wt_insert actors ?child) actors"
      by (rule Cons.hyps)
    then show ?thesis using TsoWNode by simp
  qed
qed

lemma tso_wt_covered_insert_mono:
  assumes "tso_wt_covered t seq'"
  shows "tso_wt_covered (tso_wt_insert seq t) seq'"
  using assms
proof (induct seq arbitrary: t seq')
  case Nil
  then show ?case by (cases t) simp_all
next
  case (Cons actor actors)
  show ?case
  proof (cases t)
    case TsoWLeaf
    then show ?thesis using Cons.prems by simp
  next
    case (TsoWNode ch)
    show ?thesis
    proof (cases seq')
      case Nil
      then show ?thesis using Cons.prems TsoWNode by simp
    next
      case (Cons other others)
      show ?thesis
      proof (cases "other = actor")
        case True
        have child: "tso_wt_covered (case ch actor of None \<Rightarrow> tso_wt_empty | Some u \<Rightarrow> u) others"
        proof (cases "ch actor")
          case None
          then have "\<not> tso_wt_covered (TsoWNode ch) (actor # others)" by simp
          then show ?thesis using Cons.prems TsoWNode Cons True by simp
        next
          case (Some u)
          then show ?thesis using Cons.prems TsoWNode Cons True by simp
        qed
        have "tso_wt_covered (tso_wt_insert actors
            (case ch actor of None \<Rightarrow> tso_wt_empty | Some u \<Rightarrow> u)) others"
          by (rule Cons.hyps[OF child])
        then show ?thesis using TsoWNode Cons True by simp
      next
        case False
        then show ?thesis using Cons.prems TsoWNode Cons by (cases "ch other") simp_all
      qed
    qed
  qed
qed

lemma tso_wt_remove_sleeping_leaf:
  "tso_wt_remove_sleeping Sleep TsoWLeaf = TsoWLeaf"
  by simp

lemma tso_wt_covered_remove_sleeping:
  assumes cov: "tso_wt_covered t seq"
    and awake: "seq = [] \<or> hd seq \<notin> Sleep"
  shows "tso_wt_covered (tso_wt_remove_sleeping Sleep t) seq"
proof (cases t)
  case TsoWLeaf
  then show ?thesis by simp
next
  case (TsoWNode ch)
  show ?thesis
  proof (cases seq)
    case Nil
    then show ?thesis using cov TsoWNode by simp
  next
    case (Cons actor actors)
    have "actor \<notin> Sleep" using awake Cons by simp
    then show ?thesis using cov TsoWNode Cons by (cases "ch actor") simp_all
  qed
qed

lemma tso_wt_remove_sleeping_root:
  assumes "actor \<in> Sleep"
  shows "\<not> tso_wt_covered (tso_wt_remove_sleeping Sleep (TsoWNode ch)) (actor # actors)"
  using assms by simp

definition tso_wt_seed :: "tactor list \<Rightarrow> tso_wtree \<Rightarrow> tso_wtree" where
  "tso_wt_seed actors t = fold (\<lambda>actor t. tso_wt_insert [actor] t) actors t"

lemma tso_wt_seed_preserves:
  assumes "tso_wt_covered t seq"
  shows "tso_wt_covered (tso_wt_seed actors t) seq"
  using assms
proof (induct actors arbitrary: t)
  case Nil
  then show ?case by (simp add: tso_wt_seed_def)
next
  case (Cons other others)
  have "tso_wt_covered (tso_wt_insert [other] t) seq"
    by (rule tso_wt_covered_insert_mono[OF Cons.prems])
  then have "tso_wt_covered (tso_wt_seed others (tso_wt_insert [other] t)) seq"
    by (rule Cons.hyps)
  then show ?case by (simp add: tso_wt_seed_def)
qed

lemma tso_wt_seed_covers:
  assumes "actor \<in> set actors"
  shows "tso_wt_covered (tso_wt_seed actors t) [actor]"
  using assms
proof (induct actors arbitrary: t)
  case Nil
  then show ?case by simp
next
  case (Cons other others)
  show ?case
  proof (cases "actor \<in> set others")
    case True
    then have "tso_wt_covered (tso_wt_seed others (tso_wt_insert [other] t)) [actor]"
      by (rule Cons.hyps)
    then show ?thesis by (simp add: tso_wt_seed_def)
  next
    case False
    then have eq: "actor = other" using Cons.prems by simp
    have "tso_wt_covered (tso_wt_insert [other] t) [actor]"
      using eq by (simp add: tso_wt_covered_insert)
    then have "tso_wt_covered (tso_wt_seed others (tso_wt_insert [other] t)) [actor]"
      by (rule tso_wt_seed_preserves)
    then show ?thesis by (simp add: tso_wt_seed_def)
  qed
qed

definition tso_source_set :: "program \<Rightarrow> tso_state \<Rightarrow> tactor set \<Rightarrow> bool" where
  "tso_source_set P s S \<longleftrightarrow>
     (\<forall>w. tso_run P s w \<noteq> None \<longrightarrow> w \<noteq> [] \<longrightarrow>
        (\<exists>actor \<in> S. \<exists>w'. tso_trace_equiv P s w w' \<and> w' \<noteq> [] \<and> hd w' = actor))"

lemma tso_run_nonempty_hd_enabled:
  assumes "tso_run P s (actor # w) = Some s'"
  shows "tso_enabled P actor s"
  using assms by (auto simp: tso_enabled_iff_step split: option.splits)

theorem tso_enabled_source_set:
  "tso_source_set P s {actor. tso_enabled P actor s}"
proof (unfold tso_source_set_def, intro allI impI)
  fix w
  assume run: "tso_run P s w \<noteq> None" and nonempty: "w \<noteq> []"
  obtain actor actors where w: "w = actor # actors" using nonempty by (cases w) auto
  obtain s' where "tso_run P s (actor # actors) = Some s'"
    using run w by auto
  then have en: "tso_enabled P actor s" by (rule tso_run_nonempty_hd_enabled)
  have eqv: "tso_trace_equiv P s w w" by (rule tso_trace_equiv_refl)
  show "\<exists>actor\<in>{actor. tso_enabled P actor s}.
      \<exists>w'. tso_trace_equiv P s w w' \<and> w' \<noteq> [] \<and> hd w' = actor"
  proof (rule bexI[where x = actor])
    show "\<exists>w'. tso_trace_equiv P s w w' \<and> w' \<noteq> [] \<and> hd w' = actor"
      using eqv w by auto
    show "actor \<in> {actor. tso_enabled P actor s}" using en by simp
  qed
qed

theorem tso_source_set_mono:
  assumes src: "tso_source_set P s S" and sub: "S \<subseteq> T"
  shows "tso_source_set P s T"
proof (unfold tso_source_set_def, intro allI impI)
  fix w
  assume run: "tso_run P s w \<noteq> None" and nonempty: "w \<noteq> []"
  obtain actor w' where actorS: "actor \<in> S" and eqv: "tso_trace_equiv P s w w'"
    and w': "w' \<noteq> []" and hd: "hd w' = actor"
    using src run nonempty by (auto simp: tso_source_set_def)
  have "actor \<in> T" using actorS sub by blast
  then show "\<exists>actor\<in>T. \<exists>w'. tso_trace_equiv P s w w' \<and> w' \<noteq> [] \<and> hd w' = actor"
    using eqv w' hd by blast
qed

theorem tso_source_set_covers_start:
  assumes src: "tso_source_set P s S"
    and run: "tso_run P s w = Some s'"
    and nonempty: "w \<noteq> []"
  shows "\<exists>actor \<in> S. \<exists>w'. tso_trace_equiv P s w w' \<and> w' \<noteq> [] \<and> hd w' = actor"
  using src run nonempty by (auto simp: tso_source_set_def)

lemma tso_source_set_ex_head:
  assumes src: "tso_source_set P s S"
    and max: "tso_maximal_run P s w"
    and nonempty: "w \<noteq> []"
  shows "\<exists>actor \<in> S. \<exists>w'. tso_trace_equiv P s w w' \<and> w' \<noteq> [] \<and> hd w' = actor"
proof -
  obtain sf where "tso_run P s w = Some sf" using max by (auto simp: tso_maximal_run_def)
  then have "tso_run P s w \<noteq> None" by simp
  then show ?thesis using src nonempty by (auto simp: tso_source_set_def)
qed

end
