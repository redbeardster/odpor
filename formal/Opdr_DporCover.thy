theory Opdr_DporCover
  imports Opdr_DporSearch
begin

text \<open>
  Coverage steps beyond singleton reversals.
  A program whose events all happen-before every later event has only
  singleton reversals, so the race-inserting search covers it. The
  conflicting-writes program is such a program. A three-process program
  produces a reversal of length two, which leaves a partial child tree.
  Sleeping an explored root preserves the remaining source condition of
  the other roots; a partial child still needs its own remaining source
  condition.
\<close>

lemma notdep_empty_if_all_hb:
  assumes all: "\<forall>k. i < k \<and> k < length es \<longrightarrow> hb es i k"
  shows "notdep_indices es i = []"
proof -
  have empty: "set (notdep_indices es i) = {}"
  proof (rule equals0I)
    fix k
    assume kin: "k \<in> set (notdep_indices es i)"
    have bounds: "i < k \<and> k < length es \<and> \<not> hb es i k"
      by (rule notdep_indices_bounds[OF kin])
    have ik: "i < k" using bounds by (rule conjunct1)
    have rest: "k < length es \<and> \<not> hb es i k" using bounds by (rule conjunct2)
    have k_lt: "k < length es" using rest by (rule conjunct1)
    have nhb: "\<not> hb es i k" using rest by (rule conjunct2)
    have himp: "i < k \<and> k < length es \<longrightarrow> hb es i k"
      using all by (rule spec[where x = k])
    have both_k: "i < k \<and> k < length es" using ik k_lt by simp
    have hbik: "hb es i k" by (rule mp[OF himp both_k])
    show False by (rule notE[OF nhb hbik])
  qed
  show ?thesis using empty by simp
qed

lemma reversal_length_one_if_notdep_nil:
  assumes "notdep_indices es i = []"
  shows "length (reversal_seq es i q) = 1"
  using assms by (simp add: reversal_seq_def)

lemma hb_of_conflict_events:
  assumes ij: "i < j" and j: "j < length es"
    and diff: "ev_pid (es ! i) \<noteq> ev_pid (es ! j)"
    and cf: "conflict (ev_op (es ! i)) (ev_op (es ! j))"
  shows "hb es i j"
  by (rule hb_cf[OF ij j diff cf])

lemma later_hb_if_same_or_conflict:
  assumes ij: "i < j" and j: "j < length es"
    and same_or_cf:
      "ev_pid (es ! i) = ev_pid (es ! j) \<or>
       conflict (ev_op (es ! i)) (ev_op (es ! j))"
  shows "hb es i j"
proof (rule disjE[OF same_or_cf])
  assume same: "ev_pid (es ! i) = ev_pid (es ! j)"
  show ?thesis by (rule hb_po[OF ij j same])
next
  assume cf: "conflict (ev_op (es ! i)) (ev_op (es ! j))"
  show ?thesis
  proof (cases "ev_pid (es ! i) = ev_pid (es ! j)")
    case True
    then show ?thesis by (rule hb_po[OF ij j])
  next
    case False
    show ?thesis by (rule hb_of_conflict_events[OF ij j False cf])
  qed
qed

lemma awake_enabled_remaining_source:
  "remaining_source P s Sleep {p. enabled P p s \<and> p \<notin> Sleep}"
proof (unfold remaining_source_def, intro allI impI)
  fix w
  assume run: "run P s w \<noteq> None" and nonempty: "w \<noteq> []"
  obtain p ps where w: "w = p # ps" using nonempty by (cases w) auto
  obtain s' where runp: "run P s (p # ps) = Some s'"
    using run w by auto
  have en: "enabled P p s" by (rule run_nonempty_hd_enabled[OF runp])
  have eqv: "trace_equiv P s w w" by (rule trace_equiv_refl)
  show "sleep_postponed P s Sleep w \<or>
      (\<exists>q\<in>{r. enabled P r s \<and> r \<notin> Sleep}. q \<notin> Sleep \<and>
         (\<exists>w'. trace_equiv P s w w' \<and> w' \<noteq> [] \<and> hd w' = q))"
  proof (cases "p \<in> Sleep")
    case True
    have hdw: "hd w = p" using w by simp
    have post: "sleep_postponed P s Sleep w"
      by (rule sleep_postponed_hd[OF True nonempty hdw])
    show ?thesis using post by simp
  next
    case False
    have pin: "p \<in> {r. enabled P r s \<and> r \<notin> Sleep}" using en False by simp
    have exw: "\<exists>w'. trace_equiv P s w w' \<and> w' \<noteq> [] \<and> hd w' = p"
    proof (rule exI[where x = w])
      show "trace_equiv P s w w \<and> w \<noteq> [] \<and> hd w = p"
        using eqv nonempty w by simp
    qed
    show ?thesis using pin False exw by blast
  qed
qed

lemma remaining_after_explore:
  assumes rem: "remaining_source P s Sleep S"
  shows "remaining_source P s (insert p Sleep) (S - {p})"
proof (unfold remaining_source_def, intro allI impI)
  fix w
  assume run: "run P s w \<noteq> None" and nonempty: "w \<noteq> []"
  show "sleep_postponed P s (insert p Sleep) w \<or>
      (\<exists>q\<in>S - {p}. q \<notin> insert p Sleep \<and>
         (\<exists>w'. trace_equiv P s w w' \<and> w' \<noteq> [] \<and> hd w' = q))"
  proof (cases "sleep_postponed P s (insert p Sleep) w")
    case True
    then show ?thesis by simp
  next
    case False
    have not_old: "\<not> sleep_postponed P s Sleep w"
    proof
      assume old: "sleep_postponed P s Sleep w"
      obtain q w' where qS: "q \<in> Sleep" and eqv: "trace_equiv P s w w'"
        and w'ne: "w' \<noteq> []" and hd: "hd w' = q"
        using old by (auto simp: sleep_postponed_def)
      have qin: "q \<in> insert p Sleep" using qS by simp
      have post: "sleep_postponed P s (insert p Sleep) w"
      proof (unfold sleep_postponed_def, rule bexI[where x = q])
        show "\<exists>w''. trace_equiv P s w w'' \<and> w'' \<noteq> [] \<and> hd w'' = q"
        proof (rule exI[where x = w'])
          show "trace_equiv P s w w' \<and> w' \<noteq> [] \<and> hd w' = q"
            using eqv w'ne hd by simp
        qed
        show "q \<in> insert p Sleep" by (rule qin)
      qed
      show False by (rule notE[OF False post])
    qed
    obtain q w' where qS: "q \<in> S" and awake: "q \<notin> Sleep"
      and eqv: "trace_equiv P s w w'" and w'ne: "w' \<noteq> []" and hd: "hd w' = q"
      using remaining_source_ex_start[OF rem run nonempty not_old] by blast
    have qp: "q \<noteq> p"
    proof
      assume qp0: "q = p"
      have pin: "p \<in> insert p Sleep" by simp
      have hd_p: "hd w' = p" using hd qp0 by simp
      have post: "sleep_postponed P s (insert p Sleep) w"
      proof (unfold sleep_postponed_def, rule bexI[where x = p])
        show "\<exists>w''. trace_equiv P s w w'' \<and> w'' \<noteq> [] \<and> hd w'' = p"
        proof (rule exI[where x = w'])
          show "trace_equiv P s w w' \<and> w' \<noteq> [] \<and> hd w' = p"
            using eqv w'ne hd_p by simp
        qed
        show "p \<in> insert p Sleep" by (rule pin)
      qed
      show False by (rule notE[OF False post])
    qed
    have qdiff: "q \<in> S - {p}" using qS qp by simp
    have qawake: "q \<notin> insert p Sleep" using awake qp by simp
    have exw: "\<exists>w''. trace_equiv P s w w'' \<and> w'' \<noteq> [] \<and> hd w'' = q"
    proof (rule exI[where x = w'])
      show "trace_equiv P s w w' \<and> w' \<noteq> [] \<and> hd w' = q"
        using eqv w'ne hd by simp
    qed
    show ?thesis using qdiff qawake exw by blast
  qed
qed

definition awake_roots :: "program \<Rightarrow> state \<Rightarrow> pid set \<Rightarrow> wtree \<Rightarrow> pid set" where
  "awake_roots P s Sleep W =
     {p. p \<in> wt_roots W \<and> enabled P p s \<and> p \<notin> Sleep}"

definition tree_covers :: "program \<Rightarrow> state \<Rightarrow> pid set \<Rightarrow> wtree \<Rightarrow> bool" where
  "tree_covers P s Sleep W \<longleftrightarrow>
     remaining_source P s Sleep (awake_roots P s Sleep W)"

lemma awake_roots_mono:
  assumes sub: "wt_roots W \<subseteq> wt_roots W'"
  shows "awake_roots P s Sleep W \<subseteq> awake_roots P s Sleep W'"
proof (rule subsetI)
  fix q
  assume qin: "q \<in> awake_roots P s Sleep W"
  have root: "q \<in> wt_roots W" using qin by (simp add: awake_roots_def)
  have en: "enabled P q s" using qin by (simp add: awake_roots_def)
  have awake: "q \<notin> Sleep" using qin by (simp add: awake_roots_def)
  have root': "q \<in> wt_roots W'" using root sub by blast
  show "q \<in> awake_roots P s Sleep W'"
    using root' en awake by (simp add: awake_roots_def)
qed

lemma tree_covers_mono:
  assumes cov: "tree_covers P s Sleep W"
    and sub: "wt_roots W \<subseteq> wt_roots W'"
  shows "tree_covers P s Sleep W'"
proof -
  have rem: "remaining_source P s Sleep (awake_roots P s Sleep W)"
    using cov by (simp add: tree_covers_def)
  have roots: "awake_roots P s Sleep W \<subseteq> awake_roots P s Sleep W'"
    by (rule awake_roots_mono[OF sub])
  have "remaining_source P s Sleep (awake_roots P s Sleep W')"
    by (rule remaining_source_mono[OF rem roots])
  then show ?thesis by (simp add: tree_covers_def)
qed

lemma tree_covers_insert_races:
  assumes "tree_covers P s Sleep W"
  shows "tree_covers P s Sleep (insert_races_at d rs W)"
  by (rule tree_covers_mono[OF assms insert_races_at_mono_roots])

lemma wake_ready_open_tree_covers:
  assumes openW: "wt_open W"
  shows "tree_covers P s Sleep (wake_ready P s Sleep W)"
proof -
  have sub: "{p. enabled P p s \<and> p \<notin> Sleep} \<subseteq>
      awake_roots P s Sleep (wake_ready P s Sleep W)"
  proof (rule subsetI)
    fix p
    assume pin: "p \<in> {q. enabled P q s \<and> q \<notin> Sleep}"
    have en: "enabled P p s" using pin by simp
    have awake: "p \<notin> Sleep" using pin by simp
    have root: "p \<in> wt_roots (wake_ready P s Sleep W)"
      by (rule wake_ready_open_root[OF openW en awake])
    show "p \<in> awake_roots P s Sleep (wake_ready P s Sleep W)"
      using root en awake by (simp add: awake_roots_def)
  qed
  have rem: "remaining_source P s Sleep {p. enabled P p s \<and> p \<notin> Sleep}"
    by (rule awake_enabled_remaining_source)
  have "remaining_source P s Sleep
      (awake_roots P s Sleep (wake_ready P s Sleep W))"
    by (rule remaining_source_mono[OF rem sub])
  then show ?thesis by (simp add: tree_covers_def)
qed

lemma conflict_writes_jump_free:
  "jump_free prog_conflict_writes"
  by (auto simp: jump_free_def prog_conflict_writes_def)

lemma conflict_writes_pc_bound:
  "\<forall>q < n_procs prog_conflict_writes.
      pc_of initial_state q \<le> length (code prog_conflict_writes q)"
  by (simp add: prog_conflict_writes_def initial_state_def)

lemma conflict_writes_rem_steps:
  "rem_steps prog_conflict_writes initial_state = 2"
proof -
  have unfold: "rem_steps prog_conflict_writes initial_state =
      (\<Sum>p<2. length (code prog_conflict_writes p) - pc_of initial_state p)"
    by (simp add: rem_steps_def prog_conflict_writes_def)
  have two: "(2::nat) = Suc (Suc 0)" by simp
  have step2:
      "(\<Sum>p<Suc (Suc 0). length (code prog_conflict_writes p) - pc_of initial_state p) =
       (\<Sum>p<Suc 0. length (code prog_conflict_writes p) - pc_of initial_state p) +
       (length (code prog_conflict_writes (Suc 0)) - pc_of initial_state (Suc 0))"
    by (rule sum.lessThan_Suc)
  have step1:
      "(\<Sum>p<Suc 0. length (code prog_conflict_writes p) - pc_of initial_state p) =
       (\<Sum>p<0. length (code prog_conflict_writes p) - pc_of initial_state p) +
       (length (code prog_conflict_writes 0) - pc_of initial_state 0)"
    by (rule sum.lessThan_Suc)
  have zero: "(\<Sum>p<(0::nat). length (code prog_conflict_writes p) - pc_of initial_state p) = 0"
    by simp
  have f0: "length (code prog_conflict_writes 0) - pc_of initial_state 0 = 1"
    by (simp add: prog_conflict_writes_def initial_state_def)
  have f1: "length (code prog_conflict_writes (Suc 0)) - pc_of initial_state (Suc 0) = 1"
    by (simp add: prog_conflict_writes_def initial_state_def)
  have sum_suc:
      "(\<Sum>p<Suc (Suc 0). length (code prog_conflict_writes p) - pc_of initial_state p) =
       Suc (Suc 0)"
    using step2 step1 zero f0 f1 by simp
  have sum2: "(\<Sum>p<2. length (code prog_conflict_writes p) - pc_of initial_state p) = 2"
    unfolding two using sum_suc by simp
  show ?thesis using unfold sum2 by simp
qed

lemma conflict_writes_next_op:
  assumes np: "next_op prog_conflict_writes p s = Some a"
  shows "(p = 0 \<and> a = WriteConst 0 1) \<or> (p = 1 \<and> a = WriteConst 0 2)"
proof -
  have iff: "p < n_procs prog_conflict_writes \<and>
      pc_of s p < length (code prog_conflict_writes p) \<and>
      a = code prog_conflict_writes p ! pc_of s p"
    using np by (simp add: next_op_some_iff)
  have p_lt: "p < n_procs prog_conflict_writes" using iff by (rule conjunct1)
  have rest: "pc_of s p < length (code prog_conflict_writes p) \<and>
      a = code prog_conflict_writes p ! pc_of s p"
    using iff by (rule conjunct2)
  have pc: "pc_of s p < length (code prog_conflict_writes p)"
    using rest by (rule conjunct1)
  have a_eq: "a = code prog_conflict_writes p ! pc_of s p"
    using rest by (rule conjunct2)
  have p2: "p < 2" using p_lt by (simp add: prog_conflict_writes_def)
  show ?thesis
  proof (cases "p = 0")
    case True
    have code0: "code prog_conflict_writes 0 = [WriteConst 0 1]"
      by (simp add: prog_conflict_writes_def)
    have len: "length (code prog_conflict_writes p) = 1"
      using True code0 by simp
    have pc0: "pc_of s p = 0" using pc len by simp
    have "a = WriteConst 0 1" using a_eq True pc0 code0 by simp
    then show ?thesis using True by simp
  next
    case False
    have p1: "p = 1" using p2 False by simp
    have code1: "code prog_conflict_writes 1 = [WriteConst 0 2]"
      by (simp add: prog_conflict_writes_def)
    have len: "length (code prog_conflict_writes p) = 1"
      using p1 code1 by simp
    have pc0: "pc_of s p = 0" using pc len by simp
    have "a = WriteConst 0 2" using a_eq p1 pc0 code1 by simp
    then show ?thesis using p1 by simp
  qed
qed

lemma conflict_writes_replay_op:
  assumes r0: "replay0 prog_conflict_writes s w = Some es"
    and i: "i < length es"
  shows "ev_op (es ! i) = WriteConst 0 1 \<or> ev_op (es ! i) = WriteConst 0 2"
proof -
  have len: "length es = length w" by (rule replay0_length[OF r0])
  have iw: "i < length w" using i len by simp
  obtain s' C' where rep: "replay prog_conflict_writes s clock0 0 w =
      Some (es, s', C')"
    using replay0_some_replay[OF r0] by blast
  obtain spre pid np en where
      np: "next_op prog_conflict_writes (w ! i) spre = Some (ev_op (es ! i))"
    using replay_nth_step[OF rep iw] by blast
  have nxt: "(w ! i = 0 \<and> ev_op (es ! i) = WriteConst 0 1) \<or>
      (w ! i = 1 \<and> ev_op (es ! i) = WriteConst 0 2)"
    by (rule conflict_writes_next_op[OF np])
  show ?thesis
  proof (rule disjE[OF nxt])
    assume "w ! i = 0 \<and> ev_op (es ! i) = WriteConst 0 1"
    then show ?thesis by simp
  next
    assume "w ! i = 1 \<and> ev_op (es ! i) = WriteConst 0 2"
    then show ?thesis by simp
  qed
qed

lemma conflict_writes_write_conflict:
  assumes a: "a = WriteConst 0 1 \<or> a = WriteConst 0 2"
    and b: "b = WriteConst 0 1 \<or> b = WriteConst 0 2"
  shows "conflict a b"
proof (rule disjE[OF a])
  assume a1: "a = WriteConst 0 1"
  show ?thesis
  proof (rule disjE[OF b])
    assume "b = WriteConst 0 1"
    then show ?thesis using a1 by (simp add: conflict_def)
  next
    assume "b = WriteConst 0 2"
    then show ?thesis using a1 by (simp add: conflict_def)
  qed
next
  assume a2: "a = WriteConst 0 2"
  show ?thesis
  proof (rule disjE[OF b])
    assume "b = WriteConst 0 1"
    then show ?thesis using a2 by (simp add: conflict_def)
  next
    assume "b = WriteConst 0 2"
    then show ?thesis using a2 by (simp add: conflict_def)
  qed
qed

lemma conflict_writes_events_conflict:
  assumes r0: "replay0 prog_conflict_writes s w = Some es"
    and i: "i < length es" and j: "j < length es"
  shows "conflict (ev_op (es ! i)) (ev_op (es ! j))"
proof -
  have opi: "ev_op (es ! i) = WriteConst 0 1 \<or> ev_op (es ! i) = WriteConst 0 2"
    by (rule conflict_writes_replay_op[OF r0 i])
  have opj: "ev_op (es ! j) = WriteConst 0 1 \<or> ev_op (es ! j) = WriteConst 0 2"
    by (rule conflict_writes_replay_op[OF r0 j])
  show ?thesis by (rule conflict_writes_write_conflict[OF opi opj])
qed

lemma conflict_writes_later_hb:
  assumes r0: "replay0 prog_conflict_writes s w = Some es"
    and ik: "i < k" and k: "k < length es"
  shows "hb es i k"
proof -
  have i: "i < length es" using ik k by simp
  have cf: "conflict (ev_op (es ! i)) (ev_op (es ! k))"
    by (rule conflict_writes_events_conflict[OF r0 i k])
  have same_or: "ev_pid (es ! i) = ev_pid (es ! k) \<or>
      conflict (ev_op (es ! i)) (ev_op (es ! k))"
    using cf by simp
  show ?thesis by (rule later_hb_if_same_or_conflict[OF ik k same_or])
qed

theorem conflict_writes_singleton_races:
  "singleton_races prog_conflict_writes"
proof (unfold singleton_races_def, intro allI impI)
  fix s w es i q a
  assume r0: "replay0 prog_conflict_writes s w = Some es"
    and race: "next_race es i q a"
  have i_lt: "i < length es" using race by (simp add: next_race_def)
  have all: "\<forall>k. i < k \<and> k < length es \<longrightarrow> hb es i k"
  proof (intro allI impI)
    fix k
    assume both: "i < k \<and> k < length es"
    have ik: "i < k" using both by (rule conjunct1)
    have k_lt: "k < length es" using both by (rule conjunct2)
    show "hb es i k" by (rule conflict_writes_later_hb[OF r0 ik k_lt])
  qed
  have nd: "notdep_indices es i = []"
    by (rule notdep_empty_if_all_hb[OF all])
  show "length (reversal_seq es i q) = 1"
    by (rule reversal_length_one_if_notdep_nil[OF nd])
qed

theorem conflict_writes_dpor_covers:
  assumes max: "maximal_run prog_conflict_writes initial_state w"
  shows "\<exists>w'. w' \<in> dpor_search 2 prog_conflict_writes initial_state \<and>
      trace_equiv prog_conflict_writes initial_state w w'"
proof -
  obtain sf where run: "run prog_conflict_writes initial_state w = Some sf"
    using max by (auto simp: maximal_run_def)
  have "length w \<le> rem_steps prog_conflict_writes initial_state"
    by (rule jump_free_run_bounded[OF conflict_writes_jump_free run conflict_writes_pc_bound])
  then have len: "length w \<le> 2" using conflict_writes_rem_steps by simp
  show ?thesis
    by (rule dpor_search_covers_singleton[OF conflict_writes_singleton_races len max])
qed

definition prog_len2_race :: program where
  "prog_len2_race =
     \<lparr> n_procs = 3,
       n_vars = 2,
       n_regs = 1,
       n_mutexes = 0,
       code = (\<lambda>p. if p = 0 then [WriteConst 0 1]
                   else if p = 1 then [WriteConst 1 1]
                   else if p = 2 then [WriteConst 0 2]
                   else []) \<rparr>"

lemma prog_len2_jump_free:
  "jump_free prog_len2_race"
  by (auto simp: jump_free_def prog_len2_race_def)

lemma prog_len2_run01:
  "run prog_len2_race initial_state [0, 1] \<noteq> None"
  by (simp add: prog_len2_race_def initial_state_def step_def
      enabled_def next_op_def op_wf_def)

lemma prog_len2_replay01:
  "\<exists>es. replay0 prog_len2_race initial_state [0, 1] = Some es"
proof -
  obtain s' where run01: "run prog_len2_race initial_state [0, 1] = Some s'"
    using prog_len2_run01 by auto
  obtain es C' where
    "replay prog_len2_race initial_state clock0 0 [0, 1] = Some (es, s', C')"
    using run_replay[OF run01] by blast
  then show ?thesis by (auto simp: replay0_def)
qed

lemma not_hb_two_independent:
  assumes len: "length es = 2"
    and diff: "ev_pid (es ! 0) \<noteq> ev_pid (es ! 1)"
    and ind: "\<not> conflict (ev_op (es ! 0)) (ev_op (es ! 1))"
  shows "\<not> hb es 0 1"
proof
  assume hb01: "hb es 0 1"
  show False
    using hb01
  proof (cases rule: hb.cases)
    case hb_po
    then show False using diff by simp
  next
    case hb_cf
    then show False using ind by simp
  next
    case (hb_tr j)
    have b0: "0 < j \<and> j < length es" by (rule hb_bounds[OF hb_tr(1)])
    have b1: "j < 1 \<and> 1 < length es" by (rule hb_bounds[OF hb_tr(2)])
    have "0 < j" using b0 by (rule conjunct1)
    moreover have "j < 1" using b1 by (rule conjunct1)
    ultimately show False by simp
  qed
qed

lemma prog_len2_ops01:
  assumes r0: "replay0 prog_len2_race initial_state [0, 1] = Some es"
  shows "ev_op (es ! 0) = WriteConst 0 1 \<and> ev_op (es ! 1) = WriteConst 1 1 \<and>
     ev_pid (es ! 0) = 0 \<and> ev_pid (es ! 1) = 1 \<and> length es = 2"
proof -
  have len: "length es = 2" using replay0_length[OF r0] by simp
  have pid0: "ev_pid (es ! 0) = 0" using replay0_nth_pid[OF r0] by simp
  have pid1: "ev_pid (es ! 1) = 1" using replay0_nth_pid[OF r0] by simp
  obtain s' C' where rep: "replay prog_len2_race initial_state clock0 0 [0, 1] =
      Some (es, s', C')"
    using replay0_some_replay[OF r0] by blast
  have nxt0: "next_op prog_len2_race 0 initial_state = Some (WriteConst 0 1)"
    by (simp add: prog_len2_race_def initial_state_def next_op_def)
  have nxt1: "next_op prog_len2_race 1 (exec_op 0 (WriteConst 0 1) initial_state) =
      Some (WriteConst 1 1)"
    by (simp add: prog_len2_race_def initial_state_def next_op_def)
  have op0: "ev_op (es ! 0) = WriteConst 0 1"
    using rep nxt0 by (auto split: option.splits prod.splits if_splits)
  have op1: "ev_op (es ! 1) = WriteConst 1 1"
    using rep nxt0 nxt1 by (auto split: option.splits prod.splits if_splits)
  show ?thesis using len pid0 pid1 op0 op1 by simp
qed

lemma prog_len2_not_closed:
  assumes r0: "replay0 prog_len2_race initial_state [0, 1] = Some es"
  shows "\<not> closed_by_later_conflict es 0"
proof
  assume closed: "closed_by_later_conflict es 0"
  obtain k where k0: "0 < k" and klen: "k < length es"
    and cf: "conflict (ev_op (es ! 0)) (ev_op (es ! k))"
    using closed by (auto simp: closed_by_later_conflict_def)
  have ops: "ev_op (es ! 0) = WriteConst 0 1 \<and> ev_op (es ! 1) = WriteConst 1 1 \<and>
      length es = 2"
    using prog_len2_ops01[OF r0] by simp
  have k1: "k = 1" using k0 klen ops by simp
  have "conflict (WriteConst 0 1) (WriteConst 1 1)"
    using cf ops k1 by simp
  then show False by (simp add: conflict_def)
qed

lemma prog_len2_next_race:
  assumes r0: "replay0 prog_len2_race initial_state [0, 1] = Some es"
  shows "next_race es 0 2 (WriteConst 0 2)"
proof -
  have ops: "ev_op (es ! 0) = WriteConst 0 1 \<and> ev_op (es ! 1) = WriteConst 1 1 \<and>
      ev_pid (es ! 0) = 0 \<and> ev_pid (es ! 1) = 1 \<and> length es = 2"
    by (rule prog_len2_ops01[OF r0])
  have i: "0 < length es" using ops by simp
  have diff: "ev_pid (es ! 0) \<noteq> 2" using ops by simp
  have cf: "conflict (ev_op (es ! 0)) (WriteConst 0 2)"
    using ops by (simp add: conflict_def)
  have noclose: "\<not> closed_by_later_conflict es 0"
    by (rule prog_len2_not_closed[OF r0])
  have nolater: "\<nexists>m. 0 < m \<and> m < length es \<and> ev_pid (es ! m) = 2 \<and> hb es 0 m"
  proof
    assume ex: "\<exists>m. 0 < m \<and> m < length es \<and> ev_pid (es ! m) = 2 \<and> hb es 0 m"
    obtain m where m0: "0 < m" and mlen: "m < length es"
      and pid: "ev_pid (es ! m) = 2"
      using ex by blast
    have m1: "m = 1" using m0 mlen ops by simp
    have "ev_pid (es ! 1) = 2" using pid m1 by simp
    then show False using ops by simp
  qed
  show ?thesis
    unfolding next_race_def
    using i diff cf noclose nolater by simp
qed

lemma prog_len2_notdep:
  assumes r0: "replay0 prog_len2_race initial_state [0, 1] = Some es"
  shows "notdep_indices es 0 = [1]"
proof -
  have ops: "ev_op (es ! 0) = WriteConst 0 1 \<and> ev_op (es ! 1) = WriteConst 1 1 \<and>
      ev_pid (es ! 0) = 0 \<and> ev_pid (es ! 1) = 1 \<and> length es = 2"
    by (rule prog_len2_ops01[OF r0])
  have nhb: "\<not> hb es 0 1"
  proof (rule not_hb_two_independent)
    show "length es = 2" using ops by simp
    show "ev_pid (es ! 0) \<noteq> ev_pid (es ! 1)" using ops by simp
    show "\<not> conflict (ev_op (es ! 0)) (ev_op (es ! 1))"
      using ops by (simp add: conflict_def)
  qed
  have len2: "length es = 2" using ops by simp
  have upt2: "[0..<Suc (Suc 0)] = [0, Suc 0]" by simp
  have two: "(2::nat) = Suc (Suc 0)" by simp
  have upto: "[0..<length es] = [0, 1]"
    using len2 two upt2 by simp
  have filt: "filter (\<lambda>k. 0 < k \<and> \<not> hb es 0 k) [0, 1] = [1]"
    using nhb by simp
  have "filter (\<lambda>k. 0 < k \<and> \<not> hb es 0 k) [0..<length es] = [1]"
    using upto filt by simp
  then show ?thesis by (simp add: notdep_indices_def)
qed

theorem prog_len2_reversal_length:
  assumes r0: "replay0 prog_len2_race initial_state [0, 1] = Some es"
  shows "reversal_seq es 0 2 = [1, 2] \<and> length (reversal_seq es 0 2) = 2"
proof -
  have nd: "notdep_indices es 0 = [1]" by (rule prog_len2_notdep[OF r0])
  have pid1: "ev_pid (es ! 1) = 1" using prog_len2_ops01[OF r0] by simp
  have seq: "reversal_seq es 0 2 = [1, 2]"
    using nd pid1 by (simp add: reversal_seq_def)
  show ?thesis using seq by simp
qed

theorem prog_len2_not_singleton:
  "\<not> singleton_races prog_len2_race"
proof
  assume sing: "singleton_races prog_len2_race"
  obtain es where r0: "replay0 prog_len2_race initial_state [0, 1] = Some es"
    using prog_len2_replay01 by blast
  have race: "next_race es 0 2 (WriteConst 0 2)"
    by (rule prog_len2_next_race[OF r0])
  have all: "\<forall>s w es i q a.
      replay0 prog_len2_race s w = Some es \<longrightarrow>
      next_race es i q a \<longrightarrow>
      length (reversal_seq es i q) = 1"
    using sing by (simp add: singleton_races_def)
  have imp1: "replay0 prog_len2_race initial_state [0, 1] = Some es \<longrightarrow>
      next_race es 0 2 (WriteConst 0 2) \<longrightarrow>
      length (reversal_seq es 0 2) = 1"
    using all by blast
  have imp2: "next_race es 0 2 (WriteConst 0 2) \<longrightarrow>
      length (reversal_seq es 0 2) = 1"
    by (rule mp[OF imp1 r0])
  have len1: "length (reversal_seq es 0 2) = 1"
    by (rule mp[OF imp2 race])
  have len2: "length (reversal_seq es 0 2) = 2"
    using prog_len2_reversal_length[OF r0] by simp
  have "1 = (2::nat)" using len1 len2 by simp
  then show False by simp
qed

lemma wt_insert_pair_child:
  assumes node: "W = WNode ch"
  shows "wt_child (wt_insert [p, q] W) p =
     wt_insert [q] (case ch p of None \<Rightarrow> wt_empty | Some t \<Rightarrow> t)"
  using node by simp

lemma wt_insert_pair_adds_tail:
  assumes node: "W = WNode ch"
  shows "q \<in> wt_roots (wt_child (wt_insert [p, q] W) p)"
proof -
  let ?child = "case ch p of None \<Rightarrow> wt_empty | Some t \<Rightarrow> t"
  have child_eq: "wt_child (wt_insert [p, q] W) p = wt_insert [q] ?child"
    by (rule wt_insert_pair_child[OF node])
  show ?thesis
  proof (cases ?child)
    case WLeaf
    have leaf: "wt_insert [q] ?child = WLeaf" using WLeaf by simp
    have roots: "wt_roots (wt_insert [q] ?child) = UNIV"
      using leaf by (simp add: wt_roots_def)
    have "q \<in> wt_roots (wt_insert [q] ?child)" using roots by simp
    then show ?thesis using child_eq by simp
  next
    case (WNode ch')
    have child_node: "?child = WNode ch'" using WNode by simp
    have seq: "[q] = q # []" by simp
    have "q \<in> wt_roots (wt_insert [q] ?child)"
      by (rule wt_roots_insert_head[OF seq child_node])
    then show ?thesis using child_eq by simp
  qed
qed

lemma wt_insert_pair_child_not_open:
  assumes node: "W = WNode ch"
    and empty_child: "ch p = None"
  shows "\<not> wt_open (wt_child (wt_insert [p, q] W) p)"
proof -
  have child_eq: "wt_child (wt_insert [p, q] W) p = wt_insert [q] wt_empty"
    using node empty_child by simp
  have ins: "wt_insert [q] wt_empty =
      WNode ((\<lambda>_. None)(q := Some (wt_insert [] wt_empty)))"
    by (simp add: wt_empty_def)
  have nil_leaf: "wt_insert [] wt_empty = WLeaf"
    by (simp add: wt_empty_def)
  have not_open: "\<not> wt_open (wt_insert [q] wt_empty)"
    using ins nil_leaf by (simp add: wt_empty_def)
  show ?thesis using child_eq not_open by simp
qed

lemma race_insert_pair_partial_child:
  assumes node: "W = WNode ch"
    and empty_child: "ch p = None"
    and seq: "reversal_seq es i r = [p, q]"
  shows "p \<in> wt_roots (wt_insert (reversal_seq es i r) W) \<and>
     \<not> wt_open (wt_child (wt_insert (reversal_seq es i r) W) p) \<and>
     q \<in> wt_roots (wt_child (wt_insert (reversal_seq es i r) W) p)"
proof -
  have root: "p \<in> wt_roots (wt_insert [p, q] W)"
    by (rule wt_roots_insert_head[of "[p, q]" p "[q]" W ch]) (simp_all add: node)
  have partial: "\<not> wt_open (wt_child (wt_insert [p, q] W) p)"
    by (rule wt_insert_pair_child_not_open[OF node empty_child])
  have tail: "q \<in> wt_roots (wt_child (wt_insert [p, q] W) p)"
    by (rule wt_insert_pair_adds_tail[OF node])
  have "p \<in> wt_roots (wt_insert (reversal_seq es i r) W)"
    using root seq by simp
  moreover have "\<not> wt_open (wt_child (wt_insert (reversal_seq es i r) W) p)"
    using partial seq by simp
  moreover have "q \<in> wt_roots (wt_child (wt_insert (reversal_seq es i r) W) p)"
    using tail seq by simp
  ultimately show ?thesis by simp
qed

lemma ready_open_child_covers:
  assumes openW: "wt_open W"
  shows "tree_covers P s' Sleep' (wake_ready P s' Sleep' (wt_child W p))"
proof -
  have open_child: "wt_open (wt_child W p)"
    by (rule wt_open_children[OF openW])
  show ?thesis by (rule wake_ready_open_tree_covers[OF open_child])
qed

lemma remaining_after_explore_insert:
  assumes cov: "tree_covers P s Sleep W"
  shows "remaining_source P s (insert p Sleep)
      (awake_roots P s Sleep W - {p})"
proof -
  have rem: "remaining_source P s Sleep (awake_roots P s Sleep W)"
    using cov by (simp add: tree_covers_def)
  show ?thesis by (rule remaining_after_explore[OF rem])
qed

end
