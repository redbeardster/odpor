theory Opdr_CheckerRefine
  imports Opdr_CheckerCover
begin

text \<open>
  The sequential-consistency checker restores every enabled process outside
  the sleep set, records races from vector clocks, explores a child, and
  undoes the step before the next sibling. This theory writes that loop
  with the same restoration, clock races, and undo as \<open>src/main.rs\<close>, and
  proves that a well-clocked execution of the loop returns the same traces
  as \<open>cover_search\<close>. Coverage of Mazurkiewicz classes then transfers to
  the checker loop.
\<close>

lemma replay_imp_replay0:
  assumes "replay P s clock0 0 w = Some (es, s', C')"
  shows "replay0 P s w = Some es"
  using assms by (simp add: replay0_def)

definition checker_race_items ::
  "vc_event list \<Rightarrow> pid \<Rightarrow> op \<Rightarrow> (nat \<times> pid list) list"
where
  "checker_race_items es q a =
     map (\<lambda>i. (i, clock_reversal_seq es i q))
       (filter (\<lambda>i. clock_next_race es i q a) [0..<length es])"

lemma checker_race_items_eq:
  assumes rep: "replay P s clock0 0 w = Some (es, s', C')"
  shows "checker_race_items es q a = race_items es q a"
proof -
  have r0: "replay0 P s w = Some es" by (rule replay_imp_replay0[OF rep])
  have races: "filter (\<lambda>i. clock_next_race es i q a) [0..<length es] =
      filter (\<lambda>i. next_race es i q a) [0..<length es]"
    by (rule filter_cong) (auto simp: next_race_iff_clock_next_race[OF r0])
  have seqs: "\<And>i. i \<in> set [0..<length es] \<Longrightarrow>
      clock_reversal_seq es i q = reversal_seq es i q"
  proof -
    fix i assume "i \<in> set [0..<length es]"
    then have "i < length es" by simp
    then show "clock_reversal_seq es i q = reversal_seq es i q"
      by (rule clock_reversal_seq_eq[OF r0])
  qed
  show ?thesis
    unfolding checker_race_items_def race_items_def races
    by (rule map_cong) (auto simp: seqs)
qed

definition checker_ready :: "program \<Rightarrow> state \<Rightarrow> pid set \<Rightarrow> wtree \<Rightarrow> wtree" where
  "checker_ready = cover_ready"

fun checker_explore ::
  "nat \<Rightarrow> program \<Rightarrow> state \<Rightarrow> pid set \<Rightarrow> wtree \<Rightarrow> vc_event list \<Rightarrow> clock_state \<Rightarrow>
    pid list set \<times> (nat \<times> pid list) list"
and checker_loop ::
  "nat \<Rightarrow> nat \<Rightarrow> program \<Rightarrow> state \<Rightarrow> pid set \<Rightarrow> wtree \<Rightarrow> vc_event list \<Rightarrow>
    clock_state \<Rightarrow> pid set \<Rightarrow> pid list set \<times> (nat \<times> pid list) list"
where
  "checker_explore 0 P s Sleep W es C =
     (if terminal P s then ({[]}, []) else ({}, []))"
| "checker_explore (Suc fuel) P s Sleep W es C =
     (if terminal P s then ({[]}, [])
      else checker_loop (n_procs P) fuel P s Sleep (checker_ready P s Sleep W) es C {})"
| "checker_loop 0 fuel P s Sleep W es C Done = ({}, [])"
| "checker_loop (Suc n) fuel P s Sleep W es C Done =
     (case dpor_next P s Sleep W Done of
        None \<Rightarrow> ({}, [])
      | Some p \<Rightarrow>
          (let a = the (next_op P p s);
               found = checker_race_items es p a;
               W1 = insert_races_at (length es) found W;
               child = extend_event p a es C;
               undo = capture_undo p a s;
               s1 = exec_op p a s;
               rec = checker_explore fuel P s1
                       (sleep_update P s a Sleep)
                       (wt_child W1 p)
                       (fst child) (snd child);
               s_back = undo_op undo s1;
               W2 = insert_races_at (length es) (snd rec) W1;
               rest = checker_loop n fuel P s_back (insert p Sleep) W2 es C (insert p Done)
           in ((#) p ` fst rec \<union> fst rest,
               found @ ancestor_races (length es) (snd rec) @ snd rest)))"

definition checker_search :: "nat \<Rightarrow> program \<Rightarrow> state \<Rightarrow> pid list set" where
  "checker_search fuel P s =
     fst (checker_explore fuel P s {} wt_empty [] clock0)"

lemma checker_ready_eq: "checker_ready P s Sleep W = cover_ready P s Sleep W"
  by (simp add: checker_ready_def)

lemma checker_explore_eq_cover:
  assumes rep: "replay P s0 clock0 0 path = Some (es, s, C)"
  shows "checker_explore fuel P s Sleep W es C = cover_explore fuel P s Sleep W es C"
  using rep
proof (induct fuel arbitrary: s0 path s Sleep W es C)
  case 0
  then show ?case by simp
next
  case fuel_suc: (Suc fuel)
  note rep = fuel_suc.prems
  note fuel_ih = fuel_suc.hyps
  show ?case
  proof (cases "terminal P s")
    case True
    then show ?thesis by simp
  next
    case False
    have ready: "checker_ready P s Sleep W = cover_ready P s Sleep W"
      by (rule checker_ready_eq)
    have loop: "\<And>n Sleep W Done.
        checker_loop n fuel P s Sleep W es C Done =
        cover_loop n fuel P s Sleep W es C Done"
    proof -
      fix n Sleep W Done
      show "checker_loop n fuel P s Sleep W es C Done =
          cover_loop n fuel P s Sleep W es C Done"
      proof (induct n arbitrary: Sleep W Done)
        case 0
        then show ?case by simp
      next
        case (Suc n)
        show ?case
        proof (cases "dpor_next P s Sleep W Done")
          case None
          then show ?thesis by simp
        next
          case (Some p)
          have en: "enabled P p s"
            using Some dpor_next_some_root by blast
          obtain a where nxt: "next_op P p s = Some a"
            using en by (auto simp: enabled_def split: option.splits)
          have races: "checker_race_items es p a = race_items es p a"
            by (rule checker_race_items_eq[OF rep])
          have child_rep:
            "replay P s0 clock0 0 (path @ [p]) =
              Some (fst (extend_event p a es C), exec_op p a s, snd (extend_event p a es C))"
            by (rule extend_event_replay[OF rep en nxt])
          have child_eq:
            "checker_explore fuel P (exec_op p a s)
                (sleep_update P s a Sleep)
                (wt_child (insert_races_at (length es) (race_items es p a) W) p)
                (fst (extend_event p a es C))
                (snd (extend_event p a es C)) =
              cover_explore fuel P (exec_op p a s)
                (sleep_update P s a Sleep)
                (wt_child (insert_races_at (length es) (race_items es p a) W) p)
                (fst (extend_event p a es C))
                (snd (extend_event p a es C))"
            by (rule fuel_ih[OF child_rep])
          have undo: "undo_op (capture_undo p a s) (exec_op p a s) = s"
            by (rule undo_exec_op)
          have rest_eq:
            "checker_loop n fuel P s (insert p Sleep)
                (insert_races_at (length es)
                  (snd (cover_explore fuel P (exec_op p a s)
                    (sleep_update P s a Sleep)
                    (wt_child (insert_races_at (length es) (race_items es p a) W) p)
                    (fst (extend_event p a es C))
                    (snd (extend_event p a es C))))
                  (insert_races_at (length es) (race_items es p a) W))
                es C (insert p Done) =
              cover_loop n fuel P s (insert p Sleep)
                (insert_races_at (length es)
                  (snd (cover_explore fuel P (exec_op p a s)
                    (sleep_update P s a Sleep)
                    (wt_child (insert_races_at (length es) (race_items es p a) W) p)
                    (fst (extend_event p a es C))
                    (snd (extend_event p a es C))))
                  (insert_races_at (length es) (race_items es p a) W))
                es C (insert p Done)"
            by (rule Suc.hyps)
          show ?thesis
            using Some nxt races child_eq undo rest_eq by (simp add: checker_ready_def)
        qed
      qed
    qed
    have "checker_explore (Suc fuel) P s Sleep W es C =
        checker_loop (n_procs P) fuel P s Sleep (checker_ready P s Sleep W) es C {}"
      using False by simp
    also have "\<dots> = checker_loop (n_procs P) fuel P s Sleep (cover_ready P s Sleep W) es C {}"
      using ready by simp
    also have "\<dots> = cover_loop (n_procs P) fuel P s Sleep (cover_ready P s Sleep W) es C {}"
      by (rule loop)
    also have "\<dots> = cover_explore (Suc fuel) P s Sleep W es C"
      using False by simp
    finally show ?thesis .
  qed
qed

lemma checker_search_eq_cover:
  "checker_search fuel P s = cover_search fuel P s"
proof -
  have rep: "replay P s clock0 0 [] = Some ([], s, clock0)"
    by (rule replay_clock0_nil)
  have "checker_explore fuel P s {} wt_empty [] clock0 =
      cover_explore fuel P s {} wt_empty [] clock0"
    by (rule checker_explore_eq_cover[OF rep])
  then show ?thesis by (simp add: checker_search_def cover_search_def)
qed

theorem checker_search_covers:
  assumes fuel: "length w \<le> fuel"
    and max: "maximal_run P s w"
  shows "\<exists>w'. w' \<in> checker_search fuel P s \<and> trace_equiv P s w w'"
proof -
  have "checker_search fuel P s = cover_search fuel P s"
    by (rule checker_search_eq_cover)
  then show ?thesis using cover_search_covers[OF fuel max] by simp
qed

theorem checker_search_same_outcome:
  assumes fuel: "length w \<le> fuel"
    and max: "maximal_run P s w"
    and run: "run P s w = Some sf"
  shows "\<exists>w' sf'. w' \<in> checker_search fuel P s \<and>
      run P s w' = Some sf' \<and>
      mem_of sf' = mem_of sf \<and> reg_of sf' = reg_of sf"
proof -
  obtain w' where mem: "w' \<in> checker_search fuel P s" and eqv: "trace_equiv P s w w'"
    using checker_search_covers[OF fuel max] by blast
  have run': "run P s w' = Some sf"
    by (rule trace_equiv_same_outcome[OF eqv run])
  show ?thesis using mem run' by blast
qed

end
