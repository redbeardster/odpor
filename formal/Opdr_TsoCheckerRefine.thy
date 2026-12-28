theory Opdr_TsoCheckerRefine
  imports Opdr_TsoCheckerCover
begin

text \<open>
  The TSO checker restores every enabled actor outside the sleep set,
  records races from vector clocks, explores a child, and undoes the step
  before the next sibling. Actors include flush actors. This theory writes
  that loop with the same restoration, clock races, and undo as
  \<open>src/main.rs\<close>, and proves that a well-clocked execution of the loop
  returns the same traces as \<open>tso_cover_search\<close>. Coverage of TSO
  Mazurkiewicz classes then transfers to the checker loop.
\<close>

definition tso_checker_ready ::
  "program \<Rightarrow> tso_state \<Rightarrow> tactor set \<Rightarrow> tso_wtree \<Rightarrow> tso_wtree"
where
  "tso_checker_ready = tso_cover_ready"

fun tso_checker_explore ::
  "nat \<Rightarrow> program \<Rightarrow> tso_state \<Rightarrow> tactor set \<Rightarrow> tso_wtree \<Rightarrow>
    tso_vc_event list \<Rightarrow> tso_clock_state \<Rightarrow>
    tactor list set \<times> (nat \<times> tactor list) list"
and tso_checker_loop ::
  "nat \<Rightarrow> nat \<Rightarrow> program \<Rightarrow> tso_state \<Rightarrow> tactor set \<Rightarrow> tso_wtree \<Rightarrow>
    tso_vc_event list \<Rightarrow> tso_clock_state \<Rightarrow> tactor set \<Rightarrow>
    tactor list set \<times> (nat \<times> tactor list) list"
where
  "tso_checker_explore 0 P s Sleep W es C =
     (if tso_terminal P s then ({[]}, []) else ({}, []))"
| "tso_checker_explore (Suc fuel) P s Sleep W es C =
     (if tso_terminal P s then ({[]}, [])
      else tso_checker_loop (tso_n_actors P) fuel P s Sleep
             (tso_checker_ready P s Sleep W) es C {})"
| "tso_checker_loop 0 fuel P s Sleep W es C Done = ({}, [])"
| "tso_checker_loop (Suc n) fuel P s Sleep W es C Done =
     (case tso_dpor_next P s Sleep W Done of
        None \<Rightarrow> ({}, [])
      | Some actor \<Rightarrow>
          (let found = tso_clock_race_items P es s actor;
               W1 = tso_insert_races_at (length es) found W;
               child = tso_extend_event P s actor es C;
               undo = tso_capture actor (tso_actor_op P actor s) s;
               s1 = tso_exec P actor s;
               rec = tso_checker_explore fuel P s1
                       (tso_sleep_update P s actor Sleep)
                       (tso_wt_child W1 actor)
                       (fst child) (snd child);
               s_back = tso_undo_op undo s1;
               W2 = tso_insert_races_at (length es) (snd rec) W1;
               rest = tso_checker_loop n fuel P s_back (insert actor Sleep) W2
                        es C (insert actor Done)
           in ((#) actor ` fst rec \<union> fst rest,
               found @ tso_ancestor_races (length es) (snd rec) @ snd rest)))"

definition tso_checker_search ::
  "nat \<Rightarrow> program \<Rightarrow> tso_state \<Rightarrow> tactor list set"
where
  "tso_checker_search fuel P s =
     fst (tso_checker_explore fuel P s {} tso_wt_empty [] tso_clock0)"

lemma tso_checker_ready_eq:
  "tso_checker_ready P s Sleep W = tso_cover_ready P s Sleep W"
  by (simp add: tso_checker_ready_def)

lemma tso_checker_explore_eq_cover:
  assumes rep: "tso_replay P s0 tso_clock0 0 path = Some (es, s, C)"
  shows "tso_checker_explore fuel P s Sleep W es C =
      tso_cover_explore fuel P s Sleep W es C"
  using rep
proof (induct fuel arbitrary: s0 path s Sleep W es C)
  case 0
  then show ?case by simp
next
  case fuel_suc: (Suc fuel)
  note rep = fuel_suc.prems
  note fuel_ih = fuel_suc.hyps
  show ?case
  proof (cases "tso_terminal P s")
    case True
    then show ?thesis by simp
  next
    case False
    have ready: "tso_checker_ready P s Sleep W = tso_cover_ready P s Sleep W"
      by (rule tso_checker_ready_eq)
    have loop: "\<And>n Sleep W Done.
        tso_checker_loop n fuel P s Sleep W es C Done =
        tso_cover_loop n fuel P s Sleep W es C Done"
    proof -
      fix n Sleep W Done
      show "tso_checker_loop n fuel P s Sleep W es C Done =
          tso_cover_loop n fuel P s Sleep W es C Done"
      proof (induct n arbitrary: Sleep W Done)
        case 0
        then show ?case by simp
      next
        case (Suc n)
        show ?case
        proof (cases "tso_dpor_next P s Sleep W Done")
          case None
          then show ?thesis by simp
        next
          case (Some actor)
          have en: "tso_enabled P actor s"
            using Some tso_dpor_next_some_root by blast
          have r0: "tso_replay0 P s0 path = Some es"
            by (rule tso_replay_imp_replay0[OF rep])
          have races: "tso_clock_race_items P es s actor =
              tso_race_items P es s actor"
            by (rule tso_clock_race_items_eq[OF r0])
          have child_rep:
            "tso_replay P s0 tso_clock0 0 (path @ [actor]) =
              Some (fst (tso_extend_event P s actor es C),
                    tso_exec P actor s,
                    snd (tso_extend_event P s actor es C))"
            by (rule tso_extend_event_replay[OF rep en])
          have child_eq:
            "tso_checker_explore fuel P (tso_exec P actor s)
                (tso_sleep_update P s actor Sleep)
                (tso_wt_child (tso_insert_races_at (length es)
                  (tso_race_items P es s actor) W) actor)
                (fst (tso_extend_event P s actor es C))
                (snd (tso_extend_event P s actor es C)) =
              tso_cover_explore fuel P (tso_exec P actor s)
                (tso_sleep_update P s actor Sleep)
                (tso_wt_child (tso_insert_races_at (length es)
                  (tso_race_items P es s actor) W) actor)
                (fst (tso_extend_event P s actor es C))
                (snd (tso_extend_event P s actor es C))"
            by (rule fuel_ih[OF child_rep])
          have step: "tso_step P actor s = Some (tso_exec P actor s)"
            by (rule tso_enabled_step_exec[OF en])
          have undo: "tso_undo_op (tso_capture actor (tso_actor_op P actor s) s)
              (tso_exec P actor s) = s"
            by (rule tso_undo_step[OF step])
          have rest_eq:
            "tso_checker_loop n fuel P s (insert actor Sleep)
                (tso_insert_races_at (length es)
                  (snd (tso_cover_explore fuel P (tso_exec P actor s)
                    (tso_sleep_update P s actor Sleep)
                    (tso_wt_child (tso_insert_races_at (length es)
                      (tso_race_items P es s actor) W) actor)
                    (fst (tso_extend_event P s actor es C))
                    (snd (tso_extend_event P s actor es C))))
                  (tso_insert_races_at (length es)
                    (tso_race_items P es s actor) W))
                es C (insert actor Done) =
              tso_cover_loop n fuel P s (insert actor Sleep)
                (tso_insert_races_at (length es)
                  (snd (tso_cover_explore fuel P (tso_exec P actor s)
                    (tso_sleep_update P s actor Sleep)
                    (tso_wt_child (tso_insert_races_at (length es)
                      (tso_race_items P es s actor) W) actor)
                    (fst (tso_extend_event P s actor es C))
                    (snd (tso_extend_event P s actor es C))))
                  (tso_insert_races_at (length es)
                    (tso_race_items P es s actor) W))
                es C (insert actor Done)"
            by (rule Suc.hyps)
          show ?thesis
            using Some races child_eq undo rest_eq
            by (simp add: tso_checker_ready_def)
        qed
      qed
    qed
    have "tso_checker_explore (Suc fuel) P s Sleep W es C =
        tso_checker_loop (tso_n_actors P) fuel P s Sleep
          (tso_checker_ready P s Sleep W) es C {}"
      using False by simp
    also have "\<dots> = tso_checker_loop (tso_n_actors P) fuel P s Sleep
        (tso_cover_ready P s Sleep W) es C {}"
      using ready by simp
    also have "\<dots> = tso_cover_loop (tso_n_actors P) fuel P s Sleep
        (tso_cover_ready P s Sleep W) es C {}"
      by (rule loop)
    also have "\<dots> = tso_cover_explore (Suc fuel) P s Sleep W es C"
      using False by simp
    finally show ?thesis .
  qed
qed

lemma tso_checker_search_eq_cover:
  "tso_checker_search fuel P s = tso_cover_search fuel P s"
proof -
  have rep: "tso_replay P s tso_clock0 0 [] = Some ([], s, tso_clock0)"
    by (rule tso_replay_clock0_nil)
  have "tso_checker_explore fuel P s {} tso_wt_empty [] tso_clock0 =
      tso_cover_explore fuel P s {} tso_wt_empty [] tso_clock0"
    by (rule tso_checker_explore_eq_cover[OF rep])
  then show ?thesis by (simp add: tso_checker_search_def tso_cover_search_def)
qed

theorem tso_checker_search_covers:
  assumes fuel: "length w \<le> fuel"
    and max: "tso_maximal_run P s w"
  shows "\<exists>w'. w' \<in> tso_checker_search fuel P s \<and> tso_trace_equiv P s w w'"
proof -
  have "tso_checker_search fuel P s = tso_cover_search fuel P s"
    by (rule tso_checker_search_eq_cover)
  then show ?thesis using tso_cover_search_covers[OF fuel max] by simp
qed

theorem tso_checker_search_same_outcome:
  assumes fuel: "length w \<le> fuel"
    and max: "tso_maximal_run P s w"
    and run: "tso_run P s w = Some sf"
  shows "\<exists>w' sf'. w' \<in> tso_checker_search fuel P s \<and>
      tso_run P s w' = Some sf' \<and>
      tmem_of sf' = tmem_of sf \<and> treg_of sf' = treg_of sf"
proof -
  obtain w' where mem: "w' \<in> tso_checker_search fuel P s"
    and eqv: "tso_trace_equiv P s w w'"
    using tso_checker_search_covers[OF fuel max] by blast
  have run': "tso_run P s w' = Some sf"
    by (rule tso_trace_equiv_same_outcome[OF eqv run])
  show ?thesis using mem run' by blast
qed

end
