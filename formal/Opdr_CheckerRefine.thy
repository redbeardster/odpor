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

text \<open>
  Обзор файла. Проверщик последовательной согласованности восстанавливает
  все разрешённые процессы вне множества сна, находит гонки по векторным
  часам, исследует ребёнка и откатывает шаг перед следующим братом.
  Здесь этот цикл записан с тем же восстановлением, часовыми гонками и
  откатом, что и в \<open>src/main.rs\<close>. Сначала часовые гонки
  \<open>checker_race_items\<close> отождествляются с абстрактными \<open>race_items\<close>
  при корректном воспроизведении трассы. Затем цикл \<open>checker_explore\<close>
  доказывается равным \<open>cover_explore\<close>, а покрытие классов Мазуркевича
  переносится на \<open>checker_search\<close>.
\<close>

text \<open>
  Если полное воспроизведение трассы с часами успешно, то и
  воспроизведение без сохранения состояния \<open>replay0\<close> даёт тот же список
  событий. Лемма нужна, чтобы применять равенства часовых и абстрактных
  гонок, доказанные для \<open>replay0\<close>.
\<close>
lemma replay_imp_replay0:
  assumes "replay P s clock0 0 w = Some (es, s', C')"
  shows "replay0 P s w = Some es"
  using assms by (simp add: replay0_def)

text \<open>
  Список гонок, которые проверщик находит по векторным часам: для каждого
  индекса, где часовая проверка \<open>clock_next_race\<close> видит гонку процесса
  \<open>q\<close> с операцией \<open>a\<close>, записывается пара из индекса и часовой
  последовательности обращения. Это соответствует поиску гонок в
  \<open>src/main.rs\<close>.
\<close>
definition checker_race_items ::
  "vc_event list \<Rightarrow> pid \<Rightarrow> op \<Rightarrow> (nat \<times> pid list) list"
where
  "checker_race_items es q a =
     map (\<lambda>i. (i, clock_reversal_seq es i q))
       (filter (\<lambda>i. clock_next_race es i q a) [0..<length es])"

text \<open>
  При успешном воспроизведении трассы часовой список гонок совпадает с
  абстрактным \<open>race_items\<close>. Совпадают и предикаты следующей гонки, и
  последовательности обращения. Поэтому цикл проверщика вставляет те же
  обращения, что и абстрактный поиск \<open>cover_explore\<close>.
\<close>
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

text \<open>
  Подготовка дерева в цикле проверщика совпадает с \<open>cover_ready\<close>: из дерева
  удаляются спящие корни, затем сеются все разрешённые процессы вне сна.
  Определение нужно, чтобы цикл проверщика явно ссылался на ту же операцию
  восстановления, что и абстрактный покрывающий поиск.
\<close>
definition checker_ready :: "program \<Rightarrow> state \<Rightarrow> pid set \<Rightarrow> wtree \<Rightarrow> wtree" where
  "checker_ready = cover_ready"

text \<open>
  Цикл проверщика с топливом. Функция \<open>checker_explore\<close> устроена как
  \<open>cover_explore\<close>, но гонки берутся из \<open>checker_race_items\<close>, а перед
  переходом к следующему брату шаг откатывается: сначала
  \<open>capture_undo\<close> запоминает сведения для отката, затем \<open>undo_op\<close>
  восстанавливает состояние. Так цикл повторяет \<open>src/main.rs\<close>, где
  состояние мутабельно и после рекурсии его нужно вернуть.
  Результат — пара из множества трасс и списка найденных гонок.
\<close>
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

text \<open>
  Поиск проверщика из начального состояния: первая компонента
  \<open>checker_explore\<close> с пустым сном, пустым деревом, пустым списком
  событий и нулевыми часами. Это множество трасс, которое возвращает
  формальная модель цикла из \<open>src/main.rs\<close>.
\<close>
definition checker_search :: "nat \<Rightarrow> program \<Rightarrow> state \<Rightarrow> pid list set" where
  "checker_search fuel P s =
     fst (checker_explore fuel P s {} wt_empty [] clock0)"

text \<open>
  Подготовка дерева проверщика равна подготовке покрывающего поиска.
  Равенство нужно, чтобы сравнивать циклы на одном и том же готовом
  дереве.
\<close>
lemma checker_ready_eq: "checker_ready P s Sleep W = cover_ready P s Sleep W"
  by (simp add: checker_ready_def)

text \<open>
  Если текущие события и часы получены корректным воспроизведением
  пути, то \<open>checker_explore\<close> возвращает ту же пару, что и
  \<open>cover_explore\<close>. Доказательство идёт по топливу и по счётчику цикла:
  часовые гонки совпадают с абстрактными, откат возвращает исходное
  состояние, а рекурсивный вызов снова корректен после расширения пути.
  Отсюда покрытие переносится на цикл проверщика.
\<close>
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

text \<open>
  Поиск проверщика возвращает то же множество трасс, что и \<open>cover_search\<close>.
  Начальное воспроизведение пустого пути корректно, поэтому применимо
  равенство исследователей.
\<close>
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

text \<open>
  Поиск проверщика покрывает каждый класс Мазуркевича, чей максимальный
  прогон укладывается в топливо. Покрытие следует из покрытия
  \<open>cover_search\<close> и равенства двух поисков.
\<close>
theorem checker_search_covers:
  assumes fuel: "length w \<le> fuel"
    and max: "maximal_run P s w"
  shows "\<exists>w'. w' \<in> checker_search fuel P s \<and> trace_equiv P s w w'"
proof -
  have "checker_search fuel P s = cover_search fuel P s"
    by (rule checker_search_eq_cover)
  then show ?thesis using cover_search_covers[OF fuel max] by simp
qed

text \<open>
  Для максимального прогона, укладывающегося в топливо, поиск проверщика
  находит эквивалентную трассу с тем же итоговым состоянием по памяти
  и регистрам. Эквивалентные трассы имеют одинаковый исход, поэтому
  найденный представитель класса достаточен для проверки наблюдаемого
  результата.
\<close>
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
