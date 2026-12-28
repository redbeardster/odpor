theory Opdr_TsoSearch
  imports Opdr_TsoSleep Opdr_Dpor
begin

text \<open>
  Depth-first search with sleep sets for TSO programs.
  Actors are processes followed by flush actors, matching the checker.
  Fuel is bounded by twice the remaining instructions plus the current
  buffer size: a process step consumes one instruction, a write also
  grows a buffer, and a flush shrinks a buffer.
\<close>

text \<open>
  Файл задаёт поиск в глубину со sleep-множествами для программ TSO.
  Сначала фиксируется порядок акторов: процессы, затем акторы сброса,
  как в проверщике. Затем вводится мера состояния: удвоенное число
  оставшихся инструкций плюс суммарный размер буферов. Для программ
  без переходов каждый шаг уменьшает меру, поэтому длина прогона
  ограничена. После этого определяются взаимные функции
  \<open>tso_sleep_explore\<close> и \<open>tso_sleep_from\<close> и доказывается, что найденные
  трассы исполнимы и максимальны, а множество найденных трасс
  монотонно по топливу.
\<close>

section \<open>Порядок акторов\<close>

text \<open>
  Список всех акторов программы: сначала процессы \<open>AProc 0\<close>, \ldots,
  \<open>AProc (n_procs P - 1)\<close>, затем акторы сброса в том же порядке.
  Этот порядок совпадает с порядком обхода проверщика и задаёт ранги.
\<close>

definition tso_actor_order :: "program \<Rightarrow> tactor list" where
  "tso_actor_order P = map AProc [0..<n_procs P] @ map AFlush [0..<n_procs P]"

text \<open>
  Хвост порядка акторов, начиная с позиции \<open>k\<close>. Определение нужно,
  чтобы описывать обход, который уже прошёл первые \<open>k\<close> акторов.
\<close>

definition tso_actors_from :: "program \<Rightarrow> nat \<Rightarrow> tactor list" where
  "tso_actors_from P k = drop k (tso_actor_order P)"

text \<open>
  Длина порядка акторов равна \<open>tso_n_actors P\<close>, то есть удвоенному
  числу процессов. Лемма связывает список обхода с числом акторов.
\<close>

lemma tso_actor_order_length:
  "length (tso_actor_order P) = tso_n_actors P"
  by (simp add: tso_actor_order_def tso_n_actors_def)

text \<open>
  Элемент порядка с индексом \<open>k\<close> совпадает с актором ранга \<open>k\<close>.
  Лемма позволяет переходить от позиции в списке к рангу актора.
\<close>

lemma tso_actor_order_nth:
  assumes "k < tso_n_actors P"
  shows "tso_actor_order P ! k = tso_actor_of_rank P k"
proof (cases "k < n_procs P")
  case True
  then show ?thesis
    by (simp add: tso_actor_order_def tso_actor_of_rank_def nth_append)
next
  case False
  have "k - n_procs P < n_procs P"
    using assms False by (simp add: tso_n_actors_def)
  then show ?thesis
    using False by (simp add: tso_actor_order_def tso_actor_of_rank_def nth_append)
qed

text \<open>
  Хвост с нулевой позиции совпадает со всем порядком акторов. Это
  начальный случай обхода полного списка.
\<close>

lemma tso_actors_from_zero:
  "tso_actors_from P 0 = tso_actor_order P"
  by (simp add: tso_actors_from_def)

text \<open>
  Если \<open>k\<close> меньше числа акторов, хвост с позиции \<open>k\<close> начинается с
  актора ранга \<open>k\<close> и продолжается хвостом с позиции \<open>Suc k\<close>. Лемма
  раскладывает список обхода на голову и остаток.
\<close>

lemma tso_actors_from_Suc:
  assumes "k < tso_n_actors P"
  shows "tso_actors_from P k = tso_actor_of_rank P k # tso_actors_from P (Suc k)"
proof -
  have len: "k < length (tso_actor_order P)"
    using assms by (simp add: tso_actor_order_length)
  have drop_ne: "drop k (tso_actor_order P) \<noteq> []" using len by simp
  have "drop k (tso_actor_order P) =
      hd (drop k (tso_actor_order P)) # tl (drop k (tso_actor_order P))"
    using drop_ne by simp
  also have "hd (drop k (tso_actor_order P)) = tso_actor_order P ! k"
    by (rule hd_drop_conv_nth[OF len])
  also have "tl (drop k (tso_actor_order P)) = drop (Suc k) (tso_actor_order P)"
    by (metis drop_Suc drop_tl)
  finally have "drop k (tso_actor_order P) =
      tso_actor_order P ! k # drop (Suc k) (tso_actor_order P)" .
  then show ?thesis
    using assms by (simp add: tso_actors_from_def tso_actor_order_nth)
qed

text \<open>
  Хвост, начинающийся сразу после последнего актора, пуст. Лемма
  завершает разбор списка обхода.
\<close>

lemma tso_actors_from_all:
  "k = tso_n_actors P \<Longrightarrow> tso_actors_from P k = []"
  by (simp add: tso_actors_from_def tso_actor_order_length)

text \<open>
  Разрешённый актор имеет ранг меньше числа акторов программы.
  Лемма гарантирует, что разрешённый актор встречается в порядке
  обхода.
\<close>

lemma tso_enabled_imp_rank_bound:
  assumes "tso_enabled P actor s"
  shows "tso_actor_rank P actor < tso_n_actors P"
proof -
  have "tso_actor_pid actor < n_procs P"
  proof (cases actor)
    case (AProc p)
    obtain a where "tso_next_op P p s = Some a"
      using assms AProc by (auto simp: tso_enabled_def split: option.splits)
    then show ?thesis using AProc by (simp add: tso_next_op_some_iff)
  next
    case (AFlush p)
    then show ?thesis using assms by (auto simp: flush_enabled_iff)
  qed
  then show ?thesis by (rule tso_actor_rank_bound)
qed

section \<open>Мера для программ без переходов\<close>

text \<open>
  Суммарное число ещё не выполненных инструкций всех процессов:
  длина кода минус текущий программный счётчик. Величина входит в
  меру, которая ограничивает длину прогона без переходов.
\<close>

definition tso_rem_instr :: "program \<Rightarrow> tso_state \<Rightarrow> nat" where
  "tso_rem_instr P s = (\<Sum>p < n_procs P. length (code P p) - tpc_of s p)"

text \<open>
  Суммарная длина буферов записи всех процессов. Сброс уменьшает эту
  величину, а запись может её увеличить.
\<close>

definition tso_buf_measure :: "program \<Rightarrow> tso_state \<Rightarrow> nat" where
  "tso_buf_measure P s = (\<Sum>p < n_procs P. length (tbuf_of s p))"

text \<open>
  Мера состояния: удвоенное число оставшихся инструкций плюс размер
  буферов. Коэффициент 2 нужен потому, что запись тратит инструкцию и
  может увеличить буфер на единицу.
\<close>

definition tso_measure :: "program \<Rightarrow> tso_state \<Rightarrow> nat" where
  "tso_measure P s = 2 * tso_rem_instr P s + tso_buf_measure P s"

text \<open>
  Если у процесса есть следующая операция, она принадлежит коду этого
  процесса. Лемма нужна, чтобы из отсутствия переходов в программе
  заключить, что текущая операция не является переходом.
\<close>

lemma tso_next_in_code:
  assumes "tso_next_op P p s = Some a"
  shows "a \<in> set (code P p)"
  using assms by (auto simp: tso_next_op_some_iff)

text \<open>
  В программе без переходов выполнение операции процесса увеличивает
  его программный счётчик ровно на единицу. Лемма используется при
  доказательстве убывания меры.
\<close>

lemma tso_jump_free_exec_pc:
  assumes jf: "jump_free P" and nop: "tso_next_op P p s = Some a"
  shows "tpc_of (tso_exec_op p a s) p = Suc (tpc_of s p)"
proof -
  have "a \<in> set (code P p)" by (rule tso_next_in_code[OF nop])
  then have "\<forall>r t. a \<noteq> JumpIfZero r t" using jf by (auto simp: jump_free_def)
  then show ?thesis by (cases a) auto
qed

text \<open>
  Если программные счётчики не превосходят длин кода, то после шага
  без переходов это ограничение сохраняется. Инвариант нужен, чтобы
  мера оставалась корректной вдоль прогона.
\<close>

lemma tso_jump_free_step_pc_bound:
  assumes jf: "jump_free P"
    and step: "tso_step P actor s = Some s'"
    and pc: "\<forall>q < n_procs P. tpc_of s q \<le> length (code P q)"
  shows "\<forall>q < n_procs P. tpc_of s' q \<le> length (code P q)"
proof (cases actor)
  case (AProc p)
  obtain a where nop: "tso_next_op P p s = Some a" and s': "s' = tso_exec_op p a s"
    and "p < n_procs P" and "tpc_of s p < length (code P p)"
    using step AProc by (auto simp: tso_step_proc_some_iff tso_next_op_some_iff)
  have pc_p: "tpc_of s' p = Suc (tpc_of s p)"
    using jf nop s' by (simp add: tso_jump_free_exec_pc)
  have "tpc_of s' p \<le> length (code P p)"
    using pc_p \<open>tpc_of s p < length (code P p)\<close> by simp
  moreover have "\<forall>q. q \<noteq> p \<longrightarrow> tpc_of s' q = tpc_of s q"
    using s' by (simp add: tso_exec_frame_pc)
  ultimately show ?thesis using pc \<open>p < n_procs P\<close> by auto
next
  case (AFlush p)
  have "s' = tso_flush p s" using step AFlush by (auto simp: tso_step_flush_some_iff)
  then show ?thesis using pc by simp
qed

text \<open>
  Длина буфера одного процесса не превосходит суммарной меры буферов.
  Лемма нужна при переписывании меры после изменения одного буфера.
\<close>

lemma tso_buf_length_le:
  assumes p: "p < n_procs P"
  shows "length (tbuf_of s p) \<le> tso_buf_measure P s"
proof -
  have "tso_buf_measure P s =
      length (tbuf_of s p) + (\<Sum>q \<in> {..<n_procs P} - {p}. length (tbuf_of s q))"
    using p by (simp add: tso_buf_measure_def sum.remove)
  then show ?thesis by simp
qed

text \<open>
  Если шаг меняет буфер только процесса \<open>p\<close>, новая мера буферов равна
  старой минус прежняя длина буфера \<open>p\<close> плюс новая длина. Лемма
  сводит изменение суммы к изменению одного слагаемого.
\<close>

lemma tso_buf_measure_other:
  assumes "\<forall>q < n_procs P. q \<noteq> p \<longrightarrow> tbuf_of s' q = tbuf_of s q"
    and "p < n_procs P"
  shows "tso_buf_measure P s' =
     tso_buf_measure P s - length (tbuf_of s p) + length (tbuf_of s' p)"
proof -
  have split: "tso_buf_measure P s =
      length (tbuf_of s p) + (\<Sum>q \<in> {..<n_procs P} - {p}. length (tbuf_of s q))"
    using assms(2) by (simp add: tso_buf_measure_def sum.remove)
  have split': "tso_buf_measure P s' =
      length (tbuf_of s' p) + (\<Sum>q \<in> {..<n_procs P} - {p}. length (tbuf_of s' q))"
    using assms(2) by (simp add: tso_buf_measure_def sum.remove)
  have same: "(\<Sum>q \<in> {..<n_procs P} - {p}. length (tbuf_of s' q)) =
      (\<Sum>q \<in> {..<n_procs P} - {p}. length (tbuf_of s q))"
    using assms(1) by (intro sum.cong) auto
  show ?thesis using split split' same by simp
qed

text \<open>
  В программе без переходов любой шаг строго уменьшает меру.
  Процессный шаг уменьшает число оставшихся инструкций; даже если
  запись увеличивает буфер, удвоенное уменьшение инструкций
  перекрывает этот рост. Сброс не меняет инструкции и уменьшает
  буфер.
\<close>

lemma tso_measure_step:
  assumes jf: "jump_free P"
    and step: "tso_step P actor s = Some s'"
    and pc: "\<forall>q < n_procs P. tpc_of s q \<le> length (code P q)"
  shows "tso_measure P s' < tso_measure P s"
proof (cases actor)
  case (AProc p)
  obtain a where nop: "tso_next_op P p s = Some a" and s': "s' = tso_exec_op p a s"
    and p: "p < n_procs P" and pc_p: "tpc_of s p < length (code P p)"
    using step AProc by (auto simp: tso_step_proc_some_iff tso_next_op_some_iff)
  have pc_p': "tpc_of s' p = Suc (tpc_of s p)"
    using jf nop s' by (simp add: tso_jump_free_exec_pc)
  have other_pc: "\<forall>q. q \<noteq> p \<longrightarrow> tpc_of s' q = tpc_of s q"
    using s' by (simp add: tso_exec_frame_pc)
  have rem': "tso_rem_instr P s' < tso_rem_instr P s"
  proof -
    have "(\<Sum>q < n_procs P. length (code P q) - tpc_of s' q) <
          (\<Sum>q < n_procs P. length (code P q) - tpc_of s q)"
    proof (rule sum_strict_mono_ex1)
      show "finite {..<n_procs P}" by simp
      show "\<forall>q\<in>{..<n_procs P}. length (code P q) - tpc_of s' q \<le> length (code P q) - tpc_of s q"
      proof
        fix q assume "q \<in> {..<n_procs P}"
        show "length (code P q) - tpc_of s' q \<le> length (code P q) - tpc_of s q"
        proof (cases "q = p")
          case True
          then show ?thesis using pc_p' by simp
        next
          case False
          then show ?thesis using other_pc by simp
        qed
      qed
      show "\<exists>q\<in>{..<n_procs P}. length (code P q) - tpc_of s' q < length (code P q) - tpc_of s q"
      proof -
        have "length (code P p) - tpc_of s' p < length (code P p) - tpc_of s p"
          using pc_p pc_p' by simp
        then show ?thesis using p by blast
      qed
    qed
    then show ?thesis by (simp add: tso_rem_instr_def)
  qed
  have buf_other: "\<forall>q < n_procs P. q \<noteq> p \<longrightarrow> tbuf_of s' q = tbuf_of s q"
    using s' by (simp add: tso_exec_frame_buf)
  have buf_self: "length (tbuf_of s' p) = length (tbuf_of s p) \<or>
      length (tbuf_of s' p) = Suc (length (tbuf_of s p))"
    using s' by (cases a) (auto simp: tso_exec_buf_self split: if_splits)
  have buf_eq: "tso_buf_measure P s' =
      tso_buf_measure P s - length (tbuf_of s p) + length (tbuf_of s' p)"
    by (rule tso_buf_measure_other[OF buf_other p])
  show ?thesis
  proof (cases "length (tbuf_of s' p) = length (tbuf_of s p)")
    case True
    have le: "length (tbuf_of s p) \<le> tso_buf_measure P s"
      by (rule tso_buf_length_le[OF p])
    have "tso_buf_measure P s' = tso_buf_measure P s"
      using buf_eq True le by simp
    then show ?thesis using rem' by (simp add: tso_measure_def)
  next
    case False
    then have Suc: "length (tbuf_of s' p) = Suc (length (tbuf_of s p))"
      using buf_self by simp
    have le: "length (tbuf_of s p) \<le> tso_buf_measure P s"
      by (rule tso_buf_length_le[OF p])
    have "tso_buf_measure P s' = Suc (tso_buf_measure P s)"
      using buf_eq Suc le by simp
    moreover have "Suc (tso_rem_instr P s') \<le> tso_rem_instr P s"
      using rem' by simp
    ultimately show ?thesis by (simp add: tso_measure_def)
  qed
next
  case (AFlush p)
  have p: "p < n_procs P" and buf: "tbuf_of s p \<noteq> []" and s': "s' = tso_flush p s"
    using step AFlush by (auto simp: tso_step_flush_some_iff)
  have rem: "tso_rem_instr P s' = tso_rem_instr P s"
    using s' by (simp add: tso_rem_instr_def)
  obtain x v bs where shape: "tbuf_of s p = (x, v) # bs"
    using buf by (cases "tbuf_of s p") auto
  have buf_p: "tbuf_of s' p = bs" using s' shape by (simp add: tso_flush_def)
  have buf_other: "\<forall>q < n_procs P. q \<noteq> p \<longrightarrow> tbuf_of s' q = tbuf_of s q"
    using s' by (simp add: tso_flush_other_buf)
  have buf_eq: "tso_buf_measure P s' =
      tso_buf_measure P s - length (tbuf_of s p) + length (tbuf_of s' p)"
    by (rule tso_buf_measure_other[OF buf_other p])
  have le: "length (tbuf_of s p) \<le> tso_buf_measure P s"
    by (rule tso_buf_length_le[OF p])
  have "tso_buf_measure P s' < tso_buf_measure P s"
    using buf_eq buf_p shape le by simp
  then show ?thesis using rem by (simp add: tso_measure_def)
qed

text \<open>
  В программе без переходов длина любого исполнимого прогона не
  превосходит меры исходного состояния. Теорема даёт достаточное
  топливо для полного обхода таких программ.
\<close>

theorem tso_jump_free_run_bounded:
  assumes jf: "jump_free P"
    and run: "tso_run P s w = Some s'"
    and pc: "\<forall>q < n_procs P. tpc_of s q \<le> length (code P q)"
  shows "length w \<le> tso_measure P s"
  using run pc
proof (induct w arbitrary: s)
  case Nil
  then show ?case by simp
next
  case (Cons actor w)
  obtain s1 where step: "tso_step P actor s = Some s1"
    and rest: "tso_run P s1 w = Some s'"
    using Cons.prems by (auto split: option.splits)
  have pc1: "\<forall>q < n_procs P. tpc_of s1 q \<le> length (code P q)"
    by (rule tso_jump_free_step_pc_bound[OF jf step Cons.prems(2)])
  have "length w \<le> tso_measure P s1"
    by (rule Cons.hyps[OF rest pc1])
  moreover have "tso_measure P s1 < tso_measure P s"
    by (rule tso_measure_step[OF jf step Cons.prems(2)])
  ultimately show ?case by simp
qed

text \<open>
  В начальном состоянии программные счётчики равны нулю и потому не
  превосходят длин кода. Лемма даёт инвариант меры для запуска из
  \<open>initial_tso_state\<close>.
\<close>

lemma tso_pc_bound_initial:
  "\<forall>q < n_procs P. tpc_of initial_tso_state q \<le> length (code P q)"
  by (simp add: initial_tso_state_def)

section \<open>Поиск со sleep-множествами\<close>

text \<open>
  Взаимный поиск со sleep-множествами. \<open>tso_sleep_explore\<close> при
  нулевом топливе и в терминальном состоянии возвращает пустую
  трассу; иначе вызывает \<open>tso_sleep_from\<close> по полному порядку акторов.
  \<open>tso_sleep_from\<close> пропускает запрещённых и спящих акторов, а для
  разрешённого бодрствующего актора рекурсивно исследует ребёнка с
  обновлённым sleep-множеством и затем продолжает обход, добавив
  актора в sleep-множество родителя.
\<close>

fun tso_sleep_explore ::
  "nat \<Rightarrow> program \<Rightarrow> tso_state \<Rightarrow> tactor set \<Rightarrow> tactor list set"
and tso_sleep_from ::
  "nat \<Rightarrow> program \<Rightarrow> tso_state \<Rightarrow> tactor set \<Rightarrow> tactor list \<Rightarrow> tactor list set"
where
  "tso_sleep_explore 0 P s Sleep =
     (if tso_terminal P s then {[]} else {})"
| "tso_sleep_explore (Suc fuel) P s Sleep =
     (if tso_terminal P s then {[]}
      else tso_sleep_from fuel P s Sleep (tso_actor_order P))"
| "tso_sleep_from fuel P s Sleep [] = {}"
| "tso_sleep_from fuel P s Sleep (actor # actors) =
     (if tso_enabled P actor s \<and> actor \<notin> Sleep then
        (#) actor ` tso_sleep_explore fuel P (tso_exec P actor s)
              (tso_sleep_update P s actor Sleep)
        \<union> tso_sleep_from fuel P s (insert actor Sleep) actors
      else tso_sleep_from fuel P s Sleep actors)"

text \<open>
  В терминальном состоянии поиск возвращает множество из одной
  пустой трассы при любом топливе. Это базовый случай обхода.
\<close>

lemma tso_sleep_explore_terminal:
  assumes "tso_terminal P s"
  shows "tso_sleep_explore fuel P s Sleep = {[]}"
  by (cases fuel) (simp_all add: assms)

text \<open>
  Если актор разрешён, исполнение последовательности, начинающейся с
  него, совпадает с исполнением хвоста из состояния после шага. Лемма
  склеивает шаг поиска с продолжением прогона.
\<close>

lemma tso_run_cons_enabled:
  assumes "tso_enabled P actor s"
  shows "tso_run P s (actor # w) = tso_run P (tso_exec P actor s) w"
  using tso_enabled_step_exec[OF assms] by simp

text \<open>
  Если актор запрещён или спит, обход списка начинается со следующего
  актора без изменения sleep-множества. Лемма раскрывает отрицательную
  ветвь \<open>tso_sleep_from\<close>.
\<close>

lemma tso_sleep_from_skip:
  assumes neg: "\<not> (tso_enabled P actor s \<and> actor \<notin> Sleep)"
  shows "tso_sleep_from fuel P s Sleep (actor # actors) =
     tso_sleep_from fuel P s Sleep actors"
proof -
  have unfold: "tso_sleep_from fuel P s Sleep (actor # actors) =
      (if tso_enabled P actor s \<and> actor \<notin> Sleep then
         (#) actor ` tso_sleep_explore fuel P (tso_exec P actor s)
               (tso_sleep_update P s actor Sleep)
         \<union> tso_sleep_from fuel P s (insert actor Sleep) actors
       else tso_sleep_from fuel P s Sleep actors)"
    by simp
  have "\<not> (tso_enabled P actor s \<and> actor \<notin> Sleep)" by (rule neg)
  then have "tso_sleep_from fuel P s Sleep (actor # actors) =
      tso_sleep_from fuel P s Sleep actors"
    using unfold by (simp only: if_False)
  then show ?thesis .
qed

text \<open>
  Если актор разрешён и бодрствует, обход объединяет продолжения
  через этого актора с обходом остальных акторов после добавления его
  в sleep-множество. Лемма раскрывает положительную ветвь
  \<open>tso_sleep_from\<close>.
\<close>

lemma tso_sleep_from_take:
  assumes en: "tso_enabled P actor s" and awake: "actor \<notin> Sleep"
  shows "tso_sleep_from fuel P s Sleep (actor # actors) =
           (#) actor ` tso_sleep_explore fuel P (tso_exec P actor s)
                 (tso_sleep_update P s actor Sleep)
           \<union> tso_sleep_from fuel P s (insert actor Sleep) actors"
proof -
  have "tso_sleep_from fuel P s Sleep (actor # actors) =
      (if tso_enabled P actor s \<and> actor \<notin> Sleep then
         (#) actor ` tso_sleep_explore fuel P (tso_exec P actor s)
               (tso_sleep_update P s actor Sleep)
         \<union> tso_sleep_from fuel P s (insert actor Sleep) actors
       else tso_sleep_from fuel P s Sleep actors)"
    by simp
  then show ?thesis using en awake by simp
qed

text \<open>
  Если все трассы рекурсивного поиска исполнимы, то и трассы обхода
  списка акторов исполнимы. Лемма служит шагом индукции для
  \<open>tso_sleep_explore_run\<close>.
\<close>

lemma tso_sleep_from_run:
  assumes ih: "\<And>P s Sleep w. w \<in> tso_sleep_explore fuel P s Sleep \<Longrightarrow> tso_run P s w \<noteq> None"
    and mem: "w \<in> tso_sleep_from fuel P s Sleep actors"
  shows "tso_run P s w \<noteq> None"
  using mem
proof (induct actors arbitrary: Sleep w)
  case Nil
  then show ?case by simp
next
  case (Cons actor actors)
  show ?case
  proof (cases "tso_enabled P actor s \<and> actor \<notin> Sleep")
    case False
    have "tso_sleep_from fuel P s Sleep (actor # actors) =
        tso_sleep_from fuel P s Sleep actors"
      by (rule tso_sleep_from_skip[OF False])
    then have "w \<in> tso_sleep_from fuel P s Sleep actors" using Cons.prems by simp
    then show ?thesis by (rule Cons.hyps)
  next
    case True
    then have en: "tso_enabled P actor s" and awake: "actor \<notin> Sleep" by simp_all
    let ?s' = "tso_exec P actor s"
    let ?Sl = "tso_sleep_update P s actor Sleep"
    have from_eq: "tso_sleep_from fuel P s Sleep (actor # actors) =
        (#) actor ` tso_sleep_explore fuel P ?s' ?Sl \<union>
        tso_sleep_from fuel P s (insert actor Sleep) actors"
      by (rule tso_sleep_from_take[OF en awake])
    show ?thesis
    proof (cases "w \<in> (#) actor ` tso_sleep_explore fuel P ?s' ?Sl")
      case True
      then obtain w' where w: "w = actor # w'"
        and mem': "w' \<in> tso_sleep_explore fuel P ?s' ?Sl"
        by auto
      have rest: "tso_run P ?s' w' \<noteq> None" by (rule ih[OF mem'])
      have "tso_run P s (actor # w') = tso_run P ?s' w'"
        by (rule tso_run_cons_enabled[OF en])
      then show ?thesis using w rest by simp
    next
      case False
      have "w \<in> (#) actor ` tso_sleep_explore fuel P ?s' ?Sl \<or>
            w \<in> tso_sleep_from fuel P s (insert actor Sleep) actors"
        using Cons.prems from_eq by auto
      then have "w \<in> tso_sleep_from fuel P s (insert actor Sleep) actors"
        using False by blast
      then show ?thesis by (rule Cons.hyps)
    qed
  qed
qed

text \<open>
  Каждая трасса, возвращённая поиском, исполнима из исходного
  состояния. Поиск не порождает недопустимых последовательностей.
\<close>

lemma tso_sleep_explore_run:
  "w \<in> tso_sleep_explore fuel P s Sleep \<Longrightarrow> tso_run P s w \<noteq> None"
proof (induct fuel arbitrary: P s Sleep w)
  case 0
  then show ?case by (cases "tso_terminal P s") auto
next
  case (Suc fuel)
  show ?case
  proof (cases "tso_terminal P s")
    case True
    then have "w = []" using Suc.prems by simp
    then show ?thesis by simp
  next
    case False
    then have "w \<in> tso_sleep_from fuel P s Sleep (tso_actor_order P)"
      using Suc.prems by simp
    have ih: "\<And>P s Sleep w.
        w \<in> tso_sleep_explore fuel P s Sleep \<Longrightarrow> tso_run P s w \<noteq> None"
      using Suc.hyps by blast
    show ?thesis
      by (rule tso_sleep_from_run[OF ih \<open>w \<in> tso_sleep_from fuel P s Sleep (tso_actor_order P)\<close>])
  qed
qed

text \<open>
  Если рекурсивный поиск возвращает только прогоны, заканчивающиеся
  в терминальном состоянии, то же верно для обхода списка акторов.
  Лемма служит шагом индукции максимальности.
\<close>

lemma tso_sleep_from_maximal:
  assumes ih: "\<And>P s Sleep w. w \<in> tso_sleep_explore fuel P s Sleep \<Longrightarrow>
                 \<exists>s'. tso_run P s w = Some s' \<and> tso_terminal P s'"
    and mem: "w \<in> tso_sleep_from fuel P s Sleep actors"
  shows "\<exists>s'. tso_run P s w = Some s' \<and> tso_terminal P s'"
  using mem
proof (induct actors arbitrary: Sleep w)
  case Nil
  then show ?case by simp
next
  case (Cons actor actors)
  show ?case
  proof (cases "tso_enabled P actor s \<and> actor \<notin> Sleep")
    case False
    have "tso_sleep_from fuel P s Sleep (actor # actors) =
        tso_sleep_from fuel P s Sleep actors"
      by (rule tso_sleep_from_skip[OF False])
    then have "w \<in> tso_sleep_from fuel P s Sleep actors" using Cons.prems by simp
    then show ?thesis by (rule Cons.hyps)
  next
    case True
    then have en: "tso_enabled P actor s" and awake: "actor \<notin> Sleep" by simp_all
    let ?s' = "tso_exec P actor s"
    let ?Sl = "tso_sleep_update P s actor Sleep"
    have from_eq: "tso_sleep_from fuel P s Sleep (actor # actors) =
        (#) actor ` tso_sleep_explore fuel P ?s' ?Sl \<union>
        tso_sleep_from fuel P s (insert actor Sleep) actors"
      by (rule tso_sleep_from_take[OF en awake])
    show ?thesis
    proof (cases "w \<in> (#) actor ` tso_sleep_explore fuel P ?s' ?Sl")
      case True
      then obtain w' where w: "w = actor # w'"
        and mem': "w' \<in> tso_sleep_explore fuel P ?s' ?Sl"
        by auto
      obtain sf where rest: "tso_run P ?s' w' = Some sf" and fin: "tso_terminal P sf"
        using ih[OF mem'] by blast
      have "tso_run P s (actor # w') = tso_run P ?s' w'"
        by (rule tso_run_cons_enabled[OF en])
      then show ?thesis using w rest fin by simp
    next
      case False
      have "w \<in> (#) actor ` tso_sleep_explore fuel P ?s' ?Sl \<or>
            w \<in> tso_sleep_from fuel P s (insert actor Sleep) actors"
        using Cons.prems from_eq by auto
      then have "w \<in> tso_sleep_from fuel P s (insert actor Sleep) actors"
        using False by blast
      then show ?thesis by (rule Cons.hyps)
    qed
  qed
qed

text \<open>
  Каждая найденная трасса исполнима и приводит в терминальное
  состояние. Поиск возвращает только завершённые исполнения.
\<close>

lemma tso_sleep_explore_maximal:
  "w \<in> tso_sleep_explore fuel P s Sleep \<Longrightarrow>
     \<exists>s'. tso_run P s w = Some s' \<and> tso_terminal P s'"
proof (induct fuel arbitrary: P s Sleep w)
  case 0
  then have mem: "w \<in> tso_sleep_explore 0 P s Sleep" by simp
  show ?case
  proof (cases "tso_terminal P s")
    case True
    then have "w = []" using mem by simp
    then show ?thesis using True by auto
  next
    case False
    have "tso_sleep_explore 0 P s Sleep = {}" using False by simp
    then have "w \<in> {}" using mem by simp
    then show ?thesis by simp
  qed
next
  case (Suc fuel)
  then have mem: "w \<in> tso_sleep_explore (Suc fuel) P s Sleep" by simp
  show ?case
  proof (cases "tso_terminal P s")
    case True
    then have "w = []" using mem by simp
    then show ?thesis using True by auto
  next
    case False
    then have "w \<in> tso_sleep_from fuel P s Sleep (tso_actor_order P)"
      using mem by simp
    have ih: "\<And>P s Sleep w.
        w \<in> tso_sleep_explore fuel P s Sleep \<Longrightarrow>
        \<exists>s'. tso_run P s w = Some s' \<and> tso_terminal P s'"
      using Suc.hyps by blast
    show ?thesis
      by (rule tso_sleep_from_maximal[OF ih
            \<open>w \<in> tso_sleep_from fuel P s Sleep (tso_actor_order P)\<close>])
  qed
qed

text \<open>
  Максимальный прогон: последовательность исполнима и приводит в
  терминальное состояние, где ни один актор не разрешён. Определение
  нужно, чтобы формулировать покрытие классов Мазуркевича.
\<close>

definition tso_maximal_run :: "program \<Rightarrow> tso_state \<Rightarrow> tactor list \<Rightarrow> bool" where
  "tso_maximal_run P s w \<longleftrightarrow>
     (\<exists>s'. tso_run P s w = Some s' \<and> tso_terminal P s')"

text \<open>
  Каждая трасса поиска является максимальным прогоном. Лемма
  переписывает предыдущий результат через \<open>tso_maximal_run\<close>.
\<close>

lemma tso_sleep_explore_maximal_run:
  assumes "w \<in> tso_sleep_explore fuel P s Sleep"
  shows "tso_maximal_run P s w"
  using tso_sleep_explore_maximal[OF assms] by (auto simp: tso_maximal_run_def)

section \<open>Монотонность топлива\<close>

text \<open>
  Если рекурсивный поиск монотонен по топливу, то и обход списка
  акторов монотонен. Лемма служит шагом индукции для монотонности
  \<open>tso_sleep_explore\<close>.
\<close>

lemma tso_sleep_from_fuel_mono:
  assumes ih: "\<And>s Sleep.
      tso_sleep_explore fuel P s Sleep \<subseteq> tso_sleep_explore (Suc fuel) P s Sleep"
  shows "tso_sleep_from fuel P s Sleep actors \<subseteq>
     tso_sleep_from (Suc fuel) P s Sleep actors"
proof (induct actors arbitrary: Sleep)
  case Nil
  then show ?case by simp
next
  case (Cons actor actors)
  show ?case
  proof (cases "tso_enabled P actor s \<and> actor \<notin> Sleep")
    case False
    have skip_f: "tso_sleep_from fuel P s Sleep (actor # actors) =
        tso_sleep_from fuel P s Sleep actors"
      by (rule tso_sleep_from_skip[OF False])
    have skip_s: "tso_sleep_from (Suc fuel) P s Sleep (actor # actors) =
        tso_sleep_from (Suc fuel) P s Sleep actors"
      by (rule tso_sleep_from_skip[OF False])
    show ?thesis using Cons.hyps skip_f skip_s by simp
  next
    case True
    then have en: "tso_enabled P actor s" and awake: "actor \<notin> Sleep" by simp_all
    have take_f: "tso_sleep_from fuel P s Sleep (actor # actors) =
        (#) actor ` tso_sleep_explore fuel P (tso_exec P actor s)
              (tso_sleep_update P s actor Sleep)
        \<union> tso_sleep_from fuel P s (insert actor Sleep) actors"
      by (rule tso_sleep_from_take[OF en awake])
    have take_s: "tso_sleep_from (Suc fuel) P s Sleep (actor # actors) =
        (#) actor ` tso_sleep_explore (Suc fuel) P (tso_exec P actor s)
              (tso_sleep_update P s actor Sleep)
        \<union> tso_sleep_from (Suc fuel) P s (insert actor Sleep) actors"
      by (rule tso_sleep_from_take[OF en awake])
    have "tso_sleep_explore fuel P (tso_exec P actor s)
            (tso_sleep_update P s actor Sleep)
          \<subseteq> tso_sleep_explore (Suc fuel) P (tso_exec P actor s)
            (tso_sleep_update P s actor Sleep)"
      by (rule ih)
    moreover have "tso_sleep_from fuel P s (insert actor Sleep) actors \<subseteq>
                   tso_sleep_from (Suc fuel) P s (insert actor Sleep) actors"
      by (rule Cons.hyps)
    ultimately show ?thesis using take_f take_s by auto
  qed
qed

text \<open>
  Увеличение топлива на единицу не теряет уже найденные трассы.
  Большее топливо может лишь добавить более длинные прогоны.
\<close>

lemma tso_sleep_explore_fuel_mono:
  "tso_sleep_explore fuel P s Sleep \<subseteq> tso_sleep_explore (Suc fuel) P s Sleep"
proof (induct fuel arbitrary: P s Sleep)
  case 0
  show ?case
  proof (cases "tso_terminal P s")
    case True
    then show ?thesis by simp
  next
    case False
    then show ?thesis by simp
  qed
next
  case (Suc fuel)
  show ?case
  proof (cases "tso_terminal P s")
    case True
    then show ?thesis by simp
  next
    case False
    have "tso_sleep_from fuel P s Sleep (tso_actor_order P) \<subseteq>
          tso_sleep_from (Suc fuel) P s Sleep (tso_actor_order P)"
      by (rule tso_sleep_from_fuel_mono[OF Suc.hyps])
    then show ?thesis using False by simp
  qed
qed

text \<open>
  Если \<open>fuel \<le> fuel'\<close>, множество трасс при топливе \<open>fuel\<close>
  содержится в множестве при топливе \<open>fuel'\<close>. Лемма обобщает
  монотонность на произвольное увеличение топлива.
\<close>

lemma tso_sleep_explore_fuel_le:
  assumes "fuel \<le> fuel'"
  shows "tso_sleep_explore fuel P s Sleep \<subseteq> tso_sleep_explore fuel' P s Sleep"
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
  then have "tso_sleep_explore fuel P s Sleep \<subseteq> tso_sleep_explore fuel'' P s Sleep"
    using Suc.hyps by simp
  moreover have "tso_sleep_explore fuel'' P s Sleep \<subseteq>
      tso_sleep_explore (Suc fuel'') P s Sleep"
    by (rule tso_sleep_explore_fuel_mono)
  ultimately show ?case using \<open>fuel' = Suc fuel''\<close> by blast
qed

text \<open>
  В программе без переходов нетерминальное состояние с корректными
  счётчиками имеет положительную меру: существует разрешённый шаг,
  который строго уменьшает меру. Лемма показывает, что нулевая мера
  возможна только в терминальном состоянии.
\<close>

lemma tso_nonterminal_measure_pos:
  assumes jf: "jump_free P"
    and pc: "\<forall>q < n_procs P. tpc_of s q \<le> length (code P q)"
    and nt: "\<not> tso_terminal P s"
  shows "0 < tso_measure P s"
proof -
  obtain actor where en: "tso_enabled P actor s"
    using nt by (auto simp: tso_terminal_def)
  obtain s' where step: "tso_step P actor s = Some s'"
    using en by (auto simp: tso_enabled_iff_step)
  have "tso_measure P s' < tso_measure P s"
    by (rule tso_measure_step[OF jf step pc])
  then show ?thesis by simp
qed

end
