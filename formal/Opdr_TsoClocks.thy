theory Opdr_TsoClocks
  imports Opdr_TsoTraces Opdr_Clocks
begin

text \<open>
  Vector clocks for TSO, following \<open>src/main.rs\<close>.
  Actor clocks are indexed by rank: process \<open>p\<close> has rank \<open>p\<close>, and the
  flush of \<open>p\<close> has rank \<open>n_procs + p\<close>. A flush first merges the clock of
  its process. A local read and a TSO write skip resource clocks. A
  nonlocal read merges the last write of the resource. A flush, CAS,
  lock or unlock also merges the clocks of reads since that write.
\<close>

text \<open>
  Структура файла. Сначала акторы нумеруются рангами, чтобы векторные часы
  индексировались единообразно. Затем шаг классифицируется как локальный,
  ресурсный или записывающий, и задаётся обновление часов TSO. После этого
  исполнение сопровождается журналом событий, и определяются конфликт
  событий, отношение happens-before и наблюдаемость по часам. В конце
  доказаны базовые свойства воспроизведения и связь конфликта шагов с
  конфликтом событий.
\<close>

section \<open>Ранги акторов\<close>

text \<open>
  Ранг актора в векторных часах. Процесс \<open>p\<close> имеет ранг \<open>p\<close>, сброс
  процесса \<open>p\<close> имеет ранг \<open>n_procs + p\<close>. Так процессы и сбросы получают
  различные компоненты часов, как в проверщике.
\<close>

definition tso_actor_rank :: "program \<Rightarrow> tactor \<Rightarrow> nat" where
  "tso_actor_rank P actor =
     (case actor of
        AProc p \<Rightarrow> p
      | AFlush p \<Rightarrow> n_procs P + p)"

text \<open>
  Восстановление актора по рангу: ранги меньше числа процессов дают
  процессы, остальные — сбросы. Это обратное отображение к \<open>tso_actor_rank\<close>
  на допустимых акторах.
\<close>

definition tso_actor_of_rank :: "program \<Rightarrow> nat \<Rightarrow> tactor" where
  "tso_actor_of_rank P k =
     (if k < n_procs P then AProc k else AFlush (k - n_procs P))"

text \<open>
  Число акторов TSO равно удвоенному числу процессов: у каждого процесса
  есть шаг программы и шаг сброса.
\<close>

definition tso_n_actors :: "program \<Rightarrow> nat" where
  "tso_n_actors P = 2 * n_procs P"

text \<open>
  Ранг процесса равен его идентификатору.
\<close>

lemma tso_actor_rank_proc [simp]: "tso_actor_rank P (AProc p) = p"
  by (simp add: tso_actor_rank_def)

text \<open>
  Ранг сброса равен числу процессов плюс идентификатор процесса.
\<close>

lemma tso_actor_rank_flush [simp]: "tso_actor_rank P (AFlush p) = n_procs P + p"
  by (simp add: tso_actor_rank_def)

text \<open>
  Для актора с допустимым идентификатором процесса восстановление по его
  рангу возвращает того же актора.
\<close>

lemma tso_actor_of_rank_rank:
  assumes "tso_actor_pid actor < n_procs P"
  shows "tso_actor_of_rank P (tso_actor_rank P actor) = actor"
  using assms by (cases actor) (simp_all add: tso_actor_of_rank_def)

text \<open>
  Для ранга меньше числа акторов ранг восстановленного актора совпадает с
  исходным рангом.
\<close>

lemma tso_actor_rank_of_rank:
  assumes "k < tso_n_actors P"
  shows "tso_actor_rank P (tso_actor_of_rank P k) = k"
  using assms by (simp add: tso_actor_of_rank_def tso_n_actors_def)

text \<open>
  Ранг допустимого актора меньше общего числа акторов. Это нужно, чтобы
  индексы часов лежали в ожидаемом диапазоне.
\<close>

lemma tso_actor_rank_bound:
  assumes "tso_actor_pid actor < n_procs P"
  shows "tso_actor_rank P actor < tso_n_actors P"
  using assms by (cases actor) (simp_all add: tso_n_actors_def)

section \<open>Классификация шага для часов\<close>

text \<open>
  Локальность шага для часов: истинна только для чтения, пересланного из
  локального буфера. Сброс не локален. Записи, переходы и барьер здесь не
  считаются локальными в этом узком смысле; они всё равно не трогают часы
  ресурсов, потому что их ресурс либо отсутствует, либо равен \<open>RLocal\<close>.
\<close>

definition tso_step_local :: "program \<Rightarrow> tso_state \<Rightarrow> tactor \<Rightarrow> bool" where
  "tso_step_local P s actor \<longleftrightarrow>
     (case actor of
        AProc p \<Rightarrow>
          (case tso_next_op P p s of
             None \<Rightarrow> False
           | Some a \<Rightarrow> local_read s p a)
      | AFlush _ \<Rightarrow> False)"

text \<open>
  Ресурс шага для часов. Локальное чтение ресурса не имеет. Иначе берётся
  ресурс актора, но \<open>RLocal\<close> отбрасывается. Остаются память переменной или
  мьютекс: именно эти ресурсы участвуют в слиянии часов записи и чтения.
\<close>

definition tso_step_resource :: "program \<Rightarrow> tso_state \<Rightarrow> tactor \<Rightarrow> resource option" where
  "tso_step_resource P s actor =
     (if tso_step_local P s actor then None
      else case tso_actor_resource s actor (tso_actor_op_of P actor s) of
             None \<Rightarrow> None
           | Some RLocal \<Rightarrow> None
           | Some r \<Rightarrow> Some r)"

text \<open>
  Шаг считается записью для часов, если у него есть глобальный ресурс и
  актор выполняет глобальную запись. Сюда входят сброс, \<open>Cas\<close>, \<open>Lock\<close> и
  \<open>Unlock\<close>. Такая запись дополнительно сливает часы чтений ресурса.
\<close>

definition tso_step_write :: "program \<Rightarrow> tso_state \<Rightarrow> tactor \<Rightarrow> bool" where
  "tso_step_write P s actor \<longleftrightarrow>
     tso_step_resource P s actor \<noteq> None \<and>
     tso_actor_write actor (tso_actor_op_of P actor s)"

section \<open>Состояние часов и шаг обновления\<close>

text \<open>
  Состояние векторных часов TSO. \<open>tcs_proc\<close> хранит часы каждого ранга,
  \<open>tcs_write\<close> — часы последней записи ресурса, \<open>tcs_read\<close> — слитые часы
  чтений ресурса с момента последней записи.
\<close>

datatype tso_clock_state =
  TsoClockState
    (tcs_proc: "nat \<Rightarrow> vclock")
    (tcs_write: "resource \<Rightarrow> vclock")
    (tcs_read: "resource \<Rightarrow> vclock")

text \<open>
  Начальные часы: все компоненты нулевые. С них начинается воспроизведение
  трассы.
\<close>

definition tso_clock0 :: tso_clock_state where
  "tso_clock0 = TsoClockState (\<lambda>_. vc_zero) (\<lambda>_. vc_zero) (\<lambda>_. vc_zero)"

text \<open>
  Один шаг обновления часов. Берётся текущий вектор актора; для сброса он
  сливается с часами процесса. Если шаг обращается к ресурсу, вектор
  сливается с часами последней записи. Если шаг сам является записью, он
  ещё сливается с часами чтений ресурса. Затем компонента ранга получает
  время \<open>t\<close>. Часы записи обновляются у записи, часы чтения сливаются у
  чтения и обнуляются у записи. Результат — новое состояние часов и вектор
  события.
\<close>

definition tso_clock_step ::
  "program \<Rightarrow> tso_state \<Rightarrow> tactor \<Rightarrow> nat \<Rightarrow> tso_clock_state \<Rightarrow> tso_clock_state \<times> vclock"
where
  "tso_clock_step P s actor t C =
     (let rank = tso_actor_rank P actor;
          vc0 = tcs_proc C rank;
          vc_own = (case actor of
                      AProc _ \<Rightarrow> vc0
                    | AFlush p \<Rightarrow> vc_merge vc0 (tcs_proc C p));
          ropt = tso_step_resource P s actor;
          vc1 = (case ropt of None \<Rightarrow> vc_own | Some r \<Rightarrow> vc_merge vc_own (tcs_write C r));
          vc2 = (if tso_step_write P s actor
                 then vc_merge vc1 (tcs_read C (the ropt))
                 else vc1);
          vc = vc_tick rank t vc2;
          proc' = (tcs_proc C)(rank := vc);
          write' = (if tso_step_write P s actor
                    then (tcs_write C)(the ropt := vc)
                    else tcs_write C);
          read' = (case ropt of
                     None \<Rightarrow> tcs_read C
                   | Some r \<Rightarrow>
                       if tso_step_write P s actor then (tcs_read C)(r := vc_zero)
                       else (tcs_read C)(r := vc_merge (tcs_read C r) vc))
      in (TsoClockState proc' write' read', vc))"

section \<open>События, воспроизведение и happens-before\<close>

text \<open>
  Событие трассы с часами: актор, признаки локальности и записи, ресурс,
  время и векторные часы события. По этим полям позже определяются конфликт
  событий и наблюдаемость.
\<close>

datatype tso_vc_event =
  TsoVcEvent
    (tso_ev_actor: tactor)
    (tso_ev_local: bool)
    (tso_ev_res: "resource option")
    (tso_ev_write: bool)
    (tso_ev_time: nat)
    (tso_ev_vc: vclock)

text \<open>
  Воспроизведение последовательности акторов вместе с часами. Каждый
  успешный шаг порождает событие с временем \<open>Suc d\<close> и обновляет часы.
  Если какой-то шаг невозможен, результат \<open>None\<close>. Параметр \<open>d\<close> — смещение
  времени, чтобы продолжать воспроизведение после префикса.
\<close>

fun tso_replay
  :: "program \<Rightarrow> tso_state \<Rightarrow> tso_clock_state \<Rightarrow> nat \<Rightarrow> tactor list \<Rightarrow>
      (tso_vc_event list \<times> tso_state \<times> tso_clock_state) option"
where
  "tso_replay P s C d [] = Some ([], s, C)"
| "tso_replay P s C d (actor # w) =
     (case tso_step P actor s of
        None \<Rightarrow> None
      | Some s' \<Rightarrow>
          (case tso_clock_step P s actor (Suc d) C of
             (C', vc) \<Rightarrow>
               (case tso_replay P s' C' (Suc d) w of
                  None \<Rightarrow> None
                | Some (es, s'', C'') \<Rightarrow>
                    Some (TsoVcEvent actor (tso_step_local P s actor)
                            (tso_step_resource P s actor)
                            (tso_step_write P s actor) (Suc d) vc # es,
                          s'', C''))))"

text \<open>
  Воспроизведение из начальных часов и нулевого смещения, возвращающее
  только список событий. Это удобная форма для итоговой характеризации.
\<close>

definition tso_replay0 :: "program \<Rightarrow> tso_state \<Rightarrow> tactor list \<Rightarrow> tso_vc_event list option" where
  "tso_replay0 P s w =
     (case tso_replay P s tso_clock0 0 w of
        None \<Rightarrow> None
      | Some (es, _, _) \<Rightarrow> Some es)"

text \<open>
  Конфликт двух событий: разные акторы, оба не локальны, один и тот же
  существующий ресурс, и хотя бы одно событие — запись. Определение
  повторяет конфликт шагов, но уже на записанных событиях трассы.
\<close>

definition tso_ev_conflict :: "tso_vc_event \<Rightarrow> tso_vc_event \<Rightarrow> bool" where
  "tso_ev_conflict e1 e2 \<longleftrightarrow>
     tso_ev_actor e1 \<noteq> tso_ev_actor e2 \<and>
     \<not> tso_ev_local e1 \<and> \<not> tso_ev_local e2 \<and>
     tso_ev_res e1 = tso_ev_res e2 \<and>
     tso_ev_res e1 \<noteq> None \<and>
     (tso_ev_write e1 \<or> tso_ev_write e2)"

text \<open>
  Happens-before follows the clock update. Events of one actor are ordered.
  A flush merges the clock of its process, so every earlier process event
  happens before that flush. Conflicting events are ordered, and the
  relation is transitive.
\<close>

text \<open>
  Отношение happens-before на событиях трассы. События одного актора
  упорядочены по программному порядку. Каждое более раннее событие процесса
  предшествует последующему сбросу того же процесса. Конфликтующие события
  упорядочены по появлению в трассе. Отношение транзитивно замыкается.
\<close>

inductive tso_hb :: "tso_vc_event list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" for es where
  tso_hb_po:
    "\<lbrakk> i < j; j < length es; tso_ev_actor (es ! i) = tso_ev_actor (es ! j) \<rbrakk>
     \<Longrightarrow> tso_hb es i j"
| tso_hb_fl:
    "\<lbrakk> i < j; j < length es;
       tso_ev_actor (es ! i) = AProc p;
       tso_ev_actor (es ! j) = AFlush p \<rbrakk>
     \<Longrightarrow> tso_hb es i j"
| tso_hb_cf:
    "\<lbrakk> i < j; j < length es; tso_ev_conflict (es ! i) (es ! j) \<rbrakk>
     \<Longrightarrow> tso_hb es i j"
| tso_hb_tr: "\<lbrakk> tso_hb es i j; tso_hb es j k \<rbrakk> \<Longrightarrow> tso_hb es i k"

text \<open>
  Событие \<open>j\<close> видит более раннее событие \<open>i\<close>, если компонента часов \<open>j\<close>
  для ранга актора \<open>i\<close> не меньше времени события \<open>i\<close>. Это наблюдаемый
  критерий, который в следующей теории совпадает с happens-before.
\<close>

definition tso_sees :: "program \<Rightarrow> tso_vc_event list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "tso_sees P es j i \<longleftrightarrow>
     i < j \<and> j < length es \<and>
     tso_ev_vc (es ! j) (tso_actor_rank P (tso_ev_actor (es ! i))) \<ge> tso_ev_time (es ! i)"

section \<open>Свойства обновления часов и воспроизведения\<close>

text \<open>
  Вектор события равен результату слияний и тика, без обновления таблиц
  состояния часов. Лемма даёт удобную форму второй компоненты
  \<open>tso_clock_step\<close>.
\<close>

lemma tso_clock_step_snd:
  "snd (tso_clock_step P s actor t C) =
     (let rank = tso_actor_rank P actor;
          vc0 = tcs_proc C rank;
          vc_own = (case actor of
                      AProc _ \<Rightarrow> vc0
                    | AFlush p \<Rightarrow> vc_merge vc0 (tcs_proc C p));
          ropt = tso_step_resource P s actor;
          vc1 = (case ropt of None \<Rightarrow> vc_own | Some r \<Rightarrow> vc_merge vc_own (tcs_write C r))
      in vc_tick rank t
           (if tso_step_write P s actor then vc_merge vc1 (tcs_read C (the ropt)) else vc1))"
  by (simp add: tso_clock_step_def Let_def)

text \<open>
  После шага компонента часов ранга актора равна времени шага. Это следует
  из определения \<open>vc_tick\<close>.
\<close>

lemma tso_clock_step_time:
  "snd (tso_clock_step P s actor t C) (tso_actor_rank P actor) = t"
  by (simp add: tso_clock_step_snd vc_tick_def Let_def)

text \<open>
  Если воспроизведение успешно, то обычное исполнение той же
  последовательности доходит до того же состояния. Часы не влияют на
  семантику шагов.
\<close>

lemma tso_replay_run:
  "tso_replay P s C d w = Some (es, s', C') \<Longrightarrow> tso_run P s w = Some s'"
proof (induct w arbitrary: s C d es s' C')
  case Nil
  then show ?case by simp
next
  case (Cons actor w)
  from Cons.prems obtain s1 C1 vc es1 where
    step: "tso_step P actor s = Some s1" and
    clk: "tso_clock_step P s actor (Suc d) C = (C1, vc)" and
    rest: "tso_replay P s1 C1 (Suc d) w = Some (es1, s', C')"
    by (auto split: option.splits prod.splits)
  have "tso_run P s1 w = Some s'" by (rule Cons.hyps[OF rest])
  then show ?case using step by simp
qed

text \<open>
  Если исполнение успешно, то воспроизведение с любыми часами и смещением
  тоже успешно и даёт то же конечное состояние. Существуют список событий
  и конечные часы.
\<close>

lemma tso_run_replay:
  assumes "tso_run P s w = Some s'"
  shows "\<exists>es C'. tso_replay P s C d w = Some (es, s', C')"
  using assms
proof (induct w arbitrary: s C d s')
  case Nil
  then show ?case by simp
next
  case (Cons actor w)
  obtain s1 where step: "tso_step P actor s = Some s1"
    and rest: "tso_run P s1 w = Some s'"
    using Cons.prems by (auto split: option.splits)
  obtain C1 vc where clk: "tso_clock_step P s actor (Suc d) C = (C1, vc)"
    by (cases "tso_clock_step P s actor (Suc d) C") auto
  obtain es C' where "tso_replay P s1 C1 (Suc d) w = Some (es, s', C')"
    using Cons.hyps[OF rest] by blast
  then show ?case using step clk by simp
qed

text \<open>
  Число событий успешного воспроизведения равно длине последовательности
  акторов.
\<close>

lemma tso_replay_length:
  "tso_replay P s C d w = Some (es, s', C') \<Longrightarrow> length es = length w"
proof (induct w arbitrary: s C d es s' C')
  case Nil
  then show ?case by simp
next
  case (Cons actor w)
  from Cons.prems obtain s1 C1 vc es1 where
    "tso_replay P s1 C1 (Suc d) w = Some (es1, s', C')" and
    "es = TsoVcEvent actor (tso_step_local P s actor)
            (tso_step_resource P s actor) (tso_step_write P s actor) (Suc d) vc # es1"
    by (auto split: option.splits prod.splits)
  then show ?case using Cons.hyps by simp
qed

text \<open>
  Акторы событий успешного воспроизведения в точности совпадают с исходной
  последовательностью.
\<close>

lemma tso_replay_actors:
  assumes "tso_replay P s C d w = Some (es, s', C')"
  shows "map tso_ev_actor es = w"
  using assms
proof (induct w arbitrary: s C d es s' C')
  case Nil
  then show ?case by simp
next
  case (Cons actor w)
  from Cons.prems obtain s1 C1 vc es1 where
    rest: "tso_replay P s1 C1 (Suc d) w = Some (es1, s', C')" and
    es: "es = TsoVcEvent actor (tso_step_local P s actor)
            (tso_step_resource P s actor) (tso_step_write P s actor) (Suc d) vc # es1"
    by (auto split: option.splits prod.splits)
  have "map tso_ev_actor es1 = w" by (rule Cons.hyps[OF rest])
  then show ?case using es by simp
qed

text \<open>
  Время события с индексом \<open>i\<close> равно смещению плюс \<open>Suc i\<close>. При нулевом
  смещении времена равны \<open>1, 2, ...\<close>, как в проверщике.
\<close>

lemma tso_replay_times:
  assumes "tso_replay P s C d w = Some (es, s', C')"
    and "i < length es"
  shows "tso_ev_time (es ! i) = d + Suc i"
  using assms
proof (induct w arbitrary: s C d es s' C' i)
  case Nil
  then show ?case by simp
next
  case (Cons actor w)
  from Cons.prems obtain s1 C1 vc es1 where
    rest: "tso_replay P s1 C1 (Suc d) w = Some (es1, s', C')" and
    es: "es = TsoVcEvent actor (tso_step_local P s actor)
            (tso_step_resource P s actor) (tso_step_write P s actor) (Suc d) vc # es1"
    by (auto split: option.splits prod.splits)
  show ?case
  proof (cases i)
    case 0
    then show ?thesis using es by simp
  next
    case (Suc j)
    have "j < length es1" using Cons.prems(2) es Suc by simp
    then have "tso_ev_time (es1 ! j) = Suc d + Suc j"
      by (rule Cons.hyps[OF rest])
    then show ?thesis using es Suc by simp
  qed
qed

text \<open>
  Если \<open>i\<close> happens-before \<open>j\<close>, то \<open>i < j\<close> и \<open>j\<close> лежит внутри трассы.
  Отношение строго упорядочивает события по времени появления.
\<close>

lemma tso_hb_bounds:
  "tso_hb es i j \<Longrightarrow> i < j \<and> j < length es"
  by (induct rule: tso_hb.induct) auto

text \<open>
  Happens-before иррефлексивно: событие не предшествует самому себе.
\<close>

lemma tso_hb_irrefl: "\<not> tso_hb es i i"
  using tso_hb_bounds by auto

text \<open>
  Если \<open>j\<close> видит \<open>i\<close>, то \<open>i < j\<close> и \<open>j\<close> лежит внутри трассы.
\<close>

lemma tso_sees_bounds:
  "tso_sees P es j i \<Longrightarrow> i < j \<and> j < length es"
  by (simp add: tso_sees_def)

text \<open>
  Конфликт событий симметричен.
\<close>

lemma tso_ev_conflict_sym:
  assumes conf: "tso_ev_conflict e1 e2"
  shows "tso_ev_conflict e2 e1"
proof -
  have ne0: "tso_ev_actor e1 \<noteq> tso_ev_actor e2"
    and l1: "\<not> tso_ev_local e1"
    and l2: "\<not> tso_ev_local e2"
    and res: "tso_ev_res e1 = tso_ev_res e2"
    and some: "tso_ev_res e1 \<noteq> None"
    and wr: "tso_ev_write e1 \<or> tso_ev_write e2"
    using conf unfolding tso_ev_conflict_def by blast+
  have ne: "tso_ev_actor e2 \<noteq> tso_ev_actor e1" using ne0 by (rule not_sym)
  have some2: "tso_ev_res e2 \<noteq> None"
  proof
    assume "tso_ev_res e2 = None"
    then have "tso_ev_res e1 = None" using res by simp
    then show False using some by simp
  qed
  have res2: "tso_ev_res e2 = tso_ev_res e1" using res by (rule sym)
  show ?thesis
    unfolding tso_ev_conflict_def
  proof (intro conjI)
    show "tso_ev_actor e2 \<noteq> tso_ev_actor e1" by (rule ne)
    show "\<not> tso_ev_local e2" by (rule l2)
    show "\<not> tso_ev_local e1" by (rule l1)
    show "tso_ev_res e2 = tso_ev_res e1" by (rule res2)
    show "tso_ev_res e2 \<noteq> None" by (rule some2)
    show "tso_ev_write e2 \<or> tso_ev_write e1" using wr by blast
  qed
qed

section \<open>Связь конфликта шагов с конфликтом событий\<close>

text \<open>
  Если два разрешённых актора конфликтуют в состоянии, то соответствующие
  события шага тоже конфликтуют. Доказательство показывает, что локальность
  и ресурс шага для часов совпадают с локальностью и ресурсом актора в
  условиях конфликта.
\<close>

lemma tso_step_resource_conflict:
  assumes enA: "tso_enabled P A s"
    and enB: "tso_enabled P B s"
    and conf: "tso_conflict P s A B"
  shows "tso_ev_conflict
      (TsoVcEvent A (tso_step_local P s A) (tso_step_resource P s A)
         (tso_step_write P s A) t vc)
      (TsoVcEvent B (tso_step_local P s B) (tso_step_resource P s B)
         (tso_step_write P s B) t' vc')"
proof -
  have parts: "A \<noteq> B \<and>
      \<not> tso_local_actor s A (tso_actor_op_of P A s) \<and>
      \<not> tso_local_actor s B (tso_actor_op_of P B s) \<and>
      tso_actor_resource s A (tso_actor_op_of P A s) =
        tso_actor_resource s B (tso_actor_op_of P B s) \<and>
      tso_actor_resource s A (tso_actor_op_of P A s) \<noteq> None \<and>
      (tso_actor_write A (tso_actor_op_of P A s) \<or>
       tso_actor_write B (tso_actor_op_of P B s))"
    using conf unfolding tso_conflict_def by blast
  have ne: "A \<noteq> B" using parts by (rule conjunct1)
  have rest1: "\<not> tso_local_actor s A (tso_actor_op_of P A s) \<and>
      \<not> tso_local_actor s B (tso_actor_op_of P B s) \<and>
      tso_actor_resource s A (tso_actor_op_of P A s) =
        tso_actor_resource s B (tso_actor_op_of P B s) \<and>
      tso_actor_resource s A (tso_actor_op_of P A s) \<noteq> None \<and>
      (tso_actor_write A (tso_actor_op_of P A s) \<or>
       tso_actor_write B (tso_actor_op_of P B s))"
    using parts by (rule conjunct2)
  have nlocA: "\<not> tso_local_actor s A (tso_actor_op_of P A s)"
    using rest1 by (rule conjunct1)
  have rest2: "\<not> tso_local_actor s B (tso_actor_op_of P B s) \<and>
      tso_actor_resource s A (tso_actor_op_of P A s) =
        tso_actor_resource s B (tso_actor_op_of P B s) \<and>
      tso_actor_resource s A (tso_actor_op_of P A s) \<noteq> None \<and>
      (tso_actor_write A (tso_actor_op_of P A s) \<or>
       tso_actor_write B (tso_actor_op_of P B s))"
    using rest1 by (rule conjunct2)
  have nlocB: "\<not> tso_local_actor s B (tso_actor_op_of P B s)"
    using rest2 by (rule conjunct1)
  have rest3: "tso_actor_resource s A (tso_actor_op_of P A s) =
        tso_actor_resource s B (tso_actor_op_of P B s) \<and>
      tso_actor_resource s A (tso_actor_op_of P A s) \<noteq> None \<and>
      (tso_actor_write A (tso_actor_op_of P A s) \<or>
       tso_actor_write B (tso_actor_op_of P B s))"
    using rest2 by (rule conjunct2)
  have res: "tso_actor_resource s A (tso_actor_op_of P A s) =
      tso_actor_resource s B (tso_actor_op_of P B s)"
    using rest3 by (rule conjunct1)
  have rest4: "tso_actor_resource s A (tso_actor_op_of P A s) \<noteq> None \<and>
      (tso_actor_write A (tso_actor_op_of P A s) \<or>
       tso_actor_write B (tso_actor_op_of P B s))"
    using rest3 by (rule conjunct2)
  have some: "tso_actor_resource s A (tso_actor_op_of P A s) \<noteq> None"
    using rest4 by (rule conjunct1)
  have wr: "tso_actor_write A (tso_actor_op_of P A s) \<or>
      tso_actor_write B (tso_actor_op_of P B s)"
    using rest4 by (rule conjunct2)
  have locA: "\<not> tso_step_local P s A"
  proof (cases A)
    case (AProc p)
    obtain a where "tso_next_op P p s = Some a"
      using enA AProc by (auto simp: tso_enabled_def split: option.splits)
    then show ?thesis using nlocA AProc
      by (simp add: tso_step_local_def tso_local_actor_def tso_actor_op_of_def)
  next
    case (AFlush p)
    then show ?thesis by (simp add: tso_step_local_def)
  qed
  have locB: "\<not> tso_step_local P s B"
  proof (cases B)
    case (AProc q)
    obtain b where "tso_next_op P q s = Some b"
      using enB AProc by (auto simp: tso_enabled_def split: option.splits)
    then show ?thesis using nlocB AProc
      by (simp add: tso_step_local_def tso_local_actor_def tso_actor_op_of_def)
  next
    case (AFlush q)
    then show ?thesis by (simp add: tso_step_local_def)
  qed
  have resA: "tso_step_resource P s A = tso_actor_resource s A (tso_actor_op_of P A s)"
  proof -
    have "tso_actor_resource s A (tso_actor_op_of P A s) \<noteq> Some RLocal"
    proof (cases A)
      case (AProc p)
      obtain a where nop: "tso_next_op P p s = Some a"
        using enA AProc by (auto simp: tso_enabled_def split: option.splits)
      have "\<not> local_read s p a \<and> tso_op_resource a \<noteq> RLocal"
        using nlocA AProc nop by (simp add: tso_local_actor_def tso_actor_op_of_def)
      then show ?thesis using AProc nop
        by (simp add: tso_actor_resource_def tso_actor_op_of_def)
    next
      case (AFlush p)
      have "tbuf_of s p \<noteq> []" using enA AFlush by (auto simp: flush_enabled_iff)
      then obtain x v bs where "tbuf_of s p = (x, v) # bs" by (cases "tbuf_of s p") auto
      then show ?thesis using AFlush
        by (simp add: tso_actor_resource_def flush_var_def)
    qed
    then show ?thesis using locA some
      by (auto simp: tso_step_resource_def split: option.splits resource.splits)
  qed
  have resB: "tso_step_resource P s B = tso_actor_resource s B (tso_actor_op_of P B s)"
  proof -
    have someB: "tso_actor_resource s B (tso_actor_op_of P B s) \<noteq> None"
      using res some by simp
    have "tso_actor_resource s B (tso_actor_op_of P B s) \<noteq> Some RLocal"
    proof (cases B)
      case (AProc q)
      obtain b where nop: "tso_next_op P q s = Some b"
        using enB AProc by (auto simp: tso_enabled_def split: option.splits)
      have "\<not> local_read s q b \<and> tso_op_resource b \<noteq> RLocal"
        using nlocB AProc nop by (simp add: tso_local_actor_def tso_actor_op_of_def)
      then show ?thesis using AProc nop
        by (simp add: tso_actor_resource_def tso_actor_op_of_def)
    next
      case (AFlush q)
      have "tbuf_of s q \<noteq> []" using enB AFlush by (auto simp: flush_enabled_iff)
      then obtain x v bs where "tbuf_of s q = (x, v) # bs" by (cases "tbuf_of s q") auto
      then show ?thesis using AFlush
        by (simp add: tso_actor_resource_def flush_var_def)
    qed
    then show ?thesis using locB someB
      by (auto simp: tso_step_resource_def split: option.splits resource.splits)
  qed
  have "tso_step_resource P s A = tso_step_resource P s B"
    using resA resB res by simp
  moreover have "tso_step_resource P s A \<noteq> None"
    using resA some by simp
  moreover have "tso_step_write P s A \<or> tso_step_write P s B"
  proof -
    have someA: "tso_step_resource P s A \<noteq> None"
      using resA some by simp
    have someB: "tso_step_resource P s B \<noteq> None"
      using resB res some by simp
    show ?thesis
    proof (cases "tso_actor_write A (tso_actor_op_of P A s)")
      case True
      then have "tso_step_write P s A" using someA by (simp add: tso_step_write_def)
      then show ?thesis by simp
    next
      case False
      then have "tso_actor_write B (tso_actor_op_of P B s)" using wr by simp
      then have "tso_step_write P s B" using someB by (simp add: tso_step_write_def)
      then show ?thesis by simp
    qed
  qed
  ultimately show ?thesis
    using ne locA locB by (simp add: tso_ev_conflict_def)
qed

text \<open>
  Если два разрешённых актора независимы, их события шага не конфликтуют.
  Иначе из конфликта событий восстанавливался бы конфликт шагов.
\<close>

lemma tso_independent_imp_not_ev_conflict:
  assumes ind: "tso_independent P s A B"
    and enA: "tso_enabled P A s"
    and enB: "tso_enabled P B s"
  shows "\<not> tso_ev_conflict
      (TsoVcEvent A (tso_step_local P s A) (tso_step_resource P s A)
         (tso_step_write P s A) t vc)
      (TsoVcEvent B (tso_step_local P s B) (tso_step_resource P s B)
         (tso_step_write P s B) t' vc')"
proof
  assume conf_ev: "tso_ev_conflict
      (TsoVcEvent A (tso_step_local P s A) (tso_step_resource P s A)
         (tso_step_write P s A) t vc)
      (TsoVcEvent B (tso_step_local P s B) (tso_step_resource P s B)
         (tso_step_write P s B) t' vc')"
  have ne: "A \<noteq> B" using ind by (simp add: tso_independent_def)
  have raw: "tso_ev_actor
        (TsoVcEvent A (tso_step_local P s A) (tso_step_resource P s A)
           (tso_step_write P s A) t vc) \<noteq>
      tso_ev_actor
        (TsoVcEvent B (tso_step_local P s B) (tso_step_resource P s B)
           (tso_step_write P s B) t' vc') \<and>
      \<not> tso_ev_local
        (TsoVcEvent A (tso_step_local P s A) (tso_step_resource P s A)
           (tso_step_write P s A) t vc) \<and>
      \<not> tso_ev_local
        (TsoVcEvent B (tso_step_local P s B) (tso_step_resource P s B)
           (tso_step_write P s B) t' vc') \<and>
      tso_ev_res
        (TsoVcEvent A (tso_step_local P s A) (tso_step_resource P s A)
           (tso_step_write P s A) t vc) =
      tso_ev_res
        (TsoVcEvent B (tso_step_local P s B) (tso_step_resource P s B)
           (tso_step_write P s B) t' vc') \<and>
      tso_ev_res
        (TsoVcEvent A (tso_step_local P s A) (tso_step_resource P s A)
           (tso_step_write P s A) t vc) \<noteq> None \<and>
      (tso_ev_write
         (TsoVcEvent A (tso_step_local P s A) (tso_step_resource P s A)
            (tso_step_write P s A) t vc) \<or>
       tso_ev_write
         (TsoVcEvent B (tso_step_local P s B) (tso_step_resource P s B)
            (tso_step_write P s B) t' vc'))"
    using conf_ev[unfolded tso_ev_conflict_def] .
  have nlocA_raw: "\<not> tso_ev_local
      (TsoVcEvent A (tso_step_local P s A) (tso_step_resource P s A)
         (tso_step_write P s A) t vc)"
    using raw by (rule conjunct2[THEN conjunct1])
  have nlocA: "\<not> tso_step_local P s A" using nlocA_raw by simp
  have nlocB_raw: "\<not> tso_ev_local
      (TsoVcEvent B (tso_step_local P s B) (tso_step_resource P s B)
         (tso_step_write P s B) t' vc')"
    using raw by (rule conjunct2[THEN conjunct2, THEN conjunct1])
  have nlocB: "\<not> tso_step_local P s B" using nlocB_raw by simp
  have res_raw: "tso_ev_res
      (TsoVcEvent A (tso_step_local P s A) (tso_step_resource P s A)
         (tso_step_write P s A) t vc) =
    tso_ev_res
      (TsoVcEvent B (tso_step_local P s B) (tso_step_resource P s B)
         (tso_step_write P s B) t' vc')"
    using raw by (rule conjunct2[THEN conjunct2, THEN conjunct2, THEN conjunct1])
  have res: "tso_step_resource P s A = tso_step_resource P s B" using res_raw by simp
  have some_raw: "tso_ev_res
      (TsoVcEvent A (tso_step_local P s A) (tso_step_resource P s A)
         (tso_step_write P s A) t vc) \<noteq> None"
    using raw
    by (rule conjunct2[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1])
  have some: "tso_step_resource P s A \<noteq> None" using some_raw by simp
  have wr_raw: "tso_ev_write
      (TsoVcEvent A (tso_step_local P s A) (tso_step_resource P s A)
         (tso_step_write P s A) t vc) \<or>
    tso_ev_write
      (TsoVcEvent B (tso_step_local P s B) (tso_step_resource P s B)
         (tso_step_write P s B) t' vc')"
    using raw
    by (rule conjunct2[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2])
  have wr: "tso_step_write P s A \<or> tso_step_write P s B" using wr_raw by simp
  have locA: "\<not> tso_local_actor s A (tso_actor_op_of P A s)"
  proof (cases A)
    case (AProc p)
    obtain a where nop: "tso_next_op P p s = Some a"
      using enA AProc by (auto simp: tso_enabled_def split: option.splits)
    have "\<not> local_read s p a" using nlocA AProc nop by (simp add: tso_step_local_def)
    moreover have "tso_op_resource a \<noteq> RLocal"
    proof
      assume "tso_op_resource a = RLocal"
      then have "tso_step_resource P s A = None"
        using nlocA AProc nop
        by (simp add: tso_step_resource_def tso_actor_resource_def tso_actor_op_of_def)
      then show False using some by simp
    qed
    ultimately show ?thesis using AProc nop
      by (simp add: tso_local_actor_def tso_actor_op_of_def)
  next
    case (AFlush p)
    then show ?thesis by (simp add: tso_local_actor_def)
  qed
  have locB: "\<not> tso_local_actor s B (tso_actor_op_of P B s)"
  proof (cases B)
    case (AProc q)
    obtain b where nop: "tso_next_op P q s = Some b"
      using enB AProc by (auto simp: tso_enabled_def split: option.splits)
    have "\<not> local_read s q b" using nlocB AProc nop by (simp add: tso_step_local_def)
    moreover have "tso_op_resource b \<noteq> RLocal"
    proof
      assume "tso_op_resource b = RLocal"
      then have "tso_step_resource P s B = None"
        using nlocB AProc nop
        by (simp add: tso_step_resource_def tso_actor_resource_def tso_actor_op_of_def)
      then have "tso_step_resource P s A = None" using res by simp
      then show False using some by simp
    qed
    ultimately show ?thesis using AProc nop
      by (simp add: tso_local_actor_def tso_actor_op_of_def)
  next
    case (AFlush q)
    then show ?thesis by (simp add: tso_local_actor_def)
  qed
  have ra: "tso_actor_resource s A (tso_actor_op_of P A s) = tso_step_resource P s A"
  proof -
    have nloc: "\<not> tso_step_local P s A" by (rule nlocA)
    have "tso_actor_resource s A (tso_actor_op_of P A s) \<noteq> Some RLocal"
    proof (cases A)
      case (AProc p)
      obtain a where nop: "tso_next_op P p s = Some a"
        using enA AProc by (auto simp: tso_enabled_def split: option.splits)
      have "tso_op_resource a \<noteq> RLocal"
      proof
        assume "tso_op_resource a = RLocal"
        then have "tso_step_resource P s A = None"
          using nloc AProc nop
          by (simp add: tso_step_resource_def tso_actor_resource_def tso_actor_op_of_def)
        then show False using some by simp
      qed
      then show ?thesis using AProc nop
        by (simp add: tso_actor_resource_def tso_actor_op_of_def)
    next
      case (AFlush p)
      then show ?thesis using some nloc
        by (auto simp: tso_step_resource_def tso_actor_resource_def
              split: option.splits resource.splits)
    qed
    then show ?thesis using nloc
      by (auto simp: tso_step_resource_def split: option.splits resource.splits)
  qed
  have rb: "tso_actor_resource s B (tso_actor_op_of P B s) = tso_step_resource P s B"
  proof -
    have nloc: "\<not> tso_step_local P s B" by (rule nlocB)
    have "tso_actor_resource s B (tso_actor_op_of P B s) \<noteq> Some RLocal"
    proof (cases B)
      case (AProc q)
      obtain b where nop: "tso_next_op P q s = Some b"
        using enB AProc by (auto simp: tso_enabled_def split: option.splits)
      have "tso_op_resource b \<noteq> RLocal"
      proof
        assume "tso_op_resource b = RLocal"
        then have "tso_step_resource P s B = None"
          using nloc AProc nop
          by (simp add: tso_step_resource_def tso_actor_resource_def tso_actor_op_of_def)
        then have "tso_step_resource P s A = None" using res by simp
        then show False using some by simp
      qed
      then show ?thesis using AProc nop
        by (simp add: tso_actor_resource_def tso_actor_op_of_def)
    next
      case (AFlush q)
      then show ?thesis using some res nloc
        by (auto simp: tso_step_resource_def tso_actor_resource_def
              split: option.splits resource.splits)
    qed
    then show ?thesis using nloc
      by (auto simp: tso_step_resource_def split: option.splits resource.splits)
  qed
  have same: "tso_actor_resource s A (tso_actor_op_of P A s) =
      tso_actor_resource s B (tso_actor_op_of P B s)"
    using ra rb res by simp
  have someA: "tso_actor_resource s A (tso_actor_op_of P A s) \<noteq> None"
    using ra some by simp
  have wrA: "tso_actor_write A (tso_actor_op_of P A s) \<or>
      tso_actor_write B (tso_actor_op_of P B s)"
  proof (cases "tso_step_write P s A")
    case True
    then have "tso_actor_write A (tso_actor_op_of P A s)"
      by (simp add: tso_step_write_def)
    then show ?thesis by simp
  next
    case False
    then have "tso_step_write P s B" using wr by simp
    then have "tso_actor_write B (tso_actor_op_of P B s)"
      by (simp add: tso_step_write_def)
    then show ?thesis by simp
  qed
  have "tso_conflict P s A B"
    unfolding tso_conflict_def
    using ne locA locB same someA wrA by blast
  then show False using ind by (simp add: tso_independent_def)
qed

text \<open>
  Первое событие воспроизведения имеет в компоненте своего ранга время
  шага. Событие всегда видит само себя по собственной компоненте часов.
\<close>

lemma tso_clock_step_sees_self:
  assumes "tso_replay P s C d (actor # w) = Some (es, s', C')"
  shows "tso_ev_vc (es ! 0) (tso_actor_rank P actor) = Suc d"
proof -
  obtain s1 C1 vc es1 where
    es: "es = TsoVcEvent actor (tso_step_local P s actor)
            (tso_step_resource P s actor) (tso_step_write P s actor) (Suc d) vc # es1"
    and clk: "tso_clock_step P s actor (Suc d) C = (C1, vc)"
    using assms by (auto split: option.splits prod.splits)
  have "snd (tso_clock_step P s actor (Suc d) C) = vc" using clk by simp
  then have "vc (tso_actor_rank P actor) = Suc d"
    using tso_clock_step_time[where P = P and s = s and actor = actor and t = "Suc d" and C = C]
    by simp
  then show ?thesis using es by simp
qed

section \<open>Примеры воспроизведения\<close>

text \<open>
  Начальные записи примера store buffering успешно воспроизводятся с
  часами.
\<close>

lemma prog_tso_clock_sb_replay:
  "tso_replay0 prog_tso_sb_writes initial_tso_state [AProc 0, AProc 1] \<noteq> None"
proof -
  have run: "tso_run prog_tso_sb_writes initial_tso_state [AProc 0, AProc 1] \<noteq> None"
    by (simp add: prog_tso_sb_writes_def initial_tso_state_def tso_step_def
          tso_next_op_def tso_enabled_op.simps op_wf_def)
  then obtain s' where "tso_run prog_tso_sb_writes initial_tso_state [AProc 0, AProc 1] = Some s'"
    by auto
  then obtain es C' where
    "tso_replay prog_tso_sb_writes initial_tso_state tso_clock0 0 [AProc 0, AProc 1] =
       Some (es, s', C')"
    using tso_run_replay by blast
  then show ?thesis by (simp add: tso_replay0_def)
qed

text \<open>
  Трасса конфликтующих сбросов успешно воспроизводится с часами.
\<close>

lemma prog_tso_clock_conflict_replay:
  "tso_replay0 prog_tso_conflict_flushes initial_tso_state
     [AProc 0, AProc 1, AFlush 0, AFlush 1] \<noteq> None"
proof -
  have run: "tso_run prog_tso_conflict_flushes initial_tso_state
      [AProc 0, AProc 1, AFlush 0, AFlush 1] \<noteq> None"
    by (simp add: prog_tso_conflict_flushes_def initial_tso_state_def tso_step_def
          tso_next_op_def tso_enabled_op.simps op_wf_def tso_flush_def)
  then obtain s' where
    "tso_run prog_tso_conflict_flushes initial_tso_state
       [AProc 0, AProc 1, AFlush 0, AFlush 1] = Some s'"
    by auto
  then obtain es C' where
    "tso_replay prog_tso_conflict_flushes initial_tso_state tso_clock0 0
       [AProc 0, AProc 1, AFlush 0, AFlush 1] = Some (es, s', C')"
    using tso_run_replay by blast
  then show ?thesis by (simp add: tso_replay0_def)
qed

end
