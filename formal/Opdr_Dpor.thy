theory Opdr_Dpor
  imports Opdr_Clocks Opdr_Sleep
begin

text \<open>
  Classical DPOR for the acyclic sequential-consistency fragment.
  A race is a conflicting pair of events of different processes with no
  intermediate event that happens-before connects to both. Vector clocks
  decide happens-before, sleep sets discard equivalent postponed branches,
  and a backtrack set records the first process of each reversal sequence.
  Wakeup trees and source sets belong to the next stage.
\<close>

text \<open>
  Эта теория собирает классический DPOR для ациклического фрагмента
  последовательной согласованности. Сначала из повтора с часами извлекаются
  свойства событий. Затем гонка определяется через конфликт без
  промежуточного happens-before и проверяется по часам. Последовательность
  разворота собирает процессы, не зависящие от выбранного события.
  Отдельно описывается следующая гонка с ещё не исполненной операцией.
  Множество backtrack получает первый процесс разворота, а sleep-множество
  отбрасывает уже представленные продолжения. Перестановка соседних
  независимых шагов связывает отсутствие happens-before с эквивалентностью
  трасс. Для программ без переходов доказана ограниченность длины исполнения.
  В конце разобраны примеры гонки и независимости.
\<close>

section \<open>Свойства повторного исполнения\<close>

text \<open>
  Если \<open>replay0\<close> вернул список событий, то полный повтор с нулевых часов
  тоже успешен и даёт тот же список. Лемма позволяет переносить свойства
  \<open>replay\<close> на форму, которой пользуется DPOR.
\<close>

lemma replay0_some_replay:
  assumes "replay0 P s w = Some es"
  shows "\<exists>s' C'. replay P s clock0 0 w = Some (es, s', C')"
proof (cases "replay P s clock0 0 w")
  case None
  then show ?thesis using assms by (simp add: replay0_def)
next
  case (Some triple)
  then obtain s' C' where "replay P s clock0 0 w = Some (es, s', C')"
    using assms by (cases triple) (auto simp: replay0_def)
  then show ?thesis by blast
qed

text \<open>
  Успешный \<open>replay0\<close> влечёт успешное исполнение того же списка процессов.
  Часы не меняют допустимость трассы.
\<close>

lemma replay0_run:
  assumes "replay0 P s w = Some es"
  shows "\<exists>s'. run P s w = Some s'"
proof -
  obtain s' C' where "replay P s clock0 0 w = Some (es, s', C')"
    using replay0_some_replay[OF assms] by blast
  then have "run P s w = Some s'" by (rule replay_run)
  then show ?thesis by blast
qed

text \<open>
  Длина списка событий равна длине повторённого списка процессов.
  Поэтому индексы событий совпадают с индексами шагов.
\<close>

lemma replay0_length:
  assumes "replay0 P s w = Some es"
  shows "length es = length w"
proof -
  obtain s' C' where "replay P s clock0 0 w = Some (es, s', C')"
    using replay0_some_replay[OF assms] by blast
  then show ?thesis by (rule replay_length)
qed

text \<open>
  На успешном повторе шаг с индексом \<open>i\<close> имеет процесс из списка, исполняет
  следующую операцию этого процесса в состоянии после префикса, и эта
  операция разрешена. Лемма связывает аннотированное событие с семантикой
  конкретного шага.
\<close>

lemma replay_nth_step:
  assumes rep: "replay P s C d w = Some (es, sf, C')"
    and i: "i < length w"
  shows "\<exists>spre.
           run P s (take i w) = Some spre \<and>
           ev_pid (es ! i) = w ! i \<and>
           next_op P (w ! i) spre = Some (ev_op (es ! i)) \<and>
           enabled P (w ! i) spre"
  using rep i
proof (induct w arbitrary: s C d es sf C' i)
  case Nil
  then show ?case by simp
next
  case (Cons p ps)
  obtain a C1 vc es' where
      nxt: "next_op P p s = Some a"
    and en: "enabled_op P p a s"
    and rest: "replay P (exec_op p a s) C1 (Suc d) ps = Some (es', sf, C')"
    and es: "es = VcEvent p a (Suc d) vc # es'"
    using Cons.prems by (auto split: option.splits prod.splits if_splits)
  show ?case
  proof (cases i)
    case 0
    have "enabled P p s" using nxt en by (simp add: enabled_def)
    then show ?thesis using 0 es nxt by auto
  next
    case (Suc i')
    have i': "i' < length ps" using Cons.prems Suc by simp
    obtain spre where
        run_pre: "run P (exec_op p a s) (take i' ps) = Some spre"
      and pid: "ev_pid (es' ! i') = ps ! i'"
      and np: "next_op P (ps ! i') spre = Some (ev_op (es' ! i'))"
      and en': "enabled P (ps ! i') spre"
      using Cons.hyps[OF rest i'] by blast
    have step0: "step P p s = Some (exec_op p a s)"
      using nxt en by (simp add: step_def)
    have "run P s (take (Suc i') (p # ps)) = Some spre"
      using step0 run_pre by simp
    moreover have "ev_pid (es ! Suc i') = (p # ps) ! Suc i'"
      using es pid by simp
    moreover have "next_op P ((p # ps) ! Suc i') spre = Some (ev_op (es ! Suc i'))"
      using es np by simp
    moreover have "enabled P ((p # ps) ! Suc i') spre"
      using en' by simp
    ultimately show ?thesis using Suc by blast
  qed
qed

text \<open>
  Процесс события с индексом \<open>i\<close> совпадает с процессом на той же позиции
  повторённого списка. Это нужно, чтобы говорить о гонке в терминах трассы.
\<close>

lemma replay0_nth_pid:
  assumes "replay0 P s w = Some es" and "i < length w"
  shows "ev_pid (es ! i) = w ! i"
proof -
  obtain s' C' where rep: "replay P s clock0 0 w = Some (es, s', C')"
    using replay0_some_replay[OF assms(1)] by blast
  obtain spre where "ev_pid (es ! i) = w ! i"
    using replay_nth_step[OF rep assms(2)] by blast
  then show ?thesis .
qed

text \<open>
  На успешном \<open>replay0\<close> наблюдение по часам совпадает с happens-before.
  Это прямое следствие характеризации часов и основа проверки гонок.
\<close>

lemma sees_iff_hb_replay0:
  assumes r0: "replay0 P s w = Some es"
    and ij: "i < j" and j: "j < length es"
  shows "sees es j i \<longleftrightarrow> hb es i j"
proof -
  have i: "i < length es" using ij j by simp
  show ?thesis by (rule replay0_clocks_characterize_hb[OF r0 i j ij])
qed

text \<open>
  Если более раннее событие не happens-before более позднего, то процессы
  различны и операции независимы. Иначе программный порядок или конфликт
  сразу дали бы happens-before. Лемма нужна для перестановки независимых шагов.
\<close>

lemma not_hb_imp_independent_events:
  assumes ij: "i < j" and j: "j < length es" and nhb: "\<not> hb es i j"
  shows "ev_pid (es ! i) \<noteq> ev_pid (es ! j) \<and>
         independent_ops (ev_op (es ! i)) (ev_op (es ! j))"
proof -
  have pid: "ev_pid (es ! i) \<noteq> ev_pid (es ! j)"
  proof
    assume pid_eq: "ev_pid (es ! i) = ev_pid (es ! j)"
    have "hb es i j" by (rule hb_po[OF ij j pid_eq])
    with nhb show False by simp
  qed
  have "\<not> conflict (ev_op (es ! i)) (ev_op (es ! j))"
  proof
    assume cf: "conflict (ev_op (es ! i)) (ev_op (es ! j))"
    have "hb es i j" by (rule hb_cf[OF ij j pid cf])
    with nhb show False by simp
  qed
  then show ?thesis using pid by (simp add: independent_ops_def)
qed

section \<open>Гонки и проверка по часам\<close>

text \<open>
  Гонка — пара событий разных процессов, которые конфликтуют, и между
  которыми нет события, связанного happens-before с обоими. Такая пара
  задаёт неупорядоченный конфликт: его порядок можно обратить, получив
  другую трассу того же класса.
\<close>

definition races :: "vc_event list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "races es i j \<longleftrightarrow>
     i < j \<and> j < length es \<and>
     ev_pid (es ! i) \<noteq> ev_pid (es ! j) \<and>
     conflict (ev_op (es ! i)) (ev_op (es ! j)) \<and>
     (\<nexists>k. i < k \<and> k < j \<and> hb es i k \<and> hb es k j)"

text \<open>Следующие леммы извлекают отдельные условия определения гонки. Они нужны, чтобы пользоваться границами, конфликтом, различием процессов и отсутствием промежуточного события по отдельности.\<close>

text \<open>Индексы гонки строго возрастают и лежат внутри списка событий.\<close>
lemma races_bounds:
  "races es i j \<Longrightarrow> i < j \<and> j < length es"
  by (simp add: races_def)

text \<open>Операции гонки конфликтуют.\<close>
lemma races_imp_conflict:
  "races es i j \<Longrightarrow> conflict (ev_op (es ! i)) (ev_op (es ! j))"
  by (simp add: races_def)

text \<open>События гонки принадлежат разным процессам.\<close>
lemma races_imp_diff_pid:
  "races es i j \<Longrightarrow> ev_pid (es ! i) \<noteq> ev_pid (es ! j)"
  by (simp add: races_def)

text \<open>Гонка влечёт happens-before: конфликт разных процессов задаёт порядок.\<close>
lemma races_imp_hb:
  "races es i j \<Longrightarrow> hb es i j"
  by (auto simp: races_def intro: hb_cf)

text \<open>Между событиями гонки нет промежуточного события, связанного с обоими.\<close>
lemma races_no_intermediate:
  assumes "races es i j" and "i < k" and "k < j"
  shows "\<not> (hb es i k \<and> hb es k j)"
  using assms by (auto simp: races_def)

text \<open>
  Соседние конфликтующие события разных процессов образуют гонку: между
  ними нет места для промежуточного события. Это типичный источник гонки
  на соседних шагах.
\<close>

lemma consecutive_conflict_races:
  assumes j: "Suc i < length es"
    and pid: "ev_pid (es ! i) \<noteq> ev_pid (es ! Suc i)"
    and cf: "conflict (ev_op (es ! i)) (ev_op (es ! Suc i))"
  shows "races es i (Suc i)"
  using j pid cf by (auto simp: races_def)

text \<open>
  Если между событиями гонки есть более позднее событие, конфликтующее с
  первым, то это промежуточное событие не может happens-before второго.
  Иначе оно связало бы оба конца гонки. Так более поздний конфликт
  закрывает прежнюю открытую гонку.
\<close>

lemma later_conflict_closes_race:
  assumes race: "races es i j"
    and ik: "i < k" and kj: "k < j"
    and cf: "conflict (ev_op (es ! i)) (ev_op (es ! k))"
  shows "\<not> hb es k j"
proof
  assume hbk: "hb es k j"
  have "j < length es" using race by (simp add: races_def)
  have klen: "k < length es" using kj \<open>j < length es\<close> by simp
  have "hb es i k"
  proof (cases "ev_pid (es ! i) = ev_pid (es ! k)")
    case True
    then show ?thesis by (rule hb_po[OF ik klen])
  next
    case pid_diff: False
    show ?thesis by (rule hb_cf[OF ik klen pid_diff cf])
  qed
  then show False using hbk races_no_intermediate[OF race ik kj] by blast
qed

text \<open>
  Та же гонка, но отсутствие промежуточного события проверяется по часам:
  нет \<open>k\<close> между \<open>i\<close> и \<open>j\<close>, для которого \<open>k\<close> видит \<open>i\<close> и \<open>j\<close> видит \<open>k\<close>.
  Это вычислимая форма, которой пользуется проверщик.
\<close>

definition clock_races :: "vc_event list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "clock_races es i j \<longleftrightarrow>
     i < j \<and> j < length es \<and>
     ev_pid (es ! i) \<noteq> ev_pid (es ! j) \<and>
     conflict (ev_op (es ! i)) (ev_op (es ! j)) \<and>
     (\<nexists>k. i < k \<and> k < j \<and> sees es k i \<and> sees es j k)"

text \<open>
  На успешном \<open>replay0\<close> семантическая гонка совпадает с гонкой по часам.
  Совпадение следует из того, что \<open>sees\<close> характеризует \<open>hb\<close>.
\<close>

theorem races_iff_clock_races:
  assumes r0: "replay0 P s w = Some es"
  shows "races es i j \<longleftrightarrow> clock_races es i j"
proof
  assume race: "races es i j"
  have ij: "i < j" and j: "j < length es" using race by (simp_all add: races_def)
  have "\<nexists>k. i < k \<and> k < j \<and> sees es k i \<and> sees es j k"
  proof
    assume "\<exists>k. i < k \<and> k < j \<and> sees es k i \<and> sees es j k"
    then obtain k where ik: "i < k" and kj: "k < j"
      and ski: "sees es k i" and sjk: "sees es j k"
      by blast
    have "k < length es" using kj j by simp
    have "hb es i k" using sees_iff_hb_replay0[OF r0 ik \<open>k < length es\<close>] ski by simp
    moreover have "hb es k j" using sees_iff_hb_replay0[OF r0 kj j] sjk by simp
    ultimately show False using races_no_intermediate[OF race ik kj] by blast
  qed
  then show "clock_races es i j" using race by (simp add: races_def clock_races_def)
next
  assume cr: "clock_races es i j"
  have ij: "i < j" and j: "j < length es" using cr by (simp_all add: clock_races_def)
  have "\<nexists>k. i < k \<and> k < j \<and> hb es i k \<and> hb es k j"
  proof
    assume "\<exists>k. i < k \<and> k < j \<and> hb es i k \<and> hb es k j"
    then obtain k where ik: "i < k" and kj: "k < j"
      and hik: "hb es i k" and hkj: "hb es k j"
      by blast
    have "k < length es" using kj j by simp
    have "sees es k i" using sees_iff_hb_replay0[OF r0 ik \<open>k < length es\<close>] hik by simp
    moreover have "sees es j k" using sees_iff_hb_replay0[OF r0 kj j] hkj by simp
    ultimately show False using cr ik kj by (auto simp: clock_races_def)
  qed
  then show "races es i j" using cr by (simp add: races_def clock_races_def)
qed

section \<open>Последовательности разворота\<close>

text \<open>
  Индексы событий после \<open>i\<close>, для которых событие \<open>i\<close> не предшествует
  по happens-before. Из них строится последовательность разворота гонки.
\<close>

definition notdep_indices :: "vc_event list \<Rightarrow> nat \<Rightarrow> nat list" where
  "notdep_indices es i =
     filter (\<lambda>k. i < k \<and> \<not> hb es i k) [0..<length es]"

text \<open>
  Последовательность разворота: процессы событий, которым \<open>i\<close> не
  предшествует по happens-before, в порядке исполнения, и в конце процесс
  \<open>q\<close> новой конфликтующей операции. Первый процесс этой последовательности
  добавляется в backtrack.
\<close>

definition reversal_seq :: "vc_event list \<Rightarrow> nat \<Rightarrow> pid \<Rightarrow> pid list" where
  "reversal_seq es i q =
     map (\<lambda>k. ev_pid (es ! k)) (notdep_indices es i) @ [q]"

text \<open>
  Те же индексы, но отсутствие happens-before проверяется часами:
  событие \<open>k\<close> не видит событие \<open>i\<close>.
\<close>

definition clock_notdep_indices :: "vc_event list \<Rightarrow> nat \<Rightarrow> nat list" where
  "clock_notdep_indices es i =
     filter (\<lambda>k. i < k \<and> \<not> sees es k i) [0..<length es]"

text \<open>
  Последовательность разворота, построенная по часовым индексам, для которых
  более раннее событие не видно по часам. Это форма, которую может вычислить
  проверщик.
\<close>

definition clock_reversal_seq :: "vc_event list \<Rightarrow> nat \<Rightarrow> pid \<Rightarrow> pid list" where
  "clock_reversal_seq es i q =
     map (\<lambda>k. ev_pid (es ! k)) (clock_notdep_indices es i) @ [q]"

text \<open>
  Индекс из \<open>notdep_indices\<close> лежит после \<open>i\<close>, внутри списка, и событие \<open>i\<close>
  не happens-before него.
\<close>

lemma notdep_indices_bounds:
  assumes "k \<in> set (notdep_indices es i)"
  shows "i < k \<and> k < length es \<and> \<not> hb es i k"
  using assms by (auto simp: notdep_indices_def)

text \<open>
  Событие из \<open>notdep_indices\<close> независимо от события \<open>i\<close> как шаг: процессы
  различны и операции независимы. Это следует из отсутствия happens-before.
\<close>

lemma notdep_event_independent:
  assumes "k \<in> set (notdep_indices es i)"
  shows "independent_steps (ev_pid (es ! i)) (ev_op (es ! i))
           (ev_pid (es ! k)) (ev_op (es ! k))"
proof -
  have b: "i < k \<and> k < length es \<and> \<not> hb es i k"
    by (rule notdep_indices_bounds[OF assms])
  then have "ev_pid (es ! i) \<noteq> ev_pid (es ! k) \<and>
             independent_ops (ev_op (es ! i)) (ev_op (es ! k))"
    by (intro not_hb_imp_independent_events) auto
  then show ?thesis by (simp add: independent_steps_def)
qed

text \<open>
  На успешном \<open>replay0\<close> часовой список индексов без happens-before совпадает
  с семантическим. Снова используется характеризация \<open>hb\<close> часами.
\<close>

lemma clock_notdep_indices_eq:
  assumes r0: "replay0 P s w = Some es" and i: "i < length es"
  shows "clock_notdep_indices es i = notdep_indices es i"
proof -
  have eq: "\<And>k. k < length es \<Longrightarrow> (i < k \<and> \<not> sees es k i) \<longleftrightarrow> (i < k \<and> \<not> hb es i k)"
  proof -
    fix k assume "k < length es"
    show "(i < k \<and> \<not> sees es k i) \<longleftrightarrow> (i < k \<and> \<not> hb es i k)"
    proof (cases "i < k")
      case True
      then show ?thesis using sees_iff_hb_replay0[OF r0 True \<open>k < length es\<close>] by simp
    next
      case False
      then show ?thesis by simp
    qed
  qed
  show ?thesis
    unfolding clock_notdep_indices_def notdep_indices_def
    by (rule filter_cong) (auto simp: eq)
qed

text \<open>
  На успешном \<open>replay0\<close> часовая последовательность разворота совпадает с
  семантической. Поэтому проверщик может строить разворот по часам.
\<close>

theorem clock_reversal_seq_eq:
  assumes "replay0 P s w = Some es" and "i < length es"
  shows "clock_reversal_seq es i q = reversal_seq es i q"
  using clock_notdep_indices_eq[OF assms] by (simp add: clock_reversal_seq_def reversal_seq_def)

text \<open>Последовательность разворота непуста: в конце всегда стоит процесс \<open>q\<close>.\<close>
lemma reversal_seq_nonempty:
  "reversal_seq es i q \<noteq> []"
  by (simp add: reversal_seq_def)

text \<open>Последний элемент последовательности разворота — процесс \<open>q\<close> новой операции.\<close>
lemma reversal_seq_last:
  "last (reversal_seq es i q) = q"
  by (simp add: reversal_seq_def)

section \<open>Следующая гонка\<close>

text \<open>
  Событие \<open>i\<close> закрыто более поздним конфликтом, если после него есть
  конфликтующее событие. Тогда \<open>i\<close> уже не образует открытую следующую гонку
  с новой операцией.
\<close>

definition closed_by_later_conflict :: "vc_event list \<Rightarrow> nat \<Rightarrow> bool" where
  "closed_by_later_conflict es i \<longleftrightarrow>
     (\<exists>k. i < k \<and> k < length es \<and> conflict (ev_op (es ! i)) (ev_op (es ! k)))"

text \<open>
  Событие \<open>i\<close> образует следующую гонку с ещё не исполненной операцией \<open>a\<close>
  процесса \<open>q\<close>, если процессы различны, операции конфликтуют, событие не
  закрыто более поздним конфликтом, и после \<open>i\<close> нет события процесса \<open>q\<close>,
  которое happens-before зависело бы от \<open>i\<close>. Такая гонка требует разворота
  в текущей точке поиска.
\<close>

definition next_race :: "vc_event list \<Rightarrow> nat \<Rightarrow> pid \<Rightarrow> op \<Rightarrow> bool" where
  "next_race es i q a \<longleftrightarrow>
     i < length es \<and>
     ev_pid (es ! i) \<noteq> q \<and>
     conflict (ev_op (es ! i)) a \<and>
     \<not> closed_by_later_conflict es i \<and>
     (\<nexists>m. i < m \<and> m < length es \<and> ev_pid (es ! m) = q \<and> hb es i m)"

text \<open>
  Следующая гонка возможна только для события, ещё не закрытого более
  поздним конфликтом.
\<close>

lemma next_race_open:
  "next_race es i q a \<Longrightarrow> \<not> closed_by_later_conflict es i"
  by (simp add: next_race_def)

text \<open>
  Если событие закрыто более поздним конфликтом, оно не образует следующую
  гонку ни с какой операцией.
\<close>

lemma later_conflict_not_next_race:
  assumes "closed_by_later_conflict es i"
  shows "\<not> next_race es i q a"
  using assms by (simp add: next_race_def)

text \<open>
  Часовая форма закрытия: более позднее конфликтующее событие видит
  событие \<open>i\<close>. На корректных часах это совпадает с семантическим закрытием.
\<close>

definition clock_closed_by_later_conflict :: "vc_event list \<Rightarrow> nat \<Rightarrow> bool" where
  "clock_closed_by_later_conflict es i \<longleftrightarrow>
     (\<exists>k. i < k \<and> k < length es \<and>
          conflict (ev_op (es ! i)) (ev_op (es ! k)) \<and>
          sees es k i)"

text \<open>
  Часовая форма следующей гонки: закрытие и зависимость процесса \<open>q\<close>
  проверяются предикатом \<open>sees\<close>.
\<close>

definition clock_next_race :: "vc_event list \<Rightarrow> nat \<Rightarrow> pid \<Rightarrow> op \<Rightarrow> bool" where
  "clock_next_race es i q a \<longleftrightarrow>
     i < length es \<and>
     ev_pid (es ! i) \<noteq> q \<and>
     conflict (ev_op (es ! i)) a \<and>
     \<not> clock_closed_by_later_conflict es i \<and>
     (\<nexists>m. i < m \<and> m < length es \<and> ev_pid (es ! m) = q \<and> sees es m i)"

text \<open>
  На успешном \<open>replay0\<close> более позднее конфликтующее событие видит раннее.
  Конфликт даёт happens-before, а часы его наблюдают.
\<close>

lemma closed_conflict_sees:
  assumes r0: "replay0 P s w = Some es"
    and ik: "i < k" and k: "k < length es"
    and cf: "conflict (ev_op (es ! i)) (ev_op (es ! k))"
  shows "sees es k i"
proof (cases "ev_pid (es ! i) = ev_pid (es ! k)")
  case True
  have "hb es i k" by (rule hb_po[OF ik k True])
  then show ?thesis using sees_iff_hb_replay0[OF r0 ik k] by simp
next
  case False
  have "hb es i k" by (rule hb_cf[OF ik k False cf])
  then show ?thesis using sees_iff_hb_replay0[OF r0 ik k] by simp
qed

text \<open>На успешном \<open>replay0\<close> семантическое закрытие совпадает с часовым.\<close>
theorem closed_iff_clock_closed:
  assumes r0: "replay0 P s w = Some es"
  shows "closed_by_later_conflict es i \<longleftrightarrow> clock_closed_by_later_conflict es i"
proof
  assume "closed_by_later_conflict es i"
  then obtain k where ik: "i < k" and k: "k < length es"
    and cf: "conflict (ev_op (es ! i)) (ev_op (es ! k))"
    by (auto simp: closed_by_later_conflict_def)
  have "sees es k i" by (rule closed_conflict_sees[OF r0 ik k cf])
  then show "clock_closed_by_later_conflict es i"
    using ik k cf by (auto simp: clock_closed_by_later_conflict_def)
next
  assume "clock_closed_by_later_conflict es i"
  then show "closed_by_later_conflict es i"
    by (auto simp: closed_by_later_conflict_def clock_closed_by_later_conflict_def)
qed

text \<open>
  На успешном \<open>replay0\<close> следующая гонка совпадает с часовой следующей
  гонкой. Проверщик может искать такие гонки по часам.
\<close>

theorem next_race_iff_clock_next_race:
  assumes r0: "replay0 P s w = Some es"
  shows "next_race es i q a \<longleftrightarrow> clock_next_race es i q a"
proof
  assume nr: "next_race es i q a"
  have i: "i < length es" using nr by (simp add: next_race_def)
  have "\<not> clock_closed_by_later_conflict es i"
    using nr closed_iff_clock_closed[OF r0] by (simp add: next_race_def)
  moreover have "\<nexists>m. i < m \<and> m < length es \<and> ev_pid (es ! m) = q \<and> sees es m i"
  proof
    assume "\<exists>m. i < m \<and> m < length es \<and> ev_pid (es ! m) = q \<and> sees es m i"
    then obtain m where im: "i < m" and m: "m < length es"
      and pid: "ev_pid (es ! m) = q" and sm: "sees es m i"
      by blast
    have "hb es i m" using sees_iff_hb_replay0[OF r0 im m] sm by simp
    then show False using nr im m pid by (auto simp: next_race_def)
  qed
  ultimately show "clock_next_race es i q a" using nr by (simp add: next_race_def clock_next_race_def)
next
  assume cr: "clock_next_race es i q a"
  have "\<not> closed_by_later_conflict es i"
    using cr closed_iff_clock_closed[OF r0] by (simp add: clock_next_race_def)
  moreover have "\<nexists>m. i < m \<and> m < length es \<and> ev_pid (es ! m) = q \<and> hb es i m"
  proof
    assume "\<exists>m. i < m \<and> m < length es \<and> ev_pid (es ! m) = q \<and> hb es i m"
    then obtain m where im: "i < m" and m: "m < length es"
      and pid: "ev_pid (es ! m) = q" and hm: "hb es i m"
      by blast
    have "sees es m i" using sees_iff_hb_replay0[OF r0 im m] hm by simp
    then show False using cr im m pid by (auto simp: clock_next_race_def)
  qed
  ultimately show "next_race es i q a" using cr by (simp add: next_race_def clock_next_race_def)
qed

section \<open>Backtrack и sleep-множества\<close>

text \<open>
  Добавление в множество backtrack: если последовательность разворота
  непуста, её первый процесс вставляется в множество точки \<open>d\<close>. Пустая
  последовательность множество не меняет. Так поиск запоминает ветвь,
  которую нужно исследовать после разворота.
\<close>

definition backtrack_add :: "(nat \<Rightarrow> pid set) \<Rightarrow> nat \<Rightarrow> pid list \<Rightarrow> nat \<Rightarrow> pid set" where
  "backtrack_add bt d seq =
     (case seq of
        [] \<Rightarrow> bt
      | p # _ \<Rightarrow> (bt(d := insert p (bt d))))"

text \<open>
  Если последовательность начинается с процесса \<open>p\<close>, то после добавления
  \<open>p\<close> принадлежит backtrack точки \<open>d\<close>.
\<close>

lemma backtrack_add_head:
  assumes "seq = p # rest"
  shows "p \<in> backtrack_add bt d seq d"
  using assms by (simp add: backtrack_add_def)

text \<open>Первый процесс последовательности разворота попадает в backtrack точки \<open>i\<close>.\<close>
lemma backtrack_add_reversal:
  "hd (reversal_seq es i q) \<in> backtrack_add bt i (reversal_seq es i q) i"
  by (simp add: backtrack_add_def reversal_seq_def split: list.splits)

text \<open>
  После исследования процесса \<open>p\<close> он принадлежит sleep-множеству, в которое
  его только что вставили. Это техническое включение для обновления sleep.
\<close>

lemma sleep_after_explore:
  "p \<in> insert p Sleep"
  by simp

text \<open>
  Если после исполнения \<open>w\<close> процесс \<open>q\<close> остаётся в sleep-множестве после
  шага \<open>p\<close>, и оба процесса разрешены, то продолжения \<open>p\<close> затем \<open>q\<close> и
  \<open>q\<close> затем \<open>p\<close> эквивалентны. Sleep сохраняет \<open>q\<close> только когда его шаг
  независим от шага \<open>p\<close>, поэтому отложенная ветвь уже представлена.
\<close>

theorem sleep_postponed_race_irrelevant:
  assumes run_w: "run P s0 w = Some s"
    and sleep: "q \<in> sleep_update P s a Sleep"
    and np: "next_op P p s = Some a"
    and nq: "next_op P q s = Some b"
    and pq: "p \<noteq> q"
    and enp: "enabled P p s"
    and enq: "enabled P q s"
  shows "trace_equiv P s0 (w @ [p, q]) (w @ [q, p])"
  using sleep_postponed_continuation[OF run_w sleep np nq pq enp enq, where v = "[]"]
  by simp

section \<open>Перестановка независимых шагов\<close>

text \<open>
  Если независимая операция \<open>b\<close> разрешена после исполнения \<open>a\<close>, то она была
  разрешена и до этого. Независимость не даёт \<open>a\<close> изменить мьютекс операции
  \<open>b\<close>, а остальные операции разрешены всегда, когда корректны.
\<close>

lemma enabled_op_frame_back:
  assumes ind: "independent_ops a b"
    and en: "enabled_op P q b (exec_op p a s)"
  shows "enabled_op P q b s"
proof (cases b)
  case (Lock m)
  have "owner_of (exec_op p a s) m = None"
    using en Lock by simp
  have "resource_of a \<noteq> RMutex m"
    using ind Lock independent_mutex_untouched by simp
  then have "owner_of s m = None"
    using \<open>owner_of (exec_op p a s) m = None\<close> by (simp add: exec_frame_owner)
  with Lock en show ?thesis by simp
next
  case (Unlock m)
  have "owner_of (exec_op p a s) m = Some q"
    using en Unlock by simp
  have "resource_of a \<noteq> RMutex m"
    using ind Unlock independent_mutex_untouched by simp
  then have "owner_of s m = Some q"
    using \<open>owner_of (exec_op p a s) m = Some q\<close> by (simp add: exec_frame_owner)
  with Unlock en show ?thesis by simp
next
  case (Read x r)
  then show ?thesis using en by simp
next
  case (WriteConst x v)
  then show ?thesis using en by simp
next
  case (WriteRegAdd x r d)
  then show ?thesis using en by simp
next
  case (Cas x e n r)
  then show ?thesis using en by simp
next
  case (JumpIfZero r t)
  then show ?thesis using en by simp
next
  case Fence
  then show ?thesis using en by simp
qed

text \<open>
  Если процесс \<open>q\<close> разрешён после независимого шага другого процесса, то
  он был разрешён и до этого шага. Это нужно, чтобы переставить соседние
  независимые шаги: оба должны быть разрешены в общем исходном состоянии.
\<close>

lemma enabled_frame_back:
  assumes qp: "q \<noteq> p"
    and ind: "independent_ops a b"
    and np: "next_op P p s = Some a"
    and nq: "next_op P q s = Some b"
    and enq: "enabled P q (exec_op p a s)"
  shows "enabled P q s"
proof -
  have nq': "next_op P q (exec_op p a s) = Some b"
    using qp nq by (simp add: next_op_frame)
  have "enabled_op P q b (exec_op p a s)"
    using enq nq' by (simp add: enabled_def)
  then have "enabled_op P q b s"
    by (rule enabled_op_frame_back[OF ind])
  then show ?thesis using nq by (simp add: enabled_def)
qed

text \<open>
  Если на успешном \<open>replay0\<close> соседние события не связаны happens-before,
  то перестановка этих двух шагов — допустимый соседний обмен. Отсутствие
  happens-before даёт независимость, а рамки разрешённости позволяют
  исполнить шаги в обратном порядке.
\<close>

theorem adjacent_notdep_swap:
  assumes r0: "replay0 P s0 w = Some es"
    and i: "Suc i < length w"
    and nhb: "\<not> hb es i (Suc i)"
  shows "adjacent_swap P s0 (take i w @ [w ! i, w ! Suc i] @ drop (Suc (Suc i)) w)
           (take i w @ [w ! Suc i, w ! i] @ drop (Suc (Suc i)) w)"
proof -
  obtain sf C' where rep: "replay P s0 clock0 0 w = Some (es, sf, C')"
    using replay0_some_replay[OF r0] by blast
  have run_w: "run P s0 w = Some sf" using rep by (rule replay_run)
  have len: "length es = length w" by (rule replay0_length[OF r0])
  have i_es: "Suc i < length es" using i len by simp
  have i_lt: "i < length w" using i by simp
  have ind_ev:
    "ev_pid (es ! i) \<noteq> ev_pid (es ! Suc i) \<and>
     independent_ops (ev_op (es ! i)) (ev_op (es ! Suc i))"
    by (rule not_hb_imp_independent_events[OF _ i_es nhb]) simp
  obtain spre where
      run_pre: "run P s0 (take i w) = Some spre"
    and pid_i: "ev_pid (es ! i) = w ! i"
    and np: "next_op P (w ! i) spre = Some (ev_op (es ! i))"
    and enp: "enabled P (w ! i) spre"
    using replay_nth_step[OF rep i_lt] by blast
  obtain smid where
      run_mid: "run P s0 (take (Suc i) w) = Some smid"
    and pid_s: "ev_pid (es ! Suc i) = w ! Suc i"
    and np_mid: "next_op P (w ! Suc i) smid = Some (ev_op (es ! Suc i))"
    and en_mid: "enabled P (w ! Suc i) smid"
    using replay_nth_step[OF rep i] by blast
  have take_Suc: "take (Suc i) w = take i w @ [w ! i]"
    using i_lt by (simp add: take_Suc_conv_app_nth)
  have step_i: "step P (w ! i) spre = Some smid"
  proof -
    have "run P s0 (take i w @ [w ! i]) = Some smid"
      using run_mid take_Suc by simp
    then have run1: "run P spre [w ! i] = Some smid"
      using run_pre by (simp add: run_append)
    show ?thesis
    proof (cases "step P (w ! i) spre")
      case None
      then show ?thesis using run1 by simp
    next
      case (Some s1)
      then have "s1 = smid" using run1 by simp
      then show ?thesis using Some by simp
    qed
  qed
  have smid_eq: "smid = exec_op (w ! i) (ev_op (es ! i)) spre"
    using step_i np enp by (auto simp: step_def enabled_def)
  have pq: "w ! i \<noteq> w ! Suc i"
    using ind_ev pid_i pid_s by simp
  have qp: "w ! Suc i \<noteq> w ! i" using pq by simp
  have nq: "next_op P (w ! Suc i) spre = Some (ev_op (es ! Suc i))"
  proof -
    have "next_op P (w ! Suc i) smid = next_op P (w ! Suc i) spre"
      using pq np by (simp add: next_op_frame smid_eq)
    then show ?thesis using np_mid by simp
  qed
  have en_after: "enabled P (w ! Suc i) (exec_op (w ! i) (ev_op (es ! i)) spre)"
    using en_mid smid_eq by simp
  have ind_ops: "independent_ops (ev_op (es ! i)) (ev_op (es ! Suc i))"
    using ind_ev by simp
  have enq: "enabled P (w ! Suc i) spre"
    by (rule enabled_frame_back[OF qp ind_ops np nq en_after])
  have ind_steps:
    "independent_steps (w ! i) (ev_op (es ! i)) (w ! Suc i) (ev_op (es ! Suc i))"
    using ind_ev pid_i pid_s by (simp add: independent_steps_def)
  show ?thesis
  proof (rule adjacent_swap.swap)
    show "run P s0 (take i w) = Some spre" by (rule run_pre)
    show "next_op P (w ! i) spre = Some (ev_op (es ! i))" by (rule np)
    show "next_op P (w ! Suc i) spre = Some (ev_op (es ! Suc i))" by (rule nq)
    show "independent_steps (w ! i) (ev_op (es ! i)) (w ! Suc i) (ev_op (es ! Suc i))"
      by (rule ind_steps)
    show "enabled P (w ! i) spre" by (rule enp)
    show "enabled P (w ! Suc i) spre" by (rule enq)
  qed
qed

section \<open>Программы без переходов\<close>

text \<open>
  Программа свободна от переходов, если ни в одном процессе нет операции
  \<open>JumpIfZero\<close>. Тогда каждый шаг только увеличивает счётчик команд, и
  исполнение конечно.
\<close>

definition jump_free :: "program \<Rightarrow> bool" where
  "jump_free P \<longleftrightarrow> (\<forall>p. \<forall>a \<in> set (code P p). \<forall>r t. a \<noteq> JumpIfZero r t)"

text \<open>Следующая операция процесса принадлежит коду этого процесса.\<close>
lemma next_op_in_code:
  assumes "next_op P p s = Some a"
  shows "a \<in> set (code P p)"
  using assms by (auto simp: next_op_some_iff)

text \<open>
  В программе без переходов исполнение следующей операции увеличивает
  счётчик команд ровно на единицу.
\<close>

lemma jump_free_exec_pc:
  assumes jf: "jump_free P" and np: "next_op P p s = Some a"
  shows "pc_of (exec_op p a s) p = Suc (pc_of s p)"
proof -
  have "a \<in> set (code P p)" by (rule next_op_in_code[OF np])
  then have "\<forall>r t. a \<noteq> JumpIfZero r t" using jf by (auto simp: jump_free_def)
  then show ?thesis by (cases a) auto
qed

text \<open>Успешный шаг возможен только для существующего процесса.\<close>
lemma step_pid_bound:
  assumes "step P p s = Some s'"
  shows "p < n_procs P"
  using assms by (auto simp: step_some_iff next_op_some_iff)

text \<open>
  Если счётчики команд не выходят за длину кода, то после шага программы
  без переходов это свойство сохраняется.
\<close>

lemma jump_free_step_pc_bound:
  assumes jf: "jump_free P"
    and step: "step P p s = Some s'"
    and pc: "\<forall>q < n_procs P. pc_of s q \<le> length (code P q)"
  shows "\<forall>q < n_procs P. pc_of s' q \<le> length (code P q)"
proof -
  obtain a where np: "next_op P p s = Some a" and s': "s' = exec_op p a s"
    and "p < n_procs P" and "pc_of s p < length (code P p)"
    using step by (auto simp: step_some_iff next_op_some_iff)
  have pc_p: "pc_of s' p = Suc (pc_of s p)"
    using jf np s' by (simp add: jump_free_exec_pc)
  have "pc_of s' p \<le> length (code P p)"
    using pc_p \<open>pc_of s p < length (code P p)\<close> by simp
  moreover have "\<forall>q. q \<noteq> p \<longrightarrow> pc_of s' q = pc_of s q"
    using s' by (simp add: exec_frame_pc)
  ultimately show ?thesis using pc \<open>p < n_procs P\<close> by auto
qed

text \<open>
  Оставшееся число шагов: сумма по процессам разностей между длиной кода
  и текущим счётчиком команд. В программе без переходов это верхняя оценка
  длины любого продолжения.
\<close>

definition rem_steps :: "program \<Rightarrow> state \<Rightarrow> nat" where
  "rem_steps P s = (\<Sum>p < n_procs P. length (code P p) - pc_of s p)"

text \<open>
  В программе без переходов успешный шаг строго уменьшает число оставшихся
  шагов, если счётчики ещё внутри кода.
\<close>

lemma rem_steps_step:
  assumes jf: "jump_free P"
    and step: "step P p s = Some s'"
    and pc: "\<forall>q < n_procs P. pc_of s q \<le> length (code P q)"
  shows "rem_steps P s' < rem_steps P s"
proof -
  obtain a where np: "next_op P p s = Some a" and s': "s' = exec_op p a s"
    and p: "p < n_procs P" and pc_p: "pc_of s p < length (code P p)"
    using step by (auto simp: step_some_iff next_op_some_iff)
  have pc_p': "pc_of s' p = Suc (pc_of s p)"
    using jf np s' by (simp add: jump_free_exec_pc)
  have other: "\<forall>q. q \<noteq> p \<longrightarrow> pc_of s' q = pc_of s q"
    using s' by (simp add: exec_frame_pc)
  have "(\<Sum>q < n_procs P. length (code P q) - pc_of s' q) <
        (\<Sum>q < n_procs P. length (code P q) - pc_of s q)"
  proof (rule sum_strict_mono_ex1)
    show "finite {..<n_procs P}" by simp
    show "\<forall>q\<in>{..<n_procs P}. length (code P q) - pc_of s' q \<le> length (code P q) - pc_of s q"
    proof
      fix q assume "q \<in> {..<n_procs P}"
      show "length (code P q) - pc_of s' q \<le> length (code P q) - pc_of s q"
      proof (cases "q = p")
        case True
        then show ?thesis using pc_p' by simp
      next
        case False
        then show ?thesis using other by simp
      qed
    qed
    show "\<exists>q\<in>{..<n_procs P}. length (code P q) - pc_of s' q < length (code P q) - pc_of s q"
    proof -
      have "length (code P p) - pc_of s' p < length (code P p) - pc_of s p"
        using pc_p pc_p' by simp
      then show ?thesis using p by blast
    qed
  qed
  then show ?thesis by (simp add: rem_steps_def)
qed

text \<open>
  В программе без переходов длина успешного исполнения не превосходит число
  оставшихся шагов исходного состояния, если счётчики внутри кода.
\<close>

theorem jump_free_run_bounded:
  assumes jf: "jump_free P"
    and run: "run P s w = Some s'"
    and pc: "\<forall>q < n_procs P. pc_of s q \<le> length (code P q)"
  shows "length w \<le> rem_steps P s"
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
  have "length ps \<le> rem_steps P s1"
    by (rule Cons.hyps[OF rest pc1])
  moreover have "rem_steps P s1 < rem_steps P s"
    by (rule rem_steps_step[OF jf step Cons.prems(2)])
  ultimately show ?case by simp
qed

text \<open>
  Из начального состояния длина успешного исполнения программы без переходов
  не превосходит суммарную длину кода всех процессов.
\<close>

corollary jump_free_initial_bounded:
  assumes "jump_free P" and "run P initial_state w = Some s'"
  shows "length w \<le> (\<Sum>p < n_procs P. length (code P p))"
proof -
  have pc: "\<forall>q < n_procs P. pc_of initial_state q \<le> length (code P q)"
    by (simp add: initial_state_def)
  have "length w \<le> rem_steps P initial_state"
    by (rule jump_free_run_bounded[OF assms(1) assms(2) pc])
  then show ?thesis by (simp add: rem_steps_def initial_state_def)
qed

section \<open>Примеры гонки и независимости\<close>

text \<open>
  Пример гонки: два процесса пишут разные значения в одну переменную.
  Их шаги конфликтуют, поэтому порядок записей существен.
\<close>

definition prog_dpor_race :: program where
  "prog_dpor_race =
     \<lparr> n_procs = 2,
       n_vars = 1,
       n_regs = 1,
       n_mutexes = 0,
       code = (\<lambda>p. if p = 0 then [WriteConst 0 1]
                   else if p = 1 then [WriteConst 0 2]
                   else []) \<rparr>"

text \<open>
  Пример независимости: два процесса пишут в разные переменные.
  Их шаги не конфликтуют, и гонки нет.
\<close>

definition prog_dpor_indep :: program where
  "prog_dpor_indep =
     \<lparr> n_procs = 2,
       n_vars = 2,
       n_regs = 1,
       n_mutexes = 0,
       code = (\<lambda>p. if p = 0 then [WriteConst 0 1]
                   else if p = 1 then [WriteConst 1 1]
                   else []) \<rparr>"

text \<open>Следующие леммы проверяют примеры: отсутствие переходов, успешный повтор, наличие или отсутствие гонки и совпадение проверки по часам.\<close>

text \<open>Пример гонки свободен от переходов.\<close>
lemma prog_dpor_race_jump_free: "jump_free prog_dpor_race"
  by (auto simp: jump_free_def prog_dpor_race_def)

text \<open>Пример независимости свободен от переходов.\<close>
lemma prog_dpor_indep_jump_free: "jump_free prog_dpor_indep"
  by (auto simp: jump_free_def prog_dpor_indep_def)

text \<open>
  В примере гонки первая операция процесса 0 — запись 1, а после неё
  следующая операция процесса 1 — запись 2 в ту же переменную.
\<close>

lemma prog_dpor_race_next:
  "next_op prog_dpor_race 0 initial_state = Some (WriteConst 0 1) \<and>
   next_op prog_dpor_race 1 (exec_op 0 (WriteConst 0 1) initial_state) =
     Some (WriteConst 0 2)"
  by (simp add: prog_dpor_race_def initial_state_def next_op_def)

text \<open>Повтор исполнения \<open>[0, 1]\<close> в примере гонки успешен.\<close>
lemma prog_dpor_race_replay:
  "\<exists>es. replay0 prog_dpor_race initial_state [0, 1] = Some es"
proof -
  have "run prog_dpor_race initial_state [0, 1] \<noteq> None"
    by (simp add: prog_dpor_race_def initial_state_def step_def next_op_def
          enabled_def op_wf_def)
  then obtain s' where "run prog_dpor_race initial_state [0, 1] = Some s'"
    by blast
  then obtain es C' where
    "replay prog_dpor_race initial_state clock0 0 [0, 1] = Some (es, s', C')"
    using run_replay by blast
  then show ?thesis by (auto simp: replay0_def)
qed

text \<open>
  На этом исполнении события 0 и 1 образуют гонку: разные процессы и
  конфликтующие записи одной переменной.
\<close>

lemma prog_dpor_race_races:
  assumes "replay0 prog_dpor_race initial_state [0, 1] = Some es"
  shows "races es 0 1"
proof -
  have len: "length es = 2" using replay0_length[OF assms] by simp
  have pid0: "ev_pid (es ! 0) = 0" using replay0_nth_pid[OF assms] by simp
  have pid1: "ev_pid (es ! 1) = 1" using replay0_nth_pid[OF assms] by simp
  obtain s' C' where rep: "replay prog_dpor_race initial_state clock0 0 [0, 1] =
      Some (es, s', C')"
    using replay0_some_replay[OF assms] by blast
  have op0: "ev_op (es ! 0) = WriteConst 0 1"
  proof -
    have nxt: "next_op prog_dpor_race 0 initial_state = Some (WriteConst 0 1)"
      using prog_dpor_race_next by simp
    show ?thesis using rep nxt
      by (auto split: option.splits prod.splits if_splits)
  qed
  have op1: "ev_op (es ! 1) = WriteConst 0 2"
  proof -
    have nxt0: "next_op prog_dpor_race 0 initial_state = Some (WriteConst 0 1)"
      using prog_dpor_race_next by simp
    have nxt1: "next_op prog_dpor_race 1 (exec_op 0 (WriteConst 0 1) initial_state) =
        Some (WriteConst 0 2)"
      using prog_dpor_race_next by simp
    show ?thesis using rep nxt0 nxt1
      by (auto split: option.splits prod.splits if_splits)
  qed
  show ?thesis
    using len pid0 pid1 op0 op1 by (auto simp: races_def conflict_def)
qed

text \<open>Повтор исполнения \<open>[0, 1]\<close> в примере независимости успешен.\<close>
lemma prog_dpor_indep_replay:
  "\<exists>es. replay0 prog_dpor_indep initial_state [0, 1] = Some es"
proof -
  have "run prog_dpor_indep initial_state [0, 1] \<noteq> None"
    by (simp add: prog_dpor_indep_def initial_state_def step_def next_op_def
          enabled_def op_wf_def)
  then obtain s' where "run prog_dpor_indep initial_state [0, 1] = Some s'"
    by blast
  then obtain es C' where
    "replay prog_dpor_indep initial_state clock0 0 [0, 1] = Some (es, s', C')"
    using run_replay by blast
  then show ?thesis by (auto simp: replay0_def)
qed

text \<open>
  На этом исполнении события 0 и 1 не образуют гонку: записи идут в
  разные переменные и не конфликтуют.
\<close>

lemma prog_dpor_indep_no_race:
  assumes "replay0 prog_dpor_indep initial_state [0, 1] = Some es"
  shows "\<not> races es 0 1"
proof -
  obtain s' C' where rep: "replay prog_dpor_indep initial_state clock0 0 [0, 1] =
      Some (es, s', C')"
    using replay0_some_replay[OF assms] by blast
  have nxt0: "next_op prog_dpor_indep 0 initial_state = Some (WriteConst 0 1)"
    by (simp add: prog_dpor_indep_def initial_state_def next_op_def)
  have nxt1: "next_op prog_dpor_indep 1 (exec_op 0 (WriteConst 0 1) initial_state) =
      Some (WriteConst 1 1)"
    by (simp add: prog_dpor_indep_def initial_state_def next_op_def)
  have op0: "ev_op (es ! 0) = WriteConst 0 1"
    using rep nxt0 by (auto split: option.splits prod.splits if_splits)
  have op1: "ev_op (es ! 1) = WriteConst 1 1"
    using rep nxt0 nxt1 by (auto split: option.splits prod.splits if_splits)
  show ?thesis using op0 op1 by (auto simp: races_def conflict_def)
qed

text \<open>
  Та же гонка примера видна и по часам: семантическая и часовая гонки
  совпадают на успешном повторе.
\<close>

lemma prog_dpor_race_clock:
  assumes "replay0 prog_dpor_race initial_state [0, 1] = Some es"
  shows "clock_races es 0 1"
  using races_iff_clock_races[OF assms] prog_dpor_race_races[OF assms] by simp

end
