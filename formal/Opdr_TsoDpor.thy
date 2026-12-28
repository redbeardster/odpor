theory Opdr_TsoDpor
  imports Opdr_TsoClockChar Opdr_TsoWakeupSearch
begin

text \<open>
  Classical DPOR races for TSO actor sequences.
  A race is a conflicting earlier event of another actor that is not
  closed by a later conflicting event and does not happen-before a later
  event of the candidate actor. The reversal keeps the later events that
  the earlier event does not happen-before. Vector clocks decide the same
  happens-before relation on a replayed execution.
\<close>

text \<open>
  Файл задаёт классические гонки DPOR для последовательностей акторов
  TSO. Сначала определяется конфликт шага с более ранним событием и
  последовательность обращения: поздние события, которым раннее
  событие не предшествует по happens-before, затем кандидат. Векторные часы
  вычисляют то же отношение на воспроизведённом исполнении. Далее
  задаются закрытие гонки более поздним конфликтом и предикат
  следующей гонки, снова в двух вариантах — абстрактном и часовом.
  В конце описываются вставка обращений в дерево пробуждения, выбор
  следующего актора и расширение истории событий.
\<close>

section \<open>Конфликт шага и последовательности обращения\<close>

text \<open>
  Конфликт уже записанного события с текущим шагом актора: акторы
  различны, оба действия нелокальны, ресурсы совпадают и хотя бы одно
  действие является записью. Определение задаёт пару, которую DPOR
  рассматривает как гонку.
\<close>

definition tso_step_conflict ::
  "tso_vc_event \<Rightarrow> program \<Rightarrow> tso_state \<Rightarrow> tactor \<Rightarrow> bool"
where
  "tso_step_conflict e P s actor \<longleftrightarrow>
     tso_ev_actor e \<noteq> actor \<and>
     \<not> tso_ev_local e \<and> \<not> tso_step_local P s actor \<and>
     tso_ev_res e = tso_step_resource P s actor \<and>
     tso_ev_res e \<noteq> None \<and>
     (tso_ev_write e \<or> tso_step_write P s actor)"

text \<open>
  Индексы событий после позиции \<open>i\<close>, для которых событие \<open>i\<close> не
  предшествует по happens-before. Эти события сохраняются в
  последовательности обращения.
\<close>

definition tso_notdep_indices :: "tso_vc_event list \<Rightarrow> nat \<Rightarrow> nat list" where
  "tso_notdep_indices es i =
     filter (\<lambda>k. i < k \<and> \<not> tso_hb es i k) [0..<length es]"

text \<open>
  Последовательность обращения для гонки: акторы поздних событий,
  которым \<open>i\<close> не предшествует по happens-before, в исходном порядке,
  затем кандидат \<open>actor\<close>. Эта
  последовательность вставляется в дерево пробуждения как новое
  продолжение.
\<close>

definition tso_reversal_seq ::
  "tso_vc_event list \<Rightarrow> nat \<Rightarrow> tactor \<Rightarrow> tactor list"
where
  "tso_reversal_seq es i actor =
     map (\<lambda>k. tso_ev_actor (es ! k)) (tso_notdep_indices es i) @ [actor]"

text \<open>
  Часовой вариант тех же индексов: событие \<open>k\<close> попадает в список,
  если часы события \<open>k\<close> не видят время события \<open>i\<close>. Проверщик
  вычисляет именно этот список.
\<close>

definition tso_clock_notdep_indices ::
  "program \<Rightarrow> tso_vc_event list \<Rightarrow> nat \<Rightarrow> nat list"
where
  "tso_clock_notdep_indices P es i =
     filter (\<lambda>k. i < k \<and> \<not> tso_sees P es k i) [0..<length es]"

text \<open>
  Часовая последовательность обращения: акторы событий, которые часы
  не связывают с \<open>i\<close> отношением happens-before, затем кандидат.
  Определение соответствует вычислению проверщика.
\<close>

definition tso_clock_reversal_seq ::
  "program \<Rightarrow> tso_vc_event list \<Rightarrow> nat \<Rightarrow> tactor \<Rightarrow> tactor list"
where
  "tso_clock_reversal_seq P es i actor =
     map (\<lambda>k. tso_ev_actor (es ! k)) (tso_clock_notdep_indices P es i) @ [actor]"

text \<open>
  Каждый индекс из \<open>tso_notdep_indices\<close> лежит строго после \<open>i\<close>,
  внутри списка событий и не связан с \<open>i\<close> отношением happens-before.
  Лемма раскрывает смысл фильтра.
\<close>

lemma tso_notdep_indices_bounds:
  assumes "k \<in> set (tso_notdep_indices es i)"
  shows "i < k \<and> k < length es \<and> \<not> tso_hb es i k"
  using assms by (auto simp: tso_notdep_indices_def)

text \<open>
  На воспроизведённом исполнении часовой список индексов без
  happens-before совпадает с абстрактным. Равенство опирается на то,
  что часы характеризуют happens-before.
\<close>

lemma tso_clock_notdep_indices_eq:
  assumes r0: "tso_replay0 P s w = Some es" and i: "i < length es"
  shows "tso_clock_notdep_indices P es i = tso_notdep_indices es i"
proof -
  have eq: "\<And>k. k < length es \<Longrightarrow>
      (i < k \<and> \<not> tso_sees P es k i) \<longleftrightarrow> (i < k \<and> \<not> tso_hb es i k)"
  proof -
    fix k assume "k < length es"
    show "(i < k \<and> \<not> tso_sees P es k i) \<longleftrightarrow> (i < k \<and> \<not> tso_hb es i k)"
    proof (cases "i < k")
      case True
      then show ?thesis
        using tso_replay0_clocks_characterize_hb[OF r0 i \<open>k < length es\<close> True] by simp
    next
      case False
      then show ?thesis by simp
    qed
  qed
  show ?thesis
    unfolding tso_clock_notdep_indices_def tso_notdep_indices_def
    by (rule filter_cong) (auto simp: eq)
qed

text \<open>
  На воспроизведённом исполнении часовая последовательность
  обращения совпадает с абстрактной. Теорема переносит корректность
  обращения с happens-before на векторные часы.
\<close>

theorem tso_clock_reversal_seq_eq:
  assumes "tso_replay0 P s w = Some es" and "i < length es"
  shows "tso_clock_reversal_seq P es i actor = tso_reversal_seq es i actor"
  using tso_clock_notdep_indices_eq[OF assms]
  by (simp add: tso_clock_reversal_seq_def tso_reversal_seq_def)

text \<open>
  Последовательность обращения непуста: в конце всегда стоит
  кандидат. Лемма нужна, чтобы обращение задавало непустое
  продолжение.
\<close>

lemma tso_reversal_seq_nonempty:
  "tso_reversal_seq es i actor \<noteq> []"
  by (simp add: tso_reversal_seq_def)

text \<open>
  Последний актор последовательности обращения — кандидат гонки.
  Так обращение заканчивается шагом, который конфликтует с ранним
  событием.
\<close>

lemma tso_reversal_seq_last:
  "last (tso_reversal_seq es i actor) = actor"
  by (simp add: tso_reversal_seq_def)

section \<open>Закрытие гонки и следующая гонка\<close>

text \<open>
  Событие \<open>i\<close> закрыто более поздним конфликтом, если после него есть
  конфликтующее событие. Закрытая гонка уже учтена более поздней
  парой и не порождает нового обращения.
\<close>

definition tso_closed_by_later_conflict :: "tso_vc_event list \<Rightarrow> nat \<Rightarrow> bool" where
  "tso_closed_by_later_conflict es i \<longleftrightarrow>
     (\<exists>k. i < k \<and> k < length es \<and> tso_ev_conflict (es ! i) (es ! k))"

text \<open>
  Абстрактная следующая гонка: событие \<open>i\<close> конфликтует с текущим
  шагом кандидата, не закрыто более поздним конфликтом, и после него
  нет события того же актора, которое зависит от \<open>i\<close>. Такой индекс
  порождает обращение DPOR.
\<close>

definition tso_next_race ::
  "program \<Rightarrow> tso_vc_event list \<Rightarrow> tso_state \<Rightarrow> nat \<Rightarrow> tactor \<Rightarrow> bool"
where
  "tso_next_race P es s i actor \<longleftrightarrow>
     i < length es \<and>
     tso_step_conflict (es ! i) P s actor \<and>
     \<not> tso_closed_by_later_conflict es i \<and>
     (\<nexists>m. i < m \<and> m < length es \<and>
          tso_ev_actor (es ! m) = actor \<and> tso_hb es i m)"

text \<open>
  Часовое закрытие: более позднее конфликтующее событие существует и
  его часы видят событие \<open>i\<close>. Проверщик использует эту проверку вместо
  абстрактного конфликта.
\<close>

definition tso_clock_closed_by_later_conflict ::
  "program \<Rightarrow> tso_vc_event list \<Rightarrow> nat \<Rightarrow> bool"
where
  "tso_clock_closed_by_later_conflict P es i \<longleftrightarrow>
     (\<exists>k. i < k \<and> k < length es \<and>
          tso_ev_conflict (es ! i) (es ! k) \<and>
          tso_sees P es k i)"

text \<open>
  Часовая следующая гонка: конфликт с кандидатом, отсутствие
  часового закрытия и отсутствие более позднего события кандидата,
  чьи часы видят \<open>i\<close>. Это предикат, который вычисляет проверщик.
\<close>

definition tso_clock_next_race ::
  "program \<Rightarrow> tso_vc_event list \<Rightarrow> tso_state \<Rightarrow> nat \<Rightarrow> tactor \<Rightarrow> bool"
where
  "tso_clock_next_race P es s i actor \<longleftrightarrow>
     i < length es \<and>
     tso_step_conflict (es ! i) P s actor \<and>
     \<not> tso_clock_closed_by_later_conflict P es i \<and>
     (\<nexists>m. i < m \<and> m < length es \<and>
          tso_ev_actor (es ! m) = actor \<and> tso_sees P es m i)"

text \<open>
  Если более позднее событие конфликтует с \<open>i\<close>, то на
  воспроизведённом исполнении его часы видят \<open>i\<close>. Конфликт входит в
  happens-before, а часы характеризуют это отношение.
\<close>

lemma tso_closed_conflict_sees:
  assumes r0: "tso_replay0 P s w = Some es"
    and ik: "i < k" and k: "k < length es"
    and cf: "tso_ev_conflict (es ! i) (es ! k)"
  shows "tso_sees P es k i"
proof -
  have i: "i < length es" using ik k by simp
  have "tso_hb es i k" by (rule tso_hb_cf[OF ik k cf])
  then show ?thesis
    using tso_replay0_clocks_characterize_hb[OF r0 i k ik] by simp
qed

text \<open>
  На воспроизведённом исполнении абстрактное закрытие совпадает с
  часовым. Одна сторона следует из предыдущей леммы, другая — из
  определения часового закрытия.
\<close>

theorem tso_closed_iff_clock_closed:
  assumes r0: "tso_replay0 P s w = Some es"
  shows "tso_closed_by_later_conflict es i \<longleftrightarrow>
      tso_clock_closed_by_later_conflict P es i"
proof
  assume "tso_closed_by_later_conflict es i"
  then obtain k where ik: "i < k" and k: "k < length es"
    and cf: "tso_ev_conflict (es ! i) (es ! k)"
    by (auto simp: tso_closed_by_later_conflict_def)
  have "tso_sees P es k i" by (rule tso_closed_conflict_sees[OF r0 ik k cf])
  then show "tso_clock_closed_by_later_conflict P es i"
    using ik k cf by (auto simp: tso_clock_closed_by_later_conflict_def)
next
  assume "tso_clock_closed_by_later_conflict P es i"
  then show "tso_closed_by_later_conflict es i"
    by (auto simp: tso_closed_by_later_conflict_def
        tso_clock_closed_by_later_conflict_def)
qed

text \<open>
  На воспроизведённом исполнении абстрактная следующая гонка
  совпадает с часовой. Совпадают закрытие и проверка зависимости
  позднего события кандидата.
\<close>

theorem tso_next_race_iff_clock_next_race:
  assumes r0: "tso_replay0 P s0 w = Some es"
  shows "tso_next_race P es s i actor \<longleftrightarrow> tso_clock_next_race P es s i actor"
proof
  assume nr: "tso_next_race P es s i actor"
  have i: "i < length es" using nr by (simp add: tso_next_race_def)
  have "\<not> tso_clock_closed_by_later_conflict P es i"
    using nr tso_closed_iff_clock_closed[OF r0] by (simp add: tso_next_race_def)
  moreover have "\<nexists>m. i < m \<and> m < length es \<and>
      tso_ev_actor (es ! m) = actor \<and> tso_sees P es m i"
  proof
    assume "\<exists>m. i < m \<and> m < length es \<and>
        tso_ev_actor (es ! m) = actor \<and> tso_sees P es m i"
    then obtain m where im: "i < m" and m: "m < length es"
      and same: "tso_ev_actor (es ! m) = actor" and sm: "tso_sees P es m i"
      by blast
    have "tso_hb es i m"
      using tso_replay0_clocks_characterize_hb[OF r0 i m im] sm by simp
    then show False using nr im m same by (auto simp: tso_next_race_def)
  qed
  ultimately show "tso_clock_next_race P es s i actor"
    using nr by (simp add: tso_next_race_def tso_clock_next_race_def)
next
  assume cr: "tso_clock_next_race P es s i actor"
  have i: "i < length es" using cr by (simp add: tso_clock_next_race_def)
  have "\<not> tso_closed_by_later_conflict es i"
    using cr tso_closed_iff_clock_closed[OF r0]
    by (simp add: tso_clock_next_race_def)
  moreover have "\<nexists>m. i < m \<and> m < length es \<and>
      tso_ev_actor (es ! m) = actor \<and> tso_hb es i m"
  proof
    assume "\<exists>m. i < m \<and> m < length es \<and>
        tso_ev_actor (es ! m) = actor \<and> tso_hb es i m"
    then obtain m where im: "i < m" and m: "m < length es"
      and same: "tso_ev_actor (es ! m) = actor" and hm: "tso_hb es i m"
      by blast
    have "tso_sees P es m i"
      using tso_replay0_clocks_characterize_hb[OF r0 i m im] hm by simp
    then show False using cr im m same by (auto simp: tso_clock_next_race_def)
  qed
  ultimately show "tso_next_race P es s i actor"
    using cr by (simp add: tso_next_race_def tso_clock_next_race_def)
qed

section \<open>Список гонок, дерево и выбор актора\<close>

text \<open>
  Список абстрактных гонок кандидата: для каждого индекса следующей
  гонки пара из индекса и последовательности обращения. Этот список
  затем вставляется в дерево пробуждения.
\<close>

definition tso_race_items ::
  "program \<Rightarrow> tso_vc_event list \<Rightarrow> tso_state \<Rightarrow> tactor \<Rightarrow>
    (nat \<times> tactor list) list"
where
  "tso_race_items P es s actor =
     map (\<lambda>i. (i, tso_reversal_seq es i actor))
       (filter (\<lambda>i. tso_next_race P es s i actor) [0..<length es])"

text \<open>
  Часовой список гонок кандидата. Проверщик строит именно его по
  векторным часам текущего исполнения.
\<close>

definition tso_clock_race_items ::
  "program \<Rightarrow> tso_vc_event list \<Rightarrow> tso_state \<Rightarrow> tactor \<Rightarrow>
    (nat \<times> tactor list) list"
where
  "tso_clock_race_items P es s actor =
     map (\<lambda>i. (i, tso_clock_reversal_seq P es i actor))
       (filter (\<lambda>i. tso_clock_next_race P es s i actor) [0..<length es])"

text \<open>
  На воспроизведённом исполнении часовой список гонок совпадает с
  абстрактным. Совпадают и индексы гонок, и последовательности
  обращения.
\<close>

theorem tso_clock_race_items_eq:
  assumes r0: "tso_replay0 P s0 w = Some es"
  shows "tso_clock_race_items P es s actor = tso_race_items P es s actor"
proof -
  have races: "filter (\<lambda>i. tso_clock_next_race P es s i actor) [0..<length es] =
      filter (\<lambda>i. tso_next_race P es s i actor) [0..<length es]"
    by (rule filter_cong)
      (auto simp: tso_next_race_iff_clock_next_race[OF r0])
  have seqs: "\<And>i. i \<in> set [0..<length es] \<Longrightarrow>
      tso_clock_reversal_seq P es i actor = tso_reversal_seq es i actor"
  proof -
    fix i assume "i \<in> set [0..<length es]"
    then have "i < length es" by simp
    then show "tso_clock_reversal_seq P es i actor = tso_reversal_seq es i actor"
      by (rule tso_clock_reversal_seq_eq[OF r0])
  qed
  show ?thesis
    unfolding tso_clock_race_items_def tso_race_items_def races
    by (rule map_cong) (auto simp: seqs)
qed

text \<open>
  Вставка в дерево тех обращений, чей индекс равен текущей глубине
  \<open>d\<close>. Гонки с другими индексами пропускаются и передаются предкам.
  Так обращение записывается в ту точку поиска, где возникла гонка.
\<close>

fun tso_insert_races_at ::
  "nat \<Rightarrow> (nat \<times> tactor list) list \<Rightarrow> tso_wtree \<Rightarrow> tso_wtree"
where
  "tso_insert_races_at _ [] W = W"
| "tso_insert_races_at d (r # rs) W =
     tso_insert_races_at d rs
       (if fst r = d then tso_wt_insert (snd r) W else W)"

text \<open>
  Гонки, найденные в поддереве, чей индекс не равен текущей глубине.
  Их нужно вернуть родителю, чтобы вставить на меньшей глубине.
\<close>

definition tso_ancestor_races ::
  "nat \<Rightarrow> (nat \<times> tactor list) list \<Rightarrow> (nat \<times> tactor list) list"
where
  "tso_ancestor_races d rs = filter (\<lambda>r. fst r \<noteq> d) rs"

text \<open>
  Вставка последовательности не удаляет уже существующие корни
  дерева. Монотонность корней нужна, чтобы восстановленные акторы
  оставались доступными после записи гонок.
\<close>

lemma tso_wt_roots_insert_subset:
  "tso_wt_roots t \<subseteq> tso_wt_roots (tso_wt_insert seq t)"
proof (induct seq arbitrary: t)
  case Nil
  then show ?case by (cases t) (auto simp: tso_wt_roots_def)
next
  case (Cons actor actors)
  show ?case
  proof (cases t)
    case TsoWLeaf
    then show ?thesis by (simp add: tso_wt_roots_def)
  next
    case (TsoWNode ch)
    let ?child = "case ch actor of None \<Rightarrow> tso_wt_empty | Some u \<Rightarrow> u"
    have sub: "tso_wt_roots ?child \<subseteq> tso_wt_roots (tso_wt_insert actors ?child)"
      by (rule Cons.hyps)
    have "tso_wt_roots (TsoWNode ch) \<subseteq>
        tso_wt_roots (TsoWNode (ch(actor := Some (tso_wt_insert actors ?child))))"
    proof (rule subsetI)
      fix other
      assume "other \<in> tso_wt_roots (TsoWNode ch)"
      then have "ch other \<noteq> None" by (simp add: tso_wt_roots_def)
      show "other \<in> tso_wt_roots
          (TsoWNode (ch(actor := Some (tso_wt_insert actors ?child))))"
      proof (cases "other = actor")
        case True
        then show ?thesis by (simp add: tso_wt_roots_def)
      next
        case False
        then show ?thesis using \<open>ch other \<noteq> None\<close> by (simp add: tso_wt_roots_def)
      qed
    qed
    then show ?thesis using TsoWNode by simp
  qed
qed

text \<open>
  Вставка списка гонок на данной глубине тоже не удаляет корни.
  Лемма переносит монотонность с одной вставки на весь список.
\<close>

lemma tso_insert_races_at_mono_roots:
  "tso_wt_roots W \<subseteq> tso_wt_roots (tso_insert_races_at d rs W)"
proof (induct rs arbitrary: W)
  case Nil
  then show ?case by simp
next
  case (Cons r rs)
  have step: "tso_wt_roots W \<subseteq>
      tso_wt_roots (if fst r = d then tso_wt_insert (snd r) W else W)"
  proof (cases "fst r = d")
    case True
    then show ?thesis by (simp add: tso_wt_roots_insert_subset)
  next
    case False
    then show ?thesis by simp
  qed
  have ih: "tso_wt_roots (if fst r = d then tso_wt_insert (snd r) W else W) \<subseteq>
      tso_wt_roots (tso_insert_races_at d rs
        (if fst r = d then tso_wt_insert (snd r) W else W))"
    by (rule Cons.hyps)
  have unfold: "tso_insert_races_at d (r # rs) W =
      tso_insert_races_at d rs
        (if fst r = d then tso_wt_insert (snd r) W else W)"
    by simp
  have "tso_wt_roots W \<subseteq>
      tso_wt_roots (tso_insert_races_at d rs
        (if fst r = d then tso_wt_insert (snd r) W else W))"
    by (rule subset_trans[OF step ih])
  then show ?case using unfold by simp
qed

text \<open>
  Следующий актор обхода: первый по порядку акторов, который ещё не
  обработан, разрешён, не спит и является корнем дерева. Если таких
  акторов нет, возвращается \<open>None\<close>.
\<close>

definition tso_dpor_next ::
  "program \<Rightarrow> tso_state \<Rightarrow> tactor set \<Rightarrow> tso_wtree \<Rightarrow> tactor set \<Rightarrow> tactor option"
where
  "tso_dpor_next P s Sleep W Done =
     (case [actor\<leftarrow>tso_actor_order P.
              actor \<notin> Done \<and> tso_enabled P actor s \<and>
              actor \<notin> Sleep \<and> actor \<in> tso_wt_roots W] of
        [] \<Rightarrow> None
      | actor # _ \<Rightarrow> Some actor)"

text \<open>
  Расширение истории событий и часов одним шагом актора: новое
  событие получает актора, локальность, ресурс, признак записи, время
  и вектор часов после \<open>tso_clock_step\<close>. Функция готовит данные для
  рекурсивного обхода ребёнка.
\<close>

definition tso_extend_event ::
  "program \<Rightarrow> tso_state \<Rightarrow> tactor \<Rightarrow> tso_vc_event list \<Rightarrow> tso_clock_state \<Rightarrow>
    tso_vc_event list \<times> tso_clock_state"
where
  "tso_extend_event P s actor es C =
     (let t = Suc (length es);
          stp = tso_clock_step P s actor t C
      in (es @ [TsoVcEvent actor (tso_step_local P s actor)
                  (tso_step_resource P s actor) (tso_step_write P s actor)
                  t (snd stp)],
          fst stp))"

text \<open>
  Если выбор вернул актора, этот актор является корнем дерева,
  разрешён, не спит и ещё не обработан. Лемма извлекает инварианты
  выбранного кандидата.
\<close>

lemma tso_dpor_next_some_root:
  assumes nxt: "tso_dpor_next P s Sleep W Done = Some actor"
  shows "actor \<in> tso_wt_roots W \<and> tso_enabled P actor s \<and>
      actor \<notin> Sleep \<and> actor \<notin> Done"
proof -
  let ?cands = "[other\<leftarrow>tso_actor_order P.
      other \<notin> Done \<and> tso_enabled P other s \<and>
      other \<notin> Sleep \<and> other \<in> tso_wt_roots W]"
  have defn: "tso_dpor_next P s Sleep W Done =
      (case ?cands of [] \<Rightarrow> None | other # _ \<Rightarrow> Some other)"
    by (simp add: tso_dpor_next_def)
  have nonempty: "?cands \<noteq> []"
  proof
    assume "?cands = []"
    then have "tso_dpor_next P s Sleep W Done = None" using defn by simp
    then show False using nxt by simp
  qed
  obtain other others where cands: "?cands = other # others"
    using nonempty by (cases ?cands) auto
  have "actor = other" using nxt defn cands by simp
  then have "actor \<in> set ?cands" using cands by simp
  then show ?thesis by simp
qed

text \<open>
  Воспроизведение пустого пути из нулевых часов даёт пустую историю,
  исходное состояние и те же часы. Это начальное условие поиска.
\<close>

lemma tso_replay_clock0_nil:
  "tso_replay P s tso_clock0 0 [] = Some ([], s, tso_clock0)"
  by simp

text \<open>
  Если путь воспроизведён из нулевых часов и актор разрешён, то
  расширение пути этим актором совпадает с воспроизведением
  удлинённого пути: история, состояние после шага и новые часы
  согласованы. Лемма связывает шаг проверщика с \<open>tso_replay\<close>.
\<close>

lemma tso_extend_event_replay:
  assumes rep: "tso_replay P s0 tso_clock0 0 path = Some (es, s, C)"
    and en: "tso_enabled P actor s"
  shows "tso_replay P s0 tso_clock0 0 (path @ [actor]) =
      Some (fst (tso_extend_event P s actor es C),
            tso_exec P actor s,
            snd (tso_extend_event P s actor es C))"
proof -
  have len: "length es = length path"
    using tso_replay_length[OF rep] by simp
  have step_s: "tso_step P actor s = Some (tso_exec P actor s)"
    by (rule tso_enabled_step_exec[OF en])
  obtain C' vc where clk: "tso_clock_step P s actor (Suc (length path)) C = (C', vc)"
    by (cases "tso_clock_step P s actor (Suc (length path)) C") auto
  have step: "tso_replay P s C (length path) [actor] =
      Some ([TsoVcEvent actor (tso_step_local P s actor)
               (tso_step_resource P s actor) (tso_step_write P s actor)
               (Suc (length path)) vc],
            tso_exec P actor s, C')"
    using step_s clk by simp
  have app: "tso_replay P s0 tso_clock0 0 (path @ [actor]) =
      Some (es @ [TsoVcEvent actor (tso_step_local P s actor)
                    (tso_step_resource P s actor) (tso_step_write P s actor)
                    (Suc (length path)) vc],
            tso_exec P actor s, C')"
  proof -
    have "tso_replay P s0 tso_clock0 0 (path @ [actor]) =
        (case tso_replay P s0 tso_clock0 0 path of
           None \<Rightarrow> None
         | Some (es0, s1, C1) \<Rightarrow>
             (case tso_replay P s1 C1 (0 + length path) [actor] of
                None \<Rightarrow> None
              | Some (es1, s2, C2) \<Rightarrow> Some (es0 @ es1, s2, C2)))"
      by (rule tso_replay_append)
    then show ?thesis using rep step by simp
  qed
  have ext: "tso_extend_event P s actor es C =
      (es @ [TsoVcEvent actor (tso_step_local P s actor)
               (tso_step_resource P s actor) (tso_step_write P s actor)
               (Suc (length es)) (snd (tso_clock_step P s actor (Suc (length es)) C))],
       fst (tso_clock_step P s actor (Suc (length es)) C))"
    by (simp add: tso_extend_event_def Let_def split: prod.splits)
  have clk_es: "tso_clock_step P s actor (Suc (length es)) C = (C', vc)"
    using clk len by simp
  show ?thesis using app ext clk_es len by simp
qed

text \<open>
  Успешное воспроизведение из нулевых часов даёт ту же историю
  событий, что и \<open>tso_replay0\<close>. Лемма позволяет применять теоремы о
  характеризации happens-before часами.
\<close>

lemma tso_replay_imp_replay0:
  assumes "tso_replay P s tso_clock0 0 w = Some (es, s', C')"
  shows "tso_replay0 P s w = Some es"
  using assms by (simp add: tso_replay0_def)

end
