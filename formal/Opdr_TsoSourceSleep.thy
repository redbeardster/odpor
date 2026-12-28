theory Opdr_TsoSourceSleep
  imports Opdr_TsoSourceSearch
begin

text \<open>
  Source sets and sleep sets together for TSO actors. An actor is
  followed only when it belongs to the source set and is awake. Coverage
  holds when the awake source set is a source set for every state and
  sleep set.
\<close>

text \<open>
  Файл соединяет исходные множества и sleep-множества для акторов TSO.
  Актор продолжается только если он принадлежит исходному множеству и
  бодрствует. Сначала вводится предикат бодрствующего исходного
  множества и взаимный поиск. Затем описывается накопление
  sleep-множества вдоль порядка акторов и доказывается, что найденная
  в ребёнке трасса поднимается к родителю. Главная теорема утверждает
  покрытие, когда бодрствующая часть исходного множества остаётся
  исходной при любом состоянии и любом sleep-множестве. В конце
  определяются корни дерева пробуждения, которые понадобятся
  следующему файлу.
\<close>

section \<open>Бодрствующее исходное множество\<close>

text \<open>
  Множество \<open>S\<close> является бодрствующим исходным, если исходным
  является его пересечение с дополнением sleep-множества. Поиск
  следует только бодрствующим акторам, поэтому покрытие требует
  исходности именно этой части.
\<close>

definition tso_awake_source ::
  "program \<Rightarrow> tso_state \<Rightarrow> tactor set \<Rightarrow> tactor set \<Rightarrow> bool"
where
  "tso_awake_source P s Sleep S \<longleftrightarrow>
     tso_source_set P s {actor \<in> S. actor \<notin> Sleep}"

text \<open>
  Если \<open>S\<close> исходное, то при пустом sleep-множестве оно является
  бодрствующим исходным. Это начальное условие поиска.
\<close>

lemma tso_awake_source_empty_sleep:
  assumes "tso_source_set P s S"
  shows "tso_awake_source P s {} S"
  using assms by (simp add: tso_awake_source_def)

text \<open>
  Множество всех разрешённых акторов при пустом sleep-множестве
  является бодрствующим исходным. Утверждение следует из того, что
  разрешённые акторы образуют исходное множество.
\<close>

lemma tso_enabled_awake_source:
  "tso_awake_source P s {} {actor. tso_enabled P actor s}"
  by (simp add: tso_awake_source_def tso_enabled_source_set)

text \<open>
  Бодрствующее исходное множество монотонно: расширение \<open>S\<close>
  сохраняет свойство. Доказательство сводится к монотонности
  обычного исходного множества.
\<close>

lemma tso_awake_source_mono:
  assumes src: "tso_awake_source P s Sleep S" and sub: "S \<subseteq> T"
  shows "tso_awake_source P s Sleep T"
proof -
  have sub': "{actor \<in> S. actor \<notin> Sleep} \<subseteq> {actor \<in> T. actor \<notin> Sleep}"
    using sub by blast
  have "tso_source_set P s {actor \<in> S. actor \<notin> Sleep}"
    using src by (simp add: tso_awake_source_def)
  then have "tso_source_set P s {actor \<in> T. actor \<notin> Sleep}"
    by (rule tso_source_set_mono[OF _ sub'])
  then show ?thesis by (simp add: tso_awake_source_def)
qed

section \<open>Поиск по исходному и sleep-множеству\<close>

text \<open>
  Взаимный поиск. \<open>tso_source_sleep_explore\<close> в терминальном
  состоянии возвращает пустую трассу, иначе обходит порядок акторов.
  \<open>tso_source_sleep_from\<close> следует актору только если он разрешён, не
  спит и принадлежит \<open>Src s\<close>; ребёнок получает обновлённое
  sleep-множество, а родитель продолжает обход, добавив актора в
  sleep-множество.
\<close>

fun tso_source_sleep_explore ::
  "nat \<Rightarrow> program \<Rightarrow> tso_state \<Rightarrow> tactor set \<Rightarrow> (tso_state \<Rightarrow> tactor set) \<Rightarrow>
    tactor list set"
and tso_source_sleep_from ::
  "nat \<Rightarrow> program \<Rightarrow> tso_state \<Rightarrow> tactor set \<Rightarrow> (tso_state \<Rightarrow> tactor set) \<Rightarrow>
    tactor list \<Rightarrow> tactor list set"
where
  "tso_source_sleep_explore 0 P s Sleep Src =
     (if tso_terminal P s then {[]} else {})"
| "tso_source_sleep_explore (Suc fuel) P s Sleep Src =
     (if tso_terminal P s then {[]}
      else tso_source_sleep_from fuel P s Sleep Src (tso_actor_order P))"
| "tso_source_sleep_from fuel P s Sleep Src [] = {}"
| "tso_source_sleep_from fuel P s Sleep Src (actor # actors) =
     (if tso_enabled P actor s \<and> actor \<notin> Sleep \<and> actor \<in> Src s then
        (#) actor ` tso_source_sleep_explore fuel P (tso_exec P actor s)
              (tso_sleep_update P s actor Sleep) Src
        \<union> tso_source_sleep_from fuel P s (insert actor Sleep) Src actors
      else tso_source_sleep_from fuel P s Sleep Src actors)"

text \<open>
  В терминальном состоянии поиск возвращает множество из одной
  пустой трассы. Это базовый случай обхода.
\<close>

lemma tso_source_sleep_explore_terminal:
  assumes "tso_terminal P s"
  shows "tso_source_sleep_explore fuel P s Sleep Src = {[]}"
  by (cases fuel) (simp_all add: assms)

text \<open>
  Если актор запрещён, спит или не входит в исходное множество,
  обход списка пропускает его. Лемма раскрывает отрицательную ветвь.
\<close>

lemma tso_source_sleep_from_skip:
  assumes neg: "\<not> (tso_enabled P actor s \<and> actor \<notin> Sleep \<and> actor \<in> Src s)"
  shows "tso_source_sleep_from fuel P s Sleep Src (actor # actors) =
    tso_source_sleep_from fuel P s Sleep Src actors"
proof -
  have unfold: "tso_source_sleep_from fuel P s Sleep Src (actor # actors) =
      (if tso_enabled P actor s \<and> actor \<notin> Sleep \<and> actor \<in> Src s then
         (#) actor ` tso_source_sleep_explore fuel P (tso_exec P actor s)
               (tso_sleep_update P s actor Sleep) Src
         \<union> tso_source_sleep_from fuel P s (insert actor Sleep) Src actors
       else tso_source_sleep_from fuel P s Sleep Src actors)"
    by simp
  show ?thesis using unfold neg by (simp only: if_False)
qed

text \<open>
  Если актор разрешён, бодрствует и входит в исходное множество,
  обход объединяет продолжения через него с обходом остальных
  акторов. Лемма раскрывает положительную ветвь.
\<close>

lemma tso_source_sleep_from_take:
  assumes en: "tso_enabled P actor s"
    and awake: "actor \<notin> Sleep"
    and src: "actor \<in> Src s"
  shows "tso_source_sleep_from fuel P s Sleep Src (actor # actors) =
    (#) actor ` tso_source_sleep_explore fuel P (tso_exec P actor s)
          (tso_sleep_update P s actor Sleep) Src
    \<union> tso_source_sleep_from fuel P s (insert actor Sleep) Src actors"
proof -
  have "tso_enabled P actor s \<and> actor \<notin> Sleep \<and> actor \<in> Src s"
    using en awake src by simp
  then show ?thesis by simp
qed

text \<open>
  Если рекурсивный поиск возвращает только исполнимые трассы, то же
  верно для обхода списка. Лемма служит шагом индукции
  исполнимости.
\<close>

lemma tso_source_sleep_from_run:
  assumes ih: "\<And>P s Sleep Src w.
      w \<in> tso_source_sleep_explore fuel P s Sleep Src \<Longrightarrow> tso_run P s w \<noteq> None"
    and mem: "w \<in> tso_source_sleep_from fuel P s Sleep Src actors"
  shows "tso_run P s w \<noteq> None"
  using mem
proof (induct actors arbitrary: Sleep w)
  case Nil
  then show ?case by simp
next
  case (Cons actor actors)
  show ?case
  proof (cases "tso_enabled P actor s \<and> actor \<notin> Sleep \<and> actor \<in> Src s")
    case False
    have skip: "tso_source_sleep_from fuel P s Sleep Src (actor # actors) =
        tso_source_sleep_from fuel P s Sleep Src actors"
      using False by (rule tso_source_sleep_from_skip)
    have "w \<in> tso_source_sleep_from fuel P s Sleep Src actors"
      using Cons.prems skip by simp
    then show ?thesis by (rule Cons.hyps)
  next
    case True
    then have en: "tso_enabled P actor s" and awake: "actor \<notin> Sleep"
      and src: "actor \<in> Src s" by simp_all
    have take: "tso_source_sleep_from fuel P s Sleep Src (actor # actors) =
        (#) actor ` tso_source_sleep_explore fuel P (tso_exec P actor s)
              (tso_sleep_update P s actor Sleep) Src
        \<union> tso_source_sleep_from fuel P s (insert actor Sleep) Src actors"
      using en awake src by (rule tso_source_sleep_from_take)
    have mem': "w \<in> (#) actor ` tso_source_sleep_explore fuel P (tso_exec P actor s)
          (tso_sleep_update P s actor Sleep) Src
        \<union> tso_source_sleep_from fuel P s (insert actor Sleep) Src actors"
      using Cons.prems take by simp
    show ?thesis
    proof (cases "w \<in> tso_source_sleep_from fuel P s (insert actor Sleep) Src actors")
      case True
      then show ?thesis by (rule Cons.hyps)
    next
      case False
      then obtain v where w: "w = actor # v"
        and child: "v \<in> tso_source_sleep_explore fuel P (tso_exec P actor s)
          (tso_sleep_update P s actor Sleep) Src"
        using mem' by auto
      have step: "tso_step P actor s = Some (tso_exec P actor s)"
        by (rule tso_enabled_step_exec[OF en])
      have "tso_run P (tso_exec P actor s) v \<noteq> None"
        by (rule ih[OF child])
      then show ?thesis using w step by simp
    qed
  qed
qed

text \<open>
  Каждая найденная последовательность исполнима из исходного
  состояния.
\<close>

lemma tso_source_sleep_explore_run:
  "w \<in> tso_source_sleep_explore fuel P s Sleep Src \<Longrightarrow> tso_run P s w \<noteq> None"
proof (induct fuel arbitrary: P s Sleep Src w)
  case (0 P s Sleep Src w)
  then show ?case by (cases "tso_terminal P s") auto
next
  case (Suc fuel P s Sleep Src w)
  show ?case
  proof (cases "tso_terminal P s")
    case True
    then have "w = []" using Suc.prems by simp
    then show ?thesis by simp
  next
    case False
    have mem: "w \<in> tso_source_sleep_from fuel P s Sleep Src (tso_actor_order P)"
      using Suc.prems False by simp
    have ih: "\<And>P s Sleep Src w.
        w \<in> tso_source_sleep_explore fuel P s Sleep Src \<Longrightarrow> tso_run P s w \<noteq> None"
      using Suc.hyps by blast
    show ?thesis by (rule tso_source_sleep_from_run[OF ih mem])
  qed
qed

text \<open>
  Если рекурсивный поиск возвращает только прогоны до терминального
  состояния, то же верно для обхода списка. Лемма служит шагом
  индукции максимальности.
\<close>

lemma tso_source_sleep_from_maximal:
  assumes ih: "\<And>P s Sleep Src w.
      w \<in> tso_source_sleep_explore fuel P s Sleep Src \<Longrightarrow>
        \<exists>s'. tso_run P s w = Some s' \<and> tso_terminal P s'"
    and mem: "w \<in> tso_source_sleep_from fuel P s Sleep Src actors"
  shows "\<exists>s'. tso_run P s w = Some s' \<and> tso_terminal P s'"
  using mem
proof (induct actors arbitrary: Sleep w)
  case Nil
  then show ?case by simp
next
  case (Cons actor actors)
  show ?case
  proof (cases "tso_enabled P actor s \<and> actor \<notin> Sleep \<and> actor \<in> Src s")
    case False
    have skip: "tso_source_sleep_from fuel P s Sleep Src (actor # actors) =
        tso_source_sleep_from fuel P s Sleep Src actors"
      using False by (rule tso_source_sleep_from_skip)
    have "w \<in> tso_source_sleep_from fuel P s Sleep Src actors"
      using Cons.prems skip by simp
    then show ?thesis by (rule Cons.hyps)
  next
    case True
    then have en: "tso_enabled P actor s" and awake: "actor \<notin> Sleep"
      and src: "actor \<in> Src s" by simp_all
    have take: "tso_source_sleep_from fuel P s Sleep Src (actor # actors) =
        (#) actor ` tso_source_sleep_explore fuel P (tso_exec P actor s)
              (tso_sleep_update P s actor Sleep) Src
        \<union> tso_source_sleep_from fuel P s (insert actor Sleep) Src actors"
      using en awake src by (rule tso_source_sleep_from_take)
    have mem': "w \<in> (#) actor ` tso_source_sleep_explore fuel P (tso_exec P actor s)
          (tso_sleep_update P s actor Sleep) Src
        \<union> tso_source_sleep_from fuel P s (insert actor Sleep) Src actors"
      using Cons.prems take by simp
    show ?thesis
    proof (cases "w \<in> tso_source_sleep_from fuel P s (insert actor Sleep) Src actors")
      case True
      then show ?thesis by (rule Cons.hyps)
    next
      case False
      then obtain v where w: "w = actor # v"
        and child: "v \<in> tso_source_sleep_explore fuel P (tso_exec P actor s)
          (tso_sleep_update P s actor Sleep) Src"
        using mem' by auto
      obtain sf where run_child: "tso_run P (tso_exec P actor s) v = Some sf"
        and fin: "tso_terminal P sf"
        using ih[OF child] by blast
      have step: "tso_step P actor s = Some (tso_exec P actor s)"
        by (rule tso_enabled_step_exec[OF en])
      have "tso_run P s (actor # v) = Some sf" using step run_child by simp
      then show ?thesis using w fin by blast
    qed
  qed
qed

text \<open>
  Каждая найденная последовательность является максимальным
  прогоном.
\<close>

lemma tso_source_sleep_explore_maximal:
  assumes "w \<in> tso_source_sleep_explore fuel P s Sleep Src"
  shows "tso_maximal_run P s w"
proof -
  have gen: "\<And>P s Sleep Src w.
      w \<in> tso_source_sleep_explore fuel P s Sleep Src \<Longrightarrow>
        \<exists>s'. tso_run P s w = Some s' \<and> tso_terminal P s'"
  proof (induct fuel)
    case (0 P s Sleep Src w)
    then show ?case by (cases "tso_terminal P s") (auto simp: tso_maximal_run_def)
  next
    case (Suc fuel P s Sleep Src w)
    show ?case
    proof (cases "tso_terminal P s")
      case True
      then have "w = []" using Suc.prems by simp
      then show ?thesis using True by (simp add: tso_maximal_run_def)
    next
      case False
      have mem: "w \<in> tso_source_sleep_from fuel P s Sleep Src (tso_actor_order P)"
        using Suc.prems False by simp
      have ih: "\<And>P s Sleep Src w.
          w \<in> tso_source_sleep_explore fuel P s Sleep Src \<Longrightarrow>
            \<exists>s'. tso_run P s w = Some s' \<and> tso_terminal P s'"
        using Suc.hyps by blast
      show ?thesis by (rule tso_source_sleep_from_maximal[OF ih mem])
    qed
  qed
  then show ?thesis using assms by (auto simp: tso_maximal_run_def)
qed

section \<open>Накопление sleep-множества вдоль порядка\<close>

text \<open>
  Sleep-множество перед выбором актора: исходное \<open>Sleep\<close> вместе со
  всеми разрешёнными бодрствующими акторами из исходного множества,
  чей ранг меньше ранга данного актора. Именно это множество поиск
  накопит к моменту выбора актора.
\<close>

definition tso_source_sleep_before ::
  "program \<Rightarrow> tso_state \<Rightarrow> tactor set \<Rightarrow> (tso_state \<Rightarrow> tactor set) \<Rightarrow> tactor \<Rightarrow>
    tactor set"
where
  "tso_source_sleep_before P s Sleep Src actor =
     Sleep \<union> {other. tso_actor_rank P other < tso_actor_rank P actor \<and>
                    tso_enabled P other s \<and> other \<notin> Sleep \<and> other \<in> Src s}"

text \<open>
  Если актор не спит в исходном множестве, он не спит и в
  \<open>tso_source_sleep_before\<close>: в добавку входят только акторы меньшего
  ранга.
\<close>

lemma tso_source_sleep_before_awake:
  assumes "actor \<notin> Sleep"
  shows "actor \<notin> tso_source_sleep_before P s Sleep Src actor"
  using assms by (auto simp: tso_source_sleep_before_def)

text \<open>
  Промежуточное sleep-множество при обходе с позиции ранга \<open>k\<close> до
  данного актора: исходное \<open>Sleep\<close> вместе с разрешёнными
  бодрствующими исходными акторами, чей ранг лежит в полуинтервале
  от \<open>k\<close> до ранга актора. Определение нужно для индукции по позиции
  в списке.
\<close>

definition tso_source_sleep_reach ::
  "program \<Rightarrow> tso_state \<Rightarrow> tactor set \<Rightarrow> (tso_state \<Rightarrow> tactor set) \<Rightarrow> nat \<Rightarrow>
    tactor \<Rightarrow> tactor set"
where
  "tso_source_sleep_reach P s Sleep Src k actor =
     Sleep \<union> {other. k \<le> tso_actor_rank P other \<and>
                    tso_actor_rank P other < tso_actor_rank P actor \<and>
                    tso_enabled P other s \<and> other \<notin> Sleep \<and> other \<in> Src s}"

text \<open>
  Когда позиция обхода достигает ранга актора, промежуточное
  множество совпадает с исходным \<open>Sleep\<close>: полуинтервал пуст.
\<close>

lemma tso_source_sleep_reach_self:
  "tso_source_sleep_reach P s Sleep Src (tso_actor_rank P actor) actor = Sleep"
  by (auto simp: tso_source_sleep_reach_def)

text \<open>
  При нулевой позиции промежуточное множество совпадает с
  \<open>tso_source_sleep_before\<close>. Лемма связывает начало полного обхода с
  множеством перед выбором актора.
\<close>

lemma tso_source_sleep_reach_zero:
  "tso_source_sleep_reach P s Sleep Src 0 actor =
     tso_source_sleep_before P s Sleep Src actor"
  by (auto simp: tso_source_sleep_reach_def tso_source_sleep_before_def)

text \<open>
  Шаг обхода с позиции \<open>k\<close> к \<open>Suc k\<close> обновляет sleep-множество так
  же, как \<open>tso_source_sleep_from\<close>: если актор ранга \<open>k\<close> разрешён,
  бодрствует и исходный, он добавляется в \<open>Sleep\<close>. Равенство нужно,
  чтобы индукция по списку совпадала с накоплением множества.
\<close>

lemma tso_source_sleep_reach_step:
  assumes kq: "k < tso_actor_rank P actor"
    and bound: "k < tso_n_actors P"
  shows "tso_source_sleep_reach P s Sleep Src k actor =
    tso_source_sleep_reach P s
      (if tso_enabled P (tso_actor_of_rank P k) s \<and>
          tso_actor_of_rank P k \<notin> Sleep \<and>
          tso_actor_of_rank P k \<in> Src s
       then insert (tso_actor_of_rank P k) Sleep else Sleep)
      Src (Suc k) actor"
proof (rule set_eqI)
  fix other
  let ?kactor = "tso_actor_of_rank P k"
  let ?Sleep' = "if tso_enabled P ?kactor s \<and> ?kactor \<notin> Sleep \<and> ?kactor \<in> Src s
                 then insert ?kactor Sleep else Sleep"
  have rank_k: "tso_actor_rank P ?kactor = k"
    by (rule tso_actor_rank_of_rank[OF bound])
  show "other \<in> tso_source_sleep_reach P s Sleep Src k actor \<longleftrightarrow>
      other \<in> tso_source_sleep_reach P s ?Sleep' Src (Suc k) actor"
  proof (cases "tso_enabled P ?kactor s \<and> ?kactor \<notin> Sleep \<and> ?kactor \<in> Src s")
    case True
    have sleep_eq: "?Sleep' = insert ?kactor Sleep" using True by simp
    have en_k: "tso_enabled P ?kactor s" and awake_k: "?kactor \<notin> Sleep"
      and src_k: "?kactor \<in> Src s" using True by simp_all
    show ?thesis
    proof
      assume left: "other \<in> tso_source_sleep_reach P s Sleep Src k actor"
      show "other \<in> tso_source_sleep_reach P s ?Sleep' Src (Suc k) actor"
      proof (cases "other \<in> Sleep")
        case True
        then show ?thesis using sleep_eq by (simp add: tso_source_sleep_reach_def)
      next
        case False
        have extra: "k \<le> tso_actor_rank P other \<and>
            tso_actor_rank P other < tso_actor_rank P actor \<and>
            tso_enabled P other s \<and> other \<notin> Sleep \<and> other \<in> Src s"
          using left False by (simp add: tso_source_sleep_reach_def)
        show ?thesis
        proof (cases "other = ?kactor")
          case True
          then show ?thesis using sleep_eq by (simp add: tso_source_sleep_reach_def)
        next
          case neq: False
          have "tso_actor_rank P other \<noteq> k"
          proof
            assume rank_eq: "tso_actor_rank P other = k"
            have pid: "tso_actor_pid other < n_procs P"
              using extra by (blast intro: tso_enabled_imp_pid_bound)
            have "tso_actor_of_rank P (tso_actor_rank P other) = other"
              by (rule tso_actor_of_rank_rank[OF pid])
            then have "other = ?kactor" using rank_eq by simp
            then show False using neq by simp
          qed
          then have "Suc k \<le> tso_actor_rank P other" using extra by simp
          then show ?thesis using extra sleep_eq by (simp add: tso_source_sleep_reach_def)
        qed
      qed
    next
      assume right: "other \<in> tso_source_sleep_reach P s ?Sleep' Src (Suc k) actor"
      show "other \<in> tso_source_sleep_reach P s Sleep Src k actor"
      proof (cases "other \<in> Sleep")
        case True
        then show ?thesis by (simp add: tso_source_sleep_reach_def)
      next
        case sleep_other: False
        show ?thesis
        proof (cases "other = ?kactor")
          case True
          have "k \<le> tso_actor_rank P other" using True rank_k by simp
          moreover have "tso_actor_rank P other < tso_actor_rank P actor"
            using True rank_k kq by simp
          moreover have "tso_enabled P other s" using True en_k by simp
          moreover have "other \<notin> Sleep" using True awake_k by simp
          moreover have "other \<in> Src s" using True src_k by simp
          ultimately show ?thesis by (simp add: tso_source_sleep_reach_def)
        next
          case neq: False
          have extra: "Suc k \<le> tso_actor_rank P other \<and>
              tso_actor_rank P other < tso_actor_rank P actor \<and>
              tso_enabled P other s \<and> other \<notin> ?Sleep' \<and> other \<in> Src s"
            using right sleep_other neq sleep_eq by (simp add: tso_source_sleep_reach_def)
          then have "other \<notin> Sleep" using sleep_eq by simp
          then have "k \<le> tso_actor_rank P other" using extra by simp
          then show ?thesis using extra \<open>other \<notin> Sleep\<close> by (simp add: tso_source_sleep_reach_def)
        qed
      qed
    qed
  next
    case False
    have neg: "\<not> (tso_enabled P ?kactor s \<and> ?kactor \<notin> Sleep \<and> ?kactor \<in> Src s)"
      using False by blast
    have sleep_eq: "?Sleep' = Sleep" using neg by (simp add: if_not_P)
    show ?thesis
    proof
      assume left: "other \<in> tso_source_sleep_reach P s Sleep Src k actor"
      show "other \<in> tso_source_sleep_reach P s ?Sleep' Src (Suc k) actor"
      proof (cases "other \<in> Sleep")
        case True
        then show ?thesis using sleep_eq by (simp add: tso_source_sleep_reach_def)
      next
        case False
        have extra: "k \<le> tso_actor_rank P other \<and>
            tso_actor_rank P other < tso_actor_rank P actor \<and>
            tso_enabled P other s \<and> other \<notin> Sleep \<and> other \<in> Src s"
          using left False by (simp add: tso_source_sleep_reach_def)
        have "tso_actor_rank P other \<noteq> k"
        proof
          assume rank_eq: "tso_actor_rank P other = k"
          have pid: "tso_actor_pid other < n_procs P"
            using extra by (blast intro: tso_enabled_imp_pid_bound)
          have "other = ?kactor"
          proof -
            have "tso_actor_of_rank P (tso_actor_rank P other) = other"
              by (rule tso_actor_of_rank_rank[OF pid])
            then show ?thesis using rank_eq by simp
          qed
          then show False using extra neg by blast
        qed
        then have "Suc k \<le> tso_actor_rank P other" using extra by simp
        then show ?thesis using extra sleep_eq by (simp add: tso_source_sleep_reach_def)
      qed
    next
      assume right: "other \<in> tso_source_sleep_reach P s ?Sleep' Src (Suc k) actor"
      show "other \<in> tso_source_sleep_reach P s Sleep Src k actor"
      proof (cases "other \<in> Sleep")
        case True
        then show ?thesis by (simp add: tso_source_sleep_reach_def)
      next
        case False
        have extra: "Suc k \<le> tso_actor_rank P other \<and>
            tso_actor_rank P other < tso_actor_rank P actor \<and>
            tso_enabled P other s \<and> other \<notin> Sleep \<and> other \<in> Src s"
          using right False sleep_eq by (simp add: tso_source_sleep_reach_def)
        then have "k \<le> tso_actor_rank P other" by simp
        then show ?thesis using extra by (simp add: tso_source_sleep_reach_def)
      qed
    qed
  qed
qed

text \<open>
  Если хвост найден из состояния после шага актора со
  sleep-множеством, обновлённым от промежуточного множества позиции
  \<open>k\<close>, и ранг актора не меньше \<open>k\<close>, то полная последовательность
  принадлежит обходу хвоста порядка с позиции \<open>k\<close>. Лемма поднимает
  найденную трассу вдоль оставшегося списка акторов.
\<close>

lemma tso_source_sleep_from_ge:
  assumes kq: "k \<le> tso_actor_rank P actor"
    and qn: "tso_actor_rank P actor < tso_n_actors P"
    and en: "tso_enabled P actor s"
    and awake: "actor \<notin> Sleep"
    and src: "actor \<in> Src s"
    and child: "v \<in> tso_source_sleep_explore fuel P (tso_exec P actor s)
      (tso_sleep_update P s actor
        (tso_source_sleep_reach P s Sleep Src k actor))
      Src"
  shows "actor # v \<in> tso_source_sleep_from fuel P s Sleep Src (tso_actors_from P k)"
proof -
  have gen: "\<forall>d. \<forall>k Sleep. tso_actor_rank P actor - k = d \<longrightarrow>
      k \<le> tso_actor_rank P actor \<longrightarrow> actor \<notin> Sleep \<longrightarrow>
      v \<in> tso_source_sleep_explore fuel P (tso_exec P actor s)
        (tso_sleep_update P s actor
          (tso_source_sleep_reach P s Sleep Src k actor)) Src \<longrightarrow>
      actor # v \<in> tso_source_sleep_from fuel P s Sleep Src (tso_actors_from P k)"
  proof (rule allI)
    fix d
    show "\<forall>k Sleep. tso_actor_rank P actor - k = d \<longrightarrow>
        k \<le> tso_actor_rank P actor \<longrightarrow> actor \<notin> Sleep \<longrightarrow>
        v \<in> tso_source_sleep_explore fuel P (tso_exec P actor s)
          (tso_sleep_update P s actor
            (tso_source_sleep_reach P s Sleep Src k actor)) Src \<longrightarrow>
        actor # v \<in> tso_source_sleep_from fuel P s Sleep Src (tso_actors_from P k)"
    proof (induct d)
      case 0
      show ?case
      proof (intro allI impI)
        fix k Sleep
        assume d0: "tso_actor_rank P actor - k = 0"
          and kq': "k \<le> tso_actor_rank P actor"
          and awake': "actor \<notin> Sleep"
          and child': "v \<in> tso_source_sleep_explore fuel P (tso_exec P actor s)
            (tso_sleep_update P s actor
              (tso_source_sleep_reach P s Sleep Src k actor)) Src"
        have k_eq: "k = tso_actor_rank P actor" using d0 kq' by simp
        have reach: "tso_source_sleep_reach P s Sleep Src k actor = Sleep"
          using k_eq by (simp add: tso_source_sleep_reach_self)
        have child'': "v \<in> tso_source_sleep_explore fuel P (tso_exec P actor s)
            (tso_sleep_update P s actor Sleep) Src"
          using child' reach by simp
        have rank_lt: "tso_actor_rank P actor < tso_n_actors P" by (rule qn)
        have actor_eq: "tso_actor_of_rank P k = actor"
          using k_eq tso_actor_of_rank_rank[OF tso_enabled_imp_pid_bound[OF en]] by simp
        have range: "tso_actors_from P k =
            actor # tso_actors_from P (Suc k)"
          using tso_actors_from_Suc[OF rank_lt] k_eq actor_eq by simp
        have take: "tso_source_sleep_from fuel P s Sleep Src
              (actor # tso_actors_from P (Suc k)) =
            (#) actor ` tso_source_sleep_explore fuel P (tso_exec P actor s)
                  (tso_sleep_update P s actor Sleep) Src
            \<union> tso_source_sleep_from fuel P s (insert actor Sleep) Src
                  (tso_actors_from P (Suc k))"
          using en awake' src by (rule tso_source_sleep_from_take)
        have "actor # v \<in> (#) actor ` tso_source_sleep_explore fuel P
              (tso_exec P actor s) (tso_sleep_update P s actor Sleep) Src"
          using child'' by simp
        then show "actor # v \<in>
            tso_source_sleep_from fuel P s Sleep Src (tso_actors_from P k)"
          using range take by simp
      qed
    next
      case (Suc d)
      show ?case
      proof (intro allI impI)
        fix k Sleep
        assume dS: "tso_actor_rank P actor - k = Suc d"
          and kq': "k \<le> tso_actor_rank P actor"
          and awake': "actor \<notin> Sleep"
          and child': "v \<in> tso_source_sleep_explore fuel P (tso_exec P actor s)
            (tso_sleep_update P s actor
              (tso_source_sleep_reach P s Sleep Src k actor)) Src"
        have k_lt: "k < tso_actor_rank P actor" using dS kq' by simp
        have k_bound: "k < tso_n_actors P" using k_lt qn by simp
        have range: "tso_actors_from P k =
            tso_actor_of_rank P k # tso_actors_from P (Suc k)"
          by (rule tso_actors_from_Suc[OF k_bound])
        let ?kactor = "tso_actor_of_rank P k"
        let ?Sleep' = "if tso_enabled P ?kactor s \<and> ?kactor \<notin> Sleep \<and> ?kactor \<in> Src s
                       then insert ?kactor Sleep else Sleep"
        have reach: "tso_source_sleep_reach P s Sleep Src k actor =
            tso_source_sleep_reach P s ?Sleep' Src (Suc k) actor"
          by (rule tso_source_sleep_reach_step[OF k_lt k_bound])
        have actor_ne: "actor \<noteq> ?kactor"
        proof
          assume "actor = ?kactor"
          then have "tso_actor_rank P actor = k"
            using tso_actor_rank_of_rank[OF k_bound] by simp
          then show False using k_lt by simp
        qed
        have awake'': "actor \<notin> ?Sleep'" using awake' actor_ne by auto
        have child'': "v \<in> tso_source_sleep_explore fuel P (tso_exec P actor s)
            (tso_sleep_update P s actor
              (tso_source_sleep_reach P s ?Sleep' Src (Suc k) actor)) Src"
          using child' reach by simp
        have d_next: "tso_actor_rank P actor - Suc k = d" using dS k_lt by simp
        have "Suc k \<le> tso_actor_rank P actor" using k_lt by simp
        have ih: "actor # v \<in>
            tso_source_sleep_from fuel P s ?Sleep' Src (tso_actors_from P (Suc k))"
          using Suc.hyps d_next \<open>Suc k \<le> tso_actor_rank P actor\<close> awake'' child'' by blast
        show "actor # v \<in>
            tso_source_sleep_from fuel P s Sleep Src (tso_actors_from P k)"
        proof (cases "tso_enabled P ?kactor s \<and> ?kactor \<notin> Sleep \<and> ?kactor \<in> Src s")
          case True
          then have en_k: "tso_enabled P ?kactor s" and awake_k: "?kactor \<notin> Sleep"
            and src_k: "?kactor \<in> Src s" by simp_all
          have take: "tso_source_sleep_from fuel P s Sleep Src
                (?kactor # tso_actors_from P (Suc k)) =
              (#) ?kactor ` tso_source_sleep_explore fuel P (tso_exec P ?kactor s)
                    (tso_sleep_update P s ?kactor Sleep) Src
              \<union> tso_source_sleep_from fuel P s (insert ?kactor Sleep) Src
                    (tso_actors_from P (Suc k))"
            using en_k awake_k src_k by (rule tso_source_sleep_from_take)
          have "?Sleep' = insert ?kactor Sleep" using True by simp
          then have "actor # v \<in>
              tso_source_sleep_from fuel P s (insert ?kactor Sleep) Src
                (tso_actors_from P (Suc k))"
            using ih by simp
          then show ?thesis using range take by simp
        next
          case False
          have skip: "tso_source_sleep_from fuel P s Sleep Src
                (?kactor # tso_actors_from P (Suc k)) =
              tso_source_sleep_from fuel P s Sleep Src (tso_actors_from P (Suc k))"
            using False by (rule tso_source_sleep_from_skip)
          have "?Sleep' = Sleep" using False by (simp only: if_False)
          then have "actor # v \<in>
              tso_source_sleep_from fuel P s Sleep Src (tso_actors_from P (Suc k))"
            using ih by simp
          then show ?thesis using range skip by simp
        qed
      qed
    qed
  qed
  show ?thesis using gen kq awake child by blast
qed

text \<open>
  Если состояние нетерминально, актор разрешён, бодрствует и
  исходный, а хвост найден после шага со sleep-множеством,
  обновлённым от \<open>tso_source_sleep_before\<close>, то полная
  последовательность принадлежит поиску родителя. Это правило
  сборки найденной трассы.
\<close>

lemma tso_source_sleep_explore_mem:
  assumes nt: "\<not> tso_terminal P s"
    and en: "tso_enabled P actor s"
    and awake: "actor \<notin> Sleep"
    and src: "actor \<in> Src s"
    and child: "v \<in> tso_source_sleep_explore fuel P (tso_exec P actor s)
      (tso_sleep_update P s actor
        (tso_source_sleep_before P s Sleep Src actor))
      Src"
  shows "actor # v \<in> tso_source_sleep_explore (Suc fuel) P s Sleep Src"
proof -
  have bound: "tso_actor_rank P actor < tso_n_actors P"
    by (rule tso_enabled_imp_rank_bound[OF en])
  have child': "v \<in> tso_source_sleep_explore fuel P (tso_exec P actor s)
      (tso_sleep_update P s actor
        (tso_source_sleep_reach P s Sleep Src 0 actor))
      Src"
    using child by (simp add: tso_source_sleep_reach_zero)
  have "actor # v \<in>
      tso_source_sleep_from fuel P s Sleep Src (tso_actors_from P 0)"
    by (rule tso_source_sleep_from_ge[OF _ bound en awake src child']) simp
  then show ?thesis using nt by (simp add: tso_actors_from_zero)
qed

section \<open>Покрытие поиска\<close>

text \<open>
  Если бодрствующая часть \<open>Src\<close> исходна при любом состоянии и любом
  sleep-множестве, sleep-множество пусто и длина максимального
  прогона не превосходит топлива, то поиск находит эквивалентную
  трассу. Доказательство выбирает бодрствующее исходное начало,
  применяет индукцию к хвосту и собирает трассу через
  \<open>tso_source_sleep_explore_mem\<close>. Индукционное утверждение сильнее
  цели и не требует пустого sleep-множества внутри рекурсии.
\<close>

lemma tso_source_sleep_covers:
  assumes src: "\<forall>s' Sleep'. tso_awake_source P s' Sleep' (Src s')"
    and sleep0: "Sleep = {}"
    and fuel: "length w \<le> fuel"
    and max: "tso_maximal_run P s w"
  shows "\<exists>w'. w' \<in> tso_source_sleep_explore fuel P s Sleep Src \<and>
              tso_trace_equiv P s w w'"
proof -
  have gen: "\<forall>s Sleep w.
      length w \<le> fuel \<longrightarrow> tso_maximal_run P s w \<longrightarrow>
      (\<exists>w'. w' \<in> tso_source_sleep_explore fuel P s Sleep Src \<and>
            tso_trace_equiv P s w w')"
    for fuel
  proof (induct fuel)
    case 0
    show ?case
    proof (intro allI impI)
      fix s Sleep w
      assume fuel0: "length w \<le> 0"
        and max0: "tso_maximal_run P s w"
      have wnil: "w = []" using fuel0 by simp
      have "tso_terminal P s" using max0 wnil by (simp add: tso_maximal_run_def)
      have mem0: "[] \<in> tso_source_sleep_explore 0 P s Sleep Src"
        using \<open>tso_terminal P s\<close> by (simp add: tso_source_sleep_explore_terminal)
      show "\<exists>w'. w' \<in> tso_source_sleep_explore 0 P s Sleep Src \<and>
          tso_trace_equiv P s w w'"
      proof (rule exI[where x = "[]"])
        show "[] \<in> tso_source_sleep_explore 0 P s Sleep Src \<and>
            tso_trace_equiv P s w []"
          using mem0 wnil tso_trace_equiv_refl by simp
      qed
    qed
  next
    case (Suc fuel)
    show ?case
    proof (intro allI impI)
      fix s Sleep w
      assume fuelS: "length w \<le> Suc fuel"
        and maxS: "tso_maximal_run P s w"
      show "\<exists>w'. w' \<in> tso_source_sleep_explore (Suc fuel) P s Sleep Src \<and>
          tso_trace_equiv P s w w'"
      proof (cases "tso_terminal P s")
        case True
        then have wnil: "w = []" using maxS by (simp add: tso_terminal_maximal_nil)
        have memS: "[] \<in> tso_source_sleep_explore (Suc fuel) P s Sleep Src"
          using True by (simp add: tso_source_sleep_explore_terminal)
        show ?thesis
        proof (rule exI[where x = "[]"])
          show "[] \<in> tso_source_sleep_explore (Suc fuel) P s Sleep Src \<and>
              tso_trace_equiv P s w []"
            using memS wnil tso_trace_equiv_refl by simp
        qed
      next
        case False
        obtain actor rest where w: "w = actor # rest"
          using maxS False by (cases w) (auto simp: tso_maximal_run_def tso_terminal_def)
        have awake_src: "tso_awake_source P s Sleep (Src s)" using src by simp
        have src_set: "tso_source_set P s {other \<in> Src s. other \<notin> Sleep}"
          using awake_src by (simp add: tso_awake_source_def)
        have nonempty: "w \<noteq> []" using w by simp
        obtain other w' where otherS: "other \<in> {other \<in> Src s. other \<notin> Sleep}"
          and eqv: "tso_trace_equiv P s w w'"
          and w'ne: "w' \<noteq> []"
          and hd: "hd w' = other"
          using tso_source_set_ex_head[OF src_set maxS nonempty] by blast
        have other_src: "other \<in> Src s" and other_awake: "other \<notin> Sleep"
          using otherS by simp_all
        have max': "tso_maximal_run P s w'"
          by (rule tso_trace_equiv_maximal[OF maxS eqv])
        obtain rest' where w': "w' = other # rest'"
          using w'ne hd by (cases w') auto
        have enq: "tso_enabled P other s"
          using tso_maximal_run_step[OF max'[unfolded w']] by simp
        have step: "tso_step P other s = Some (tso_exec P other s)"
          by (rule tso_enabled_step_exec[OF enq])
        have len_eq: "length w' = length w"
          using tso_trace_equiv_length[OF eqv] by simp
        have fuel_child: "length rest' \<le> fuel"
          using fuelS len_eq w' by simp
        have max_child: "tso_maximal_run P (tso_exec P other s) rest'"
          using tso_maximal_run_step[OF max'[unfolded w']] by simp
        let ?Sleepq = "tso_source_sleep_before P s Sleep Src other"
        let ?childSleep = "tso_sleep_update P s other ?Sleepq"
        have ih: "\<exists>v. v \<in> tso_source_sleep_explore fuel P
              (tso_exec P other s) ?childSleep Src \<and>
            tso_trace_equiv P (tso_exec P other s) rest' v"
          using Suc.hyps fuel_child max_child by blast
        obtain v where child_mem: "v \<in> tso_source_sleep_explore fuel P
            (tso_exec P other s) ?childSleep Src"
          and child_eqv: "tso_trace_equiv P (tso_exec P other s) rest' v"
          using ih by blast
        have mem: "other # v \<in> tso_source_sleep_explore (Suc fuel) P s Sleep Src"
          by (rule tso_source_sleep_explore_mem[OF False enq other_awake other_src child_mem])
        have eqv_child: "tso_trace_equiv P s (other # rest') (other # v)"
          by (rule tso_trace_equiv_cons[OF step child_eqv])
        have whole: "tso_trace_equiv P s w (other # v)"
        proof -
          have "tso_trace_equiv P s w' (other # v)" using eqv_child w' by simp
          then show ?thesis by (rule tso_trace_equiv_trans[OF eqv])
        qed
        show ?thesis
        proof (rule exI[where x = "other # v"])
          show "other # v \<in> tso_source_sleep_explore (Suc fuel) P s Sleep Src \<and>
              tso_trace_equiv P s w (other # v)"
            using mem whole by simp
        qed
      qed
    qed
  qed
  show ?thesis using gen fuel max sleep0 by blast
qed

text \<open>
  Для программы без переходов достаточно топлива не меньше меры
  состояния. Длина прогона ограничена мерой, поэтому покрытие
  следует из предыдущей леммы.
\<close>

corollary tso_source_sleep_covers_jump_free:
  assumes jf: "jump_free P"
    and pc: "\<forall>r < n_procs P. tpc_of s r \<le> length (code P r)"
    and src: "\<forall>s' Sleep'. tso_awake_source P s' Sleep' (Src s')"
    and sleep0: "Sleep = {}"
    and fuel: "tso_measure P s \<le> fuel"
    and max: "tso_maximal_run P s w"
  shows "\<exists>w'. w' \<in> tso_source_sleep_explore fuel P s Sleep Src \<and>
              tso_trace_equiv P s w w'"
proof -
  obtain sf where run: "tso_run P s w = Some sf"
    using max by (auto simp: tso_maximal_run_def)
  have "length w \<le> tso_measure P s"
    by (rule tso_jump_free_run_bounded[OF jf run pc])
  then have len: "length w \<le> fuel" using fuel by simp
  show ?thesis by (rule tso_source_sleep_covers[OF src sleep0 len max])
qed

section \<open>Корни дерева пробуждения\<close>

text \<open>
  Корни дерева: у листа это все акторы, у узла — акторы с
  существующей дочерней ветвью. Поиск по дереву следует только
  корням, поэтому определение нужно следующему файлу.
\<close>

definition tso_wt_roots :: "tso_wtree \<Rightarrow> tactor set" where
  "tso_wt_roots t = (case t of TsoWLeaf \<Rightarrow> UNIV | TsoWNode ch \<Rightarrow> {actor. ch actor \<noteq> None})"

text \<open>
  У листа множество корней универсально: покрытое дерево не
  ограничивает выбор актора дополнительными ветвями.
\<close>

lemma tso_wt_roots_leaf: "tso_wt_roots TsoWLeaf = UNIV"
  by (simp add: tso_wt_roots_def)

text \<open>
  После посева каждый актор списка является корнем. Доказательство
  использует покрытие одноэлементной последовательности и разбор
  листа или узла.
\<close>

lemma tso_wt_seed_root:
  assumes "actor \<in> set actors"
  shows "actor \<in> tso_wt_roots (tso_wt_seed actors t)"
proof -
  have "tso_wt_covered (tso_wt_seed actors t) [actor]"
    by (rule tso_wt_seed_covers[OF assms])
  then show ?thesis
  proof (cases "tso_wt_seed actors t")
    case TsoWLeaf
    then show ?thesis by (simp add: tso_wt_roots_def)
  next
    case (TsoWNode ch)
    have "tso_wt_covered (TsoWNode ch) [actor]"
      using \<open>tso_wt_covered (tso_wt_seed actors t) [actor]\<close> TsoWNode by simp
    then have "ch actor \<noteq> None" by (cases "ch actor") simp_all
    then show ?thesis using TsoWNode by (simp add: tso_wt_roots_def)
  qed
qed

end
