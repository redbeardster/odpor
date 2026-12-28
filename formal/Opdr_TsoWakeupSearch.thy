theory Opdr_TsoWakeupSearch
  imports Opdr_TsoSourceSleep
begin

text \<open>
  Wakeup-tree search for TSO actors. An open tree is seeded with every
  enabled actor outside the sleep set. A seeded search follows the same
  actors as sleep-set search, and therefore covers every Mazurkiewicz
  class whose maximal representative fits in the fuel.
\<close>

text \<open>
  Файл задаёт поиск по дереву пробуждения для акторов TSO. Открытое
  дерево после очистки спящих корней сеется всеми разрешёнными
  бодрствующими акторами. Сначала доказываются свойства открытости,
  детей и посева. Затем взаимный обход \<open>tso_wake_explore\<close> следует
  только корням дерева. Если дерево открыто, этот обход совпадает с
  поиском со sleep-множествами и потому покрывает каждый класс
  Мазуркевича, укладывающийся в топливо.
\<close>

section \<open>Открытые деревья и подготовка\<close>

text \<open>
  Дерево открыто, если это лист или узел без дочерних ветвей.
  Открытое дерево ещё не хранит дополнительных продолжений, поэтому
  его можно засеять всеми допустимыми корнями.
\<close>

fun tso_wt_open :: "tso_wtree \<Rightarrow> bool" where
  "tso_wt_open TsoWLeaf = True"
| "tso_wt_open (TsoWNode ch) = (\<forall>actor. ch actor = None)"

text \<open>
  Дочернее дерево актора: у листа остаётся лист, у узла берётся
  существующая ветвь либо пустое дерево. Операция передаёт ребёнку
  продолжения, которые начинаются после выбранного актора.
\<close>

fun tso_wt_child :: "tso_wtree \<Rightarrow> tactor \<Rightarrow> tso_wtree" where
  "tso_wt_child TsoWLeaf _ = TsoWLeaf"
| "tso_wt_child (TsoWNode ch) actor =
     (case ch actor of None \<Rightarrow> tso_wt_empty | Some t \<Rightarrow> t)"

text \<open>
  Список разрешённых акторов вне sleep-множества, в порядке
  \<open>tso_actor_order\<close>. Этот список используется для посева открытого
  дерева.
\<close>

definition tso_wake_seed_list :: "program \<Rightarrow> tso_state \<Rightarrow> tactor set \<Rightarrow> tactor list" where
  "tso_wake_seed_list P s Sleep =
     [actor\<leftarrow>tso_actor_order P. tso_enabled P actor s \<and> actor \<notin> Sleep]"

text \<open>
  Подготовка дерева: сначала удаляются спящие корни; если результат
  открыт, он сеется списком разрешённых бодрствующих акторов, иначе
  остаётся без посева. Так поиск открывает все допустимые начала,
  когда дерево ещё пусто.
\<close>

definition tso_wake_ready ::
  "program \<Rightarrow> tso_state \<Rightarrow> tactor set \<Rightarrow> tso_wtree \<Rightarrow> tso_wtree"
where
  "tso_wake_ready P s Sleep W =
     (let W' = tso_wt_remove_sleeping Sleep W in
      if tso_wt_open W' then tso_wt_seed (tso_wake_seed_list P s Sleep) W' else W')"

text \<open>
  Лист открыт. Это базовый случай открытости.
\<close>

lemma tso_wt_open_leaf: "tso_wt_open TsoWLeaf"
  by simp

text \<open>
  Пустое дерево открыто: у него нет дочерних ветвей. Начальное
  дерево поиска поэтому можно сеять.
\<close>

lemma tso_wt_open_empty: "tso_wt_open tso_wt_empty"
  by (simp add: tso_wt_empty_def)

text \<open>
  Удаление спящих корней сохраняет открытость. Если дерево было
  открытым, после очистки оно остаётся открытым.
\<close>

lemma tso_wt_remove_sleeping_open:
  assumes "tso_wt_open W"
  shows "tso_wt_open (tso_wt_remove_sleeping Sleep W)"
  using assms by (cases W) simp_all

text \<open>
  Вставка любой последовательности в лист оставляет лист. Лемма
  обобщает вставку пустой последовательности.
\<close>

lemma tso_wt_insert_leaf_any: "tso_wt_insert seq TsoWLeaf = TsoWLeaf"
  by (cases seq) simp_all

text \<open>
  Вставка пустой последовательности в открытое дерево даёт лист.
  Открытый узел не имеет ветвей, поэтому пустая вставка закрывает его
  как полностью покрытый.
\<close>

lemma tso_wt_insert_nil_open:
  assumes "tso_wt_open W"
  shows "tso_wt_insert [] W = TsoWLeaf"
  using assms by (cases W) simp_all

text \<open>
  Посев листа оставляет лист. Уже покрытое дерево не открывается
  заново.
\<close>

lemma tso_wt_seed_leaf: "tso_wt_seed actors TsoWLeaf = TsoWLeaf"
proof (induct actors)
  case Nil
  then show ?case by (simp add: tso_wt_seed_def)
next
  case (Cons actor actors)
  have "tso_wt_seed (actor # actors) TsoWLeaf =
      tso_wt_seed actors (tso_wt_insert [actor] TsoWLeaf)"
    by (simp add: tso_wt_seed_def)
  then show ?case using Cons.hyps by (simp add: tso_wt_insert_leaf_any)
qed

text \<open>
  Ребёнок листа снова лист. Покрытое продолжение остаётся покрытым.
\<close>

lemma tso_wt_child_leaf: "tso_wt_child TsoWLeaf actor = TsoWLeaf"
  by simp

text \<open>
  Если дерево открыто, ребёнок любого актора открыт: у открытого
  узла ветви отсутствуют, поэтому ребёнок — пустое дерево или лист.
\<close>

lemma tso_wt_open_children:
  assumes "tso_wt_open W"
  shows "tso_wt_open (tso_wt_child W actor)"
  using assms by (cases W) (simp_all add: tso_wt_empty_def)

text \<open>
  Если все дети дерева открыты, то после вставки одноэлементной
  последовательности дети тоже открыты. Вставка добавляет лист как
  ребёнка выбранного актора и не меняет остальные открытые ветви.
\<close>

lemma tso_wt_insert_singleton_children_open:
  assumes kids: "\<forall>other. tso_wt_open (tso_wt_child W other)"
  shows "tso_wt_open (tso_wt_child (tso_wt_insert [actor] W) other)"
proof (cases W)
  case TsoWLeaf
  then show ?thesis by (simp add: tso_wt_insert_leaf_any)
next
  case (TsoWNode ch)
  have old_open: "tso_wt_open (case ch actor of None \<Rightarrow> tso_wt_empty | Some t \<Rightarrow> t)"
  proof (cases "ch actor")
    case None
    then show ?thesis by (simp add: tso_wt_empty_def)
  next
    case (Some t)
    have child_q: "tso_wt_child W actor = t" using TsoWNode Some by simp
    have "tso_wt_open (tso_wt_child W actor)" using kids by (rule spec[where x = actor])
    then have "tso_wt_open t" using child_q by simp
    then show ?thesis using Some by simp
  qed
  have nil_leaf: "tso_wt_insert [] (case ch actor of None \<Rightarrow> tso_wt_empty | Some t \<Rightarrow> t) = TsoWLeaf"
    by (rule tso_wt_insert_nil_open[OF old_open])
  have ins: "tso_wt_insert [actor] W = TsoWNode (ch(actor := Some TsoWLeaf))"
    using TsoWNode nil_leaf by simp
  show ?thesis
  proof (cases "other = actor")
    case True
    then show ?thesis using ins by simp
  next
    case False
    have same: "tso_wt_child W other = tso_wt_child (tso_wt_insert [actor] W) other"
      using ins TsoWNode False by (cases "ch other") simp_all
    have "tso_wt_open (tso_wt_child W other)" using kids by (rule spec[where x = other])
    then show ?thesis using same by simp
  qed
qed

text \<open>
  Посев сохраняет открытость детей, если до посева все дети были
  открыты. Лемма нужна, чтобы после подготовки открытого дерева
  рекурсивный обход снова начинался с открытых детей.
\<close>

lemma tso_wt_seed_children_open:
  assumes kids: "\<forall>other. tso_wt_open (tso_wt_child W other)"
  shows "tso_wt_open (tso_wt_child (tso_wt_seed actors W) actor)"
  using kids
proof (induct actors arbitrary: W)
  case Nil
  then show ?case by (simp add: tso_wt_seed_def)
next
  case (Cons other others)
  have kids_ins: "\<forall>r. tso_wt_open (tso_wt_child (tso_wt_insert [other] W) r)"
  proof (rule allI)
    fix r
    show "tso_wt_open (tso_wt_child (tso_wt_insert [other] W) r)"
      by (rule tso_wt_insert_singleton_children_open[OF Cons.prems])
  qed
  have "tso_wt_seed (other # others) W = tso_wt_seed others (tso_wt_insert [other] W)"
    by (simp add: tso_wt_seed_def)
  then show ?case using Cons.hyps[OF kids_ins] by simp
qed

text \<open>
  Множество элементов списка посева совпадает с множеством
  разрешённых акторов вне sleep-множества. Каждый разрешённый актор
  имеет допустимый номер процесса и потому входит в порядок акторов.
\<close>

lemma tso_wake_seed_list_set:
  "set (tso_wake_seed_list P s Sleep) = {actor. tso_enabled P actor s \<and> actor \<notin> Sleep}"
proof (rule set_eqI)
  fix actor
  show "actor \<in> set (tso_wake_seed_list P s Sleep) \<longleftrightarrow>
      actor \<in> {other. tso_enabled P other s \<and> other \<notin> Sleep}"
  proof
    assume "actor \<in> set (tso_wake_seed_list P s Sleep)"
    then show "actor \<in> {other. tso_enabled P other s \<and> other \<notin> Sleep}"
      by (simp add: tso_wake_seed_list_def)
  next
    assume ain: "actor \<in> {other. tso_enabled P other s \<and> other \<notin> Sleep}"
    have "tso_enabled P actor s" using ain by simp
    then have "tso_actor_pid actor < n_procs P"
      by (rule tso_enabled_imp_pid_bound)
    then have "actor \<in> set (tso_actor_order P)"
      by (simp add: tso_actor_order_set)
    then show "actor \<in> set (tso_wake_seed_list P s Sleep)"
      using ain by (simp add: tso_wake_seed_list_def)
  qed
qed

text \<open>
  Если исходное дерево открыто, актор разрешён и не спит, то после
  подготовки он является корнем. Посев открывает все допустимые
  начала.
\<close>

lemma tso_wake_ready_open_root:
  assumes openW: "tso_wt_open W"
    and en: "tso_enabled P actor s"
    and awake: "actor \<notin> Sleep"
  shows "actor \<in> tso_wt_roots (tso_wake_ready P s Sleep W)"
proof -
  have open': "tso_wt_open (tso_wt_remove_sleeping Sleep W)"
    by (rule tso_wt_remove_sleeping_open[OF openW])
  have ready: "tso_wake_ready P s Sleep W =
      tso_wt_seed (tso_wake_seed_list P s Sleep) (tso_wt_remove_sleeping Sleep W)"
    using open' by (simp add: tso_wake_ready_def)
  have "actor \<in> set (tso_wake_seed_list P s Sleep)"
    using en awake tso_wake_seed_list_set by simp
  then have "actor \<in> tso_wt_roots (tso_wt_seed (tso_wake_seed_list P s Sleep)
      (tso_wt_remove_sleeping Sleep W))"
    by (rule tso_wt_seed_root)
  then show ?thesis using ready by simp
qed

text \<open>
  Если исходное дерево открыто, после подготовки ребёнок любого
  актора открыт. Рекурсивный вызов поэтому снова получает открытое
  дерево.
\<close>

lemma tso_wake_ready_child_open:
  assumes openW: "tso_wt_open W"
  shows "tso_wt_open (tso_wt_child (tso_wake_ready P s Sleep W) actor)"
proof -
  have open': "tso_wt_open (tso_wt_remove_sleeping Sleep W)"
    by (rule tso_wt_remove_sleeping_open[OF openW])
  have kids: "\<forall>other. tso_wt_open (tso_wt_child (tso_wt_remove_sleeping Sleep W) other)"
  proof (rule allI)
    fix other
    show "tso_wt_open (tso_wt_child (tso_wt_remove_sleeping Sleep W) other)"
      by (rule tso_wt_open_children[OF open'])
  qed
  have ready: "tso_wake_ready P s Sleep W =
      tso_wt_seed (tso_wake_seed_list P s Sleep) (tso_wt_remove_sleeping Sleep W)"
    using open' by (simp add: tso_wake_ready_def)
  have "tso_wt_open (tso_wt_child (tso_wt_seed (tso_wake_seed_list P s Sleep)
      (tso_wt_remove_sleeping Sleep W)) actor)"
    by (rule tso_wt_seed_children_open[OF kids])
  then show ?thesis using ready by simp
qed

section \<open>Обход по дереву пробуждения\<close>

text \<open>
  Взаимный поиск по дереву пробуждения. \<open>tso_wake_explore\<close> в
  терминальном состоянии возвращает пустую трассу, иначе готовит
  дерево и обходит порядок акторов. \<open>tso_wake_from\<close> следует актору
  только если он разрешён, не спит и является корнем; ребёнок
  получает дочернее дерево, а родитель продолжает обход с актором в
  sleep-множестве.
\<close>

fun tso_wake_explore ::
  "nat \<Rightarrow> program \<Rightarrow> tso_state \<Rightarrow> tactor set \<Rightarrow> tso_wtree \<Rightarrow> tactor list set"
and tso_wake_from ::
  "nat \<Rightarrow> program \<Rightarrow> tso_state \<Rightarrow> tactor set \<Rightarrow> tso_wtree \<Rightarrow> tactor list \<Rightarrow>
    tactor list set"
where
  "tso_wake_explore 0 P s Sleep W =
     (if tso_terminal P s then {[]} else {})"
| "tso_wake_explore (Suc fuel) P s Sleep W =
     (if tso_terminal P s then {[]}
      else tso_wake_from fuel P s Sleep (tso_wake_ready P s Sleep W) (tso_actor_order P))"
| "tso_wake_from fuel P s Sleep W [] = {}"
| "tso_wake_from fuel P s Sleep W (actor # actors) =
     (if tso_enabled P actor s \<and> actor \<notin> Sleep \<and> actor \<in> tso_wt_roots W then
        (#) actor ` tso_wake_explore fuel P (tso_exec P actor s)
              (tso_sleep_update P s actor Sleep)
              (tso_wt_child W actor)
        \<union> tso_wake_from fuel P s (insert actor Sleep) W actors
      else tso_wake_from fuel P s Sleep W actors)"

text \<open>
  Если актор запрещён, спит или не является корнем, обход списка
  пропускает его. Лемма раскрывает отрицательную ветвь
  \<open>tso_wake_from\<close>.
\<close>

lemma tso_wake_from_skip:
  assumes neg: "\<not> (tso_enabled P actor s \<and> actor \<notin> Sleep \<and> actor \<in> tso_wt_roots W)"
  shows "tso_wake_from fuel P s Sleep W (actor # actors) =
    tso_wake_from fuel P s Sleep W actors"
proof -
  have "tso_wake_from fuel P s Sleep W (actor # actors) =
      (if tso_enabled P actor s \<and> actor \<notin> Sleep \<and> actor \<in> tso_wt_roots W then
         (#) actor ` tso_wake_explore fuel P (tso_exec P actor s)
               (tso_sleep_update P s actor Sleep)
               (tso_wt_child W actor)
         \<union> tso_wake_from fuel P s (insert actor Sleep) W actors
       else tso_wake_from fuel P s Sleep W actors)"
    by simp
  then show ?thesis using neg by (simp add: if_not_P)
qed

text \<open>
  Если актор разрешён, бодрствует и является корнем, обход
  объединяет продолжения через него с обходом остальных акторов.
  Лемма раскрывает положительную ветвь \<open>tso_wake_from\<close>.
\<close>

lemma tso_wake_from_take:
  assumes en: "tso_enabled P actor s"
    and awake: "actor \<notin> Sleep"
    and root: "actor \<in> tso_wt_roots W"
  shows "tso_wake_from fuel P s Sleep W (actor # actors) =
    (#) actor ` tso_wake_explore fuel P (tso_exec P actor s)
          (tso_sleep_update P s actor Sleep)
          (tso_wt_child W actor)
    \<union> tso_wake_from fuel P s (insert actor Sleep) W actors"
proof -
  have guard: "tso_enabled P actor s \<and> actor \<notin> Sleep \<and> actor \<in> tso_wt_roots W"
    using en awake root by simp
  have "tso_wake_from fuel P s Sleep W (actor # actors) =
      (if tso_enabled P actor s \<and> actor \<notin> Sleep \<and> actor \<in> tso_wt_roots W then
         (#) actor ` tso_wake_explore fuel P (tso_exec P actor s)
               (tso_sleep_update P s actor Sleep)
               (tso_wt_child W actor)
         \<union> tso_wake_from fuel P s (insert actor Sleep) W actors
       else tso_wake_from fuel P s Sleep W actors)"
    by simp
  then show ?thesis using guard by simp
qed

text \<open>
  Если рекурсивный обход на открытых деревьях совпадает с поиском
  со sleep-множествами, все разрешённые бодрствующие акторы являются
  корнями, а дети открыты, то обход списка совпадает с
  \<open>tso_sleep_from\<close>. Дополнительное условие корня тогда не отсекает
  ни одного допустимого актора.
\<close>

lemma tso_wake_from_eq_sleep_from:
  assumes ih: "\<And>s Sleep W. tso_wt_open W \<Longrightarrow>
      tso_wake_explore fuel P s Sleep W = tso_sleep_explore fuel P s Sleep"
    and roots: "\<forall>actor. tso_enabled P actor s \<and> actor \<notin> Sleep \<longrightarrow>
        actor \<in> tso_wt_roots W"
    and kids: "\<forall>actor. tso_wt_open (tso_wt_child W actor)"
  shows "tso_wake_from fuel P s Sleep W actors = tso_sleep_from fuel P s Sleep actors"
  using roots
proof (induct actors arbitrary: Sleep)
  case Nil
  then show ?case by simp
next
  case (Cons actor actors)
  show ?case
  proof (cases "tso_enabled P actor s \<and> actor \<notin> Sleep")
    case False
    have wake_skip: "tso_wake_from fuel P s Sleep W (actor # actors) =
        tso_wake_from fuel P s Sleep W actors"
    proof (rule tso_wake_from_skip)
      show "\<not> (tso_enabled P actor s \<and> actor \<notin> Sleep \<and> actor \<in> tso_wt_roots W)"
        using False by simp
    qed
    have sleep_skip: "tso_sleep_from fuel P s Sleep (actor # actors) =
        tso_sleep_from fuel P s Sleep actors"
      using False by (rule tso_sleep_from_skip)
    have roots': "\<forall>other. tso_enabled P other s \<and> other \<notin> Sleep \<longrightarrow>
        other \<in> tso_wt_roots W"
      by (rule Cons.prems)
    have "tso_wake_from fuel P s Sleep W actors = tso_sleep_from fuel P s Sleep actors"
      by (rule Cons.hyps[OF roots'])
    then show ?thesis using wake_skip sleep_skip by simp
  next
    case True
    have en: "tso_enabled P actor s" using True by simp
    have awake: "actor \<notin> Sleep" using True by simp
    have root: "actor \<in> tso_wt_roots W" using Cons.prems en awake by simp
    have wake_take: "tso_wake_from fuel P s Sleep W (actor # actors) =
        (#) actor ` tso_wake_explore fuel P (tso_exec P actor s)
              (tso_sleep_update P s actor Sleep)
              (tso_wt_child W actor)
        \<union> tso_wake_from fuel P s (insert actor Sleep) W actors"
      using en awake root by (rule tso_wake_from_take)
    have sleep_take: "tso_sleep_from fuel P s Sleep (actor # actors) =
        (#) actor ` tso_sleep_explore fuel P (tso_exec P actor s)
              (tso_sleep_update P s actor Sleep)
        \<union> tso_sleep_from fuel P s (insert actor Sleep) actors"
      using en awake by (rule tso_sleep_from_take)
    have child_open: "tso_wt_open (tso_wt_child W actor)"
      using kids by (rule spec[where x = actor])
    have child_eq: "tso_wake_explore fuel P (tso_exec P actor s)
          (tso_sleep_update P s actor Sleep)
          (tso_wt_child W actor) =
        tso_sleep_explore fuel P (tso_exec P actor s)
          (tso_sleep_update P s actor Sleep)"
      by (rule ih[OF child_open])
    have roots_sib: "\<forall>other. tso_enabled P other s \<and> other \<notin> insert actor Sleep \<longrightarrow>
        other \<in> tso_wt_roots W"
    proof (intro allI impI)
      fix other
      assume "tso_enabled P other s \<and> other \<notin> insert actor Sleep"
      then have en_r: "tso_enabled P other s" and awake_r: "other \<notin> insert actor Sleep"
        by simp_all
      have "other \<notin> Sleep" using awake_r by simp
      then show "other \<in> tso_wt_roots W" using Cons.prems en_r by simp
    qed
    have sib_eq: "tso_wake_from fuel P s (insert actor Sleep) W actors =
        tso_sleep_from fuel P s (insert actor Sleep) actors"
      by (rule Cons.hyps[OF roots_sib])
    show ?thesis using wake_take sleep_take child_eq sib_eq by simp
  qed
qed

text \<open>
  Если дерево открыто, поиск по дереву пробуждения возвращает те же
  трассы, что и поиск со sleep-множествами. Подготовка открытого
  дерева делает корнями всех разрешённых бодрствующих акторов и
  оставляет детей открытыми.
\<close>

lemma tso_wake_explore_open_eq_sleep:
  assumes openW: "tso_wt_open W"
  shows "tso_wake_explore fuel P s Sleep W = tso_sleep_explore fuel P s Sleep"
  using openW
proof (induct fuel arbitrary: P s Sleep W)
  case 0
  then show ?case by (cases "tso_terminal P s") simp_all
next
  case (Suc fuel)
  show ?case
  proof (cases "tso_terminal P s")
    case True
    then show ?thesis by simp
  next
    case False
    let ?W' = "tso_wake_ready P s Sleep W"
    have roots: "\<forall>actor. tso_enabled P actor s \<and> actor \<notin> Sleep \<longrightarrow>
        actor \<in> tso_wt_roots ?W'"
    proof (intro allI impI)
      fix actor
      assume "tso_enabled P actor s \<and> actor \<notin> Sleep"
      then have en: "tso_enabled P actor s" and awake: "actor \<notin> Sleep" by simp_all
      show "actor \<in> tso_wt_roots ?W'"
        by (rule tso_wake_ready_open_root[OF Suc.prems en awake])
    qed
    have kids: "\<forall>actor. tso_wt_open (tso_wt_child ?W' actor)"
    proof (rule allI)
      fix actor
      show "tso_wt_open (tso_wt_child ?W' actor)"
        by (rule tso_wake_ready_child_open[OF Suc.prems])
    qed
    have ih: "\<And>s Sleep W. tso_wt_open W \<Longrightarrow>
        tso_wake_explore fuel P s Sleep W = tso_sleep_explore fuel P s Sleep"
      using Suc.hyps by simp
    have "tso_wake_from fuel P s Sleep ?W' (tso_actor_order P) =
        tso_sleep_from fuel P s Sleep (tso_actor_order P)"
      by (rule tso_wake_from_eq_sleep_from[OF ih roots kids])
    then show ?thesis using False by simp
  qed
qed

text \<open>
  При открытом дереве и пустом sleep-множестве поиск покрывает
  каждый класс Мазуркевича, чей максимальный представитель
  укладывается в топливо. Покрытие следует из равенства с
  \<open>tso_sleep_explore\<close> и теоремы \<open>tso_sleep_explore_covers\<close>.
\<close>

theorem tso_wake_explore_covers:
  assumes openW: "tso_wt_open W"
    and sleep0: "Sleep = {}"
    and fuel: "length w \<le> fuel"
    and max: "tso_maximal_run P s w"
  shows "\<exists>w'. w' \<in> tso_wake_explore fuel P s Sleep W \<and> tso_trace_equiv P s w w'"
proof -
  have eq: "tso_wake_explore fuel P s Sleep W = tso_sleep_explore fuel P s Sleep"
    by (rule tso_wake_explore_open_eq_sleep[OF openW])
  have "\<exists>w'. w' \<in> tso_sleep_explore fuel P s Sleep \<and> tso_trace_equiv P s w w'"
    using tso_sleep_explore_covers[OF max fuel] sleep0 by simp
  then show ?thesis using eq by simp
qed

text \<open>
  Для программы без переходов достаточно топлива не меньше меры
  состояния: длина максимального прогона ограничена мерой, поэтому
  покрытие следует из предыдущей теоремы.
\<close>

corollary tso_wake_explore_covers_jump_free:
  assumes jf: "jump_free P"
    and pc: "\<forall>q < n_procs P. tpc_of s q \<le> length (code P q)"
    and openW: "tso_wt_open W"
    and sleep0: "Sleep = {}"
    and fuel: "tso_measure P s \<le> fuel"
    and max: "tso_maximal_run P s w"
  shows "\<exists>w'. w' \<in> tso_wake_explore fuel P s Sleep W \<and> tso_trace_equiv P s w w'"
proof -
  obtain sf where run: "tso_run P s w = Some sf"
    using max by (auto simp: tso_maximal_run_def)
  have "length w \<le> tso_measure P s"
    by (rule tso_jump_free_run_bounded[OF jf run pc])
  then have len: "length w \<le> fuel" using fuel by simp
  show ?thesis by (rule tso_wake_explore_covers[OF openW sleep0 len max])
qed

end
