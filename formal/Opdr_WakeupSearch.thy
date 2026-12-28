theory Opdr_WakeupSearch
  imports Opdr_SourceSleep
begin

text \<open>
  Wakeup-tree search for the acyclic sequential-consistency fragment.
  An open tree is seeded with every enabled process outside the sleep set,
  matching the checker: an empty wakeup tree, including a leaf child, is
  filled with all awake enabled processes. A seeded search follows the same
  processes as sleep-set search, and therefore covers every Mazurkiewicz
  class whose maximal run fits in the fuel. After a conflicting process enters the
  sleep set, the remaining awake processes need not form a source set:
  the covered class was already explored by the sleeping sibling.
\<close>

text \<open>
  Обзор файла. Сначала вводятся предикат открытости дерева пробуждения
  \<open>wt_open\<close> и извлечение дочернего дерева \<open>wt_child\<close>. Затем задаются
  список посева \<open>wake_seed_list\<close> и подготовка дерева \<open>wake_ready\<close>:
  открытое дерево заполняется всеми разрешёнными процессами вне множества
  сна, как это делает проверщик. Поиск \<open>wake_explore\<close> идёт по корням готового
  дерева и на открытом дереве совпадает с поиском со множествами сна
  \<open>sleep_explore\<close>, поэтому покрывает классы Мазуркевича. В конце
  программа \<open>prog_conflict_writes\<close> показывает, что после сна одного
  процесса оставшиеся бодрствующие процессы могут не образовывать
  исходное множество: покрытый класс уже исследовал спящий сосед.
\<close>

section \<open>Открытость дерева и подготовка к поиску\<close>

text \<open>
  Дерево \<open>W\<close> открыто, если это лист \<open>WLeaf\<close> либо узел без детей.
  Открытое дерево ещё не ограничивает продолжения: лист покрывает любую
  последовательность, а пустой узел после посева получает все нужные
  корни. Предикат нужен, чтобы отличить дерево, с которого поиск может
  начать полный обход, от частичного дерева, оставленного длинным
  обращением гонки.
\<close>
fun wt_open :: "wtree \<Rightarrow> bool" where
  "wt_open WLeaf = True"
| "wt_open (WNode ch) = (\<forall>p. ch p = None)"

text \<open>
  Дочернее дерево процесса \<open>p\<close>. У листа ребёнок снова лист; у узла —
  записанный ребёнок, а при его отсутствии пустое дерево \<open>wt_empty\<close>.
  Рекурсия поиска после шага процесса \<open>p\<close> продолжается именно в этом
  дереве.
\<close>
fun wt_child :: "wtree \<Rightarrow> pid \<Rightarrow> wtree" where
  "wt_child WLeaf _ = WLeaf"
| "wt_child (WNode ch) p = (case ch p of None \<Rightarrow> wt_empty | Some t \<Rightarrow> t)"

text \<open>
  Список процессов в порядке \<open>proc_order\<close>, которые разрешены в состоянии
  \<open>s\<close> и не входят в множество сна \<open>Sleep\<close>. Это кандидаты для посева
  открытого дерева: проверщик заполняет пустое дерево пробуждения всеми
  бодрствующими разрешёнными процессами.
\<close>
definition wake_seed_list :: "program \<Rightarrow> state \<Rightarrow> pid set \<Rightarrow> pid list" where
  "wake_seed_list P s Sleep =
     [p\<leftarrow>proc_order P. enabled P p s \<and> p \<notin> Sleep]"

text \<open>
  Подготовка дерева к обходу в текущем состоянии. Сначала из дерева
  удаляются корни спящих процессов. Если получившееся дерево открыто,
  в него сеются все процессы из \<open>wake_seed_list\<close>; иначе дерево
  оставляют как есть, сохраняя уже записанные частичные ветви.
  Так пустое дерево, включая дочерний лист, получает все бодрствующие
  разрешённые процессы.
\<close>
definition wake_ready :: "program \<Rightarrow> state \<Rightarrow> pid set \<Rightarrow> wtree \<Rightarrow> wtree" where
  "wake_ready P s Sleep W =
     (let W' = wt_remove_sleeping Sleep W in
      if wt_open W' then wt_seed (wake_seed_list P s Sleep) W' else W')"

text \<open>
  Технические леммы об открытости: лист, пустое дерево, сохранение
  открытости при удалении спящих и при вставке, а также открытость
  детей. Они нужны, чтобы подготовка \<open>wake_ready\<close> из открытого дерева
  снова давала открытых детей, и поиск мог совпасть с поиском со
  множествами сна.
\<close>

text \<open>Лист \<open>WLeaf\<close> открыт: он покрывает любую последовательность.\<close>
lemma wt_open_leaf: "wt_open WLeaf"
  by simp

text \<open>Пустое дерево \<open>wt_empty\<close> открыто: у него нет детей.\<close>
lemma wt_open_empty: "wt_open wt_empty"
  by (simp add: wt_empty_def)

text \<open>
  Удаление спящих корней сохраняет открытость. Если дерево было
  открытым, после удаления оно остаётся открытым, и его можно сеять.
\<close>
lemma wt_remove_sleeping_open:
  assumes "wt_open W"
  shows "wt_open (wt_remove_sleeping Sleep W)"
  using assms by (cases W) simp_all

text \<open>
  Вставка любой последовательности в лист оставляет лист. Лист уже
  покрывает всё, поэтому вставка его не меняет.
\<close>
lemma wt_insert_leaf_any: "wt_insert seq WLeaf = WLeaf"
  by (cases seq) simp_all

text \<open>
  Вставка пустой последовательности в открытое дерево даёт лист.
  Пустая вставка закрывает узел, превращая его в лист.
\<close>
lemma wt_insert_nil_open:
  assumes "wt_open W"
  shows "wt_insert [] W = WLeaf"
  using assms by (cases W) simp_all

text \<open>Посев любого списка в лист оставляет лист.\<close>
lemma wt_seed_leaf: "wt_seed ps WLeaf = WLeaf"
proof (induct ps)
  case Nil
  then show ?case by (simp add: wt_seed_def)
next
  case (Cons p ps)
  have "wt_seed (p # ps) WLeaf = wt_seed ps (wt_insert [p] WLeaf)"
    by (simp add: wt_seed_def)
  then show ?case using Cons.hyps by (simp add: wt_insert_leaf_any)
qed

text \<open>Ребёнок листа по любому процессу снова лист.\<close>
lemma wt_child_leaf: "wt_child WLeaf p = WLeaf"
  by simp

text \<open>
  У открытого дерева ребёнок любого процесса открыт: у листа это лист,
  у пустого узла — пустое дерево \<open>wt_empty\<close>.
\<close>
lemma wt_open_children:
  assumes "wt_open W"
  shows "wt_open (wt_child W p)"
  using assms by (cases W) (simp_all add: wt_empty_def)

text \<open>
  Если у дерева все дети открыты, то после вставки одиночной
  последовательности \<open>[q]\<close> все дети снова открыты. Вставка \<open>[q]\<close>
  делает ребёнка \<open>q\<close> листом и не портит остальных детей.
\<close>
lemma wt_insert_singleton_children_open:
  assumes kids: "\<forall>r. wt_open (wt_child W r)"
  shows "wt_open (wt_child (wt_insert [q] W) p)"
proof (cases W)
  case WLeaf
  then show ?thesis by (simp add: wt_insert_leaf_any)
next
  case (WNode ch)
  have old_open: "wt_open (case ch q of None \<Rightarrow> wt_empty | Some t \<Rightarrow> t)"
  proof (cases "ch q")
    case None
    then show ?thesis by (simp add: wt_empty_def)
  next
    case (Some t)
    have child_q: "wt_child W q = t" using WNode Some by simp
    have "wt_open (wt_child W q)" using kids by (rule spec[where x = q])
    then have "wt_open t" using child_q by simp
    then show ?thesis using Some by simp
  qed
  have nil_leaf: "wt_insert [] (case ch q of None \<Rightarrow> wt_empty | Some t \<Rightarrow> t) = WLeaf"
    by (rule wt_insert_nil_open[OF old_open])
  have ins: "wt_insert [q] W =
      WNode (ch(q := Some WLeaf))"
    using WNode nil_leaf by simp
  show ?thesis
  proof (cases "p = q")
    case True
    then show ?thesis using ins by simp
  next
    case False
    have same: "wt_child W p = wt_child (wt_insert [q] W) p"
      using ins WNode False by (cases "ch p") simp_all
    have "wt_open (wt_child W p)" using kids by (rule spec[where x = p])
    then show ?thesis using same by simp
  qed
qed

text \<open>
  Посев списка процессов сохраняет открытость детей, если она была
  у исходного дерева. Посев — это последовательная вставка одиночных
  последовательностей.
\<close>
lemma wt_seed_children_open:
  assumes kids: "\<forall>r. wt_open (wt_child W r)"
  shows "wt_open (wt_child (wt_seed ps W) p)"
  using kids
proof (induct ps arbitrary: W)
  case Nil
  then show ?case by (simp add: wt_seed_def)
next
  case (Cons q qs)
  have kids_ins: "\<forall>r. wt_open (wt_child (wt_insert [q] W) r)"
  proof (rule allI)
    fix r
    show "wt_open (wt_child (wt_insert [q] W) r)"
      by (rule wt_insert_singleton_children_open[OF Cons.prems])
  qed
  have "wt_seed (q # qs) W = wt_seed qs (wt_insert [q] W)"
    by (simp add: wt_seed_def)
  then show ?case using Cons.hyps[OF kids_ins] by simp
qed

text \<open>
  Множество элементов \<open>wake_seed_list\<close> совпадает с множеством
  разрешённых процессов вне сна. Это связывает список посева с
  множеством, которое поиск со множествами сна перебирает в данном
  состоянии.
\<close>
lemma wake_seed_list_set:
  "set (wake_seed_list P s Sleep) = {p. enabled P p s \<and> p \<notin> Sleep}"
proof (rule set_eqI)
  fix q
  show "q \<in> set (wake_seed_list P s Sleep) \<longleftrightarrow>
      q \<in> {p. enabled P p s \<and> p \<notin> Sleep}"
  proof
    assume "q \<in> set (wake_seed_list P s Sleep)"
    then show "q \<in> {p. enabled P p s \<and> p \<notin> Sleep}"
      by (simp add: wake_seed_list_def)
  next
    assume qin: "q \<in> {p. enabled P p s \<and> p \<notin> Sleep}"
    have "enabled P q s" using qin by simp
    then have "q < n_procs P" by (rule enabled_imp_pid_bound)
    then have "q \<in> set (proc_order P)" by (simp add: proc_order_def)
    then show "q \<in> set (wake_seed_list P s Sleep)"
      using qin by (simp add: wake_seed_list_def)
  qed
qed

text \<open>
  Если исходное дерево открыто, то каждый разрешённый процесс вне сна
  становится корнем подготовленного дерева \<open>wake_ready\<close>. Это условие
  полноты корней, без которого поиск по дереву мог бы пропустить
  процесс, который берёт поиск со множествами сна.
\<close>
lemma wake_ready_open_root:
  assumes openW: "wt_open W"
    and en: "enabled P p s"
    and awake: "p \<notin> Sleep"
  shows "p \<in> wt_roots (wake_ready P s Sleep W)"
proof -
  have open': "wt_open (wt_remove_sleeping Sleep W)"
    by (rule wt_remove_sleeping_open[OF openW])
  have ready: "wake_ready P s Sleep W =
      wt_seed (wake_seed_list P s Sleep) (wt_remove_sleeping Sleep W)"
    using open' by (simp add: wake_ready_def)
  have "p \<in> set (wake_seed_list P s Sleep)"
    using en awake wake_seed_list_set by simp
  then have "p \<in> wt_roots (wt_seed (wake_seed_list P s Sleep)
      (wt_remove_sleeping Sleep W))"
    by (rule wt_seed_root)
  then show ?thesis using ready by simp
qed

text \<open>
  Если исходное дерево открыто, то у подготовленного дерева
  \<open>wake_ready\<close> ребёнок любого процесса открыт. Поэтому рекурсивный
  вызов поиска снова начинается с открытого дерева.
\<close>
lemma wake_ready_child_open:
  assumes openW: "wt_open W"
  shows "wt_open (wt_child (wake_ready P s Sleep W) p)"
proof -
  have open': "wt_open (wt_remove_sleeping Sleep W)"
    by (rule wt_remove_sleeping_open[OF openW])
  have kids: "\<forall>r. wt_open (wt_child (wt_remove_sleeping Sleep W) r)"
  proof (rule allI)
    fix r
    show "wt_open (wt_child (wt_remove_sleeping Sleep W) r)"
      by (rule wt_open_children[OF open'])
  qed
  have ready: "wake_ready P s Sleep W =
      wt_seed (wake_seed_list P s Sleep) (wt_remove_sleeping Sleep W)"
    using open' by (simp add: wake_ready_def)
  have "wt_open (wt_child (wt_seed (wake_seed_list P s Sleep)
      (wt_remove_sleeping Sleep W)) p)"
    by (rule wt_seed_children_open[OF kids])
  then show ?thesis using ready by simp
qed

section \<open>Поиск по дереву пробуждения\<close>

text \<open>
  Поиск по дереву пробуждения с топливом. Функция \<open>wake_explore\<close>
  в терминальном состоянии возвращает пустую трассу, иначе готовит
  дерево через \<open>wake_ready\<close> и перебирает процессы в порядке
  \<open>proc_order\<close> функцией \<open>wake_from\<close>. Процесс берётся, только если он
  разрешён, не спит и является корнем дерева. После исследования
  процесс добавляется в множество сна родителя, как в поиске со
  множествами сна. Результат — множество найденных трасс.
\<close>
fun wake_explore ::
  "nat \<Rightarrow> program \<Rightarrow> state \<Rightarrow> pid set \<Rightarrow> wtree \<Rightarrow> pid list set"
and wake_from ::
  "nat \<Rightarrow> program \<Rightarrow> state \<Rightarrow> pid set \<Rightarrow> wtree \<Rightarrow> pid list \<Rightarrow> pid list set"
where
  "wake_explore 0 P s Sleep W =
     (if terminal P s then {[]} else {})"
| "wake_explore (Suc fuel) P s Sleep W =
     (if terminal P s then {[]}
      else wake_from fuel P s Sleep (wake_ready P s Sleep W) (proc_order P))"
| "wake_from fuel P s Sleep W [] = {}"
| "wake_from fuel P s Sleep W (p # ps) =
     (if enabled P p s \<and> p \<notin> Sleep \<and> p \<in> wt_roots W then
        (#) p ` wake_explore fuel P
              (exec_op p (the (next_op P p s)) s)
              (sleep_update P s (the (next_op P p s)) Sleep)
              (wt_child W p)
        \<union> wake_from fuel P s (insert p Sleep) W ps
      else wake_from fuel P s Sleep W ps)"

text \<open>
  В терминальном состоянии поиск возвращает множество из одной пустой
  трассы при любом топливе. Это согласует базу рекурсии с определением
  максимального прогона.
\<close>
lemma wake_explore_terminal:
  assumes "terminal P s"
  shows "wake_explore fuel P s Sleep W = {[]}"
  by (cases fuel) (simp_all add: assms)

text \<open>
  Если процесс нельзя взять — он выключен, спит или не является корнем, —
  обход \<open>wake_from\<close> пропускает его и продолжает со следующего.
\<close>
lemma wake_from_skip:
  assumes neg: "\<not> (enabled P p s \<and> p \<notin> Sleep \<and> p \<in> wt_roots W)"
  shows "wake_from fuel P s Sleep W (p # ps) =
    wake_from fuel P s Sleep W ps"
proof -
  have "wake_from fuel P s Sleep W (p # ps) =
      (if enabled P p s \<and> p \<notin> Sleep \<and> p \<in> wt_roots W then
         (#) p ` wake_explore fuel P
               (exec_op p (the (next_op P p s)) s)
               (sleep_update P s (the (next_op P p s)) Sleep)
               (wt_child W p)
         \<union> wake_from fuel P s (insert p Sleep) W ps
       else wake_from fuel P s Sleep W ps)"
    by simp
  then show ?thesis using neg by (simp add: if_not_P)
qed

text \<open>
  Если процесс разрешён, не спит и является корнем, обход исследует его
  рекурсивно в дочернем дереве с обновлённым множеством сна, а затем
  переходит к братьям, добавив этот процесс в сон. Так поиск не
  повторяет эквивалентные перестановки уже исследованной ветви.
\<close>
lemma wake_from_take:
  assumes en: "enabled P p s"
    and awake: "p \<notin> Sleep"
    and root: "p \<in> wt_roots W"
  shows "wake_from fuel P s Sleep W (p # ps) =
    (#) p ` wake_explore fuel P
          (exec_op p (the (next_op P p s)) s)
          (sleep_update P s (the (next_op P p s)) Sleep)
          (wt_child W p)
    \<union> wake_from fuel P s (insert p Sleep) W ps"
proof -
  have guard: "enabled P p s \<and> p \<notin> Sleep \<and> p \<in> wt_roots W"
    using en awake root by simp
  have "wake_from fuel P s Sleep W (p # ps) =
      (if enabled P p s \<and> p \<notin> Sleep \<and> p \<in> wt_roots W then
         (#) p ` wake_explore fuel P
               (exec_op p (the (next_op P p s)) s)
               (sleep_update P s (the (next_op P p s)) Sleep)
               (wt_child W p)
         \<union> wake_from fuel P s (insert p Sleep) W ps
       else wake_from fuel P s Sleep W ps)"
    by simp
  then show ?thesis using guard by simp
qed

text \<open>
  Если каждый разрешённый процесс вне сна является корнем, то после
  добавления ещё одного процесса в сон это свойство сохраняется для
  оставшихся бодрствующих процессов. Лемма нужна при переходе к
  следующему брату в обходе.
\<close>
lemma wake_roots_mono_sleep:
  assumes roots: "\<forall>p. enabled P p s \<and> p \<notin> Sleep \<longrightarrow> p \<in> wt_roots W"
    and awake: "p \<notin> insert q Sleep"
  shows "enabled P p s \<longrightarrow> p \<in> wt_roots W"
proof
  assume en: "enabled P p s"
  have "p \<notin> Sleep" using awake by simp
  then show "p \<in> wt_roots W" using roots en by simp
qed

text \<open>
  Если все разрешённые процессы вне сна являются корнями, а все дети
  открыты, то обход \<open>wake_from\<close> по списку процессов совпадает с
  \<open>sleep_from\<close>. Индукция по списку использует совпадение рекурсивных
  вызовов на открытых детях. Это ключевой шаг равенства двух поисков.
\<close>
lemma wake_from_eq_sleep_from:
  assumes ih: "\<And>s Sleep W. wt_open W \<Longrightarrow>
      wake_explore fuel P s Sleep W = sleep_explore fuel P s Sleep"
    and roots: "\<forall>p. enabled P p s \<and> p \<notin> Sleep \<longrightarrow> p \<in> wt_roots W"
    and kids: "\<forall>p. wt_open (wt_child W p)"
  shows "wake_from fuel P s Sleep W ps = sleep_from fuel P s Sleep ps"
  using roots
proof (induct ps arbitrary: Sleep)
  case Nil
  then show ?case by simp
next
  case (Cons p ps)
  show ?case
  proof (cases "enabled P p s \<and> p \<notin> Sleep")
    case False
    have wake_skip: "wake_from fuel P s Sleep W (p # ps) =
        wake_from fuel P s Sleep W ps"
    proof (rule wake_from_skip)
      show "\<not> (enabled P p s \<and> p \<notin> Sleep \<and> p \<in> wt_roots W)"
        using False by simp
    qed
    have sleep_skip: "sleep_from fuel P s Sleep (p # ps) =
        sleep_from fuel P s Sleep ps"
      by (rule sleep_from_skip[OF False])
    have roots': "\<forall>r. enabled P r s \<and> r \<notin> Sleep \<longrightarrow> r \<in> wt_roots W"
      by (rule Cons.prems)
    have "wake_from fuel P s Sleep W ps = sleep_from fuel P s Sleep ps"
      by (rule Cons.hyps[OF roots'])
    then show ?thesis using wake_skip sleep_skip by simp
  next
    case True
    have en: "enabled P p s" using True by simp
    have awake: "p \<notin> Sleep" using True by simp
    have root: "p \<in> wt_roots W" using Cons.prems en awake by simp
    have wake_take: "wake_from fuel P s Sleep W (p # ps) =
        (#) p ` wake_explore fuel P
              (exec_op p (the (next_op P p s)) s)
              (sleep_update P s (the (next_op P p s)) Sleep)
              (wt_child W p)
        \<union> wake_from fuel P s (insert p Sleep) W ps"
      by (rule wake_from_take[OF en awake root])
    have sleep_take: "sleep_from fuel P s Sleep (p # ps) =
        (#) p ` sleep_explore fuel P
              (exec_op p (the (next_op P p s)) s)
              (sleep_update P s (the (next_op P p s)) Sleep)
        \<union> sleep_from fuel P s (insert p Sleep) ps"
      by (rule sleep_from_take[OF en awake])
    have child_open: "wt_open (wt_child W p)"
      using kids by (rule spec[where x = p])
    have child_eq: "wake_explore fuel P
          (exec_op p (the (next_op P p s)) s)
          (sleep_update P s (the (next_op P p s)) Sleep)
          (wt_child W p) =
        sleep_explore fuel P
          (exec_op p (the (next_op P p s)) s)
          (sleep_update P s (the (next_op P p s)) Sleep)"
      by (rule ih[OF child_open])
    have roots_sib: "\<forall>r. enabled P r s \<and> r \<notin> insert p Sleep \<longrightarrow> r \<in> wt_roots W"
    proof (intro allI impI)
      fix r
      assume "enabled P r s \<and> r \<notin> insert p Sleep"
      then have en_r: "enabled P r s" and awake_r: "r \<notin> insert p Sleep" by simp_all
      have "r \<notin> Sleep" using awake_r by simp
      then show "r \<in> wt_roots W" using Cons.prems en_r by simp
    qed
    have sib_eq: "wake_from fuel P s (insert p Sleep) W ps =
        sleep_from fuel P s (insert p Sleep) ps"
      by (rule Cons.hyps[OF roots_sib])
    show ?thesis using wake_take sleep_take child_eq sib_eq by simp
  qed
qed

text \<open>
  Поиск из открытого дерева совпадает с поиском со множествами сна
  \<open>sleep_explore\<close>. Подготовка \<open>wake_ready\<close> даёт полные корни и открытых
  детей, после чего применяется равенство обходов. Отсюда покрытие
  классов Мазуркевича переносится на поиск по дереву.
\<close>
lemma wake_explore_open_eq_sleep:
  assumes openW: "wt_open W"
  shows "wake_explore fuel P s Sleep W = sleep_explore fuel P s Sleep"
  using openW
proof (induct fuel arbitrary: P s Sleep W)
  case 0
  then show ?case by (cases "terminal P s") simp_all
next
  case (Suc fuel)
  show ?case
  proof (cases "terminal P s")
    case True
    then show ?thesis by simp
  next
    case False
    let ?W' = "wake_ready P s Sleep W"
    have roots: "\<forall>p. enabled P p s \<and> p \<notin> Sleep \<longrightarrow> p \<in> wt_roots ?W'"
    proof (intro allI impI)
      fix p
      assume "enabled P p s \<and> p \<notin> Sleep"
      then have en: "enabled P p s" and awake: "p \<notin> Sleep" by simp_all
      show "p \<in> wt_roots ?W'"
        by (rule wake_ready_open_root[OF Suc.prems en awake])
    qed
    have kids: "\<forall>p. wt_open (wt_child ?W' p)"
    proof (rule allI)
      fix p
      show "wt_open (wt_child ?W' p)"
        by (rule wake_ready_child_open[OF Suc.prems])
    qed
    have ih: "\<And>s Sleep W. wt_open W \<Longrightarrow>
        wake_explore fuel P s Sleep W = sleep_explore fuel P s Sleep"
      using Suc.hyps by simp
    have "wake_from fuel P s Sleep ?W' (proc_order P) =
        sleep_from fuel P s Sleep (proc_order P)"
      by (rule wake_from_eq_sleep_from[OF ih roots kids])
    then show ?thesis using False by simp
  qed
qed

text \<open>
  Каждая трасса, найденная поиском из открытого дерева, является
  максимальным прогоном. Это следует из совпадения с поиском со
  множествами сна, который возвращает только максимальные прогоны.
\<close>
lemma wake_explore_open_maximal:
  assumes openW: "wt_open W"
    and mem: "w \<in> wake_explore fuel P s Sleep W"
  shows "maximal_run P s w"
proof -
  have "w \<in> sleep_explore fuel P s Sleep"
    using mem wake_explore_open_eq_sleep[OF openW] by simp
  then show ?thesis by (rule sleep_explore_maximal_run)
qed

text \<open>
  Поиск из открытого дерева с пустым множеством сна покрывает каждый
  класс Мазуркевича, чей максимальный прогон укладывается в топливо:
  для любого такого прогона найдётся эквивалентная трасса среди
  найденных. Покрытие берётся из покрытия поиска со множествами сна.
\<close>
theorem wake_explore_covers:
  assumes openW: "wt_open W"
    and sleep0: "Sleep = {}"
    and fuel: "length w \<le> fuel"
    and max: "maximal_run P s w"
  shows "\<exists>w'. w' \<in> wake_explore fuel P s Sleep W \<and> trace_equiv P s w w'"
proof -
  have eq: "wake_explore fuel P s Sleep W = sleep_explore fuel P s Sleep"
    by (rule wake_explore_open_eq_sleep[OF openW])
  have "\<exists>w'. w' \<in> sleep_explore fuel P s Sleep \<and> trace_equiv P s w w'"
    using sleep_explore_covers[OF max fuel] sleep0 by simp
  then show ?thesis using eq by simp
qed

text \<open>
  Если последовательность обращения гонки начинается с процесса \<open>p\<close>,
  а дерево является узлом, то после вставки этого обращения процесс
  \<open>p\<close> становится корнем. Лемма связывает вставку обращения с появлением
  нового стартового процесса в дереве пробуждения.
\<close>
lemma wake_insert_reversal_root:
  assumes seq: "reversal_seq es i q = p # rest"
    and node: "W = WNode ch"
  shows "p \<in> wt_roots (wakeup_insert_reversal W es i q)"
  by (rule wakeup_reversal_root[OF seq node])

section \<open>Пример конфликтующих записей\<close>

text \<open>
  Программа из двух процессов: процесс 0 пишет в переменную 0 значение 1,
  процесс 1 пишет в ту же переменную значение 2. Записи конфликтуют,
  поэтому порядок процессов меняет итоговое состояние. Пример нужен,
  чтобы показать: после сна одного процесса оставшийся бодрствующий
  процесс может не образовывать исходное множество.
\<close>
definition prog_conflict_writes :: program where
  "prog_conflict_writes =
     \<lparr> n_procs = 2,
       n_vars = 1,
       n_regs = 1,
       n_mutexes = 0,
       code = (\<lambda>p. if p = 0 then [WriteConst 0 1]
                   else if p = 1 then [WriteConst 0 2]
                   else []) \<rparr>"

text \<open>
  Технические леммы о программе \<open>prog_conflict_writes\<close>: разрешённость
  процессов, существование обоих порядков прогона, зависимость записей
  и итоговые значения памяти. Они подготавливают контрпример к тому,
  что множество \<open>{1}\<close> является исходным.
\<close>

text \<open>Процесс 0 разрешён в начальном состоянии.\<close>
lemma conflict_writes_enabled0:
  "enabled prog_conflict_writes 0 initial_state"
  by (simp add: prog_conflict_writes_def initial_state_def enabled_def
      next_op_def op_wf_def)

text \<open>Процесс 1 разрешён в начальном состоянии.\<close>
lemma conflict_writes_enabled1:
  "enabled prog_conflict_writes 1 initial_state"
  by (simp add: prog_conflict_writes_def initial_state_def enabled_def
      next_op_def op_wf_def)

text \<open>Последовательность \<open>[0, 1]\<close> является прогоном из начального состояния.\<close>
lemma conflict_writes_run01:
  "run prog_conflict_writes initial_state [0, 1] \<noteq> None"
  by (simp add: prog_conflict_writes_def initial_state_def step_def
      enabled_def next_op_def op_wf_def)

text \<open>Последовательность \<open>[1, 0]\<close> является прогоном из начального состояния.\<close>
lemma conflict_writes_run10:
  "run prog_conflict_writes initial_state [1, 0] \<noteq> None"
  by (simp add: prog_conflict_writes_def initial_state_def step_def
      enabled_def next_op_def op_wf_def)

text \<open>
  Две записи в одну переменную зависимы: операции \<open>WriteConst 0 1\<close> и
  \<open>WriteConst 0 2\<close> не являются независимыми.
\<close>
lemma conflict_writes_not_independent:
  "\<not> independent_ops (WriteConst 0 1) (WriteConst 0 2)"
  by (simp add: independent_ops_def conflict_def)

text \<open>
  После прогона \<open>[0, 1]\<close> в переменной 0 лежит значение 2: последней
  выполнилась запись процесса 1.
\<close>
lemma conflict_writes_mem01:
  "mem_of (the (run prog_conflict_writes initial_state [0, 1])) 0 = 2"
  by (simp add: prog_conflict_writes_def initial_state_def step_def
      next_op_def enabled_def op_wf_def)

text \<open>
  После прогона \<open>[1, 0]\<close> в переменной 0 лежит значение 1: последней
  выполнилась запись процесса 0.
\<close>
lemma conflict_writes_mem10:
  "mem_of (the (run prog_conflict_writes initial_state [1, 0])) 0 = 1"
  by (simp add: prog_conflict_writes_def initial_state_def step_def
      next_op_def enabled_def op_wf_def)

text \<open>
  Единственный прогон длины 2, начинающийся с процесса 1, — это
  \<open>[1, 0]\<close>: после шага процесса 1 процесс 1 уже завершён, и остаётся
  только процесс 0. Лемма нужна, чтобы показать, что класс прогона
  \<open>[0, 1]\<close> нельзя начать процессом 1.
\<close>
lemma conflict_writes_run1_only0:
  assumes runw: "run prog_conflict_writes initial_state w = Some sf"
    and len: "length w = 2"
    and hd: "hd w = 1"
  shows "w = [1, 0]"
proof (cases w)
  case Nil
  then show ?thesis using len by simp
next
  case (Cons p ps)
  have p1: "p = 1" using Cons hd by simp
  have "length ps = 1" using Cons len by simp
  then obtain q where ps: "ps = [q]" by (cases ps) auto
  have run_tail: "run prog_conflict_writes
      (exec_op 1 (WriteConst 0 2) initial_state) [q] = Some sf"
  proof -
    have step1: "step prog_conflict_writes 1 initial_state =
        Some (exec_op 1 (WriteConst 0 2) initial_state)"
      by (simp add: prog_conflict_writes_def initial_state_def step_def
          enabled_def next_op_def op_wf_def)
    have "run prog_conflict_writes initial_state (1 # ps) = Some sf"
      using runw Cons p1 by simp
    then show ?thesis using step1 ps by simp
  qed
  have en_q: "enabled prog_conflict_writes q
      (exec_op 1 (WriteConst 0 2) initial_state)"
    using run_tail by (cases "step prog_conflict_writes q
        (exec_op 1 (WriteConst 0 2) initial_state)") (simp_all add: enabled_iff_step)
  have q_bound: "q < 2"
  proof -
    have "q < n_procs prog_conflict_writes" by (rule enabled_imp_pid_bound[OF en_q])
    then show ?thesis by (simp add: prog_conflict_writes_def)
  qed
  have "q \<noteq> 1"
  proof
    assume "q = 1"
    then have "next_op prog_conflict_writes 1
        (exec_op 1 (WriteConst 0 2) initial_state) = None"
      by (simp add: prog_conflict_writes_def initial_state_def next_op_def)
    then show False using en_q \<open>q = 1\<close> by (simp add: enabled_def)
  qed
  then have "q = 0" using q_bound by simp
  then show ?thesis using Cons p1 ps by simp
qed

text \<open>
  Множество \<open>{1}\<close> не является исходным множеством в начальном состоянии
  программы \<open>prog_conflict_writes\<close>. Прогон \<open>[0, 1]\<close> нельзя заменить
  эквивалентной трассой, начинающейся с процесса 1: единственный такой
  прогон \<open>[1, 0]\<close> даёт другое значение памяти. После того как процесс 0
  ушёл в сон, оставшийся процесс 1 не покрывает класс, который уже
  исследовал процесс 0. Это мотивирует условие оставшегося исходного
  множества в следующей теории.
\<close>
theorem conflict_writes_awake_not_source:
  "\<not> source_set prog_conflict_writes initial_state {1}"
proof
  assume src: "source_set prog_conflict_writes initial_state {1}"
  obtain sf where run01: "run prog_conflict_writes initial_state [0, 1] = Some sf"
    using conflict_writes_run01 by auto
  have src_all: "\<forall>w. run prog_conflict_writes initial_state w \<noteq> None \<longrightarrow>
      w \<noteq> [] \<longrightarrow>
      (\<exists>p\<in>{1}. \<exists>w'. trace_equiv prog_conflict_writes initial_state w w' \<and>
         w' \<noteq> [] \<and> hd w' = p)"
    using src by (simp add: source_set_def)
  have "run prog_conflict_writes initial_state [0, 1] \<noteq> None" using run01 by simp
  then have "\<exists>p\<in>{1}. \<exists>w'.
      trace_equiv prog_conflict_writes initial_state [0, 1] w' \<and>
      w' \<noteq> [] \<and> hd w' = p"
    using src_all by simp
  then obtain w' where eqv: "trace_equiv prog_conflict_writes initial_state [0, 1] w'"
    and w'ne: "w' \<noteq> []"
    and hd: "hd w' = 1"
    by auto
  have len: "length w' = 2"
    using trace_equiv_length[OF eqv] by simp
  obtain sf' where runw: "run prog_conflict_writes initial_state w' = Some sf'"
    using trace_equiv_same_outcome[OF eqv run01] by auto
  have "w' = [1, 0]"
    by (rule conflict_writes_run1_only0[OF runw len hd])
  then have eqv10: "trace_equiv prog_conflict_writes initial_state [0, 1] [1, 0]"
    using eqv by simp
  obtain sf10 where run10: "run prog_conflict_writes initial_state [1, 0] = Some sf10"
    using conflict_writes_run10 by auto
  have "sf = sf10"
    using trace_equiv_same_outcome[OF eqv10 run01] run10 by simp
  then have "mem_of sf 0 = mem_of sf10 0" by simp
  moreover have "mem_of sf 0 = 2"
    using conflict_writes_mem01 run01 by simp
  moreover have "mem_of sf10 0 = 1"
    using conflict_writes_mem10 run10 by simp
  ultimately show False by simp
qed

end



