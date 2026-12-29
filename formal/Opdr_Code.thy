theory Opdr_Code
  imports Opdr_CheckerRefine Opdr_TsoCheckerRefine Opdr_Export
begin

text \<open>
  Executable checker loops for code generation.
  The proved search uses sets and function-valued wakeup trees.
  This theory writes the same loops with lists, so the code generator
  can print them. Race predicates are the clock predicates, rewritten
  as bounded scans. The generated Z specification is the input of the
  Rust synthesizer.
\<close>

text \<open>
  Эта теория записывает циклы проверщика в исполнимой форме: множества
  заменены списками, дерево пробуждения хранит детей списком, а часовые
  предикаты гонки проверяются конечным перебором индексов. Так генератор
  кода может напечатать цикл в Z, а из этой записи получается код на Rust.
  Сканы совпадают с часовыми предикатами \<open>clock_next_race\<close> и
  \<open>tso_clock_next_race\<close>. Сам обход повторяет \<open>checker_explore\<close> и
  \<open>tso_checker_explore\<close>: восстановление корней, гонки, шаг, откат и
  передача гонок предкам.
\<close>

section \<open>Конечный перебор и списки\<close>

text \<open>
  \<open>exists_upto n P\<close> истинно, если предикат \<open>P\<close> выполнен хотя бы на одном
  индексе меньше \<open>n\<close>. Так неограниченный квантор существования заменяется
  конечным перебором, который может напечатать генератор кода.
\<close>
fun exists_upto :: "nat \<Rightarrow> (nat \<Rightarrow> bool) \<Rightarrow> bool" where
  "exists_upto 0 _ = False"
| "exists_upto (Suc n) P = (P n \<or> exists_upto n P)"

text \<open>
  Конечный перебор совпадает с квантором существования по индексам меньше
  \<open>n\<close>. Лемма нужна, чтобы исполнимый скан гонки совпал с часовым предикатом.
\<close>
lemma exists_upto_iff:
  "exists_upto n P \<longleftrightarrow> (\<exists>k. k < n \<and> P k)"
proof (induct n)
  case 0
  show ?case by simp
next
  case (Suc n)
  show ?case
  proof
    assume "exists_upto (Suc n) P"
    then have "P n \<or> exists_upto n P" by simp
    then show "\<exists>k. k < Suc n \<and> P k"
    proof
      assume "P n"
      then show ?thesis by auto
    next
      assume "exists_upto n P"
      then have "\<exists>k. k < n \<and> P k" using Suc by simp
      then show ?thesis by (auto simp: less_Suc_eq)
    qed
  next
    assume "\<exists>k. k < Suc n \<and> P k"
    then obtain k where kn: "k < Suc n" and pk: "P k" by blast
    show "exists_upto (Suc n) P"
    proof (cases "k = n")
      case True
      then show ?thesis using pk by simp
    next
      case False
      then have "k < n" using kn by simp
      then have "exists_upto n P" using Suc pk by auto
      then show ?thesis by simp
    qed
  qed
qed

text \<open>
  \<open>code_mem x xs\<close> проверяет вхождение элемента в список. Список заменяет
  множество сна и множество уже обойдённых процессов.
\<close>
fun code_mem :: "'a \<Rightarrow> 'a list \<Rightarrow> bool" where
  "code_mem _ [] = False"
| "code_mem x (y # ys) = (x = y \<or> code_mem x ys)"

text \<open>
  \<open>code_ins x xs\<close> добавляет элемент, если его ещё нет. Порядок не влияет
  на последующие проверки вхождения.
\<close>
fun code_ins :: "'a \<Rightarrow> 'a list \<Rightarrow> 'a list" where
  "code_ins x xs = (if code_mem x xs then xs else x # xs)"

text \<open>
  \<open>code_range n\<close> — список \<open>[0, 1, \<dots>, n - 1]\<close>. По нему перебираются
  индексы событий при поиске гонок.
\<close>
fun code_range :: "nat \<Rightarrow> nat list" where
  "code_range 0 = []"
| "code_range (Suc n) = code_range n @ [n]"

section \<open>Исполнимые часовые гонки\<close>

text \<open>
  Часовое закрытие гонки, записанное конечным перебором. Более позднее
  конфликтующее событие должно видеть событие \<open>i\<close> по часам.
\<close>
definition clock_closed_exec :: "vc_event list \<Rightarrow> nat \<Rightarrow> bool" where
  "clock_closed_exec es i \<longleftrightarrow>
     exists_upto (length es)
       (\<lambda>k. if i < k then conflict (ev_op (es ! i)) (ev_op (es ! k)) \<and> sees es k i
            else False)"

text \<open>
  Исполнимое закрытие совпадает с \<open>clock_closed_by_later_conflict\<close>.
  Оба предиката требуют более позднее конфликтующее событие, которое
  видит \<open>i\<close>.
\<close>
lemma clock_closed_exec_iff:
  "clock_closed_exec es i \<longleftrightarrow> clock_closed_by_later_conflict es i"
proof
  assume "clock_closed_exec es i"
  then have "\<exists>k. k < length es \<and>
      (if i < k then conflict (ev_op (es ! i)) (ev_op (es ! k)) \<and> sees es k i else False)"
    by (simp add: clock_closed_exec_def exists_upto_iff)
  then obtain k where k: "k < length es"
    and body: "if i < k then conflict (ev_op (es ! i)) (ev_op (es ! k)) \<and> sees es k i else False"
    by blast
  have ik: "i < k" using body by (cases "i < k") auto
  have cf: "conflict (ev_op (es ! i)) (ev_op (es ! k))" using body ik by simp
  have se: "sees es k i" using body ik by simp
  show "clock_closed_by_later_conflict es i"
    unfolding clock_closed_by_later_conflict_def
    using ik k cf se by blast
next
  assume "clock_closed_by_later_conflict es i"
  then obtain k where ik: "i < k" and k: "k < length es"
    and cf: "conflict (ev_op (es ! i)) (ev_op (es ! k))"
    and se: "sees es k i"
    by (auto simp: clock_closed_by_later_conflict_def)
  have "exists_upto (length es)
      (\<lambda>k. if i < k then conflict (ev_op (es ! i)) (ev_op (es ! k)) \<and> sees es k i else False)"
    unfolding exists_upto_iff
    using ik k cf se by auto
  then show "clock_closed_exec es i" by (simp add: clock_closed_exec_def)
qed

text \<open>
  Исполнимая следующая гонка последовательной согласованности. Условия те
  же, что у \<open>clock_next_race\<close>, но закрытие и зависимость процесса \<open>q\<close>
  проверяются конечным перебором.
\<close>
definition code_next_race :: "vc_event list \<Rightarrow> nat \<Rightarrow> pid \<Rightarrow> op \<Rightarrow> bool" where
  "code_next_race es i q a \<longleftrightarrow>
     i < length es \<and>
     ev_pid (es ! i) \<noteq> q \<and>
     conflict (ev_op (es ! i)) a \<and>
     \<not> clock_closed_exec es i \<and>
     \<not> exists_upto (length es)
          (\<lambda>m. if i < m then ev_pid (es ! m) = q \<and> sees es m i else False)"

text \<open>
  Исполнимая следующая гонка совпадает с часовой. Поэтому список гонок
  цикла совпадает с \<open>checker_race_items\<close>.
\<close>
lemma code_next_race_iff:
  "code_next_race es i q a \<longleftrightarrow> clock_next_race es i q a"
proof
  assume code: "code_next_race es i q a"
  have i: "i < length es" using code by (simp add: code_next_race_def)
  have pid: "ev_pid (es ! i) \<noteq> q" using code by (simp add: code_next_race_def)
  have cf: "conflict (ev_op (es ! i)) a" using code by (simp add: code_next_race_def)
  have closed: "\<not> clock_closed_exec es i" using code by (simp add: code_next_race_def)
  have none: "\<not> exists_upto (length es)
      (\<lambda>m. if i < m then ev_pid (es ! m) = q \<and> sees es m i else False)"
    using code by (simp add: code_next_race_def)
  have "\<not> clock_closed_by_later_conflict es i" using closed clock_closed_exec_iff by simp
  moreover have "\<not> (\<exists>m. i < m \<and> m < length es \<and> ev_pid (es ! m) = q \<and> sees es m i)"
  proof
    assume "\<exists>m. i < m \<and> m < length es \<and> ev_pid (es ! m) = q \<and> sees es m i"
    then obtain m where im: "i < m" and m: "m < length es"
      and pm: "ev_pid (es ! m) = q" and se: "sees es m i" by blast
    have "exists_upto (length es)
        (\<lambda>m. if i < m then ev_pid (es ! m) = q \<and> sees es m i else False)"
      unfolding exists_upto_iff using im m pm se by auto
    then show False using none by simp
  qed
  ultimately show "clock_next_race es i q a"
    using i pid cf by (simp add: clock_next_race_def)
next
  assume clock: "clock_next_race es i q a"
  have i: "i < length es" using clock by (simp add: clock_next_race_def)
  have pid: "ev_pid (es ! i) \<noteq> q" using clock by (simp add: clock_next_race_def)
  have cf: "conflict (ev_op (es ! i)) a" using clock by (simp add: clock_next_race_def)
  have closed: "\<not> clock_closed_by_later_conflict es i" using clock by (simp add: clock_next_race_def)
  have none: "\<not> (\<exists>m. i < m \<and> m < length es \<and> ev_pid (es ! m) = q \<and> sees es m i)"
    using clock by (simp add: clock_next_race_def)
  have "\<not> clock_closed_exec es i" using closed clock_closed_exec_iff by simp
  moreover have "\<not> exists_upto (length es)
      (\<lambda>m. if i < m then ev_pid (es ! m) = q \<and> sees es m i else False)"
  proof
    assume "exists_upto (length es)
        (\<lambda>m. if i < m then ev_pid (es ! m) = q \<and> sees es m i else False)"
    then have "\<exists>m. m < length es \<and>
        (if i < m then ev_pid (es ! m) = q \<and> sees es m i else False)"
      by (simp add: exists_upto_iff)
    then obtain m where m: "m < length es"
      and body: "if i < m then ev_pid (es ! m) = q \<and> sees es m i else False" by blast
    have im: "i < m" using body by (cases "i < m") auto
    have "i < m \<and> m < length es \<and> ev_pid (es ! m) = q \<and> sees es m i"
      using im m body by simp
    then show False using none by blast
  qed
  ultimately show "code_next_race es i q a"
    using i pid cf by (simp add: code_next_race_def)
qed

text \<open>
  Список индексов, на которых исполнимый предикат видит следующую гонку
  процесса \<open>q\<close> с операцией \<open>a\<close>. Перебор идёт по всем событиям истории.
\<close>
fun code_race_indices :: "vc_event list \<Rightarrow> pid \<Rightarrow> op \<Rightarrow> nat list \<Rightarrow> nat list" where
  "code_race_indices _ _ _ [] = []"
| "code_race_indices es q a (i # rest) =
     (if code_next_race es i q a then i # code_race_indices es q a rest
      else code_race_indices es q a rest)"

text \<open>
  Пары из индекса гонки и часовой последовательности обращения. Это
  исполнимая форма \<open>checker_race_items\<close>.
\<close>
fun code_race_pairs :: "vc_event list \<Rightarrow> pid \<Rightarrow> op \<Rightarrow> nat list \<Rightarrow> (nat \<times> pid list) list" where
  "code_race_pairs _ _ _ [] = []"
| "code_race_pairs es q a (i # rest) =
     (i, clock_reversal_seq es i q) # code_race_pairs es q a rest"

text \<open>
  Гонки текущего шага: для каждого индекса с исполнимым предикатом
  записывается часовое обращение. Список совпадает с гонками проверщика.
\<close>
definition code_race_items :: "vc_event list \<Rightarrow> pid \<Rightarrow> op \<Rightarrow> (nat \<times> pid list) list" where
  "code_race_items es q a =
     code_race_pairs es q a (code_race_indices es q a (code_range (length es)))"

text \<open>
  Список индексов исполнимого скана совпадает с фильтрацией часового
  предиката по диапазону индексов. Лемма связывает рекурсивный перебор
  с определением \<open>checker_race_items\<close>.
\<close>
lemma code_race_indices_eq:
  "code_race_indices es q a xs =
     filter (\<lambda>i. clock_next_race es i q a) xs"
proof (induct xs)
  case Nil
  show ?case by simp
next
  case (Cons i rest)
  show ?case
    using Cons by (simp add: code_next_race_iff)
qed

text \<open>
  Построение пар по списку индексов совпадает с отображением часового
  обращения. Вместе с предыдущей леммой это даёт равенство списков гонок.
\<close>
lemma code_race_pairs_eq:
  "code_race_pairs es q a xs =
     map (\<lambda>i. (i, clock_reversal_seq es i q)) xs"
  by (induct xs) auto

text \<open>
  Диапазон \<open>code_range n\<close> совпадает со списком \<open>[0..<n]\<close>. Лемма нужна,
  чтобы сравнить исполнимый перебор с фильтром по \<open>[0..<length es]\<close>.
\<close>
lemma code_range_eq:
  "code_range n = [0..<n]"
proof (induct n)
  case 0
  show ?case by simp
next
  case (Suc n)
  show ?case using Suc by (simp add: upt_Suc)
qed

text \<open>
  Исполнимый список гонок совпадает с \<open>checker_race_items\<close>. Цикл,
  который берёт гонки из \<open>code_race_items\<close>, вставляет те же обращения,
  что и доказанный цикл проверщика.
\<close>
lemma code_race_items_eq:
  "code_race_items es q a = checker_race_items es q a"
  by (simp add: code_race_items_def checker_race_items_def
      code_race_indices_eq code_race_pairs_eq code_range_eq)

section \<open>Списокное дерево пробуждения\<close>

text \<open>
  Дерево пробуждения для генерации кода. Лист \<open>CLeaf\<close> покрывает любую
  последовательность, как \<open>WLeaf\<close>. Узел хранит детей списком пар, а не
  функцией: так дерево можно напечатать генератором кода.
\<close>
datatype 'a code_tree = CLeaf | CNode "('a \<times> 'a code_tree) list"

text \<open>
  Поиск ребёнка по ключу в списке детей. Первое совпадение задаёт
  поддерево; отсутствие ключа означает, что ребёнка ещё нет.
\<close>
fun ct_lookup :: "('a \<times> 'a code_tree) list \<Rightarrow> 'a \<Rightarrow> 'a code_tree option" where
  "ct_lookup [] _ = None"
| "ct_lookup ((k, t) # rest) p = (if k = p then Some t else ct_lookup rest p)"

text \<open>
  Запись ребёнка с ключом \<open>p\<close>. Если ключ уже есть, поддерево заменяется;
  иначе пара добавляется в конец списка.
\<close>
fun ct_update :: "'a \<Rightarrow> 'a code_tree \<Rightarrow> ('a \<times> 'a code_tree) list \<Rightarrow> ('a \<times> 'a code_tree) list" where
  "ct_update p t [] = [(p, t)]"
| "ct_update p t ((k, u) # rest) =
     (if k = p then (p, t) # rest else (k, u) # ct_update p t rest)"

text \<open>
  Дочернее дерево. У листа ребёнок снова лист. У узла берётся записанный
  ребёнок, а при его отсутствии — пустой узел, как \<open>wt_child\<close>.
\<close>
fun ct_child :: "'a code_tree \<Rightarrow> 'a \<Rightarrow> 'a code_tree" where
  "ct_child CLeaf _ = CLeaf"
| "ct_child (CNode ch) p = (case ct_lookup ch p of None \<Rightarrow> CNode [] | Some t \<Rightarrow> t)"

text \<open>
  Корень дерева: у листа корнем является любой ключ, у узла — ключ,
  для которого ребёнок записан. Это соответствует \<open>wt_roots\<close>.
\<close>
fun ct_is_root :: "'a code_tree \<Rightarrow> 'a \<Rightarrow> bool" where
  "ct_is_root CLeaf _ = True"
| "ct_is_root (CNode ch) p = (ct_lookup ch p \<noteq> None)"

text \<open>
  Дерево открыто, если это лист или узел без детей. Открытое дерево
  перед обходом сеется всеми бодрствующими разрешёнными акторами.
\<close>
fun ct_open :: "'a code_tree \<Rightarrow> bool" where
  "ct_open CLeaf = True"
| "ct_open (CNode ch) = (ch = [])"

text \<open>
  Удаление спящих корней. Лист не меняется. У узла остаются только дети,
  чьих ключей нет в списке сна.
\<close>
fun ct_remove :: "'a list \<Rightarrow> 'a code_tree \<Rightarrow> 'a code_tree" where
  "ct_remove _ CLeaf = CLeaf"
| "ct_remove sleep (CNode ch) =
     CNode (filter (\<lambda>(k, _). \<not> code_mem k sleep) ch)"

text \<open>
  Вставка последовательности. Лист остаётся листом. Пустая
  последовательность превращает узел в лист. Иначе голова получает
  поддерево, в которое вставляется хвост.
\<close>
fun ct_insert :: "'a list \<Rightarrow> 'a code_tree \<Rightarrow> 'a code_tree" where
  "ct_insert _ CLeaf = CLeaf"
| "ct_insert [] (CNode _) = CLeaf"
| "ct_insert (p # ps) (CNode ch) =
     CNode (ct_update p (ct_insert ps (ct_child (CNode ch) p)) ch)"

text \<open>
  Посев списка ключей: каждый ключ вставляется одноэлементной
  последовательностью. Так открытое дерево получает бодрствующие корни.
\<close>
fun ct_seed :: "'a list \<Rightarrow> 'a code_tree \<Rightarrow> 'a code_tree" where
  "ct_seed [] t = t"
| "ct_seed (p # ps) t = ct_seed ps (ct_insert [p] t)"

text \<open>
  Вставка гонок текущей глубины. Обращение с другим индексом пропускается
  и позже передаётся предку.
\<close>
fun code_insert_races :: "nat \<Rightarrow> (nat \<times> 'a list) list \<Rightarrow> 'a code_tree \<Rightarrow> 'a code_tree" where
  "code_insert_races _ [] W = W"
| "code_insert_races d (r # rs) W =
     code_insert_races d rs (if fst r = d then ct_insert (snd r) W else W)"

text \<open>
  Гонки, которые нужно вернуть предку: их индекс не равен текущей глубине.
\<close>
fun code_ancestor :: "nat \<Rightarrow> (nat \<times> 'a list) list \<Rightarrow> (nat \<times> 'a list) list" where
  "code_ancestor _ [] = []"
| "code_ancestor d (r # rs) =
     (if fst r = d then code_ancestor d rs else r # code_ancestor d rs)"

section \<open>Исполнимый цикл последовательной согласованности\<close>

text \<open>
  Результат исполнимого обхода: завершённые трассы, число тупиков, число
  отсечений по топливу и список гонок, которые нужно передать предку.
\<close>
datatype code_out =
  CodeOut
    (co_traces: "nat list list")
    (co_dead: nat)
    (co_pruned: nat)
    (co_races: "(nat \<times> nat list) list")

text \<open>
  Пустой результат обхода: нет трасс, тупиков, отсечений и гонок. Его
  возвращает цикл, когда больше некого выбирать.
\<close>
definition code_empty :: code_out where
  "code_empty = CodeOut [] 0 0 []"

text \<open>
  Объединение результата ребёнка и результата оставшихся братьев.
  К каждой трассе ребёнка в начало добавляется процесс \<open>p\<close>. Счётчики
  и списки гонок складываются.
\<close>
definition code_join :: "nat \<Rightarrow> code_out \<Rightarrow> code_out \<Rightarrow> (nat \<times> nat list) list \<Rightarrow> code_out" where
  "code_join p rec rest found_races =
     CodeOut (map ((#) p) (co_traces rec) @ co_traces rest)
             (co_dead rec + co_dead rest)
             (co_pruned rec + co_pruned rest)
             found_races"

text \<open>
  Обновление списка сна после шага процесса с операцией \<open>a\<close>. Процесс
  остаётся спящим, если у него нет следующей операции или она независима
  от \<open>a\<close>. Это списочная форма \<open>sleep_update\<close>.
\<close>
fun code_sleep :: "program \<Rightarrow> state \<Rightarrow> op \<Rightarrow> nat list \<Rightarrow> nat list" where
  "code_sleep _ _ _ [] = []"
| "code_sleep P s a (q # qs) =
     (case next_op P q s of
        None \<Rightarrow> q # code_sleep P s a qs
      | Some b \<Rightarrow>
          if independent_ops b a then q # code_sleep P s a qs
          else code_sleep P s a qs)"

text \<open>
  Бодрствующие разрешённые процессы из списка \<open>ps\<close>, которых нет в списке
  сна. Ими сеется открытое дерево.
\<close>
fun code_awake :: "program \<Rightarrow> state \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list" where
  "code_awake _ _ _ [] = []"
| "code_awake P s sleep (p # ps) =
     (if enabled P p s \<and> \<not> code_mem p sleep
      then p # code_awake P s sleep ps
      else code_awake P s sleep ps)"

text \<open>
  Подготовка дерева: удаляются спящие корни, и если дерево открыто, в него
  сеются бодрствующие разрешённые процессы. Это списочная форма
  \<open>checker_ready\<close>.
\<close>
definition code_ready :: "program \<Rightarrow> state \<Rightarrow> nat list \<Rightarrow> nat code_tree \<Rightarrow> nat code_tree" where
  "code_ready P s sleep W =
     (let W' = ct_remove sleep W in
      if ct_open W' then ct_seed (code_awake P s sleep (proc_order P)) W' else W')"

text \<open>
  Следующий процесс обхода: первый в порядке \<open>ps\<close>, который ещё не
  обработан, разрешён, не спит и является корнем дерева.
\<close>
fun code_next ::
  "program \<Rightarrow> state \<Rightarrow> nat list \<Rightarrow> nat code_tree \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat option"
where
  "code_next _ _ _ _ _ [] = None"
| "code_next P s sleep W done (p # ps) =
     (if \<not> code_mem p done \<and> enabled P p s \<and> \<not> code_mem p sleep \<and> ct_is_root W p
      then Some p
      else code_next P s sleep W done ps)"

text \<open>
  Исполнимый обход последовательной согласованности. В терминальном
  состоянии завершённый прогон даёт пустую трассу, а тупик увеличивает
  счётчик тупиков. При нулевом топливе нетерминальное состояние
  отсекается. Иначе дерево готовится и запускается цикл по процессам.
  Взаимно рекурсивный цикл выбирает процесс, ищет гонки, делает шаг,
  обходит ребёнка, откатывает шаг и передаёт гонки предкам.
\<close>
fun code_explore ::
  "nat \<Rightarrow> program \<Rightarrow> state \<Rightarrow> nat list \<Rightarrow> nat code_tree \<Rightarrow> vc_event list \<Rightarrow> clock_state \<Rightarrow> code_out"
and code_loop ::
  "nat \<Rightarrow> nat \<Rightarrow> program \<Rightarrow> state \<Rightarrow> nat list \<Rightarrow> nat code_tree \<Rightarrow> vc_event list \<Rightarrow>
    clock_state \<Rightarrow> nat list \<Rightarrow> code_out"
where
  "code_explore 0 P s sleep W es C =
     (if \<not> terminal_exec P s then CodeOut [] 0 1 []
      else if finished_exec P s then CodeOut [[]] 0 0 []
      else CodeOut [] 1 0 [])"
| "code_explore (Suc fuel) P s sleep W es C =
     (if terminal_exec P s then
        (if finished_exec P s then CodeOut [[]] 0 0 [] else CodeOut [] 1 0 [])
      else code_loop (n_procs P) fuel P s sleep (code_ready P s sleep W) es C [])"
| "code_loop 0 fuel P s sleep W es C done = code_empty"
| "code_loop (Suc n) fuel P s sleep W es C done =
     (case code_next P s sleep W done (proc_order P) of
        None \<Rightarrow> code_empty
      | Some p \<Rightarrow>
          (let a = the (next_op P p s);
               found = code_race_items es p a;
               W1 = code_insert_races (length es) found W;
               child = extend_event p a es C;
               undo = capture_undo p a s;
               s1 = exec_op p a s;
               rec = code_explore fuel P s1 (code_sleep P s a sleep)
                       (ct_child W1 p) (fst child) (snd child);
               s_back = undo_op undo s1;
               W2 = code_insert_races (length es) (co_races rec) W1;
               rest = code_loop n fuel P s_back (code_ins p sleep) W2 es C (code_ins p done);
               found_races = found @ code_ancestor (length es) (co_races rec) @ co_races rest
           in code_join p rec rest found_races))"

text \<open>
  Поиск из начального состояния: пустой сон, пустой узел, пустая история
  и нулевые часы. Результат — трассы, тупики и отсечения исполнимого цикла.
\<close>
definition code_search :: "nat \<Rightarrow> program \<Rightarrow> state \<Rightarrow> code_out" where
  "code_search fuel P s = code_explore fuel P s [] (CNode []) [] clock0"

section \<open>Исполнимые часовые гонки TSO\<close>

text \<open>
  Часовое закрытие гонки TSO конечным перебором. Более позднее
  конфликтующее событие должно видеть событие \<open>i\<close>.
\<close>
definition tso_clock_closed_exec :: "program \<Rightarrow> tso_vc_event list \<Rightarrow> nat \<Rightarrow> bool" where
  "tso_clock_closed_exec P es i \<longleftrightarrow>
     exists_upto (length es)
       (\<lambda>k. if i < k then tso_ev_conflict (es ! i) (es ! k) \<and> tso_sees P es k i
            else False)"

text \<open>
  Исполнимое закрытие TSO совпадает с \<open>tso_clock_closed_by_later_conflict\<close>.
\<close>
lemma tso_clock_closed_exec_iff:
  "tso_clock_closed_exec P es i \<longleftrightarrow> tso_clock_closed_by_later_conflict P es i"
proof
  assume "tso_clock_closed_exec P es i"
  then have "\<exists>k. k < length es \<and>
      (if i < k then tso_ev_conflict (es ! i) (es ! k) \<and> tso_sees P es k i else False)"
    by (simp add: tso_clock_closed_exec_def exists_upto_iff)
  then obtain k where k: "k < length es"
    and body: "if i < k then tso_ev_conflict (es ! i) (es ! k) \<and> tso_sees P es k i else False"
    by blast
  have ik: "i < k" using body by (cases "i < k") auto
  show "tso_clock_closed_by_later_conflict P es i"
    unfolding tso_clock_closed_by_later_conflict_def
    using ik k body by auto
next
  assume "tso_clock_closed_by_later_conflict P es i"
  then obtain k where ik: "i < k" and k: "k < length es"
    and cf: "tso_ev_conflict (es ! i) (es ! k)"
    and se: "tso_sees P es k i"
    by (auto simp: tso_clock_closed_by_later_conflict_def)
  have "exists_upto (length es)
      (\<lambda>k. if i < k then tso_ev_conflict (es ! i) (es ! k) \<and> tso_sees P es k i else False)"
    unfolding exists_upto_iff using ik k cf se by auto
  then show "tso_clock_closed_exec P es i" by (simp add: tso_clock_closed_exec_def)
qed

text \<open>
  Исполнимая следующая гонка TSO. Условия те же, что у
  \<open>tso_clock_next_race\<close>, а кванторы заменены конечным перебором.
\<close>
definition tso_code_next_race ::
  "program \<Rightarrow> tso_vc_event list \<Rightarrow> tso_state \<Rightarrow> nat \<Rightarrow> tactor \<Rightarrow> bool"
where
  "tso_code_next_race P es s i actor \<longleftrightarrow>
     i < length es \<and>
     tso_step_conflict (es ! i) P s actor \<and>
     \<not> tso_clock_closed_exec P es i \<and>
     \<not> exists_upto (length es)
          (\<lambda>m. if i < m then tso_ev_actor (es ! m) = actor \<and> tso_sees P es m i else False)"

text \<open>
  Исполнимая следующая гонка TSO совпадает с часовой. Список гонок цикла
  поэтому совпадает с \<open>tso_clock_race_items\<close>.
\<close>
lemma tso_code_next_race_iff:
  "tso_code_next_race P es s i actor \<longleftrightarrow> tso_clock_next_race P es s i actor"
proof
  assume code: "tso_code_next_race P es s i actor"
  have i: "i < length es" using code by (simp add: tso_code_next_race_def)
  have cf: "tso_step_conflict (es ! i) P s actor" using code by (simp add: tso_code_next_race_def)
  have closed: "\<not> tso_clock_closed_exec P es i" using code by (simp add: tso_code_next_race_def)
  have none: "\<not> exists_upto (length es)
      (\<lambda>m. if i < m then tso_ev_actor (es ! m) = actor \<and> tso_sees P es m i else False)"
    using code by (simp add: tso_code_next_race_def)
  have "\<not> tso_clock_closed_by_later_conflict P es i"
    using closed tso_clock_closed_exec_iff by simp
  moreover have "\<not> (\<exists>m. i < m \<and> m < length es \<and> tso_ev_actor (es ! m) = actor \<and> tso_sees P es m i)"
  proof
    assume "\<exists>m. i < m \<and> m < length es \<and> tso_ev_actor (es ! m) = actor \<and> tso_sees P es m i"
    then obtain m where im: "i < m" and m: "m < length es"
      and am: "tso_ev_actor (es ! m) = actor" and se: "tso_sees P es m i" by blast
    have "exists_upto (length es)
        (\<lambda>m. if i < m then tso_ev_actor (es ! m) = actor \<and> tso_sees P es m i else False)"
      unfolding exists_upto_iff using im m am se by auto
    then show False using none by simp
  qed
  ultimately show "tso_clock_next_race P es s i actor"
    using i cf by (simp add: tso_clock_next_race_def)
next
  assume clock: "tso_clock_next_race P es s i actor"
  have i: "i < length es" using clock by (simp add: tso_clock_next_race_def)
  have cf: "tso_step_conflict (es ! i) P s actor" using clock by (simp add: tso_clock_next_race_def)
  have closed: "\<not> tso_clock_closed_by_later_conflict P es i"
    using clock by (simp add: tso_clock_next_race_def)
  have none: "\<not> (\<exists>m. i < m \<and> m < length es \<and> tso_ev_actor (es ! m) = actor \<and> tso_sees P es m i)"
    using clock by (simp add: tso_clock_next_race_def)
  have "\<not> tso_clock_closed_exec P es i" using closed tso_clock_closed_exec_iff by simp
  moreover have "\<not> exists_upto (length es)
      (\<lambda>m. if i < m then tso_ev_actor (es ! m) = actor \<and> tso_sees P es m i else False)"
  proof
    assume "exists_upto (length es)
        (\<lambda>m. if i < m then tso_ev_actor (es ! m) = actor \<and> tso_sees P es m i else False)"
    then have "\<exists>m. m < length es \<and>
        (if i < m then tso_ev_actor (es ! m) = actor \<and> tso_sees P es m i else False)"
      by (simp add: exists_upto_iff)
    then obtain m where m: "m < length es"
      and body: "if i < m then tso_ev_actor (es ! m) = actor \<and> tso_sees P es m i else False"
      by blast
    have im: "i < m" using body by (cases "i < m") auto
    have "i < m \<and> m < length es \<and> tso_ev_actor (es ! m) = actor \<and> tso_sees P es m i"
      using im m body by simp
    then show False using none by blast
  qed
  ultimately show "tso_code_next_race P es s i actor"
    using i cf by (simp add: tso_code_next_race_def)
qed

text \<open>
  Индексы исполнимых гонок TSO для кандидата \<open>actor\<close> в состоянии \<open>s\<close>.
\<close>
fun tso_code_race_indices ::
  "program \<Rightarrow> tso_vc_event list \<Rightarrow> tso_state \<Rightarrow> tactor \<Rightarrow> nat list \<Rightarrow> nat list"
where
  "tso_code_race_indices _ _ _ _ [] = []"
| "tso_code_race_indices P es s actor (i # rest) =
     (if tso_code_next_race P es s i actor
      then i # tso_code_race_indices P es s actor rest
      else tso_code_race_indices P es s actor rest)"

text \<open>
  Пары из индекса гонки TSO и часовой последовательности обращения.
\<close>
fun tso_code_race_pairs ::
  "program \<Rightarrow> tso_vc_event list \<Rightarrow> tactor \<Rightarrow> nat list \<Rightarrow> (nat \<times> tactor list) list"
where
  "tso_code_race_pairs _ _ _ [] = []"
| "tso_code_race_pairs P es actor (i # rest) =
     (i, tso_clock_reversal_seq P es i actor) # tso_code_race_pairs P es actor rest"

text \<open>
  Гонки текущего шага TSO. Список совпадает с \<open>tso_clock_race_items\<close>.
\<close>
definition tso_code_race_items ::
  "program \<Rightarrow> tso_vc_event list \<Rightarrow> tso_state \<Rightarrow> tactor \<Rightarrow> (nat \<times> tactor list) list"
where
  "tso_code_race_items P es s actor =
     tso_code_race_pairs P es actor
       (tso_code_race_indices P es s actor (code_range (length es)))"

text \<open>
  Индексы исполнимого скана TSO совпадают с фильтром часового предиката.
\<close>
lemma tso_code_race_indices_eq:
  "tso_code_race_indices P es s actor xs =
     filter (\<lambda>i. tso_clock_next_race P es s i actor) xs"
  by (induct xs) (auto simp: tso_code_next_race_iff)

text \<open>
  Пары по списку индексов совпадают с отображением часового обращения TSO.
\<close>
lemma tso_code_race_pairs_eq:
  "tso_code_race_pairs P es actor xs =
     map (\<lambda>i. (i, tso_clock_reversal_seq P es i actor)) xs"
  by (induct xs) auto

text \<open>
  Исполнимый список гонок TSO совпадает с \<open>tso_clock_race_items\<close>.
\<close>
lemma tso_code_race_items_eq:
  "tso_code_race_items P es s actor = tso_clock_race_items P es s actor"
  by (simp add: tso_code_race_items_def tso_clock_race_items_def
      tso_code_race_indices_eq tso_code_race_pairs_eq code_range_eq)

section \<open>Исполнимый цикл TSO\<close>

text \<open>
  Результат исполнимого обхода TSO: трассы акторов, тупики, отсечения и
  гонки для предка.
\<close>
datatype tso_code_out =
  TsoCodeOut
    (tco_traces: "tactor list list")
    (tco_dead: nat)
    (tco_pruned: nat)
    (tco_races: "(nat \<times> tactor list) list")

text \<open>
  Пустой результат обхода TSO.
\<close>
definition tso_code_empty :: tso_code_out where
  "tso_code_empty = TsoCodeOut [] 0 0 []"

text \<open>
  Объединение результата ребёнка и братьев в обходе TSO. К трассам ребёнка
  в начало добавляется актор.
\<close>
definition tso_code_join ::
  "tactor \<Rightarrow> tso_code_out \<Rightarrow> tso_code_out \<Rightarrow> (nat \<times> tactor list) list \<Rightarrow> tso_code_out"
where
  "tso_code_join actor rec rest found_races =
     TsoCodeOut (map ((#) actor) (tco_traces rec) @ tco_traces rest)
                (tco_dead rec + tco_dead rest)
                (tco_pruned rec + tco_pruned rest)
                found_races"

text \<open>
  Обновление списка сна TSO. Актор без текущего действия остаётся во сне.
  Выполненный актор просыпается, если действие у него есть. Иначе актор
  остаётся во сне, только если его шаг независим от выполненного.
\<close>
fun tso_code_sleep ::
  "program \<Rightarrow> tso_state \<Rightarrow> tactor \<Rightarrow> tactor list \<Rightarrow> tactor list"
where
  "tso_code_sleep _ _ _ [] = []"
| "tso_code_sleep P s actor (q # qs) =
     (if \<not> tso_has_action P q s then q # tso_code_sleep P s actor qs
      else if q = actor then tso_code_sleep P s actor qs
      else if tso_independent P s q actor then q # tso_code_sleep P s actor qs
      else tso_code_sleep P s actor qs)"

text \<open>
  Бодрствующие разрешённые акторы TSO из списка \<open>actors\<close>.
\<close>
fun tso_code_awake ::
  "program \<Rightarrow> tso_state \<Rightarrow> tactor list \<Rightarrow> tactor list \<Rightarrow> tactor list"
where
  "tso_code_awake _ _ _ [] = []"
| "tso_code_awake P s sleep (actor # actors) =
     (if tso_enabled P actor s \<and> \<not> code_mem actor sleep
      then actor # tso_code_awake P s sleep actors
      else tso_code_awake P s sleep actors)"

text \<open>
  Подготовка дерева TSO: спящие корни удаляются, открытое дерево сеется
  бодрствующими разрешёнными акторами.
\<close>
definition tso_code_ready ::
  "program \<Rightarrow> tso_state \<Rightarrow> tactor list \<Rightarrow> tactor code_tree \<Rightarrow> tactor code_tree"
where
  "tso_code_ready P s sleep W =
     (let W' = ct_remove sleep W in
      if ct_open W' then ct_seed (tso_code_awake P s sleep (tso_actor_order P)) W' else W')"

text \<open>
  Следующий актор обхода TSO: первый в порядке акторов, который ещё не
  обработан, разрешён, не спит и является корнем дерева.
\<close>
fun tso_code_next ::
  "program \<Rightarrow> tso_state \<Rightarrow> tactor list \<Rightarrow> tactor code_tree \<Rightarrow> tactor list \<Rightarrow>
    tactor list \<Rightarrow> tactor option"
where
  "tso_code_next _ _ _ _ _ [] = None"
| "tso_code_next P s sleep W done (actor # actors) =
     (if \<not> code_mem actor done \<and> tso_enabled P actor s \<and>
         \<not> code_mem actor sleep \<and> ct_is_root W actor
      then Some actor
      else tso_code_next P s sleep W done actors)"

text \<open>
  Исполнимый обход TSO. Терминальное завершённое состояние даёт пустую
  трассу, тупик увеличивает счётчик, нулевое топливо отсекает
  нетерминальное состояние. Иначе цикл выбирает актора, ищет гонки по
  часам, делает шаг, обходит ребёнка, откатывает шаг и передаёт гонки
  предкам. Так повторяется \<open>tso_checker_explore\<close>.
\<close>
fun tso_code_explore ::
  "nat \<Rightarrow> program \<Rightarrow> tso_state \<Rightarrow> tactor list \<Rightarrow> tactor code_tree \<Rightarrow>
    tso_vc_event list \<Rightarrow> tso_clock_state \<Rightarrow> tso_code_out"
and tso_code_loop ::
  "nat \<Rightarrow> nat \<Rightarrow> program \<Rightarrow> tso_state \<Rightarrow> tactor list \<Rightarrow> tactor code_tree \<Rightarrow>
    tso_vc_event list \<Rightarrow> tso_clock_state \<Rightarrow> tactor list \<Rightarrow> tso_code_out"
where
  "tso_code_explore 0 P s sleep W es C =
     (if \<not> tso_terminal_exec P s then TsoCodeOut [] 0 1 []
      else if tso_finished_exec P s then TsoCodeOut [[]] 0 0 []
      else TsoCodeOut [] 1 0 [])"
| "tso_code_explore (Suc fuel) P s sleep W es C =
     (if tso_terminal_exec P s then
        (if tso_finished_exec P s then TsoCodeOut [[]] 0 0 [] else TsoCodeOut [] 1 0 [])
      else tso_code_loop (tso_n_actors P) fuel P s sleep (tso_code_ready P s sleep W) es C [])"
| "tso_code_loop 0 fuel P s sleep W es C done = tso_code_empty"
| "tso_code_loop (Suc n) fuel P s sleep W es C done =
     (case tso_code_next P s sleep W done (tso_actor_order P) of
        None \<Rightarrow> tso_code_empty
      | Some actor \<Rightarrow>
          (let found = tso_code_race_items P es s actor;
               W1 = code_insert_races (length es) found W;
               child = tso_extend_event P s actor es C;
               undo = tso_capture actor (tso_actor_op P actor s) s;
               s1 = tso_exec P actor s;
               rec = tso_code_explore fuel P s1 (tso_code_sleep P s actor sleep)
                       (ct_child W1 actor) (fst child) (snd child);
               s_back = tso_undo_op undo s1;
               W2 = code_insert_races (length es) (tco_races rec) W1;
               rest = tso_code_loop n fuel P s_back (code_ins actor sleep) W2
                        es C (code_ins actor done);
               found_races = found @ code_ancestor (length es) (tco_races rec) @ tco_races rest
           in tso_code_join actor rec rest found_races))"

text \<open>
  Поиск TSO из начального состояния: пустой сон, пустой узел, пустая
  история и нулевые часы.
\<close>
definition tso_code_search :: "nat \<Rightarrow> program \<Rightarrow> tso_state \<Rightarrow> tso_code_out" where
  "tso_code_search fuel P s =
     tso_code_explore fuel P s [] (CNode []) [] tso_clock0"

end
