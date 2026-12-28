theory Opdr_Source
  imports Opdr_Dpor
begin

text \<open>
  Source sets and wakeup trees for the acyclic sequential-consistency
  fragment. A wakeup tree stores whole reversal sequences, matching
  \<open>WakeupTree\<close> in \<open>src/main.rs\<close>: \<open>insert\<close>, \<open>is_covered\<close>, and
  \<open>remove_sleeping_root\<close>. A source set is a set of processes that can
  start every continuation up to Mazurkiewicz equivalence.
\<close>

text \<open>
  Структура файла. Сначала задаются дерево пробуждения \<open>wtree\<close> и операции
  вставки \<open>wt_insert\<close>, покрытия \<open>wt_covered\<close> и удаления спящих корней
  \<open>wt_remove_sleeping\<close>. Затем доказываются свойства этих операций и
  посева \<open>wt_seed\<close>. После этого вставка последовательности разворота
  \<open>wakeup_insert_reversal\<close> связывается с покрытием, а классическая
  таблица возврата \<open>backtrack_add\<close> противопоставляется дереву: она
  хранит только голову последовательности. Далее вводится исходное
  множество \<open>source_set\<close> и показывается, что множество всех разрешённых
  процессов является исходным. В конце пример \<open>prog_source\<close> показывает,
  что процесс, не входящий в исходное множество, всё же может начать
  запуск, эквивалентный запуску с головы из этого множества.
\<close>

section \<open>Деревья пробуждения\<close>

text \<open>
  Тип \<open>wtree\<close> хранит последовательности процессов. Лист \<open>WLeaf\<close>
  покрывает любую последовательность: так моделируется полностью
  раскрытый узел. Узел \<open>WNode ch\<close> задаёт отображение процесса в
  необязательное поддерево. Тип нужен, чтобы хранить целые
  последовательности разворота, как \<open>WakeupTree\<close> в реализации.
\<close>
datatype wtree = WLeaf | WNode "pid \<Rightarrow> wtree option"

text \<open>
  Пустое дерево \<open>wt_empty\<close> — узел без детей. Оно не покрывает ни одной
  последовательности и служит начальным деревом при посеве и вставке.
\<close>
definition wt_empty :: wtree where
  "wt_empty = WNode (\<lambda>_. None)"

text \<open>
  Функция \<open>wt_insert\<close> вставляет последовательность процессов в дерево.
  Вставка в лист оставляет лист. Вставка пустой последовательности в узел
  превращает узел в лист: последовательность считается полностью
  покрытой. Иначе голова последовательности получает поддерево, в которое
  рекурсивно вставляется хвост. Операция соответствует \<open>insert\<close>
  реализации и нужна, чтобы запоминать последовательности разворота.
\<close>
fun wt_insert :: "pid list \<Rightarrow> wtree \<Rightarrow> wtree" where
  "wt_insert _ WLeaf = WLeaf"
| "wt_insert [] (WNode _) = WLeaf"
| "wt_insert (p # ps) (WNode ch) =
     WNode (ch(p := Some (wt_insert ps (case ch p of None \<Rightarrow> wt_empty | Some t \<Rightarrow> t))))"

text \<open>
  Предикат \<open>wt_covered\<close> проверяет, покрывает ли дерево данную
  последовательность. Лист покрывает всё. Узел не покрывает пустую
  последовательность. Непустая последовательность покрыта, если у головы
  есть поддерево, покрывающее хвост. Предикат соответствует \<open>is_covered\<close>
  и нужен, чтобы решать, уже ли разворот записан в дереве.
\<close>
fun wt_covered :: "wtree \<Rightarrow> pid list \<Rightarrow> bool" where
  "wt_covered WLeaf _ = True"
| "wt_covered (WNode _) [] = False"
| "wt_covered (WNode ch) (p # ps) =
     (case ch p of None \<Rightarrow> False | Some t \<Rightarrow> wt_covered t ps)"

text \<open>
  Функция \<open>wt_remove_sleeping\<close> удаляет из корня узла детей спящих
  процессов. Лист не меняется. Операция соответствует
  \<open>remove_sleeping_root\<close> и нужна, чтобы спящий процесс не считался
  доступным корнем дерева пробуждения.
\<close>
fun wt_remove_sleeping :: "pid set \<Rightarrow> wtree \<Rightarrow> wtree" where
  "wt_remove_sleeping _ WLeaf = WLeaf"
| "wt_remove_sleeping Sleep (WNode ch) =
     WNode (\<lambda>p. if p \<in> Sleep then None else ch p)"

text \<open>
  Группа технических лемм о листьях и пустом дереве. Они разворачивают
  определения и служат базой для индукции по последовательностям.
\<close>

text \<open>Лист \<open>WLeaf\<close> покрывает любую последовательность \<open>seq\<close>.\<close>
lemma wt_covered_leaf: "wt_covered WLeaf seq"
  by simp

text \<open>Пустое дерево \<open>wt_empty\<close> не покрывает никакую последовательность.\<close>
lemma wt_empty_not_covered: "\<not> wt_covered wt_empty seq"
  by (cases seq) (simp_all add: wt_empty_def)

text \<open>Вставка любой последовательности в лист оставляет лист.\<close>
lemma wt_insert_leaf: "wt_insert seq WLeaf = WLeaf"
  by simp

text \<open>Вставка пустой последовательности в узел даёт лист.\<close>
lemma wt_insert_nil: "wt_insert [] (WNode ch) = WLeaf"
  by simp

text \<open>
  После вставки последовательности \<open>seq\<close> дерево покрывает эту
  последовательность. Это основное свойство корректности \<open>wt_insert\<close>:
  записанный разворот действительно отмечается как покрытый.
\<close>
lemma wt_covered_insert:
  "wt_covered (wt_insert seq t) seq"
proof (induct seq arbitrary: t)
  case Nil
  then show ?case by (cases t) simp_all
next
  case (Cons p ps)
  show ?case
  proof (cases t)
    case WLeaf
    then show ?thesis by simp
  next
    case (WNode ch)
    let ?child = "case ch p of None \<Rightarrow> wt_empty | Some u \<Rightarrow> u"
    have "wt_covered (wt_insert ps ?child) ps"
      by (rule Cons.hyps)
    then show ?thesis using WNode by simp
  qed
qed

text \<open>
  Вставка новой последовательности сохраняет покрытие уже покрытых
  последовательностей. Лемма нужна, чтобы дерево только расширяло
  множество покрытых разворотов и не теряло ранее записанные.
\<close>
lemma wt_covered_insert_mono:
  assumes "wt_covered t seq'"
  shows "wt_covered (wt_insert seq t) seq'"
  using assms
proof (induct seq arbitrary: t seq')
  case Nil
  then show ?case by (cases t) simp_all
next
  case (Cons p ps)
  show ?case
  proof (cases t)
    case WLeaf
    then show ?thesis using Cons.prems by simp
  next
    case (WNode ch)
    show ?thesis
    proof (cases seq')
      case Nil
      then show ?thesis using Cons.prems WNode by simp
    next
      case (Cons q qs)
      show ?thesis
      proof (cases "q = p")
        case True
        have child: "wt_covered (case ch p of None \<Rightarrow> wt_empty | Some u \<Rightarrow> u) qs"
        proof (cases "ch p")
          case None
          then have "\<not> wt_covered (WNode ch) (p # qs)" by simp
          then show ?thesis using Cons.prems WNode Cons True by simp
        next
          case (Some u)
          then show ?thesis using Cons.prems WNode Cons True by simp
        qed
        have "wt_covered (wt_insert ps (case ch p of None \<Rightarrow> wt_empty | Some u \<Rightarrow> u)) qs"
          by (rule Cons.hyps[OF child])
        then show ?thesis using WNode Cons True by simp
      next
        case False
        then show ?thesis using Cons.prems WNode Cons by (cases "ch q") simp_all
      qed
    qed
  qed
qed

text \<open>Удаление спящих корней из листа оставляет лист.\<close>
lemma wt_remove_sleeping_leaf:
  "wt_remove_sleeping Sleep WLeaf = WLeaf"
  by simp

text \<open>
  Если последовательность покрыта деревом и её голова не спит (или
  последовательность пуста), то она остаётся покрытой после удаления
  спящих корней. Лемма нужна, чтобы очистка спящих процессов не
  уничтожала покрытие бодрствующих разворотов.
\<close>
lemma wt_covered_remove_sleeping:
  assumes cov: "wt_covered t seq"
    and awake: "seq = [] \<or> hd seq \<notin> Sleep"
  shows "wt_covered (wt_remove_sleeping Sleep t) seq"
proof (cases t)
  case WLeaf
  then show ?thesis by simp
next
  case (WNode ch)
  show ?thesis
  proof (cases seq)
    case Nil
    then show ?thesis using cov WNode by simp
  next
    case (Cons p ps)
    have "p \<notin> Sleep" using awake Cons by simp
    then show ?thesis using cov WNode Cons by (cases "ch p") simp_all
  qed
qed

text \<open>
  После удаления спящих корней последовательность, начинающаяся со
  спящего процесса \<open>p\<close>, больше не покрыта. Лемма фиксирует назначение
  \<open>wt_remove_sleeping\<close>: спящий корень исключается из дерева.
\<close>
lemma wt_remove_sleeping_root:
  assumes "p \<in> Sleep"
  shows "\<not> wt_covered (wt_remove_sleeping Sleep (WNode ch)) (p # ps)"
  using assms by simp

text \<open>
  Посев \<open>wt_seed\<close> вставляет в дерево одноэлементные последовательности
  \<open>[p]\<close> для каждого процесса из списка \<open>ps\<close>. Он нужен, чтобы в начале
  поиска отметить разрешённые процессы как корни дерева пробуждения.
\<close>
definition wt_seed :: "pid list \<Rightarrow> wtree \<Rightarrow> wtree" where
  "wt_seed ps t = fold (\<lambda>p t. wt_insert [p] t) ps t"

text \<open>
  Посев сохраняет покрытие уже покрытой последовательности. Это следует
  из монотонности вставки и нужно, чтобы посев не стирал ранее
  записанные развороты.
\<close>
lemma wt_seed_preserves:
  assumes "wt_covered t seq"
  shows "wt_covered (wt_seed ps t) seq"
  using assms
proof (induct ps arbitrary: t)
  case Nil
  then show ?case by (simp add: wt_seed_def)
next
  case (Cons q qs)
  have "wt_covered (wt_insert [q] t) seq"
    by (rule wt_covered_insert_mono[OF Cons.prems])
  then have "wt_covered (wt_seed qs (wt_insert [q] t)) seq"
    by (rule Cons.hyps)
  then show ?case by (simp add: wt_seed_def)
qed

text \<open>
  Если процесс \<open>p\<close> входит в список посева, то после посева дерево
  покрывает одноэлементную последовательность \<open>[p]\<close>. Лемма нужна,
  чтобы посев действительно отмечал каждый заданный процесс как корень.
\<close>
lemma wt_seed_covers:
  assumes "p \<in> set ps"
  shows "wt_covered (wt_seed ps t) [p]"
  using assms
proof (induct ps arbitrary: t)
  case Nil
  then show ?case by simp
next
  case (Cons q qs)
  show ?case
  proof (cases "p \<in> set qs")
    case True
    then have "wt_covered (wt_seed qs (wt_insert [q] t)) [p]"
      by (rule Cons.hyps)
    then show ?thesis by (simp add: wt_seed_def)
  next
    case False
    then have pq: "p = q" using Cons.prems by simp
    have "wt_covered (wt_insert [q] t) [p]"
      using pq by (simp add: wt_covered_insert)
    then have "wt_covered (wt_seed qs (wt_insert [q] t)) [p]"
      by (rule wt_seed_preserves)
    then show ?thesis by (simp add: wt_seed_def)
  qed
qed

section \<open>Вставка последовательности разворота\<close>

text \<open>
  Определение \<open>wakeup_insert_reversal\<close> вставляет в дерево пробуждения
  последовательность разворота \<open>reversal_seq es i q\<close>. Оно связывает
  анализ гонок из \<open>Opdr_Dpor\<close> с деревом: найденный разворот
  запоминается целиком, а не только своей головой.
\<close>
definition wakeup_insert_reversal :: "wtree \<Rightarrow> vc_event list \<Rightarrow> nat \<Rightarrow> pid \<Rightarrow> wtree" where
  "wakeup_insert_reversal t es i q = wt_insert (reversal_seq es i q) t"

text \<open>
  После вставки разворота дерево покрывает последовательность
  \<open>reversal_seq es i q\<close>. Теорема переносит \<open>wt_covered_insert\<close> на
  последовательности разворота и нужна для корректности записи гонки.
\<close>
theorem wakeup_covers_reversal:
  "wt_covered (wakeup_insert_reversal t es i q) (reversal_seq es i q)"
  by (simp add: wakeup_insert_reversal_def wt_covered_insert)

text \<open>
  Если последовательность разворота имеет вид \<open>p # rest\<close>, то после
  вставки дерево покрывает и эту запись. Теорема нужна вызывающим
  доказательствам, которым удобнее работать с головой и хвостом.
\<close>
theorem wakeup_keeps_reversal_tail:
  assumes "reversal_seq es i q = p # rest"
  shows "wt_covered (wakeup_insert_reversal t es i q) (p # rest)"
proof -
  have "wt_covered (wakeup_insert_reversal t es i q) (reversal_seq es i q)"
    by (rule wakeup_covers_reversal)
  then show ?thesis using assms by simp
qed

text \<open>
  Классическая таблица возврата \<open>backtrack_add\<close> при непустой
  последовательности разворота добавляет только голову \<open>p\<close> в множество
  на глубине \<open>d\<close>. Теорема нужна как контраст с деревом пробуждения:
  дерево хранит всю последовательность, а таблица возврата — только
  первый процесс.
\<close>
theorem backtrack_stores_only_head:
  assumes "reversal_seq es i q = p # rest"
  shows "backtrack_add bt d (reversal_seq es i q) d = insert p (bt d)"
  using assms by (simp add: backtrack_add_def)

section \<open>Исходные множества\<close>

text \<open>
  Исходное множество \<open>source_set P s S\<close> — множество процессов, которое
  может начать всякое непустое продолжение из состояния \<open>s\<close> с точностью
  до эквивалентности Мазуркевича: для любого успешного непустого запуска
  \<open>w\<close> найдётся эквивалентный непустой запуск, чья голова принадлежит
  \<open>S\<close>. Определение нужно, чтобы поиск мог следовать только процессам
  из исходного множества и всё же покрывать все классы трасс.
\<close>
definition source_set :: "program \<Rightarrow> state \<Rightarrow> pid set \<Rightarrow> bool" where
  "source_set P s S \<longleftrightarrow>
     (\<forall>w. run P s w \<noteq> None \<longrightarrow> w \<noteq> [] \<longrightarrow>
        (\<exists>p \<in> S. \<exists>w'. trace_equiv P s w w' \<and> w' \<noteq> [] \<and> hd w' = p))"

text \<open>
  Голова успешного непустого запуска разрешена в исходном состоянии.
  Лемма нужна, чтобы связать первый шаг запуска с предикатом
  \<open>enabled\<close> при доказательстве, что множество разрешённых процессов
  является исходным.
\<close>
lemma run_nonempty_hd_enabled:
  assumes "run P s (p # ps) = Some s'"
  shows "enabled P p s"
  using assms by (auto simp: enabled_iff_step split: option.splits)

text \<open>
  Эквивалентность трасс рефлексивна: любой запуск эквивалентен себе.
  Лемма нужна как базовый свидетель в доказательстве
  \<open>enabled_source_set\<close>: исходный запуск сам начинается с разрешённой
  головы.
\<close>
lemma trace_equiv_refl: "trace_equiv P s w w"
  unfolding trace_equiv_def by (rule rtranclp.rtrancl_refl)

text \<open>
  Множество всех процессов, разрешённых в состоянии \<open>s\<close>, является
  исходным множеством. Теорема даёт канонический источник: достаточно
  следовать всем разрешённым процессам, чтобы покрыть каждый непустой
  запуск.
\<close>
theorem enabled_source_set:
  "source_set P s {p. enabled P p s}"
proof (unfold source_set_def, intro allI impI)
  fix w
  assume run: "run P s w \<noteq> None" and nonempty: "w \<noteq> []"
  obtain p ps where w: "w = p # ps" using nonempty by (cases w) auto
  obtain s' where "run P s (p # ps) = Some s'"
    using run w by auto
  then have en: "enabled P p s" by (rule run_nonempty_hd_enabled)
  have eqv: "trace_equiv P s w w" by (rule trace_equiv_refl)
  show "\<exists>p\<in>{p. enabled P p s}. \<exists>w'. trace_equiv P s w w' \<and> w' \<noteq> [] \<and> hd w' = p"
  proof (rule bexI[where x = p])
    show "\<exists>w'. trace_equiv P s w w' \<and> w' \<noteq> [] \<and> hd w' = p"
      using eqv w by auto
    show "p \<in> {p. enabled P p s}" using en by simp
  qed
qed

text \<open>
  Исходное множество монотонно: если \<open>S\<close> исходное и \<open>S \<subseteq> T\<close>, то и
  \<open>T\<close> исходное. Теорема нужна, чтобы расширять источник, например
  при вставке новых корней в дерево пробуждения.
\<close>
theorem source_set_mono:
  assumes src: "source_set P s S" and sub: "S \<subseteq> T"
  shows "source_set P s T"
proof (unfold source_set_def, intro allI impI)
  fix w
  assume run: "run P s w \<noteq> None" and nonempty: "w \<noteq> []"
  obtain p w' where pS: "p \<in> S" and eqv: "trace_equiv P s w w'"
    and w': "w' \<noteq> []" and hd: "hd w' = p"
    using src run nonempty by (auto simp: source_set_def)
  have "p \<in> T" using pS sub by blast
  then show "\<exists>p\<in>T. \<exists>w'. trace_equiv P s w w' \<and> w' \<noteq> [] \<and> hd w' = p"
    using eqv w' hd by blast
qed

text \<open>
  Если \<open>S\<close> — исходное множество и \<open>w\<close> — успешный непустой запуск, то
  существует эквивалентный запуск с головой из \<open>S\<close>. Теорема просто
  разворачивает определение \<open>source_set\<close> для успешного запуска и нужна
  как удобная форма для последующего поиска.
\<close>
theorem source_set_covers_start:
  assumes src: "source_set P s S"
    and run: "run P s w = Some s'"
    and nonempty: "w \<noteq> []"
  shows "\<exists>p \<in> S. \<exists>w'. trace_equiv P s w w' \<and> w' \<noteq> [] \<and> hd w' = p"
  using src run nonempty by (auto simp: source_set_def)

section \<open>Пример: исходное множество меньше множества разрешённых\<close>

text \<open>
  Программа \<open>prog_source\<close> из трёх процессов. Процесс 0 пишет в
  переменную 0. Процесс 1 читает переменную 1, затем переменную 0.
  Процесс 2 читает переменную 2, затем переменную 0. Пример нужен,
  чтобы показать: исходное множество может быть собственным
  подмножеством множества разрешённых процессов.
\<close>
definition prog_source :: program where
  "prog_source =
     \<lparr> n_procs = 3,
       n_vars = 3,
       n_regs = 1,
       n_mutexes = 0,
       code = (\<lambda>p. if p = 0 then [WriteConst 0 1]
                   else if p = 1 then [Read 1 0, Read 0 0]
                   else if p = 2 then [Read 2 0, Read 0 0]
                   else []) \<rparr>"

text \<open>
  Первые чтения процессов 1 и 2 независимы: они обращаются к разным
  переменным. Лемма нужна, чтобы обосновать перестановку шагов
  \<open>[2, 1]\<close> и \<open>[1, 2]\<close>.
\<close>
lemma prog_source_first_reads_independent:
  "independent_ops (Read 1 0) (Read 2 0)"
  by (simp add: independent_ops_def conflict_def)

text \<open>
  Группа лемм о разрешённости процессов программы \<open>prog_source\<close> в
  начальном состоянии. Они нужны как предпосылки перестановки и как
  свидетельство, что все три процесса разрешены в начале.
\<close>

text \<open>Процесс 1 разрешён в начальном состоянии \<open>prog_source\<close>.\<close>
lemma prog_source_q_enabled:
  "enabled prog_source 1 initial_state"
  by (simp add: prog_source_def initial_state_def enabled_def next_op_def op_wf_def)

text \<open>Процесс 2 разрешён в начальном состоянии \<open>prog_source\<close>.\<close>
lemma prog_source_r_enabled:
  "enabled prog_source 2 initial_state"
  by (simp add: prog_source_def initial_state_def enabled_def next_op_def op_wf_def)

text \<open>Процесс 0 разрешён в начальном состоянии \<open>prog_source\<close>.\<close>
lemma prog_source_p_enabled:
  "enabled prog_source 0 initial_state"
  by (simp add: prog_source_def initial_state_def enabled_def next_op_def op_wf_def)

text \<open>
  В начальном состоянии программы \<open>prog_source\<close> соседние шаги процессов
  2 и 1 можно переставить: получается смежный обмен \<open>[2, 1]\<close> на
  \<open>[1, 2]\<close>. Лемма нужна, чтобы получить эквивалентность трасс.
\<close>
lemma prog_source_qr_swap:
  "adjacent_swap prog_source initial_state [2, 1] [1, 2]"
proof -
  have "adjacent_swap prog_source initial_state ([] @ [2, 1] @ []) ([] @ [1, 2] @ [])"
  proof (rule adjacent_swap.swap)
    show "run prog_source initial_state [] = Some initial_state" by simp
    show "next_op prog_source 2 initial_state = Some (Read 2 0)"
      by (simp add: prog_source_def initial_state_def next_op_def)
    show "next_op prog_source 1 initial_state = Some (Read 1 0)"
      by (simp add: prog_source_def initial_state_def next_op_def)
    show "independent_steps 2 (Read 2 0) 1 (Read 1 0)"
      by (simp add: independent_steps_def independent_ops_def conflict_def)
    show "enabled prog_source 2 initial_state" by (rule prog_source_r_enabled)
    show "enabled prog_source 1 initial_state" by (rule prog_source_q_enabled)
  qed
  then show ?thesis by simp
qed

text \<open>
  Запуск \<open>[2, 1]\<close> эквивалентен запуску \<open>[1, 2]\<close>. Теорема показывает,
  что продолжение, начинающееся с процесса 2, можно заменить
  эквивалентным продолжением с головой 1.
\<close>
theorem prog_source_r_starts_as_q:
  "trace_equiv prog_source initial_state [2, 1] [1, 2]"
  unfolding trace_equiv_def
  by (rule r_into_rtranclp[where r = "adjacent_swap prog_source initial_state",
        OF prog_source_qr_swap])

text \<open>
  Запуск \<open>[2, 1]\<close> эквивалентен некоторому непустому запуску с головой
  из \<open>{0, 1}\<close>. Теорема иллюстрирует смысл исходного множества: процесс
  2 разрешён, но его старт покрывается процессами 0 и 1, потому что
  независимые чтения можно переставить.
\<close>
theorem prog_source_pq_covers_r_start:
  "\<exists>w'. trace_equiv prog_source initial_state [2, 1] w' \<and> w' \<noteq> [] \<and> hd w' \<in> {0, 1}"
proof -
  have "trace_equiv prog_source initial_state [2, 1] [1, 2]"
    by (rule prog_source_r_starts_as_q)
  then show ?thesis by auto
qed

end
