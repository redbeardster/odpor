theory Opdr_Cover
  imports Opdr_Search
begin

text \<open>
  Sleep-set search covers Mazurkiewicz traces of sequential-consistency
  programs, including programs with jumps. The explorer returns a
  depth-first path, and the lexicographically first maximal linearization
  of each trace stays awake at every step, so that linearization is
  explored whenever its length fits in the fuel.
\<close>

text \<open>
  Структура файла. Сначала доказываются свойства эквивалентности трасс
  \<open>trace_equiv\<close> и максимальных запусков. Затем вводится порядок поиска
  в глубину \<open>dfs_before\<close> и первый максимальный представитель класса
  \<open>dfs_first\<close>. Далее задаются накопление множества сна вдоль пути и
  индуктивные предикаты \<open>dfs_path\<close> и \<open>dfs_prefix\<close>, после чего
  устанавливается взаимное соответствие путей и множества
  \<open>sleep_explore\<close>. Независимый отрезок \<open>indep_seg\<close> объясняет, откуда
  процесс попадает в сон. Ключевая лемма \<open>dfs_first_awake\<close> показывает,
  что первый представитель класса остаётся бодрствующим на каждом шаге.
  Теорема \<open>sleep_explore_covers\<close> заключает, что поиск со множествами сна
  встречает представителя каждого класса Мазуркевича, если длина запуска
  укладывается в топливо.
\<close>


section \<open>Эквивалентность трасс\<close>

text \<open>
  Смежный обмен независимых шагов симметричен: если \<open>u\<close> получается из
  \<open>v\<close> одной перестановкой, то и обратно. Лемма нужна, чтобы
  эквивалентность трасс была симметричным отношением.
\<close>

lemma adjacent_swap_sym:
  assumes "adjacent_swap P s u v"
  shows "adjacent_swap P s v u"
  using assms
proof cases
  case (swap u0 s' p a q b v0)
  have qp: "q \<noteq> p" using swap by (simp add: independent_steps_def)
  have ind: "independent_steps q b p a"
    using swap by (simp add: independent_steps_def independent_ops_sym)
  have "adjacent_swap P s (u0 @ [q, p] @ v0) (u0 @ [p, q] @ v0)"
  proof (rule adjacent_swap.swap)
    show "run P s u0 = Some s'" using swap by simp
    show "next_op P q s' = Some b" using swap by simp
    show "next_op P p s' = Some a" using swap by simp
    show "independent_steps q b p a" by (rule ind)
    show "enabled P q s'" using swap by simp
    show "enabled P p s'" using swap by simp
  qed
  then show ?thesis using swap by simp
qed


text \<open>
  Группа лемм о том, что \<open>trace_equiv\<close> является отношением
  эквивалентности. Они нужны, чтобы классы Мазуркевича можно было
  сравнивать и склеивать вдоль общих префиксов.
\<close>

text \<open>Эквивалентность трасс рефлексивна: любой запуск эквивалентен себе.\<close>

lemma trace_equiv_refl:
  "trace_equiv P s w w"
  unfolding trace_equiv_def by (rule rtranclp.rtrancl_refl)


text \<open>Эквивалентность трасс симметрична. Доказательство опирается на симметрию смежного обмена.\<close>

lemma trace_equiv_sym:
  assumes "trace_equiv P s u v"
  shows "trace_equiv P s v u"
  using assms
  unfolding trace_equiv_def
proof (induct rule: rtranclp_induct)
  case base
  show ?case by (rule rtranclp.rtrancl_refl)
next
  case (step v w)
  have "adjacent_swap P s w v" by (rule adjacent_swap_sym[OF step.hyps(2)])
  then have "adjacent_swap P s w v" .
  then have "trace_equiv P s w v"
    unfolding trace_equiv_def by (rule r_into_rtranclp)
  then show ?case using step.hyps(3) unfolding trace_equiv_def
    by (rule rtranclp_trans)
qed


text \<open>Эквивалентность трасс транзитивна как рефлексивно-транзитивное замыкание смежного обмена.\<close>

lemma trace_equiv_trans:
  assumes "trace_equiv P s u v" and "trace_equiv P s v w"
  shows "trace_equiv P s u w"
  using assms unfolding trace_equiv_def by (rule rtranclp_trans)


text \<open>
  Если префикс \<open>u\<close> успешно исполняется и хвосты связаны смежным обменом
  в достигнутом состоянии, то целые последовательности тоже связаны
  смежным обменом. Лемма нужна, чтобы поднимать локальную перестановку
  к запуску с общим префиксом.
\<close>

lemma adjacent_swap_append_left:
  assumes run_u: "run P s u = Some s'"
    and sw: "adjacent_swap P s' v v'"
  shows "adjacent_swap P s (u @ v) (u @ v')"
  using sw
proof cases
  case (swap u0 s1 p a q b v0)
  have run_pref: "run P s (u @ u0) = Some s1"
    using run_u swap by (simp add: run_append)
  have "adjacent_swap P s ((u @ u0) @ [p, q] @ v0) ((u @ u0) @ [q, p] @ v0)"
  proof (rule adjacent_swap.swap)
    show "run P s (u @ u0) = Some s1" by (rule run_pref)
    show "next_op P p s1 = Some a" using swap by simp
    show "next_op P q s1 = Some b" using swap by simp
    show "independent_steps p a q b" using swap by simp
    show "enabled P p s1" using swap by simp
    show "enabled P q s1" using swap by simp
  qed
  then show ?thesis using swap by simp
qed


text \<open>
  Эквивалентность хвостов после успешного префикса поднимается до
  эквивалентности целых запусков. Лемма нужна при перестановках внутри
  продолжения фиксированного префикса.
\<close>

lemma trace_equiv_append_left:
  assumes run_u: "run P s u = Some s'"
    and eqv: "trace_equiv P s' v v'"
  shows "trace_equiv P s (u @ v) (u @ v')"
  using eqv
  unfolding trace_equiv_def
proof (induct rule: rtranclp_induct)
  case base
  show ?case by (rule rtranclp.rtrancl_refl)
next
  case (step y z)
  have "adjacent_swap P s (u @ y) (u @ z)"
    by (rule adjacent_swap_append_left[OF run_u step.hyps(2)])
  then have yz: "(adjacent_swap P s)\<^sup>*\<^sup>* (u @ y) (u @ z)"
    by (rule r_into_rtranclp)
  show ?case by (rule rtranclp_trans[OF step.hyps(3) yz])
qed


text \<open>
  Если первый шаг процесса \<open>p\<close> успешен, эквивалентность хвостов
  сохраняется после приписывания \<open>p\<close>. Лемма нужна в индукции покрытия:
  эквивалентность дочерних запусков даёт эквивалентность родительских.
\<close>

lemma trace_equiv_cons:
  assumes step: "step P p s = Some s'"
    and eqv: "trace_equiv P s' v v'"
  shows "trace_equiv P s (p # v) (p # v')"
proof -
  have "run P s [p] = Some s'" using step by simp
  then have "trace_equiv P s ([p] @ v) ([p] @ v')"
    by (rule trace_equiv_append_left[OF _ eqv])
  then show ?thesis by simp
qed


section \<open>Максимальные запуски\<close>

text \<open>
  В успешном запуске каждый идентификатор процесса меньше числа
  процессов программы. Лемма нужна для конечности множеств запусков:
  алфавит ограничен.
\<close>

lemma run_pid_bound:
  assumes "run P s w = Some s'"
  shows "\<forall>p \<in> set w. p < n_procs P"
  using assms
proof (induct w arbitrary: s)
  case Nil
  then show ?case by simp
next
  case (Cons p ps)
  obtain s1 where step: "step P p s = Some s1" and rest: "run P s1 ps = Some s'"
    using Cons.prems by (auto split: option.splits)
  have "p < n_procs P" by (rule step_pid_bound[OF step])
  moreover have "\<forall>q \<in> set ps. q < n_procs P" by (rule Cons.hyps[OF rest])
  ultimately show ?case by auto
qed


text \<open>
  Непустой максимальный запуск начинается с разрешённого процесса, а
  хвост максимален в состоянии после этого шага. Лемма нужна, чтобы
  разбирать максимальный запуск по первому шагу.
\<close>

lemma maximal_run_step:
  assumes "maximal_run P s (p # w)"
  shows "enabled P p s \<and> maximal_run P (exec_op p (the (next_op P p s)) s) w"
proof -
  obtain sf where run: "run P s (p # w) = Some sf" and fin: "terminal P sf"
    using assms by (auto simp: maximal_run_def)
  obtain s1 where step: "step P p s = Some s1" and rest: "run P s1 w = Some sf"
    using run by (auto split: option.splits)
  have en: "enabled P p s" using step by (simp add: enabled_iff_step)
  have s1_eq: "s1 = exec_op p (the (next_op P p s)) s"
    using enabled_next_the[OF en] step by simp
  show ?thesis using en rest fin s1_eq by (auto simp: maximal_run_def)
qed


text \<open>
  В терминальном состоянии единственный максимальный запуск — пустой.
  Лемма нужна как базовый случай покрытия: из конца исполнения поиск
  возвращает пустую последовательность.
\<close>

lemma terminal_maximal_nil:
  assumes "terminal P s"
  shows "maximal_run P s w \<longleftrightarrow> w = []"
proof
  assume "maximal_run P s w"
  then obtain sf where run: "run P s w = Some sf" and "terminal P sf"
    by (auto simp: maximal_run_def)
  show "w = []"
  proof (cases w)
    case Nil
    then show ?thesis by simp
  next
    case (Cons p ps)
    obtain s1 where "step P p s = Some s1"
      using run Cons by (auto split: option.splits)
    then have "enabled P p s" by (simp add: enabled_iff_step)
    then have "\<not> terminal P s" by (auto simp: terminal_def)
    then show ?thesis using assms by simp
  qed
next
  assume "w = []"
  then show "maximal_run P s w" using assms by (simp add: maximal_run_def)
qed


text \<open>
  Максимальный запуск не может быть собственным префиксом другого
  максимального запуска: после терминального состояния шаг невозможен.
  Лемма фиксирует, что максимальные запуски несравнимы по префиксу.
\<close>

lemma maximal_run_not_prefix:
  assumes max_u: "maximal_run P s u"
    and max_uv: "maximal_run P s (u @ v)"
    and ne: "v \<noteq> []"
  shows False
proof -
  obtain sf where run_u: "run P s u = Some sf" and fin: "terminal P sf"
    using max_u by (auto simp: maximal_run_def)
  obtain sf' where run_uv: "run P s (u @ v) = Some sf'"
    using max_uv by (auto simp: maximal_run_def)
  have "run P sf v = Some sf'"
    using run_uv run_u by (simp add: run_append)
  then obtain p ps where "v = p # ps"
    using ne by (cases v) auto
  then obtain s1 where "step P p sf = Some s1"
    using \<open>run P sf v = Some sf'\<close> by (auto split: option.splits)
  then have "enabled P p sf" by (simp add: enabled_iff_step)
  then show False using fin by (auto simp: terminal_def)
qed


section \<open>Конечность множеств запусков\<close>

text \<open>
  Множество списков ограниченной длины над конечным алфавитом процессов
  конечно. Лемма нужна как объемлющее конечное множество для оценок
  числа максимальных запусков.
\<close>

lemma finite_bounded_pid_lists:
  "finite {w :: pid list. length w \<le> n \<and> (\<forall>p \<in> set w. p < k)}"
proof -
  have "\<forall>w :: pid list. length w \<le> n \<and> (\<forall>p \<in> set w. p < k) \<longrightarrow>
      w \<in> (\<Union>m\<le>n. {xs. set xs \<subseteq> {..<k} \<and> length xs = m})"
    by auto
  moreover have "finite (\<Union>m\<le>n. {xs :: pid list. set xs \<subseteq> {..<k} \<and> length xs = m})"
    by (intro finite_UN_I finite_atMost finite_lists_length_eq) simp
  show ?thesis
  proof (rule finite_subset)
    show "{w :: pid list. length w \<le> n \<and> (\<forall>p \<in> set w. p < k)} \<subseteq>
        (\<Union>m\<le>n. {xs. set xs \<subseteq> {..<k} \<and> length xs = m})"
      by auto
    show "finite (\<Union>m\<le>n. {xs :: pid list. set xs \<subseteq> {..<k} \<and> length xs = m})"
      by (intro finite_UN_I finite_atMost finite_lists_length_eq) simp
  qed
qed


text \<open>
  Для программы без переходов множество максимальных запусков из
  состояния с корректными счётчиками команд конечно: длина ограничена
  числом оставшихся инструкций, а алфавит — числом процессов. Лемма
  нужна, чтобы у конечного множества существовал минимальный элемент.
\<close>

lemma jump_free_maximal_finite:
  assumes jf: "jump_free P"
    and pc: "\<forall>q < n_procs P. pc_of s q \<le> length (code P q)"
  shows "finite {w. maximal_run P s w}"
proof (rule finite_subset[OF _ finite_bounded_pid_lists
    [where n = "rem_steps P s" and k = "n_procs P"]])
  show "{w. maximal_run P s w} \<subseteq>
      {w. length w \<le> rem_steps P s \<and> (\<forall>p \<in> set w. p < n_procs P)}"
  proof
    fix w assume "w \<in> {w. maximal_run P s w}"
    then obtain sf where run: "run P s w = Some sf"
      by (auto simp: maximal_run_def)
    have "length w \<le> rem_steps P s"
      by (rule jump_free_run_bounded[OF jf run pc])
    moreover have "\<forall>p \<in> set w. p < n_procs P"
      by (rule run_pid_bound[OF run])
    ultimately show "w \<in> {w. length w \<le> rem_steps P s \<and> (\<forall>p \<in> set w. p < n_procs P)}"
      by simp
  qed
qed


section \<open>Порядок поиска в глубину\<close>

text \<open>
  Отношение \<open>dfs_before u v\<close> означает, что последовательности \<open>u\<close> и
  \<open>v\<close> имеют общий префикс, после которого в \<open>u\<close> стоит меньший
  идентификатор процесса, чем в \<open>v\<close>. Это порядок обхода в глубину:
  поиск сначала пробует меньшие номера процессов. Определение нужно,
  чтобы выделить лексикографически первый представитель класса трасс.
\<close>

definition dfs_before :: "pid list \<Rightarrow> pid list \<Rightarrow> bool" where
  "dfs_before u v \<longleftrightarrow>
     (\<exists>xs a b ys zs. u = xs @ a # ys \<and> v = xs @ b # zs \<and> a < b)"


text \<open>
  Приписывание одной и той же головы сохраняет порядок \<open>dfs_before\<close>.
  Лемма нужна, чтобы сравнивать продолжения после общего первого шага.
\<close>

lemma dfs_before_cons_same:
  "dfs_before (p # u) (p # v) \<longleftrightarrow> dfs_before u v"
proof
  assume "dfs_before (p # u) (p # v)"
  then obtain xs a b ys zs where
    u: "p # u = xs @ a # ys" and v: "p # v = xs @ b # zs" and ab: "a < b"
    by (auto simp: dfs_before_def)
  show "dfs_before u v"
  proof (cases xs)
    case Nil
    then have "a = p" and "b = p" using u v by simp_all
    then show ?thesis using ab by simp
  next
    case (Cons x xs')
    have "x = p" using u Cons by simp
    have "u = xs' @ a # ys" and "v = xs' @ b # zs"
      using u v Cons by simp_all
    then show ?thesis using ab by (auto simp: dfs_before_def)
  qed
next
  assume "dfs_before u v"
  then obtain xs a b ys zs where
    "u = xs @ a # ys" and "v = xs @ b # zs" and "a < b"
    by (auto simp: dfs_before_def)
  then show "dfs_before (p # u) (p # v)"
    using \<open>a < b\<close> by (auto simp: dfs_before_def intro: exI[where x = "p # xs"])
qed


text \<open>
  Порядок \<open>dfs_before\<close> иррефлексивен: последовательность не
  предшествует себе. Лемма нужна при доказательстве существования
  минимального элемента.
\<close>

lemma dfs_before_irrefl:
  "\<not> dfs_before w w"
proof
  assume "dfs_before w w"
  then obtain xs a b ys zs where "w = xs @ a # ys" and "w = xs @ b # zs" and "a < b"
    by (auto simp: dfs_before_def)
  then have "a = b"
    by (metis append_eq_append_conv_if list.inject)
  then show False using \<open>a < b\<close> by simp
qed


text \<open>
  Группа технических лемм о списках. Они нужны только для доказательства
  транзитивности \<open>dfs_before\<close>: сравниваются позиции первого различия.
\<close>

text \<open>При положительном \<open>k\<close> взятие \<open>k\<close> элементов сохраняет голову списка.\<close>

lemma take_cons_diff:
  assumes "0 < k"
  shows "take k (b # zs) = b # take (k - 1) zs"
  using assms by (cases k) simp_all


text \<open>
  Если два разложения списка совпадают и первый префикс короче второго,
  второй префикс восстанавливается как продолжение первого. Лемма нужна
  в случае, когда точки различия двух пар лежат на разной глубине.
\<close>

lemma append_cons_eq_take:
  assumes "xs @ b # zs = xs2 @ c # ys2" and "length xs < length xs2"
  shows "xs2 = xs @ b # take (length xs2 - Suc (length xs)) zs"
proof -
  have "xs2 = take (length xs2) (xs2 @ c # ys2)" by simp
  also have "\<dots> = take (length xs2) (xs @ b # zs)" using assms(1) by simp
  also have "\<dots> = xs @ take (length xs2 - length xs) (b # zs)"
    using assms(2) by (simp add: take_append)
  also have "\<dots> = xs @ b # take (length xs2 - Suc (length xs)) zs"
  proof -
    have "0 < length xs2 - length xs" using assms(2) by simp
    then show ?thesis by (simp add: take_cons_diff)
  qed
  finally show ?thesis .
qed


text \<open>
  Если два разложения совпадают и префиксы одной длины, то префиксы и
  следующие элементы совпадают. Лемма нужна в случае одинаковой глубины
  различия.
\<close>

lemma append_cons_eq_nth:
  assumes eq: "xs @ b # zs = xs2 @ c # ys2" and len: "length xs = length xs2"
  shows "xs = xs2 \<and> b = c"
  using eq len
proof (induct xs arbitrary: xs2)
  case Nil
  then have "xs2 = []" by (cases xs2) simp_all
  then show ?case using Nil by simp
next
  case (Cons x xs)
  then obtain x2 xs2' where xs2: "xs2 = x2 # xs2'" by (cases xs2) auto
  have eq': "xs @ b # zs = xs2' @ c # ys2" using Cons.prems xs2 by simp
  have len': "length xs = length xs2'" using Cons.prems xs2 by simp
  have "xs = xs2' \<and> b = c" by (rule Cons.hyps[OF eq' len'])
  moreover have "x = x2" using Cons.prems xs2 by simp
  ultimately show ?case using xs2 by simp
qed


text \<open>
  Порядок \<open>dfs_before\<close> транзитивен. Доказательство сравнивает глубины
  первого различия в двух парах. Транзитивность нужна, чтобы минимум
  конечного множества был определён корректно.
\<close>

lemma dfs_before_trans:
  assumes uv: "dfs_before u v" and vw: "dfs_before v w"
  shows "dfs_before u w"
proof -
  obtain xs a b ys zs where
    u: "u = xs @ a # ys" and v1: "v = xs @ b # zs" and ab: "a < b"
    using uv unfolding dfs_before_def by blast
  obtain xs2 c d ys2 zs2 where
    v2: "v = xs2 @ c # ys2" and w: "w = xs2 @ d # zs2" and cd: "c < d"
    using vw unfolding dfs_before_def by blast
  have veq: "xs @ b # zs = xs2 @ c # ys2" using v1 v2 by simp
  show ?thesis
  proof (cases "length xs" "length xs2" rule: linorder_cases)
    case less
    have xs2_eq: "xs2 = xs @ b # take (length xs2 - Suc (length xs)) zs"
      by (rule append_cons_eq_take[OF veq less])
    have "w = xs @ b # (take (length xs2 - Suc (length xs)) zs @ d # zs2)"
      using w xs2_eq by simp
    then show ?thesis using u ab unfolding dfs_before_def by blast
  next
    case equal
    have "xs = xs2" and "b = c" using append_cons_eq_nth[OF veq equal] by simp_all
    have "a < d" using ab cd \<open>b = c\<close> by simp
    have "w = xs @ d # zs2" using w \<open>xs = xs2\<close> by simp
    then show ?thesis using u \<open>a < d\<close> unfolding dfs_before_def by blast
  next
    case greater
    have xs_eq: "xs = xs2 @ c # take (length xs - Suc (length xs2)) ys2"
      by (rule append_cons_eq_take[OF veq[symmetric] greater])
    have "u = xs2 @ c # (take (length xs - Suc (length xs2)) ys2 @ a # ys)"
      using u xs_eq by simp
    then show ?thesis using w cd unfolding dfs_before_def by blast
  qed
qed


text \<open>
  Если непустые последовательности связаны порядком \<open>dfs_before\<close>, то
  либо голова первой меньше, либо головы равны и хвосты снова связаны
  тем же порядком. Лемма раскрывает лексикографический характер порядка.
\<close>

lemma dfs_before_hd:
  assumes "dfs_before u v" and "u \<noteq> []" and "v \<noteq> []"
  shows "hd u < hd v \<or> (hd u = hd v \<and> dfs_before (tl u) (tl v))"
proof -
  obtain xs a b ys zs where
    u: "u = xs @ a # ys" and v: "v = xs @ b # zs" and ab: "a < b"
    using assms(1) by (auto simp: dfs_before_def)
  show ?thesis
  proof (cases xs)
    case Nil
    then show ?thesis using u v ab by simp
  next
    case (Cons x xs')
    have "hd u = x" and "hd v = x" using u v Cons by simp_all
    moreover have "dfs_before (tl u) (tl v)"
      using u v Cons ab by (auto simp: dfs_before_def)
    ultimately show ?thesis by simp
  qed
qed

text \<open>
  A nonempty finite set of runs has a lexicographically minimal element.
  The maximality assumptions are kept for the callers; the order argument
  itself only needs finiteness and nonemptiness.
\<close>


text \<open>
  У непустого конечного множества есть элемент, которому ни один другой
  элемент множества не предшествует в порядке \<open>dfs_before\<close>.
  Предположения о максимальности сохранены для вызывающих лемм; само
  рассуждение о порядке требует лишь конечности и непустоты. Лемма нужна,
  чтобы у класса максимальных линеаризаций существовал первый
  представитель.
\<close>

lemma dfs_minimal_exists:
  assumes fin: "finite A"
    and ne: "A \<noteq> {}"
    and max: "\<forall>w \<in> A. maximal_run P s w"
  shows "\<exists>w \<in> A. \<forall>w' \<in> A. \<not> dfs_before w' w"
  using fin ne max
proof (induct A arbitrary: s rule: finite_ne_induct)
  case (singleton w)
  then show ?case using dfs_before_irrefl by simp
next
  case (insert w A)
  obtain m where mA: "m \<in> A" and mmin: "\<forall>w' \<in> A. \<not> dfs_before w' m"
    using insert.hyps insert.prems by blast
  have max_w: "maximal_run P s w" and max_m: "maximal_run P s m"
    using insert.prems mA by auto
  show ?case
  proof (cases "dfs_before w m")
    case True
    have "\<forall>w' \<in> insert w A. \<not> dfs_before w' w"
    proof
      fix w' assume "w' \<in> insert w A"
      show "\<not> dfs_before w' w"
      proof
        assume bef: "dfs_before w' w"
        show False
        proof (cases "w' = w")
          case True
          then show False using bef dfs_before_irrefl by simp
        next
          case False
          then have "w' \<in> A" using \<open>w' \<in> insert w A\<close> by simp
          have "dfs_before w' m" by (rule dfs_before_trans[OF bef True])
          then show False using mmin \<open>w' \<in> A\<close> by blast
        qed
      qed
    qed
    then show ?thesis by blast
  next
    case False
    have "\<forall>w' \<in> insert w A. \<not> dfs_before w' m"
    proof
      fix w' assume "w' \<in> insert w A"
      show "\<not> dfs_before w' m"
      proof (cases "w' = w")
        case True
        then show ?thesis using False by simp
      next
        case False
        then have "w' \<in> A" using \<open>w' \<in> insert w A\<close> by simp
        then show ?thesis using mmin by blast
      qed
    qed
    then show ?thesis using mA by blast
  qed
qed


section \<open>Первый представитель класса\<close>

text \<open>
  Предикат \<open>dfs_first P s w\<close> означает, что \<open>w\<close> — максимальный запуск и
  среди всех максимальных запусков, эквивалентных ему, нет
  последовательности, предшествующей \<open>w\<close> в порядке поиска в глубину.
  Это лексикографически первый максимальный представитель своего класса.
  Определение нужно, потому что именно этот представитель остаётся
  бодрствующим при поиске со множествами сна.
\<close>

definition dfs_first :: "program \<Rightarrow> state \<Rightarrow> pid list \<Rightarrow> bool" where
  "dfs_first P s w \<longleftrightarrow>
     maximal_run P s w \<and>
     (\<forall>w'. maximal_run P s w' \<and> trace_equiv P s w w' \<longrightarrow> \<not> dfs_before w' w)"


text \<open>
  Группа лемм о сохранении длины. Они нужны, чтобы эквивалентные запуски
  одновременно укладывались в одно и то же топливо.
\<close>

text \<open>Смежный обмен сохраняет длину последовательности.\<close>

lemma adjacent_swap_length:
  assumes "adjacent_swap P s u v"
  shows "length u = length v"
  using assms by (cases) simp


text \<open>Эквивалентные трассы имеют одинаковую длину.\<close>

lemma trace_equiv_length:
  assumes "trace_equiv P s u v"
  shows "length u = length v"
proof -
  have "rtranclp (adjacent_swap P s) u v" using assms by (simp add: trace_equiv_def)
  then show ?thesis
  proof (induct rule: rtranclp_induct)
    case base
    then show ?case by simp
  next
    case (step y z)
    have "length y = length z" by (rule adjacent_swap_length[OF step.hyps(2)])
    then show ?case using step.hyps by simp
  qed
qed


text \<open>
  Множество максимальных запусков, эквивалентных данному максимальному
  запуску, конечно: все они той же длины и используют ограниченный
  алфавит процессов. Лемма нужна для существования первого представителя
  без предположения об отсутствии переходов.
\<close>

lemma maximal_equiv_finite:
  assumes max: "maximal_run P s w"
  shows "finite {w'. maximal_run P s w' \<and> trace_equiv P s w w'}"
proof (rule finite_subset[OF _ finite_bounded_pid_lists
    [where n = "length w" and k = "n_procs P"]])
  show "{w'. maximal_run P s w' \<and> trace_equiv P s w w'} \<subseteq>
      {w'. length w' \<le> length w \<and> (\<forall>p \<in> set w'. p < n_procs P)}"
  proof
    fix w' assume "w' \<in> {w'. maximal_run P s w' \<and> trace_equiv P s w w'}"
    then have max': "maximal_run P s w'" and eqv: "trace_equiv P s w w'" by simp_all
    obtain sf where run: "run P s w' = Some sf"
      using max' by (auto simp: maximal_run_def)
    have "length w' = length w" using trace_equiv_length[OF eqv] by simp
    moreover have "\<forall>p \<in> set w'. p < n_procs P" by (rule run_pid_bound[OF run])
    ultimately show "w' \<in> {w'. length w' \<le> length w \<and> (\<forall>p \<in> set w'. p < n_procs P)}"
      by simp
  qed
qed


text \<open>
  Для любого максимального запуска существует эквивалентный запуск,
  являющийся первым в своём классе. Лемма выбирает минимальный элемент
  конечного класса эквивалентности и нужна как свидетель покрытия:
  достаточно исследовать первый представитель.
\<close>

lemma dfs_first_exists:
  assumes max: "maximal_run P s w"
  shows "\<exists>w'. dfs_first P s w' \<and> trace_equiv P s w w'"
proof -
  define A where "A = {w'. maximal_run P s w' \<and> trace_equiv P s w w'}"
  have wA: "w \<in> A"
    using max trace_equiv_refl by (simp add: A_def)
  have finA: "finite A"
    unfolding A_def by (rule maximal_equiv_finite[OF max])
  have Ane: "A \<noteq> {}" using wA by blast
  have maxA: "\<forall>u \<in> A. maximal_run P s u" by (auto simp: A_def)
  obtain w' where wA': "w' \<in> A" and min: "\<forall>u \<in> A. \<not> dfs_before u w'"
    using dfs_minimal_exists[OF finA Ane maxA] by blast
  have max': "maximal_run P s w'" and eqv: "trace_equiv P s w w'"
    using wA' by (auto simp: A_def)
  have first: "\<forall>u. maximal_run P s u \<and> trace_equiv P s w' u \<longrightarrow> \<not> dfs_before u w'"
  proof (intro allI impI)
    fix u
    assume u: "maximal_run P s u \<and> trace_equiv P s w' u"
    have "trace_equiv P s w u"
      by (rule trace_equiv_trans[OF eqv]) (use u in simp)
    then have "u \<in> A" using u by (simp add: A_def)
    then show "\<not> dfs_before u w'" using min by simp
  qed
  show ?thesis
  proof (rule exI[where x = w'])
    show "dfs_first P s w' \<and> trace_equiv P s w w'"
      using max' first eqv by (simp add: dfs_first_def)
  qed
qed



section \<open>Пути поиска и накопление сна\<close>

text \<open>
  Множество \<open>sleep_before P s Sleep p\<close> — сон, накопленный к моменту,
  когда поиск рассматривает процесс \<open>p\<close>: исходный сон плюс все меньшие
  разрешённые и ещё не спавшие процессы. Определение моделирует цикл
  проверщика, который после исследования процесса добавляет его в сон
  родителя, и нужно для описания пути поиска в глубину.
\<close>

definition sleep_before :: "program \<Rightarrow> state \<Rightarrow> pid set \<Rightarrow> pid \<Rightarrow> pid set" where
  "sleep_before P s Sleep p =
     Sleep \<union> {q. q < p \<and> enabled P q s \<and> q \<notin> Sleep}"


text \<open>
  Множество \<open>sleep_after_choice\<close> — сон дочернего состояния после выбора
  процесса \<open>p\<close>: сначала к сну добавляются меньшие разрешённые процессы,
  затем сон обновляется операцией выбранного процесса. Определение нужно,
  чтобы рекурсивно описывать путь поиска.
\<close>

definition sleep_after_choice ::
  "program \<Rightarrow> state \<Rightarrow> pid set \<Rightarrow> pid \<Rightarrow> pid set" where
  "sleep_after_choice P s Sleep p =
     sleep_update P s (the (next_op P p s)) (sleep_before P s Sleep p)"


text \<open>
  Функция \<open>dfs_sleep_along\<close> вычисляет множество сна после прохождения
  последовательности процессов, на каждом шаге применяя
  \<open>sleep_after_choice\<close>. Она нужна, чтобы говорить о сне в конце префикса
  пути поиска.
\<close>

fun dfs_sleep_along ::
  "program \<Rightarrow> state \<Rightarrow> pid set \<Rightarrow> pid list \<Rightarrow> pid set" where
  "dfs_sleep_along P s Sleep [] = Sleep"
| "dfs_sleep_along P s Sleep (p # ps) =
     dfs_sleep_along P (exec_op p (the (next_op P p s)) s)
       (sleep_after_choice P s Sleep p) ps"


text \<open>
  Индуктивный предикат \<open>dfs_path\<close> описывает полный путь поиска в
  глубину: из терминального состояния путь пуст; иначе выбирается
  разрешённый бодрствующий процесс с допустимым идентификатором, и хвост
  является путём в дочернем состоянии с обновлённым сном. Предикат нужен
  как логическая спецификация результата \<open>sleep_explore\<close>.
\<close>

inductive dfs_path :: "program \<Rightarrow> state \<Rightarrow> pid set \<Rightarrow> pid list \<Rightarrow> bool" where
  nil: "terminal P s \<Longrightarrow> dfs_path P s Sleep []"
| cons: "\<lbrakk> enabled P p s; p \<notin> Sleep; p < n_procs P;
           dfs_path P (exec_op p (the (next_op P p s)) s)
             (sleep_after_choice P s Sleep p) v \<rbrakk>
         \<Longrightarrow> dfs_path P s Sleep (p # v)"


text \<open>
  Индуктивный предикат \<open>dfs_prefix\<close> описывает префикс пути поиска: те же
  шаги, что у \<open>dfs_path\<close>, но без требования терминальности в конце.
  Предикат нужен, чтобы рассуждать о частичных путях и о сне вдоль них.
\<close>

inductive dfs_prefix :: "program \<Rightarrow> state \<Rightarrow> pid set \<Rightarrow> pid list \<Rightarrow> bool" where
  nil: "dfs_prefix P s Sleep []"
| cons: "\<lbrakk> enabled P p s; p \<notin> Sleep; p < n_procs P;
           dfs_prefix P (exec_op p (the (next_op P p s)) s)
             (sleep_after_choice P s Sleep p) v \<rbrakk>
         \<Longrightarrow> dfs_prefix P s Sleep (p # v)"


text \<open>
  Всякий полный путь поиска является префиксом пути. Лемма нужна, чтобы
  переносить свойства префиксов на полные пути.
\<close>

lemma dfs_path_prefix:
  assumes "dfs_path P s Sleep w"
  shows "dfs_prefix P s Sleep w"
  using assms
proof (induct rule: dfs_path.induct)
  case (nil P s Sleep)
  show ?case by (rule dfs_prefix.nil)
next
  case (cons P p s Sleep v)
  then show ?case by (auto intro: dfs_prefix.cons)
qed


text \<open>
  Префикс пути поиска является успешным запуском. Лемма нужна, потому
  что каждый шаг префикса разрешён.
\<close>

lemma dfs_prefix_run:
  assumes "dfs_prefix P s Sleep w"
  shows "run P s w \<noteq> None"
  using assms
proof (induct rule: dfs_prefix.induct)
  case (nil P s Sleep)
  show ?case by simp
next
  case (cons P p s Sleep v)
  have en: "enabled P p s" using cons.hyps by simp
  have step: "step P p s = Some (exec_op p (the (next_op P p s)) s)"
    using enabled_next_the[OF en] by simp
  then show ?case using cons.hyps by simp
qed


text \<open>
  Сон вдоль конкатенации равен сну вдоль хвоста, начатому со сна после
  префикса, если префикс успешно исполняется. Лемма нужна, чтобы
  разбивать путь на префикс и продолжение.
\<close>

lemma dfs_sleep_along_append:
  assumes "run P s u = Some s'"
  shows "dfs_sleep_along P s Sleep (u @ v) =
    dfs_sleep_along P s' (dfs_sleep_along P s Sleep u) v"
  using assms
proof (induct u arbitrary: s Sleep)
  case Nil
  then show ?case by simp
next
  case (Cons p u)
  obtain s1 where step: "step P p s = Some s1" and rest: "run P s1 u = Some s'"
    using Cons.prems by (auto split: option.splits)
  have en: "enabled P p s" using step by (simp add: enabled_iff_step)
  have s1_eq: "s1 = exec_op p (the (next_op P p s)) s"
    using enabled_next_the[OF en] step by simp
  have run_tail: "run P (exec_op p (the (next_op P p s)) s) u = Some s'"
    using rest s1_eq by simp
  have "dfs_sleep_along P s Sleep ((p # u) @ v) =
      dfs_sleep_along P (exec_op p (the (next_op P p s)) s)
        (sleep_after_choice P s Sleep p) (u @ v)"
    by simp
  also have "\<dots> = dfs_sleep_along P s'
      (dfs_sleep_along P (exec_op p (the (next_op P p s)) s)
        (sleep_after_choice P s Sleep p) u) v"
    by (rule Cons.hyps[OF run_tail])
  finally show ?case by simp
qed


text \<open>
  Если \<open>u\<close> — префикс пути, после него процесс \<open>p\<close> разрешён, бодрствует
  относительно накопленного сна и имеет допустимый идентификатор, то
  \<open>u\<close> с приписанным \<open>p\<close> тоже префикс пути. Лемма нужна, чтобы
  наращивать путь первого представителя класса.
\<close>

lemma dfs_prefix_snoc:
  assumes pref: "dfs_prefix P s Sleep u"
    and runu: "run P s u = Some s'"
    and en: "enabled P p s'"
    and awake: "p \<notin> dfs_sleep_along P s Sleep u"
    and bound: "p < n_procs P"
  shows "dfs_prefix P s Sleep (u @ [p])"
  using pref runu en awake bound
proof (induct arbitrary: s' rule: dfs_prefix.induct)
  case (nil P s Sleep)
  then show ?case by (auto intro: dfs_prefix.cons dfs_prefix.nil)
next
  case (cons P q s Sleep v)
  have enq: "enabled P q s" using cons.hyps by simp
  have step: "step P q s = Some (exec_op q (the (next_op P q s)) s)"
    using enabled_next_the[OF enq] by simp
  have run_tail: "run P (exec_op q (the (next_op P q s)) s) v = Some s'"
    using cons.prems(1) step by simp
  have awake_tail: "p \<notin> dfs_sleep_along P
      (exec_op q (the (next_op P q s)) s)
      (sleep_after_choice P s Sleep q) v"
    using cons.prems(3) by simp
  have "dfs_prefix P (exec_op q (the (next_op P q s)) s)
      (sleep_after_choice P s Sleep q) (v @ [p])"
    by (rule cons.hyps(5)[OF run_tail cons.prems(2) awake_tail cons.prems(4)])
  then show ?case using cons.hyps by (auto intro: dfs_prefix.cons)
qed


text \<open>
  Группа лемм, разворачивающих накопление сна. Они нужны при разборе
  цикла \<open>sleep_from\<close> по номеру процесса.
\<close>

text \<open>Процесс принадлежит \<open>sleep_before\<close> для себя тогда и только тогда, когда он уже спал.\<close>

lemma sleep_before_self:
  "p \<in> sleep_before P s Sleep p \<longleftrightarrow> p \<in> Sleep"
  by (auto simp: sleep_before_def)


text \<open>
  Переход от процесса \<open>p\<close> к \<open>Suc p\<close> добавляет \<open>p\<close> в накопленный сон
  в точности тогда, когда \<open>p\<close> разрешён и ещё не спал. Лемма описывает
  шаг цикла проверщика.
\<close>

lemma sleep_before_Suc:
  "sleep_before P s Sleep (Suc p) =
     (if enabled P p s \<and> p \<notin> Sleep
      then insert p (sleep_before P s Sleep p)
      else sleep_before P s Sleep p)"
proof (cases "enabled P p s \<and> p \<notin> Sleep")
  case True
  have eq: "sleep_before P s Sleep (Suc p) =
      insert p (sleep_before P s Sleep p)"
  proof (rule set_eqI)
    fix q
    show "q \<in> sleep_before P s Sleep (Suc p) \<longleftrightarrow>
        q \<in> insert p (sleep_before P s Sleep p)"
    proof (cases "q = p")
      case True
      then show ?thesis using \<open>enabled P p s \<and> p \<notin> Sleep\<close>
        by (auto simp: sleep_before_def)
    next
      case False
      then show ?thesis by (auto simp: sleep_before_def)
    qed
  qed
  show ?thesis using True eq by simp
next
  case False
  have eq: "sleep_before P s Sleep (Suc p) = sleep_before P s Sleep p"
  proof (rule set_eqI)
    fix q
    show "q \<in> sleep_before P s Sleep (Suc p) \<longleftrightarrow>
        q \<in> sleep_before P s Sleep p"
    proof (cases "q = p")
      case qp: True
      show ?thesis using qp False by (auto simp: sleep_before_def)
    next
      case qp: False
      show ?thesis using qp by (auto simp: sleep_before_def)
    qed
  qed
  have neg: "\<not> (enabled P p s \<and> p \<notin> Sleep)" using False by simp
  have "(if enabled P p s \<and> p \<notin> Sleep
         then insert p (sleep_before P s Sleep p)
         else sleep_before P s Sleep p) =
        sleep_before P s Sleep p"
    using neg by (simp only: if_False)
  then show ?thesis using eq by simp
qed


text \<open>Определение \<open>sleep_after_choice\<close> совпадает с обновлением сна после накопления меньших процессов.\<close>

lemma sleep_after_choice_eq:
  "sleep_after_choice P s Sleep p =
     sleep_update P s (the (next_op P p s)) (sleep_before P s Sleep p)"
  by (simp add: sleep_after_choice_def)


section \<open>Соответствие поиска и путей\<close>

text \<open>
  Всякая последовательность из \<open>sleep_from\<close> непуста. Лемма нужна, чтобы
  у найденного запуска существовала голова при рассуждениях о порядке
  процессов.
\<close>

lemma sleep_from_nonempty:
  assumes "w \<in> sleep_from fuel P s Sleep ps"
  shows "w \<noteq> []"
  using assms
proof (induct ps arbitrary: Sleep w)
  case Nil
  then show ?case by simp
next
  case (Cons p ps)
  show ?case
  proof (cases "enabled P p s \<and> p \<notin> Sleep")
    case False
    have "w \<in> sleep_from fuel P s Sleep ps"
      using Cons.prems sleep_from_skip[OF False] by simp
    then show ?thesis by (rule Cons.hyps)
  next
    case True
    then have en: "enabled P p s" and awake: "p \<notin> Sleep" by simp_all
    have mem: "w \<in> (#) p ` sleep_explore fuel P
          (exec_op p (the (next_op P p s)) s)
          (sleep_update P s (the (next_op P p s)) Sleep)
        \<union> sleep_from fuel P s (insert p Sleep) ps"
      using Cons.prems sleep_from_take[OF en awake] by simp
    show ?thesis
    proof (cases "w \<in> (#) p ` sleep_explore fuel P
          (exec_op p (the (next_op P p s)) s)
          (sleep_update P s (the (next_op P p s)) Sleep)")
      case True
      then obtain v where "w = p # v" by auto
      then show ?thesis by simp
    next
      case False
      have "w \<in> sleep_from fuel P s (insert p Sleep) ps"
        using mem False by blast
      then show ?thesis by (rule Cons.hyps)
    qed
  qed
qed


text \<open>
  Обход процессов, начиная с \<open>p\<close> при сне \<open>sleep_before p\<close>, даёт
  подмножество полного обхода с исходным сном. Лемма нужна, чтобы
  найденный на хвосте запуск принадлежал полному поиску.
\<close>

lemma sleep_from_tail_subset:
  assumes "p \<le> n_procs P"
  shows "sleep_from fuel P s (sleep_before P s Sleep p) [p..<n_procs P]
      \<subseteq> sleep_from fuel P s Sleep [0..<n_procs P]"
  using assms
proof (induct p)
  case 0
  have "sleep_before P s Sleep 0 = Sleep" by (auto simp: sleep_before_def)
  then show ?case by simp
next
  case (Suc p)
  have p_lt: "p < n_procs P" using Suc.prems by simp
  have ih: "sleep_from fuel P s (sleep_before P s Sleep p) [p..<n_procs P]
      \<subseteq> sleep_from fuel P s Sleep [0..<n_procs P]"
    by (rule Suc.hyps) (use Suc.prems in simp)
  have range: "[p..<n_procs P] = p # [Suc p..<n_procs P]"
    using p_lt by (simp add: upt_rec)
  show ?case
  proof (cases "enabled P p s \<and> p \<notin> Sleep")
    case False
    have skip_cond: "\<not> (enabled P p s \<and> p \<notin> sleep_before P s Sleep p)"
      using False sleep_before_self by simp
    have skip: "sleep_from fuel P s (sleep_before P s Sleep p) (p # [Suc p..<n_procs P]) =
          sleep_from fuel P s (sleep_before P s Sleep p) [Suc p..<n_procs P]"
      by (rule sleep_from_skip[OF skip_cond])
    have sb: "sleep_before P s Sleep (Suc p) = sleep_before P s Sleep p"
    proof -
      have neg: "\<not> (enabled P p s \<and> p \<notin> Sleep)" using False by simp
      have "sleep_before P s Sleep (Suc p) =
          (if enabled P p s \<and> p \<notin> Sleep
           then insert p (sleep_before P s Sleep p)
           else sleep_before P s Sleep p)"
        by (rule sleep_before_Suc)
      then show ?thesis using neg by (simp only: if_False)
    qed
    have "sleep_from fuel P s (sleep_before P s Sleep (Suc p)) [Suc p..<n_procs P] =
        sleep_from fuel P s (sleep_before P s Sleep p) [p..<n_procs P]"
      using skip sb range by simp
    then show ?thesis using ih by simp
  next
    case True
    then have en: "enabled P p s" and awake: "p \<notin> Sleep" by simp_all
    have awake_acc: "p \<notin> sleep_before P s Sleep p"
      using awake sleep_before_self by simp
    have take: "sleep_from fuel P s (sleep_before P s Sleep p) (p # [Suc p..<n_procs P]) =
        (#) p ` sleep_explore fuel P
              (exec_op p (the (next_op P p s)) s)
              (sleep_update P s (the (next_op P p s)) (sleep_before P s Sleep p))
        \<union> sleep_from fuel P s (insert p (sleep_before P s Sleep p)) [Suc p..<n_procs P]"
      by (rule sleep_from_take[OF en awake_acc])
    have sb: "sleep_before P s Sleep (Suc p) = insert p (sleep_before P s Sleep p)"
    proof -
      have "sleep_before P s Sleep (Suc p) =
          (if enabled P p s \<and> p \<notin> Sleep
           then insert p (sleep_before P s Sleep p)
           else sleep_before P s Sleep p)"
        by (rule sleep_before_Suc)
      then show ?thesis using True by simp
    qed
    have "sleep_from fuel P s (sleep_before P s Sleep (Suc p)) [Suc p..<n_procs P]
        \<subseteq> sleep_from fuel P s (sleep_before P s Sleep p) [p..<n_procs P]"
      using take sb range by auto
    then show ?thesis using ih by blast
  qed
qed


text \<open>
  Если найденный полным обходом запуск имеет голову не меньше \<open>p\<close>, то
  он принадлежит обходу, начинающемуся с \<open>p\<close> при накопленном сне.
  Вспомогательная формулировка с кванторами нужна для индукции по \<open>p\<close>.
\<close>

lemma sleep_from_head_ge_nat:
  shows "\<forall>w. p \<le> n_procs P \<longrightarrow>
      w \<in> sleep_from fuel P s Sleep [0..<n_procs P] \<longrightarrow>
      p \<le> hd w \<longrightarrow>
      w \<in> sleep_from fuel P s (sleep_before P s Sleep p) [p..<n_procs P]"
proof (induct p)
  case 0
  show ?case by (auto simp: sleep_before_def)
next
  case (Suc p)
  show ?case
  proof (intro allI impI)
    fix w
    assume suc_le: "Suc p \<le> n_procs P"
      and mem: "w \<in> sleep_from fuel P s Sleep [0..<n_procs P]"
      and hd_ge: "Suc p \<le> hd w"
    have p_lt: "p < n_procs P" using suc_le by simp
    have p_le: "p \<le> n_procs P" using p_lt by simp
    have w_ne: "w \<noteq> []" by (rule sleep_from_nonempty[OF mem])
    have hd_ne: "hd w \<noteq> p" using hd_ge by simp
    have p_le_hd: "p \<le> hd w" using hd_ge by simp
    have mem_p: "w \<in> sleep_from fuel P s (sleep_before P s Sleep p) [p..<n_procs P]"
      using Suc.hyps p_le mem p_le_hd by blast
    have range: "[p..<n_procs P] = p # [Suc p..<n_procs P]"
      using p_lt by (simp add: upt_rec)
    show "w \<in> sleep_from fuel P s (sleep_before P s Sleep (Suc p)) [Suc p..<n_procs P]"
    proof (cases "enabled P p s \<and> p \<notin> Sleep")
      case False
      have skip_cond: "\<not> (enabled P p s \<and> p \<notin> sleep_before P s Sleep p)"
        using False sleep_before_self by simp
      have skip: "sleep_from fuel P s (sleep_before P s Sleep p) (p # [Suc p..<n_procs P]) =
            sleep_from fuel P s (sleep_before P s Sleep p) [Suc p..<n_procs P]"
        by (rule sleep_from_skip[OF skip_cond])
      have sb: "sleep_before P s Sleep (Suc p) = sleep_before P s Sleep p"
      proof -
        have neg: "\<not> (enabled P p s \<and> p \<notin> Sleep)" using False by simp
        have "sleep_before P s Sleep (Suc p) =
            (if enabled P p s \<and> p \<notin> Sleep
             then insert p (sleep_before P s Sleep p)
             else sleep_before P s Sleep p)"
          by (rule sleep_before_Suc)
        then show ?thesis using neg by (simp only: if_False)
      qed
      have "w \<in> sleep_from fuel P s (sleep_before P s Sleep p) [Suc p..<n_procs P]"
        using mem_p skip range by simp
      then show ?thesis using sb by simp
    next
      case True
      then have en: "enabled P p s" and awake: "p \<notin> Sleep" by simp_all
      have awake_acc: "p \<notin> sleep_before P s Sleep p"
        using awake sleep_before_self by simp
      have take: "sleep_from fuel P s (sleep_before P s Sleep p) (p # [Suc p..<n_procs P]) =
          (#) p ` sleep_explore fuel P
                (exec_op p (the (next_op P p s)) s)
                (sleep_update P s (the (next_op P p s)) (sleep_before P s Sleep p))
          \<union> sleep_from fuel P s (insert p (sleep_before P s Sleep p)) [Suc p..<n_procs P]"
        by (rule sleep_from_take[OF en awake_acc])
      have sb: "sleep_before P s Sleep (Suc p) = insert p (sleep_before P s Sleep p)"
      proof -
        have "sleep_before P s Sleep (Suc p) =
            (if enabled P p s \<and> p \<notin> Sleep
             then insert p (sleep_before P s Sleep p)
             else sleep_before P s Sleep p)"
          by (rule sleep_before_Suc)
        then show ?thesis using True by simp
      qed
      have not_image: "w \<notin> (#) p ` sleep_explore fuel P
            (exec_op p (the (next_op P p s)) s)
            (sleep_update P s (the (next_op P p s)) (sleep_before P s Sleep p))"
      proof
        assume "w \<in> (#) p ` sleep_explore fuel P
            (exec_op p (the (next_op P p s)) s)
            (sleep_update P s (the (next_op P p s)) (sleep_before P s Sleep p))"
        then obtain v where "w = p # v" by auto
        then have "hd w = p" using w_ne by simp
        then show False using hd_ne by simp
      qed
      have "w \<in> sleep_from fuel P s (insert p (sleep_before P s Sleep p)) [Suc p..<n_procs P]"
        using mem_p take range not_image by auto
      then show ?thesis using sb by simp
    qed
  qed
qed


text \<open>
  Та же оценка головы в форме с явными предположениями. Лемма нужна,
  чтобы отнести путь с головой \<open>p\<close> к хвосту обхода, начинающемуся с
  этого процесса.
\<close>

lemma sleep_from_head_ge:
  assumes p_le: "p \<le> n_procs P"
    and mem: "w \<in> sleep_from fuel P s Sleep [0..<n_procs P]"
    and head: "p \<le> hd w"
  shows "w \<in> sleep_from fuel P s (sleep_before P s Sleep p) [p..<n_procs P]"
  using sleep_from_head_ge_nat[where p = p] p_le mem head by blast


text \<open>
  Если дочерний поиск возвращает только пути \<open>dfs_path\<close>, то обход
  хвоста списка процессов тоже возвращает пути. Индукция идёт по числу
  оставшихся процессов. Лемма нужна для корректности соответствия поиска
  и путей.
\<close>

lemma sleep_from_tail_path_nat:
  assumes ih: "\<And>s Sleep w. w \<in> sleep_explore fuel P s Sleep \<Longrightarrow> dfs_path P s Sleep w"
  shows "\<forall>p w. n_procs P - p = d \<longrightarrow> p \<le> n_procs P \<longrightarrow>
           w \<in> sleep_from fuel P s (sleep_before P s Sleep p) [p..<n_procs P] \<longrightarrow>
           dfs_path P s Sleep w"
proof (induct d)
  case 0
  show ?case
  proof (intro allI impI)
    fix p w
    assume diff: "n_procs P - p = 0" and p_le: "p \<le> n_procs P"
      and mem: "w \<in> sleep_from fuel P s (sleep_before P s Sleep p) [p..<n_procs P]"
    have peq: "p = n_procs P" using diff p_le by simp
    have empty_range: "[p..<n_procs P] = []" using peq by simp
    have "sleep_from fuel P s (sleep_before P s Sleep p) [p..<n_procs P] = {}"
      unfolding empty_range by simp
    then have "w \<in> {}" using mem by simp
    then show "dfs_path P s Sleep w" by simp
  qed
next
  case (Suc d)
  show ?case
  proof (intro allI impI)
    fix p w
    assume diff: "n_procs P - p = Suc d" and p_le: "p \<le> n_procs P"
      and mem: "w \<in> sleep_from fuel P s (sleep_before P s Sleep p) [p..<n_procs P]"
    have p_lt: "p < n_procs P" using diff p_le by simp
    have range: "[p..<n_procs P] = p # [Suc p..<n_procs P]"
      using p_lt by (simp add: upt_rec)
    have tail_le: "Suc p \<le> n_procs P" using p_lt by simp
    have tail_diff: "n_procs P - Suc p = d" using diff by simp
    show "dfs_path P s Sleep w"
    proof (cases "enabled P p s \<and> p \<notin> sleep_before P s Sleep p")
      case False
      have "sleep_from fuel P s (sleep_before P s Sleep p) (p # [Suc p..<n_procs P]) =
            sleep_from fuel P s (sleep_before P s Sleep p) [Suc p..<n_procs P]"
        by (rule sleep_from_skip[OF False])
      moreover have "sleep_before P s Sleep (Suc p) = sleep_before P s Sleep p"
      proof -
        have neg: "\<not> (enabled P p s \<and> p \<notin> Sleep)"
          using False sleep_before_self by simp
        have "sleep_before P s Sleep (Suc p) =
            (if enabled P p s \<and> p \<notin> Sleep
             then insert p (sleep_before P s Sleep p)
             else sleep_before P s Sleep p)"
          by (rule sleep_before_Suc)
        then show ?thesis using neg by (simp only: if_False)
      qed
      ultimately have tail_mem:
        "w \<in> sleep_from fuel P s (sleep_before P s Sleep (Suc p)) [Suc p..<n_procs P]"
        using mem range by simp
      show ?thesis
        using Suc.hyps[rule_format, OF tail_diff tail_le tail_mem] .
    next
      case True
      then have en: "enabled P p s" and awake_acc: "p \<notin> sleep_before P s Sleep p"
        by simp_all
      have awake: "p \<notin> Sleep" using awake_acc sleep_before_self by simp
      have take: "sleep_from fuel P s (sleep_before P s Sleep p) (p # [Suc p..<n_procs P]) =
          (#) p ` sleep_explore fuel P
                (exec_op p (the (next_op P p s)) s)
                (sleep_after_choice P s Sleep p)
          \<union> sleep_from fuel P s (insert p (sleep_before P s Sleep p)) [Suc p..<n_procs P]"
        using sleep_from_take[OF en awake_acc] by (simp add: sleep_after_choice_def)
      have mem_take: "w \<in> (#) p ` sleep_explore fuel P
                (exec_op p (the (next_op P p s)) s)
                (sleep_after_choice P s Sleep p)
          \<union> sleep_from fuel P s (insert p (sleep_before P s Sleep p)) [Suc p..<n_procs P]"
        using mem range take by simp
      show ?thesis
      proof (cases "w \<in> (#) p ` sleep_explore fuel P
                (exec_op p (the (next_op P p s)) s)
                (sleep_after_choice P s Sleep p)")
        case True
        then obtain v where w: "w = p # v"
          and vmem: "v \<in> sleep_explore fuel P
                (exec_op p (the (next_op P p s)) s)
                (sleep_after_choice P s Sleep p)"
          by auto
        have child: "dfs_path P (exec_op p (the (next_op P p s)) s)
                (sleep_after_choice P s Sleep p) v"
          by (rule ih[OF vmem])
        show ?thesis
          using w en awake p_lt child by (auto intro: dfs_path.cons)
      next
        case False
        have "w \<in> sleep_from fuel P s (insert p (sleep_before P s Sleep p)) [Suc p..<n_procs P]"
          using mem_take False by blast
        moreover have "sleep_before P s Sleep (Suc p) = insert p (sleep_before P s Sleep p)"
          using True sleep_before_self by (simp add: sleep_before_Suc)
        ultimately have tail_mem:
          "w \<in> sleep_from fuel P s (sleep_before P s Sleep (Suc p)) [Suc p..<n_procs P]"
          by simp
        show ?thesis
          using Suc.hyps[rule_format, OF tail_diff tail_le tail_mem] .
      qed
    qed
  qed
qed


text \<open>
  Следствие предыдущей леммы с фиксированным начальным процессом \<open>p\<close>.
  Оно нужно как шаг индукции для \<open>sleep_explore_dfs_path\<close>.
\<close>

lemma sleep_from_tail_path:
  assumes ih: "\<And>s Sleep w. w \<in> sleep_explore fuel P s Sleep \<Longrightarrow> dfs_path P s Sleep w"
    and p_le: "p \<le> n_procs P"
    and mem: "w \<in> sleep_from fuel P s (sleep_before P s Sleep p) [p..<n_procs P]"
  shows "dfs_path P s Sleep w"
proof -
  have nat: "\<forall>pa wa. n_procs P - pa = n_procs P - p \<longrightarrow> pa \<le> n_procs P \<longrightarrow>
      wa \<in> sleep_from fuel P s (sleep_before P s Sleep pa) [pa..<n_procs P] \<longrightarrow>
      dfs_path P s Sleep wa"
    by (rule sleep_from_tail_path_nat[OF ih, where d = "n_procs P - p"])
  show ?thesis using nat p_le mem by simp
qed


text \<open>
  Всякая последовательность, найденная \<open>sleep_explore\<close>, является путём
  поиска \<open>dfs_path\<close>. Лемма показывает, что реализация поиска
  удовлетворяет логической спецификации пути.
\<close>

lemma sleep_explore_dfs_path:
  "w \<in> sleep_explore fuel P s Sleep \<Longrightarrow> dfs_path P s Sleep w"
proof (induct fuel arbitrary: P s Sleep w)
  case 0
  then show ?case
    by (cases "terminal P s") (auto intro: dfs_path.nil)
next
  case (Suc fuel)
  then show ?case
  proof (cases "terminal P s")
    case True
    have wnil: "w = []" using Suc.prems True by simp
    have "dfs_path P s Sleep []" by (rule dfs_path.nil[OF True])
    then show ?thesis using wnil by simp
  next
    case False
    have mem: "w \<in> sleep_from fuel P s Sleep [0..<n_procs P]"
      using Suc.prems False by (simp add: proc_order_def)
    have sb0: "sleep_before P s Sleep 0 = Sleep" by (auto simp: sleep_before_def)
    have mem0: "w \<in> sleep_from fuel P s (sleep_before P s Sleep 0) [0..<n_procs P]"
      using mem sb0 by simp
    have ih: "\<And>s Sleep w. w \<in> sleep_explore fuel P s Sleep \<Longrightarrow> dfs_path P s Sleep w"
      using Suc.hyps by blast
    show ?thesis
    proof (rule sleep_from_tail_path[OF ih])
      show "0 \<le> n_procs P" by simp
      show "w \<in> sleep_from fuel P s (sleep_before P s Sleep 0) [0..<n_procs P]"
        by (rule mem0)
    qed
  qed
qed


text \<open>
  Непустой путь поиска, длина которого укладывается в топливо и голова
  которого не меньше \<open>p\<close>, принадлежит обходу \<open>sleep_from\<close>, начиная с
  процесса \<open>p\<close>. Лемма нужна для полноты: специфицированный путь
  действительно находится поиском.
\<close>

lemma dfs_path_in_from:
  assumes path: "dfs_path P s Sleep w"
    and nonempty: "w \<noteq> []"
    and fuel: "length w \<le> Suc fuel"
    and p_le: "p \<le> n_procs P"
    and head: "p \<le> hd w"
  shows "w \<in> sleep_from fuel P s (sleep_before P s Sleep p) [p..<n_procs P]"
  using path nonempty fuel p_le head
proof (induct arbitrary: p fuel rule: dfs_path.induct)
  case (nil P s Sleep)
  then show ?case using nil.prems by simp
next
  case (cons P p0 s Sleep v)
  have en: "enabled P p0 s" using cons.hyps by simp
  have awake: "p0 \<notin> Sleep" using cons.hyps by simp
  have p0_lt: "p0 < n_procs P" using cons.hyps by simp
  have child_path: "dfs_path P (exec_op p0 (the (next_op P p0 s)) s)
      (sleep_after_choice P s Sleep p0) v"
    using cons.hyps by simp
  have len: "length v \<le> fuel" using cons.prems(2) by simp
  have p_le: "p \<le> n_procs P" using cons.prems(3) by simp
  have p_le_p0: "p \<le> p0" using cons.prems(4) by simp
  have child_mem: "v \<in> sleep_explore fuel P
        (exec_op p0 (the (next_op P p0 s)) s)
        (sleep_after_choice P s Sleep p0)"
  proof (cases v)
    case Nil
    have "terminal P (exec_op p0 (the (next_op P p0 s)) s)"
      using child_path Nil by (auto elim: dfs_path.cases)
    then show ?thesis using Nil by (simp add: sleep_explore_terminal)
  next
    case (Cons q v')
    have fuel_pos: "fuel \<noteq> 0" using len Cons by auto
    then obtain fuel' where fuel_eq: "fuel = Suc fuel'" by (cases fuel) auto
    have v_ne: "v \<noteq> []" using Cons by simp
    have len': "length v \<le> Suc fuel'" using len fuel_eq by simp
    have p0z: "0 \<le> n_procs P" by simp
    have hd0: "0 \<le> hd v" by simp
    have "v \<in> sleep_from fuel' P
          (exec_op p0 (the (next_op P p0 s)) s)
          (sleep_before P (exec_op p0 (the (next_op P p0 s)) s)
            (sleep_after_choice P s Sleep p0) 0)
          [0..<n_procs P]"
      by (rule cons.hyps(5)[OF v_ne len' p0z hd0])
    moreover have "sleep_before P (exec_op p0 (the (next_op P p0 s)) s)
        (sleep_after_choice P s Sleep p0) 0 =
        sleep_after_choice P s Sleep p0"
      by (auto simp: sleep_before_def)
    moreover have "\<not> terminal P (exec_op p0 (the (next_op P p0 s)) s)"
      using child_path Cons by (auto elim: dfs_path.cases simp: terminal_def)
    ultimately show ?thesis using fuel_eq by (simp add: proc_order_def)
  qed
  have at_p0: "p0 # v \<in> sleep_from fuel P s (sleep_before P s Sleep p0) [p0..<n_procs P]"
  proof -
    have range: "[p0..<n_procs P] = p0 # [Suc p0..<n_procs P]"
      using p0_lt by (simp add: upt_rec)
    have awake_acc: "p0 \<notin> sleep_before P s Sleep p0"
      using awake sleep_before_self by simp
    have take: "sleep_from fuel P s (sleep_before P s Sleep p0) (p0 # [Suc p0..<n_procs P]) =
        (#) p0 ` sleep_explore fuel P
              (exec_op p0 (the (next_op P p0 s)) s)
              (sleep_after_choice P s Sleep p0)
        \<union> sleep_from fuel P s (insert p0 (sleep_before P s Sleep p0)) [Suc p0..<n_procs P]"
      using sleep_from_take[OF en awake_acc] by (simp add: sleep_after_choice_def)
    have "p0 # v \<in> (#) p0 ` sleep_explore fuel P
          (exec_op p0 (the (next_op P p0 s)) s)
          (sleep_after_choice P s Sleep p0)"
      using child_mem by simp
    then show ?thesis using take range by simp
  qed
  have from0: "p0 # v \<in> sleep_from fuel P s Sleep [0..<n_procs P]"
  proof -
    have "p0 \<le> n_procs P" using p0_lt by simp
    then have "sleep_from fuel P s (sleep_before P s Sleep p0) [p0..<n_procs P]
        \<subseteq> sleep_from fuel P s Sleep [0..<n_procs P]"
      by (rule sleep_from_tail_subset)
    then show ?thesis using at_p0 by blast
  qed
  have "p \<le> hd (p0 # v)" using p_le_p0 by simp
  then show ?case
    by (rule sleep_from_head_ge[OF p_le from0])
qed


text \<open>
  Всякий путь поиска, длина которого укладывается в топливо,
  принадлежит множеству \<open>sleep_explore\<close>. Вместе с
  \<open>sleep_explore_dfs_path\<close> это даёт взаимное соответствие поиска и
  путей при достаточном топливе.
\<close>

lemma dfs_path_explore:
  assumes path: "dfs_path P s Sleep w" and fuel: "length w \<le> fuel"
  shows "w \<in> sleep_explore fuel P s Sleep"
proof (cases w)
  case Nil
  then have "terminal P s" using path by (auto elim: dfs_path.cases)
  then show ?thesis using Nil by (simp add: sleep_explore_terminal)
next
  case (Cons p v)
  have "fuel \<noteq> 0" using fuel Cons by auto
  then obtain fuel' where fuel_eq: "fuel = Suc fuel'" by (cases fuel) auto
  have "\<not> terminal P s" using path Cons by (auto elim: dfs_path.cases simp: terminal_def)
  have nonempty: "w \<noteq> []" using Cons by simp
  have len: "length w \<le> Suc fuel'" using fuel fuel_eq by simp
  have p0: "0 \<le> n_procs P" by simp
  have hd0: "0 \<le> hd w" by simp
  have "w \<in> sleep_from fuel' P s (sleep_before P s Sleep 0) [0..<n_procs P]"
    by (rule dfs_path_in_from[OF path nonempty len p0 hd0])
  moreover have "sleep_before P s Sleep 0 = Sleep" by (auto simp: sleep_before_def)
  ultimately show ?thesis
    using fuel_eq \<open>\<not> terminal P s\<close> by (simp add: proc_order_def)
qed


text \<open>
  Эквивалентность сохраняет максимальность: если \<open>u\<close> максимален и
  эквивалентен \<open>v\<close>, то \<open>v\<close> тоже максимален. Лемма нужна, потому что
  смежный обмен сохраняет исход запуска и терминальность конца.
\<close>

lemma trace_equiv_maximal:
  assumes max: "maximal_run P s u" and eqv: "trace_equiv P s u v"
  shows "maximal_run P s v"
proof -
  obtain sf where run: "run P s u = Some sf" and fin: "terminal P sf"
    using max by (auto simp: maximal_run_def)
  have "run P s v = Some sf" by (rule trace_equiv_same_outcome[OF eqv run])
  then show ?thesis using fin by (simp add: maximal_run_def)
qed


text \<open>
  Если \<open>a < b\<close>, то последовательность с общим префиксом и головой \<open>a\<close>
  предшествует последовательности с головой \<open>b\<close>. Лемма нужна, чтобы
  явно строить меньший представитель после перестановки.
\<close>

lemma dfs_before_append_same:
  assumes "a < b"
  shows "dfs_before (xs @ a # ys) (xs @ b # zs)"
  using assms by (auto simp: dfs_before_def)


section \<open>Независимые отрезки и происхождение сна\<close>

text \<open>
  Индуктивный предикат \<open>indep_seg P s p a u\<close> означает, что
  последовательность \<open>u\<close> состоит из шагов процессов, отличных от \<open>p\<close>,
  каждый из которых разрешён и независим от операции \<open>a\<close> процесса
  \<open>p\<close>. Такой отрезок можно переставить с шагом \<open>p\<close>. Предикат нужен,
  чтобы описать участок запуска, на котором процесс \<open>p\<close> остаётся
  спящим, потому что его операция независима от выполненных шагов.
\<close>

inductive indep_seg :: "program \<Rightarrow> state \<Rightarrow> pid \<Rightarrow> op \<Rightarrow> pid list \<Rightarrow> bool" where
  nil: "indep_seg P s p a []"
| cons: "\<lbrakk> q \<noteq> p; next_op P q s = Some b; independent_ops b a; enabled P q s;
           indep_seg P (exec_op q b s) p a u \<rbrakk>
         \<Longrightarrow> indep_seg P s p a (q # u)"


text \<open>
  Независимый отрезок является успешным запуском. Лемма нужна, потому
  что каждый шаг отрезка разрешён.
\<close>

lemma indep_seg_run:
  assumes "indep_seg P s p a u"
  shows "run P s u \<noteq> None"
  using assms
proof (induct rule: indep_seg.induct)
  case nil
  then show ?case by simp
next
  case (cons q p P s b a u)
  have "step P q s = Some (exec_op q b s)"
    using cons.hyps by (simp add: step_def enabled_def)
  then show ?case using cons.hyps by simp
qed


text \<open>
  После независимого отрезка процесс \<open>p\<close> остаётся разрешённым и
  сохраняет ту же следующую операцию \<open>a\<close>. Лемма нужна, чтобы шаг \<open>p\<close>
  можно было выполнить и после отрезка, и до него.
\<close>

lemma indep_seg_preserve:
  assumes seg: "indep_seg P s p a u"
    and run: "run P s u = Some s'"
    and en: "enabled P p s"
    and np: "next_op P p s = Some a"
  shows "enabled P p s' \<and> next_op P p s' = Some a"
  using seg run en np
proof (induct arbitrary: s' rule: indep_seg.induct)
  case nil
  then show ?case by simp
next
  case (cons q p P s b a u)
  have qp: "q \<noteq> p" using cons.hyps by simp
  have pq: "p \<noteq> q" using qp by simp
  have npq: "next_op P q s = Some b" using cons.hyps by simp
  have ind: "independent_ops b a" using cons.hyps by simp
  have s1: "run P s (q # u) = Some s'" using cons.prems by simp
  have step: "step P q s = Some (exec_op q b s)"
    using cons.hyps by (simp add: step_def enabled_def)
  have run_tail: "run P (exec_op q b s) u = Some s'"
    using s1 step by simp
  have en1: "enabled P p (exec_op q b s)"
    by (rule enabled_frame[OF pq ind npq cons.prems(3) cons.prems(2)])
  have np1: "next_op P p (exec_op q b s) = Some a"
    using pq cons.prems(3) by (simp add: next_op_frame)
  show ?case
    by (rule cons.hyps(6)[OF run_tail en1 np1])
qed


text \<open>
  Независимый отрезок коммутирует с последующим шагом процесса \<open>p\<close>:
  запуски \<open>u @ p # v\<close> и \<open>p # u @ v\<close> эквивалентны. Лемма нужна, чтобы
  переставить спящий процесс вперёд и получить меньший представитель
  класса.
\<close>

lemma indep_seg_commute:
  assumes seg: "indep_seg P s p a u"
    and en: "enabled P p s"
    and np: "next_op P p s = Some a"
    and run_u: "run P s u = Some su"
    and run_tail: "run P su (p # v) = Some sf"
  shows "trace_equiv P s (u @ p # v) (p # u @ v)"
proof -
  have gen: "\<forall>s su. indep_seg P s p a u \<longrightarrow> enabled P p s \<longrightarrow>
      next_op P p s = Some a \<longrightarrow> run P s u = Some su \<longrightarrow>
      run P su (p # v) = Some sf \<longrightarrow>
      trace_equiv P s (u @ p # v) (p # u @ v)"
  proof (induct u)
    case Nil
    show ?case by (auto simp: trace_equiv_refl)
  next
    case (Cons q u)
    show ?case
    proof (intro allI impI)
      fix s su
      assume seg: "indep_seg P s p a (q # u)"
        and en: "enabled P p s"
        and np: "next_op P p s = Some a"
        and run_u: "run P s (q # u) = Some su"
        and run_tail: "run P su (p # v) = Some sf"
      obtain b where qp: "q \<noteq> p" and npq: "next_op P q s = Some b"
        and indb: "independent_ops b a" and enq: "enabled P q s"
        and seg_tail: "indep_seg P (exec_op q b s) p a u"
        using seg by (auto elim: indep_seg.cases)
      have step_q: "step P q s = Some (exec_op q b s)"
        using npq enq by (simp add: step_def enabled_def)
      have run_tail_u: "run P (exec_op q b s) u = Some su"
        using run_u step_q by simp
      have pq: "p \<noteq> q" using qp by simp
      have en_after: "enabled P p (exec_op q b s)"
        by (rule enabled_frame[OF pq indb npq np en])
      have np_after: "next_op P p (exec_op q b s) = Some a"
        using pq np by (simp add: next_op_frame)
      have ih: "trace_equiv P (exec_op q b s) (u @ p # v) (p # u @ v)"
        using Cons.hyps seg_tail en_after np_after run_tail_u run_tail by blast
      have left: "trace_equiv P s (q # u @ p # v) (q # p # u @ v)"
        by (rule trace_equiv_cons[OF step_q ih])
      have ind: "independent_steps q b p a"
        using qp indb by (simp add: independent_steps_def)
      have swap: "adjacent_swap P s (q # p # u @ v) (p # q # u @ v)"
      proof -
        have raw: "adjacent_swap P s ([] @ [q, p] @ (u @ v)) ([] @ [p, q] @ (u @ v))"
        proof (rule adjacent_swap.swap)
          show "run P s [] = Some s" by simp
          show "next_op P q s = Some b" by (rule npq)
          show "next_op P p s = Some a" by (rule np)
          show "independent_steps q b p a" by (rule ind)
          show "enabled P q s" by (rule enq)
          show "enabled P p s" by (rule en)
        qed
        have eq1: "[] @ [q, p] @ (u @ v) = q # p # u @ v" by simp
        have eq2: "[] @ [p, q] @ (u @ v) = p # q # u @ v" by simp
        show ?thesis using raw unfolding eq1 eq2 .
      qed
      have mid: "trace_equiv P s (q # p # u @ v) (p # q # u @ v)"
        unfolding trace_equiv_def
        by (rule r_into_rtranclp[where r = "adjacent_swap P s", OF swap])
      have "trace_equiv P s (q # u @ p # v) (p # q # u @ v)"
        by (rule trace_equiv_trans[OF left mid])
      then show "trace_equiv P s ((q # u) @ p # v) (p # (q # u) @ v)" by simp
    qed
  qed
  show ?thesis using gen seg en np run_u run_tail by blast
qed


text \<open>
  Если процесс \<open>p\<close> остался во сне после шага другого процесса \<open>q\<close> и
  разрешён после этого шага, то он был разрешён и до шага. Лемма нужна,
  чтобы поднимать разрешённость спящего процесса назад по независимому
  отрезку. Для операций с памятью и локальных операций разрешённость
  не зависит от чужого шага; для мьютекса независимость гарантирует, что
  чужой шаг не менял владельца.
\<close>

lemma sleep_update_enabled_back:
  assumes sleep: "p \<in> sleep_update P s a Sleep"
    and en_after: "enabled P p (exec_op q a s)"
    and qp: "q \<noteq> p"
    and npq: "next_op P q s = Some a"
  shows "enabled P p s"
proof -
  obtain b where np: "next_op P p (exec_op q a s) = Some b"
    and enop: "enabled_op P p b (exec_op q a s)"
    using en_after by (auto simp: enabled_def split: option.splits)
  have pq: "p \<noteq> q" using qp by simp
  have np0: "next_op P p s = Some b"
    using np pq by (simp add: next_op_frame)
  have ind: "independent_ops b a"
    by (rule sleep_update_independent[OF sleep np0])
  have "enabled_op P p b s"
  proof (cases b)
    case (Lock m)
    have en_lock: "enabled_op P p (Lock m) (exec_op q a s)"
      using enop Lock by simp
    have wf: "op_wf P (Lock m)" using en_lock by simp
    have "owner_of (exec_op q a s) m = None" using en_lock by simp
    have ind_ab: "independent_ops a b" by (rule independent_ops_sym[OF ind])
    have "resource_of b = RMutex m" using Lock by simp
    then have "resource_of a \<noteq> RMutex m"
      by (rule independent_mutex_untouched[OF ind_ab])
    then have "owner_of s m = None"
      using \<open>owner_of (exec_op q a s) m = None\<close> by (simp add: exec_frame_owner)
    then show ?thesis using Lock wf by simp
  next
    case (Unlock m)
    have en_unl: "enabled_op P p (Unlock m) (exec_op q a s)"
      using enop Unlock by simp
    have wf: "op_wf P (Unlock m)" using en_unl by simp
    have "owner_of (exec_op q a s) m = Some p" using en_unl by simp
    have ind_ab: "independent_ops a b" by (rule independent_ops_sym[OF ind])
    have "resource_of b = RMutex m" using Unlock by simp
    then have "resource_of a \<noteq> RMutex m"
      by (rule independent_mutex_untouched[OF ind_ab])
    then have "owner_of s m = Some p"
      using \<open>owner_of (exec_op q a s) m = Some p\<close> by (simp add: exec_frame_owner)
    then show ?thesis using Unlock wf by simp
  next
    case (Read x r)
    then show ?thesis using enop by simp
  next
    case (WriteConst x v)
    then show ?thesis using enop by simp
  next
    case (WriteRegAdd x r d)
    then show ?thesis using enop by simp
  next
    case (Cas x e n r)
    then show ?thesis using enop by simp
  next
    case (JumpIfZero r t)
    then show ?thesis using enop by simp
  next
    case Fence
    then show ?thesis using enop by simp
  qed
  then show ?thesis using np0 by (simp add: enabled_def)
qed


text \<open>
  Если в конце префикса пути процесс \<open>p\<close> спит и разрешён, то либо он
  спал уже в начале и весь префикс является независимым отрезком для
  его операции, либо в префиксе есть более поздний процесс \<open>r > p\<close>,
  после выбора которого \<open>p\<close> был разрешён, независим от шага \<open>r\<close> и
  далее шёл независимый отрезок. Лемма объясняет происхождение сна и
  нужна, чтобы из сна первого представителя получить противоречие с
  минимальностью.
\<close>

lemma dfs_prefix_sleep_origin:
  assumes path: "dfs_prefix P s Sleep u"
    and runu: "run P s u = Some s'"
    and insleep: "p \<in> dfs_sleep_along P s Sleep u"
    and en: "enabled P p s'"
  shows "(p \<in> Sleep \<and> enabled P p s \<and>
            indep_seg P s p (the (next_op P p s)) u) \<or>
         (\<exists>u1 r u2 s1.
            u = u1 @ r # u2 \<and>
            run P s u1 = Some s1 \<and>
            p < r \<and>
            enabled P p s1 \<and>
            independent_ops (the (next_op P p s1)) (the (next_op P r s1)) \<and>
            indep_seg P (exec_op r (the (next_op P r s1)) s1) p
              (the (next_op P p s1)) u2)"
  using path runu insleep en
proof (induct arbitrary: s' rule: dfs_prefix.induct)
  case (nil P s Sleep)
  have "s' = s" using nil.prems by simp
  then have en0: "enabled P p s" using nil.prems by simp
  have "p \<in> Sleep" using nil.prems by simp
  then show ?case using en0 by (auto intro: indep_seg.nil)
next
  case (cons P q s Sleep v)
  have enq: "enabled P q s" using cons.hyps by simp
  have npq: "next_op P q s = Some (the (next_op P q s))"
    using enabled_next_the[OF enq] by simp
  have step: "step P q s = Some (exec_op q (the (next_op P q s)) s)"
    using enabled_next_the[OF enq] by simp
  have run_tail: "run P (exec_op q (the (next_op P q s)) s) v = Some s'"
    using cons.prems(1) step by simp
  have child_sleep: "p \<in> dfs_sleep_along P
      (exec_op q (the (next_op P q s)) s)
      (sleep_after_choice P s Sleep q) v"
    using cons.prems(2) by simp
  have ih: "(p \<in> sleep_after_choice P s Sleep q \<and>
              enabled P p (exec_op q (the (next_op P q s)) s) \<and>
              indep_seg P (exec_op q (the (next_op P q s)) s) p
                (the (next_op P p (exec_op q (the (next_op P q s)) s))) v) \<or>
            (\<exists>u1 r u2 s1.
              v = u1 @ r # u2 \<and>
              run P (exec_op q (the (next_op P q s)) s) u1 = Some s1 \<and>
              p < r \<and>
              enabled P p s1 \<and>
              independent_ops (the (next_op P p s1)) (the (next_op P r s1)) \<and>
              indep_seg P (exec_op r (the (next_op P r s1)) s1) p
                (the (next_op P p s1)) u2)"
    by (rule cons.hyps(5)[OF run_tail child_sleep cons.prems(3)])
  show ?case
  proof (cases "p \<in> sleep_after_choice P s Sleep q \<and>
              enabled P p (exec_op q (the (next_op P q s)) s) \<and>
              indep_seg P (exec_op q (the (next_op P q s)) s) p
                (the (next_op P p (exec_op q (the (next_op P q s)) s))) v")
    case False
    then obtain u1 r u2 s1 where
      v: "v = u1 @ r # u2" and
      run1: "run P (exec_op q (the (next_op P q s)) s) u1 = Some s1" and
      pr: "p < r" and
      en1: "enabled P p s1" and
      indr: "independent_ops (the (next_op P p s1)) (the (next_op P r s1))" and
      seg: "indep_seg P (exec_op r (the (next_op P r s1)) s1) p
              (the (next_op P p s1)) u2"
      using ih by blast
    have "q # v = (q # u1) @ r # u2" using v by simp
    moreover have "run P s (q # u1) = Some s1"
      using step run1 by simp
    ultimately show ?thesis using pr en1 indr seg by blast
  next
    case True
    then have in_child: "p \<in> sleep_after_choice P s Sleep q"
      and en1: "enabled P p (exec_op q (the (next_op P q s)) s)"
      and seg_tail: "indep_seg P (exec_op q (the (next_op P q s)) s) p
            (the (next_op P p (exec_op q (the (next_op P q s)) s))) v"
      by simp_all
    have in_upd: "p \<in> sleep_update P s (the (next_op P q s)) (sleep_before P s Sleep q)"
      using in_child by (simp add: sleep_after_choice_def)
    have qp: "q \<noteq> p"
    proof
      assume "q = p"
      then have "p \<notin> sleep_before P s Sleep q"
        using cons.hyps sleep_before_self by simp
      then have "p \<notin> sleep_update P s (the (next_op P q s)) (sleep_before P s Sleep q)"
        by (simp add: sleep_update_def)
      then show False using in_upd by simp
    qed
    have en0: "enabled P p s"
      by (rule sleep_update_enabled_back[OF in_upd en1 qp npq])
    have np0: "next_op P p s = Some (the (next_op P p s))"
      using enabled_next_the[OF en0] by simp
    have np1: "next_op P p (exec_op q (the (next_op P q s)) s) =
        Some (the (next_op P p s))"
      using qp np0 by (simp add: next_op_frame)
    have the_eq: "the (next_op P p (exec_op q (the (next_op P q s)) s)) =
        the (next_op P p s)"
      using np1 by simp
    have seg_tail': "indep_seg P (exec_op q (the (next_op P q s)) s) p
          (the (next_op P p s)) v"
      using seg_tail the_eq by simp
    have in_before: "p \<in> sleep_before P s Sleep q"
      using in_upd sleep_update_subset by blast
    show ?thesis
    proof (cases "p \<in> Sleep")
      case True
      have ind: "independent_ops (the (next_op P p s)) (the (next_op P q s))"
        by (rule sleep_update_independent[OF in_upd np0])
      have seg: "indep_seg P s p (the (next_op P p s)) (q # v)"
      proof (rule indep_seg.cons)
        show "q \<noteq> p" by (rule qp)
        show "next_op P q s = Some (the (next_op P q s))" by (rule npq)
        show "independent_ops (the (next_op P q s)) (the (next_op P p s))"
          using ind by (rule independent_ops_sym)
        show "enabled P q s" by (rule enq)
        show "indep_seg P (exec_op q (the (next_op P q s)) s) p
            (the (next_op P p s)) v"
          by (rule seg_tail')
      qed
      show ?thesis using True en0 seg by blast
    next
      case False
      have "p < q \<and> enabled P p s"
        using in_before False by (auto simp: sleep_before_def)
      then have plt: "p < q" by simp
      have indq: "independent_ops (the (next_op P p s)) (the (next_op P q s))"
        by (rule sleep_update_independent[OF in_upd np0])
      have "q # v = [] @ q # v" by simp
      moreover have "run P s [] = Some s" by simp
      ultimately show ?thesis using plt en0 indq seg_tail' by blast
    qed
  qed
qed


text \<open>
  Полный путь поиска является успешным запуском. Лемма нужна, чтобы
  путь можно было рассматривать как исполнение программы.
\<close>

lemma dfs_path_run:
  assumes "dfs_path P s Sleep w"
  shows "run P s w \<noteq> None"
  using assms
proof (induct rule: dfs_path.induct)
  case (nil P s Sleep)
  then show ?case by simp
next
  case (cons P p s Sleep v)
  have en: "enabled P p s" using cons.hyps by simp
  have step: "step P p s = Some (exec_op p (the (next_op P p s)) s)"
    using enabled_next_the[OF en] by simp
  then show ?case using cons.hyps by simp
qed


text \<open>
  Если конкатенация максимальна и префикс успешен, то хвост максимален
  в достигнутом состоянии. Лемма нужна при разборе максимального запуска
  вдоль префикса пути.
\<close>

lemma maximal_run_append_left:
  assumes "maximal_run P s (u @ v)"
    and "run P s u = Some s'"
  shows "maximal_run P s' v"
  using assms by (auto simp: maximal_run_def run_append)


text \<open>
  То же происхождение сна, что в \<open>dfs_prefix_sleep_origin\<close>, но для
  полного пути. Лемма получается переходом от пути к префиксу.
\<close>

lemma dfs_path_sleep_origin:
  assumes path: "dfs_path P s Sleep u"
    and runu: "run P s u = Some s'"
    and insleep: "p \<in> dfs_sleep_along P s Sleep u"
    and en: "enabled P p s'"
  shows "(p \<in> Sleep \<and> enabled P p s \<and>
            indep_seg P s p (the (next_op P p s)) u) \<or>
         (\<exists>u1 r u2 s1.
            u = u1 @ r # u2 \<and>
            run P s u1 = Some s1 \<and>
            p < r \<and>
            enabled P p s1 \<and>
            independent_ops (the (next_op P p s1)) (the (next_op P r s1)) \<and>
            indep_seg P (exec_op r (the (next_op P r s1)) s1) p
              (the (next_op P p s1)) u2)"
  by (rule dfs_prefix_sleep_origin[OF dfs_path_prefix[OF path] runu insleep en])


section \<open>Первый представитель остаётся бодрствующим\<close>

text \<open>
  Если \<open>u @ p # rest\<close> — первый представитель класса, \<open>u\<close> — префикс
  пути из пустого сна и префикс успешно исполняется, то процесс \<open>p\<close> не
  спит после \<open>u\<close>. Иначе происхождение сна дало бы процесс с большим
  номером \<open>r > p\<close> и независимый отрезок; перестановка шага \<open>p\<close> вперёд дала бы
  эквивалентный максимальный запуск, предшествующий исходному в порядке
  \<open>dfs_before\<close>, что противоречит минимальности. Лемма — ключевой шаг
  покрытия: первый представитель никогда не отсекается сном.
\<close>

lemma dfs_first_awake:
  assumes first: "dfs_first P s0 (u @ p # rest)"
    and path: "dfs_prefix P s0 {} u"
    and runu: "run P s0 u = Some s"
  shows "p \<notin> dfs_sleep_along P s0 {} u"
proof
  assume sleep: "p \<in> dfs_sleep_along P s0 {} u"
  have max: "maximal_run P s0 (u @ p # rest)"
    using first by (simp add: dfs_first_def)
  have max_tail: "maximal_run P s (p # rest)"
    by (rule maximal_run_append_left[OF max runu])
  have en: "enabled P p s" using maximal_run_step[OF max_tail] by simp
  have origin: "(p \<in> {} \<and> enabled P p s0 \<and>
        indep_seg P s0 p (the (next_op P p s0)) u) \<or>
      (\<exists>u1 r u2 s1.
        u = u1 @ r # u2 \<and>
        run P s0 u1 = Some s1 \<and>
        p < r \<and>
        enabled P p s1 \<and>
        independent_ops (the (next_op P p s1)) (the (next_op P r s1)) \<and>
        indep_seg P (exec_op r (the (next_op P r s1)) s1) p
          (the (next_op P p s1)) u2)"
    by (rule dfs_prefix_sleep_origin[OF path runu sleep en])
  have not_init: "p \<notin> {}" by simp
  obtain u1 r u2 s1 where
    udec: "u = u1 @ r # u2" and
    run1: "run P s0 u1 = Some s1" and
    plt: "p < r" and
    en1: "enabled P p s1" and
    indpr: "independent_ops (the (next_op P p s1)) (the (next_op P r s1))" and
    seg: "indep_seg P (exec_op r (the (next_op P r s1)) s1) p
            (the (next_op P p s1)) u2"
    using origin not_init by blast
  have pr: "p \<noteq> r" using plt by simp
  have rp: "r \<noteq> p" using pr by simp
  have max1: "maximal_run P s1 (r # u2 @ p # rest)"
  proof -
    have "run P s0 (u1 @ (r # u2 @ p # rest)) = Some sf0"
      if "run P s0 (u @ p # rest) = Some sf0" for sf0
      using udec that by simp
    obtain sf0 where "run P s0 (u @ p # rest) = Some sf0" and "terminal P sf0"
      using max by (auto simp: maximal_run_def)
    then have "run P s1 (r # u2 @ p # rest) = Some sf0"
      using run1 udec by (simp add: run_append)
    then show ?thesis using \<open>terminal P sf0\<close> by (simp add: maximal_run_def)
  qed
  have enr: "enabled P r s1" using maximal_run_step[OF max1] by simp
  have npr: "next_op P r s1 = Some (the (next_op P r s1))"
    using enabled_next_the[OF enr] by simp
  have np1: "next_op P p s1 = Some (the (next_op P p s1))"
    using enabled_next_the[OF en1] by simp
  have indrp: "independent_ops (the (next_op P r s1)) (the (next_op P p s1))"
    by (rule independent_ops_sym[OF indpr])
  have step_r: "step P r s1 = Some (exec_op r (the (next_op P r s1)) s1)"
    using enabled_next_the[OF enr] by simp
  have run_u2: "run P (exec_op r (the (next_op P r s1)) s1) u2 = Some s"
  proof -
    have "run P s0 (u1 @ r # u2) = Some s" using runu udec by simp
    then have "run P s1 (r # u2) = Some s" using run1 by (simp add: run_append)
    then show ?thesis using step_r by simp
  qed
  obtain sf where run_end: "run P s (p # rest) = Some sf"
    using max_tail by (auto simp: maximal_run_def)
  have en_after_r: "enabled P p (exec_op r (the (next_op P r s1)) s1)"
    by (rule enabled_frame[OF pr indrp npr np1 en1])
  have np_after_r: "next_op P p (exec_op r (the (next_op P r s1)) s1) =
      Some (the (next_op P p s1))"
    using pr np1 by (simp add: next_op_frame)
  have commute: "trace_equiv P (exec_op r (the (next_op P r s1)) s1)
      (u2 @ p # rest) (p # u2 @ rest)"
    by (rule indep_seg_commute[OF seg en_after_r np_after_r run_u2 run_end])
  have after_r: "trace_equiv P s1 (r # u2 @ p # rest) (r # p # u2 @ rest)"
    by (rule trace_equiv_cons[OF step_r commute])
  have swap: "adjacent_swap P s1 (r # p # u2 @ rest) (p # r # u2 @ rest)"
  proof -
    have raw: "adjacent_swap P s1 ([] @ [r, p] @ (u2 @ rest))
        ([] @ [p, r] @ (u2 @ rest))"
    proof (rule adjacent_swap.swap)
      show "run P s1 [] = Some s1" by simp
      show "next_op P r s1 = Some (the (next_op P r s1))" by (rule npr)
      show "next_op P p s1 = Some (the (next_op P p s1))" by (rule np1)
      show "independent_steps r (the (next_op P r s1)) p (the (next_op P p s1))"
        using rp indrp by (simp add: independent_steps_def)
      show "enabled P r s1" by (rule enr)
      show "enabled P p s1" by (rule en1)
    qed
    have eq1: "[] @ [r, p] @ (u2 @ rest) = r # p # u2 @ rest" by simp
    have eq2: "[] @ [p, r] @ (u2 @ rest) = p # r # u2 @ rest" by simp
    show ?thesis using raw unfolding eq1 eq2 .
  qed
  have swapped: "trace_equiv P s1 (r # p # u2 @ rest) (p # r # u2 @ rest)"
    unfolding trace_equiv_def
    by (rule r_into_rtranclp[where r = "adjacent_swap P s1", OF swap])
  have from_s1: "trace_equiv P s1 (r # u2 @ p # rest) (p # r # u2 @ rest)"
    by (rule trace_equiv_trans[OF after_r swapped])
  have whole: "trace_equiv P s0 (u @ p # rest) (u1 @ p # r # u2 @ rest)"
  proof -
    have "trace_equiv P s0 (u1 @ (r # u2 @ p # rest)) (u1 @ (p # r # u2 @ rest))"
      by (rule trace_equiv_append_left[OF run1 from_s1])
    then show ?thesis using udec by simp
  qed
  have max_new: "maximal_run P s0 (u1 @ p # r # u2 @ rest)"
    by (rule trace_equiv_maximal[OF max whole])
  have smaller: "dfs_before (u1 @ p # r # u2 @ rest) (u @ p # rest)"
  proof -
    have "dfs_before (u1 @ p # (r # u2 @ rest)) (u1 @ r # (u2 @ p # rest))"
      by (rule dfs_before_append_same[OF plt])
    then show ?thesis using udec by simp
  qed
  have "trace_equiv P s0 (u @ p # rest) (u1 @ p # r # u2 @ rest)"
    by (rule whole)
  then have "\<not> dfs_before (u1 @ p # r # u2 @ rest) (u @ p # rest)"
    using first max_new by (auto simp: dfs_first_def)
  then show False using smaller by simp
qed


text \<open>
  Если \<open>w\<close> — первый представитель, \<open>w = u @ v\<close>, \<open>u\<close> — префикс пути
  из пустого сна и префикс успешен, то хвост \<open>v\<close> является путём поиска
  из достигнутого состояния с накопленным сном. Индукция идёт по хвосту:
  очередной процесс бодрствует по \<open>dfs_first_awake\<close>, поэтому путь
  наращивается. Лемма нужна, чтобы весь первый представитель был путём.
\<close>

lemma dfs_first_suffix_path:
  assumes first: "dfs_first P s w"
    and decomp: "w = u @ v"
    and pref: "dfs_prefix P s {} u"
    and runu: "run P s u = Some s0"
  shows "dfs_path P s0 (dfs_sleep_along P s {} u) v"
  using decomp pref runu
proof (induct v arbitrary: u s0)
  case Nil
  have max: "maximal_run P s w" using first by (simp add: dfs_first_def)
  have max0: "maximal_run P s0 []"
    by (rule maximal_run_append_left[OF _ Nil.prems(3)])
      (use max Nil.prems(1) in simp)
  have "terminal P s0" using max0 by (simp add: maximal_run_def)
  then show ?case by (rule dfs_path.nil)
next
  case (Cons p rest)
  have max: "maximal_run P s w" using first by (simp add: dfs_first_def)
  have max_tail: "maximal_run P s0 (p # rest)"
    by (rule maximal_run_append_left[OF _ Cons.prems(3)])
      (use max Cons.prems(1) in simp)
  have en: "enabled P p s0" using maximal_run_step[OF max_tail] by simp
  have awake: "p \<notin> dfs_sleep_along P s {} u"
    by (rule dfs_first_awake[OF _ Cons.prems(2) Cons.prems(3)])
      (use first Cons.prems(1) in simp)
  have bound: "p < n_procs P" by (rule enabled_imp_pid_bound[OF en])
  have step: "step P p s0 = Some (exec_op p (the (next_op P p s0)) s0)"
    using enabled_next_the[OF en] by simp
  have run': "run P s (u @ [p]) = Some (exec_op p (the (next_op P p s0)) s0)"
    using Cons.prems(3) step by (simp add: run_append)
  have pref': "dfs_prefix P s {} (u @ [p])"
    by (rule dfs_prefix_snoc[OF Cons.prems(2) Cons.prems(3) en awake bound])
  have w': "w = (u @ [p]) @ rest" using Cons.prems(1) by simp
  have child: "dfs_path P (exec_op p (the (next_op P p s0)) s0)
      (dfs_sleep_along P s {} (u @ [p])) rest"
    by (rule Cons.hyps[OF w' pref' run'])
  have sleep_child: "dfs_sleep_along P s {} (u @ [p]) =
      sleep_after_choice P s0 (dfs_sleep_along P s {} u) p"
  proof -
    have "dfs_sleep_along P s {} (u @ [p]) =
        dfs_sleep_along P s0 (dfs_sleep_along P s {} u) [p]"
      by (rule dfs_sleep_along_append[OF Cons.prems(3)])
    then show ?thesis by simp
  qed
  have child': "dfs_path P (exec_op p (the (next_op P p s0)) s0)
      (sleep_after_choice P s0 (dfs_sleep_along P s {} u) p) rest"
    using child sleep_child by simp
  show ?case
  proof (rule dfs_path.cons)
    show "enabled P p s0" by (rule en)
    show "p \<notin> dfs_sleep_along P s {} u" by (rule awake)
    show "p < n_procs P" by (rule bound)
    show "dfs_path P (exec_op p (the (next_op P p s0)) s0)
        (sleep_after_choice P s0 (dfs_sleep_along P s {} u) p) rest"
      by (rule child')
  qed
qed


text \<open>
  Первый представитель класса является путём поиска из пустого сна.
  Лемма следует из \<open>dfs_first_suffix_path\<close> при пустом префиксе и нужна,
  чтобы затем поместить этот представитель в результат \<open>sleep_explore\<close>.
\<close>

lemma dfs_first_is_path:
  assumes first: "dfs_first P s w"
  shows "dfs_path P s {} w"
proof -
  have pref0: "dfs_prefix P s {} []" by (rule dfs_prefix.nil)
  have run0: "run P s [] = Some s" by simp
  have decomp: "w = [] @ w" by simp
  have "dfs_path P s (dfs_sleep_along P s {} []) w"
    by (rule dfs_first_suffix_path[OF first decomp pref0 run0])
  then show ?thesis by simp
qed


section \<open>Теорема покрытия\<close>

text \<open>
  Для любого максимального запуска, длина которого укладывается в
  топливо, поиск со множествами сна из пустого начального сна находит
  эквивалентный запуск. Доказательство берёт первый представитель
  класса, показывает, что он является путём, и помещает его в
  \<open>sleep_explore\<close>. Теорема — главный результат файла: множества сна
  сохраняют покрытие классов Мазуркевича, в том числе для программ с
  переходами.
\<close>

theorem sleep_explore_covers:
  assumes max: "maximal_run P s w"
    and fuel: "length w \<le> fuel"
  shows "\<exists>w'. w' \<in> sleep_explore fuel P s {} \<and> trace_equiv P s w w'"
proof -
  obtain w' where first: "dfs_first P s w'" and eqv: "trace_equiv P s w w'"
    using dfs_first_exists[OF max] by blast
  have path: "dfs_path P s {} w'" by (rule dfs_first_is_path[OF first])
  have "length w' = length w" using trace_equiv_length[OF eqv] by simp
  then have len: "length w' \<le> fuel" using fuel by simp
  have mem: "w' \<in> sleep_explore fuel P s {}"
    by (rule dfs_path_explore[OF path len])
  show ?thesis
  proof (rule exI[where x = w'])
    show "w' \<in> sleep_explore fuel P s {} \<and> trace_equiv P s w w'"
      using mem eqv by simp
  qed
qed


text \<open>
  Для программы без переходов достаточно топлива, не меньшего числа
  оставшихся инструкций: поиск покрывает каждый максимальный запуск.
  Следствие заменяет ограничение на длину запуска оценкой
  \<open>jump_free_run_bounded\<close>.
\<close>

corollary sleep_explore_covers_jump_free:
  assumes jf: "jump_free P"
    and pc: "\<forall>q < n_procs P. pc_of s q \<le> length (code P q)"
    and fuel: "rem_steps P s \<le> fuel"
    and max: "maximal_run P s w"
  shows "\<exists>w'. w' \<in> sleep_explore fuel P s {} \<and> trace_equiv P s w w'"
proof -
  obtain sf where run: "run P s w = Some sf"
    using max by (auto simp: maximal_run_def)
  have "length w \<le> rem_steps P s"
    by (rule jump_free_run_bounded[OF jf run pc])
  then have "length w \<le> fuel" using fuel by simp
  then show ?thesis by (rule sleep_explore_covers[OF max])
qed

end
