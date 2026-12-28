theory Opdr_TsoCover
  imports Opdr_TsoSearch Opdr_Cover
begin

text \<open>
  Sleep-set search covers Mazurkiewicz traces of TSO programs, including
  programs with jumps. The explorer returns a depth-first path over
  process and flush actors, and the lexicographically first maximal
  linearization of each trace stays awake at every step, so that
  linearization is explored whenever its length fits in the fuel.
\<close>

text \<open>
  Файл доказывает, что поиск со sleep-множествами покрывает классы
  Мазуркевича программ TSO, включая программы с переходами. Сначала
  собираются вспомогательные факты об акторах, максимальных прогонах и
  конечности. Затем вводится лексикографический порядок обхода в
  глубину и выбирается первый максимальный представитель класса.
  Далее sleep-множество описывается вдоль пути поиска, а найденные
  трассы отождествляются с путями поиска. Ключевой шаг показывает, что
  первый представитель остаётся бодрствующим на каждом шаге: если бы
  очередной актор спал, его можно было бы переставить раньше и получить
  лексикографически меньшую эквивалентную трассу. Поэтому первый
  представитель является путём поиска и находится обходом, если его
  длина укладывается в топливо.
\<close>

section \<open>Вспомогательные факты об акторах и прогонах\<close>

text \<open>
  Если актор разрешён, номер его процесса меньше числа процессов
  программы. Для процессного актора это следует из существования
  следующей операции, для актора сброса — из условия разрешённости
  сброса. Лемма ограничивает акторы, которые поиск может встретить.
\<close>

lemma tso_enabled_imp_pid_bound:
  assumes "tso_enabled P actor s"
  shows "tso_actor_pid actor < n_procs P"
proof (cases actor)
  case (AProc p)
  obtain a where "tso_next_op P p s = Some a"
    using assms AProc by (auto simp: tso_enabled_def split: option.splits)
  then show ?thesis using AProc by (simp add: tso_next_op_some_iff)
next
  case (AFlush p)
  then show ?thesis using assms by (auto simp: flush_enabled_iff)
qed

text \<open>
  Актор допустимого ранга имеет номер процесса меньше числа
  процессов. Первые ранги соответствуют процессам, остальные —
  сбросам тех же процессов.
\<close>

lemma tso_actor_of_rank_pid:
  assumes "k < tso_n_actors P"
  shows "tso_actor_pid (tso_actor_of_rank P k) < n_procs P"
proof (cases "k < n_procs P")
  case True
  then show ?thesis by (simp add: tso_actor_of_rank_def)
next
  case False
  have "k - n_procs P < n_procs P"
    using assms False by (simp add: tso_n_actors_def)
  then show ?thesis using False by (simp add: tso_actor_of_rank_def)
qed

text \<open>
  На акторах с допустимыми номерами процессов ранг инъективен:
  совпадение рангов влечёт совпадение акторов. Лемма нужна, чтобы
  отличать акторы по позиции в порядке обхода.
\<close>

lemma tso_rank_inj:
  assumes "tso_actor_pid A < n_procs P"
    and "tso_actor_pid B < n_procs P"
    and "tso_actor_rank P A = tso_actor_rank P B"
  shows "A = B"
  using assms
  by (cases A; cases B) (auto simp: tso_n_actors_def)

text \<open>
  Актор входит в порядок обхода тогда и только тогда, когда номер
  его процесса меньше числа процессов. Лемма характеризует множество
  акторов, которые поиск рассматривает.
\<close>

lemma tso_actor_order_set:
  "actor \<in> set (tso_actor_order P) \<longleftrightarrow> tso_actor_pid actor < n_procs P"
  by (cases actor) (auto simp: tso_actor_order_def)

text \<open>
  Если последовательность \<open>actor # w\<close> является максимальным
  прогоном, то актор разрешён, а хвост является максимальным прогоном
  из состояния после шага. Лемма раскладывает максимальное исполнение
  на первый шаг и продолжение.
\<close>

lemma tso_maximal_run_step:
  assumes "tso_maximal_run P s (actor # w)"
  shows "tso_enabled P actor s \<and> tso_maximal_run P (tso_exec P actor s) w"
proof -
  obtain sf where run: "tso_run P s (actor # w) = Some sf" and fin: "tso_terminal P sf"
    using assms by (auto simp: tso_maximal_run_def)
  obtain s1 where step: "tso_step P actor s = Some s1" and rest: "tso_run P s1 w = Some sf"
    using run by (auto split: option.splits)
  have en: "tso_enabled P actor s" using step by (simp add: tso_enabled_iff_step)
  have s1_eq: "s1 = tso_exec P actor s" by (rule tso_step_exec_eq[OF step])
  show ?thesis using en rest fin s1_eq by (auto simp: tso_maximal_run_def)
qed

text \<open>
  В терминальном состоянии максимальным прогоном является только
  пустая последовательность. Непустой прогон требовал бы разрешённого
  актора, что противоречит терминальности.
\<close>

lemma tso_terminal_maximal_nil:
  assumes "tso_terminal P s"
  shows "tso_maximal_run P s w \<longleftrightarrow> w = []"
proof
  assume "tso_maximal_run P s w"
  then obtain sf where run: "tso_run P s w = Some sf" and "tso_terminal P sf"
    by (auto simp: tso_maximal_run_def)
  show "w = []"
  proof (cases w)
    case Nil
    then show ?thesis by simp
  next
    case (Cons actor ps)
    obtain s1 where "tso_step P actor s = Some s1"
      using run Cons by (auto split: option.splits)
    then have "tso_enabled P actor s" by (simp add: tso_enabled_iff_step)
    then have "\<not> tso_terminal P s" by (auto simp: tso_terminal_def)
    then show ?thesis using assms by simp
  qed
next
  assume "w = []"
  then show "tso_maximal_run P s w" using assms by (simp add: tso_maximal_run_def)
qed

text \<open>
  Множество списков акторов ограниченной длины, у которых номера
  процессов меньше \<open>k\<close>, конечно. Конечность нужна, чтобы выбирать
  минимальный представитель класса эквивалентности.
\<close>

lemma tso_finite_bounded_actor_lists:
  "finite {w :: tactor list. length w \<le> n \<and> (\<forall>actor \<in> set w. tso_actor_pid actor < k)}"
proof -
  let ?A = "{actor. tso_actor_pid actor < k}"
  have finA: "finite ?A"
  proof -
    have "?A = AProc ` {..<k} \<union> AFlush ` {..<k}"
    proof (rule set_eqI)
      fix actor
      show "actor \<in> ?A \<longleftrightarrow> actor \<in> AProc ` {..<k} \<union> AFlush ` {..<k}"
        by (cases actor) auto
    qed
    then show ?thesis by simp
  qed
  have "\<forall>w :: tactor list. length w \<le> n \<and> (\<forall>actor \<in> set w. tso_actor_pid actor < k) \<longrightarrow>
      w \<in> (\<Union>m\<le>n. {xs. set xs \<subseteq> ?A \<and> length xs = m})"
    by auto
  moreover have "finite (\<Union>m\<le>n. {xs :: tactor list. set xs \<subseteq> ?A \<and> length xs = m})"
    by (intro finite_UN_I finite_atMost finite_lists_length_eq[OF finA])
  show ?thesis
  proof (rule finite_subset)
    show "{w :: tactor list. length w \<le> n \<and> (\<forall>actor \<in> set w. tso_actor_pid actor < k)} \<subseteq>
        (\<Union>m\<le>n. {xs. set xs \<subseteq> ?A \<and> length xs = m})"
      by auto
    show "finite (\<Union>m\<le>n. {xs :: tactor list. set xs \<subseteq> ?A \<and> length xs = m})"
      by (intro finite_UN_I finite_atMost finite_lists_length_eq[OF finA])
  qed
qed

text \<open>
  В программе без переходов множество максимальных прогонов из
  состояния с корректными счётчиками конечно: длина ограничена мерой,
  а акторы имеют допустимые номера процессов. Для покрытия с
  произвольными переходами эта лемма не используется напрямую:
  покрытие опирается на конечность класса эквивалентных максимальных
  прогонов. Здесь конечность показана для программ без переходов.
\<close>

lemma tso_jump_free_maximal_finite:
  assumes jf: "jump_free P"
    and pc: "\<forall>q < n_procs P. tpc_of s q \<le> length (code P q)"
  shows "finite {w. tso_maximal_run P s w}"
proof (rule finite_subset[OF _ tso_finite_bounded_actor_lists
    [where n = "tso_measure P s" and k = "n_procs P"]])
  show "{w. tso_maximal_run P s w} \<subseteq>
      {w. length w \<le> tso_measure P s \<and> (\<forall>actor \<in> set w. tso_actor_pid actor < n_procs P)}"
  proof
    fix w assume "w \<in> {w. tso_maximal_run P s w}"
    then obtain sf where run: "tso_run P s w = Some sf"
      by (auto simp: tso_maximal_run_def)
    have "length w \<le> tso_measure P s"
      by (rule tso_jump_free_run_bounded[OF jf run pc])
    moreover have "\<forall>actor \<in> set w. tso_actor_pid actor < n_procs P"
      by (rule tso_run_actor_bound[OF run])
    ultimately show "w \<in> {w. length w \<le> tso_measure P s \<and>
        (\<forall>actor \<in> set w. tso_actor_pid actor < n_procs P)}"
      by simp
  qed
qed

section \<open>Лексикографический порядок обхода\<close>

text \<open>
  Порядок обхода в глубину: последовательность \<open>u\<close> идёт раньше
  \<open>v\<close>, если у них общий префикс, а на первой различающейся позиции
  актор из \<open>u\<close> имеет меньший ранг. Порядок задаёт, какой
  представитель класса поиск встретит первым.
\<close>

definition tso_dfs_before :: "program \<Rightarrow> tactor list \<Rightarrow> tactor list \<Rightarrow> bool" where
  "tso_dfs_before P u v \<longleftrightarrow>
     (\<exists>xs a b ys zs. u = xs @ a # ys \<and> v = xs @ b # zs \<and>
        tso_actor_rank P a < tso_actor_rank P b)"

text \<open>
  Порядок \<open>tso_dfs_before\<close> иррефлексивен: последовательность не
  может идти раньше самой себя. На первой различающейся позиции ранги
  совпали бы.
\<close>

lemma tso_dfs_before_irrefl:
  "\<not> tso_dfs_before P w w"
proof
  assume "tso_dfs_before P w w"
  then obtain xs a b ys zs where "w = xs @ a # ys" and "w = xs @ b # zs"
    and "tso_actor_rank P a < tso_actor_rank P b"
    by (auto simp: tso_dfs_before_def)
  then have "a = b"
    by (metis append_eq_append_conv_if list.inject)
  then show False using \<open>tso_actor_rank P a < tso_actor_rank P b\<close> by simp
qed

text \<open>
  Порядок \<open>tso_dfs_before\<close> транзитивен. Разбор сравнивает длины
  общих префиксов двух соседних сравнений. Транзитивность нужна,
  чтобы минимум в конечном множестве был определён корректно.
\<close>

lemma tso_dfs_before_trans:
  assumes uv: "tso_dfs_before P u v" and vw: "tso_dfs_before P v w"
  shows "tso_dfs_before P u w"
proof -
  obtain xs a b ys zs where
    u: "u = xs @ a # ys" and v1: "v = xs @ b # zs"
    and ab: "tso_actor_rank P a < tso_actor_rank P b"
    using uv unfolding tso_dfs_before_def by blast
  obtain xs2 c d ys2 zs2 where
    v2: "v = xs2 @ c # ys2" and w: "w = xs2 @ d # zs2"
    and cd: "tso_actor_rank P c < tso_actor_rank P d"
    using vw unfolding tso_dfs_before_def by blast
  have veq: "xs @ b # zs = xs2 @ c # ys2" using v1 v2 by simp
  show ?thesis
  proof (cases "length xs" "length xs2" rule: linorder_cases)
    case less
    have xs2_eq: "xs2 = xs @ b # take (length xs2 - Suc (length xs)) zs"
      by (rule append_cons_eq_take[OF veq less])
    have "w = xs @ b # (take (length xs2 - Suc (length xs)) zs @ d # zs2)"
      using w xs2_eq by simp
    then show ?thesis using u ab unfolding tso_dfs_before_def by blast
  next
    case equal
    have "xs = xs2" and "b = c" using append_cons_eq_nth[OF veq equal] by simp_all
    have "tso_actor_rank P a < tso_actor_rank P d"
      using ab cd \<open>b = c\<close> by simp
    have "w = xs @ d # zs2" using w \<open>xs = xs2\<close> by simp
    then show ?thesis using u \<open>tso_actor_rank P a < tso_actor_rank P d\<close>
      unfolding tso_dfs_before_def by blast
  next
    case greater
    have xs_eq: "xs = xs2 @ c # take (length xs - Suc (length xs2)) ys2"
      by (rule append_cons_eq_take[OF veq[symmetric] greater])
    have "u = xs2 @ c # (take (length xs - Suc (length xs2)) ys2 @ a # ys)"
      using u xs_eq by simp
    then show ?thesis using w cd unfolding tso_dfs_before_def by blast
  qed
qed

text \<open>
  В непустом конечном множестве последовательностей существует
  элемент, раньше которого нет другого элемента множества. Это
  минимальный представитель относительно порядка обхода.
\<close>

lemma tso_dfs_minimal_exists:
  assumes fin: "finite A"
    and ne: "A \<noteq> {}"
  shows "\<exists>w \<in> A. \<forall>w' \<in> A. \<not> tso_dfs_before P w' w"
  using fin ne
proof (induct A rule: finite_ne_induct)
  case (singleton w)
  then show ?case using tso_dfs_before_irrefl by simp
next
  case (insert w A)
  obtain m where mA: "m \<in> A" and mmin: "\<forall>w' \<in> A. \<not> tso_dfs_before P w' m"
    using insert.hyps insert.prems by blast
  show ?case
  proof (cases "tso_dfs_before P w m")
    case True
    have "\<forall>w' \<in> insert w A. \<not> tso_dfs_before P w' w"
    proof
      fix w' assume "w' \<in> insert w A"
      show "\<not> tso_dfs_before P w' w"
      proof
        assume bef: "tso_dfs_before P w' w"
        show False
        proof (cases "w' = w")
          case True
          then show False using bef tso_dfs_before_irrefl by simp
        next
          case False
          then have "w' \<in> A" using \<open>w' \<in> insert w A\<close> by simp
          have "tso_dfs_before P w' m" by (rule tso_dfs_before_trans[OF bef True])
          then show False using mmin \<open>w' \<in> A\<close> by blast
        qed
      qed
    qed
    then show ?thesis by blast
  next
    case False
    have "\<forall>w' \<in> insert w A. \<not> tso_dfs_before P w' m"
    proof
      fix w' assume "w' \<in> insert w A"
      show "\<not> tso_dfs_before P w' m"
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

text \<open>
  Последовательность первая в своём классе, если она является
  максимальным прогоном и никакой эквивалентный максимальный прогон
  не идёт раньше неё в порядке обхода. Именно этот представитель
  поиск со sleep-множествами должен найти.
\<close>

definition tso_dfs_first :: "program \<Rightarrow> tso_state \<Rightarrow> tactor list \<Rightarrow> bool" where
  "tso_dfs_first P s w \<longleftrightarrow>
     tso_maximal_run P s w \<and>
     (\<forall>w'. tso_maximal_run P s w' \<and> tso_trace_equiv P s w w' \<longrightarrow> \<not> tso_dfs_before P w' w)"

text \<open>
  Эквивалентность трасс сохраняет максимальность: если одна
  последовательность максимальна и эквивалентна другой, вторая тоже
  максимальна. Эквивалентные трассы приводят в одно и то же конечное
  состояние.
\<close>

lemma tso_trace_equiv_maximal:
  assumes max: "tso_maximal_run P s u" and eqv: "tso_trace_equiv P s u v"
  shows "tso_maximal_run P s v"
proof -
  obtain sf where run: "tso_run P s u = Some sf" and fin: "tso_terminal P sf"
    using max by (auto simp: tso_maximal_run_def)
  have "tso_run P s v = Some sf" by (rule tso_trace_equiv_same_outcome[OF eqv run])
  then show ?thesis using fin by (simp add: tso_maximal_run_def)
qed

text \<open>
  Класс максимальных прогонов, эквивалентных данному максимальному
  прогону, конечен: все представители имеют ту же длину и допустимые
  номера процессов. Конечность позволяет выбрать первый
  представитель.
\<close>

lemma tso_maximal_equiv_finite:
  assumes max: "tso_maximal_run P s w"
  shows "finite {w'. tso_maximal_run P s w' \<and> tso_trace_equiv P s w w'}"
proof (rule finite_subset[OF _ tso_finite_bounded_actor_lists
    [where n = "length w" and k = "n_procs P"]])
  show "{w'. tso_maximal_run P s w' \<and> tso_trace_equiv P s w w'} \<subseteq>
      {w'. length w' \<le> length w \<and> (\<forall>actor \<in> set w'. tso_actor_pid actor < n_procs P)}"
  proof
    fix w' assume "w' \<in> {w'. tso_maximal_run P s w' \<and> tso_trace_equiv P s w w'}"
    then have max': "tso_maximal_run P s w'" and eqv: "tso_trace_equiv P s w w'" by simp_all
    obtain sf where run: "tso_run P s w' = Some sf"
      using max' by (auto simp: tso_maximal_run_def)
    have "length w' = length w" using tso_trace_equiv_length[OF eqv] by simp
    moreover have "\<forall>actor \<in> set w'. tso_actor_pid actor < n_procs P"
      by (rule tso_run_actor_bound[OF run])
    ultimately show "w' \<in> {w'. length w' \<le> length w \<and>
        (\<forall>actor \<in> set w'. tso_actor_pid actor < n_procs P)}"
      by simp
  qed
qed

text \<open>
  Для любого максимального прогона существует эквивалентный первый
  представитель класса. Доказательство берёт минимальный элемент
  конечного класса эквивалентности.
\<close>

lemma tso_dfs_first_exists:
  assumes max: "tso_maximal_run P s w"
  shows "\<exists>w'. tso_dfs_first P s w' \<and> tso_trace_equiv P s w w'"
proof -
  define A where "A = {w'. tso_maximal_run P s w' \<and> tso_trace_equiv P s w w'}"
  have wA: "w \<in> A"
    using max tso_trace_equiv_refl by (simp add: A_def)
  have finA: "finite A"
    unfolding A_def by (rule tso_maximal_equiv_finite[OF max])
  have Ane: "A \<noteq> {}" using wA by blast
  obtain w' where wA': "w' \<in> A" and min: "\<forall>u \<in> A. \<not> tso_dfs_before P u w'"
    using tso_dfs_minimal_exists[OF finA Ane] by blast
  have max': "tso_maximal_run P s w'" and eqv: "tso_trace_equiv P s w w'"
    using wA' by (auto simp: A_def)
  have first: "\<forall>u. tso_maximal_run P s u \<and> tso_trace_equiv P s w' u \<longrightarrow>
      \<not> tso_dfs_before P u w'"
  proof (intro allI impI)
    fix u
    assume u: "tso_maximal_run P s u \<and> tso_trace_equiv P s w' u"
    have "tso_trace_equiv P s w u"
      by (rule tso_trace_equiv_trans[OF eqv]) (use u in simp)
    then have "u \<in> A" using u by (simp add: A_def)
    then show "\<not> tso_dfs_before P u w'" using min by simp
  qed
  show ?thesis
  proof (rule exI[where x = w'])
    show "tso_dfs_first P s w' \<and> tso_trace_equiv P s w w'"
      using max' first eqv by (simp add: tso_dfs_first_def)
  qed
qed

section \<open>Sleep-множество вдоль пути поиска\<close>

text \<open>
  Sleep-множество перед рассмотрением акторов ранга \<open>k\<close> и выше:
  исходное \<open>Sleep\<close> вместе со всеми разрешёнными бодрствующими
  акторами меньшего ранга. Так поиск накапливает sleep-множество,
  проходя порядок акторов.
\<close>

definition tso_sleep_before ::
  "program \<Rightarrow> tso_state \<Rightarrow> tactor set \<Rightarrow> nat \<Rightarrow> tactor set"
where
  "tso_sleep_before P s Sleep k =
     Sleep \<union> {actor. tso_actor_rank P actor < k \<and> tso_enabled P actor s \<and> actor \<notin> Sleep}"

text \<open>
  Sleep-множество ребёнка после выбора актора: сначала к
  родительскому множеству добавляются разрешённые бодрствующие акторы
  меньшего ранга, затем применяется обновление sleep-множества после
  шага выбранного актора. Это множество передаётся рекурсивному
  поиску.
\<close>

definition tso_sleep_after_choice ::
  "program \<Rightarrow> tso_state \<Rightarrow> tactor set \<Rightarrow> tactor \<Rightarrow> tactor set"
where
  "tso_sleep_after_choice P s Sleep actor =
     tso_sleep_update P s actor (tso_sleep_before P s Sleep (tso_actor_rank P actor))"

text \<open>
  Sleep-множество после прохождения последовательности: на каждом
  шаге состояние сдвигается исполнением актора, а множество
  заменяется на \<open>tso_sleep_after_choice\<close>. Функция вычисляет
  sleep-множество в конце префикса пути поиска.
\<close>

fun tso_dfs_sleep_along ::
  "program \<Rightarrow> tso_state \<Rightarrow> tactor set \<Rightarrow> tactor list \<Rightarrow> tactor set"
where
  "tso_dfs_sleep_along P s Sleep [] = Sleep"
| "tso_dfs_sleep_along P s Sleep (actor # actors) =
     tso_dfs_sleep_along P (tso_exec P actor s)
       (tso_sleep_after_choice P s Sleep actor) actors"

text \<open>
  Путь поиска: пустая последовательность допустима в терминальном
  состоянии; непустая начинается с разрешённого бодрствующего актора
  допустимого ранга, а хвост является путём из следующего состояния с
  sleep-множеством после выбора. Индуктивное определение описывает
  трассы, которые поиск со sleep-множествами может вернуть.
\<close>

inductive tso_dfs_path :: "program \<Rightarrow> tso_state \<Rightarrow> tactor set \<Rightarrow> tactor list \<Rightarrow> bool" where
  nil: "tso_terminal P s \<Longrightarrow> tso_dfs_path P s Sleep []"
| cons: "\<lbrakk> tso_enabled P actor s; actor \<notin> Sleep;
           tso_actor_rank P actor < tso_n_actors P;
           tso_dfs_path P (tso_exec P actor s)
             (tso_sleep_after_choice P s Sleep actor) v \<rbrakk>
         \<Longrightarrow> tso_dfs_path P s Sleep (actor # v)"

text \<open>
  Префикс пути поиска: те же шаги, что у \<open>tso_dfs_path\<close>, но без
  требования терминальности в конце. Префиксы нужны, чтобы говорить о
  промежуточных sleep-множествах вдоль ещё не завершённого пути.
\<close>

inductive tso_dfs_prefix :: "program \<Rightarrow> tso_state \<Rightarrow> tactor set \<Rightarrow> tactor list \<Rightarrow> bool" where
  nil: "tso_dfs_prefix P s Sleep []"
| cons: "\<lbrakk> tso_enabled P actor s; actor \<notin> Sleep;
           tso_actor_rank P actor < tso_n_actors P;
           tso_dfs_prefix P (tso_exec P actor s)
             (tso_sleep_after_choice P s Sleep actor) v \<rbrakk>
         \<Longrightarrow> tso_dfs_prefix P s Sleep (actor # v)"

text \<open>
  Каждый путь поиска является префиксом пути поиска. Лемма позволяет
  переносить свойства префиксов на полные пути.
\<close>

lemma tso_dfs_path_prefix:
  assumes "tso_dfs_path P s Sleep w"
  shows "tso_dfs_prefix P s Sleep w"
  using assms
proof (induct rule: tso_dfs_path.induct)
  case (nil P s Sleep)
  show ?case by (rule tso_dfs_prefix.nil)
next
  case (cons P actor s Sleep v)
  then show ?case by (auto intro: tso_dfs_prefix.cons)
qed

text \<open>
  Префикс пути поиска исполним из исходного состояния. Каждый шаг
  префикса разрешён, поэтому прогон определён.
\<close>

lemma tso_dfs_prefix_run:
  assumes "tso_dfs_prefix P s Sleep w"
  shows "tso_run P s w \<noteq> None"
  using assms
proof (induct rule: tso_dfs_prefix.induct)
  case (nil P s Sleep)
  show ?case by simp
next
  case (cons P actor s Sleep v)
  have en: "tso_enabled P actor s" using cons.hyps by simp
  have step: "tso_step P actor s = Some (tso_exec P actor s)"
    by (rule tso_enabled_step_exec[OF en])
  then show ?case using cons.hyps by simp
qed

text \<open>
  Актор ранга \<open>k\<close> принадлежит \<open>tso_sleep_before\<close> для границы \<open>k\<close>
  тогда и только тогда, когда он уже был в исходном \<open>Sleep\<close>. Сам
  актор ещё не добавлен, потому что его ранг не меньше границы.
\<close>

lemma tso_sleep_before_self:
  assumes "k < tso_n_actors P"
  shows "tso_actor_of_rank P k \<in> tso_sleep_before P s Sleep k \<longleftrightarrow>
     tso_actor_of_rank P k \<in> Sleep"
proof -
  have "tso_actor_rank P (tso_actor_of_rank P k) = k"
    by (rule tso_actor_rank_of_rank[OF assms])
  then show ?thesis by (auto simp: tso_sleep_before_def)
qed

text \<open>
  Переход границы с \<open>k\<close> на \<open>Suc k\<close> добавляет актор ранга \<open>k\<close>, если
  он разрешён и ещё не спал; иначе множество не меняется. Лемма
  описывает один шаг накопления sleep-множества.
\<close>

lemma tso_sleep_before_Suc:
  assumes k: "k < tso_n_actors P"
  shows "tso_sleep_before P s Sleep (Suc k) =
     (if tso_enabled P (tso_actor_of_rank P k) s \<and> tso_actor_of_rank P k \<notin> Sleep
      then insert (tso_actor_of_rank P k) (tso_sleep_before P s Sleep k)
      else tso_sleep_before P s Sleep k)"
proof -
  let ?a = "tso_actor_of_rank P k"
  have rank_a: "tso_actor_rank P ?a = k" by (rule tso_actor_rank_of_rank[OF k])
  have pid_a: "tso_actor_pid ?a < n_procs P" by (rule tso_actor_of_rank_pid[OF k])
  have rank_ne:
    "actor \<noteq> ?a \<Longrightarrow> tso_actor_pid actor < n_procs P \<Longrightarrow> tso_actor_rank P actor \<noteq> k"
    for actor
  proof
    assume ne: "actor \<noteq> ?a" and pid: "tso_actor_pid actor < n_procs P"
      and rk: "tso_actor_rank P actor = k"
    have "actor = ?a"
      by (rule tso_rank_inj[OF pid pid_a]) (simp add: rk rank_a)
    then show False using ne by simp
  qed
  have not_en_out:
    "\<not> tso_actor_pid actor < n_procs P \<Longrightarrow> \<not> tso_enabled P actor s" for actor
    by (auto dest: tso_enabled_imp_pid_bound)
  show ?thesis
  proof (cases "tso_enabled P ?a s \<and> ?a \<notin> Sleep")
    case en_a: True
    have eq: "tso_sleep_before P s Sleep (Suc k) =
        insert ?a (tso_sleep_before P s Sleep k)"
    proof (rule set_eqI)
      fix actor
      show "actor \<in> tso_sleep_before P s Sleep (Suc k) \<longleftrightarrow>
          actor \<in> insert ?a (tso_sleep_before P s Sleep k)"
      proof (cases "actor = ?a")
        case True
        then show ?thesis using en_a rank_a by (auto simp: tso_sleep_before_def)
      next
        case actor_ne: False
        show ?thesis
        proof (cases "tso_actor_pid actor < n_procs P")
          case pid_out: False
          have nen: "\<not> tso_enabled P actor s" by (rule not_en_out[OF pid_out])
          show ?thesis using actor_ne nen by (auto simp: tso_sleep_before_def)
        next
          case pid_in: True
          have "tso_actor_rank P actor \<noteq> k" by (rule rank_ne[OF actor_ne pid_in])
          then show ?thesis using actor_ne by (auto simp: tso_sleep_before_def)
        qed
      qed
    qed
    show ?thesis using en_a eq by simp
  next
    case no_a: False
    have eq: "tso_sleep_before P s Sleep (Suc k) = tso_sleep_before P s Sleep k"
    proof (rule set_eqI)
      fix actor
      show "actor \<in> tso_sleep_before P s Sleep (Suc k) \<longleftrightarrow>
          actor \<in> tso_sleep_before P s Sleep k"
      proof (cases "actor = ?a")
        case actor_eq: True
        have left: "?a \<in> tso_sleep_before P s Sleep (Suc k) \<longleftrightarrow> ?a \<in> Sleep"
        proof
          assume "?a \<in> tso_sleep_before P s Sleep (Suc k)"
          then show "?a \<in> Sleep"
            using no_a rank_a by (auto simp: tso_sleep_before_def)
        next
          assume "?a \<in> Sleep"
          then show "?a \<in> tso_sleep_before P s Sleep (Suc k)"
            by (simp add: tso_sleep_before_def)
        qed
        have right: "?a \<in> tso_sleep_before P s Sleep k \<longleftrightarrow> ?a \<in> Sleep"
          using rank_a by (auto simp: tso_sleep_before_def)
        show ?thesis using actor_eq left right by simp
      next
        case actor_ne: False
        show ?thesis
        proof (cases "tso_actor_pid actor < n_procs P")
          case pid_out: False
          have nen: "\<not> tso_enabled P actor s" by (rule not_en_out[OF pid_out])
          show ?thesis using nen by (auto simp: tso_sleep_before_def)
        next
          case pid_in: True
          have "tso_actor_rank P actor \<noteq> k" by (rule rank_ne[OF actor_ne pid_in])
          then show ?thesis by (auto simp: tso_sleep_before_def)
        qed
      qed
    qed
    have neg: "\<not> (tso_enabled P ?a s \<and> ?a \<notin> Sleep)" using no_a by simp
    have "(if tso_enabled P ?a s \<and> ?a \<notin> Sleep
           then insert ?a (tso_sleep_before P s Sleep k)
           else tso_sleep_before P s Sleep k) =
          tso_sleep_before P s Sleep k"
      using neg by (simp only: if_False)
    then show ?thesis using eq by simp
  qed
qed

text \<open>
  При нулевой границе \<open>tso_sleep_before\<close> совпадает с исходным
  \<open>Sleep\<close>: акторов меньшего ранга нет.
\<close>

lemma tso_sleep_before_zero:
  "tso_sleep_before P s Sleep 0 = Sleep"
  by (auto simp: tso_sleep_before_def)

text \<open>
  Ранг элемента порядка акторов с индексом \<open>i\<close> равен \<open>i\<close>. Лемма
  связывает позицию в списке обхода с рангом.
\<close>

lemma tso_actor_order_rank:
  assumes "i < tso_n_actors P"
  shows "tso_actor_rank P (tso_actor_order P ! i) = i"
  using tso_actor_order_nth[OF assms] tso_actor_rank_of_rank[OF assms] by simp

text \<open>
  Каждый актор хвоста порядка с позиции \<open>k\<close> имеет ранг не меньше
  \<open>k\<close>. Лемма нужна, чтобы рассуждать о голове найденной трассы.
\<close>

lemma tso_actors_from_rank_ge:
  assumes mem: "actor \<in> set (tso_actors_from P k)"
    and k: "k \<le> tso_n_actors P"
  shows "k \<le> tso_actor_rank P actor"
proof -
  have drop_mem: "actor \<in> set (drop k (tso_actor_order P))"
    using mem by (simp add: tso_actors_from_def)
  obtain i where i_len: "i < length (drop k (tso_actor_order P))"
    and nth: "drop k (tso_actor_order P) ! i = actor"
    using drop_mem by (auto simp: in_set_conv_nth)
  have len: "length (tso_actor_order P) = tso_n_actors P"
    by (rule tso_actor_order_length)
  have ki: "k + i < tso_n_actors P"
    using i_len k len by simp
  have "tso_actor_order P ! (k + i) = actor"
    using nth ki len by simp
  then have "tso_actor_rank P actor = k + i"
    using tso_actor_order_rank[OF ki] by simp
  then show ?thesis by simp
qed

text \<open>
  Sleep-множество вдоль составной последовательности равно
  sleep-множеству вдоль хвоста, начатому из состояния и множества
  после префикса. Лемма раскладывает \<open>tso_dfs_sleep_along\<close> по
  конкатенации.
\<close>

lemma tso_dfs_sleep_along_append:
  assumes "tso_run P s u = Some s'"
  shows "tso_dfs_sleep_along P s Sleep (u @ v) =
    tso_dfs_sleep_along P s' (tso_dfs_sleep_along P s Sleep u) v"
  using assms
proof (induct u arbitrary: s Sleep)
  case Nil
  then show ?case by simp
next
  case (Cons actor u)
  obtain s1 where step: "tso_step P actor s = Some s1"
    and rest: "tso_run P s1 u = Some s'"
    using Cons.prems by (auto split: option.splits)
  have s1_eq: "s1 = tso_exec P actor s" by (rule tso_step_exec_eq[OF step])
  have run_tail: "tso_run P (tso_exec P actor s) u = Some s'"
    using rest s1_eq by simp
  have "tso_dfs_sleep_along P s Sleep ((actor # u) @ v) =
      tso_dfs_sleep_along P (tso_exec P actor s)
        (tso_sleep_after_choice P s Sleep actor) (u @ v)"
    by simp
  also have "\<dots> = tso_dfs_sleep_along P s'
      (tso_dfs_sleep_along P (tso_exec P actor s)
        (tso_sleep_after_choice P s Sleep actor) u) v"
    by (rule Cons.hyps[OF run_tail])
  finally show ?case by simp
qed

text \<open>
  Если \<open>u\<close> — префикс пути, после его исполнения актор разрешён, не
  спит в накопленном sleep-множестве и имеет допустимый ранг, то
  \<open>u\<close> с этим актором тоже префикс пути. Лемма удлиняет путь поиска
  на один шаг.
\<close>

lemma tso_dfs_prefix_snoc:
  assumes pref: "tso_dfs_prefix P s Sleep u"
    and runu: "tso_run P s u = Some s'"
    and en: "tso_enabled P actor s'"
    and awake: "actor \<notin> tso_dfs_sleep_along P s Sleep u"
    and bound: "tso_actor_rank P actor < tso_n_actors P"
  shows "tso_dfs_prefix P s Sleep (u @ [actor])"
  using pref runu en awake bound
proof (induct arbitrary: s' rule: tso_dfs_prefix.induct)
  case (nil P s Sleep)
  then show ?case by (auto intro: tso_dfs_prefix.cons tso_dfs_prefix.nil)
next
  case (cons P q s Sleep v)
  have enq: "tso_enabled P q s" using cons.hyps by simp
  have step: "tso_step P q s = Some (tso_exec P q s)"
    by (rule tso_enabled_step_exec[OF enq])
  have run_tail: "tso_run P (tso_exec P q s) v = Some s'"
    using cons.prems(1) step by simp
  have awake_tail: "actor \<notin> tso_dfs_sleep_along P
      (tso_exec P q s) (tso_sleep_after_choice P s Sleep q) v"
    using cons.prems(3) by simp
  have "tso_dfs_prefix P (tso_exec P q s)
      (tso_sleep_after_choice P s Sleep q) (v @ [actor])"
    by (rule cons.hyps(5)[OF run_tail cons.prems(2) awake_tail cons.prems(4)])
  then show ?case using cons.hyps by (auto intro: tso_dfs_prefix.cons)
qed

section \<open>Связь обхода списка с путями поиска\<close>

text \<open>
  Любая трасса, возвращённая \<open>tso_sleep_from\<close>, непуста: обход
  списка либо пропускает акторов и доходит до пустого списка, либо
  добавляет выбранного актора в начало.
\<close>

lemma tso_sleep_from_nonempty:
  assumes "w \<in> tso_sleep_from fuel P s Sleep actors"
  shows "w \<noteq> []"
  using assms
proof (induct actors arbitrary: Sleep w)
  case Nil
  then show ?case by simp
next
  case (Cons actor actors)
  show ?case
  proof (cases "tso_enabled P actor s \<and> actor \<notin> Sleep")
    case False
    have "w \<in> tso_sleep_from fuel P s Sleep actors"
      using Cons.prems tso_sleep_from_skip[OF False] by simp
    then show ?thesis by (rule Cons.hyps)
  next
    case True
    then have en: "tso_enabled P actor s" and awake: "actor \<notin> Sleep" by simp_all
    have mem: "w \<in> (#) actor ` tso_sleep_explore fuel P (tso_exec P actor s)
          (tso_sleep_update P s actor Sleep)
        \<union> tso_sleep_from fuel P s (insert actor Sleep) actors"
      using Cons.prems tso_sleep_from_take[OF en awake] by simp
    show ?thesis
    proof (cases "w \<in> (#) actor ` tso_sleep_explore fuel P (tso_exec P actor s)
          (tso_sleep_update P s actor Sleep)")
      case True
      then obtain v where "w = actor # v" by auto
      then show ?thesis by simp
    next
      case False
      have "w \<in> tso_sleep_from fuel P s (insert actor Sleep) actors"
        using mem False by blast
      then show ?thesis by (rule Cons.hyps)
    qed
  qed
qed

text \<open>
  Голова трассы из \<open>tso_sleep_from\<close> принадлежит списку акторов, по
  которому шёл обход. Поиск не начинает трассу актором вне текущего
  списка.
\<close>

lemma tso_sleep_from_hd_actor:
  assumes "w \<in> tso_sleep_from fuel P s Sleep actors"
  shows "hd w \<in> set actors"
  using assms
proof (induct actors arbitrary: Sleep w)
  case Nil
  then show ?case by simp
next
  case (Cons actor actors)
  show ?case
  proof (cases "tso_enabled P actor s \<and> actor \<notin> Sleep")
    case False
    have "w \<in> tso_sleep_from fuel P s Sleep actors"
      using Cons.prems tso_sleep_from_skip[OF False] by simp
    then have "hd w \<in> set actors" by (rule Cons.hyps)
    then show ?thesis by simp
  next
    case True
    then have en: "tso_enabled P actor s" and awake: "actor \<notin> Sleep" by simp_all
    have mem: "w \<in> (#) actor ` tso_sleep_explore fuel P (tso_exec P actor s)
          (tso_sleep_update P s actor Sleep)
        \<union> tso_sleep_from fuel P s (insert actor Sleep) actors"
      using Cons.prems tso_sleep_from_take[OF en awake] by simp
    show ?thesis
    proof (cases "w \<in> (#) actor ` tso_sleep_explore fuel P (tso_exec P actor s)
          (tso_sleep_update P s actor Sleep)")
      case True
      then obtain v where "w = actor # v" by auto
      then show ?thesis by simp
    next
      case False
      have "w \<in> tso_sleep_from fuel P s (insert actor Sleep) actors"
        using mem False by blast
      then have "hd w \<in> set actors" by (rule Cons.hyps)
      then show ?thesis by simp
    qed
  qed
qed

text \<open>
  Обход хвоста порядка с позиции \<open>k\<close> при sleep-множестве
  \<open>tso_sleep_before\<close> для границы \<open>k\<close> содержится в полном обходе
  порядка с исходным \<open>Sleep\<close>. Пропущенный префикс как раз добавляет
  в sleep-множество тех акторов, которых учитывает
  \<open>tso_sleep_before\<close>.
\<close>

lemma tso_sleep_from_tail_subset:
  assumes "k \<le> tso_n_actors P"
  shows "tso_sleep_from fuel P s (tso_sleep_before P s Sleep k) (tso_actors_from P k)
      \<subseteq> tso_sleep_from fuel P s Sleep (tso_actor_order P)"
  using assms
proof (induct k)
  case 0
  have "tso_sleep_before P s Sleep 0 = Sleep" by (rule tso_sleep_before_zero)
  then show ?case by (simp add: tso_actors_from_zero)
next
  case (Suc k)
  have k_lt: "k < tso_n_actors P" using Suc.prems by simp
  have ih: "tso_sleep_from fuel P s (tso_sleep_before P s Sleep k) (tso_actors_from P k)
      \<subseteq> tso_sleep_from fuel P s Sleep (tso_actor_order P)"
    by (rule Suc.hyps) (use Suc.prems in simp)
  have range: "tso_actors_from P k =
      tso_actor_of_rank P k # tso_actors_from P (Suc k)"
    by (rule tso_actors_from_Suc[OF k_lt])
  show ?case
  proof (cases "tso_enabled P (tso_actor_of_rank P k) s \<and>
      tso_actor_of_rank P k \<notin> Sleep")
    case False
    have skip_cond: "\<not> (tso_enabled P (tso_actor_of_rank P k) s \<and>
        tso_actor_of_rank P k \<notin> tso_sleep_before P s Sleep k)"
      using False tso_sleep_before_self[OF k_lt] by simp
    have skip: "tso_sleep_from fuel P s (tso_sleep_before P s Sleep k)
          (tso_actor_of_rank P k # tso_actors_from P (Suc k)) =
        tso_sleep_from fuel P s (tso_sleep_before P s Sleep k)
          (tso_actors_from P (Suc k))"
      by (rule tso_sleep_from_skip[OF skip_cond])
    have sb: "tso_sleep_before P s Sleep (Suc k) = tso_sleep_before P s Sleep k"
    proof -
      have neg: "\<not> (tso_enabled P (tso_actor_of_rank P k) s \<and>
          tso_actor_of_rank P k \<notin> Sleep)"
        using False by simp
      have "tso_sleep_before P s Sleep (Suc k) =
          (if tso_enabled P (tso_actor_of_rank P k) s \<and>
              tso_actor_of_rank P k \<notin> Sleep
           then insert (tso_actor_of_rank P k) (tso_sleep_before P s Sleep k)
           else tso_sleep_before P s Sleep k)"
        by (rule tso_sleep_before_Suc[OF k_lt])
      then show ?thesis using neg by (simp only: if_False)
    qed
    have "tso_sleep_from fuel P s (tso_sleep_before P s Sleep (Suc k))
          (tso_actors_from P (Suc k)) =
        tso_sleep_from fuel P s (tso_sleep_before P s Sleep k) (tso_actors_from P k)"
      using skip sb range by simp
    then show ?thesis using ih by simp
  next
    case True
    then have en: "tso_enabled P (tso_actor_of_rank P k) s"
      and awake: "tso_actor_of_rank P k \<notin> Sleep" by simp_all
    have awake_acc: "tso_actor_of_rank P k \<notin> tso_sleep_before P s Sleep k"
      using awake tso_sleep_before_self[OF k_lt] by simp
    have take: "tso_sleep_from fuel P s (tso_sleep_before P s Sleep k)
          (tso_actor_of_rank P k # tso_actors_from P (Suc k)) =
        (#) (tso_actor_of_rank P k) ` tso_sleep_explore fuel P
              (tso_exec P (tso_actor_of_rank P k) s)
              (tso_sleep_update P s (tso_actor_of_rank P k)
                (tso_sleep_before P s Sleep k))
        \<union> tso_sleep_from fuel P s
              (insert (tso_actor_of_rank P k) (tso_sleep_before P s Sleep k))
              (tso_actors_from P (Suc k))"
      by (rule tso_sleep_from_take[OF en awake_acc])
    have sb: "tso_sleep_before P s Sleep (Suc k) =
        insert (tso_actor_of_rank P k) (tso_sleep_before P s Sleep k)"
    proof -
      have "tso_sleep_before P s Sleep (Suc k) =
          (if tso_enabled P (tso_actor_of_rank P k) s \<and>
              tso_actor_of_rank P k \<notin> Sleep
           then insert (tso_actor_of_rank P k) (tso_sleep_before P s Sleep k)
           else tso_sleep_before P s Sleep k)"
        by (rule tso_sleep_before_Suc[OF k_lt])
      then show ?thesis using True by simp
    qed
    have "tso_sleep_from fuel P s (tso_sleep_before P s Sleep (Suc k))
          (tso_actors_from P (Suc k))
        \<subseteq> tso_sleep_from fuel P s (tso_sleep_before P s Sleep k) (tso_actors_from P k)"
      using take sb range by auto
    then show ?thesis using ih by blast
  qed
qed

text \<open>
  Индуктивная форма следующего утверждения: если трасса найдена
  полным обходом и ранг её головы не меньше \<open>k\<close>, то она найдена
  обходом хвоста с позиции \<open>k\<close> при sleep-множестве
  \<open>tso_sleep_before\<close>. Индукция идёт по \<open>k\<close>.
\<close>

lemma tso_sleep_from_head_ge_nat:
  shows "\<forall>w. k \<le> tso_n_actors P \<longrightarrow>
      w \<in> tso_sleep_from fuel P s Sleep (tso_actor_order P) \<longrightarrow>
      k \<le> tso_actor_rank P (hd w) \<longrightarrow>
      w \<in> tso_sleep_from fuel P s (tso_sleep_before P s Sleep k) (tso_actors_from P k)"
proof (induct k)
  case 0
  show ?case by (auto simp: tso_sleep_before_zero tso_actors_from_zero)
next
  case (Suc k)
  show ?case
  proof (intro allI impI)
    fix w
    assume suc_le: "Suc k \<le> tso_n_actors P"
      and mem: "w \<in> tso_sleep_from fuel P s Sleep (tso_actor_order P)"
      and hd_ge: "Suc k \<le> tso_actor_rank P (hd w)"
    have k_lt: "k < tso_n_actors P" using suc_le by simp
    have k_le: "k \<le> tso_n_actors P" using k_lt by simp
    have w_ne: "w \<noteq> []" by (rule tso_sleep_from_nonempty[OF mem])
    have hd_ne: "tso_actor_rank P (hd w) \<noteq> k" using hd_ge by simp
    have k_le_hd: "k \<le> tso_actor_rank P (hd w)" using hd_ge by simp
    have mem_k: "w \<in> tso_sleep_from fuel P s (tso_sleep_before P s Sleep k)
        (tso_actors_from P k)"
      using Suc.hyps k_le mem k_le_hd by blast
    have range: "tso_actors_from P k =
        tso_actor_of_rank P k # tso_actors_from P (Suc k)"
      by (rule tso_actors_from_Suc[OF k_lt])
    show "w \<in> tso_sleep_from fuel P s (tso_sleep_before P s Sleep (Suc k))
        (tso_actors_from P (Suc k))"
    proof (cases "tso_enabled P (tso_actor_of_rank P k) s \<and>
        tso_actor_of_rank P k \<notin> Sleep")
      case False
      have skip_cond: "\<not> (tso_enabled P (tso_actor_of_rank P k) s \<and>
          tso_actor_of_rank P k \<notin> tso_sleep_before P s Sleep k)"
        using False tso_sleep_before_self[OF k_lt] by simp
      have skip: "tso_sleep_from fuel P s (tso_sleep_before P s Sleep k)
            (tso_actor_of_rank P k # tso_actors_from P (Suc k)) =
          tso_sleep_from fuel P s (tso_sleep_before P s Sleep k)
            (tso_actors_from P (Suc k))"
        by (rule tso_sleep_from_skip[OF skip_cond])
      have sb: "tso_sleep_before P s Sleep (Suc k) = tso_sleep_before P s Sleep k"
      proof -
        have neg: "\<not> (tso_enabled P (tso_actor_of_rank P k) s \<and>
            tso_actor_of_rank P k \<notin> Sleep)"
          using False by simp
        have "tso_sleep_before P s Sleep (Suc k) =
            (if tso_enabled P (tso_actor_of_rank P k) s \<and>
                tso_actor_of_rank P k \<notin> Sleep
             then insert (tso_actor_of_rank P k) (tso_sleep_before P s Sleep k)
             else tso_sleep_before P s Sleep k)"
          by (rule tso_sleep_before_Suc[OF k_lt])
        then show ?thesis using neg by (simp only: if_False)
      qed
      have "w \<in> tso_sleep_from fuel P s (tso_sleep_before P s Sleep k)
          (tso_actors_from P (Suc k))"
        using mem_k skip range by simp
      then show ?thesis using sb by simp
    next
      case True
      then have en: "tso_enabled P (tso_actor_of_rank P k) s"
        and awake: "tso_actor_of_rank P k \<notin> Sleep" by simp_all
      have awake_acc: "tso_actor_of_rank P k \<notin> tso_sleep_before P s Sleep k"
        using awake tso_sleep_before_self[OF k_lt] by simp
      have take: "tso_sleep_from fuel P s (tso_sleep_before P s Sleep k)
            (tso_actor_of_rank P k # tso_actors_from P (Suc k)) =
          (#) (tso_actor_of_rank P k) ` tso_sleep_explore fuel P
                (tso_exec P (tso_actor_of_rank P k) s)
                (tso_sleep_update P s (tso_actor_of_rank P k)
                  (tso_sleep_before P s Sleep k))
          \<union> tso_sleep_from fuel P s
                (insert (tso_actor_of_rank P k) (tso_sleep_before P s Sleep k))
                (tso_actors_from P (Suc k))"
        by (rule tso_sleep_from_take[OF en awake_acc])
      have sb: "tso_sleep_before P s Sleep (Suc k) =
          insert (tso_actor_of_rank P k) (tso_sleep_before P s Sleep k)"
      proof -
        have "tso_sleep_before P s Sleep (Suc k) =
            (if tso_enabled P (tso_actor_of_rank P k) s \<and>
                tso_actor_of_rank P k \<notin> Sleep
             then insert (tso_actor_of_rank P k) (tso_sleep_before P s Sleep k)
             else tso_sleep_before P s Sleep k)"
          by (rule tso_sleep_before_Suc[OF k_lt])
        then show ?thesis using True by simp
      qed
      have not_image: "w \<notin> (#) (tso_actor_of_rank P k) ` tso_sleep_explore fuel P
            (tso_exec P (tso_actor_of_rank P k) s)
            (tso_sleep_update P s (tso_actor_of_rank P k)
              (tso_sleep_before P s Sleep k))"
      proof
        assume "w \<in> (#) (tso_actor_of_rank P k) ` tso_sleep_explore fuel P
            (tso_exec P (tso_actor_of_rank P k) s)
            (tso_sleep_update P s (tso_actor_of_rank P k)
              (tso_sleep_before P s Sleep k))"
        then obtain v where "w = tso_actor_of_rank P k # v" by auto
        then have "hd w = tso_actor_of_rank P k" using w_ne by simp
        then have "tso_actor_rank P (hd w) = k"
          by (simp add: tso_actor_rank_of_rank[OF k_lt])
        then show False using hd_ne by simp
      qed
      have "w \<in> tso_sleep_from fuel P s
          (insert (tso_actor_of_rank P k) (tso_sleep_before P s Sleep k))
          (tso_actors_from P (Suc k))"
        using mem_k take range not_image by auto
      then show ?thesis using sb by simp
    qed
  qed
qed

text \<open>
  Если трасса найдена полным обходом порядка и ранг её головы не
  меньше \<open>k\<close>, то она найдена обходом хвоста с позиции \<open>k\<close> при
  соответствующем накопленном sleep-множестве. Лемма позволяет
  начинать разбор обхода с ранга головы.
\<close>

lemma tso_sleep_from_head_ge:
  assumes k_le: "k \<le> tso_n_actors P"
    and mem: "w \<in> tso_sleep_from fuel P s Sleep (tso_actor_order P)"
    and head: "k \<le> tso_actor_rank P (hd w)"
  shows "w \<in> tso_sleep_from fuel P s (tso_sleep_before P s Sleep k) (tso_actors_from P k)"
  using tso_sleep_from_head_ge_nat[where k = k] k_le mem head by blast

text \<open>
  Индукция по оставшейся длине хвоста порядка: если рекурсивный
  поиск возвращает только пути, то трасса обхода хвоста с позиции
  \<open>k\<close> при множестве \<open>tso_sleep_before\<close> является путём поиска.
  Параметр \<open>d\<close> равен числу ещё не рассмотренных акторов.
\<close>

lemma tso_sleep_from_tail_path_nat:
  assumes ih: "\<And>s Sleep w. w \<in> tso_sleep_explore fuel P s Sleep \<Longrightarrow> tso_dfs_path P s Sleep w"
  shows "\<forall>k w. tso_n_actors P - k = d \<longrightarrow> k \<le> tso_n_actors P \<longrightarrow>
           w \<in> tso_sleep_from fuel P s (tso_sleep_before P s Sleep k) (tso_actors_from P k) \<longrightarrow>
           tso_dfs_path P s Sleep w"
proof (induct d)
  case 0
  show ?case
  proof (intro allI impI)
    fix k w
    assume diff: "tso_n_actors P - k = 0" and k_le: "k \<le> tso_n_actors P"
      and mem: "w \<in> tso_sleep_from fuel P s (tso_sleep_before P s Sleep k)
        (tso_actors_from P k)"
    have keq: "k = tso_n_actors P" using diff k_le by simp
    have empty_range: "tso_actors_from P k = []"
      using keq by (simp add: tso_actors_from_all)
    have "tso_sleep_from fuel P s (tso_sleep_before P s Sleep k) (tso_actors_from P k) = {}"
      unfolding empty_range by simp
    then have "w \<in> {}" using mem by simp
    then show "tso_dfs_path P s Sleep w" by simp
  qed
next
  case (Suc d)
  show ?case
  proof (intro allI impI)
    fix k w
    assume diff: "tso_n_actors P - k = Suc d" and k_le: "k \<le> tso_n_actors P"
      and mem: "w \<in> tso_sleep_from fuel P s (tso_sleep_before P s Sleep k)
        (tso_actors_from P k)"
    have k_lt: "k < tso_n_actors P" using diff k_le by simp
    have range: "tso_actors_from P k =
        tso_actor_of_rank P k # tso_actors_from P (Suc k)"
      by (rule tso_actors_from_Suc[OF k_lt])
    have tail_le: "Suc k \<le> tso_n_actors P" using k_lt by simp
    have tail_diff: "tso_n_actors P - Suc k = d" using diff by simp
    show "tso_dfs_path P s Sleep w"
    proof (cases "tso_enabled P (tso_actor_of_rank P k) s \<and>
        tso_actor_of_rank P k \<notin> tso_sleep_before P s Sleep k")
      case False
      have "tso_sleep_from fuel P s (tso_sleep_before P s Sleep k)
            (tso_actor_of_rank P k # tso_actors_from P (Suc k)) =
          tso_sleep_from fuel P s (tso_sleep_before P s Sleep k)
            (tso_actors_from P (Suc k))"
        by (rule tso_sleep_from_skip[OF False])
      moreover have "tso_sleep_before P s Sleep (Suc k) = tso_sleep_before P s Sleep k"
      proof -
        have neg: "\<not> (tso_enabled P (tso_actor_of_rank P k) s \<and>
            tso_actor_of_rank P k \<notin> Sleep)"
          using False tso_sleep_before_self[OF k_lt] by simp
        have "tso_sleep_before P s Sleep (Suc k) =
            (if tso_enabled P (tso_actor_of_rank P k) s \<and>
                tso_actor_of_rank P k \<notin> Sleep
             then insert (tso_actor_of_rank P k) (tso_sleep_before P s Sleep k)
             else tso_sleep_before P s Sleep k)"
          by (rule tso_sleep_before_Suc[OF k_lt])
        then show ?thesis using neg by (simp only: if_False)
      qed
      ultimately have tail_mem:
        "w \<in> tso_sleep_from fuel P s (tso_sleep_before P s Sleep (Suc k))
          (tso_actors_from P (Suc k))"
        using mem range by simp
      show ?thesis
        using Suc.hyps[rule_format, OF tail_diff tail_le tail_mem] .
    next
      case True
      then have en: "tso_enabled P (tso_actor_of_rank P k) s"
        and awake_acc: "tso_actor_of_rank P k \<notin> tso_sleep_before P s Sleep k"
        by simp_all
      have awake: "tso_actor_of_rank P k \<notin> Sleep"
        using awake_acc tso_sleep_before_self[OF k_lt] by simp
      have take: "tso_sleep_from fuel P s (tso_sleep_before P s Sleep k)
            (tso_actor_of_rank P k # tso_actors_from P (Suc k)) =
          (#) (tso_actor_of_rank P k) ` tso_sleep_explore fuel P
                (tso_exec P (tso_actor_of_rank P k) s)
                (tso_sleep_after_choice P s Sleep (tso_actor_of_rank P k))
          \<union> tso_sleep_from fuel P s
                (insert (tso_actor_of_rank P k) (tso_sleep_before P s Sleep k))
                (tso_actors_from P (Suc k))"
        using tso_sleep_from_take[OF en awake_acc]
        by (simp add: tso_sleep_after_choice_def tso_actor_rank_of_rank[OF k_lt])
      have mem_take: "w \<in> (#) (tso_actor_of_rank P k) ` tso_sleep_explore fuel P
                (tso_exec P (tso_actor_of_rank P k) s)
                (tso_sleep_after_choice P s Sleep (tso_actor_of_rank P k))
          \<union> tso_sleep_from fuel P s
                (insert (tso_actor_of_rank P k) (tso_sleep_before P s Sleep k))
                (tso_actors_from P (Suc k))"
        using mem range take by simp
      show ?thesis
      proof (cases "w \<in> (#) (tso_actor_of_rank P k) ` tso_sleep_explore fuel P
                (tso_exec P (tso_actor_of_rank P k) s)
                (tso_sleep_after_choice P s Sleep (tso_actor_of_rank P k))")
        case True
        then obtain v where w: "w = tso_actor_of_rank P k # v"
          and vmem: "v \<in> tso_sleep_explore fuel P
                (tso_exec P (tso_actor_of_rank P k) s)
                (tso_sleep_after_choice P s Sleep (tso_actor_of_rank P k))"
          by auto
        have child: "tso_dfs_path P (tso_exec P (tso_actor_of_rank P k) s)
                (tso_sleep_after_choice P s Sleep (tso_actor_of_rank P k)) v"
          by (rule ih[OF vmem])
        have rank_eq: "tso_actor_rank P (tso_actor_of_rank P k) = k"
          by (rule tso_actor_rank_of_rank[OF k_lt])
        have rank_lt: "tso_actor_rank P (tso_actor_of_rank P k) < tso_n_actors P"
          using rank_eq k_lt by simp
        show ?thesis
          using w en awake rank_lt child by (auto intro: tso_dfs_path.cons)
      next
        case False
        have "w \<in> tso_sleep_from fuel P s
            (insert (tso_actor_of_rank P k) (tso_sleep_before P s Sleep k))
            (tso_actors_from P (Suc k))"
          using mem_take False by blast
        moreover have "tso_sleep_before P s Sleep (Suc k) =
            insert (tso_actor_of_rank P k) (tso_sleep_before P s Sleep k)"
          using True tso_sleep_before_self[OF k_lt] by (simp add: tso_sleep_before_Suc[OF k_lt])
        ultimately have tail_mem:
          "w \<in> tso_sleep_from fuel P s (tso_sleep_before P s Sleep (Suc k))
            (tso_actors_from P (Suc k))"
          by simp
        show ?thesis
          using Suc.hyps[rule_format, OF tail_diff tail_le tail_mem] .
      qed
    qed
  qed
qed

text \<open>
  Если рекурсивный поиск возвращает пути, то трасса обхода хвоста с
  позиции \<open>k\<close> является путём поиска из исходного sleep-множества.
  Лемма снимает параметр индукции \<open>d\<close>.
\<close>

lemma tso_sleep_from_tail_path:
  assumes ih: "\<And>s Sleep w. w \<in> tso_sleep_explore fuel P s Sleep \<Longrightarrow> tso_dfs_path P s Sleep w"
    and k_le: "k \<le> tso_n_actors P"
    and mem: "w \<in> tso_sleep_from fuel P s (tso_sleep_before P s Sleep k) (tso_actors_from P k)"
  shows "tso_dfs_path P s Sleep w"
proof -
  have nat: "\<forall>ka wa. tso_n_actors P - ka = tso_n_actors P - k \<longrightarrow> ka \<le> tso_n_actors P \<longrightarrow>
      wa \<in> tso_sleep_from fuel P s (tso_sleep_before P s Sleep ka) (tso_actors_from P ka) \<longrightarrow>
      tso_dfs_path P s Sleep wa"
    by (rule tso_sleep_from_tail_path_nat[OF ih, where d = "tso_n_actors P - k"])
  show ?thesis using nat k_le mem by simp
qed

text \<open>
  Каждая трасса поиска \<open>tso_sleep_explore\<close> является путём поиска.
  В терминальном состоянии путь пуст; иначе применяется разбор обхода
  полного порядка акторов.
\<close>

lemma tso_sleep_explore_dfs_path:
  "w \<in> tso_sleep_explore fuel P s Sleep \<Longrightarrow> tso_dfs_path P s Sleep w"
proof (induct fuel arbitrary: P s Sleep w)
  case 0
  then show ?case
    by (cases "tso_terminal P s") (auto intro: tso_dfs_path.nil)
next
  case (Suc fuel)
  then show ?case
  proof (cases "tso_terminal P s")
    case True
    have wnil: "w = []" using Suc.prems True by simp
    have "tso_dfs_path P s Sleep []" by (rule tso_dfs_path.nil[OF True])
    then show ?thesis using wnil by simp
  next
    case False
    have mem: "w \<in> tso_sleep_from fuel P s Sleep (tso_actor_order P)"
      using Suc.prems False by simp
    have mem0: "w \<in> tso_sleep_from fuel P s (tso_sleep_before P s Sleep 0)
        (tso_actors_from P 0)"
      using mem by (simp add: tso_sleep_before_zero tso_actors_from_zero)
    have ih: "\<And>s Sleep w. w \<in> tso_sleep_explore fuel P s Sleep \<Longrightarrow> tso_dfs_path P s Sleep w"
      using Suc.hyps by blast
    show ?thesis
    proof (rule tso_sleep_from_tail_path[OF ih])
      show "0 \<le> tso_n_actors P" by simp
      show "w \<in> tso_sleep_from fuel P s (tso_sleep_before P s Sleep 0) (tso_actors_from P 0)"
        by (rule mem0)
    qed
  qed
qed

text \<open>
  Непустой путь поиска, длина которого укладывается в топливо и ранг
  головы не меньше \<open>k\<close>, принадлежит обходу хвоста порядка с позиции
  \<open>k\<close> при множестве \<open>tso_sleep_before\<close>. Это обратное включение:
  путь поиска действительно находится обходом списка.
\<close>

lemma tso_dfs_path_in_from:
  assumes path: "tso_dfs_path P s Sleep w"
    and nonempty: "w \<noteq> []"
    and fuel: "length w \<le> Suc fuel"
    and k_le: "k \<le> tso_n_actors P"
    and head: "k \<le> tso_actor_rank P (hd w)"
  shows "w \<in> tso_sleep_from fuel P s (tso_sleep_before P s Sleep k) (tso_actors_from P k)"
  using path nonempty fuel k_le head
proof (induct arbitrary: k fuel rule: tso_dfs_path.induct)
  case (nil P s Sleep)
  then show ?case using nil.prems by simp
next
  case (cons P actor s Sleep v)
  have en: "tso_enabled P actor s" using cons.hyps by simp
  have awake: "actor \<notin> Sleep" using cons.hyps by simp
  have rank_lt: "tso_actor_rank P actor < tso_n_actors P" using cons.hyps by simp
  have child_path: "tso_dfs_path P (tso_exec P actor s)
      (tso_sleep_after_choice P s Sleep actor) v"
    using cons.hyps by simp
  have len: "length v \<le> fuel" using cons.prems(2) by simp
  have k_le: "k \<le> tso_n_actors P" using cons.prems(3) by simp
  have k_le_actor: "k \<le> tso_actor_rank P actor" using cons.prems(4) by simp
  have child_mem: "v \<in> tso_sleep_explore fuel P (tso_exec P actor s)
        (tso_sleep_after_choice P s Sleep actor)"
  proof (cases v)
    case Nil
    have "tso_terminal P (tso_exec P actor s)"
      using child_path Nil by (auto elim: tso_dfs_path.cases)
    then show ?thesis using Nil by (simp add: tso_sleep_explore_terminal)
  next
    case (Cons q v')
    have fuel_pos: "fuel \<noteq> 0" using len Cons by auto
    then obtain fuel' where fuel_eq: "fuel = Suc fuel'" by (cases fuel) auto
    have v_ne: "v \<noteq> []" using Cons by simp
    have len': "length v \<le> Suc fuel'" using len fuel_eq by simp
    have z: "0 \<le> tso_n_actors P" by simp
    have hd0: "0 \<le> tso_actor_rank P (hd v)" by simp
    have "v \<in> tso_sleep_from fuel' P (tso_exec P actor s)
          (tso_sleep_before P (tso_exec P actor s)
            (tso_sleep_after_choice P s Sleep actor) 0)
          (tso_actors_from P 0)"
      by (rule cons.hyps(5)[OF v_ne len' z hd0])
    moreover have "tso_sleep_before P (tso_exec P actor s)
        (tso_sleep_after_choice P s Sleep actor) 0 =
        tso_sleep_after_choice P s Sleep actor"
      by (rule tso_sleep_before_zero)
    moreover have "\<not> tso_terminal P (tso_exec P actor s)"
      using child_path Cons by (auto elim: tso_dfs_path.cases simp: tso_terminal_def)
    ultimately show ?thesis using fuel_eq by (simp add: tso_actors_from_zero)
  qed
  have at_actor: "actor # v \<in> tso_sleep_from fuel P s
      (tso_sleep_before P s Sleep (tso_actor_rank P actor))
      (tso_actors_from P (tso_actor_rank P actor))"
  proof -
    have rank_actor: "tso_actor_rank P actor < tso_n_actors P" by (rule rank_lt)
    have of_rank: "tso_actor_of_rank P (tso_actor_rank P actor) = actor"
    proof -
      have "tso_actor_pid actor < n_procs P" by (rule tso_enabled_imp_pid_bound[OF en])
      then show ?thesis by (rule tso_actor_of_rank_rank)
    qed
    have range: "tso_actors_from P (tso_actor_rank P actor) =
        actor # tso_actors_from P (Suc (tso_actor_rank P actor))"
      using tso_actors_from_Suc[OF rank_actor] of_rank by simp
    have awake_acc: "actor \<notin> tso_sleep_before P s Sleep (tso_actor_rank P actor)"
      using awake of_rank tso_sleep_before_self[OF rank_actor] by simp
    have take: "tso_sleep_from fuel P s
          (tso_sleep_before P s Sleep (tso_actor_rank P actor))
          (actor # tso_actors_from P (Suc (tso_actor_rank P actor))) =
        (#) actor ` tso_sleep_explore fuel P (tso_exec P actor s)
              (tso_sleep_after_choice P s Sleep actor)
        \<union> tso_sleep_from fuel P s
              (insert actor (tso_sleep_before P s Sleep (tso_actor_rank P actor)))
              (tso_actors_from P (Suc (tso_actor_rank P actor)))"
      using tso_sleep_from_take[OF en awake_acc] of_rank
      by (simp add: tso_sleep_after_choice_def)
    have "actor # v \<in> (#) actor ` tso_sleep_explore fuel P (tso_exec P actor s)
          (tso_sleep_after_choice P s Sleep actor)"
      using child_mem by simp
    then show ?thesis using take range by simp
  qed
  have from0: "actor # v \<in> tso_sleep_from fuel P s Sleep (tso_actor_order P)"
  proof -
    have "tso_actor_rank P actor \<le> tso_n_actors P" using rank_lt by simp
    then have "tso_sleep_from fuel P s
          (tso_sleep_before P s Sleep (tso_actor_rank P actor))
          (tso_actors_from P (tso_actor_rank P actor))
        \<subseteq> tso_sleep_from fuel P s Sleep (tso_actor_order P)"
      by (rule tso_sleep_from_tail_subset)
    then show ?thesis using at_actor by blast
  qed
  have "k \<le> tso_actor_rank P (hd (actor # v))" using k_le_actor by simp
  then show ?case
    by (rule tso_sleep_from_head_ge[OF k_le from0])
qed

text \<open>
  Если последовательность является путём поиска и её длина не
  превосходит топлива, она принадлежит результату
  \<open>tso_sleep_explore\<close>. Пустой путь соответствует терминальному
  состоянию; непустой поднимается через обход полного порядка.
\<close>

lemma tso_dfs_path_explore:
  assumes path: "tso_dfs_path P s Sleep w" and fuel: "length w \<le> fuel"
  shows "w \<in> tso_sleep_explore fuel P s Sleep"
proof (cases w)
  case Nil
  then have "tso_terminal P s" using path by (auto elim: tso_dfs_path.cases)
  then show ?thesis using Nil by (simp add: tso_sleep_explore_terminal)
next
  case (Cons actor v)
  have "fuel \<noteq> 0" using fuel Cons by auto
  then obtain fuel' where fuel_eq: "fuel = Suc fuel'" by (cases fuel) auto
  have "\<not> tso_terminal P s" using path Cons by (auto elim: tso_dfs_path.cases simp: tso_terminal_def)
  have nonempty: "w \<noteq> []" using Cons by simp
  have len: "length w \<le> Suc fuel'" using fuel fuel_eq by simp
  have k0: "0 \<le> tso_n_actors P" by simp
  have hd0: "0 \<le> tso_actor_rank P (hd w)" by simp
  have "w \<in> tso_sleep_from fuel' P s (tso_sleep_before P s Sleep 0) (tso_actors_from P 0)"
    by (rule tso_dfs_path_in_from[OF path nonempty len k0 hd0])
  moreover have "tso_sleep_before P s Sleep 0 = Sleep" by (rule tso_sleep_before_zero)
  ultimately show ?thesis
    using fuel_eq \<open>\<not> tso_terminal P s\<close> by (simp add: tso_actors_from_zero)
qed

text \<open>
  Если ранг \<open>a\<close> меньше ранга \<open>b\<close>, то последовательность с общим
  префиксом и головой \<open>a\<close> идёт раньше последовательности с головой
  \<open>b\<close>. Лемма даёт конкретный способ сравнить две трассы.
\<close>

lemma tso_dfs_before_append_same:
  assumes "tso_actor_rank P a < tso_actor_rank P b"
  shows "tso_dfs_before P (xs @ a # ys) (xs @ b # zs)"
  using assms by (auto simp: tso_dfs_before_def)

section \<open>Инвариант разрешённости sleep-множества\<close>

text \<open>
  Инвариант: каждый актор sleep-множества разрешён в текущем
  состоянии. Инвариант нужен, чтобы спящий актор можно было
  переставить с независимыми шагами пути.
\<close>

definition tso_sleep_enabled :: "program \<Rightarrow> tso_state \<Rightarrow> tactor set \<Rightarrow> bool" where
  "tso_sleep_enabled P s Sleep \<longleftrightarrow> (\<forall>actor \<in> Sleep. tso_enabled P actor s)"

text \<open>
  Пустое sleep-множество удовлетворяет инварианту разрешённости.
  Поиск покрытия начинается с пустого множества.
\<close>

lemma tso_sleep_enabled_empty:
  "tso_sleep_enabled P s {}"
  by (simp add: tso_sleep_enabled_def)

text \<open>
  Если исходное sleep-множество удовлетворяет инварианту, то
  \<open>tso_sleep_before\<close> тоже ему удовлетворяет: добавленные акторы
  разрешены по построению.
\<close>

lemma tso_sleep_before_enabled:
  assumes inv: "tso_sleep_enabled P s Sleep"
  shows "tso_sleep_enabled P s (tso_sleep_before P s Sleep k)"
  using inv by (auto simp: tso_sleep_enabled_def tso_sleep_before_def)

text \<open>
  Если инвариант выполнен до выбора разрешённого актора, то после
  шага этого актора инвариант выполнен для sleep-множества ребёнка.
  Обновление оставляет только тех спящих акторов, которые остаются
  разрешёнными после независимого шага.
\<close>

lemma tso_sleep_after_enabled:
  assumes inv: "tso_sleep_enabled P s Sleep"
    and en: "tso_enabled P actor s"
  shows "tso_sleep_enabled P (tso_exec P actor s)
     (tso_sleep_after_choice P s Sleep actor)"
proof (unfold tso_sleep_enabled_def, intro ballI)
  fix q
  assume qin: "q \<in> tso_sleep_after_choice P s Sleep actor"
  have before: "tso_sleep_enabled P s
      (tso_sleep_before P s Sleep (tso_actor_rank P actor))"
    by (rule tso_sleep_before_enabled[OF inv])
  have qup0: "q \<in> tso_sleep_update P s actor
      (tso_sleep_before P s Sleep (tso_actor_rank P actor))"
    using qin by (simp add: tso_sleep_after_choice_def)
  have qbefore: "q \<in> tso_sleep_before P s Sleep (tso_actor_rank P actor)"
    using qup0 tso_sleep_update_subset by blast
  have enq: "tso_enabled P q s"
    using before qbefore by (auto simp: tso_sleep_enabled_def)
  have has: "tso_has_action P q s" by (rule tso_enabled_imp_has_action[OF enq])
  have ne: "q \<noteq> actor"
  proof
    assume eq: "q = actor"
    have "actor \<notin> tso_sleep_update P s actor
        (tso_sleep_before P s Sleep (tso_actor_rank P actor))"
      using has eq by (simp add: tso_sleep_update_def)
    moreover have "actor \<in> tso_sleep_update P s actor
        (tso_sleep_before P s Sleep (tso_actor_rank P actor))"
      using qup0 eq by simp
    ultimately show False by simp
  qed
  have qup: "q \<in> tso_sleep_update P s actor
      (tso_sleep_before P s Sleep (tso_actor_rank P actor))"
    using qin by (simp add: tso_sleep_after_choice_def)
  show "tso_enabled P q (tso_exec P actor s)"
    by (rule tso_sleep_enabled_after[OF qup en enq ne])
qed

text \<open>
  Инвариант разрешённости сохраняется вдоль префикса пути поиска:
  в состоянии после исполнения префикса каждый актор накопленного
  sleep-множества разрешён.
\<close>

lemma tso_dfs_prefix_sleep_enabled:
  assumes pref: "tso_dfs_prefix P s Sleep u"
    and inv: "tso_sleep_enabled P s Sleep"
    and runu: "tso_run P s u = Some s'"
  shows "tso_sleep_enabled P s' (tso_dfs_sleep_along P s Sleep u)"
  using pref inv runu
proof (induct arbitrary: s' rule: tso_dfs_prefix.induct)
  case (nil P s Sleep)
  then show ?case by simp
next
  case (cons P actor s Sleep v)
  have en: "tso_enabled P actor s" using cons.hyps by simp
  have step: "tso_step P actor s = Some (tso_exec P actor s)"
    by (rule tso_enabled_step_exec[OF en])
  have run_tail: "tso_run P (tso_exec P actor s) v = Some s'"
    using cons.prems(2) step by simp
  have inv': "tso_sleep_enabled P (tso_exec P actor s)
      (tso_sleep_after_choice P s Sleep actor)"
    by (rule tso_sleep_after_enabled[OF cons.prems(1) en])
  have "tso_sleep_enabled P s'
      (tso_dfs_sleep_along P (tso_exec P actor s)
        (tso_sleep_after_choice P s Sleep actor) v)"
    by (rule cons.hyps(5)[OF inv' run_tail])
  then show ?case by simp
qed

section \<open>Независимые отрезки и происхождение сна\<close>

text \<open>
  Отрезок, независимый от актора: пустой отрезок независим; иначе
  голова отлична от актора, оба разрешены, шаги независимы, а хвост
  независим из следующего состояния. Такой отрезок можно переставить
  с шагом данного актора.
\<close>

inductive tso_indep_seg :: "program \<Rightarrow> tso_state \<Rightarrow> tactor \<Rightarrow> tactor list \<Rightarrow> bool" where
  nil: "tso_indep_seg P s actor []"
| cons: "\<lbrakk> q \<noteq> actor; tso_enabled P q s; tso_enabled P actor s;
           tso_independent P s q actor;
           tso_indep_seg P (tso_exec P q s) actor u \<rbrakk>
         \<Longrightarrow> tso_indep_seg P s actor (q # u)"

text \<open>
  Независимый отрезок исполним: каждый его шаг разрешён по
  определению.
\<close>

lemma tso_indep_seg_run:
  assumes "tso_indep_seg P s actor u"
  shows "tso_run P s u \<noteq> None"
  using assms
proof (induct rule: tso_indep_seg.induct)
  case nil
  then show ?case by simp
next
  case (cons q actor P s u)
  have "tso_step P q s = Some (tso_exec P q s)"
    by (rule tso_enabled_step_exec[OF cons.hyps(2)])
  then show ?case using cons.hyps by simp
qed

text \<open>
  Если актор разрешён до независимого отрезка и отрезок исполним,
  актор остаётся разрешённым после отрезка. Независимые шаги не
  запрещают данный актор.
\<close>

lemma tso_indep_seg_preserve:
  assumes seg: "tso_indep_seg P s actor u"
    and run: "tso_run P s u = Some s'"
    and en: "tso_enabled P actor s"
  shows "tso_enabled P actor s'"
  using seg run en
proof (induct arbitrary: s' rule: tso_indep_seg.induct)
  case nil
  then show ?case by simp
next
  case (cons q actor P s u)
  have step: "tso_step P q s = Some (tso_exec P q s)"
    by (rule tso_enabled_step_exec[OF cons.hyps(2)])
  have run_tail: "tso_run P (tso_exec P q s) u = Some s'"
    using cons.prems step by simp
  have ind: "tso_independent P s q actor" using cons.hyps by simp
  have en_after: "tso_enabled P actor (tso_exec P q s)"
    by (rule tso_enabled_after[OF ind step cons.prems(2)])
  show ?case by (rule cons.hyps(6)[OF run_tail en_after])
qed

text \<open>
  Если отрезок независим от актора, актор разрешён, отрезок
  исполним и после него исполним хвост, начинающийся с этого актора,
  то последовательность «отрезок, актор, хвост» эквивалентна
  последовательности «актор, отрезок, хвост». Доказательство
  последовательно переставляет актор через каждый шаг отрезка.
\<close>

lemma tso_indep_seg_commute:
  assumes seg: "tso_indep_seg P s actor u"
    and en: "tso_enabled P actor s"
    and run_u: "tso_run P s u = Some su"
    and run_tail: "tso_run P su (actor # v) = Some sf"
  shows "tso_trace_equiv P s (u @ actor # v) (actor # u @ v)"
proof -
  have gen: "\<forall>s su. tso_indep_seg P s actor u \<longrightarrow> tso_enabled P actor s \<longrightarrow>
      tso_run P s u = Some su \<longrightarrow>
      tso_run P su (actor # v) = Some sf \<longrightarrow>
      tso_trace_equiv P s (u @ actor # v) (actor # u @ v)"
  proof (induct u)
    case Nil
    show ?case by (auto simp: tso_trace_equiv_refl)
  next
    case (Cons q u)
    show ?case
    proof (intro allI impI)
      fix s su
      assume seg: "tso_indep_seg P s actor (q # u)"
        and en: "tso_enabled P actor s"
        and run_u: "tso_run P s (q # u) = Some su"
        and run_tail: "tso_run P su (actor # v) = Some sf"
      have qp: "q \<noteq> actor" and enq: "tso_enabled P q s"
        and en_actor: "tso_enabled P actor s"
        and indq: "tso_independent P s q actor"
        and seg_tail: "tso_indep_seg P (tso_exec P q s) actor u"
        using seg by (auto elim: tso_indep_seg.cases)
      have step_q: "tso_step P q s = Some (tso_exec P q s)"
        by (rule tso_enabled_step_exec[OF enq])
      have run_tail_u: "tso_run P (tso_exec P q s) u = Some su"
        using run_u step_q by simp
      have en_after: "tso_enabled P actor (tso_exec P q s)"
        by (rule tso_enabled_after[OF indq step_q en])
      have ih: "tso_trace_equiv P (tso_exec P q s) (u @ actor # v) (actor # u @ v)"
        using Cons.hyps seg_tail en_after run_tail_u run_tail by blast
      have left: "tso_trace_equiv P s (q # u @ actor # v) (q # actor # u @ v)"
        by (rule tso_trace_equiv_cons[OF step_q ih])
      have swap: "tso_adjacent_swap P s (q # actor # u @ v) (actor # q # u @ v)"
      proof -
        have raw: "tso_adjacent_swap P s ([] @ [q, actor] @ (u @ v))
            ([] @ [actor, q] @ (u @ v))"
        proof (rule tso_adjacent_swap.swap)
          show "tso_run P s [] = Some s" by simp
          show "tso_independent P s q actor" by (rule indq)
          show "tso_enabled P q s" by (rule enq)
          show "tso_enabled P actor s" by (rule en)
        qed
        have eq1: "[] @ [q, actor] @ (u @ v) = q # actor # u @ v" by simp
        have eq2: "[] @ [actor, q] @ (u @ v) = actor # q # u @ v" by simp
        show ?thesis using raw unfolding eq1 eq2 .
      qed
      have mid: "tso_trace_equiv P s (q # actor # u @ v) (actor # q # u @ v)"
        unfolding tso_trace_equiv_def
        by (rule r_into_rtranclp[where r = "tso_adjacent_swap P s", OF swap])
      have "tso_trace_equiv P s (q # u @ actor # v) (actor # q # u @ v)"
        by (rule tso_trace_equiv_trans[OF left mid])
      then show "tso_trace_equiv P s ((q # u) @ actor # v) (actor # (q # u) @ v)"
        by simp
    qed
  qed
  show ?thesis using gen seg en run_u run_tail by blast
qed

text \<open>
  Если актор спит в конце префикса пути и разрешён в конечном
  состоянии, то либо он спал уже в начале и весь префикс независим от
  него, либо на префиксе есть более поздний по рангу актор, после
  которого оставшийся хвост независим от данного актора. Лемма
  объясняет, откуда актор попал в sleep-множество.
\<close>

lemma tso_dfs_prefix_sleep_origin:
  assumes path: "tso_dfs_prefix P s Sleep u"
    and inv: "tso_sleep_enabled P s Sleep"
    and runu: "tso_run P s u = Some s'"
    and insleep: "actor \<in> tso_dfs_sleep_along P s Sleep u"
    and en: "tso_enabled P actor s'"
  shows "(actor \<in> Sleep \<and> tso_enabled P actor s \<and> tso_indep_seg P s actor u) \<or>
         (\<exists>u1 r u2 s1.
            u = u1 @ r # u2 \<and>
            tso_run P s u1 = Some s1 \<and>
            tso_actor_rank P actor < tso_actor_rank P r \<and>
            tso_enabled P actor s1 \<and>
            tso_independent P s1 actor r \<and>
            tso_indep_seg P (tso_exec P r s1) actor u2)"
  using path inv runu insleep en
proof (induct arbitrary: s' rule: tso_dfs_prefix.induct)
  case (nil P s Sleep)
  have "s' = s" using nil.prems by simp
  then have en0: "tso_enabled P actor s" using nil.prems by simp
  have "actor \<in> Sleep" using nil.prems by simp
  then show ?case using en0 by (auto intro: tso_indep_seg.nil)
next
  case (cons P q s Sleep v)
  have enq: "tso_enabled P q s" using cons.hyps by simp
  have step: "tso_step P q s = Some (tso_exec P q s)"
    by (rule tso_enabled_step_exec[OF enq])
  have run_tail: "tso_run P (tso_exec P q s) v = Some s'"
    using cons.prems(2) step by simp
  have child_sleep: "actor \<in> tso_dfs_sleep_along P
      (tso_exec P q s) (tso_sleep_after_choice P s Sleep q) v"
    using cons.prems(3) by simp
  have inv_child: "tso_sleep_enabled P (tso_exec P q s)
      (tso_sleep_after_choice P s Sleep q)"
    by (rule tso_sleep_after_enabled[OF cons.prems(1) enq])
  have ih: "(actor \<in> tso_sleep_after_choice P s Sleep q \<and>
              tso_enabled P actor (tso_exec P q s) \<and>
              tso_indep_seg P (tso_exec P q s) actor v) \<or>
            (\<exists>u1 r u2 s1.
              v = u1 @ r # u2 \<and>
              tso_run P (tso_exec P q s) u1 = Some s1 \<and>
              tso_actor_rank P actor < tso_actor_rank P r \<and>
              tso_enabled P actor s1 \<and>
              tso_independent P s1 actor r \<and>
              tso_indep_seg P (tso_exec P r s1) actor u2)"
    by (rule cons.hyps(5)[OF inv_child run_tail child_sleep cons.prems(4)])
  show ?case
  proof (cases "actor \<in> tso_sleep_after_choice P s Sleep q \<and>
              tso_enabled P actor (tso_exec P q s) \<and>
              tso_indep_seg P (tso_exec P q s) actor v")
    case False
    then obtain u1 r u2 s1 where
      v: "v = u1 @ r # u2" and
      run1: "tso_run P (tso_exec P q s) u1 = Some s1" and
      rank_lt: "tso_actor_rank P actor < tso_actor_rank P r" and
      en1: "tso_enabled P actor s1" and
      indr: "tso_independent P s1 actor r" and
      seg: "tso_indep_seg P (tso_exec P r s1) actor u2"
      using ih by blast
    have "q # v = (q # u1) @ r # u2" using v by simp
    moreover have "tso_run P s (q # u1) = Some s1"
      using step run1 by simp
    ultimately show ?thesis using rank_lt en1 indr seg by blast
  next
    case True
    then have in_child: "actor \<in> tso_sleep_after_choice P s Sleep q"
      and en1: "tso_enabled P actor (tso_exec P q s)"
      and seg_tail: "tso_indep_seg P (tso_exec P q s) actor v"
      by simp_all
    have in_upd: "actor \<in> tso_sleep_update P s q
        (tso_sleep_before P s Sleep (tso_actor_rank P q))"
      using in_child by (simp add: tso_sleep_after_choice_def)
    have in_before: "actor \<in> tso_sleep_before P s Sleep (tso_actor_rank P q)"
      using in_upd tso_sleep_update_subset by blast
    have before_en: "tso_sleep_enabled P s
        (tso_sleep_before P s Sleep (tso_actor_rank P q))"
      by (rule tso_sleep_before_enabled[OF cons.prems(1)])
    have en0: "tso_enabled P actor s"
      using before_en in_before by (auto simp: tso_sleep_enabled_def)
    have has0: "tso_has_action P actor s"
      by (rule tso_enabled_imp_has_action[OF en0])
    have qp: "q \<noteq> actor"
    proof
      assume "q = actor"
      then have "actor \<notin> tso_sleep_update P s q
          (tso_sleep_before P s Sleep (tso_actor_rank P q))"
        using has0 by (simp add: tso_sleep_update_def)
      then show False using in_upd by simp
    qed
    have aq: "actor \<noteq> q" using qp by simp
    have ind: "tso_independent P s actor q"
    proof -
      have "tso_independent P s actor q"
        by (rule tso_sleep_update_independent[OF in_upd has0 aq])
      then show ?thesis .
    qed
    show ?thesis
    proof (cases "actor \<in> Sleep")
      case True
      have seg: "tso_indep_seg P s actor (q # v)"
      proof (rule tso_indep_seg.cons)
        show "q \<noteq> actor" by (rule qp)
        show "tso_enabled P q s" by (rule enq)
        show "tso_enabled P actor s" by (rule en0)
        show "tso_independent P s q actor" by (rule tso_independent_sym[OF ind])
        show "tso_indep_seg P (tso_exec P q s) actor v" by (rule seg_tail)
      qed
      show ?thesis using True en0 seg by blast
    next
      case False
      have rank_lt: "tso_actor_rank P actor < tso_actor_rank P q"
        using in_before False by (auto simp: tso_sleep_before_def)
      have "q # v = [] @ q # v" by simp
      moreover have "tso_run P s [] = Some s" by simp
      ultimately show ?thesis using rank_lt en0 ind seg_tail by blast
    qed
  qed
qed

text \<open>
  Путь поиска исполним. Утверждение следует из исполнимости
  префикса.
\<close>

lemma tso_dfs_path_run:
  assumes "tso_dfs_path P s Sleep w"
  shows "tso_run P s w \<noteq> None"
  by (rule tso_dfs_prefix_run[OF tso_dfs_path_prefix[OF assms]])

text \<open>
  Если составная последовательность максимальна и префикс исполним,
  хвост максимален из состояния после префикса. Лемма переносит
  максимальность на суффикс.
\<close>

lemma tso_maximal_run_append_left:
  assumes "tso_maximal_run P s (u @ v)"
    and "tso_run P s u = Some s'"
  shows "tso_maximal_run P s' v"
  using assms by (auto simp: tso_maximal_run_def tso_run_append)

section \<open>Первый представитель остаётся бодрствующим\<close>

text \<open>
  Если \<open>u @ actor # rest\<close> — первый представитель класса и \<open>u\<close> —
  префикс пути из пустого sleep-множества, то \<open>actor\<close> не спит после
  \<open>u\<close>. Иначе происхождение сна даёт более раннего независимого
  актора, перестановка которого даёт эквивалентную
  лексикографически меньшую максимальную трассу, что противоречит
  выбору первого представителя.
\<close>

lemma tso_dfs_first_awake:
  assumes first: "tso_dfs_first P s0 (u @ actor # rest)"
    and path: "tso_dfs_prefix P s0 {} u"
    and runu: "tso_run P s0 u = Some s"
  shows "actor \<notin> tso_dfs_sleep_along P s0 {} u"
proof
  assume sleep: "actor \<in> tso_dfs_sleep_along P s0 {} u"
  have max: "tso_maximal_run P s0 (u @ actor # rest)"
    using first by (simp add: tso_dfs_first_def)
  have max_tail: "tso_maximal_run P s (actor # rest)"
    by (rule tso_maximal_run_append_left[OF max runu])
  have en: "tso_enabled P actor s" using tso_maximal_run_step[OF max_tail] by simp
  have origin: "(actor \<in> {} \<and> tso_enabled P actor s0 \<and> tso_indep_seg P s0 actor u) \<or>
      (\<exists>u1 r u2 s1.
        u = u1 @ r # u2 \<and>
        tso_run P s0 u1 = Some s1 \<and>
        tso_actor_rank P actor < tso_actor_rank P r \<and>
        tso_enabled P actor s1 \<and>
        tso_independent P s1 actor r \<and>
        tso_indep_seg P (tso_exec P r s1) actor u2)"
    by (rule tso_dfs_prefix_sleep_origin[OF path tso_sleep_enabled_empty runu sleep en])
  have not_init: "actor \<notin> {}" by simp
  obtain u1 r u2 s1 where
    udec: "u = u1 @ r # u2" and
    run1: "tso_run P s0 u1 = Some s1" and
    rank_lt: "tso_actor_rank P actor < tso_actor_rank P r" and
    en1: "tso_enabled P actor s1" and
    ind_ar: "tso_independent P s1 actor r" and
    seg: "tso_indep_seg P (tso_exec P r s1) actor u2"
    using origin not_init by blast
  have max1: "tso_maximal_run P s1 (r # u2 @ actor # rest)"
  proof -
    obtain sf0 where "tso_run P s0 (u @ actor # rest) = Some sf0" and "tso_terminal P sf0"
      using max by (auto simp: tso_maximal_run_def)
    then have "tso_run P s1 (r # u2 @ actor # rest) = Some sf0"
      using run1 udec by (simp add: tso_run_append)
    then show ?thesis using \<open>tso_terminal P sf0\<close> by (simp add: tso_maximal_run_def)
  qed
  have enr: "tso_enabled P r s1" using tso_maximal_run_step[OF max1] by simp
  have step_r: "tso_step P r s1 = Some (tso_exec P r s1)"
    by (rule tso_enabled_step_exec[OF enr])
  have run_u2: "tso_run P (tso_exec P r s1) u2 = Some s"
  proof -
    have "tso_run P s0 (u1 @ r # u2) = Some s" using runu udec by simp
    then have "tso_run P s1 (r # u2) = Some s" using run1 by (simp add: tso_run_append)
    then show ?thesis using step_r by simp
  qed
  obtain sf where run_end: "tso_run P s (actor # rest) = Some sf"
    using max_tail by (auto simp: tso_maximal_run_def)
  have ind_ra: "tso_independent P s1 r actor"
    by (rule tso_independent_sym[OF ind_ar])
  have en_after_r: "tso_enabled P actor (tso_exec P r s1)"
    by (rule tso_enabled_after[OF ind_ra step_r en1])
  have commute: "tso_trace_equiv P (tso_exec P r s1)
      (u2 @ actor # rest) (actor # u2 @ rest)"
    by (rule tso_indep_seg_commute[OF seg en_after_r run_u2 run_end])
  have after_r: "tso_trace_equiv P s1 (r # u2 @ actor # rest) (r # actor # u2 @ rest)"
    by (rule tso_trace_equiv_cons[OF step_r commute])
  have swap: "tso_adjacent_swap P s1 (r # actor # u2 @ rest) (actor # r # u2 @ rest)"
  proof -
    have raw: "tso_adjacent_swap P s1 ([] @ [r, actor] @ (u2 @ rest))
        ([] @ [actor, r] @ (u2 @ rest))"
    proof (rule tso_adjacent_swap.swap)
      show "tso_run P s1 [] = Some s1" by simp
      show "tso_independent P s1 r actor" by (rule ind_ra)
      show "tso_enabled P r s1" by (rule enr)
      show "tso_enabled P actor s1" by (rule en1)
    qed
    have eq1: "[] @ [r, actor] @ (u2 @ rest) = r # actor # u2 @ rest" by simp
    have eq2: "[] @ [actor, r] @ (u2 @ rest) = actor # r # u2 @ rest" by simp
    show ?thesis using raw unfolding eq1 eq2 .
  qed
  have swapped: "tso_trace_equiv P s1 (r # actor # u2 @ rest) (actor # r # u2 @ rest)"
    unfolding tso_trace_equiv_def
    by (rule r_into_rtranclp[where r = "tso_adjacent_swap P s1", OF swap])
  have from_s1: "tso_trace_equiv P s1 (r # u2 @ actor # rest) (actor # r # u2 @ rest)"
    by (rule tso_trace_equiv_trans[OF after_r swapped])
  have whole: "tso_trace_equiv P s0 (u @ actor # rest) (u1 @ actor # r # u2 @ rest)"
  proof -
    have "tso_trace_equiv P s0 (u1 @ (r # u2 @ actor # rest))
        (u1 @ (actor # r # u2 @ rest))"
      by (rule tso_trace_equiv_append_left[OF run1 from_s1])
    then show ?thesis using udec by simp
  qed
  have max_new: "tso_maximal_run P s0 (u1 @ actor # r # u2 @ rest)"
    by (rule tso_trace_equiv_maximal[OF max whole])
  have smaller: "tso_dfs_before P (u1 @ actor # r # u2 @ rest) (u @ actor # rest)"
  proof -
    have "tso_dfs_before P (u1 @ actor # (r # u2 @ rest)) (u1 @ r # (u2 @ actor # rest))"
      by (rule tso_dfs_before_append_same[OF rank_lt])
    then show ?thesis using udec by simp
  qed
  have "tso_trace_equiv P s0 (u @ actor # rest) (u1 @ actor # r # u2 @ rest)"
    by (rule whole)
  then have "\<not> tso_dfs_before P (u1 @ actor # r # u2 @ rest) (u @ actor # rest)"
    using first max_new by (auto simp: tso_dfs_first_def)
  then show False using smaller by simp
qed

text \<open>
  Если \<open>w\<close> — первый представитель и \<open>w = u @ v\<close>, где \<open>u\<close> —
  префикс пути из пустого sleep-множества, то хвост \<open>v\<close> является
  путём поиска из состояния после \<open>u\<close> с накопленным
  sleep-множеством. На каждом шаге очередной актор бодрствует по
  предыдущей лемме, поэтому путь можно продолжить.
\<close>

lemma tso_dfs_first_suffix_path:
  assumes first: "tso_dfs_first P s w"
    and decomp: "w = u @ v"
    and pref: "tso_dfs_prefix P s {} u"
    and runu: "tso_run P s u = Some s0"
  shows "tso_dfs_path P s0 (tso_dfs_sleep_along P s {} u) v"
  using decomp pref runu
proof (induct v arbitrary: u s0)
  case Nil
  have max: "tso_maximal_run P s w" using first by (simp add: tso_dfs_first_def)
  have max0: "tso_maximal_run P s0 []"
    by (rule tso_maximal_run_append_left[OF _ Nil.prems(3)])
      (use max Nil.prems(1) in simp)
  have "tso_terminal P s0" using max0 by (simp add: tso_maximal_run_def)
  then show ?case by (rule tso_dfs_path.nil)
next
  case (Cons actor rest)
  have max: "tso_maximal_run P s w" using first by (simp add: tso_dfs_first_def)
  have max_tail: "tso_maximal_run P s0 (actor # rest)"
    by (rule tso_maximal_run_append_left[OF _ Cons.prems(3)])
      (use max Cons.prems(1) in simp)
  have en: "tso_enabled P actor s0" using tso_maximal_run_step[OF max_tail] by simp
  have awake: "actor \<notin> tso_dfs_sleep_along P s {} u"
    by (rule tso_dfs_first_awake[OF _ Cons.prems(2) Cons.prems(3)])
      (use first Cons.prems(1) in simp)
  have bound: "tso_actor_rank P actor < tso_n_actors P"
    by (rule tso_enabled_imp_rank_bound[OF en])
  have step: "tso_step P actor s0 = Some (tso_exec P actor s0)"
    by (rule tso_enabled_step_exec[OF en])
  have run': "tso_run P s (u @ [actor]) = Some (tso_exec P actor s0)"
    using Cons.prems(3) step by (simp add: tso_run_append)
  have pref': "tso_dfs_prefix P s {} (u @ [actor])"
    by (rule tso_dfs_prefix_snoc[OF Cons.prems(2) Cons.prems(3) en awake bound])
  have w': "w = (u @ [actor]) @ rest" using Cons.prems(1) by simp
  have child: "tso_dfs_path P (tso_exec P actor s0)
      (tso_dfs_sleep_along P s {} (u @ [actor])) rest"
    by (rule Cons.hyps[OF w' pref' run'])
  have sleep_child: "tso_dfs_sleep_along P s {} (u @ [actor]) =
      tso_sleep_after_choice P s0 (tso_dfs_sleep_along P s {} u) actor"
  proof -
    have "tso_dfs_sleep_along P s {} (u @ [actor]) =
        tso_dfs_sleep_along P s0 (tso_dfs_sleep_along P s {} u) [actor]"
      by (rule tso_dfs_sleep_along_append[OF Cons.prems(3)])
    then show ?thesis by simp
  qed
  have child': "tso_dfs_path P (tso_exec P actor s0)
      (tso_sleep_after_choice P s0 (tso_dfs_sleep_along P s {} u) actor) rest"
    using child sleep_child by simp
  show ?case
  proof (rule tso_dfs_path.cons)
    show "tso_enabled P actor s0" by (rule en)
    show "actor \<notin> tso_dfs_sleep_along P s {} u" by (rule awake)
    show "tso_actor_rank P actor < tso_n_actors P" by (rule bound)
    show "tso_dfs_path P (tso_exec P actor s0)
        (tso_sleep_after_choice P s0 (tso_dfs_sleep_along P s {} u) actor) rest"
      by (rule child')
  qed
qed

text \<open>
  Первый представитель класса является путём поиска из пустого
  sleep-множества. Это частный случай предыдущей леммы для пустого
  префикса.
\<close>

lemma tso_dfs_first_is_path:
  assumes first: "tso_dfs_first P s w"
  shows "tso_dfs_path P s {} w"
proof -
  have pref0: "tso_dfs_prefix P s {} []" by (rule tso_dfs_prefix.nil)
  have run0: "tso_run P s [] = Some s" by simp
  have decomp: "w = [] @ w" by simp
  have "tso_dfs_path P s (tso_dfs_sleep_along P s {} []) w"
    by (rule tso_dfs_first_suffix_path[OF first decomp pref0 run0])
  then show ?thesis by simp
qed

section \<open>Покрытие классов Мазуркевича\<close>

text \<open>
  Для любого максимального прогона, длина которого не превосходит
  топлива, поиск со sleep-множествами из пустого sleep-множества
  находит эквивалентную трассу. Доказательство берёт первый
  представитель класса, показывает, что он является путём поиска, и
  заключает, что путь принадлежит результату обхода.
\<close>

theorem tso_sleep_explore_covers:
  assumes max: "tso_maximal_run P s w"
    and fuel: "length w \<le> fuel"
  shows "\<exists>w'. w' \<in> tso_sleep_explore fuel P s {} \<and> tso_trace_equiv P s w w'"
proof -
  obtain w' where first: "tso_dfs_first P s w'" and eqv: "tso_trace_equiv P s w w'"
    using tso_dfs_first_exists[OF max] by blast
  have path: "tso_dfs_path P s {} w'" by (rule tso_dfs_first_is_path[OF first])
  have "length w' = length w" using tso_trace_equiv_length[OF eqv] by simp
  then have len: "length w' \<le> fuel" using fuel by simp
  have mem: "w' \<in> tso_sleep_explore fuel P s {}"
    by (rule tso_dfs_path_explore[OF path len])
  show ?thesis
  proof (rule exI[where x = w'])
    show "w' \<in> tso_sleep_explore fuel P s {} \<and> tso_trace_equiv P s w w'"
      using mem eqv by simp
  qed
qed

text \<open>
  Для программы без переходов достаточно топлива не меньше меры
  состояния: длина максимального прогона ограничена мерой, поэтому
  покрытие следует из предыдущей теоремы.
\<close>

corollary tso_sleep_explore_covers_jump_free:
  assumes jf: "jump_free P"
    and pc: "\<forall>q < n_procs P. tpc_of s q \<le> length (code P q)"
    and fuel: "tso_measure P s \<le> fuel"
    and max: "tso_maximal_run P s w"
  shows "\<exists>w'. w' \<in> tso_sleep_explore fuel P s {} \<and> tso_trace_equiv P s w w'"
proof -
  obtain sf where run: "tso_run P s w = Some sf"
    using max by (auto simp: tso_maximal_run_def)
  have "length w \<le> tso_measure P s"
    by (rule tso_jump_free_run_bounded[OF jf run pc])
  then have "length w \<le> fuel" using fuel by simp
  then show ?thesis by (rule tso_sleep_explore_covers[OF max])
qed

text \<open>
  Для программы без переходов покрытие выполняется из начального
  состояния, если топливо не меньше меры этого состояния. Начальные
  программные счётчики удовлетворяют нужному ограничению.
\<close>

corollary tso_sleep_explore_covers_initial:
  assumes jf: "jump_free P"
    and fuel: "tso_measure P initial_tso_state \<le> fuel"
    and max: "tso_maximal_run P initial_tso_state w"
  shows "\<exists>w'. w' \<in> tso_sleep_explore fuel P initial_tso_state {} \<and>
     tso_trace_equiv P initial_tso_state w w'"
  by (rule tso_sleep_explore_covers_jump_free[OF jf tso_pc_bound_initial fuel max])

end
