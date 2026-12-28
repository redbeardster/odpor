theory Opdr_DporAux
  imports Opdr_DporCover
begin

text \<open>
  Auxiliary lemmas for partial wakeup trees.
  A tree is read through the sequences it covers. Insertion keeps every
  previously covered sequence and adds the inserted one. A covered
  nonempty sequence starts at a root, and its tail is covered by the
  corresponding child. A reversal is a nonempty sequence whose last
  process is the racing actor; when the notdep prefix is nonempty, its
  head is enabled at the ancestor state.
\<close>

text \<open>
  Обзор файла. Дерево пробуждения читается через покрываемые им
  последовательности: вставка сохраняет прежние последовательности и
  добавляет новую, непустая покрытая последовательность начинается с
  корня, а её хвост покрыт соответствующим ребёнком. Затем собраны
  свойства посева и подготовки \<open>wake_ready\<close>: у открытого дерева
  посеянный ребёнок становится листом, а шаг \<open>[p]\<close> покрыт. Для
  обращений гонки показано, что последовательность непуста, при
  непустом независимом префиксе имеет длину не меньше двух, а её
  процессы из префикса встречаются в исходном прогоне. Если префикс
  непуст, голова обращения разрешена в состоянии предка. В конце
  вводится покрытие последовательностями \<open>seq_tree_covers\<close>: каждый
  неотложенный прогон эквивалентен покрытой деревом трассе. Это
  условие сильнее покрытия корнями \<open>tree_covers\<close> и нужно для
  частичных деревьев.
\<close>


section \<open>Покрытие последовательностей деревом\<close>

text \<open>
  Узел покрывает последовательность \<open>p # ps\<close> тогда и только тогда,
  когда у процесса \<open>p\<close> есть ребёнок, покрывающий хвост \<open>ps\<close>. Это
  развёртка определения \<open>wt_covered\<close> для непустой последовательности.
\<close>
lemma wt_covered_cons_iff:
  "wt_covered (WNode ch) (p # ps) \<longleftrightarrow>
     (\<exists>t. ch p = Some t \<and> wt_covered t ps)"
  by (cases "ch p") simp_all


text \<open>
  Если дерево покрывает непустую последовательность, то голова этой
  последовательности является корнем дерева. У листа корнями считаются
  все процессы, у узла голова должна иметь ребёнка.
\<close>
lemma wt_covered_imp_root:
  assumes nonempty: "seq \<noteq> []" and cov: "wt_covered W seq"
  shows "hd seq \<in> wt_roots W"
proof (cases W)
  case WLeaf
  then show ?thesis by (simp add: wt_roots_def)
next
  case (WNode ch)
  obtain p ps where seq: "seq = p # ps" using nonempty by (cases seq) auto
  have cov': "wt_covered (WNode ch) (p # ps)" using cov WNode seq by simp
  have "ch p \<noteq> None"
  proof (cases "ch p")
    case None
    then show ?thesis using cov' by simp
  next
    case (Some t)
    then show ?thesis by simp
  qed
  then have "p \<in> wt_roots (WNode ch)" by (simp add: wt_roots_def)
  then show ?thesis using WNode seq by simp
qed


text \<open>
  Если дерево покрывает \<open>p # ps\<close>, то дочернее дерево процесса \<open>p\<close>
  покрывает хвост \<open>ps\<close>. Так покрытие целой последовательности
  спускается к продолжению после первого шага.
\<close>
lemma wt_covered_imp_child:
  assumes cov: "wt_covered W (p # ps)"
  shows "wt_covered (wt_child W p) ps"
proof (cases W)
  case WLeaf
  then show ?thesis by simp
next
  case (WNode ch)
  have cov': "wt_covered (WNode ch) (p # ps)" using cov WNode by simp
  show ?thesis
  proof (cases "ch p")
    case None
    then show ?thesis using cov' by simp
  next
    case (Some t)
    have "wt_covered t ps" using cov' Some by simp
    moreover have "wt_child W p = t" using WNode Some by simp
    ultimately show ?thesis by simp
  qed
qed


text \<open>
  Обратное направление: если у узла есть ребёнок процесса \<open>p\<close> и этот
  ребёнок покрывает \<open>ps\<close>, то сам узел покрывает \<open>p # ps\<close>.
\<close>
lemma wt_child_covered_imp:
  assumes node: "W = WNode ch"
    and some: "ch p = Some t"
    and cov: "wt_covered t ps"
  shows "wt_covered W (p # ps)"
  using node some cov by simp


text \<open>
  После вставки последовательности \<open>p # rest\<close> дочернее дерево
  процесса \<open>p\<close> покрывает хвост \<open>rest\<close>. Вставка записывает всю
  последовательность, поэтому хвост оказывается в ребёнке головы.
\<close>
lemma wt_insert_covers_child_tail:
  assumes seq: "seq = p # rest"
  shows "wt_covered (wt_child (wt_insert seq W) p) rest"
proof -
  have cov: "wt_covered (wt_insert seq W) seq"
    by (rule wt_covered_insert)
  have cov': "wt_covered (wt_insert seq W) (p # rest)"
    using cov seq by simp
  show ?thesis by (rule wt_covered_imp_child[OF cov'])
qed


text \<open>
  Вставка последовательности сохраняет покрытие всех ранее покрытых
  последовательностей. Дерево только расширяется.
\<close>
lemma wt_insert_preserves_covered:
  assumes "wt_covered W seq'"
  shows "wt_covered (wt_insert seq W) seq'"
  by (rule wt_covered_insert_mono[OF assms])


text \<open>
  Пакетная вставка гонок \<open>insert_races_at\<close> сохраняет покрытие любой
  ранее покрытой последовательности. Каждая локальная вставка
  сохраняет покрытие, а негоночные элементы список не меняют дерево.
\<close>
lemma insert_races_at_preserves_covered:
  assumes cov: "wt_covered W seq"
  shows "wt_covered (insert_races_at d rs W) seq"
  using cov
proof (induct rs arbitrary: W)
  case Nil
  then show ?case by simp
next
  case (Cons r rs)
  have step: "wt_covered (if fst r = d then wt_insert (snd r) W else W) seq"
  proof (cases "fst r = d")
    case True
    then show ?thesis using Cons.prems by (simp add: wt_covered_insert_mono)
  next
    case False
    then show ?thesis using Cons.prems by simp
  qed
  have "wt_covered (insert_races_at d rs
      (if fst r = d then wt_insert (snd r) W else W)) seq"
    by (rule Cons.hyps[OF step])
  then show ?case by simp
qed


text \<open>
  Если в списке гонок есть пара \<open>(d, seq)\<close>, то после
  \<open>insert_races_at d\<close> дерево покрывает \<open>seq\<close>. Локальная гонка
  действительно записывается в текущий узел.
\<close>
lemma insert_races_at_covers_local:
  assumes mem: "(d, seq) \<in> set rs"
  shows "wt_covered (insert_races_at d rs W) seq"
  using mem
proof (induct rs arbitrary: W)
  case Nil
  then show ?case by simp
next
  case (Cons r rs)
  show ?case
  proof (cases "r = (d, seq)")
    case True
    have step: "wt_covered (wt_insert seq W) seq"
      by (rule wt_covered_insert)
    have kept: "wt_covered (insert_races_at d rs (wt_insert seq W)) seq"
      by (rule insert_races_at_preserves_covered[OF step])
    have "fst r = d" using True by simp
    then show ?thesis using kept True by simp
  next
    case False
    have mem': "(d, seq) \<in> set rs"
    proof -
      have "(d, seq) = r \<or> (d, seq) \<in> set rs"
        using Cons.prems by simp
      then show ?thesis
      proof
        assume "(d, seq) = r"
        then have "r = (d, seq)" by simp
        then show ?thesis using False by simp
      next
        assume "(d, seq) \<in> set rs"
        then show ?thesis .
      qed
    qed
    show ?thesis
    proof (cases "fst r = d")
      case True
      have "wt_covered (insert_races_at d rs (wt_insert (snd r) W)) seq"
        by (rule Cons.hyps[OF mem'])
      then show ?thesis using True by simp
    next
      case False
      have "wt_covered (insert_races_at d rs W) seq"
        by (rule Cons.hyps[OF mem'])
      then show ?thesis using False by simp
    qed
  qed
qed


text \<open>
  После удаления спящих корней узел покрывает непустую
  последовательность тогда и только тогда, когда её голова не спит и
  исходный узел покрывал эту последовательность. Сон отсекает ветви,
  которые поиск и так не должен начинать.
\<close>
lemma wt_remove_sleeping_node_covered_iff:
  assumes nonempty: "seq \<noteq> []"
  shows "wt_covered (wt_remove_sleeping Sleep (WNode ch)) seq \<longleftrightarrow>
     hd seq \<notin> Sleep \<and> wt_covered (WNode ch) seq"
proof -
  obtain p ps where seq: "seq = p # ps" using nonempty by (cases seq) auto
  show ?thesis
  proof (cases "p \<in> Sleep")
    case True
    then show ?thesis using seq by simp
  next
    case False
    show ?thesis
    proof (cases "ch p")
      case None
      then show ?thesis using seq False by simp
    next
      case (Some t)
      then show ?thesis using seq False by simp
    qed
  qed
qed


section \<open>Посев открытого дерева и листья детей\<close>

text \<open>
  Если дерево открыто, то после вставки одиночной последовательности
  \<open>[p]\<close> ребёнок процесса \<open>p\<close> становится листом. У открытого узла
  ребёнка ещё не было, а вставка пустого хвоста закрывает его листом.
\<close>
lemma wt_insert_singleton_child_leaf:
  assumes openW: "wt_open W"
  shows "wt_child (wt_insert [p] W) p = WLeaf"
proof (cases W)
  case WLeaf
  then show ?thesis by simp
next
  case (WNode ch)
  have none: "ch p = None" using openW WNode by simp
  have "wt_insert [] wt_empty = WLeaf" by (simp add: wt_empty_def)
  then show ?thesis using WNode none by simp
qed


text \<open>Вставка пустой последовательности в любое дерево даёт лист.\<close>
lemma wt_insert_nil_always_leaf:
  "wt_insert [] t = WLeaf"
  by (cases t) simp_all


text \<open>
  Вставка одиночной последовательности \<open>[q]\<close> не меняет ребёнка
  другого процесса \<open>p\<close>. Посев одного корня не затрагивает чужие
  поддеревья.
\<close>
lemma wt_insert_other_child:
  assumes ne: "q \<noteq> p"
  shows "wt_child (wt_insert [q] W) p = wt_child W p"
proof (cases W)
  case WLeaf
  then show ?thesis by simp
next
  case (WNode ch)
  show ?thesis using WNode ne by (cases "ch p") simp_all
qed


text \<open>
  После вставки \<open>[q]\<close> ребёнок процесса \<open>q\<close> всегда лист, даже если
  дерево не было открытым: хвост пуст, поэтому ребёнок закрывается.
\<close>
lemma wt_insert_singleton_makes_leaf:
  "wt_child (wt_insert [q] W) q = WLeaf"
proof (cases W)
  case WLeaf
  then show ?thesis by simp
next
  case (WNode ch)
  have "wt_insert [] (case ch q of None \<Rightarrow> wt_empty | Some t \<Rightarrow> t) = WLeaf"
    by (rule wt_insert_nil_always_leaf)
  then show ?thesis using WNode by simp
qed


text \<open>
  Если ребёнок процесса уже лист, посев любого списка сохраняет это
  свойство. Лист при вставке не меняется, а чужая вставка ребёнка не
  трогает.
\<close>
lemma wt_seed_preserves_leaf_child:
  assumes leaf: "wt_child W p = WLeaf"
  shows "wt_child (wt_seed ps W) p = WLeaf"
  using leaf
proof (induct ps arbitrary: W)
  case Nil
  then show ?case by (simp add: wt_seed_def)
next
  case (Cons q qs)
  have step: "wt_child (wt_insert [q] W) p = WLeaf"
  proof (cases "q = p")
    case True
    have "wt_child (wt_insert [q] W) q = WLeaf"
      by (rule wt_insert_singleton_makes_leaf)
    then show ?thesis using True by simp
  next
    case False
    have qp: "q \<noteq> p" using False by simp
    have "wt_child (wt_insert [q] W) p = wt_child W p"
      by (rule wt_insert_other_child[OF qp])
    then show ?thesis using Cons.prems by simp
  qed
  have "wt_child (wt_seed qs (wt_insert [q] W)) p = WLeaf"
    by (rule Cons.hyps[OF step])
  then show ?case by (simp add: wt_seed_def)
qed


text \<open>
  Если у узла ребёнок процесса \<open>p\<close> отсутствует или уже лист, и \<open>p\<close>
  входит в список посева, то после посева ребёнок \<open>p\<close> становится
  листом. Это шаг индукции для посева открытого узла.
\<close>
lemma wt_seed_node_child_leaf:
  assumes ready: "ch p = None \<or> wt_child (WNode ch) p = WLeaf"
    and pin: "p \<in> set ps"
  shows "wt_child (wt_seed ps (WNode ch)) p = WLeaf"
  using ready pin
proof (induct ps arbitrary: ch)
  case Nil
  then show ?case by simp
next
  case (Cons q qs)
  let ?ch' = "ch(q := Some (wt_insert [] (case ch q of None \<Rightarrow> wt_empty | Some t \<Rightarrow> t)))"
  have ins: "wt_insert [q] (WNode ch) = WNode ?ch'" by simp
  show ?case
  proof (cases "p = q")
    case True
    have leaf: "wt_child (wt_insert [q] (WNode ch)) p = WLeaf"
    proof -
      have "wt_child (wt_insert [q] (WNode ch)) q = WLeaf"
        by (rule wt_insert_singleton_makes_leaf)
      then show ?thesis using True by simp
    qed
    have "wt_child (wt_seed qs (wt_insert [q] (WNode ch))) p = WLeaf"
      by (rule wt_seed_preserves_leaf_child[OF leaf])
    then show ?thesis by (simp add: wt_seed_def)
  next
    case False
    have pin': "p \<in> set qs" using Cons.prems(2) False by simp
    have qp: "q \<noteq> p" using False by simp
    have same: "wt_child (wt_insert [q] (WNode ch)) p = wt_child (WNode ch) p"
      by (rule wt_insert_other_child[OF qp])
    have ready': "?ch' p = None \<or> wt_child (WNode ?ch') p = WLeaf"
    proof (cases "ch p")
      case None
      have "?ch' p = None" using qp None by simp
      then show ?thesis by simp
    next
      case (Some t)
      have "wt_child (WNode ch) p = WLeaf" using Cons.prems(1) Some by simp
      then have "wt_child (WNode ?ch') p = WLeaf" using same ins by simp
      then show ?thesis by simp
    qed
    have "wt_child (wt_seed qs (WNode ?ch')) p = WLeaf"
      by (rule Cons.hyps[OF ready' pin'])
    then show ?thesis using ins by (simp add: wt_seed_def)
  qed
qed


text \<open>
  Посев списка в открытое дерево делает листом ребёнка каждого
  посеянного процесса. Поэтому после подготовки открытого дерева
  рекурсия поиска начинается с листа, который покрывает все
  продолжения.
\<close>
lemma wt_seed_open_child_leaf:
  assumes openW: "wt_open W" and pin: "p \<in> set ps"
  shows "wt_child (wt_seed ps W) p = WLeaf"
proof (cases W)
  case WLeaf
  have "wt_seed ps WLeaf = WLeaf" by (rule wt_seed_leaf)
  then show ?thesis using WLeaf by simp
next
  case (WNode ch)
  have none: "ch p = None" using openW WNode by simp
  have ready: "ch p = None \<or> wt_child (WNode ch) p = WLeaf"
    using none by simp
  have "wt_child (wt_seed ps (WNode ch)) p = WLeaf"
    by (rule wt_seed_node_child_leaf[OF ready pin])
  then show ?thesis using WNode by simp
qed


text \<open>
  Если исходное дерево открыто, процесс разрешён и не спит, то после
  \<open>wake_ready\<close> его ребёнок — лист. Подготовка сначала удаляет спящих,
  затем сеет бодрствующие разрешённые процессы.
\<close>
lemma wake_ready_open_child_leaf:
  assumes openW: "wt_open W"
    and en: "enabled P p s"
    and awake: "p \<notin> Sleep"
  shows "wt_child (wake_ready P s Sleep W) p = WLeaf"
proof -
  have open': "wt_open (wt_remove_sleeping Sleep W)"
    by (rule wt_remove_sleeping_open[OF openW])
  have ready: "wake_ready P s Sleep W =
      wt_seed (wake_seed_list P s Sleep) (wt_remove_sleeping Sleep W)"
    using open' by (simp add: wake_ready_def)
  have pin: "p \<in> set (wake_seed_list P s Sleep)"
    using en awake wake_seed_list_set by simp
  have "wt_child (wt_seed (wake_seed_list P s Sleep)
      (wt_remove_sleeping Sleep W)) p = WLeaf"
    by (rule wt_seed_open_child_leaf[OF open' pin])
  then show ?thesis using ready by simp
qed


text \<open>
  При тех же условиях подготовленное дерево покрывает одношаговую
  последовательность \<open>[p]\<close>. Посев записывает каждый такой процесс
  как корень с листовым ребёнком.
\<close>
lemma wake_ready_open_covers_step:
  assumes openW: "wt_open W"
    and en: "enabled P p s"
    and awake: "p \<notin> Sleep"
  shows "wt_covered (wake_ready P s Sleep W) [p]"
proof -
  have open': "wt_open (wt_remove_sleeping Sleep W)"
    by (rule wt_remove_sleeping_open[OF openW])
  have ready: "wake_ready P s Sleep W =
      wt_seed (wake_seed_list P s Sleep) (wt_remove_sleeping Sleep W)"
    using open' by (simp add: wake_ready_def)
  have pin: "p \<in> set (wake_seed_list P s Sleep)"
    using en awake wake_seed_list_set by simp
  have "wt_covered (wt_seed (wake_seed_list P s Sleep)
      (wt_remove_sleeping Sleep W)) [p]"
    by (rule wt_seed_covers[OF pin])
  then show ?thesis using ready by simp
qed


text \<open>
  Подготовка \<open>wake_ready\<close> сохраняет покрытие последовательности, если
  последовательность пуста или её голова не спит. Сначала покрытие
  переживает удаление спящих, затем посев, если дерево открыто.
\<close>
lemma wake_ready_preserves_covered:
  assumes cov: "wt_covered W seq"
    and awake: "seq = [] \<or> hd seq \<notin> Sleep"
  shows "wt_covered (wake_ready P s Sleep W) seq"
proof -
  have rem: "wt_covered (wt_remove_sleeping Sleep W) seq"
    by (rule wt_covered_remove_sleeping[OF cov awake])
  show ?thesis
  proof (cases "wt_open (wt_remove_sleeping Sleep W)")
    case True
    have ready: "wake_ready P s Sleep W =
        wt_seed (wake_seed_list P s Sleep) (wt_remove_sleeping Sleep W)"
      using True by (simp add: wake_ready_def)
    have "wt_covered (wt_seed (wake_seed_list P s Sleep)
        (wt_remove_sleeping Sleep W)) seq"
      by (rule wt_seed_preserves[OF rem])
    then show ?thesis using ready by simp
  next
    case False
    have ready: "wake_ready P s Sleep W = wt_remove_sleeping Sleep W"
      using False by (simp add: wake_ready_def)
    then show ?thesis using rem ready by simp
  qed
qed


section \<open>Форма последовательности обращения гонки\<close>

text \<open>
  Последовательность обращения непуста, поэтому у неё есть голова и
  хвост. Это позволяет говорить о первом процессе обращения.
\<close>
lemma reversal_seq_hd_exists:
  "\<exists>p rest. reversal_seq es i q = p # rest"
  using reversal_seq_nonempty[of es i q] by (cases "reversal_seq es i q") auto


text \<open>
  Если список независимых индексов непуст, длина обращения не меньше
  двух: к процессам префикса добавляется гоняющийся процесс.
\<close>
lemma reversal_seq_length_ge_two:
  assumes "notdep_indices es i \<noteq> []"
  shows "2 \<le> length (reversal_seq es i q)"
proof -
  have len: "length (reversal_seq es i q) = Suc (length (notdep_indices es i))"
    by (rule reversal_seq_length_Suc)
  have pos: "length (notdep_indices es i) \<noteq> 0" using assms by simp
  have "Suc 0 \<le> length (notdep_indices es i)"
    using pos by (cases "notdep_indices es i") simp_all
  then show ?thesis using len by simp
qed


text \<open>
  Если обращение записано как \<open>p # rest\<close> и имеет длину не меньше
  двух, то хвост \<open>rest\<close> непуст. Такой хвост и делает дочернее дерево
  частичным после вставки.
\<close>
lemma reversal_seq_tail_nonempty:
  assumes seq: "reversal_seq es i q = p # rest"
    and two: "2 \<le> length (reversal_seq es i q)"
  shows "rest \<noteq> []"
  using seq two by auto


text \<open>
  Процесс события с независимым индексом совпадает с процессом на той
  же позиции исходного прогона. Воспроизведение сохраняет номера
  процессов.
\<close>
lemma reversal_notdep_pid:
  assumes r0: "replay0 P s w = Some es"
    and kin: "k \<in> set (notdep_indices es i)"
  shows "ev_pid (es ! k) = w ! k"
proof -
  have bounds: "i < k \<and> k < length es \<and> \<not> hb es i k"
    by (rule notdep_indices_bounds[OF kin])
  have k_es: "k < length es" using bounds by simp
  have len: "length es = length w" by (rule replay0_length[OF r0])
  have kw: "k < length w" using k_es len by simp
  show ?thesis by (rule replay0_nth_pid[OF r0 kw])
qed


text \<open>
  Все процессы префикса обращения, то есть \<open>butlast\<close> последовательности,
  встречаются в исходном прогоне. Префикс состоит из процессов более
  поздних независимых событий этой же трассы.
\<close>
lemma reversal_seq_pids:
  assumes r0: "replay0 P s w = Some es"
  shows "set (butlast (reversal_seq es i q)) \<subseteq> set w"
proof (rule subsetI)
  fix p
  assume pin: "p \<in> set (butlast (reversal_seq es i q))"
  have pref: "butlast (reversal_seq es i q) =
      map (\<lambda>k. ev_pid (es ! k)) (notdep_indices es i)"
    by (simp add: reversal_seq_def)
  have "p \<in> set (map (\<lambda>k. ev_pid (es ! k)) (notdep_indices es i))"
    using pin pref by simp
  then obtain k where kin: "k \<in> set (notdep_indices es i)"
    and pid: "p = ev_pid (es ! k)"
    by auto
  have "ev_pid (es ! k) = w ! k"
    by (rule reversal_notdep_pid[OF r0 kin])
  have bounds: "i < k \<and> k < length es \<and> \<not> hb es i k"
    by (rule notdep_indices_bounds[OF kin])
  have len: "length es = length w" by (rule replay0_length[OF r0])
  have "k < length w" using bounds len by simp
  then have "w ! k \<in> set w" by simp
  then show "p \<in> set w" using pid \<open>ev_pid (es ! k) = w ! k\<close> by simp
qed


text \<open>
  Если независимый префикс непуст, обращение имеет длину не меньше
  двух, и выполнены обычные условия гонки, то голова обращения
  разрешена в состоянии предка после префикса \<open>take i w\<close>. Условие
  \<open>notdep_indices \<noteq> []\<close> позволяет применить общую лемму
  \<open>reversal_head_enabled_before\<close> без отдельной проверки операции
  мьютекса.
\<close>
lemma reversal_head_enabled_long:
  assumes r0: "replay0 P s0 w = Some es"
    and nr: "next_race es i q a"
    and run_w: "run P s0 w = Some sf"
    and en_q: "enabled P q sf"
    and np_q: "next_op P q sf = Some a"
    and head: "reversal_seq es i q = p # rest"
    and two: "2 \<le> length (reversal_seq es i q)"
  shows "\<exists>spre. run P s0 (take i w) = Some spre \<and> enabled P p spre"
proof -
  have nd: "notdep_indices es i \<noteq> []"
  proof
    assume empty: "notdep_indices es i = []"
    have "length (reversal_seq es i q) = 1"
      by (rule reversal_length_one_if_notdep_nil[OF empty])
    then show False using two by simp
  qed
  have ready: "notdep_indices es i \<noteq> [] \<or> \<not> mutex_operation a"
    using nd by simp
  show ?thesis
    by (rule reversal_head_enabled_before[OF r0 nr run_w en_q np_q head ready])
qed


text \<open>
  После вставки последовательности обращения дерево покрывает эту
  последовательность. Это частный случай покрытия вставленной
  последовательности.
\<close>
lemma reversal_insert_covers:
  shows "wt_covered (wt_insert (reversal_seq es i q) W) (reversal_seq es i q)"
  by (rule wt_covered_insert)


text \<open>
  Если обращение начинается с процесса \<open>p\<close>, то после вставки ребёнок
  \<open>p\<close> покрывает хвост обращения. Продолжение после первого шага
  обращения записано в дочернем дереве.
\<close>
lemma reversal_insert_covers_tail:
  assumes seq: "reversal_seq es i q = p # rest"
  shows "wt_covered (wt_child (wt_insert (reversal_seq es i q) W) p) rest"
  by (rule wt_insert_covers_child_tail[OF seq])


section \<open>Покрытие дерева последовательностями\<close>

text \<open>
  Дерево покрывает состояние последовательностями, если каждый
  непустой прогон либо отложен сном, либо эквивалентен непустой
  трассе, которая начинается с бодрствующего процесса и целиком
  покрыта деревом. В отличие от \<open>tree_covers\<close>, здесь требуется не
  только стартовый корень, но и покрытие всей последовательности.
  Это условие нужно для частичных деревьев, где корень есть, а
  продолжения ограничены.
\<close>
definition seq_tree_covers ::
  "program \<Rightarrow> state \<Rightarrow> pid set \<Rightarrow> wtree \<Rightarrow> bool" where
  "seq_tree_covers P s Sleep W \<longleftrightarrow>
     (\<forall>w. run P s w \<noteq> None \<longrightarrow> w \<noteq> [] \<longrightarrow>
        sleep_postponed P s Sleep w \<or>
        (\<exists>w'. trace_equiv P s w w' \<and> w' \<noteq> [] \<and>
           hd w' \<notin> Sleep \<and> wt_covered W w'))"


text \<open>
  Покрытие последовательностями влечёт покрытие корнями
  \<open>tree_covers\<close>. Голова покрытой трассы является бодрствующим
  корнем и разрешена, потому что эквивалентный прогон успешен.
\<close>
lemma seq_tree_covers_imp_tree_covers:
  assumes cov: "seq_tree_covers P s Sleep W"
  shows "tree_covers P s Sleep W"
proof -
  have rem: "remaining_source P s Sleep (awake_roots P s Sleep W)"
  proof (unfold remaining_source_def, intro allI impI)
    fix w
    assume run: "run P s w \<noteq> None" and nonempty: "w \<noteq> []"
    have "sleep_postponed P s Sleep w \<or>
        (\<exists>w'. trace_equiv P s w w' \<and> w' \<noteq> [] \<and>
           hd w' \<notin> Sleep \<and> wt_covered W w')"
      using cov run nonempty by (simp add: seq_tree_covers_def)
    then show "sleep_postponed P s Sleep w \<or>
        (\<exists>p\<in>awake_roots P s Sleep W. p \<notin> Sleep \<and>
           (\<exists>w'. trace_equiv P s w w' \<and> w' \<noteq> [] \<and> hd w' = p))"
    proof
      assume "sleep_postponed P s Sleep w"
      then show ?thesis by simp
    next
      assume "\<exists>w'. trace_equiv P s w w' \<and> w' \<noteq> [] \<and>
          hd w' \<notin> Sleep \<and> wt_covered W w'"
      then obtain w' where eqv: "trace_equiv P s w w'"
        and w'ne: "w' \<noteq> []" and awake: "hd w' \<notin> Sleep"
        and covered: "wt_covered W w'"
        by blast
      have root: "hd w' \<in> wt_roots W"
        by (rule wt_covered_imp_root[OF w'ne covered])
      obtain sf where runw: "run P s w = Some sf" using run by auto
      obtain sf' where runw': "run P s w' = Some sf'"
        using trace_equiv_same_outcome[OF eqv runw] by auto
      obtain p ps where w': "w' = p # ps" using w'ne by (cases w') auto
      have en: "enabled P p s"
        using runw' w' by (simp add: run_nonempty_hd_enabled)
      have hdp: "hd w' = p" using w' by simp
      have pin: "p \<in> awake_roots P s Sleep W"
        using root en awake hdp by (simp add: awake_roots_def)
      have exw: "\<exists>w''. trace_equiv P s w w'' \<and> w'' \<noteq> [] \<and> hd w'' = p"
      proof (rule exI[where x = w'])
        show "trace_equiv P s w w' \<and> w' \<noteq> [] \<and> hd w' = p"
          using eqv w'ne hdp by simp
      qed
      show ?thesis using pin awake hdp exw by blast
    qed
  qed
  show ?thesis using rem by (simp add: tree_covers_def)
qed


text \<open>
  Вставка последовательности сохраняет покрытие последовательностями:
  ранее покрытые трассы остаются покрытыми.
\<close>
lemma seq_tree_covers_insert:
  assumes cov: "seq_tree_covers P s Sleep W"
  shows "seq_tree_covers P s Sleep (wt_insert seq W)"
proof (unfold seq_tree_covers_def, intro allI impI)
  fix w
  assume run: "run P s w \<noteq> None" and nonempty: "w \<noteq> []"
  have "sleep_postponed P s Sleep w \<or>
      (\<exists>w'. trace_equiv P s w w' \<and> w' \<noteq> [] \<and>
         hd w' \<notin> Sleep \<and> wt_covered W w')"
    using cov run nonempty by (simp add: seq_tree_covers_def)
  then show "sleep_postponed P s Sleep w \<or>
      (\<exists>w'. trace_equiv P s w w' \<and> w' \<noteq> [] \<and>
         hd w' \<notin> Sleep \<and> wt_covered (wt_insert seq W) w')"
  proof
    assume "sleep_postponed P s Sleep w"
    then show ?thesis by simp
  next
    assume "\<exists>w'. trace_equiv P s w w' \<and> w' \<noteq> [] \<and>
        hd w' \<notin> Sleep \<and> wt_covered W w'"
    then obtain w' where eqv: "trace_equiv P s w w'"
      and w'ne: "w' \<noteq> []" and awake: "hd w' \<notin> Sleep"
      and covered: "wt_covered W w'"
      by blast
    have "wt_covered (wt_insert seq W) w'"
      by (rule wt_insert_preserves_covered[OF covered])
    then show ?thesis using eqv w'ne awake by blast
  qed
qed


text \<open>
  Пакетная вставка гонок сохраняет покрытие последовательностями по
  той же причине: покрытие прежних последовательностей не теряется.
\<close>
lemma seq_tree_covers_insert_races:
  assumes cov: "seq_tree_covers P s Sleep W"
  shows "seq_tree_covers P s Sleep (insert_races_at d rs W)"
proof (unfold seq_tree_covers_def, intro allI impI)
  fix w
  assume run: "run P s w \<noteq> None" and nonempty: "w \<noteq> []"
  have "sleep_postponed P s Sleep w \<or>
      (\<exists>w'. trace_equiv P s w w' \<and> w' \<noteq> [] \<and>
         hd w' \<notin> Sleep \<and> wt_covered W w')"
    using cov run nonempty by (simp add: seq_tree_covers_def)
  then show "sleep_postponed P s Sleep w \<or>
      (\<exists>w'. trace_equiv P s w w' \<and> w' \<noteq> [] \<and>
         hd w' \<notin> Sleep \<and> wt_covered (insert_races_at d rs W) w')"
  proof
    assume "sleep_postponed P s Sleep w"
    then show ?thesis by simp
  next
    assume "\<exists>w'. trace_equiv P s w w' \<and> w' \<noteq> [] \<and>
        hd w' \<notin> Sleep \<and> wt_covered W w'"
    then obtain w' where eqv: "trace_equiv P s w w'"
      and w'ne: "w' \<noteq> []" and awake: "hd w' \<notin> Sleep"
      and covered: "wt_covered W w'"
      by blast
    have "wt_covered (insert_races_at d rs W) w'"
      by (rule insert_races_at_preserves_covered[OF covered])
    then show ?thesis using eqv w'ne awake by blast
  qed
qed


text \<open>
  Подготовка открытого дерева даёт покрытие последовательностями.
  Если голова прогона спит, прогон отложен; иначе подготовленное
  дерево покрывает весь прогон, потому что ребёнок головы — лист и
  покрывает любой хвост.
\<close>
lemma open_seq_tree_covers:
  assumes openW: "wt_open W"
  shows "seq_tree_covers P s Sleep (wake_ready P s Sleep W)"
proof (unfold seq_tree_covers_def, intro allI impI)
  fix w
  assume run: "run P s w \<noteq> None" and nonempty: "w \<noteq> []"
  obtain p ps where w: "w = p # ps" using nonempty by (cases w) auto
  obtain sf where runp: "run P s (p # ps) = Some sf" using run w by auto
  have en: "enabled P p s" by (rule run_nonempty_hd_enabled[OF runp])
  have eqv: "trace_equiv P s w w" by (rule trace_equiv_refl)
  show "sleep_postponed P s Sleep w \<or>
      (\<exists>w'. trace_equiv P s w w' \<and> w' \<noteq> [] \<and>
         hd w' \<notin> Sleep \<and> wt_covered (wake_ready P s Sleep W) w')"
  proof (cases "p \<in> Sleep")
    case True
    have hdw: "hd w = p" using w by simp
    have "sleep_postponed P s Sleep w"
      by (rule sleep_postponed_hd[OF True nonempty hdw])
    then show ?thesis by simp
  next
    case False
    have cov_step: "wt_covered (wake_ready P s Sleep W) [p]"
      by (rule wake_ready_open_covers_step[OF openW en False])
    have cov_run: "wt_covered (wake_ready P s Sleep W) w"
    proof -
      have leaf: "wt_child (wake_ready P s Sleep W) p = WLeaf"
        by (rule wake_ready_open_child_leaf[OF openW en False])
      have tail: "wt_covered (wt_child (wake_ready P s Sleep W) p) ps"
        using leaf by simp
      have root: "p \<in> wt_roots (wake_ready P s Sleep W)"
        by (rule wake_ready_open_root[OF openW en False])
      show ?thesis
      proof (cases "wake_ready P s Sleep W")
        case WLeaf
        then show ?thesis by simp
      next
        case (WNode ch)
        have "ch p \<noteq> None" using root WNode by (simp add: wt_roots_def)
        then obtain t where chp: "ch p = Some t" by auto
        have "t = WLeaf"
          using WNode chp leaf by simp
        then show ?thesis using WNode chp w tail by simp
      qed
    qed
    have hdw: "hd w = p" using w by simp
    have exw: "\<exists>w'. trace_equiv P s w w' \<and> w' \<noteq> [] \<and>
        hd w' \<notin> Sleep \<and> wt_covered (wake_ready P s Sleep W) w'"
    proof (rule exI[where x = w])
      show "trace_equiv P s w w \<and> w \<noteq> [] \<and>
          hd w \<notin> Sleep \<and> wt_covered (wake_ready P s Sleep W) w"
        using eqv nonempty False hdw cov_run by simp
    qed
    then show ?thesis by simp
  qed
qed

end
