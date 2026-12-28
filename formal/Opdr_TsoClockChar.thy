theory Opdr_TsoClockChar
  imports Opdr_TsoClocks
begin

text \<open>
  TSO vector clocks characterize happens-before.
  A flush merges the clock of its process, and \<open>tso_hb\<close> records that
  every earlier event of the process happens before the flush.
\<close>

text \<open>
  Структура файла. Сначала вводятся последние индексы событий, эпоха чтений
  ресурса и инварианты часов. Затем доказываются свойства этих индексов и
  поведение happens-before и наблюдаемости при добавлении события. После
  этого шаг часов описывается через базовый вектор, и структурный инвариант
  сохраняется при добавлении события. Далее происхождение компонент часов
  даёт направление «видит, значит happens-before». Обратное направление
  и монотонность часов доказываются для программного порядка, сброса и
  конфликта. В конце инвариант поднимается на всё воспроизведение, и
  векторные часы характеризуют happens-before.
\<close>

section \<open>Индексы событий, инварианты и происхождение часов\<close>

text \<open>
  Ранг события равен рангу его актора. По этому числу индексируются
  компоненты векторных часов.
\<close>

definition tso_ev_rank :: "program \<Rightarrow> tso_vc_event \<Rightarrow> nat" where
  "tso_ev_rank P e = tso_actor_rank P (tso_ev_actor e)"

text \<open>
  Индекс последнего события данного ранга в трассе. Если такого события нет,
  результат \<open>None\<close>. Часы ранга в инварианте совпадают с часами этого
  последнего события.
\<close>

definition tso_last_index :: "program \<Rightarrow> tso_vc_event list \<Rightarrow> nat \<Rightarrow> nat option" where
  "tso_last_index P es k =
     (if \<exists>i < length es. tso_ev_rank P (es ! i) = k
      then Some (Max {i. i < length es \<and> tso_ev_rank P (es ! i) = k})
      else None)"

text \<open>
  Индекс последней записи ресурса \<open>r\<close>. Если записей не было, результат
  \<open>None\<close>. Часы записи ресурса в инварианте совпадают с часами этого события.
\<close>

definition tso_last_write_index :: "tso_vc_event list \<Rightarrow> resource \<Rightarrow> nat option" where
  "tso_last_write_index es r =
     (if \<exists>i < length es. tso_ev_res (es ! i) = Some r \<and> tso_ev_write (es ! i)
      then Some (Max {i. i < length es \<and>
                          tso_ev_res (es ! i) = Some r \<and>
                          tso_ev_write (es ! i)})
      else None)"

text \<open>
  Событие \<open>i\<close> является чтением текущей эпохи ресурса \<open>r\<close>: оно обращается к
  \<open>r\<close>, не является записью и произошло после последней записи этого ресурса,
  если такая запись была. Именно эти чтения хранятся в часах чтения ресурса.
\<close>

definition tso_epoch_read :: "tso_vc_event list \<Rightarrow> resource \<Rightarrow> nat \<Rightarrow> bool" where
  "tso_epoch_read es r i \<longleftrightarrow>
     i < length es \<and>
     tso_ev_res (es ! i) = Some r \<and>
     \<not> tso_ev_write (es ! i) \<and>
     (\<forall>j. tso_last_write_index es r = Some j \<longrightarrow> j < i)"

text \<open>
  Часы чтений ресурса: покомпонентный максимум часов всех чтений текущей
  эпохи. Если таких чтений нет, часы нулевые. Это эталон для поля
  \<open>tcs_read\<close> в инварианте.
\<close>

definition tso_last_read_clock :: "tso_vc_event list \<Rightarrow> resource \<Rightarrow> vclock" where
  "tso_last_read_clock es r =
     (\<lambda>q. if \<exists>i. tso_epoch_read es r i
           then Max {tso_ev_vc (es ! i) q | i. tso_epoch_read es r i}
           else 0)"

text \<open>
  Базовый вектор часов актора перед слиянием с ресурсом. Для процесса это
  его текущие часы. Для сброса часы сброса сливаются с часами процесса,
  поэтому сброс наследует happens-before от всех предыдущих событий процесса.
\<close>

definition tso_clock_base ::
  "program \<Rightarrow> tso_clock_state \<Rightarrow> tactor \<Rightarrow> vclock"
where
  "tso_clock_base P C actor =
     (case actor of
        AProc _ \<Rightarrow> tcs_proc C (tso_actor_rank P actor)
      | AFlush p \<Rightarrow> vc_merge (tcs_proc C (tso_actor_rank P actor)) (tcs_proc C p))"

text \<open>
  Полный инвариант часов. Часы рангов, записей и чтений совпадают с
  последними событиями и эпохой чтений. Время события равно его индексу
  плюс один, собственная компонента равна времени. Наблюдаемость совпадает
  с happens-before. Часы монотонны вдоль happens-before и ограничены
  временем события. Акторы допустимы, ресурс никогда не равен \<open>RLocal\<close>,
  запись имеет ресурс, локальное событие ресурса не имеет.
\<close>

definition tso_clock_inv ::
  "program \<Rightarrow> tso_vc_event list \<Rightarrow> tso_clock_state \<Rightarrow> bool"
where
  "tso_clock_inv P es C \<longleftrightarrow>
     (\<forall>k. case tso_last_index P es k of
            None \<Rightarrow> tcs_proc C k = vc_zero
          | Some i \<Rightarrow> tcs_proc C k = tso_ev_vc (es ! i)) \<and>
     (\<forall>r. r \<noteq> RLocal \<longrightarrow>
        (case tso_last_write_index es r of
           None \<Rightarrow> tcs_write C r = vc_zero
         | Some i \<Rightarrow> tcs_write C r = tso_ev_vc (es ! i))) \<and>
     (\<forall>r. r \<noteq> RLocal \<longrightarrow> tcs_read C r = tso_last_read_clock es r) \<and>
     (\<forall>i < length es. tso_ev_vc (es ! i) (tso_ev_rank P (es ! i)) =
        tso_ev_time (es ! i)) \<and>
     (\<forall>i j. i < length es \<longrightarrow> j < length es \<longrightarrow> i < j \<longrightarrow>
        (tso_sees P es j i \<longleftrightarrow> tso_hb es i j)) \<and>
     (\<forall>i < length es. tso_ev_time (es ! i) = Suc i) \<and>
     (\<forall>i j. tso_hb es i j \<longrightarrow> vc_le (tso_ev_vc (es ! i)) (tso_ev_vc (es ! j))) \<and>
     (\<forall>i < length es. \<forall>q. tso_ev_vc (es ! i) q \<le> tso_ev_time (es ! i)) \<and>
     (\<forall>i < length es. tso_actor_pid (tso_ev_actor (es ! i)) < n_procs P) \<and>
     (\<forall>i < length es. tso_ev_res (es ! i) \<noteq> Some RLocal) \<and>
     (\<forall>i < length es. tso_ev_write (es ! i) \<longrightarrow> tso_ev_res (es ! i) \<noteq> None) \<and>
     (\<forall>i < length es. tso_ev_local (es ! i) \<longrightarrow> tso_ev_res (es ! i) = None)"

text \<open>
  Структурная часть инварианта без совпадения наблюдаемости с
  happens-before и без монотонности часов. Её удобно сохранять отдельно,
  а затем доказывать характеризацию и монотонность.
\<close>

definition tso_clock_struct ::
  "program \<Rightarrow> tso_vc_event list \<Rightarrow> tso_clock_state \<Rightarrow> bool"
where
  "tso_clock_struct P es C \<longleftrightarrow>
     (\<forall>k. case tso_last_index P es k of
            None \<Rightarrow> tcs_proc C k = vc_zero
          | Some i \<Rightarrow> tcs_proc C k = tso_ev_vc (es ! i)) \<and>
     (\<forall>r. r \<noteq> RLocal \<longrightarrow>
        (case tso_last_write_index es r of
           None \<Rightarrow> tcs_write C r = vc_zero
         | Some i \<Rightarrow> tcs_write C r = tso_ev_vc (es ! i))) \<and>
     (\<forall>r. r \<noteq> RLocal \<longrightarrow> tcs_read C r = tso_last_read_clock es r) \<and>
     (\<forall>i < length es. tso_ev_vc (es ! i) (tso_ev_rank P (es ! i)) =
        tso_ev_time (es ! i)) \<and>
     (\<forall>i < length es. tso_ev_time (es ! i) = Suc i) \<and>
     (\<forall>i < length es. \<forall>q. tso_ev_vc (es ! i) q \<le> tso_ev_time (es ! i)) \<and>
     (\<forall>i < length es. tso_actor_pid (tso_ev_actor (es ! i)) < n_procs P) \<and>
     (\<forall>i < length es. tso_ev_res (es ! i) \<noteq> Some RLocal) \<and>
     (\<forall>i < length es. tso_ev_write (es ! i) \<longrightarrow> tso_ev_res (es ! i) \<noteq> None) \<and>
     (\<forall>i < length es. tso_ev_local (es ! i) \<longrightarrow> tso_ev_res (es ! i) = None)"

text \<open>
  Происхождение компонент часов. Если компонента \<open>q\<close> часов события \<open>i\<close>
  ненулевая, то существует событие \<open>m\<close> не позже \<open>i\<close> того же ранга \<open>q\<close>,
  чьё время равно этой компоненте, и либо \<open>m = i\<close>, либо \<open>m\<close> happens-before
  \<open>i\<close>. Это объясняет, откуда в часах появилось ненулевое значение.
\<close>

definition tso_clock_origin :: "program \<Rightarrow> tso_vc_event list \<Rightarrow> bool" where
  "tso_clock_origin P es \<longleftrightarrow>
     (\<forall>i < length es. \<forall>q.
        tso_ev_vc (es ! i) q = 0 \<or>
        (\<exists>m. m < length es \<and> m \<le> i \<and>
             tso_ev_rank P (es ! m) = q \<and>
             tso_ev_time (es ! m) = tso_ev_vc (es ! i) q \<and>
             (m = i \<or> tso_hb es m i)))"

text \<open>
  Полный инвариант влечёт структурный: достаточно отбросить два пункта о
  наблюдаемости и монотонности.
\<close>

lemma tso_clock_inv_imp_struct:
  "tso_clock_inv P es C \<Longrightarrow> tso_clock_struct P es C"
  unfolding tso_clock_inv_def tso_clock_struct_def by blast

text \<open>
  Индексация старого события не меняется после добавления нового в конец
  списка.
\<close>

lemma tso_nth_append_old:
  "i < length es \<Longrightarrow> (es @ [e]) ! i = es ! i"
  by (simp add: nth_append)

text \<open>
  Для допустимых акторов равенство рангов влечёт равенство акторов. Ранг
  однозначно определяет процесс или сброс.
\<close>

lemma tso_rank_inj_event:
  assumes "tso_actor_pid (tso_ev_actor e1) < n_procs P"
    and "tso_actor_pid (tso_ev_actor e2) < n_procs P"
    and "tso_ev_rank P e1 = tso_ev_rank P e2"
  shows "tso_ev_actor e1 = tso_ev_actor e2"
  using assms
  by (cases "tso_ev_actor e1"; cases "tso_ev_actor e2")
    (auto simp: tso_ev_rank_def tso_n_actors_def)

text \<open>
  Последний индекс ранга отсутствует тогда и только тогда, когда в трассе
  нет события этого ранга.
\<close>

lemma tso_last_index_none_iff:
  "tso_last_index P es k = None \<longleftrightarrow>
     \<not> (\<exists>i < length es. tso_ev_rank P (es ! i) = k)"
  by (simp add: tso_last_index_def)

text \<open>
  Если последний индекс ранга равен \<open>i\<close>, то \<open>i\<close> лежит в трассе, событие
  имеет этот ранг, и все другие события того же ранга имеют меньший или
  равный индекс.
\<close>

lemma tso_last_index_someD:
  assumes "tso_last_index P es k = Some i"
  shows "i < length es \<and> tso_ev_rank P (es ! i) = k \<and>
         (\<forall>j < length es. tso_ev_rank P (es ! j) = k \<longrightarrow> j \<le> i)"
proof -
  have ex: "\<exists>m < length es. tso_ev_rank P (es ! m) = k"
    using assms by (auto simp: tso_last_index_def split: if_splits)
  have i_eq: "i = Max {m. m < length es \<and> tso_ev_rank P (es ! m) = k}"
    using assms ex by (simp add: tso_last_index_def)
  have fin: "finite {m. m < length es \<and> tso_ev_rank P (es ! m) = k}" by simp
  have nonempty: "{m. m < length es \<and> tso_ev_rank P (es ! m) = k} \<noteq> {}"
    using ex by auto
  have max_in: "Max {m. m < length es \<and> tso_ev_rank P (es ! m) = k}
      \<in> {m. m < length es \<and> tso_ev_rank P (es ! m) = k}"
    using fin nonempty by (rule Max_in)
  have "i \<in> {m. m < length es \<and> tso_ev_rank P (es ! m) = k}"
    using i_eq max_in by simp
  moreover have "\<forall>j < length es. tso_ev_rank P (es ! j) = k \<longrightarrow> j \<le> i"
    using i_eq fin nonempty by (auto intro: Max_ge)
  ultimately show ?thesis by auto
qed

text \<open>
  Последняя запись ресурса отсутствует тогда и только тогда, когда в трассе
  нет записи этого ресурса.
\<close>

lemma tso_last_write_none_iff:
  "tso_last_write_index es r = None \<longleftrightarrow>
     \<not> (\<exists>i < length es. tso_ev_res (es ! i) = Some r \<and> tso_ev_write (es ! i))"
  by (auto simp: tso_last_write_index_def)

text \<open>
  Если последняя запись ресурса имеет индекс \<open>i\<close>, то это действительно
  запись данного ресурса, и все другие такие записи имеют меньший или
  равный индекс.
\<close>

lemma tso_last_write_someD:
  assumes "tso_last_write_index es r = Some i"
  shows "i < length es \<and> tso_ev_res (es ! i) = Some r \<and> tso_ev_write (es ! i) \<and>
         (\<forall>j < length es.
            tso_ev_res (es ! j) = Some r \<and> tso_ev_write (es ! j) \<longrightarrow> j \<le> i)"
proof -
  have ex: "\<exists>m < length es. tso_ev_res (es ! m) = Some r \<and> tso_ev_write (es ! m)"
    using assms by (auto simp: tso_last_write_index_def split: if_splits)
  have i_eq: "i = Max {m. m < length es \<and>
      tso_ev_res (es ! m) = Some r \<and> tso_ev_write (es ! m)}"
    using assms ex by (simp add: tso_last_write_index_def)
  have fin: "finite {m. m < length es \<and>
      tso_ev_res (es ! m) = Some r \<and> tso_ev_write (es ! m)}" by simp
  have nonempty: "{m. m < length es \<and>
      tso_ev_res (es ! m) = Some r \<and> tso_ev_write (es ! m)} \<noteq> {}"
    using ex by auto
  have max_in: "Max {m. m < length es \<and>
      tso_ev_res (es ! m) = Some r \<and> tso_ev_write (es ! m)}
      \<in> {m. m < length es \<and>
          tso_ev_res (es ! m) = Some r \<and> tso_ev_write (es ! m)}"
    using fin nonempty by (rule Max_in)
  have "i \<in> {m. m < length es \<and>
      tso_ev_res (es ! m) = Some r \<and> tso_ev_write (es ! m)}"
    using i_eq max_in by simp
  moreover have "\<forall>j < length es.
      tso_ev_res (es ! j) = Some r \<and> tso_ev_write (es ! j) \<longrightarrow> j \<le> i"
    using i_eq fin nonempty by (auto intro: Max_ge)
  ultimately show ?thesis by auto
qed

text \<open>
  В пустой трассе нет чтений эпохи.
\<close>

lemma tso_epoch_read_empty: "\<not> tso_epoch_read [] r i"
  by (simp add: tso_epoch_read_def)

text \<open>
  Часы чтений пустой трассы нулевые.
\<close>

lemma tso_last_read_clock_empty: "tso_last_read_clock [] r = vc_zero"
  by (simp add: tso_last_read_clock_def tso_epoch_read_empty vc_zero_def)

text \<open>
  Множество индексов чтений эпохи конечно, потому что все они меньше длины
  трассы. Это нужно, чтобы брать максимум часов.
\<close>

lemma tso_epoch_reads_finite: "finite {i. tso_epoch_read es r i}"
proof -
  have "{i. tso_epoch_read es r i} \<subseteq> {i. i < length es}"
    by (auto simp: tso_epoch_read_def)
  then show ?thesis by (rule finite_subset) simp
qed

text \<open>
  Если чтений эпохи нет, каждая компонента часов чтений равна нулю.
\<close>

lemma tso_last_read_clock_none:
  "\<not> (\<exists>i. tso_epoch_read es r i) \<Longrightarrow> tso_last_read_clock es r q = 0"
  by (simp add: tso_last_read_clock_def)

text \<open>
  Часы любого чтения эпохи не превосходят часов чтений ресурса по каждой
  компоненте.
\<close>

lemma tso_last_read_clock_ge:
  assumes "tso_epoch_read es r i"
  shows "tso_ev_vc (es ! i) q \<le> tso_last_read_clock es r q"
proof -
  let ?S = "{tso_ev_vc (es ! k) q | k. tso_epoch_read es r k}"
  have ex: "\<exists>k. tso_epoch_read es r k" using assms by blast
  have fin: "finite ?S"
  proof -
    have "?S = (\<lambda>k. tso_ev_vc (es ! k) q) ` {k. tso_epoch_read es r k}" by auto
    then show ?thesis using tso_epoch_reads_finite by simp
  qed
  have inS: "tso_ev_vc (es ! i) q \<in> ?S" using assms by auto
  have "tso_last_read_clock es r q = Max ?S"
    unfolding tso_last_read_clock_def using ex by (simp only: if_True)
  then show ?thesis using fin inS by (simp add: Max_ge)
qed

text \<open>
  Если компонента часов чтений положительна, существует чтение эпохи, на
  котором эта компонента достигает максимума. Свидетель нужен, чтобы
  проследить происхождение значения.
\<close>

lemma tso_last_read_clock_witness:
  assumes pos: "tso_last_read_clock es r q > 0"
  shows "\<exists>i. tso_epoch_read es r i \<and>
     tso_ev_vc (es ! i) q = tso_last_read_clock es r q"
proof -
  have ex: "\<exists>i. tso_epoch_read es r i"
  proof (rule ccontr)
    assume "\<not> ?thesis"
    then have "tso_last_read_clock es r q = 0" by (rule tso_last_read_clock_none)
    then show False using pos by simp
  qed
  let ?S = "{tso_ev_vc (es ! k) q | k. tso_epoch_read es r k}"
  have fin: "finite ?S"
  proof -
    have "?S = (\<lambda>k. tso_ev_vc (es ! k) q) ` {k. tso_epoch_read es r k}" by auto
    then show ?thesis using tso_epoch_reads_finite by simp
  qed
  have nonempty: "?S \<noteq> {}" using ex by auto
  have "Max ?S \<in> ?S" using fin nonempty by (rule Max_in)
  moreover have "tso_last_read_clock es r q = Max ?S"
    unfolding tso_last_read_clock_def using ex by (simp only: if_True)
  ultimately show ?thesis by auto
qed

text \<open>
  Пустая трасса с начальными часами удовлетворяет полному инварианту.
\<close>

lemma tso_clock_inv_empty: "tso_clock_inv P [] tso_clock0"
  by (auto simp: tso_clock_inv_def tso_clock0_def tso_last_index_def
        tso_last_write_index_def tso_last_read_clock_empty tso_sees_def
        vc_zero_def dest: tso_hb_bounds)

text \<open>
  Пустая трасса удовлетворяет структурному инварианту.
\<close>

lemma tso_clock_struct_empty: "tso_clock_struct P [] tso_clock0"
  by (rule tso_clock_inv_imp_struct[OF tso_clock_inv_empty])

text \<open>
  Пустая трасса удовлетворяет свойству происхождения: событий нет.
\<close>

lemma tso_clock_origin_empty: "tso_clock_origin P []"
  by (simp add: tso_clock_origin_def)

section \<open>Happens-before и наблюдаемость при добавлении события\<close>

text \<open>
  Если happens-before доказано на трассе с добавленным событием, но оба
  индекса лежат в старой части, то то же отношение верно на старой трассе.
  Доказательство идёт индукцией по правилам \<open>tso_hb\<close>.
\<close>

lemma tso_hb_snoc_old_gen:
  assumes "tso_hb xs i j" and "xs = es @ [e]"
    and "i < length es" and "j < length es"
  shows "tso_hb es i j"
  using assms
proof (induct arbitrary: es e rule: tso_hb.induct)
  case (tso_hb_po i j)
  then show ?case by (auto simp: nth_append intro: tso_hb.tso_hb_po)
next
  case (tso_hb_fl i j p)
  then show ?case by (auto simp: nth_append intro: tso_hb.tso_hb_fl)
next
  case (tso_hb_cf i j)
  then show ?case by (auto simp: nth_append intro: tso_hb.tso_hb_cf)
next
  case (tso_hb_tr i k j)
  have "k < length es"
  proof -
    have "i < k" and "k < j" using tso_hb_tr.hyps tso_hb_bounds by auto
    then show ?thesis using tso_hb_tr.prems by simp
  qed
  then have "tso_hb es i k" using tso_hb_tr by blast
  moreover have "tso_hb es k j" using tso_hb_tr \<open>k < length es\<close> by blast
  ultimately show ?case by (rule tso_hb.tso_hb_tr)
qed

text \<open>
  Частный случай предыдущей леммы: happens-before между двумя старыми
  индексами на расширенной трассе переносится на исходную.
\<close>

lemma tso_hb_snoc_old:
  "tso_hb (es @ [e]) i j \<Longrightarrow> i < length es \<Longrightarrow> j < length es \<Longrightarrow> tso_hb es i j"
  by (rule tso_hb_snoc_old_gen) simp_all

text \<open>
  Для двух старых индексов happens-before на расширенной трассе совпадает
  с happens-before на исходной. Добавление события в конец не меняет
  отношения между уже существующими событиями.
\<close>

lemma tso_hb_snoc_same:
  assumes i: "i < length es" and j: "j < length es"
  shows "tso_hb (es @ [e]) i j \<longleftrightarrow> tso_hb es i j"
proof
  assume "tso_hb (es @ [e]) i j"
  then show "tso_hb es i j" using i j by (rule tso_hb_snoc_old)
next
  assume "tso_hb es i j"
  then show "tso_hb (es @ [e]) i j"
  proof (induct rule: tso_hb.induct)
    case (tso_hb_po i j)
    then show ?case by (auto simp: nth_append intro: tso_hb.tso_hb_po)
  next
    case (tso_hb_fl i j p)
    then show ?case by (auto simp: nth_append intro: tso_hb.tso_hb_fl)
  next
    case (tso_hb_cf i j)
    then show ?case by (auto simp: nth_append intro: tso_hb.tso_hb_cf)
  next
    case (tso_hb_tr i j k)
    then show ?case by (blast intro: tso_hb.tso_hb_tr)
  qed
qed

text \<open>
  Happens-before на исходной трассе сохраняется после добавления события
  в конец.
\<close>

lemma tso_hb_lift_snoc:
  assumes "tso_hb es i j"
  shows "tso_hb (es @ [e]) i j"
proof -
  have bounds: "i < j \<and> j < length es" using assms by (rule tso_hb_bounds)
  then have "i < length es" and "j < length es" by simp_all
  then show ?thesis using assms by (simp add: tso_hb_snoc_same)
qed

text \<open>
  Наблюдаемость между двумя старыми событиями не меняется после добавления
  нового события: часы и времена старых событий те же.
\<close>

lemma tso_sees_snoc_old:
  assumes i: "i < length es" and j: "j < length es"
  shows "tso_sees P (es @ [e]) j i \<longleftrightarrow> tso_sees P es j i"
  using i j by (simp add: tso_sees_def nth_append tso_ev_rank_def)

text \<open>
  Если старое событие принадлежит тому же актору, что и новое, то старое
  happens-before нового по программному порядку.
\<close>

lemma tso_hb_snoc_po_last:
  assumes "i < length es" and "tso_ev_actor (es ! i) = tso_ev_actor e"
  shows "tso_hb (es @ [e]) i (length es)"
proof (rule tso_hb.tso_hb_po)
  show "i < length es" using assms(1) by simp
  show "length es < length (es @ [e])" by simp
  show "tso_ev_actor ((es @ [e]) ! i) = tso_ev_actor ((es @ [e]) ! length es)"
    using assms by (simp add: nth_append)
qed

text \<open>
  Если новое событие — сброс процесса \<open>p\<close>, то каждое более раннее событие
  этого процесса happens-before сброса.
\<close>

lemma tso_hb_snoc_fl_last:
  assumes "i < length es"
    and "tso_ev_actor (es ! i) = AProc p"
    and "tso_ev_actor e = AFlush p"
  shows "tso_hb (es @ [e]) i (length es)"
proof (rule tso_hb.tso_hb_fl)
  show "i < length es" using assms(1) by simp
  show "length es < length (es @ [e])" by simp
  show "tso_ev_actor ((es @ [e]) ! i) = AProc p" using assms by (simp add: nth_append)
  show "tso_ev_actor ((es @ [e]) ! length es) = AFlush p" using assms by simp
qed

text \<open>
  Если старое событие конфликтует с новым, то старое happens-before нового.
\<close>

lemma tso_hb_snoc_cf_last:
  assumes "i < length es" and "tso_ev_conflict (es ! i) e"
  shows "tso_hb (es @ [e]) i (length es)"
proof (rule tso_hb.tso_hb_cf)
  show "i < length es" using assms(1) by simp
  show "length es < length (es @ [e])" by simp
  show "tso_ev_conflict ((es @ [e]) ! i) ((es @ [e]) ! length es)"
    using assms by (simp add: nth_append)
qed

text \<open>
  Прямое happens-before к новому событию: достаточно программного порядка,
  связи процесса со своим сбросом или конфликта.
\<close>

lemma tso_direct_hb_last:
  assumes i: "i < length es"
    and direct: "tso_ev_actor (es ! i) = tso_ev_actor e \<or>
      ((\<exists>p. tso_ev_actor (es ! i) = AProc p \<and> tso_ev_actor e = AFlush p)) \<or>
      tso_ev_conflict (es ! i) e"
  shows "tso_hb (es @ [e]) i (length es)"
  using direct
proof (elim disjE)
  assume "tso_ev_actor (es ! i) = tso_ev_actor e"
  then show ?thesis by (rule tso_hb_snoc_po_last[OF i])
next
  assume "\<exists>p. tso_ev_actor (es ! i) = AProc p \<and> tso_ev_actor e = AFlush p"
  then obtain p where "tso_ev_actor (es ! i) = AProc p" and "tso_ev_actor e = AFlush p"
    by blast
  then show ?thesis by (rule tso_hb_snoc_fl_last[OF i])
next
  assume "tso_ev_conflict (es ! i) e"
  then show ?thesis by (rule tso_hb_snoc_cf_last[OF i])
qed

text \<open>
  Если старое событие happens-before нового, то либо это прямая связь, либо
  есть промежуточное старое событие, которое happens-before нового напрямую.
  Лемма раскладывает транзитивное замыкание для шага характеризации.
\<close>

lemma tso_hb_snoc_into_last:
  assumes hb: "tso_hb (es @ [e]) i (length es)" and i: "i < length es"
  shows "tso_ev_actor (es ! i) = tso_ev_actor e \<or>
     (\<exists>p. tso_ev_actor (es ! i) = AProc p \<and> tso_ev_actor e = AFlush p) \<or>
     tso_ev_conflict (es ! i) e \<or>
     (\<exists>j < length es. tso_hb es i j \<and>
        (tso_ev_actor (es ! j) = tso_ev_actor e \<or>
         (\<exists>p. tso_ev_actor (es ! j) = AProc p \<and> tso_ev_actor e = AFlush p) \<or>
         tso_ev_conflict (es ! j) e))"
proof -
  have gen: "\<And>xs i n es e.
      tso_hb xs i n \<Longrightarrow> xs = es @ [e] \<Longrightarrow> n = length es \<Longrightarrow> i < length es \<Longrightarrow>
      tso_ev_actor (es ! i) = tso_ev_actor e \<or>
      (\<exists>p. tso_ev_actor (es ! i) = AProc p \<and> tso_ev_actor e = AFlush p) \<or>
      tso_ev_conflict (es ! i) e \<or>
      (\<exists>j < length es. tso_hb es i j \<and>
         (tso_ev_actor (es ! j) = tso_ev_actor e \<or>
          (\<exists>p. tso_ev_actor (es ! j) = AProc p \<and> tso_ev_actor e = AFlush p) \<or>
          tso_ev_conflict (es ! j) e))"
  proof -
    fix xs i n es e
    assume "tso_hb xs i n" and "xs = es @ [e]" and "n = length es" and "i < length es"
    then show "tso_ev_actor (es ! i) = tso_ev_actor e \<or>
        (\<exists>p. tso_ev_actor (es ! i) = AProc p \<and> tso_ev_actor e = AFlush p) \<or>
        tso_ev_conflict (es ! i) e \<or>
        (\<exists>j < length es. tso_hb es i j \<and>
           (tso_ev_actor (es ! j) = tso_ev_actor e \<or>
            (\<exists>p. tso_ev_actor (es ! j) = AProc p \<and> tso_ev_actor e = AFlush p) \<or>
            tso_ev_conflict (es ! j) e))"
    proof (induct arbitrary: es e rule: tso_hb.induct)
      case (tso_hb_po i j)
      then show ?case by (simp add: nth_append)
    next
      case (tso_hb_fl i j p)
      then show ?case by (auto simp: nth_append)
    next
      case (tso_hb_cf i j)
      then show ?case by (simp add: nth_append)
    next
      case (tso_hb_tr i k j)
      have k_old: "k < length es"
      proof -
        have "i < k" and "k < j" using tso_hb_tr.hyps tso_hb_bounds by auto
        then show ?thesis using tso_hb_tr.prems by simp
      qed
      have "tso_hb es i k" using tso_hb_tr k_old by (blast intro: tso_hb_snoc_old)
      have "tso_ev_actor (es ! k) = tso_ev_actor e \<or>
          (\<exists>p. tso_ev_actor (es ! k) = AProc p \<and> tso_ev_actor e = AFlush p) \<or>
          tso_ev_conflict (es ! k) e \<or>
          (\<exists>j' < length es. tso_hb es k j' \<and>
             (tso_ev_actor (es ! j') = tso_ev_actor e \<or>
              (\<exists>p. tso_ev_actor (es ! j') = AProc p \<and> tso_ev_actor e = AFlush p) \<or>
              tso_ev_conflict (es ! j') e))"
        using tso_hb_tr.hyps k_old tso_hb_tr.prems by blast
      then show ?case
      proof (elim disjE)
        assume "tso_ev_actor (es ! k) = tso_ev_actor e"
        then show ?thesis using \<open>tso_hb es i k\<close> k_old by blast
      next
        assume "\<exists>p. tso_ev_actor (es ! k) = AProc p \<and> tso_ev_actor e = AFlush p"
        then show ?thesis using \<open>tso_hb es i k\<close> k_old by blast
      next
        assume "tso_ev_conflict (es ! k) e"
        then show ?thesis using \<open>tso_hb es i k\<close> k_old by blast
      next
        assume "\<exists>j' < length es. tso_hb es k j' \<and>
            (tso_ev_actor (es ! j') = tso_ev_actor e \<or>
             (\<exists>p. tso_ev_actor (es ! j') = AProc p \<and> tso_ev_actor e = AFlush p) \<or>
             tso_ev_conflict (es ! j') e)"
        then obtain j' where "j' < length es" "tso_hb es k j'"
          "tso_ev_actor (es ! j') = tso_ev_actor e \<or>
           (\<exists>p. tso_ev_actor (es ! j') = AProc p \<and> tso_ev_actor e = AFlush p) \<or>
           tso_ev_conflict (es ! j') e"
          by blast
        then have "tso_hb es i j'" using \<open>tso_hb es i k\<close> by (blast intro: tso_hb.tso_hb_tr)
        then show ?thesis using \<open>j' < length es\<close>
          \<open>tso_ev_actor (es ! j') = tso_ev_actor e \<or>
            (\<exists>p. tso_ev_actor (es ! j') = AProc p \<and> tso_ev_actor e = AFlush p) \<or>
            tso_ev_conflict (es ! j') e\<close>
          by blast
      qed
    qed
  qed
  show ?thesis by (rule gen[OF hb _ _ i]) simp_all
qed

text \<open>
  После добавления события последний индекс его ранга становится индексом
  нового события. Для других рангов последний индекс не меняется.
\<close>

lemma tso_last_index_snoc:
  "tso_last_index P (es @ [e]) k =
     (if tso_ev_rank P e = k then Some (length es) else tso_last_index P es k)"
proof (cases "tso_ev_rank P e = k")
  case True
  have "\<exists>i < length (es @ [e]). tso_ev_rank P ((es @ [e]) ! i) = k"
    using True by (rule_tac x = "length es" in exI) simp
  moreover have "{i. i < length (es @ [e]) \<and> tso_ev_rank P ((es @ [e]) ! i) = k} =
      insert (length es) {i. i < length es \<and> tso_ev_rank P (es ! i) = k}"
    using True by (auto simp: nth_append less_Suc_eq)
  moreover have "Max (insert (length es)
      {i. i < length es \<and> tso_ev_rank P (es ! i) = k}) = length es"
    by (rule Max_eqI) auto
  ultimately show ?thesis using True by (simp add: tso_last_index_def)
next
  case False
  have "{i. i < length (es @ [e]) \<and> tso_ev_rank P ((es @ [e]) ! i) = k} =
      {i. i < length es \<and> tso_ev_rank P (es ! i) = k}"
    using False by (auto simp: nth_append less_Suc_eq)
  then show ?thesis using False by (auto simp: tso_last_index_def)
qed

text \<open>
  Если новое событие — запись ресурса, оно становится последней записью.
  Иначе индекс последней записи не меняется.
\<close>

lemma tso_last_write_snoc:
  "tso_last_write_index (es @ [e]) r =
     (if tso_ev_res e = Some r \<and> tso_ev_write e
      then Some (length es) else tso_last_write_index es r)"
proof (cases "tso_ev_res e = Some r \<and> tso_ev_write e")
  case True
  have "{i. i < length (es @ [e]) \<and>
        tso_ev_res ((es @ [e]) ! i) = Some r \<and>
        tso_ev_write ((es @ [e]) ! i)} =
      insert (length es)
        {i. i < length es \<and>
            tso_ev_res (es ! i) = Some r \<and> tso_ev_write (es ! i)}"
    using True by (auto simp: nth_append less_Suc_eq)
  moreover have "\<exists>i < length (es @ [e]).
      tso_ev_res ((es @ [e]) ! i) = Some r \<and> tso_ev_write ((es @ [e]) ! i)"
    using True by (rule_tac x = "length es" in exI) simp
  moreover have "Max (insert (length es)
      {i. i < length es \<and>
          tso_ev_res (es ! i) = Some r \<and> tso_ev_write (es ! i)}) = length es"
    by (rule Max_eqI) auto
  ultimately show ?thesis using True by (simp add: tso_last_write_index_def)
next
  case False
  have "{i. i < length (es @ [e]) \<and>
        tso_ev_res ((es @ [e]) ! i) = Some r \<and>
        tso_ev_write ((es @ [e]) ! i)} =
      {i. i < length es \<and>
          tso_ev_res (es ! i) = Some r \<and> tso_ev_write (es ! i)}"
    using False by (auto simp: nth_append less_Suc_eq)
  then show ?thesis using False by (auto simp: tso_last_write_index_def)
qed

text \<open>
  Запись ресурса закрывает эпоху: после неё ни одно событие расширенной
  трассы не является чтением текущей эпохи этого ресурса.
\<close>

lemma tso_epoch_read_snoc_write:
  assumes wr: "tso_ev_res e = Some r \<and> tso_ev_write e"
  shows "\<not> tso_epoch_read (es @ [e]) r i"
proof
  assume ep: "tso_epoch_read (es @ [e]) r i"
  have lw: "tso_last_write_index (es @ [e]) r = Some (length es)"
    using wr by (simp add: tso_last_write_snoc)
  have "i < length (es @ [e])" and "length es < i"
    using ep lw by (auto simp: tso_epoch_read_def)
  then show False by simp
qed

text \<open>
  После записи ресурса часы чтений этого ресурса становятся нулевыми.
\<close>

lemma tso_last_read_clock_snoc_write:
  assumes wr: "tso_ev_res e = Some r \<and> tso_ev_write e"
  shows "tso_last_read_clock (es @ [e]) r = vc_zero"
proof -
  have "\<not> (\<exists>i. tso_epoch_read (es @ [e]) r i)"
    using tso_epoch_read_snoc_write[OF wr] by blast
  then show ?thesis by (simp add: tso_last_read_clock_def vc_zero_def)
qed

text \<open>
  Если новое событие не обращается к ресурсу \<open>r\<close>, множество чтений эпохи
  \<open>r\<close> не меняется.
\<close>

lemma tso_epoch_read_snoc_other:
  assumes nr: "tso_ev_res e \<noteq> Some r"
  shows "tso_epoch_read (es @ [e]) r i \<longleftrightarrow> tso_epoch_read es r i"
proof -
  have lw: "tso_last_write_index (es @ [e]) r = tso_last_write_index es r"
    using nr by (simp add: tso_last_write_snoc)
  show ?thesis
  proof (cases "i < length es")
    case True
    then show ?thesis using lw nr by (auto simp: tso_epoch_read_def nth_append)
  next
    case False
    then have "\<not> tso_epoch_read es r i" by (simp add: tso_epoch_read_def)
    moreover have "\<not> tso_epoch_read (es @ [e]) r i"
    proof
      assume "tso_epoch_read (es @ [e]) r i"
      then have "i < length (es @ [e])"
        and "tso_ev_res ((es @ [e]) ! i) = Some r"
        by (auto simp: tso_epoch_read_def)
      then have "i = length es" using False by simp
      then show False using nr \<open>tso_ev_res ((es @ [e]) ! i) = Some r\<close> by simp
    qed
    ultimately show ?thesis by simp
  qed
qed

text \<open>
  Событие другого ресурса не меняет часы чтений ресурса \<open>r\<close>.
\<close>

lemma tso_last_read_clock_snoc_other:
  assumes nr: "tso_ev_res e \<noteq> Some r"
  shows "tso_last_read_clock (es @ [e]) r = tso_last_read_clock es r"
proof (rule ext)
  fix q
  have iff: "\<And>i. tso_epoch_read (es @ [e]) r i \<longleftrightarrow> tso_epoch_read es r i"
    by (rule tso_epoch_read_snoc_other[OF nr])
  show "tso_last_read_clock (es @ [e]) r q = tso_last_read_clock es r q"
  proof (cases "\<exists>i. tso_epoch_read es r i")
    case False
    then have "\<not> (\<exists>i. tso_epoch_read (es @ [e]) r i)" using iff by blast
    then show ?thesis using False by (simp add: tso_last_read_clock_def)
  next
    case True
    then have ex': "\<exists>i. tso_epoch_read (es @ [e]) r i" using iff by blast
    have set_eq: "{tso_ev_vc ((es @ [e]) ! i) q | i. tso_epoch_read (es @ [e]) r i} =
        {tso_ev_vc (es ! i) q | i. tso_epoch_read es r i}"
    proof -
      have old: "\<And>i. tso_epoch_read es r i \<Longrightarrow> i < length es"
        by (simp add: tso_epoch_read_def)
      show ?thesis using iff old by (auto simp: nth_append)
    qed
    show ?thesis
      unfolding tso_last_read_clock_def using True ex' set_eq by simp
  qed
qed

text \<open>
  Чтение ресурса добавляет ровно один новый индекс эпохи: само новое
  событие. Старые чтения эпохи сохраняются.
\<close>

lemma tso_epoch_read_snoc_read:
  assumes rd: "tso_ev_res e = Some r \<and> \<not> tso_ev_write e"
  shows "tso_epoch_read (es @ [e]) r i \<longleftrightarrow> tso_epoch_read es r i \<or> i = length es"
proof -
  have lw: "tso_last_write_index (es @ [e]) r = tso_last_write_index es r"
    using rd by (simp add: tso_last_write_snoc)
  have new: "tso_epoch_read (es @ [e]) r (length es)"
  proof -
    have "length es < length (es @ [e])" by simp
    moreover have "tso_ev_res ((es @ [e]) ! length es) = Some r" using rd by simp
    moreover have "\<not> tso_ev_write ((es @ [e]) ! length es)" using rd by simp
    moreover have "\<forall>j. tso_last_write_index (es @ [e]) r = Some j \<longrightarrow> j < length es"
    proof (intro allI impI)
      fix j assume "tso_last_write_index (es @ [e]) r = Some j"
      then have "tso_last_write_index es r = Some j" using lw by simp
      then show "j < length es" using tso_last_write_someD by simp
    qed
    ultimately show ?thesis by (simp add: tso_epoch_read_def)
  qed
  show ?thesis
  proof (cases "i < length es")
    case True
    then show ?thesis using lw rd by (auto simp: tso_epoch_read_def nth_append)
  next
    case False
    then have "\<not> tso_epoch_read es r i" by (simp add: tso_epoch_read_def)
    show ?thesis
    proof (cases "i = length es")
      case True then show ?thesis using new by simp
    next
      case False
      then have "\<not> i < length (es @ [e])" using \<open>\<not> i < length es\<close> by simp
      then have "\<not> tso_epoch_read (es @ [e]) r i" by (simp add: tso_epoch_read_def)
      then show ?thesis using \<open>\<not> tso_epoch_read es r i\<close> \<open>i \<noteq> length es\<close> by simp
    qed
  qed
qed

text \<open>
  После чтения ресурса часы чтений становятся покомпонентным максимумом
  прежних часов чтений и часов нового события. Это соответствует слиянию
  в шаге часов.
\<close>

lemma tso_last_read_clock_snoc_read:
  assumes rd: "tso_ev_res e = Some r \<and> \<not> tso_ev_write e"
  shows "tso_last_read_clock (es @ [e]) r q =
     max (tso_last_read_clock es r q) (tso_ev_vc e q)"
proof -
  have iff: "\<And>i. tso_epoch_read (es @ [e]) r i \<longleftrightarrow>
      tso_epoch_read es r i \<or> i = length es"
    by (rule tso_epoch_read_snoc_read[OF rd])
  have ex': "\<exists>i. tso_epoch_read (es @ [e]) r i" using iff by blast
  let ?Sold = "{tso_ev_vc (es ! i) q | i. tso_epoch_read es r i}"
  let ?Snew = "{tso_ev_vc ((es @ [e]) ! i) q | i. tso_epoch_read (es @ [e]) r i}"
  have set_eq: "?Snew = insert (tso_ev_vc e q) ?Sold"
  proof -
    have old_lt: "\<And>i. tso_epoch_read es r i \<Longrightarrow> i < length es"
      by (simp add: tso_epoch_read_def)
    have "\<And>i. tso_epoch_read (es @ [e]) r i \<Longrightarrow>
        tso_ev_vc ((es @ [e]) ! i) q = tso_ev_vc e q \<or>
        (\<exists>k. tso_epoch_read es r k \<and>
             tso_ev_vc ((es @ [e]) ! i) q = tso_ev_vc (es ! k) q)"
    proof -
      fix i assume ep: "tso_epoch_read (es @ [e]) r i"
      then have "tso_epoch_read es r i \<or> i = length es" using iff by simp
      then show "tso_ev_vc ((es @ [e]) ! i) q = tso_ev_vc e q \<or>
          (\<exists>k. tso_epoch_read es r k \<and>
               tso_ev_vc ((es @ [e]) ! i) q = tso_ev_vc (es ! k) q)"
      proof
        assume "tso_epoch_read es r i"
        then have "i < length es" by (rule old_lt)
        then show ?thesis using \<open>tso_epoch_read es r i\<close> by (auto simp: nth_append)
      next
        assume "i = length es"
        then show ?thesis by simp
      qed
    qed
    moreover have "tso_ev_vc e q \<in> ?Snew"
    proof -
      have "tso_epoch_read (es @ [e]) r (length es)" using iff by blast
      moreover have "(es @ [e]) ! length es = e" by simp
      ultimately have "\<exists>i. tso_ev_vc e q = tso_ev_vc ((es @ [e]) ! i) q \<and>
          tso_epoch_read (es @ [e]) r i"
        by (rule_tac x = "length es" in exI) simp
      then show ?thesis by blast
    qed
    moreover have "\<And>k. tso_epoch_read es r k \<Longrightarrow> tso_ev_vc (es ! k) q \<in> ?Snew"
    proof -
      fix k assume "tso_epoch_read es r k"
      then have "tso_epoch_read (es @ [e]) r k" using iff by simp
      moreover have "k < length es"
        using \<open>tso_epoch_read es r k\<close> by (simp add: tso_epoch_read_def)
      ultimately show "tso_ev_vc (es ! k) q \<in> ?Snew" by (auto simp: nth_append)
    qed
    ultimately show ?thesis by auto
  qed
  have fin_old: "finite ?Sold"
  proof -
    have "?Sold = (\<lambda>i. tso_ev_vc (es ! i) q) ` {i. tso_epoch_read es r i}" by auto
    then show ?thesis using tso_epoch_reads_finite by simp
  qed
  have fin_new: "finite ?Snew"
  proof -
    have "?Snew = (\<lambda>i. tso_ev_vc ((es @ [e]) ! i) q) ` {i. tso_epoch_read (es @ [e]) r i}"
      by auto
    then show ?thesis using tso_epoch_reads_finite by simp
  qed
  have new_eq: "tso_last_read_clock (es @ [e]) r q = Max ?Snew"
    unfolding tso_last_read_clock_def using ex' by (simp only: if_True)
  show ?thesis
  proof (cases "\<exists>i. tso_epoch_read es r i")
    case False
    then have "tso_last_read_clock es r q = 0" by (simp add: tso_last_read_clock_def)
    moreover have "?Snew = {tso_ev_vc e q}" using set_eq False by auto
    moreover have "Max ?Snew = tso_ev_vc e q"
      using fin_new \<open>?Snew = {tso_ev_vc e q}\<close> by simp
    ultimately show ?thesis using new_eq by simp
  next
    case True
    have old_eq: "tso_last_read_clock es r q = Max ?Sold"
      unfolding tso_last_read_clock_def using True by (simp only: if_True)
    have nonempty: "?Sold \<noteq> {}" using True by auto
    have "Max ?Snew = max (Max ?Sold) (tso_ev_vc e q)"
      using set_eq fin_old nonempty by simp
    then show ?thesis using new_eq old_eq by simp
  qed
qed

section \<open>Развёртка шага часов и проекции инварианта\<close>

text \<open>
  Ресурс шага для часов никогда не равен \<open>RLocal\<close>: локальный ресурс
  отбрасывается определением \<open>tso_step_resource\<close>.
\<close>

lemma tso_step_resource_not_rlocal:
  "tso_step_resource P s actor \<noteq> Some RLocal"
  by (auto simp: tso_step_resource_def split: option.splits resource.splits)

text \<open>
  Локальный шаг не имеет ресурса для часов.
\<close>

lemma tso_step_local_imp_res_none:
  "tso_step_local P s actor \<Longrightarrow> tso_step_resource P s actor = None"
  by (simp add: tso_step_resource_def)

text \<open>
  Шаг-запись для часов всегда имеет ресурс.
\<close>

lemma tso_step_write_imp_res:
  "tso_step_write P s actor \<Longrightarrow> tso_step_resource P s actor \<noteq> None"
  by (simp add: tso_step_write_def)

text \<open>
  Вектор нового события равен тику базового вектора после слияния с часами
  записи и, для записи, с часами чтений. Лемма переписывает
  \<open>tso_clock_step\<close> через \<open>tso_clock_base\<close>.
\<close>

lemma tso_clock_step_vc:
  assumes "tso_clock_step P s actor t C = (C', vc)"
  shows "vc = vc_tick (tso_actor_rank P actor) t
           (let vc_own = tso_clock_base P C actor;
                ropt = tso_step_resource P s actor;
                vc1 = (case ropt of None \<Rightarrow> vc_own
                                  | Some r \<Rightarrow> vc_merge vc_own (tcs_write C r))
            in if tso_step_write P s actor
               then vc_merge vc1 (tcs_read C (the ropt)) else vc1)"
  using assms by (simp add: tso_clock_step_def tso_clock_base_def Let_def prod.inject)

text \<open>
  После шага часов обновляется только компонента ранга актора: туда
  записывается вектор нового события.
\<close>

lemma tso_clock_step_proc:
  assumes "tso_clock_step P s actor t C = (C', vc)"
  shows "tcs_proc C' = (tcs_proc C)(tso_actor_rank P actor := vc)"
proof -
  have "C' = fst (tso_clock_step P s actor t C)" using assms by simp
  then show ?thesis using assms by (simp add: tso_clock_step_def Let_def)
qed

text \<open>
  Часы записи ресурса обновляются новым вектором, только если шаг является
  записью этого ресурса. Иначе таблица записей не меняется.
\<close>

lemma tso_clock_step_write:
  assumes "tso_clock_step P s actor t C = (C', vc)"
  shows "tcs_write C' =
           (if tso_step_write P s actor
            then (tcs_write C)(the (tso_step_resource P s actor) := vc)
            else tcs_write C)"
proof -
  have "C' = fst (tso_clock_step P s actor t C)" using assms by simp
  moreover have "vc = snd (tso_clock_step P s actor t C)" using assms by simp
  ultimately show ?thesis using assms by (simp add: tso_clock_step_def Let_def)
qed

text \<open>
  Часы чтений не меняются, если шага нет ресурса. Запись обнуляет часы
  чтений своего ресурса, чтение сливает их с вектором события.
\<close>

lemma tso_clock_step_read:
  assumes step: "tso_clock_step P s actor t C = (C', vc)"
  shows "tcs_read C' =
           (case tso_step_resource P s actor of
              None \<Rightarrow> tcs_read C
            | Some r \<Rightarrow>
                if tso_step_write P s actor then (tcs_read C)(r := vc_zero)
                else (tcs_read C)(r := vc_merge (tcs_read C r) vc))"
proof -
  have c_eq: "C' = fst (tso_clock_step P s actor t C)" using step by simp
  have vc_eq: "vc = snd (tso_clock_step P s actor t C)" using step by simp
  have snd_eq: "snd (tso_clock_step P s actor t C) =
      vc_tick (tso_actor_rank P actor) t
        (if tso_step_write P s actor
         then vc_merge
                (case tso_step_resource P s actor of
                   None \<Rightarrow> (case actor of
                              AProc _ \<Rightarrow> tcs_proc C (tso_actor_rank P actor)
                            | AFlush p \<Rightarrow> vc_merge (tcs_proc C (tso_actor_rank P actor))
                                                    (tcs_proc C p))
                 | Some r \<Rightarrow> vc_merge
                               (case actor of
                                  AProc _ \<Rightarrow> tcs_proc C (tso_actor_rank P actor)
                                | AFlush p \<Rightarrow> vc_merge (tcs_proc C (tso_actor_rank P actor))
                                                        (tcs_proc C p))
                               (tcs_write C r))
                (tcs_read C (the (tso_step_resource P s actor)))
         else case tso_step_resource P s actor of
                None \<Rightarrow> (case actor of
                           AProc _ \<Rightarrow> tcs_proc C (tso_actor_rank P actor)
                         | AFlush p \<Rightarrow> vc_merge (tcs_proc C (tso_actor_rank P actor))
                                                 (tcs_proc C p))
              | Some r \<Rightarrow> vc_merge
                            (case actor of
                               AProc _ \<Rightarrow> tcs_proc C (tso_actor_rank P actor)
                             | AFlush p \<Rightarrow> vc_merge (tcs_proc C (tso_actor_rank P actor))
                                                     (tcs_proc C p))
                            (tcs_write C r))"
    by (simp add: tso_clock_step_def Let_def)
  have left: "tcs_read (fst (tso_clock_step P s actor t C)) =
      (case tso_step_resource P s actor of
         None \<Rightarrow> tcs_read C
       | Some r \<Rightarrow>
           if tso_step_write P s actor then (tcs_read C)(r := vc_zero)
           else (tcs_read C)(r :=
                  vc_merge (tcs_read C r)
                    (vc_tick (tso_actor_rank P actor) t
                      (if tso_step_write P s actor
                       then vc_merge
                              (case tso_step_resource P s actor of
                                 None \<Rightarrow> (case actor of
                                            AProc _ \<Rightarrow> tcs_proc C (tso_actor_rank P actor)
                                          | AFlush p \<Rightarrow>
                                              vc_merge (tcs_proc C (tso_actor_rank P actor))
                                                       (tcs_proc C p))
                               | Some u \<Rightarrow> vc_merge
                                             (case actor of
                                                AProc _ \<Rightarrow> tcs_proc C (tso_actor_rank P actor)
                                              | AFlush p \<Rightarrow>
                                                  vc_merge (tcs_proc C (tso_actor_rank P actor))
                                                           (tcs_proc C p))
                                             (tcs_write C u))
                              (tcs_read C (the (tso_step_resource P s actor)))
                       else case tso_step_resource P s actor of
                              None \<Rightarrow> (case actor of
                                         AProc _ \<Rightarrow> tcs_proc C (tso_actor_rank P actor)
                                       | AFlush p \<Rightarrow>
                                           vc_merge (tcs_proc C (tso_actor_rank P actor))
                                                    (tcs_proc C p))
                            | Some u \<Rightarrow> vc_merge
                                          (case actor of
                                             AProc _ \<Rightarrow> tcs_proc C (tso_actor_rank P actor)
                                           | AFlush p \<Rightarrow>
                                               vc_merge (tcs_proc C (tso_actor_rank P actor))
                                                        (tcs_proc C p))
                                          (tcs_write C u)))))"
    by (simp add: tso_clock_step_def Let_def)
  have read_fst: "tcs_read (fst (tso_clock_step P s actor t C)) =
      (case tso_step_resource P s actor of
         None \<Rightarrow> tcs_read C
       | Some r \<Rightarrow>
           if tso_step_write P s actor then (tcs_read C)(r := vc_zero)
           else (tcs_read C)(r :=
                  vc_merge (tcs_read C r) (snd (tso_clock_step P s actor t C))))"
    using left by (simp only: snd_eq)
  have "tcs_read C' =
      (case tso_step_resource P s actor of
         None \<Rightarrow> tcs_read C
       | Some r \<Rightarrow>
           if tso_step_write P s actor then (tcs_read C)(r := vc_zero)
           else (tcs_read C)(r :=
                  vc_merge (tcs_read C r) (snd (tso_clock_step P s actor t C))))"
    using c_eq read_fst by simp
  then show ?thesis by (simp only: vc_eq)
qed

text \<open>
  Компонента часов нового события для чужого ранга равна той же компоненте
  вектора до тика: тик меняет только собственный ранг актора.
\<close>

lemma tso_clock_step_vc_other:
  assumes step: "tso_clock_step P s actor t C = (C', vc)"
    and qr: "q \<noteq> tso_actor_rank P actor"
  shows "vc q =
    (let vc_own = tso_clock_base P C actor;
         ropt = tso_step_resource P s actor;
         vc1 = (case ropt of None \<Rightarrow> vc_own
                           | Some r \<Rightarrow> vc_merge vc_own (tcs_write C r))
     in if tso_step_write P s actor then vc_merge vc1 (tcs_read C (the ropt)) else vc1) q"
proof -
  have "vc = snd (tso_clock_step P s actor t C)" using step by simp
  moreover have "snd (tso_clock_step P s actor t C) =
      vc_tick (tso_actor_rank P actor) t
        (let vc_own = tso_clock_base P C actor;
             ropt = tso_step_resource P s actor;
             vc1 = (case ropt of None \<Rightarrow> vc_own
                               | Some r \<Rightarrow> vc_merge vc_own (tcs_write C r))
         in if tso_step_write P s actor then vc_merge vc1 (tcs_read C (the ropt)) else vc1)"
    using step by (simp add: tso_clock_step_vc[OF step])
  ultimately have vc_eq: "vc =
      vc_tick (tso_actor_rank P actor) t
        (let vc_own = tso_clock_base P C actor;
             ropt = tso_step_resource P s actor;
             vc1 = (case ropt of None \<Rightarrow> vc_own
                               | Some r \<Rightarrow> vc_merge vc_own (tcs_write C r))
         in if tso_step_write P s actor then vc_merge vc1 (tcs_read C (the ropt)) else vc1)"
    by simp
  show ?thesis using vc_eq qr by (simp add: vc_tick_other)
qed

text \<open>
  Проекции полного инварианта. Они нужны, чтобы в доказательствах брать
  один пункт инварианта без повторного разбора конъюнкции.
\<close>

text \<open>
  Часы ранга совпадают с часами последнего события этого ранга либо нулевые.
\<close>

lemma tso_clock_inv_proc:
  assumes "tso_clock_inv P es C"
  shows "tcs_proc C k =
    (case tso_last_index P es k of None \<Rightarrow> vc_zero | Some i \<Rightarrow> tso_ev_vc (es ! i))"
proof -
  have allk:
    "\<forall>k. case tso_last_index P es k of
           None \<Rightarrow> tcs_proc C k = vc_zero
         | Some i \<Rightarrow> tcs_proc C k = tso_ev_vc (es ! i)"
    using assms unfolding tso_clock_inv_def by (elim conjE) assumption
  have "case tso_last_index P es k of
          None \<Rightarrow> tcs_proc C k = vc_zero
        | Some i \<Rightarrow> tcs_proc C k = tso_ev_vc (es ! i)"
    using allk by blast
  then show ?thesis by (simp split: option.splits)
qed

text \<open>
  Часы записи ресурса совпадают с часами последней записи либо нулевые.
\<close>

lemma tso_clock_inv_write:
  assumes "tso_clock_inv P es C" and "r \<noteq> RLocal"
  shows "tcs_write C r =
    (case tso_last_write_index es r of None \<Rightarrow> vc_zero | Some i \<Rightarrow> tso_ev_vc (es ! i))"
proof -
  have allr:
    "\<forall>r. r \<noteq> RLocal \<longrightarrow>
       (case tso_last_write_index es r of
          None \<Rightarrow> tcs_write C r = vc_zero
        | Some i \<Rightarrow> tcs_write C r = tso_ev_vc (es ! i))"
    using assms(1) unfolding tso_clock_inv_def by (elim conjE) assumption
  have "case tso_last_write_index es r of
          None \<Rightarrow> tcs_write C r = vc_zero
        | Some i \<Rightarrow> tcs_write C r = tso_ev_vc (es ! i)"
    using allr assms(2) by blast
  then show ?thesis by (simp split: option.splits)
qed

text \<open>
  Часы чтений ресурса совпадают с \<open>tso_last_read_clock\<close>.
\<close>

lemma tso_clock_inv_read:
  assumes "tso_clock_inv P es C" and "r \<noteq> RLocal"
  shows "tcs_read C r = tso_last_read_clock es r"
proof -
  have "\<forall>r. r \<noteq> RLocal \<longrightarrow> tcs_read C r = tso_last_read_clock es r"
    using assms(1) unfolding tso_clock_inv_def by (elim conjE) assumption
  then show ?thesis using assms(2) by blast
qed

text \<open>
  Время события равно его индексу плюс один.
\<close>

lemma tso_clock_inv_time:
  assumes "tso_clock_inv P es C" and "i < length es"
  shows "tso_ev_time (es ! i) = Suc i"
proof -
  have "\<forall>i < length es. tso_ev_time (es ! i) = Suc i"
    using assms(1) unfolding tso_clock_inv_def by (elim conjE) assumption
  then show ?thesis using assms(2) by blast
qed

text \<open>
  Собственная компонента часов события равна его времени.
\<close>

lemma tso_clock_inv_rank:
  assumes "tso_clock_inv P es C" and "i < length es"
  shows "tso_ev_vc (es ! i) (tso_ev_rank P (es ! i)) = tso_ev_time (es ! i)"
proof -
  have "\<forall>i < length es. tso_ev_vc (es ! i) (tso_ev_rank P (es ! i)) = tso_ev_time (es ! i)"
    using assms(1) unfolding tso_clock_inv_def by (elim conjE) assumption
  then show ?thesis using assms(2) by blast
qed

text \<open>
  Для двух событий полного инварианта наблюдаемость совпадает с
  happens-before. Это и есть характеризация внутри инварианта.
\<close>

lemma tso_clock_inv_sees:
  assumes "tso_clock_inv P es C" and "i < length es" and "j < length es" and "i < j"
  shows "tso_sees P es j i \<longleftrightarrow> tso_hb es i j"
proof -
  have "\<forall>i j. i < length es \<longrightarrow> j < length es \<longrightarrow> i < j \<longrightarrow>
      (tso_sees P es j i \<longleftrightarrow> tso_hb es i j)"
    using assms(1) unfolding tso_clock_inv_def by (elim conjE) assumption
  then show ?thesis using assms(2-4) by blast
qed

text \<open>
  Часы монотонны вдоль happens-before: вектор более раннего события
  покомпонентно не превосходит вектор более позднего.
\<close>

lemma tso_clock_inv_mono:
  assumes "tso_clock_inv P es C" and "tso_hb es i j"
  shows "vc_le (tso_ev_vc (es ! i)) (tso_ev_vc (es ! j))"
proof -
  have "\<forall>i j. tso_hb es i j \<longrightarrow> vc_le (tso_ev_vc (es ! i)) (tso_ev_vc (es ! j))"
    using assms(1) unfolding tso_clock_inv_def by (elim conjE) assumption
  then show ?thesis using assms(2) by blast
qed

text \<open>
  Каждая компонента часов события не превосходит времени этого события.
\<close>

lemma tso_clock_inv_bound:
  assumes "tso_clock_inv P es C" and "i < length es"
  shows "tso_ev_vc (es ! i) q \<le> tso_ev_time (es ! i)"
proof -
  have "\<forall>i < length es. \<forall>q. tso_ev_vc (es ! i) q \<le> tso_ev_time (es ! i)"
    using assms(1) unfolding tso_clock_inv_def by (elim conjE) assumption
  then show ?thesis using assms(2) by blast
qed

text \<open>
  Актор каждого события инварианта принадлежит программе.
\<close>

lemma tso_clock_inv_pid:
  assumes "tso_clock_inv P es C" and "i < length es"
  shows "tso_actor_pid (tso_ev_actor (es ! i)) < n_procs P"
proof -
  have "\<forall>i < length es. tso_actor_pid (tso_ev_actor (es ! i)) < n_procs P"
    using assms(1) unfolding tso_clock_inv_def by (elim conjE) assumption
  then show ?thesis using assms(2) by blast
qed

text \<open>
  Проекции структурного инварианта. Они повторяют соответствующие пункты
  полного инварианта и используются, пока характеризация ещё не доказана.
\<close>

text \<open>
  Часы ранга в структурном инварианте совпадают с последним событием ранга.
\<close>

lemma tso_clock_struct_proc:
  assumes "tso_clock_struct P es C"
  shows "tcs_proc C k =
    (case tso_last_index P es k of None \<Rightarrow> vc_zero | Some i \<Rightarrow> tso_ev_vc (es ! i))"
proof -
  have allk:
    "\<forall>k. case tso_last_index P es k of
           None \<Rightarrow> tcs_proc C k = vc_zero
         | Some i \<Rightarrow> tcs_proc C k = tso_ev_vc (es ! i)"
    using assms unfolding tso_clock_struct_def by (elim conjE) assumption
  have "case tso_last_index P es k of
          None \<Rightarrow> tcs_proc C k = vc_zero
        | Some i \<Rightarrow> tcs_proc C k = tso_ev_vc (es ! i)"
    using allk by blast
  then show ?thesis by (simp split: option.splits)
qed

text \<open>
  Часы записи ресурса в структурном инварианте совпадают с последней записью.
\<close>

lemma tso_clock_struct_write:
  assumes "tso_clock_struct P es C" and "r \<noteq> RLocal"
  shows "tcs_write C r =
    (case tso_last_write_index es r of None \<Rightarrow> vc_zero | Some i \<Rightarrow> tso_ev_vc (es ! i))"
proof -
  have allr:
    "\<forall>r. r \<noteq> RLocal \<longrightarrow>
       (case tso_last_write_index es r of
          None \<Rightarrow> tcs_write C r = vc_zero
        | Some i \<Rightarrow> tcs_write C r = tso_ev_vc (es ! i))"
    using assms(1) unfolding tso_clock_struct_def by (elim conjE) assumption
  have "case tso_last_write_index es r of
          None \<Rightarrow> tcs_write C r = vc_zero
        | Some i \<Rightarrow> tcs_write C r = tso_ev_vc (es ! i)"
    using allr assms(2) by blast
  then show ?thesis by (simp split: option.splits)
qed

text \<open>
  Часы чтений ресурса в структурном инварианте совпадают с часами эпохи.
\<close>

lemma tso_clock_struct_read:
  assumes "tso_clock_struct P es C" and "r \<noteq> RLocal"
  shows "tcs_read C r = tso_last_read_clock es r"
proof -
  have "\<forall>r. r \<noteq> RLocal \<longrightarrow> tcs_read C r = tso_last_read_clock es r"
    using assms(1) unfolding tso_clock_struct_def by (elim conjE) assumption
  then show ?thesis using assms(2) by blast
qed

text \<open>
  Время события в структурном инварианте равно индексу плюс один.
\<close>

lemma tso_clock_struct_time:
  assumes "tso_clock_struct P es C" and "i < length es"
  shows "tso_ev_time (es ! i) = Suc i"
proof -
  have "\<forall>i < length es. tso_ev_time (es ! i) = Suc i"
    using assms(1) unfolding tso_clock_struct_def by (elim conjE) assumption
  then show ?thesis using assms(2) by blast
qed

text \<open>
  Собственная компонента часов события в структурном инварианте равна времени.
\<close>

lemma tso_clock_struct_rank:
  assumes "tso_clock_struct P es C" and "i < length es"
  shows "tso_ev_vc (es ! i) (tso_ev_rank P (es ! i)) = tso_ev_time (es ! i)"
proof -
  have "\<forall>i < length es. tso_ev_vc (es ! i) (tso_ev_rank P (es ! i)) = tso_ev_time (es ! i)"
    using assms(1) unfolding tso_clock_struct_def by (elim conjE) assumption
  then show ?thesis using assms(2) by blast
qed

text \<open>
  Компоненты часов события в структурном инварианте ограничены временем.
\<close>

lemma tso_clock_struct_bound:
  assumes "tso_clock_struct P es C" and "i < length es"
  shows "tso_ev_vc (es ! i) q \<le> tso_ev_time (es ! i)"
proof -
  have "\<forall>i < length es. \<forall>q. tso_ev_vc (es ! i) q \<le> tso_ev_time (es ! i)"
    using assms(1) unfolding tso_clock_struct_def by (elim conjE) assumption
  then show ?thesis using assms(2) by blast
qed

text \<open>
  Актор события структурного инварианта принадлежит программе.
\<close>

lemma tso_clock_struct_pid:
  assumes "tso_clock_struct P es C" and "i < length es"
  shows "tso_actor_pid (tso_ev_actor (es ! i)) < n_procs P"
proof -
  have "\<forall>i < length es. tso_actor_pid (tso_ev_actor (es ! i)) < n_procs P"
    using assms(1) unfolding tso_clock_struct_def by (elim conjE) assumption
  then show ?thesis using assms(2) by blast
qed

text \<open>
  Ресурс события структурного инварианта не равен \<open>RLocal\<close>.
\<close>

lemma tso_clock_struct_res:
  assumes "tso_clock_struct P es C" and "i < length es"
  shows "tso_ev_res (es ! i) \<noteq> Some RLocal"
proof -
  have "\<forall>i < length es. tso_ev_res (es ! i) \<noteq> Some RLocal"
    using assms(1) unfolding tso_clock_struct_def by (elim conjE) assumption
  then show ?thesis using assms(2) by blast
qed

text \<open>
  Запись в структурном инварианте имеет ресурс.
\<close>

lemma tso_clock_struct_write_res:
  assumes "tso_clock_struct P es C" and "i < length es" and "tso_ev_write (es ! i)"
  shows "tso_ev_res (es ! i) \<noteq> None"
proof -
  have "\<forall>i < length es. tso_ev_write (es ! i) \<longrightarrow> tso_ev_res (es ! i) \<noteq> None"
    using assms(1) unfolding tso_clock_struct_def by (elim conjE) assumption
  then show ?thesis using assms(2-3) by blast
qed

text \<open>
  Локальное событие структурного инварианта не имеет ресурса.
\<close>

lemma tso_clock_struct_local_res:
  assumes "tso_clock_struct P es C" and "i < length es" and "tso_ev_local (es ! i)"
  shows "tso_ev_res (es ! i) = None"
proof -
  have "\<forall>i < length es. tso_ev_local (es ! i) \<longrightarrow> tso_ev_res (es ! i) = None"
    using assms(1) unfolding tso_clock_struct_def by (elim conjE) assumption
  then show ?thesis using assms(2-3) by blast
qed

section \<open>Сохранение структурного инварианта\<close>

text \<open>
  После шага часов часы чтений ресурса совпадают с часами эпохи расширенной
  трассы. Разбираются три случая: запись ресурса, чтение ресурса и событие
  другого ресурса.
\<close>

lemma tso_clock_read_snoc:
  assumes inv: "tso_clock_struct P es C"
    and step: "tso_clock_step P s actor (Suc (length es)) C = (C', vc)"
    and e_def: "e = TsoVcEvent actor (tso_step_local P s actor)
                      (tso_step_resource P s actor) (tso_step_write P s actor)
                      (Suc (length es)) vc"
    and r: "r \<noteq> RLocal"
  shows "tcs_read C' r = tso_last_read_clock (es @ [e]) r"
proof (rule ext)
  fix q
  have read': "tcs_read C' =
      (case tso_step_resource P s actor of
         None \<Rightarrow> tcs_read C
       | Some u \<Rightarrow>
           if tso_step_write P s actor then (tcs_read C)(u := vc_zero)
           else (tcs_read C)(u := vc_merge (tcs_read C u) vc))"
    by (rule tso_clock_step_read[OF step])
  have old: "tcs_read C r = tso_last_read_clock es r"
    using inv r by (rule tso_clock_struct_read)
  show "tcs_read C' r q = tso_last_read_clock (es @ [e]) r q"
  proof (cases "tso_step_resource P s actor = Some r \<and> tso_step_write P s actor")
    case wr: True
    then have "tcs_read C' r = vc_zero" using read' r by simp
    moreover have "tso_last_read_clock (es @ [e]) r = vc_zero"
      using wr e_def by (simp add: tso_last_read_clock_snoc_write)
    ultimately show ?thesis by simp
  next
    case not_wr: False
    show ?thesis
    proof (cases "tso_step_resource P s actor = Some r \<and> \<not> tso_step_write P s actor")
      case rd: True
      have "tcs_read C' r = vc_merge (tcs_read C r) vc"
        using read' rd r by simp
      moreover have "tso_last_read_clock (es @ [e]) r q =
            max (tso_last_read_clock es r q) (tso_ev_vc e q)"
        using rd e_def by (simp add: tso_last_read_clock_snoc_read)
      ultimately show ?thesis using old e_def by (simp add: vc_merge_def)
    next
      case other: False
      have same: "tcs_read C' r = tcs_read C r"
      proof (cases "tso_step_resource P s actor")
        case None then show ?thesis using read' by simp
      next
        case (Some u)
        show ?thesis
        proof (cases "tso_step_write P s actor")
          case True
          then have "u \<noteq> r" using not_wr Some by simp
          then show ?thesis using read' Some True by simp
        next
          case False
          then have "u \<noteq> r" using other Some by simp
          then show ?thesis using read' Some False by simp
        qed
      qed
      have res_ne: "tso_ev_res e \<noteq> Some r"
      proof -
        have "tso_step_resource P s actor \<noteq> Some r"
        proof (cases "tso_step_write P s actor")
          case True then show ?thesis using not_wr by blast
        next
          case False then show ?thesis using other by blast
        qed
        then show ?thesis using e_def by simp
      qed
      have "tso_last_read_clock (es @ [e]) r = tso_last_read_clock es r"
        by (rule tso_last_read_clock_snoc_other[OF res_ne])
      then show ?thesis using same old by simp
    qed
  qed
qed

text \<open>
  Если у ранга есть последнее событие, компоненты часов этого ранга не
  превосходят длины трассы.
\<close>

lemma tso_clock_struct_clock_bound:
  assumes inv: "tso_clock_struct P es C"
    and k: "tso_last_index P es rank = Some i"
  shows "tcs_proc C rank q \<le> length es"
proof -
  have i: "i < length es" using k tso_last_index_someD by blast
  have "tcs_proc C rank = tso_ev_vc (es ! i)"
    using inv k by (simp add: tso_clock_struct_proc)
  moreover have "tso_ev_vc (es ! i) q \<le> tso_ev_time (es ! i)"
    using inv i by (rule tso_clock_struct_bound)
  moreover have "tso_ev_time (es ! i) = Suc i"
    using inv i by (rule tso_clock_struct_time)
  ultimately show ?thesis using i by simp
qed

text \<open>
  Компоненты часов любого ранга в структурном инварианте не превосходят
  длины трассы.
\<close>

lemma tso_clock_struct_proc_bound:
  assumes inv: "tso_clock_struct P es C"
  shows "tcs_proc C rank q \<le> length es"
proof (cases "tso_last_index P es rank")
  case None
  then have "tcs_proc C rank = vc_zero" using inv by (simp add: tso_clock_struct_proc)
  then show ?thesis by (simp add: vc_zero_def)
next
  case (Some i)
  then show ?thesis by (rule tso_clock_struct_clock_bound[OF inv])
qed

text \<open>
  Компоненты базового вектора допустимого актора не превосходят длины
  трассы. Для сброса это максимум двух таких оценок.
\<close>

lemma tso_clock_base_bound:
  assumes inv: "tso_clock_struct P es C"
    and bound: "tso_actor_pid actor < n_procs P"
  shows "tso_clock_base P C actor q \<le> length es"
proof (cases actor)
  case (AProc p)
  then show ?thesis using inv by (simp add: tso_clock_base_def tso_clock_struct_proc_bound)
next
  case (AFlush p)
  have "tcs_proc C (tso_actor_rank P actor) q \<le> length es"
    using inv by (rule tso_clock_struct_proc_bound)
  moreover have "tcs_proc C p q \<le> length es"
    using inv by (rule tso_clock_struct_proc_bound)
  ultimately show ?thesis using AFlush by (simp add: tso_clock_base_def vc_merge_def)
qed

text \<open>
  После успешного шага и соответствующего обновления часов структурные
  пункты инварианта выполняются на расширенной трассе. Доказательство
  обновляет последние индексы, времена, границы, допустимость акторов и
  ограничения на ресурс.
\<close>

lemma tso_clock_inv_struct_snoc:
  assumes inv: "tso_clock_struct P es C"
    and step_ok: "tso_step P actor s = Some s'"
    and step: "tso_clock_step P s actor (Suc (length es)) C = (C', vc)"
    and e_def: "e = TsoVcEvent actor (tso_step_local P s actor)
                      (tso_step_resource P s actor) (tso_step_write P s actor)
                      (Suc (length es)) vc"
  shows "(\<forall>k. case tso_last_index P (es @ [e]) k of
            None \<Rightarrow> tcs_proc C' k = vc_zero
          | Some i \<Rightarrow> tcs_proc C' k = tso_ev_vc ((es @ [e]) ! i)) \<and>
         (\<forall>r. r \<noteq> RLocal \<longrightarrow>
            (case tso_last_write_index (es @ [e]) r of
               None \<Rightarrow> tcs_write C' r = vc_zero
             | Some i \<Rightarrow> tcs_write C' r = tso_ev_vc ((es @ [e]) ! i))) \<and>
         (\<forall>r. r \<noteq> RLocal \<longrightarrow> tcs_read C' r = tso_last_read_clock (es @ [e]) r) \<and>
         (\<forall>i < length (es @ [e]).
            tso_ev_vc ((es @ [e]) ! i) (tso_ev_rank P ((es @ [e]) ! i)) =
            tso_ev_time ((es @ [e]) ! i)) \<and>
         (\<forall>i < length (es @ [e]). tso_ev_time ((es @ [e]) ! i) = Suc i) \<and>
         (\<forall>i < length (es @ [e]). \<forall>q.
            tso_ev_vc ((es @ [e]) ! i) q \<le> tso_ev_time ((es @ [e]) ! i)) \<and>
         (\<forall>i < length (es @ [e]).
            tso_actor_pid (tso_ev_actor ((es @ [e]) ! i)) < n_procs P) \<and>
         (\<forall>i < length (es @ [e]). tso_ev_res ((es @ [e]) ! i) \<noteq> Some RLocal) \<and>
         (\<forall>i < length (es @ [e]).
            tso_ev_write ((es @ [e]) ! i) \<longrightarrow> tso_ev_res ((es @ [e]) ! i) \<noteq> None) \<and>
         (\<forall>i < length (es @ [e]).
            tso_ev_local ((es @ [e]) ! i) \<longrightarrow> tso_ev_res ((es @ [e]) ! i) = None)"
proof -
  let ?rank = "tso_actor_rank P actor"
  have pid: "tso_actor_pid actor < n_procs P" by (rule tso_step_actor_bound[OF step_ok])
  have proc': "tcs_proc C' = (tcs_proc C)(?rank := vc)" by (rule tso_clock_step_proc[OF step])
  have write': "tcs_write C' =
      (if tso_step_write P s actor
       then (tcs_write C)(the (tso_step_resource P s actor) := vc)
       else tcs_write C)"
    by (rule tso_clock_step_write[OF step])
  have vc_rank: "vc ?rank = Suc (length es)"
  proof -
    have "snd (tso_clock_step P s actor (Suc (length es)) C) ?rank = Suc (length es)"
      by (rule tso_clock_step_time)
    then show ?thesis using step by simp
  qed
  have rank_e: "tso_ev_rank P e = ?rank" using e_def by (simp add: tso_ev_rank_def)
  have proc_ok:
    "\<forall>k. case tso_last_index P (es @ [e]) k of
           None \<Rightarrow> tcs_proc C' k = vc_zero
         | Some i \<Rightarrow> tcs_proc C' k = tso_ev_vc ((es @ [e]) ! i)"
  proof (intro allI)
    fix k
    show "case tso_last_index P (es @ [e]) k of
            None \<Rightarrow> tcs_proc C' k = vc_zero
          | Some i \<Rightarrow> tcs_proc C' k = tso_ev_vc ((es @ [e]) ! i)"
    proof (cases "k = ?rank")
      case True
      then have "tso_last_index P (es @ [e]) k = Some (length es)"
        by (simp add: tso_last_index_snoc rank_e)
      moreover have "(es @ [e]) ! length es = e" by simp
      ultimately show ?thesis using True proc' e_def by simp
    next
      case False
      then have li: "tso_last_index P (es @ [e]) k = tso_last_index P es k"
        by (simp add: tso_last_index_snoc rank_e)
      have ck: "tcs_proc C' k = tcs_proc C k" using False proc' by simp
      show ?thesis
      proof (cases "tso_last_index P es k")
        case None
        then have "tcs_proc C k = vc_zero" using inv by (simp add: tso_clock_struct_proc)
        then show ?thesis using li None ck by simp
      next
        case (Some i)
        then have i_lt: "i < length es" using tso_last_index_someD by blast
        have "tcs_proc C k = tso_ev_vc (es ! i)"
          using inv Some by (simp add: tso_clock_struct_proc)
        moreover have "(es @ [e]) ! i = es ! i" using i_lt by (simp add: nth_append)
        ultimately show ?thesis using li Some ck by simp
      qed
    qed
  qed
  have write_ok:
    "\<forall>r. r \<noteq> RLocal \<longrightarrow>
       (case tso_last_write_index (es @ [e]) r of
          None \<Rightarrow> tcs_write C' r = vc_zero
        | Some i \<Rightarrow> tcs_write C' r = tso_ev_vc ((es @ [e]) ! i))"
  proof (intro allI impI)
    fix r assume r: "r \<noteq> RLocal"
    show "case tso_last_write_index (es @ [e]) r of
            None \<Rightarrow> tcs_write C' r = vc_zero
          | Some i \<Rightarrow> tcs_write C' r = tso_ev_vc ((es @ [e]) ! i)"
    proof (cases "tso_step_resource P s actor = Some r \<and> tso_step_write P s actor")
      case True
      then have "tso_last_write_index (es @ [e]) r = Some (length es)"
        by (simp add: tso_last_write_snoc e_def)
      moreover have "(es @ [e]) ! length es = e" by simp
      moreover have "tcs_write C' r = vc" using True write' by simp
      ultimately show ?thesis using e_def by simp
    next
      case False
      have nw: "\<not> (tso_ev_res e = Some r \<and> tso_ev_write e)"
        using False e_def by simp
      have lw: "tso_last_write_index (es @ [e]) r = tso_last_write_index es r"
        by (simp add: tso_last_write_snoc nw)
      have cw: "tcs_write C' r = tcs_write C r"
      proof (cases "tso_step_write P s actor")
        case True
        then have some: "tso_step_resource P s actor \<noteq> None"
          by (rule tso_step_write_imp_res)
        then obtain u where u: "tso_step_resource P s actor = Some u" by auto
        have "u \<noteq> r" using False u True by simp
        have "tcs_write C' = (tcs_write C)(u := vc)"
          using write' True u by simp
        then show ?thesis using \<open>u \<noteq> r\<close> by simp
      next
        case False
        then have "tcs_write C' = tcs_write C" using write' by simp
        then show ?thesis by simp
      qed
      show ?thesis
      proof (cases "tso_last_write_index es r")
        case None
        then have "tcs_write C r = vc_zero" using inv r by (simp add: tso_clock_struct_write)
        then show ?thesis using lw None cw by simp
      next
        case (Some i)
        then have i_lt: "i < length es" using tso_last_write_someD by blast
        have "tcs_write C r = tso_ev_vc (es ! i)"
          using inv r Some by (simp add: tso_clock_struct_write)
        moreover have "(es @ [e]) ! i = es ! i" using i_lt by (simp add: nth_append)
        ultimately show ?thesis using lw Some cw by simp
      qed
    qed
  qed
  have read_ok:
    "\<forall>r. r \<noteq> RLocal \<longrightarrow> tcs_read C' r = tso_last_read_clock (es @ [e]) r"
  proof (intro allI impI)
    fix r assume r: "r \<noteq> RLocal"
    show "tcs_read C' r = tso_last_read_clock (es @ [e]) r"
      by (rule tso_clock_read_snoc[OF inv step e_def r])
  qed
  have rank_ok:
    "\<forall>i < length (es @ [e]).
       tso_ev_vc ((es @ [e]) ! i) (tso_ev_rank P ((es @ [e]) ! i)) =
       tso_ev_time ((es @ [e]) ! i)"
  proof (intro allI impI)
    fix i assume i: "i < length (es @ [e])"
    show "tso_ev_vc ((es @ [e]) ! i) (tso_ev_rank P ((es @ [e]) ! i)) =
          tso_ev_time ((es @ [e]) ! i)"
    proof (cases "i < length es")
      case True
      then show ?thesis using inv True by (simp add: tso_clock_struct_rank nth_append)
    next
      case False
      then have "i = length es" using i by simp
      then show ?thesis using e_def vc_rank by (simp add: tso_ev_rank_def)
    qed
  qed
  have time_ok: "\<forall>i < length (es @ [e]). tso_ev_time ((es @ [e]) ! i) = Suc i"
  proof (intro allI impI)
    fix i assume i: "i < length (es @ [e])"
    show "tso_ev_time ((es @ [e]) ! i) = Suc i"
    proof (cases "i < length es")
      case True
      then show ?thesis using inv by (simp add: tso_clock_struct_time nth_append)
    next
      case False
      then have "i = length es" using i by simp
      then show ?thesis using e_def by simp
    qed
  qed
  have wr_le: "\<forall>r q. tso_step_resource P s actor = Some r \<longrightarrow> tcs_write C r q \<le> length es"
  proof (intro allI impI)
    fix r q
    assume res: "tso_step_resource P s actor = Some r"
    have nl: "r \<noteq> RLocal" using res tso_step_resource_not_rlocal by auto
    show "tcs_write C r q \<le> length es"
    proof (cases "tso_last_write_index es r")
      case None
      then have "tcs_write C r = vc_zero" using inv nl by (simp add: tso_clock_struct_write)
      then show ?thesis by (simp add: vc_zero_def)
    next
      case (Some k)
      then have k_lt: "k < length es" using tso_last_write_someD by blast
      have "tcs_write C r = tso_ev_vc (es ! k)"
        using inv nl Some by (simp add: tso_clock_struct_write)
      moreover have "tso_ev_vc (es ! k) q \<le> tso_ev_time (es ! k)"
        using inv k_lt by (rule tso_clock_struct_bound)
      moreover have "tso_ev_time (es ! k) = Suc k"
        using inv k_lt by (rule tso_clock_struct_time)
      ultimately show ?thesis using k_lt by simp
    qed
  qed
  have rd_le: "\<forall>r q. tso_step_resource P s actor = Some r \<longrightarrow> tcs_read C r q \<le> length es"
  proof (intro allI impI)
    fix r q
    assume res: "tso_step_resource P s actor = Some r"
    have nl: "r \<noteq> RLocal" using res tso_step_resource_not_rlocal by auto
    have rd_eq: "tcs_read C r = tso_last_read_clock es r"
      using inv nl by (rule tso_clock_struct_read)
    show "tcs_read C r q \<le> length es"
    proof (cases "\<exists>k. tso_epoch_read es r k")
      case False
      then have "tso_last_read_clock es r q = 0" by (rule tso_last_read_clock_none)
      then show ?thesis using rd_eq by simp
    next
      case True
      let ?S = "{tso_ev_vc (es ! k) q | k. tso_epoch_read es r k}"
      have fin: "finite ?S"
      proof -
        have "?S = (\<lambda>k. tso_ev_vc (es ! k) q) ` {k. tso_epoch_read es r k}" by auto
        then show ?thesis using tso_epoch_reads_finite by simp
      qed
      have nonempty: "?S \<noteq> {}" using True by auto
      have "Max ?S \<in> ?S" using fin nonempty by (rule Max_in)
      then obtain k where ep: "tso_epoch_read es r k" and tk: "Max ?S = tso_ev_vc (es ! k) q"
        by auto
      have k: "k < length es" using ep by (simp add: tso_epoch_read_def)
      have "tso_ev_vc (es ! k) q \<le> tso_ev_time (es ! k)"
        using inv k by (rule tso_clock_struct_bound)
      moreover have "tso_ev_time (es ! k) = Suc k"
        using inv k by (rule tso_clock_struct_time)
      ultimately have "tso_ev_vc (es ! k) q \<le> length es" using k by simp
      moreover have "tso_last_read_clock es r q = Max ?S"
        unfolding tso_last_read_clock_def using True by (simp only: if_True)
      ultimately show ?thesis using rd_eq tk by simp
    qed
  qed
  have vc_bound: "\<forall>q. vc q \<le> Suc (length es)"
  proof
    fix q
    show "vc q \<le> Suc (length es)"
    proof (cases "q = ?rank")
      case True
      then show ?thesis using vc_rank by simp
    next
      case False
      have pre: "vc q =
          (let vc_own = tso_clock_base P C actor;
               ropt = tso_step_resource P s actor;
               vc1 = (case ropt of None \<Rightarrow> vc_own
                                 | Some r \<Rightarrow> vc_merge vc_own (tcs_write C r))
           in if tso_step_write P s actor then vc_merge vc1 (tcs_read C (the ropt)) else vc1) q"
        by (rule tso_clock_step_vc_other[OF step False])
      have own_le: "tso_clock_base P C actor q \<le> length es"
        by (rule tso_clock_base_bound[OF inv pid])
      have "vc q \<le> length es"
      proof (cases "tso_step_resource P s actor")
        case None
        have "\<not> tso_step_write P s actor"
          using None by (auto dest: tso_step_write_imp_res)
        then show ?thesis using pre own_le None by (simp add: Let_def)
      next
        case (Some r)
        then have vc_eq: "vc q =
            (if tso_step_write P s actor
             then vc_merge (vc_merge (tso_clock_base P C actor) (tcs_write C r))
                    (tcs_read C r) q
             else vc_merge (tso_clock_base P C actor) (tcs_write C r) q)"
          using pre by (simp add: Let_def)
        show ?thesis
        proof (cases "tso_step_write P s actor")
          case True
          then have "vc q = max (max (tso_clock_base P C actor q) (tcs_write C r q))
                               (tcs_read C r q)"
            using vc_eq by (simp add: vc_merge_def)
          moreover have "tcs_write C r q \<le> length es" using wr_le Some by blast
          moreover have "tcs_read C r q \<le> length es" using rd_le Some by blast
          ultimately show ?thesis using own_le by simp
        next
          case False
          then have "vc q = max (tso_clock_base P C actor q) (tcs_write C r q)"
            using vc_eq by (simp add: vc_merge_def)
          moreover have "tcs_write C r q \<le> length es" using wr_le Some by blast
          ultimately show ?thesis using own_le by simp
        qed
      qed
      then show ?thesis by simp
    qed
  qed
  have bound_ok:
    "\<forall>i < length (es @ [e]). \<forall>q.
       tso_ev_vc ((es @ [e]) ! i) q \<le> tso_ev_time ((es @ [e]) ! i)"
  proof (intro allI impI allI)
    fix i q assume i: "i < length (es @ [e])"
    show "tso_ev_vc ((es @ [e]) ! i) q \<le> tso_ev_time ((es @ [e]) ! i)"
    proof (cases "i < length es")
      case True
      have "(es @ [e]) ! i = es ! i" using True by (simp add: nth_append)
      moreover have "tso_ev_vc (es ! i) q \<le> tso_ev_time (es ! i)"
        using inv True by (rule tso_clock_struct_bound)
      ultimately show ?thesis by simp
    next
      case False
      then have ie: "i = length es" using i by simp
      have "tso_ev_vc ((es @ [e]) ! i) q = vc q" using ie e_def by simp
      moreover have "tso_ev_time ((es @ [e]) ! i) = Suc (length es)" using ie e_def by simp
      moreover have "vc q \<le> Suc (length es)" using vc_bound by blast
      ultimately show ?thesis by simp
    qed
  qed
  have pid_ok:
    "\<forall>i < length (es @ [e]).
       tso_actor_pid (tso_ev_actor ((es @ [e]) ! i)) < n_procs P"
  proof (intro allI impI)
    fix i assume i: "i < length (es @ [e])"
    show "tso_actor_pid (tso_ev_actor ((es @ [e]) ! i)) < n_procs P"
    proof (cases "i < length es")
      case True
      then show ?thesis using inv by (simp add: tso_clock_struct_pid nth_append)
    next
      case False
      then have "i = length es" using i by simp
      then show ?thesis using e_def pid by simp
    qed
  qed
  have res_ok: "\<forall>i < length (es @ [e]). tso_ev_res ((es @ [e]) ! i) \<noteq> Some RLocal"
  proof (intro allI impI)
    fix i assume i: "i < length (es @ [e])"
    show "tso_ev_res ((es @ [e]) ! i) \<noteq> Some RLocal"
    proof (cases "i < length es")
      case True
      have "\<forall>i < length es. tso_ev_res (es ! i) \<noteq> Some RLocal"
        using inv unfolding tso_clock_struct_def by (elim conjE) assumption
      then show ?thesis using True by (simp add: nth_append)
    next
      case False
      then have "i = length es" using i by simp
      then show ?thesis using e_def tso_step_resource_not_rlocal by simp
    qed
  qed
  have write_res_ok:
    "\<forall>i < length (es @ [e]).
       tso_ev_write ((es @ [e]) ! i) \<longrightarrow> tso_ev_res ((es @ [e]) ! i) \<noteq> None"
  proof (intro allI impI)
    fix i
    assume i: "i < length (es @ [e])"
    assume wr: "tso_ev_write ((es @ [e]) ! i)"
    show "tso_ev_res ((es @ [e]) ! i) \<noteq> None"
    proof (cases "i < length es")
      case True
      have nth: "(es @ [e]) ! i = es ! i" using True by (rule tso_nth_append_old)
      have "tso_ev_write (es ! i)" using wr nth by simp
      then have "tso_ev_res (es ! i) \<noteq> None"
        by (rule tso_clock_struct_write_res[OF inv True])
      then show ?thesis using nth by simp
    next
      case False
      then have ie: "i = length es" using i by simp
      have "tso_step_write P s actor" using wr ie e_def by simp
      then have "tso_step_resource P s actor \<noteq> None" by (rule tso_step_write_imp_res)
      then show ?thesis using ie e_def by simp
    qed
  qed
  have local_ok:
    "\<forall>i < length (es @ [e]).
       tso_ev_local ((es @ [e]) ! i) \<longrightarrow> tso_ev_res ((es @ [e]) ! i) = None"
  proof (intro allI impI)
    fix i
    assume i: "i < length (es @ [e])"
    assume loc: "tso_ev_local ((es @ [e]) ! i)"
    show "tso_ev_res ((es @ [e]) ! i) = None"
    proof (cases "i < length es")
      case True
      have nth: "(es @ [e]) ! i = es ! i" using True by (rule tso_nth_append_old)
      have "tso_ev_local (es ! i)" using loc nth by simp
      then have "tso_ev_res (es ! i) = None"
        by (rule tso_clock_struct_local_res[OF inv True])
      then show ?thesis using nth by simp
    next
      case False
      then have ie: "i = length es" using i by simp
      have "tso_step_local P s actor" using loc ie e_def by simp
      then have "tso_step_resource P s actor = None" by (rule tso_step_local_imp_res_none)
      then show ?thesis using ie e_def by simp
    qed
  qed
  show ?thesis
    using proc_ok write_ok read_ok rank_ok time_ok bound_ok pid_ok res_ok write_res_ok local_ok
    by simp
qed

text \<open>
  Структурный инвариант сохраняется при добавлении события шага. Это
  упаковка предыдущей леммы в определение \<open>tso_clock_struct\<close>.
\<close>

lemma tso_clock_struct_snoc:
  assumes inv: "tso_clock_struct P es C"
    and step_ok: "tso_step P actor s = Some s'"
    and step: "tso_clock_step P s actor (Suc (length es)) C = (C', vc)"
    and e_def: "e = TsoVcEvent actor (tso_step_local P s actor)
                      (tso_step_resource P s actor) (tso_step_write P s actor)
                      (Suc (length es)) vc"
  shows "tso_clock_struct P (es @ [e]) C'"
  using tso_clock_inv_struct_snoc[OF inv step_ok step e_def]
  unfolding tso_clock_struct_def by blast

section \<open>Происхождение часов и направление «видит, значит happens-before»\<close>

text \<open>
  Повтор леммы об инъективности ранга: равные ранги допустимых событий
  дают равных акторов. Удобная форма для последующих доказательств.
\<close>

lemma tso_rank_eq_actor:
  assumes "tso_actor_pid (tso_ev_actor e1) < n_procs P"
    and "tso_actor_pid (tso_ev_actor e2) < n_procs P"
    and "tso_ev_rank P e1 = tso_ev_rank P e2"
  shows "tso_ev_actor e1 = tso_ev_actor e2"
  by (rule tso_rank_inj_event[OF assms])

text \<open>
  Два допустимых события одного ранга, расположенные по порядку, связаны
  программным порядком happens-before.
\<close>

lemma tso_hb_same_rank:
  assumes i: "i < j" and j: "j < length es"
    and ri: "tso_actor_pid (tso_ev_actor (es ! i)) < n_procs P"
    and rj: "tso_actor_pid (tso_ev_actor (es ! j)) < n_procs P"
    and eq: "tso_ev_rank P (es ! i) = tso_ev_rank P (es ! j)"
  shows "tso_hb es i j"
proof (rule tso_hb.tso_hb_po)
  show "i < j" by (rule i)
  show "j < length es" by (rule j)
  show "tso_ev_actor (es ! i) = tso_ev_actor (es ! j)"
    by (rule tso_rank_eq_actor[OF ri rj eq])
qed

text \<open>
  Чужая компонента часов нового события равна базовой компоненте, либо
  максимуму с часами записи, либо ещё и с часами чтений, если шаг — запись.
\<close>

lemma tso_clock_step_vc_other_cases:
  assumes step: "tso_clock_step P s actor t C = (C', vc)"
    and qr: "q \<noteq> tso_actor_rank P actor"
  shows "vc q =
    (case tso_step_resource P s actor of
       None \<Rightarrow> tso_clock_base P C actor q
     | Some r \<Rightarrow>
         if tso_step_write P s actor
         then max (max (tso_clock_base P C actor q) (tcs_write C r q)) (tcs_read C r q)
         else max (tso_clock_base P C actor q) (tcs_write C r q))"
proof -
  have raw: "vc q =
      (let vc_own = tso_clock_base P C actor;
           ropt = tso_step_resource P s actor;
           vc1 = (case ropt of None \<Rightarrow> vc_own
                             | Some r \<Rightarrow> vc_merge vc_own (tcs_write C r))
       in if tso_step_write P s actor then vc_merge vc1 (tcs_read C (the ropt)) else vc1) q"
    by (rule tso_clock_step_vc_other[OF step qr])
  show ?thesis
  proof (cases "tso_step_resource P s actor")
    case None
    have "\<not> tso_step_write P s actor" using None by (auto dest: tso_step_write_imp_res)
    then show ?thesis using raw None by (simp add: Let_def)
  next
    case (Some r)
    then show ?thesis using raw by (simp add: Let_def vc_merge_def)
  qed
qed

text \<open>
  Чужая компонента часов нового события не меньше соответствующей
  компоненты базового вектора.
\<close>

lemma tso_clock_step_ge_base:
  assumes step: "tso_clock_step P s actor t C = (C', vc)"
    and qr: "q \<noteq> tso_actor_rank P actor"
  shows "tso_clock_base P C actor q \<le> vc q"
proof -
  have vc_q: "vc q =
      (case tso_step_resource P s actor of
         None \<Rightarrow> tso_clock_base P C actor q
       | Some r \<Rightarrow>
           if tso_step_write P s actor
           then max (max (tso_clock_base P C actor q) (tcs_write C r q)) (tcs_read C r q)
           else max (tso_clock_base P C actor q) (tcs_write C r q))"
    by (rule tso_clock_step_vc_other_cases[OF step qr])
  show ?thesis
  proof (cases "tso_step_resource P s actor")
    case None then show ?thesis using vc_q by simp
  next
    case (Some r) then show ?thesis using vc_q by (simp add: max.coboundedI1)
  qed
qed

text \<open>
  Если шаг обращается к ресурсу, чужая компонента новых часов не меньше
  часов записи этого ресурса.
\<close>

lemma tso_clock_step_ge_write:
  assumes step: "tso_clock_step P s actor t C = (C', vc)"
    and res: "tso_step_resource P s actor = Some r"
    and qr: "q \<noteq> tso_actor_rank P actor"
  shows "tcs_write C r q \<le> vc q"
proof -
  have vc_q: "vc q =
      (case tso_step_resource P s actor of
         None \<Rightarrow> tso_clock_base P C actor q
       | Some u \<Rightarrow>
           if tso_step_write P s actor
           then max (max (tso_clock_base P C actor q) (tcs_write C u q)) (tcs_read C u q)
           else max (tso_clock_base P C actor q) (tcs_write C u q))"
    by (rule tso_clock_step_vc_other_cases[OF step qr])
  show ?thesis using vc_q res by (simp add: max.coboundedI1 max.coboundedI2)
qed

text \<open>
  Если шаг является записью ресурса, чужая компонента новых часов не меньше
  часов чтений этого ресурса.
\<close>

lemma tso_clock_step_ge_read:
  assumes step: "tso_clock_step P s actor t C = (C', vc)"
    and res: "tso_step_resource P s actor = Some r"
    and wr: "tso_step_write P s actor"
    and qr: "q \<noteq> tso_actor_rank P actor"
  shows "tcs_read C r q \<le> vc q"
proof -
  have vc_q: "vc q =
      (case tso_step_resource P s actor of
         None \<Rightarrow> tso_clock_base P C actor q
       | Some u \<Rightarrow>
           if tso_step_write P s actor
           then max (max (tso_clock_base P C actor q) (tcs_write C u q)) (tcs_read C u q)
           else max (tso_clock_base P C actor q) (tcs_write C u q))"
    by (rule tso_clock_step_vc_other_cases[OF step qr])
  show ?thesis using vc_q res wr by (simp add: max.coboundedI2)
qed

text \<open>
  Если часы события \<open>j\<close> в компоненте ранга события \<open>i\<close> не меньше времени
  \<open>i\<close>, то \<open>i\<close> не позже \<open>j\<close>, и при строгом порядке \<open>i\<close> happens-before \<open>j\<close>.
  Доказательство берёт событие-источник компоненты и связывает его с \<open>i\<close>
  по равенству рангов.
\<close>

lemma tso_clock_knows_origin:
  assumes times: "\<forall>i < length es. tso_ev_time (es ! i) = Suc i"
    and pids: "\<forall>i < length es. tso_actor_pid (tso_ev_actor (es ! i)) < n_procs P"
    and orig: "tso_clock_origin P es"
    and j: "j < length es"
    and i: "i < length es"
    and rank: "tso_ev_rank P (es ! i) = q"
    and ge: "tso_ev_vc (es ! j) q \<ge> tso_ev_time (es ! i)"
  shows "i \<le> j \<and> (i < j \<longrightarrow> tso_hb es i j)"
proof -
  have ti: "tso_ev_time (es ! i) = Suc i" using times i by simp
  have pos: "tso_ev_vc (es ! j) q > 0" using ge ti by simp
  have orig_j: "tso_ev_vc (es ! j) q = 0 \<or>
      (\<exists>m. m < length es \<and> m \<le> j \<and> tso_ev_rank P (es ! m) = q \<and>
           tso_ev_time (es ! m) = tso_ev_vc (es ! j) q \<and> (m = j \<or> tso_hb es m j))"
    using orig j unfolding tso_clock_origin_def by blast
  have orig_ex: "\<exists>m. m < length es \<and> m \<le> j \<and> tso_ev_rank P (es ! m) = q \<and>
           tso_ev_time (es ! m) = tso_ev_vc (es ! j) q \<and> (m = j \<or> tso_hb es m j)"
  proof (cases "tso_ev_vc (es ! j) q = 0")
    case True then show ?thesis using pos by simp
  next
    case False then show ?thesis using orig_j by simp
  qed
  then obtain m where m: "m < length es" and mj: "m \<le> j"
    and rankm: "tso_ev_rank P (es ! m) = q"
    and tm: "tso_ev_time (es ! m) = tso_ev_vc (es ! j) q"
    and hm: "m = j \<or> tso_hb es m j"
    by blast
  have tm_ge: "tso_ev_time (es ! m) \<ge> tso_ev_time (es ! i)" using tm ge by simp
  have "Suc m \<ge> Suc i" using times m i tm_ge by simp
  then have im: "i \<le> m" by simp
  have ij: "i \<le> j" using im mj by simp
  have pidi: "tso_actor_pid (tso_ev_actor (es ! i)) < n_procs P" using pids i by blast
  have pidm: "tso_actor_pid (tso_ev_actor (es ! m)) < n_procs P" using pids m by blast
  have pidj: "tso_actor_pid (tso_ev_actor (es ! j)) < n_procs P" using pids j by blast
  show ?thesis
  proof (intro conjI impI)
    show "i \<le> j" by (rule ij)
    assume ij_lt: "i < j"
    show "tso_hb es i j"
    proof (cases "m = i")
      case True
      then have "m \<noteq> j" using ij_lt by simp
      then have "tso_hb es m j" using hm by simp
      then show ?thesis using True by simp
    next
      case False
      then have mi: "i < m" using im by simp
      have him: "tso_hb es i m"
        by (rule tso_hb_same_rank[OF mi m pidi pidm]) (simp add: rank rankm)
      show ?thesis
      proof (cases "m = j")
        case True
        have ranks: "tso_ev_rank P (es ! i) = tso_ev_rank P (es ! j)"
          using rank rankm True by simp
        show ?thesis by (rule tso_hb_same_rank[OF ij_lt j pidi pidj ranks])
      next
        case False
        then have mj_hb: "tso_hb es m j" using hm by simp
        show ?thesis by (rule tso_hb.tso_hb_tr[OF him mj_hb])
      qed
    qed
  qed
qed

text \<open>
  При происхождении часов, правильных временах и допустимых акторах
  наблюдаемость влечёт happens-before.
\<close>

lemma tso_sees_imp_hb:
  assumes orig: "tso_clock_origin P es"
    and times: "\<forall>i < length es. tso_ev_time (es ! i) = Suc i"
    and pids: "\<forall>i < length es. tso_actor_pid (tso_ev_actor (es ! i)) < n_procs P"
    and sees: "tso_sees P es j i"
  shows "tso_hb es i j"
proof -
  have ij: "i < j" and j: "j < length es"
    using sees by (simp_all add: tso_sees_def)
  have i: "i < length es" using ij j by simp
  have ge: "tso_ev_vc (es ! j) (tso_ev_rank P (es ! i)) \<ge> tso_ev_time (es ! i)"
    using sees by (simp add: tso_sees_def tso_ev_rank_def)
  have "i \<le> j \<and> (i < j \<longrightarrow> tso_hb es i j)"
    by (rule tso_clock_knows_origin[OF times pids orig j i _ ge]) simp
  then show ?thesis using ij by simp
qed

text \<open>
  Если старое событие happens-before нового и его компонента положительна,
  то источник этой компоненты можно перенести на расширенную трассу как
  источник для нового события.
\<close>

lemma tso_origin_from_old_event:
  assumes orig: "tso_clock_origin P es"
    and k: "k < length es"
    and t: "tso_ev_vc (es ! k) q = t"
    and pos: "t > 0"
    and hb_k: "tso_hb (es @ [e]) k (length es)"
  shows "\<exists>m. m < length (es @ [e]) \<and> m \<le> length es \<and>
             tso_ev_rank P ((es @ [e]) ! m) = q \<and>
             tso_ev_time ((es @ [e]) ! m) = t \<and>
             (m = length es \<or> tso_hb (es @ [e]) m (length es))"
proof -
  have orig_k: "tso_ev_vc (es ! k) q = 0 \<or>
      (\<exists>m. m < length es \<and> m \<le> k \<and> tso_ev_rank P (es ! m) = q \<and>
           tso_ev_time (es ! m) = tso_ev_vc (es ! k) q \<and> (m = k \<or> tso_hb es m k))"
    using orig k unfolding tso_clock_origin_def by blast
  have ex: "\<exists>m. m < length es \<and> m \<le> k \<and> tso_ev_rank P (es ! m) = q \<and>
           tso_ev_time (es ! m) = tso_ev_vc (es ! k) q \<and> (m = k \<or> tso_hb es m k)"
  proof (cases "tso_ev_vc (es ! k) q = 0")
    case True then show ?thesis using t pos by simp
  next
    case False then show ?thesis using orig_k by simp
  qed
  then obtain m where m: "m < length es" and mk: "m \<le> k"
    and rankm: "tso_ev_rank P (es ! m) = q"
    and tm: "tso_ev_time (es ! m) = tso_ev_vc (es ! k) q"
    and hm: "m = k \<or> tso_hb es m k"
    by blast
  have hb_m: "tso_hb (es @ [e]) m (length es)"
  proof (cases "m = k")
    case True then show ?thesis using hb_k by simp
  next
    case False
    then have "tso_hb es m k" using hm by simp
    then have "tso_hb (es @ [e]) m k" by (rule tso_hb_lift_snoc)
    moreover have "tso_hb (es @ [e]) k (length es)" by (rule hb_k)
    ultimately show ?thesis by (rule tso_hb.tso_hb_tr)
  qed
  show ?thesis
  proof (intro exI[where x = m] conjI)
    show "m < length (es @ [e])" using m by simp
    show "m \<le> length es" using m by simp
    show "tso_ev_rank P ((es @ [e]) ! m) = q" using rankm m by (simp add: nth_append)
    show "tso_ev_time ((es @ [e]) ! m) = t" using tm t m by (simp add: nth_append)
    show "m = length es \<or> tso_hb (es @ [e]) m (length es)" using hb_m by simp
  qed
qed

text \<open>
  Последнее событие ранга актора happens-before нового события того же
  актора.
\<close>

lemma tso_last_rank_hb_snoc:
  assumes li: "tso_last_index P es (tso_actor_rank P actor) = Some k"
    and pidk: "tso_actor_pid (tso_ev_actor (es ! k)) < n_procs P"
    and pida: "tso_actor_pid actor < n_procs P"
    and e_def: "e = TsoVcEvent actor loc res wr t vc"
  shows "tso_hb (es @ [e]) k (length es)"
proof -
  have k: "k < length es" and rankk: "tso_ev_rank P (es ! k) = tso_actor_rank P actor"
    using li tso_last_index_someD by auto
  have ranks: "tso_ev_rank P (es ! k) = tso_ev_rank P e"
    using rankk e_def by (simp add: tso_ev_rank_def)
  have pide: "tso_actor_pid (tso_ev_actor e) < n_procs P" using pida e_def by simp
  have "tso_ev_actor (es ! k) = tso_ev_actor e"
    by (rule tso_rank_eq_actor[OF pidk pide ranks])
  then show ?thesis by (rule tso_hb_snoc_po_last[OF k])
qed

text \<open>
  Последнее событие ранга процесса happens-before нового сброса этого
  процесса. Ранг процесса не может принадлежать чужому сбросу.
\<close>

lemma tso_last_proc_hb_flush:
  assumes li: "tso_last_index P es p = Some k"
    and p: "p < n_procs P"
    and e_def: "e = TsoVcEvent (AFlush p) loc res wr t vc"
  shows "tso_hb (es @ [e]) k (length es)"
proof -
  have k: "k < length es" and rankk: "tso_ev_rank P (es ! k) = p"
    using li tso_last_index_someD by auto
  have actor_k: "tso_ev_actor (es ! k) = AProc p"
  proof (cases "tso_ev_actor (es ! k)")
    case (AProc q)
    then have "q = p" using rankk by (simp add: tso_ev_rank_def)
    then show ?thesis using AProc by simp
  next
    case (AFlush q)
    then have "n_procs P + q = p" using rankk by (simp add: tso_ev_rank_def)
    then have "p \<ge> n_procs P" by simp
    then show ?thesis using p by simp
  qed
  have actor_e: "tso_ev_actor e = AFlush p" using e_def by simp
  show ?thesis by (rule tso_hb_snoc_fl_last[OF k actor_k actor_e])
qed

text \<open>
  Событие с ресурсом в структурном инварианте не локально.
\<close>

lemma tso_res_some_imp_not_local:
  assumes inv: "tso_clock_struct P es C"
    and i: "i < length es"
    and res: "tso_ev_res (es ! i) = Some r"
  shows "\<not> tso_ev_local (es ! i)"
proof
  assume loc: "tso_ev_local (es ! i)"
  have "tso_ev_res (es ! i) = None" by (rule tso_clock_struct_local_res[OF inv i loc])
  then show False using res by simp
qed

text \<open>
  Правило введения конфликта событий: разные акторы, оба не локальны, один
  ресурс и хотя бы одна запись.
\<close>

lemma tso_ev_conflict_of_res:
  assumes ne: "tso_ev_actor e1 \<noteq> tso_ev_actor e2"
    and l1: "\<not> tso_ev_local e1"
    and l2: "\<not> tso_ev_local e2"
    and r1: "tso_ev_res e1 = Some r"
    and r2: "tso_ev_res e2 = Some r"
    and wr: "tso_ev_write e1 \<or> tso_ev_write e2"
  shows "tso_ev_conflict e1 e2"
  using ne l1 l2 r1 r2 wr by (simp add: tso_ev_conflict_def)

text \<open>
  Последняя запись ресурса happens-before нового события того же ресурса:
  либо это тот же актор, либо возникает конфликт, потому что старое событие
  уже является записью.
\<close>

lemma tso_last_write_hb_snoc:
  assumes inv: "tso_clock_struct P es C"
    and lw: "tso_last_write_index es r = Some k"
    and res_e: "tso_ev_res e = Some r"
    and e_def: "e = TsoVcEvent actor (tso_step_local P s actor)
                      (tso_step_resource P s actor) wr t vc"
  shows "tso_hb (es @ [e]) k (length es)"
proof -
  have k: "k < length es"
    and wrk: "tso_ev_write (es ! k)"
    and resk: "tso_ev_res (es ! k) = Some r"
    using lw tso_last_write_someD by auto
  have loc_k: "\<not> tso_ev_local (es ! k)"
    by (rule tso_res_some_imp_not_local[OF inv k resk])
  have loc_e: "\<not> tso_ev_local e"
  proof
    assume "tso_ev_local e"
    then have "tso_step_local P s actor" using e_def by simp
    then have "tso_ev_res e = None" using e_def by (simp add: tso_step_local_imp_res_none)
    then show False using res_e by simp
  qed
  show ?thesis
  proof (cases "tso_ev_actor (es ! k) = tso_ev_actor e")
    case True
    show ?thesis by (rule tso_hb_snoc_po_last[OF k True])
  next
    case False
    have cf: "tso_ev_conflict (es ! k) e"
      by (rule tso_ev_conflict_of_res[OF False loc_k loc_e resk res_e]) (simp add: wrk)
    show ?thesis by (rule tso_hb_snoc_cf_last[OF k cf])
  qed
qed

text \<open>
  Чтение ресурса happens-before новой записи того же ресурса: снова либо
  программный порядок, либо конфликт чтения и записи.
\<close>

lemma tso_last_read_hb_snoc:
  assumes inv: "tso_clock_struct P es C"
    and res_i: "tso_ev_res (es ! i) = Some r"
    and rd_i: "\<not> tso_ev_write (es ! i)"
    and i: "i < length es"
    and wr_e: "tso_ev_write e"
    and res_e: "tso_ev_res e = Some r"
    and e_def: "e = TsoVcEvent actor (tso_step_local P s actor)
                      (tso_step_resource P s actor) wr t vc"
  shows "tso_hb (es @ [e]) i (length es)"
proof -
  have loc_i: "\<not> tso_ev_local (es ! i)"
    by (rule tso_res_some_imp_not_local[OF inv i res_i])
  have loc_e: "\<not> tso_ev_local e"
  proof
    assume "tso_ev_local e"
    then have "tso_step_local P s actor" using e_def by simp
    then have "tso_ev_res e = None" using e_def by (simp add: tso_step_local_imp_res_none)
    then show False using res_e by simp
  qed
  show ?thesis
  proof (cases "tso_ev_actor (es ! i) = tso_ev_actor e")
    case True
    show ?thesis by (rule tso_hb_snoc_po_last[OF i True])
  next
    case False
    have cf: "tso_ev_conflict (es ! i) e"
      by (rule tso_ev_conflict_of_res[OF False loc_i loc_e res_i res_e]) (simp add: wr_e)
    show ?thesis by (rule tso_hb_snoc_cf_last[OF i cf])
  qed
qed

text \<open>
  Базовый вектор процесса равен его текущим часам.
\<close>

lemma tso_clock_base_proc:
  "tso_clock_base P C (AProc p) = tcs_proc C p"
  by (simp add: tso_clock_base_def)

text \<open>
  Базовый вектор сброса равен слиянию часов сброса и часов процесса.
\<close>

lemma tso_clock_base_flush:
  "tso_clock_base P C (AFlush p) = vc_merge (tcs_proc C (n_procs P + p)) (tcs_proc C p)"
  by (simp add: tso_clock_base_def)

text \<open>
  Базовый вектор не меньше часов ранга самого актора.
\<close>

lemma tso_clock_base_ge_rank:
  "tcs_proc C (tso_actor_rank P actor) q \<le> tso_clock_base P C actor q"
  by (cases actor) (simp_all add: tso_clock_base_def vc_merge_def)

text \<open>
  Базовый вектор сброса не меньше часов процесса-владельца.
\<close>

lemma tso_clock_base_ge_owner:
  "tcs_proc C p q \<le> tso_clock_base P C (AFlush p) q"
  by (simp add: tso_clock_base_def vc_merge_def)

text \<open>
  Происхождение часов сохраняется при добавлении события. Для старых
  событий источник переносится без изменения. Для нового события источник
  берётся из базового вектора, часов процесса при сбросе, часов последней
  записи или часов чтений эпохи, в зависимости от того, какая компонента
  дала максимум.
\<close>

lemma tso_clock_origin_snoc:
  assumes inv: "tso_clock_struct P es C"
    and orig: "tso_clock_origin P es"
    and step_ok: "tso_step P actor s = Some s'"
    and step: "tso_clock_step P s actor (Suc (length es)) C = (C', vc)"
    and e_def: "e = TsoVcEvent actor (tso_step_local P s actor)
                      (tso_step_resource P s actor) (tso_step_write P s actor)
                      (Suc (length es)) vc"
  shows "tso_clock_origin P (es @ [e])"
proof (unfold tso_clock_origin_def, intro allI impI)
  fix i q
  assume i: "i < length (es @ [e])"
  show "tso_ev_vc ((es @ [e]) ! i) q = 0 \<or>
        (\<exists>m. m < length (es @ [e]) \<and> m \<le> i \<and>
             tso_ev_rank P ((es @ [e]) ! m) = q \<and>
             tso_ev_time ((es @ [e]) ! m) = tso_ev_vc ((es @ [e]) ! i) q \<and>
             (m = i \<or> tso_hb (es @ [e]) m i))"
  proof (cases "i < length es")
    case old: True
    have nth: "(es @ [e]) ! i = es ! i" using old by (simp add: nth_append)
    have orig_i: "tso_ev_vc (es ! i) q = 0 \<or>
        (\<exists>m. m < length es \<and> m \<le> i \<and> tso_ev_rank P (es ! m) = q \<and>
             tso_ev_time (es ! m) = tso_ev_vc (es ! i) q \<and> (m = i \<or> tso_hb es m i))"
      using orig old unfolding tso_clock_origin_def by blast
    show ?thesis
    proof (cases "tso_ev_vc (es ! i) q = 0")
      case True
      then show ?thesis using nth by simp
    next
      case nz: False
      have exm: "\<exists>m. m < length es \<and> m \<le> i \<and> tso_ev_rank P (es ! m) = q \<and>
             tso_ev_time (es ! m) = tso_ev_vc (es ! i) q \<and> (m = i \<or> tso_hb es m i)"
        using orig_i nz by simp
      then obtain m where m: "m < length es" and mi: "m \<le> i"
        and rankm: "tso_ev_rank P (es ! m) = q"
        and tm: "tso_ev_time (es ! m) = tso_ev_vc (es ! i) q"
        and hm: "m = i \<or> tso_hb es m i"
        by blast
      show ?thesis
      proof (rule disjI2)
        show "\<exists>m. m < length (es @ [e]) \<and> m \<le> i \<and>
             tso_ev_rank P ((es @ [e]) ! m) = q \<and>
             tso_ev_time ((es @ [e]) ! m) = tso_ev_vc ((es @ [e]) ! i) q \<and>
             (m = i \<or> tso_hb (es @ [e]) m i)"
        proof (rule exI[where x = m], intro conjI)
          show "m < length (es @ [e])" using m by simp
          show "m \<le> i" by (rule mi)
          show "tso_ev_rank P ((es @ [e]) ! m) = q" using rankm m by (simp add: nth_append)
          show "tso_ev_time ((es @ [e]) ! m) = tso_ev_vc ((es @ [e]) ! i) q"
            using tm nth m by (simp add: nth_append)
          show "m = i \<or> tso_hb (es @ [e]) m i"
          proof (cases "m = i")
            case True then show ?thesis by simp
          next
            case False
            then have "tso_hb es m i" using hm by simp
            then have "tso_hb (es @ [e]) m i" by (rule tso_hb_lift_snoc)
            then show ?thesis by simp
          qed
        qed
      qed
    qed
  next
    case new: False
    then have ie: "i = length es" using i by simp
    have nth_e: "(es @ [e]) ! length es = e" by simp
    have vc_e: "tso_ev_vc e = vc" using e_def by simp
    have time_e: "tso_ev_time e = Suc (length es)" using e_def by simp
    have actor_e: "tso_ev_actor e = actor" using e_def by simp
    have rank_e: "tso_ev_rank P e = tso_actor_rank P actor"
      using e_def by (simp add: tso_ev_rank_def)
    have pida: "tso_actor_pid actor < n_procs P" by (rule tso_step_actor_bound[OF step_ok])
    show ?thesis
    proof (cases "vc q = 0")
      case True
      then show ?thesis using ie nth_e vc_e by simp
    next
      case pos: False
      show ?thesis
      proof (cases "q = tso_actor_rank P actor")
        case True
        have "vc (tso_actor_rank P actor) = Suc (length es)"
        proof -
          have "snd (tso_clock_step P s actor (Suc (length es)) C)
                  (tso_actor_rank P actor) = Suc (length es)"
            by (rule tso_clock_step_time)
          then show ?thesis using step by simp
        qed
        then have "tso_ev_vc ((es @ [e]) ! i) q = tso_ev_time ((es @ [e]) ! i)"
          using ie nth_e vc_e time_e True by simp
        show ?thesis
        proof (rule disjI2, rule exI[where x = "length es"], intro conjI)
          show "length es < length (es @ [e])" by simp
          show "length es \<le> i" using ie by simp
          show "tso_ev_rank P ((es @ [e]) ! length es) = q"
            using nth_e rank_e True by simp
          show "tso_ev_time ((es @ [e]) ! length es) = tso_ev_vc ((es @ [e]) ! i) q"
            using ie nth_e vc_e time_e True \<open>vc (tso_actor_rank P actor) = Suc (length es)\<close>
            by simp
          show "length es = i \<or> tso_hb (es @ [e]) (length es) i" using ie by simp
        qed
      next
        case qr: False
        have vc_q: "vc q =
            (case tso_step_resource P s actor of
               None \<Rightarrow> tso_clock_base P C actor q
             | Some r \<Rightarrow>
                 if tso_step_write P s actor
                 then max (max (tso_clock_base P C actor q) (tcs_write C r q))
                        (tcs_read C r q)
                 else max (tso_clock_base P C actor q) (tcs_write C r q))"
          by (rule tso_clock_step_vc_other_cases[OF step qr])
        have from_rank: "tcs_proc C (tso_actor_rank P actor) q = vc q \<Longrightarrow>
            \<exists>m. m < length (es @ [e]) \<and> m \<le> length es \<and>
                tso_ev_rank P ((es @ [e]) ! m) = q \<and>
                tso_ev_time ((es @ [e]) ! m) = vc q \<and>
                (m = length es \<or> tso_hb (es @ [e]) m (length es))"
        proof -
          assume src: "tcs_proc C (tso_actor_rank P actor) q = vc q"
          show ?thesis
          proof (cases "tso_last_index P es (tso_actor_rank P actor)")
            case None
            then have "tcs_proc C (tso_actor_rank P actor) = vc_zero"
              using inv by (simp add: tso_clock_struct_proc)
            then have "tcs_proc C (tso_actor_rank P actor) q = 0" by (simp add: vc_zero_def)
            then have "vc q = 0" using src by simp
            then show ?thesis using pos by simp
          next
            case (Some k)
            have k: "k < length es" using Some tso_last_index_someD by simp
            have "tcs_proc C (tso_actor_rank P actor) = tso_ev_vc (es ! k)"
              using inv Some by (simp add: tso_clock_struct_proc)
            then have tk: "tso_ev_vc (es ! k) q = vc q" using src by simp
            have pidk: "tso_actor_pid (tso_ev_actor (es ! k)) < n_procs P"
              by (rule tso_clock_struct_pid[OF inv k])
            have hb_k: "tso_hb (es @ [e]) k (length es)"
              by (rule tso_last_rank_hb_snoc[OF Some pidk pida e_def])
            have "vc q > 0" using pos by simp
            then show ?thesis
              using tso_origin_from_old_event[OF orig k tk] hb_k by simp
          qed
        qed
        have from_owner: "\<forall>p. actor = AFlush p \<longrightarrow> p < n_procs P \<longrightarrow>
            tcs_proc C p q = vc q \<longrightarrow>
            (\<exists>m. m < length (es @ [e]) \<and> m \<le> length es \<and>
                tso_ev_rank P ((es @ [e]) ! m) = q \<and>
                tso_ev_time ((es @ [e]) ! m) = vc q \<and>
                (m = length es \<or> tso_hb (es @ [e]) m (length es)))"
        proof (intro allI impI)
          fix p
          assume actor_fl: "actor = AFlush p" and p_lt: "p < n_procs P"
            and src: "tcs_proc C p q = vc q"
          show "\<exists>m. m < length (es @ [e]) \<and> m \<le> length es \<and>
              tso_ev_rank P ((es @ [e]) ! m) = q \<and>
              tso_ev_time ((es @ [e]) ! m) = vc q \<and>
              (m = length es \<or> tso_hb (es @ [e]) m (length es))"
          proof (cases "tso_last_index P es p")
            case None
            then have "tcs_proc C p = vc_zero" using inv by (simp add: tso_clock_struct_proc)
            then have "tcs_proc C p q = 0" by (simp add: vc_zero_def)
            then have "vc q = 0" using src by simp
            then show "\<exists>m. m < length (es @ [e]) \<and> m \<le> length es \<and>
                tso_ev_rank P ((es @ [e]) ! m) = q \<and>
                tso_ev_time ((es @ [e]) ! m) = vc q \<and>
                (m = length es \<or> tso_hb (es @ [e]) m (length es))"
              using pos by simp
          next
            case (Some k)
            have k: "k < length es" using Some tso_last_index_someD by simp
            have "tcs_proc C p = tso_ev_vc (es ! k)"
              using inv Some by (simp add: tso_clock_struct_proc)
            then have tk: "tso_ev_vc (es ! k) q = vc q" using src by simp
            have e_fl: "e = TsoVcEvent (AFlush p) (tso_step_local P s actor)
                              (tso_step_resource P s actor) (tso_step_write P s actor)
                              (Suc (length es)) vc"
              using e_def actor_fl by simp
            have hb_k: "tso_hb (es @ [e]) k (length es)"
              by (rule tso_last_proc_hb_flush[OF Some p_lt e_fl])
            have posq: "vc q > 0" using pos by simp
            show "\<exists>m. m < length (es @ [e]) \<and> m \<le> length es \<and>
                tso_ev_rank P ((es @ [e]) ! m) = q \<and>
                tso_ev_time ((es @ [e]) ! m) = vc q \<and>
                (m = length es \<or> tso_hb (es @ [e]) m (length es))"
              using tso_origin_from_old_event[OF orig k tk posq] hb_k by simp
          qed
        qed
        have from_base: "tso_clock_base P C actor q = vc q \<Longrightarrow>
            \<exists>m. m < length (es @ [e]) \<and> m \<le> length es \<and>
                tso_ev_rank P ((es @ [e]) ! m) = q \<and>
                tso_ev_time ((es @ [e]) ! m) = vc q \<and>
                (m = length es \<or> tso_hb (es @ [e]) m (length es))"
        proof -
          assume src: "tso_clock_base P C actor q = vc q"
          show ?thesis
          proof (cases actor)
            case (AProc p)
            then have "tcs_proc C (tso_actor_rank P actor) q = vc q"
              using src by (simp add: tso_clock_base_def)
            then show ?thesis by (rule from_rank)
          next
            case (AFlush p)
            have p_lt: "p < n_procs P" using pida AFlush by simp
            have mx: "tso_clock_base P C actor q =
                max (tcs_proc C (n_procs P + p) q) (tcs_proc C p q)"
              using AFlush by (simp add: tso_clock_base_flush vc_merge_def)
            show ?thesis
            proof (cases "tcs_proc C (n_procs P + p) q = vc q")
              case True
              then have "tcs_proc C (tso_actor_rank P actor) q = vc q"
                using AFlush by simp
              then show ?thesis by (rule from_rank)
            next
              case False
              have mx_eq: "max (tcs_proc C (n_procs P + p) q) (tcs_proc C p q) = vc q"
                using src mx by simp
              have owner_src: "tcs_proc C p q = vc q"
              proof (cases "tcs_proc C (n_procs P + p) q \<le> tcs_proc C p q")
                case True
                then show ?thesis using mx_eq by (simp add: max_def)
              next
                case ge: False
                then have "tcs_proc C (n_procs P + p) q = vc q"
                  using mx_eq by (simp add: max_def)
                then show ?thesis using False by simp
              qed
              show "\<exists>m. m < length (es @ [e]) \<and> m \<le> length es \<and>
                  tso_ev_rank P ((es @ [e]) ! m) = q \<and>
                  tso_ev_time ((es @ [e]) ! m) = vc q \<and>
                  (m = length es \<or> tso_hb (es @ [e]) m (length es))"
                using from_owner AFlush p_lt owner_src by simp
            qed
          qed
        qed
        have from_write: "\<forall>r. tso_step_resource P s actor = Some r \<longrightarrow>
            tcs_write C r q = vc q \<longrightarrow>
            (\<exists>m. m < length (es @ [e]) \<and> m \<le> length es \<and>
                tso_ev_rank P ((es @ [e]) ! m) = q \<and>
                tso_ev_time ((es @ [e]) ! m) = vc q \<and>
                (m = length es \<or> tso_hb (es @ [e]) m (length es)))"
        proof (intro allI impI)
          fix r
          assume res: "tso_step_resource P s actor = Some r"
            and src: "tcs_write C r q = vc q"
          have nl: "r \<noteq> RLocal" using res tso_step_resource_not_rlocal by auto
          have res_e: "tso_ev_res e = Some r" using e_def res by simp
          show "\<exists>m. m < length (es @ [e]) \<and> m \<le> length es \<and>
              tso_ev_rank P ((es @ [e]) ! m) = q \<and>
              tso_ev_time ((es @ [e]) ! m) = vc q \<and>
              (m = length es \<or> tso_hb (es @ [e]) m (length es))"
          proof (cases "tso_last_write_index es r")
            case None
            then have "tcs_write C r = vc_zero" using inv nl by (simp add: tso_clock_struct_write)
            then have "vc q = 0" using src by (simp add: vc_zero_def)
            then show "\<exists>m. m < length (es @ [e]) \<and> m \<le> length es \<and>
                tso_ev_rank P ((es @ [e]) ! m) = q \<and>
                tso_ev_time ((es @ [e]) ! m) = vc q \<and>
                (m = length es \<or> tso_hb (es @ [e]) m (length es))"
              using pos by simp
          next
            case (Some k)
            have k: "k < length es" using Some tso_last_write_someD by simp
            have "tcs_write C r = tso_ev_vc (es ! k)"
              using inv nl Some by (simp add: tso_clock_struct_write)
            then have tk: "tso_ev_vc (es ! k) q = vc q" using src by simp
            have hb_k: "tso_hb (es @ [e]) k (length es)"
              by (rule tso_last_write_hb_snoc[OF inv Some res_e e_def])
            have posq: "vc q > 0" using pos by simp
            show "\<exists>m. m < length (es @ [e]) \<and> m \<le> length es \<and>
                tso_ev_rank P ((es @ [e]) ! m) = q \<and>
                tso_ev_time ((es @ [e]) ! m) = vc q \<and>
                (m = length es \<or> tso_hb (es @ [e]) m (length es))"
              using tso_origin_from_old_event[OF orig k tk posq] hb_k by simp
          qed
        qed
        have from_read: "\<forall>r. tso_step_resource P s actor = Some r \<longrightarrow>
            tso_step_write P s actor \<longrightarrow>
            tcs_read C r q = vc q \<longrightarrow>
            (\<exists>m. m < length (es @ [e]) \<and> m \<le> length es \<and>
                tso_ev_rank P ((es @ [e]) ! m) = q \<and>
                tso_ev_time ((es @ [e]) ! m) = vc q \<and>
                (m = length es \<or> tso_hb (es @ [e]) m (length es)))"
        proof (intro allI impI)
          fix r
          assume res: "tso_step_resource P s actor = Some r"
            and wr: "tso_step_write P s actor"
            and src: "tcs_read C r q = vc q"
          have nl: "r \<noteq> RLocal" using res tso_step_resource_not_rlocal by auto
          have rt: "tso_last_read_clock es r q = vc q"
            using inv nl src by (simp add: tso_clock_struct_read)
          have "vc q > 0" using pos by simp
          then have "tso_last_read_clock es r q > 0" using rt by simp
          then obtain m where ep: "tso_epoch_read es r m"
            and tm0: "tso_ev_vc (es ! m) q = tso_last_read_clock es r q"
            by (blast dest: tso_last_read_clock_witness)
          have tm: "tso_ev_vc (es ! m) q = vc q" using tm0 rt by simp
          have m: "m < length es"
            and resm: "tso_ev_res (es ! m) = Some r"
            and rdm: "\<not> tso_ev_write (es ! m)"
            using ep by (auto simp: tso_epoch_read_def)
          have res_e: "tso_ev_res e = Some r" using e_def res by simp
          have wr_e: "tso_ev_write e" using e_def wr by simp
          have hb_m: "tso_hb (es @ [e]) m (length es)"
            by (rule tso_last_read_hb_snoc[OF inv resm rdm m wr_e res_e e_def])
          have posq: "vc q > 0" using pos by simp
          show "\<exists>m. m < length (es @ [e]) \<and> m \<le> length es \<and>
              tso_ev_rank P ((es @ [e]) ! m) = q \<and>
              tso_ev_time ((es @ [e]) ! m) = vc q \<and>
              (m = length es \<or> tso_hb (es @ [e]) m (length es))"
            using tso_origin_from_old_event[OF orig m tm posq] hb_m by simp
        qed
        have src_ex:
          "\<exists>m. m < length (es @ [e]) \<and> m \<le> length es \<and>
               tso_ev_rank P ((es @ [e]) ! m) = q \<and>
               tso_ev_time ((es @ [e]) ! m) = vc q \<and>
               (m = length es \<or> tso_hb (es @ [e]) m (length es))"
        proof (cases "tso_step_resource P s actor")
          case None
          then have "tso_clock_base P C actor q = vc q" using vc_q by simp
          then show ?thesis by (rule from_base)
        next
          case res: (Some r)
          show ?thesis
          proof (cases "tso_step_write P s actor")
            case wr: True
            have mx: "vc q = max (max (tso_clock_base P C actor q) (tcs_write C r q))
                                  (tcs_read C r q)"
              using vc_q res wr by simp
            show ?thesis
            proof (cases "vc q = tcs_read C r q")
              case True
              then show ?thesis using from_read res wr by simp
            next
              case False
              then have "vc q = max (tso_clock_base P C actor q) (tcs_write C r q)"
                using mx by simp
              then show ?thesis
              proof (cases "vc q = tcs_write C r q")
                case True
                then show ?thesis using from_write res by simp
              next
                case nw: False
                have "max (tso_clock_base P C actor q) (tcs_write C r q) =
                        tso_clock_base P C actor q \<or>
                      max (tso_clock_base P C actor q) (tcs_write C r q) =
                        tcs_write C r q"
                  by (simp add: max_def)
                then have "vc q = tso_clock_base P C actor q"
                  using nw \<open>vc q = max (tso_clock_base P C actor q) (tcs_write C r q)\<close>
                  by simp
                then show ?thesis using from_base by simp
              qed
            qed
          next
            case rd: False
            have mx: "vc q = max (tso_clock_base P C actor q) (tcs_write C r q)"
              using vc_q res rd by simp
            show ?thesis
            proof (cases "vc q = tcs_write C r q")
              case True
              then show ?thesis using from_write res by simp
            next
              case nw: False
              have "max (tso_clock_base P C actor q) (tcs_write C r q) =
                      tso_clock_base P C actor q \<or>
                    max (tso_clock_base P C actor q) (tcs_write C r q) =
                      tcs_write C r q"
                by (simp add: max_def)
              then have "vc q = tso_clock_base P C actor q" using nw mx by simp
              then show ?thesis using from_base by simp
            qed
          qed
        qed
        then obtain m where m: "m < length (es @ [e])" and mle: "m \<le> length es"
          and rankm: "tso_ev_rank P ((es @ [e]) ! m) = q"
          and tm: "tso_ev_time ((es @ [e]) ! m) = vc q"
          and hm: "m = length es \<or> tso_hb (es @ [e]) m (length es)"
          by blast
        show ?thesis
        proof (rule disjI2, rule exI[where x = m], intro conjI)
          show "m < length (es @ [e])" by (rule m)
          show "m \<le> i" using mle ie by simp
          show "tso_ev_rank P ((es @ [e]) ! m) = q" by (rule rankm)
          show "tso_ev_time ((es @ [e]) ! m) = tso_ev_vc ((es @ [e]) ! i) q"
            using tm ie nth_e vc_e by simp
          show "m = i \<or> tso_hb (es @ [e]) m i" using hm ie by simp
        qed
      qed
    qed
  qed
qed

section \<open>Наблюдаемость нового события и монотонность часов\<close>

text \<open>
  Новое событие видит каждое более раннее событие того же актора: его
  собственная компонента равна новому времени, которое больше времени
  старого события.
\<close>

lemma tso_sees_new_po:
  assumes step: "tso_clock_step P s actor (Suc (length es)) C = (C', vc)"
    and e_def: "e = TsoVcEvent actor loc res wr (Suc (length es)) vc"
    and i: "i < length es"
    and actor_i: "tso_ev_actor (es ! i) = actor"
    and times: "\<forall>k < length es. tso_ev_time (es ! k) = Suc k"
  shows "tso_sees P (es @ [e]) (length es) i"
proof -
  have "vc (tso_actor_rank P actor) = Suc (length es)"
  proof -
    have "snd (tso_clock_step P s actor (Suc (length es)) C)
            (tso_actor_rank P actor) = Suc (length es)"
      by (rule tso_clock_step_time)
    then show ?thesis using step by simp
  qed
  moreover have "tso_ev_time (es ! i) = Suc i" using times i by simp
  ultimately have "vc (tso_actor_rank P (tso_ev_actor (es ! i))) \<ge> tso_ev_time (es ! i)"
    using actor_i i by simp
  show ?thesis
    unfolding tso_sees_def
  proof (intro conjI)
    show "i < length es" by (rule i)
    show "length es < length (es @ [e])" by simp
    show "tso_ev_vc ((es @ [e]) ! length es)
            (tso_actor_rank P (tso_ev_actor ((es @ [e]) ! i)))
            \<ge> tso_ev_time ((es @ [e]) ! i)"
      using i e_def \<open>vc (tso_actor_rank P (tso_ev_actor (es ! i))) \<ge> tso_ev_time (es ! i)\<close>
      by (simp add: nth_append)
  qed
qed

text \<open>
  Новый сброс видит каждое более раннее событие своего процесса: сброс
  сливает часы процесса, а последняя компонента процесса уже не меньше
  времени любого более раннего события процесса.
\<close>

lemma tso_sees_new_fl:
  assumes inv: "tso_clock_struct P es C"
    and step: "tso_clock_step P s (AFlush p) (Suc (length es)) C = (C', vc)"
    and e_def: "e = TsoVcEvent (AFlush p) loc res wr (Suc (length es)) vc"
    and i: "i < length es"
    and actor_i: "tso_ev_actor (es ! i) = AProc p"
    and p: "p < n_procs P"
  shows "tso_sees P (es @ [e]) (length es) i"
proof -
  have rank_i: "tso_ev_rank P (es ! i) = p" using actor_i by (simp add: tso_ev_rank_def)
  have ex: "\<exists>k < length es. tso_ev_rank P (es ! k) = p" using i rank_i by blast
  then have "tso_last_index P es p \<noteq> None" by (simp add: tso_last_index_none_iff)
  then obtain k where li: "tso_last_index P es p = Some k" by auto
  have k: "k < length es" and rankk: "tso_ev_rank P (es ! k) = p"
    and maxk: "\<forall>j < length es. tso_ev_rank P (es ! j) = p \<longrightarrow> j \<le> k"
    using li tso_last_index_someD by auto
  have ik: "i \<le> k" using maxk i rank_i by simp
  have proc_k: "tcs_proc C p = tso_ev_vc (es ! k)"
    using inv li by (simp add: tso_clock_struct_proc)
  have rank_clk: "tso_ev_vc (es ! k) p = tso_ev_time (es ! k)"
  proof -
    have "tso_ev_vc (es ! k) (tso_ev_rank P (es ! k)) = tso_ev_time (es ! k)"
      by (rule tso_clock_struct_rank[OF inv k])
    then show ?thesis using rankk by simp
  qed
  have time_k: "tso_ev_time (es ! k) = Suc k" by (rule tso_clock_struct_time[OF inv k])
  have time_i: "tso_ev_time (es ! i) = Suc i" by (rule tso_clock_struct_time[OF inv i])
  have "tcs_proc C p p \<ge> tso_ev_time (es ! i)"
    using proc_k rank_clk time_k time_i ik by simp
  moreover have "tso_clock_base P C (AFlush p) p \<ge> tcs_proc C p p"
    by (rule tso_clock_base_ge_owner)
  moreover have "vc p \<ge> tso_clock_base P C (AFlush p) p"
  proof -
    have "p \<noteq> tso_actor_rank P (AFlush p)" using p by simp
    then show ?thesis by (rule tso_clock_step_ge_base[OF step])
  qed
  ultimately have ge: "vc p \<ge> tso_ev_time (es ! i)" by simp
  show ?thesis
    unfolding tso_sees_def
  proof (intro conjI)
    show "i < length es" by (rule i)
    show "length es < length (es @ [e])" by simp
    show "tso_ev_vc ((es @ [e]) ! length es)
            (tso_actor_rank P (tso_ev_actor ((es @ [e]) ! i)))
            \<ge> tso_ev_time ((es @ [e]) ! i)"
      using i e_def actor_i ge by (simp add: nth_append)
  qed
qed

text \<open>
  Если новое событие видит старое, то старое happens-before нового. Это
  применение происхождения часов к расширенной трассе.
\<close>

lemma tso_sees_snoc_imp_hb:
  assumes times: "\<forall>k < length (es @ [e]). tso_ev_time ((es @ [e]) ! k) = Suc k"
    and pids: "\<forall>k < length (es @ [e]).
        tso_actor_pid (tso_ev_actor ((es @ [e]) ! k)) < n_procs P"
    and orig: "tso_clock_origin P (es @ [e])"
    and i: "i < length es"
    and sees: "tso_sees P (es @ [e]) (length es) i"
  shows "tso_hb (es @ [e]) i (length es)"
proof -
  have ge: "tso_ev_vc ((es @ [e]) ! length es)
              (tso_ev_rank P ((es @ [e]) ! i))
              \<ge> tso_ev_time ((es @ [e]) ! i)"
    using sees by (simp add: tso_sees_def tso_ev_rank_def)
  have j: "length es < length (es @ [e])" by simp
  have i_lt: "i < length (es @ [e])" using i by simp
  have rank: "tso_ev_rank P ((es @ [e]) ! i) = tso_ev_rank P ((es @ [e]) ! i)" by simp
  have knows: "i \<le> length es \<and>
        (i < length es \<longrightarrow> tso_hb (es @ [e]) i (length es))"
    by (rule tso_clock_knows_origin[OF times pids orig j i_lt rank ge])
  then show ?thesis using i by simp
qed

text \<open>
  Если более позднее старое событие является записью того же ресурса, то
  более раннее событие этого ресурса happens-before него: либо программный
  порядок, либо конфликт.
\<close>

lemma tso_old_write_hb:
  assumes inv: "tso_clock_struct P es C"
    and i: "i < length es" and j: "j < length es" and ij: "i < j"
    and res: "tso_ev_res (es ! i) = tso_ev_res (es ! j)"
    and some: "tso_ev_res (es ! i) = Some r"
    and wr: "tso_ev_write (es ! j)"
  shows "tso_hb es i j"
proof -
  have loc_i: "\<not> tso_ev_local (es ! i)"
    by (rule tso_res_some_imp_not_local[OF inv i some])
  have some_j: "tso_ev_res (es ! j) = Some r" using res some by simp
  have loc_j: "\<not> tso_ev_local (es ! j)"
    by (rule tso_res_some_imp_not_local[OF inv j some_j])
  show ?thesis
  proof (cases "tso_ev_actor (es ! i) = tso_ev_actor (es ! j)")
    case True
    show ?thesis by (rule tso_hb.tso_hb_po[OF ij j True])
  next
    case False
    have cf: "tso_ev_conflict (es ! i) (es ! j)"
      by (rule tso_ev_conflict_of_res[OF False loc_i loc_j some some_j]) (simp add: wr)
    show ?thesis by (rule tso_hb.tso_hb_cf[OF ij j cf])
  qed
qed

text \<open>
  Если новое событие конфликтует со старым, то новое видит старое. Если
  старое событие — запись, его время видно через часы последней записи.
  Если старое событие — чтение после последней записи, его время видно
  через часы чтений эпохи. Если между ними была более поздняя запись,
  используется happens-before к этой записи и уже доказанная
  характеризация на старой трассе.
\<close>

lemma tso_sees_new_cf:
  assumes inv: "tso_clock_inv P es C"
    and step_ok: "tso_step P actor s = Some s'"
    and step: "tso_clock_step P s actor (Suc (length es)) C = (C', vc)"
    and e_def: "e = TsoVcEvent actor (tso_step_local P s actor)
                      (tso_step_resource P s actor) (tso_step_write P s actor)
                      (Suc (length es)) vc"
    and i: "i < length es"
    and actor_ne: "tso_ev_actor (es ! i) \<noteq> actor"
    and cf: "tso_ev_conflict (es ! i) e"
  shows "tso_sees P (es @ [e]) (length es) i"
proof -
  have st: "tso_clock_struct P es C" by (rule tso_clock_inv_imp_struct[OF inv])
  have pida: "tso_actor_pid actor < n_procs P" by (rule tso_step_actor_bound[OF step_ok])
  have pidi: "tso_actor_pid (tso_ev_actor (es ! i)) < n_procs P"
    by (rule tso_clock_inv_pid[OF inv i])
  have rank_ne: "tso_ev_rank P (es ! i) \<noteq> tso_actor_rank P actor"
  proof
    assume eq: "tso_ev_rank P (es ! i) = tso_actor_rank P actor"
    have pide: "tso_actor_pid (tso_ev_actor e) < n_procs P" using pida e_def by simp
    have ranks: "tso_ev_rank P (es ! i) = tso_ev_rank P e"
      using eq e_def by (simp add: tso_ev_rank_def)
    have "tso_ev_actor (es ! i) = tso_ev_actor e"
      by (rule tso_rank_eq_actor[OF pidi pide ranks])
    then have "tso_ev_actor (es ! i) = actor" using e_def by simp
    then show False using actor_ne by simp
  qed
  have conf: "tso_ev_res (es ! i) = tso_ev_res e \<and>
      (\<exists>y. tso_ev_res (es ! i) = Some y) \<and>
      (tso_ev_write (es ! i) \<or> tso_ev_write e)"
    using cf unfolding tso_ev_conflict_def by blast
  have res_eq: "tso_ev_res (es ! i) = tso_ev_res e" using conf by simp
  have wr: "tso_ev_write (es ! i) \<or> tso_ev_write e" using conf by simp
  obtain r where res_i: "tso_ev_res (es ! i) = Some r" using conf by blast
  have res_e: "tso_ev_res e = Some r" using res_eq res_i by simp
  have step_res: "tso_step_resource P s actor = Some r" using e_def res_e by simp
  have nl: "r \<noteq> RLocal" using step_res tso_step_resource_not_rlocal by auto
  have ge: "vc (tso_ev_rank P (es ! i)) \<ge> tso_ev_time (es ! i)"
  proof (cases "tso_ev_write (es ! i)")
    case wr_i: True
    have exw: "\<exists>k < length es.
        tso_ev_res (es ! k) = Some r \<and> tso_ev_write (es ! k)"
      using i res_i wr_i by blast
    then have lw_some: "tso_last_write_index es r \<noteq> None"
      by (simp add: tso_last_write_none_iff)
    then obtain k where lw: "tso_last_write_index es r = Some k" by auto
    have lwD: "k < length es \<and>
          tso_ev_res (es ! k) = Some r \<and>
          tso_ev_write (es ! k) \<and>
          (\<forall>j < length es.
             tso_ev_res (es ! j) = Some r \<and> tso_ev_write (es ! j) \<longrightarrow> j \<le> k)"
      using lw by (rule tso_last_write_someD)
    have k: "k < length es" using lwD by simp
    have ik: "i \<le> k" using lwD i res_i wr_i by simp
    have wk: "tcs_write C r = tso_ev_vc (es ! k)"
      using inv nl lw by (simp add: tso_clock_inv_write)
    have "tcs_write C r (tso_ev_rank P (es ! i)) \<ge> tso_ev_time (es ! i)"
    proof (cases "i = k")
      case True
      have "tso_ev_vc (es ! i) (tso_ev_rank P (es ! i)) = tso_ev_time (es ! i)"
        by (rule tso_clock_inv_rank[OF inv i])
      then show ?thesis using wk True by simp
    next
      case False
      then have ik_lt: "i < k" using ik by simp
      have hb_ik: "tso_hb es i k"
        by (rule tso_old_write_hb[OF st i k ik_lt]) (simp_all add: res_i lwD)
      then have "tso_sees P es k i" using inv i k ik_lt by (simp add: tso_clock_inv_sees)
      then show ?thesis using wk by (simp add: tso_sees_def tso_ev_rank_def)
    qed
    moreover have "tcs_write C r (tso_ev_rank P (es ! i))
          \<le> vc (tso_ev_rank P (es ! i))"
      by (rule tso_clock_step_ge_write[OF step step_res rank_ne])
    ultimately show ?thesis by simp
  next
    case rd_i: False
    then have wr_a: "tso_step_write P s actor" using wr e_def by simp
    show ?thesis
    proof (cases "\<exists>j. tso_last_write_index es r = Some j \<and> i < j")
      case True
      then obtain j where lw: "tso_last_write_index es r = Some j" and ij: "i < j"
        by blast
      have j_lt: "j < length es" using lw tso_last_write_someD by simp
      have wr_j: "tso_ev_write (es ! j)"
        and res_j: "tso_ev_res (es ! j) = Some r"
        using lw tso_last_write_someD by auto
      have hb_ij: "tso_hb es i j"
        by (rule tso_old_write_hb[OF st i j_lt ij]) (simp_all add: res_i res_j wr_j)
      have sees_ij: "tso_sees P es j i"
        using tso_clock_inv_sees[OF inv i j_lt ij] hb_ij by simp
      have wk: "tcs_write C r = tso_ev_vc (es ! j)"
        using inv nl lw by (simp add: tso_clock_inv_write)
      have "tso_ev_vc (es ! j) (tso_ev_rank P (es ! i)) \<ge> tso_ev_time (es ! i)"
        using sees_ij by (simp add: tso_sees_def tso_ev_rank_def)
      moreover have "tcs_write C r (tso_ev_rank P (es ! i))
            \<le> vc (tso_ev_rank P (es ! i))"
        by (rule tso_clock_step_ge_write[OF step step_res rank_ne])
      ultimately show ?thesis using wk by simp
    next
      case False
      have after: "\<forall>j. tso_last_write_index es r = Some j \<longrightarrow> j < i"
      proof (intro allI impI)
        fix j assume lw: "tso_last_write_index es r = Some j"
        have "\<not> i < j" using False lw by blast
        moreover have "i \<noteq> j"
        proof
          assume "i = j"
          then have "tso_ev_write (es ! i)"
            using lw tso_last_write_someD by simp
          then show False using rd_i by simp
        qed
        ultimately show "j < i" by simp
      qed
      have ep: "tso_epoch_read es r i"
        using i res_i rd_i after by (simp add: tso_epoch_read_def)
      have "tso_ev_vc (es ! i) (tso_ev_rank P (es ! i)) = tso_ev_time (es ! i)"
        by (rule tso_clock_inv_rank[OF inv i])
      moreover have "tso_ev_vc (es ! i) (tso_ev_rank P (es ! i))
            \<le> tso_last_read_clock es r (tso_ev_rank P (es ! i))"
        by (rule tso_last_read_clock_ge[OF ep])
      moreover have "tcs_read C r = tso_last_read_clock es r"
        using inv nl by (rule tso_clock_inv_read)
      moreover have "tcs_read C r (tso_ev_rank P (es ! i))
            \<le> vc (tso_ev_rank P (es ! i))"
        by (rule tso_clock_step_ge_read[OF step step_res wr_a rank_ne])
      ultimately show ?thesis by simp
    qed
  qed
  show ?thesis
    unfolding tso_sees_def
  proof (intro conjI)
    show "i < length es" by (rule i)
    show "length es < length (es @ [e])" by simp
    show "tso_ev_vc ((es @ [e]) ! length es)
            (tso_actor_rank P (tso_ev_actor ((es @ [e]) ! i)))
            \<ge> tso_ev_time ((es @ [e]) ! i)"
      using i e_def ge by (simp add: nth_append tso_ev_rank_def)
  qed
qed

text \<open>
  Покомпонентный порядок векторных часов транзитивен.
\<close>

lemma tso_vc_le_trans:
  "vc_le u v \<Longrightarrow> vc_le v w \<Longrightarrow> vc_le u w"
  unfolding vc_le_def by (meson order_trans)

text \<open>
  Часы нового события покомпонентно не меньше часов более раннего события
  того же актора. Для собственной компоненты это следует из роста времени,
  для чужих — из наследования часов последнего события актора.
\<close>

lemma tso_mono_new_po:
  assumes inv: "tso_clock_inv P es C"
    and step_ok: "tso_step P actor s = Some s'"
    and step: "tso_clock_step P s actor (Suc (length es)) C = (C', vc)"
    and e_def: "e = TsoVcEvent actor loc res wr (Suc (length es)) vc"
    and i: "i < length es"
    and actor_i: "tso_ev_actor (es ! i) = actor"
  shows "vc_le (tso_ev_vc (es ! i)) vc"
proof (unfold vc_le_def, intro allI)
  fix q
  have st: "tso_clock_struct P es C" by (rule tso_clock_inv_imp_struct[OF inv])
  have rank_i: "tso_ev_rank P (es ! i) = tso_actor_rank P actor"
    using actor_i by (simp add: tso_ev_rank_def)
  show "tso_ev_vc (es ! i) q \<le> vc q"
  proof (cases "tso_last_index P es (tso_actor_rank P actor)")
    case None
    have "\<exists>k < length es. tso_ev_rank P (es ! k) = tso_actor_rank P actor"
      using i rank_i by blast
    then show ?thesis using None by (simp add: tso_last_index_none_iff)
  next
    case (Some k)
    have k: "k < length es"
      and rankk: "tso_ev_rank P (es ! k) = tso_actor_rank P actor"
      and maxk: "\<forall>j < length es.
          tso_ev_rank P (es ! j) = tso_actor_rank P actor \<longrightarrow> j \<le> k"
      using Some tso_last_index_someD by auto
    have ik: "i \<le> k" using maxk i rank_i by simp
    have proc_k: "tcs_proc C (tso_actor_rank P actor) = tso_ev_vc (es ! k)"
      using inv Some by (simp add: tso_clock_inv_proc)
    have le_k: "tso_ev_vc (es ! i) q \<le> tso_ev_vc (es ! k) q"
    proof (cases "i = k")
      case True then show ?thesis by simp
    next
      case False
      then have ik_lt: "i < k" using ik by simp
      have pidi: "tso_actor_pid (tso_ev_actor (es ! i)) < n_procs P"
        by (rule tso_clock_inv_pid[OF inv i])
      have pidk: "tso_actor_pid (tso_ev_actor (es ! k)) < n_procs P"
        by (rule tso_clock_inv_pid[OF inv k])
      have ranks: "tso_ev_rank P (es ! i) = tso_ev_rank P (es ! k)"
        using rank_i rankk by simp
      have "tso_hb es i k" by (rule tso_hb_same_rank[OF ik_lt k pidi pidk ranks])
      then have "vc_le (tso_ev_vc (es ! i)) (tso_ev_vc (es ! k))"
        by (rule tso_clock_inv_mono[OF inv])
      then show ?thesis by (simp add: vc_le_def)
    qed
    show ?thesis
    proof (cases "q = tso_actor_rank P actor")
      case True
      have "tso_ev_vc (es ! i) (tso_actor_rank P actor) = tso_ev_time (es ! i)"
      proof -
        have "tso_ev_vc (es ! i) (tso_ev_rank P (es ! i)) = tso_ev_time (es ! i)"
          by (rule tso_clock_inv_rank[OF inv i])
        then show ?thesis using rank_i by simp
      qed
      moreover have "tso_ev_time (es ! i) = Suc i" using inv i by (rule tso_clock_inv_time)
      moreover have "vc (tso_actor_rank P actor) = Suc (length es)"
      proof -
        have "snd (tso_clock_step P s actor (Suc (length es)) C)
                (tso_actor_rank P actor) = Suc (length es)"
          by (rule tso_clock_step_time)
        then show ?thesis using step by simp
      qed
      ultimately show ?thesis using True i by simp
    next
      case False
      have "tso_clock_base P C actor q \<le> vc q"
        by (rule tso_clock_step_ge_base[OF step False])
      moreover have "tcs_proc C (tso_actor_rank P actor) q \<le> tso_clock_base P C actor q"
        by (rule tso_clock_base_ge_rank)
      ultimately show ?thesis using le_k proc_k by simp
    qed
  qed
qed

text \<open>
  Часы нового сброса не меньше часов более раннего события процесса.
  Сброс наследует часы процесса, а они уже монотонны вдоль событий процесса.
\<close>

lemma tso_mono_new_fl:
  assumes inv: "tso_clock_inv P es C"
    and step: "tso_clock_step P s (AFlush p) (Suc (length es)) C = (C', vc)"
    and i: "i < length es"
    and actor_i: "tso_ev_actor (es ! i) = AProc p"
    and p: "p < n_procs P"
  shows "vc_le (tso_ev_vc (es ! i)) vc"
proof (unfold vc_le_def, intro allI)
  fix q
  have rank_i: "tso_ev_rank P (es ! i) = p" using actor_i by (simp add: tso_ev_rank_def)
  have ex: "\<exists>k < length es. tso_ev_rank P (es ! k) = p" using i rank_i by blast
  then have "tso_last_index P es p \<noteq> None" by (simp add: tso_last_index_none_iff)
  then obtain k where li: "tso_last_index P es p = Some k" by auto
  have k: "k < length es" and rankk: "tso_ev_rank P (es ! k) = p"
    and maxk: "\<forall>j < length es. tso_ev_rank P (es ! j) = p \<longrightarrow> j \<le> k"
    using li tso_last_index_someD by auto
  have ik: "i \<le> k" using maxk i rank_i by simp
  have proc_k: "tcs_proc C p = tso_ev_vc (es ! k)"
    using inv li by (simp add: tso_clock_inv_proc)
  have le_k: "tso_ev_vc (es ! i) q \<le> tso_ev_vc (es ! k) q"
  proof (cases "i = k")
    case True then show ?thesis by simp
  next
    case False
    then have ik_lt: "i < k" using ik by simp
    have pidi: "tso_actor_pid (tso_ev_actor (es ! i)) < n_procs P"
      by (rule tso_clock_inv_pid[OF inv i])
    have pidk: "tso_actor_pid (tso_ev_actor (es ! k)) < n_procs P"
      by (rule tso_clock_inv_pid[OF inv k])
    have ranks: "tso_ev_rank P (es ! i) = tso_ev_rank P (es ! k)"
      using rank_i rankk by simp
    have "tso_hb es i k" by (rule tso_hb_same_rank[OF ik_lt k pidi pidk ranks])
    then have "vc_le (tso_ev_vc (es ! i)) (tso_ev_vc (es ! k))"
      by (rule tso_clock_inv_mono[OF inv])
    then show ?thesis by (simp add: vc_le_def)
  qed
  show "tso_ev_vc (es ! i) q \<le> vc q"
  proof (cases "q = n_procs P + p")
    case True
    have "tso_ev_vc (es ! i) q \<le> tso_ev_time (es ! i)"
      using inv i by (rule tso_clock_inv_bound)
    moreover have "tso_ev_time (es ! i) = Suc i" by (rule tso_clock_inv_time[OF inv i])
    moreover have "vc (n_procs P + p) = Suc (length es)"
    proof -
      have "snd (tso_clock_step P s (AFlush p) (Suc (length es)) C)
              (tso_actor_rank P (AFlush p)) = Suc (length es)"
        by (rule tso_clock_step_time)
      then show ?thesis using step by simp
    qed
    ultimately show ?thesis using True i by simp
  next
    case False
    have rank_ne: "q \<noteq> tso_actor_rank P (AFlush p)" using False by simp
    have "tso_clock_base P C (AFlush p) q \<le> vc q"
      by (rule tso_clock_step_ge_base[OF step rank_ne])
    moreover have "tcs_proc C p q \<le> tso_clock_base P C (AFlush p) q"
      by (rule tso_clock_base_ge_owner)
    ultimately show ?thesis using le_k proc_k by simp
  qed
qed

text \<open>
  Если старое событие напрямую happens-before нового по программному
  порядку, связи процесса со сбросом или конфликту, то новое видит старое.
\<close>

lemma tso_hb_new_imp_sees_direct:
  assumes inv: "tso_clock_inv P es C"
    and step_ok: "tso_step P actor s = Some s'"
    and step: "tso_clock_step P s actor (Suc (length es)) C = (C', vc)"
    and e_def: "e = TsoVcEvent actor (tso_step_local P s actor)
                      (tso_step_resource P s actor) (tso_step_write P s actor)
                      (Suc (length es)) vc"
    and i: "i < length es"
    and hb: "tso_hb (es @ [e]) i (length es)"
    and direct: "tso_ev_actor (es ! i) = actor \<or>
      (\<exists>p. tso_ev_actor (es ! i) = AProc p \<and> actor = AFlush p) \<or>
      tso_ev_conflict (es ! i) e"
  shows "tso_sees P (es @ [e]) (length es) i"
  using direct
proof (elim disjE)
  assume same: "tso_ev_actor (es ! i) = actor"
  have times: "\<forall>k < length es. tso_ev_time (es ! k) = Suc k"
  proof (intro allI impI)
    fix k assume k: "k < length es"
    show "tso_ev_time (es ! k) = Suc k" by (rule tso_clock_inv_time[OF inv k])
  qed
  show ?thesis by (rule tso_sees_new_po[OF step _ i same times]) (simp add: e_def)
next
  assume "\<exists>p. tso_ev_actor (es ! i) = AProc p \<and> actor = AFlush p"
  then obtain p where actor_i: "tso_ev_actor (es ! i) = AProc p" and actor_fl: "actor = AFlush p"
    by blast
  have p: "p < n_procs P" using tso_step_actor_bound[OF step_ok] actor_fl by simp
  have st: "tso_clock_struct P es C" by (rule tso_clock_inv_imp_struct[OF inv])
  have step_fl: "tso_clock_step P s (AFlush p) (Suc (length es)) C = (C', vc)"
    using step actor_fl by simp
  have e_fl: "e = TsoVcEvent (AFlush p) (tso_step_local P s actor)
                    (tso_step_resource P s actor) (tso_step_write P s actor)
                    (Suc (length es)) vc"
    using e_def actor_fl by simp
  show ?thesis by (rule tso_sees_new_fl[OF st step_fl e_fl i actor_i p])
next
  assume cf: "tso_ev_conflict (es ! i) e"
  have actor_ne: "tso_ev_actor (es ! i) \<noteq> actor"
    using cf e_def by (simp add: tso_ev_conflict_def)
  show ?thesis by (rule tso_sees_new_cf[OF inv step_ok step e_def i actor_ne cf])
qed

text \<open>
  Если старое событие — запись, конфликтующая с новым, часы нового события
  не меньше часов старого. Старая запись не позже последней записи ресурса,
  а новое событие сливает часы этой последней записи.
\<close>

lemma tso_mono_new_cf_write:
  assumes inv: "tso_clock_inv P es C"
    and step_ok: "tso_step P actor s = Some s'"
    and step: "tso_clock_step P s actor (Suc (length es)) C = (C', vc)"
    and e_def: "e = TsoVcEvent actor (tso_step_local P s actor)
                      (tso_step_resource P s actor) (tso_step_write P s actor)
                      (Suc (length es)) vc"
    and i: "i < length es"
    and actor_ne: "tso_ev_actor (es ! i) \<noteq> actor"
    and cf: "tso_ev_conflict (es ! i) e"
    and wr_i: "tso_ev_write (es ! i)"
  shows "vc_le (tso_ev_vc (es ! i)) vc"
proof (unfold vc_le_def, intro allI)
  fix q
  have st: "tso_clock_struct P es C" by (rule tso_clock_inv_imp_struct[OF inv])
  have pida: "tso_actor_pid actor < n_procs P" by (rule tso_step_actor_bound[OF step_ok])
  have pidi: "tso_actor_pid (tso_ev_actor (es ! i)) < n_procs P"
    by (rule tso_clock_inv_pid[OF inv i])
  have rank_ne: "tso_ev_rank P (es ! i) \<noteq> tso_actor_rank P actor"
  proof
    assume eq: "tso_ev_rank P (es ! i) = tso_actor_rank P actor"
    have pide: "tso_actor_pid (tso_ev_actor e) < n_procs P" using pida e_def by simp
    have ranks: "tso_ev_rank P (es ! i) = tso_ev_rank P e"
      using eq e_def by (simp add: tso_ev_rank_def)
    have "tso_ev_actor (es ! i) = tso_ev_actor e"
      by (rule tso_rank_eq_actor[OF pidi pide ranks])
    then have "tso_ev_actor (es ! i) = actor" using e_def by simp
    then show False using actor_ne by simp
  qed
  have conf: "tso_ev_res (es ! i) = tso_ev_res e \<and>
      (\<exists>y. tso_ev_res (es ! i) = Some y)"
    using cf unfolding tso_ev_conflict_def by blast
  have res_eq: "tso_ev_res (es ! i) = tso_ev_res e" using conf by simp
  obtain r where res_i: "tso_ev_res (es ! i) = Some r" using conf by blast
  have res_e: "tso_ev_res e = Some r" using res_eq res_i by simp
  have step_res: "tso_step_resource P s actor = Some r" using e_def res_e by simp
  have nl: "r \<noteq> RLocal" using step_res tso_step_resource_not_rlocal by auto
  have exw: "\<exists>k < length es. tso_ev_res (es ! k) = Some r \<and> tso_ev_write (es ! k)"
    using i res_i wr_i by blast
  then have "tso_last_write_index es r \<noteq> None" by (simp add: tso_last_write_none_iff)
  then obtain k where lw: "tso_last_write_index es r = Some k" by auto
  have lwD: "k < length es \<and>
        (\<forall>j < length es.
           tso_ev_res (es ! j) = Some r \<and> tso_ev_write (es ! j) \<longrightarrow> j \<le> k)"
    using lw tso_last_write_someD by blast
  have k: "k < length es" using lwD by simp
  have ik: "i \<le> k" using lwD i res_i wr_i by simp
  have wk: "tcs_write C r = tso_ev_vc (es ! k)"
    using inv nl lw by (simp add: tso_clock_inv_write)
  have le_k: "tso_ev_vc (es ! i) q \<le> tso_ev_vc (es ! k) q"
  proof (cases "i = k")
    case True then show ?thesis by simp
  next
    case False
    then have ik_lt: "i < k" using ik by simp
    have res_k: "tso_ev_res (es ! k) = Some r" using lw tso_last_write_someD by simp
    have wr_k: "tso_ev_write (es ! k)" using lw tso_last_write_someD by simp
    have hb_ik: "tso_hb es i k"
      by (rule tso_old_write_hb[OF st i k ik_lt]) (simp_all add: res_i res_k wr_k)
    have "vc_le (tso_ev_vc (es ! i)) (tso_ev_vc (es ! k))"
      by (rule tso_clock_inv_mono[OF inv hb_ik])
    then show ?thesis by (simp add: vc_le_def)
  qed
  show "tso_ev_vc (es ! i) q \<le> vc q"
  proof (cases "q = tso_actor_rank P actor")
    case True
    have "tso_ev_vc (es ! i) q \<le> tso_ev_time (es ! i)"
      using inv i by (rule tso_clock_inv_bound)
    moreover have "tso_ev_time (es ! i) = Suc i" by (rule tso_clock_inv_time[OF inv i])
    moreover have "vc (tso_actor_rank P actor) = Suc (length es)"
    proof -
      have "snd (tso_clock_step P s actor (Suc (length es)) C)
              (tso_actor_rank P actor) = Suc (length es)"
        by (rule tso_clock_step_time)
      then show ?thesis using step by simp
    qed
    ultimately show ?thesis using True i by simp
  next
    case False
    have "tcs_write C r q \<le> vc q"
      by (rule tso_clock_step_ge_write[OF step step_res False])
    then show ?thesis using le_k wk by simp
  qed
qed

text \<open>
  Если конфликтующее старое чтение произошло раньше более поздней записи
  того же ресурса, монотонность к новому событию получается транзитивно:
  сначала до этой записи, затем от записи к новому событию.
\<close>

lemma tso_mono_new_cf_read_easy:
  assumes inv: "tso_clock_inv P es C"
    and step_ok: "tso_step P actor s = Some s'"
    and step: "tso_clock_step P s actor (Suc (length es)) C = (C', vc)"
    and e_def: "e = TsoVcEvent actor (tso_step_local P s actor)
                      (tso_step_resource P s actor) (tso_step_write P s actor)
                      (Suc (length es)) vc"
    and i: "i < length es"
    and actor_ne: "tso_ev_actor (es ! i) \<noteq> actor"
    and cf: "tso_ev_conflict (es ! i) e"
    and rd_i: "\<not> tso_ev_write (es ! i)"
    and easy: "\<exists>j. tso_last_write_index es r = Some j \<and> i < j"
    and res_i: "tso_ev_res (es ! i) = Some r"
  shows "vc_le (tso_ev_vc (es ! i)) vc"
proof -
  have st: "tso_clock_struct P es C" by (rule tso_clock_inv_imp_struct[OF inv])
  from easy obtain j where lw: "tso_last_write_index es r = Some j" and ij: "i < j"
    by blast
  have j: "j < length es" and wr_j: "tso_ev_write (es ! j)"
    and res_j: "tso_ev_res (es ! j) = Some r"
    using lw tso_last_write_someD by auto
  have hb_ij: "tso_hb es i j"
    by (rule tso_old_write_hb[OF st i j ij]) (simp_all add: res_i res_j wr_j)
  have mono_ij: "vc_le (tso_ev_vc (es ! i)) (tso_ev_vc (es ! j))"
    by (rule tso_clock_inv_mono[OF inv hb_ij])
  have cf_j_or_po: "tso_ev_actor (es ! j) = actor \<or> tso_ev_conflict (es ! j) e"
  proof (cases "tso_ev_actor (es ! j) = actor")
    case True then show ?thesis by simp
  next
    case False
    have loc_j: "\<not> tso_ev_local (es ! j)"
      by (rule tso_res_some_imp_not_local[OF st j res_j])
    have loc_e: "\<not> tso_ev_local e"
    proof
      assume "tso_ev_local e"
      then have "tso_ev_res e = None" using e_def by (simp add: tso_step_local_imp_res_none)
      moreover have "tso_ev_res e = tso_ev_res (es ! i)"
        using cf by (simp add: tso_ev_conflict_def)
      ultimately show False using res_i by simp
    qed
    have res_e: "tso_ev_res e = Some r"
      using cf res_i by (simp add: tso_ev_conflict_def)
    have actor_j: "tso_ev_actor (es ! j) \<noteq> tso_ev_actor e" using False e_def by simp
    have "tso_ev_conflict (es ! j) e"
      by (rule tso_ev_conflict_of_res[OF actor_j loc_j loc_e res_j res_e]) (simp add: wr_j)
    then show ?thesis by simp
  qed
  have mono_j: "vc_le (tso_ev_vc (es ! j)) vc"
  proof (cases "tso_ev_actor (es ! j) = actor")
    case True
    show ?thesis by (rule tso_mono_new_po[OF inv step_ok step _ j True]) (simp add: e_def)
  next
    case False
    then have cf_j: "tso_ev_conflict (es ! j) e" using cf_j_or_po by simp
    show ?thesis
      by (rule tso_mono_new_cf_write[OF inv step_ok step e_def j False cf_j wr_j])
  qed
  show ?thesis by (rule tso_vc_le_trans[OF mono_ij mono_j])
qed

text \<open>
  Монотонность часов для конфликтующего старого чтения. Если после чтения
  уже была запись, применяется простой случай. Иначе чтение принадлежит
  текущей эпохе, и новое событие-запись сливает часы чтений эпохи.
\<close>

lemma tso_mono_new_cf_read:
  assumes inv: "tso_clock_inv P es C"
    and step_ok: "tso_step P actor s = Some s'"
    and step: "tso_clock_step P s actor (Suc (length es)) C = (C', vc)"
    and e_def: "e = TsoVcEvent actor (tso_step_local P s actor)
                      (tso_step_resource P s actor) (tso_step_write P s actor)
                      (Suc (length es)) vc"
    and i: "i < length es"
    and actor_ne: "tso_ev_actor (es ! i) \<noteq> actor"
    and cf: "tso_ev_conflict (es ! i) e"
    and rd_i: "\<not> tso_ev_write (es ! i)"
  shows "vc_le (tso_ev_vc (es ! i)) vc"
proof -
  have conf: "tso_ev_res (es ! i) = tso_ev_res e \<and>
      (\<exists>y. tso_ev_res (es ! i) = Some y) \<and>
      (tso_ev_write (es ! i) \<or> tso_ev_write e)"
    using cf unfolding tso_ev_conflict_def by blast
  have res_eq: "tso_ev_res (es ! i) = tso_ev_res e" using conf by simp
  have wr: "tso_ev_write (es ! i) \<or> tso_ev_write e" using conf by simp
  obtain r where res_i: "tso_ev_res (es ! i) = Some r" using conf by blast
  show ?thesis
  proof (cases "\<exists>j. tso_last_write_index es r = Some j \<and> i < j")
    case True
    show ?thesis
      by (rule tso_mono_new_cf_read_easy[OF inv step_ok step e_def i actor_ne cf rd_i True res_i])
  next
    case False
    have wr_a: "tso_step_write P s actor" using wr rd_i e_def by simp
    have res_e: "tso_ev_res e = Some r" using res_eq res_i by simp
    have step_res: "tso_step_resource P s actor = Some r" using e_def res_e by simp
    have nl: "r \<noteq> RLocal" using step_res tso_step_resource_not_rlocal by auto
    have pida: "tso_actor_pid actor < n_procs P" by (rule tso_step_actor_bound[OF step_ok])
    have pidi: "tso_actor_pid (tso_ev_actor (es ! i)) < n_procs P"
      by (rule tso_clock_inv_pid[OF inv i])
    have rank_ne: "tso_ev_rank P (es ! i) \<noteq> tso_actor_rank P actor"
    proof
      assume eq: "tso_ev_rank P (es ! i) = tso_actor_rank P actor"
      have pide: "tso_actor_pid (tso_ev_actor e) < n_procs P" using pida e_def by simp
      have ranks: "tso_ev_rank P (es ! i) = tso_ev_rank P e"
        using eq e_def by (simp add: tso_ev_rank_def)
      have "tso_ev_actor (es ! i) = tso_ev_actor e"
        by (rule tso_rank_eq_actor[OF pidi pide ranks])
      then have "tso_ev_actor (es ! i) = actor" using e_def by simp
      then show False using actor_ne by simp
    qed
    have after: "\<forall>j. tso_last_write_index es r = Some j \<longrightarrow> j < i"
    proof (intro allI impI)
      fix j assume lw: "tso_last_write_index es r = Some j"
      have "\<not> i < j" using False lw by blast
      moreover have "i \<noteq> j"
      proof
        assume "i = j"
        then have "tso_ev_write (es ! i)" using lw tso_last_write_someD by simp
        then show False using rd_i by simp
      qed
      ultimately show "j < i" by simp
    qed
    have ep: "tso_epoch_read es r i"
      using i res_i rd_i after by (simp add: tso_epoch_read_def)
    show ?thesis
      unfolding vc_le_def
    proof (intro allI)
      fix q
      show "tso_ev_vc (es ! i) q \<le> vc q"
      proof (cases "q = tso_actor_rank P actor")
        case True
        have "tso_ev_vc (es ! i) q \<le> tso_ev_time (es ! i)"
          by (rule tso_clock_inv_bound[OF inv i])
        moreover have "tso_ev_time (es ! i) = Suc i"
          by (rule tso_clock_inv_time[OF inv i])
        moreover have "vc (tso_actor_rank P actor) = Suc (length es)"
        proof -
          have "snd (tso_clock_step P s actor (Suc (length es)) C)
                  (tso_actor_rank P actor) = Suc (length es)"
            by (rule tso_clock_step_time)
          then show ?thesis using step by simp
        qed
        ultimately show ?thesis using True i by simp
      next
        case False
        have "tso_ev_vc (es ! i) q \<le> tso_last_read_clock es r q"
          by (rule tso_last_read_clock_ge[OF ep])
        moreover have "tcs_read C r = tso_last_read_clock es r"
          using inv nl by (rule tso_clock_inv_read)
        moreover have "tcs_read C r q \<le> vc q"
          by (rule tso_clock_step_ge_read[OF step step_res wr_a False])
        ultimately show ?thesis by simp
      qed
    qed
  qed
qed

text \<open>
  Монотонность часов для прямой связи старого события с новым: программный
  порядок, сброс после процесса или конфликт.
\<close>

lemma tso_mono_new_direct:
  assumes inv: "tso_clock_inv P es C"
    and step_ok: "tso_step P actor s = Some s'"
    and step: "tso_clock_step P s actor (Suc (length es)) C = (C', vc)"
    and e_def: "e = TsoVcEvent actor (tso_step_local P s actor)
                      (tso_step_resource P s actor) (tso_step_write P s actor)
                      (Suc (length es)) vc"
    and i: "i < length es"
    and direct: "tso_ev_actor (es ! i) = actor \<or>
      (\<exists>p. tso_ev_actor (es ! i) = AProc p \<and> actor = AFlush p) \<or>
      tso_ev_conflict (es ! i) e"
  shows "vc_le (tso_ev_vc (es ! i)) vc"
  using direct
proof (elim disjE)
  assume same: "tso_ev_actor (es ! i) = actor"
  show ?thesis by (rule tso_mono_new_po[OF inv step_ok step _ i same]) (simp add: e_def)
next
  assume "\<exists>p. tso_ev_actor (es ! i) = AProc p \<and> actor = AFlush p"
  then obtain p where actor_i: "tso_ev_actor (es ! i) = AProc p" and actor_fl: "actor = AFlush p"
    by blast
  have p: "p < n_procs P" using tso_step_actor_bound[OF step_ok] actor_fl by simp
  have step_fl: "tso_clock_step P s (AFlush p) (Suc (length es)) C = (C', vc)"
    using step actor_fl by simp
  show ?thesis by (rule tso_mono_new_fl[OF inv step_fl i actor_i p])
next
  assume cf: "tso_ev_conflict (es ! i) e"
  have actor_ne: "tso_ev_actor (es ! i) \<noteq> actor"
    using cf e_def by (simp add: tso_ev_conflict_def)
  show ?thesis
  proof (cases "tso_ev_write (es ! i)")
    case True
    show ?thesis
      by (rule tso_mono_new_cf_write[OF inv step_ok step e_def i actor_ne cf True])
  next
    case rd: False
    show ?thesis
      by (rule tso_mono_new_cf_read[OF inv step_ok step e_def i actor_ne cf rd])
  qed
qed

text \<open>
  Если старое событие happens-before нового, то новое видит старое. Прямой
  случай уже доказан. В транзитивном случае берётся промежуточное событие,
  которое новое уже видит, и наблюдаемость переносится через монотонность
  часов.
\<close>

lemma tso_hb_new_imp_sees:
  assumes inv: "tso_clock_inv P es C"
    and step_ok: "tso_step P actor s = Some s'"
    and step: "tso_clock_step P s actor (Suc (length es)) C = (C', vc)"
    and e_def: "e = TsoVcEvent actor (tso_step_local P s actor)
                      (tso_step_resource P s actor) (tso_step_write P s actor)
                      (Suc (length es)) vc"
    and i: "i < length es"
    and hb: "tso_hb (es @ [e]) i (length es)"
  shows "tso_sees P (es @ [e]) (length es) i"
proof -
  have split: "tso_ev_actor (es ! i) = actor \<or>
      (\<exists>p. tso_ev_actor (es ! i) = AProc p \<and> actor = AFlush p) \<or>
      tso_ev_conflict (es ! i) e \<or>
      (\<exists>j < length es. tso_hb es i j \<and>
         (tso_ev_actor (es ! j) = actor \<or>
          (\<exists>p. tso_ev_actor (es ! j) = AProc p \<and> actor = AFlush p) \<or>
          tso_ev_conflict (es ! j) e))"
    using tso_hb_snoc_into_last[OF hb i] e_def by simp
  show ?thesis
  proof (cases "tso_ev_actor (es ! i) = actor \<or>
      (\<exists>p. tso_ev_actor (es ! i) = AProc p \<and> actor = AFlush p) \<or>
      tso_ev_conflict (es ! i) e")
    case True
    show ?thesis by (rule tso_hb_new_imp_sees_direct[OF inv step_ok step e_def i hb True])
  next
    case False
    then obtain j where j: "j < length es" and hb_ij: "tso_hb es i j"
      and direct_j: "tso_ev_actor (es ! j) = actor \<or>
        (\<exists>p. tso_ev_actor (es ! j) = AProc p \<and> actor = AFlush p) \<or>
        tso_ev_conflict (es ! j) e"
      using split by blast
    have ij: "i < j" using hb_ij tso_hb_bounds by simp
    have sees_j: "tso_sees P (es @ [e]) (length es) j"
    proof -
      have direct_e: "tso_ev_actor (es ! j) = tso_ev_actor e \<or>
          (\<exists>p. tso_ev_actor (es ! j) = AProc p \<and> tso_ev_actor e = AFlush p) \<or>
          tso_ev_conflict (es ! j) e"
        using direct_j e_def by simp
      have hb_j: "tso_hb (es @ [e]) j (length es)"
        by (rule tso_direct_hb_last[OF j direct_e])
      show ?thesis
        by (rule tso_hb_new_imp_sees_direct[OF inv step_ok step e_def j hb_j direct_j])
    qed
    have mono_j: "vc_le (tso_ev_vc (es ! j)) vc"
      by (rule tso_mono_new_direct[OF inv step_ok step e_def j direct_j])
    show ?thesis
    proof (cases "tso_ev_rank P (es ! i) = tso_ev_rank P (es ! j)")
      case True
      have "vc (tso_ev_rank P (es ! j)) \<ge> tso_ev_time (es ! j)"
        using sees_j j e_def by (simp add: tso_sees_def nth_append tso_ev_rank_def)
      moreover have "tso_ev_time (es ! j) = Suc j" by (rule tso_clock_inv_time[OF inv j])
      moreover have "tso_ev_time (es ! i) = Suc i" by (rule tso_clock_inv_time[OF inv i])
      ultimately have "vc (tso_ev_rank P (es ! i)) \<ge> tso_ev_time (es ! i)"
        using True ij by simp
      then show ?thesis
        unfolding tso_sees_def using i e_def by (simp add: nth_append tso_ev_rank_def)
    next
      case False
      have sees_ij: "tso_sees P es j i"
        using tso_clock_inv_sees[OF inv i j ij] hb_ij by simp
      have "tso_ev_vc (es ! j) (tso_ev_rank P (es ! i)) \<ge> tso_ev_time (es ! i)"
        using sees_ij by (simp add: tso_sees_def tso_ev_rank_def)
      moreover have "tso_ev_vc (es ! j) (tso_ev_rank P (es ! i))
            \<le> vc (tso_ev_rank P (es ! i))"
        using mono_j by (simp add: vc_le_def)
      ultimately have "vc (tso_ev_rank P (es ! i)) \<ge> tso_ev_time (es ! i)" by simp
      then show ?thesis
        unfolding tso_sees_def using i e_def by (simp add: nth_append tso_ev_rank_def)
    qed
  qed
qed

text \<open>
  Если происхождение, времена, собственные компоненты и характеризация уже
  есть, то happens-before влечёт монотонность часов. Ненулевая компонента
  имеет источник, этот источник happens-before более позднего события, и
  потому виден в его часах.
\<close>

lemma tso_mono_from_origin_sees:
  assumes orig: "tso_clock_origin P es"
    and times: "\<forall>k < length es. tso_ev_time (es ! k) = Suc k"
    and rankc: "\<forall>k < length es.
        tso_ev_vc (es ! k) (tso_ev_rank P (es ! k)) = tso_ev_time (es ! k)"
    and sees_hb: "\<forall>i j. i < length es \<longrightarrow> j < length es \<longrightarrow> i < j \<longrightarrow>
        (tso_sees P es j i \<longleftrightarrow> tso_hb es i j)"
    and hb: "tso_hb es i j"
  shows "vc_le (tso_ev_vc (es ! i)) (tso_ev_vc (es ! j))"
proof (unfold vc_le_def, intro allI)
  fix q
  have bounds: "i < j \<and> j < length es" using hb tso_hb_bounds by simp
  have i: "i < length es" using bounds by simp
  have j: "j < length es" using bounds by simp
  have orig_i: "tso_ev_vc (es ! i) q = 0 \<or>
      (\<exists>m. m < length es \<and> m \<le> i \<and> tso_ev_rank P (es ! m) = q \<and>
           tso_ev_time (es ! m) = tso_ev_vc (es ! i) q \<and> (m = i \<or> tso_hb es m i))"
    using orig i unfolding tso_clock_origin_def by blast
  show "tso_ev_vc (es ! i) q \<le> tso_ev_vc (es ! j) q"
  proof (cases "tso_ev_vc (es ! i) q = 0")
    case True then show ?thesis by simp
  next
    case False
    have exm: "\<exists>m. m < length es \<and> m \<le> i \<and> tso_ev_rank P (es ! m) = q \<and>
        tso_ev_time (es ! m) = tso_ev_vc (es ! i) q \<and> (m = i \<or> tso_hb es m i)"
      using orig_i False by blast
    then obtain m where m: "m < length es" and mi: "m \<le> i"
      and rankm: "tso_ev_rank P (es ! m) = q"
      and tm: "tso_ev_time (es ! m) = tso_ev_vc (es ! i) q"
      and hm: "m = i \<or> tso_hb es m i"
      by blast
    have hb_mj: "tso_hb es m j"
    proof (cases "m = i")
      case True then show ?thesis using hb by simp
    next
      case False
      then have "tso_hb es m i" using hm by simp
      then show ?thesis by (rule tso_hb.tso_hb_tr[OF _ hb])
    qed
    have mj: "m < j" using hb_mj tso_hb_bounds by simp
    have "tso_sees P es j m" using sees_hb m j mj hb_mj by blast
    then have "tso_ev_vc (es ! j) (tso_ev_rank P (es ! m)) \<ge> tso_ev_time (es ! m)"
      by (simp add: tso_sees_def tso_ev_rank_def)
    then show ?thesis using rankm tm by simp
  qed
qed

section \<open>Сохранение полного инварианта и характеризация\<close>

text \<open>
  Полный инвариант сохраняется при добавлении события. Структурная часть и
  происхождение уже сохранены. Для старых пар характеризация переносится.
  Для пар со новым событием доказаны оба направления между наблюдаемостью
  и happens-before. Монотонность затем следует из происхождения и
  характеризации.
\<close>

lemma tso_clock_inv_snoc:
  assumes inv: "tso_clock_inv P es C"
    and orig: "tso_clock_origin P es"
    and step_ok: "tso_step P actor s = Some s'"
    and step: "tso_clock_step P s actor (Suc (length es)) C = (C', vc)"
    and e_def: "e = TsoVcEvent actor (tso_step_local P s actor)
                      (tso_step_resource P s actor) (tso_step_write P s actor)
                      (Suc (length es)) vc"
  shows "tso_clock_inv P (es @ [e]) C'"
proof -
  have st: "tso_clock_struct P es C" by (rule tso_clock_inv_imp_struct[OF inv])
  have st': "tso_clock_struct P (es @ [e]) C'"
    by (rule tso_clock_struct_snoc[OF st step_ok step e_def])
  have orig': "tso_clock_origin P (es @ [e])"
    by (rule tso_clock_origin_snoc[OF st orig step_ok step e_def])
  have times': "\<forall>k < length (es @ [e]). tso_ev_time ((es @ [e]) ! k) = Suc k"
  proof (intro allI impI)
    fix k assume k: "k < length (es @ [e])"
    show "tso_ev_time ((es @ [e]) ! k) = Suc k" by (rule tso_clock_struct_time[OF st' k])
  qed
  have pids': "\<forall>k < length (es @ [e]).
      tso_actor_pid (tso_ev_actor ((es @ [e]) ! k)) < n_procs P"
  proof (intro allI impI)
    fix k assume k: "k < length (es @ [e])"
    show "tso_actor_pid (tso_ev_actor ((es @ [e]) ! k)) < n_procs P"
      by (rule tso_clock_struct_pid[OF st' k])
  qed
  have sees_hb':
    "\<forall>i j. i < length (es @ [e]) \<longrightarrow> j < length (es @ [e]) \<longrightarrow> i < j \<longrightarrow>
        (tso_sees P (es @ [e]) j i \<longleftrightarrow> tso_hb (es @ [e]) i j)"
  proof (intro allI impI)
    fix i j
    assume i: "i < length (es @ [e])" and j: "j < length (es @ [e])" and ij: "i < j"
    show "tso_sees P (es @ [e]) j i \<longleftrightarrow> tso_hb (es @ [e]) i j"
    proof (cases "j < length es")
      case True
      then have i_old: "i < length es" using ij by simp
      have "tso_sees P (es @ [e]) j i \<longleftrightarrow> tso_sees P es j i"
        by (rule tso_sees_snoc_old[OF i_old True])
      moreover have "tso_sees P es j i \<longleftrightarrow> tso_hb es i j"
        by (rule tso_clock_inv_sees[OF inv i_old True ij])
      moreover have "tso_hb (es @ [e]) i j \<longleftrightarrow> tso_hb es i j"
        by (rule tso_hb_snoc_same[OF i_old True])
      ultimately show ?thesis by simp
    next
      case False
      then have jn: "j = length es" using j by simp
      have i_old: "i < length es" using ij jn by simp
      show ?thesis
      proof
        assume "tso_sees P (es @ [e]) j i"
        then have "tso_sees P (es @ [e]) (length es) i" using jn by simp
        then show "tso_hb (es @ [e]) i j"
          using tso_sees_snoc_imp_hb[OF times' pids' orig' i_old] jn by simp
      next
        assume "tso_hb (es @ [e]) i j"
        then have "tso_hb (es @ [e]) i (length es)" using jn by simp
        then show "tso_sees P (es @ [e]) j i"
          using tso_hb_new_imp_sees[OF inv step_ok step e_def i_old] jn by simp
      qed
    qed
  qed
  have mono': "\<forall>i j. tso_hb (es @ [e]) i j \<longrightarrow>
      vc_le (tso_ev_vc ((es @ [e]) ! i)) (tso_ev_vc ((es @ [e]) ! j))"
  proof (intro allI impI)
    fix i j assume hb: "tso_hb (es @ [e]) i j"
    have rankc: "\<forall>k < length (es @ [e]).
        tso_ev_vc ((es @ [e]) ! k) (tso_ev_rank P ((es @ [e]) ! k)) =
        tso_ev_time ((es @ [e]) ! k)"
    proof (intro allI impI)
      fix k assume k: "k < length (es @ [e])"
      show "tso_ev_vc ((es @ [e]) ! k) (tso_ev_rank P ((es @ [e]) ! k)) =
            tso_ev_time ((es @ [e]) ! k)"
        by (rule tso_clock_struct_rank[OF st' k])
    qed
    show "vc_le (tso_ev_vc ((es @ [e]) ! i)) (tso_ev_vc ((es @ [e]) ! j))"
      by (rule tso_mono_from_origin_sees[OF orig' times' rankc sees_hb' hb])
  qed
  show ?thesis
    using st' sees_hb' mono' unfolding tso_clock_struct_def tso_clock_inv_def by blast
qed

text \<open>
  Воспроизведение конкатенации: сначала префикс, затем суффикс со смещением
  времени на длину префикса. Списки событий склеиваются.
\<close>

lemma tso_replay_append:
  "tso_replay P s C d (u @ v) =
     (case tso_replay P s C d u of
        None \<Rightarrow> None
      | Some (es, s1, C1) \<Rightarrow>
          (case tso_replay P s1 C1 (d + length u) v of
             None \<Rightarrow> None
           | Some (es', s2, C2) \<Rightarrow> Some (es @ es', s2, C2)))"
  by (induct u arbitrary: s C d) (auto split: option.splits prod.splits)

text \<open>
  Если воспроизведение префикса с одним актором успешно, то успешен префикс,
  последний шаг определён, часы обновлены, и список событий есть старый
  список плюс одно новое событие.
\<close>

lemma tso_replay_append_event:
  assumes rep: "tso_replay P s C d (u @ [actor]) = Some (es, s', C')"
  shows "\<exists>es0 s1 C1 vc.
      tso_replay P s C d u = Some (es0, s1, C1) \<and>
      tso_step P actor s1 = Some s' \<and>
      tso_clock_step P s1 actor (Suc (d + length u)) C1 = (C', vc) \<and>
      es = es0 @ [TsoVcEvent actor (tso_step_local P s1 actor)
                    (tso_step_resource P s1 actor) (tso_step_write P s1 actor)
                    (Suc (d + length u)) vc]"
proof -
  have split: "tso_replay P s C d (u @ [actor]) =
      (case tso_replay P s C d u of
         None \<Rightarrow> None
       | Some (es0, s1, C1) \<Rightarrow>
           (case tso_replay P s1 C1 (d + length u) [actor] of
              None \<Rightarrow> None
            | Some (es1, s2, C2) \<Rightarrow> Some (es0 @ es1, s2, C2)))"
    by (rule tso_replay_append)
  have pref: "\<exists>es0 s1 C1. tso_replay P s C d u = Some (es0, s1, C1)"
  proof (cases "tso_replay P s C d u")
    case None
    then show ?thesis using rep split by simp
  next
    case (Some triple)
    then show ?thesis by (cases triple) auto
  qed
  then obtain es0 s1 C1 where pre: "tso_replay P s C d u = Some (es0, s1, C1)"
    by blast
  have tail: "tso_replay P s1 C1 (d + length u) [actor] =
      (case tso_step P actor s1 of
         None \<Rightarrow> None
       | Some s2 \<Rightarrow>
           (case tso_clock_step P s1 actor (Suc (d + length u)) C1 of
              (C2, vc) \<Rightarrow>
                Some ([TsoVcEvent actor (tso_step_local P s1 actor)
                         (tso_step_resource P s1 actor) (tso_step_write P s1 actor)
                         (Suc (d + length u)) vc],
                      s2, C2)))"
    by (simp split: option.splits prod.splits)
  have step_some: "\<exists>s2. tso_step P actor s1 = Some s2"
  proof (cases "tso_step P actor s1")
    case None
    then have "tso_replay P s1 C1 (d + length u) [actor] = None" using tail by simp
    then show ?thesis using rep split pre by simp
  next
    case (Some s2)
    then show ?thesis by blast
  qed
  then obtain s2 where step: "tso_step P actor s1 = Some s2" by blast
  obtain C2 vc where clk: "tso_clock_step P s1 actor (Suc (d + length u)) C1 = (C2, vc)"
    by (cases "tso_clock_step P s1 actor (Suc (d + length u)) C1") auto
  have tail_some: "tso_replay P s1 C1 (d + length u) [actor] =
      Some ([TsoVcEvent actor (tso_step_local P s1 actor)
               (tso_step_resource P s1 actor) (tso_step_write P s1 actor)
               (Suc (d + length u)) vc],
            s2, C2)"
    using tail step clk by simp
  have es_eq: "es = es0 @ [TsoVcEvent actor (tso_step_local P s1 actor)
                    (tso_step_resource P s1 actor) (tso_step_write P s1 actor)
                    (Suc (d + length u)) vc]"
    and s_eq: "s' = s2"
    and c_eq: "C' = C2"
    using rep split pre tail_some by auto
  show ?thesis
  proof (intro exI conjI)
    show "tso_replay P s C d u = Some (es0, s1, C1)" by (rule pre)
    show "tso_step P actor s1 = Some s'" using step s_eq by simp
    show "tso_clock_step P s1 actor (Suc (d + length u)) C1 = (C', vc)"
      using clk c_eq by simp
    show "es = es0 @ [TsoVcEvent actor (tso_step_local P s1 actor)
              (tso_step_resource P s1 actor) (tso_step_write P s1 actor)
              (Suc (d + length u)) vc]"
      by (rule es_eq)
  qed
qed

text \<open>
  Успешное воспроизведение из начальных часов даёт полный инвариант и
  происхождение. Доказательство индукцией по длине трассы: пустой случай
  и шаг сохранения инварианта.
\<close>

lemma tso_replay_clock_inv:
  assumes "tso_replay P s tso_clock0 0 w = Some (es, s', C')"
  shows "tso_clock_inv P es C' \<and> tso_clock_origin P es"
  using assms
proof (induct w arbitrary: es s' C' rule: rev_induct)
  case Nil
  then have "es = []" and "C' = tso_clock0" by auto
  then show ?case using tso_clock_inv_empty tso_clock_origin_empty by simp
next
  case (snoc actor u)
  have app: "tso_replay P s tso_clock0 0 (u @ [actor]) = Some (es, s', C')"
    using snoc.prems by simp
  obtain es0 s1 C1 vc where
      pre: "tso_replay P s tso_clock0 0 u = Some (es0, s1, C1)"
    and step_ok: "tso_step P actor s1 = Some s'"
    and step: "tso_clock_step P s1 actor (Suc (0 + length u)) C1 = (C', vc)"
    and es_eq: "es = es0 @ [TsoVcEvent actor (tso_step_local P s1 actor)
                      (tso_step_resource P s1 actor) (tso_step_write P s1 actor)
                      (Suc (0 + length u)) vc]"
    using tso_replay_append_event[OF app] by blast
  have ih: "tso_clock_inv P es0 C1 \<and> tso_clock_origin P es0"
    using snoc.hyps pre by simp
  have len: "length es0 = length u"
    using tso_replay_length[OF pre] by simp
  have step': "tso_clock_step P s1 actor (Suc (length es0)) C1 = (C', vc)"
    using step len by simp
  have es_eq': "es = es0 @ [TsoVcEvent actor (tso_step_local P s1 actor)
                    (tso_step_resource P s1 actor) (tso_step_write P s1 actor)
                    (Suc (length es0)) vc]"
    using es_eq len by simp
  have "tso_clock_inv P es C'"
    using tso_clock_inv_snoc[OF _ _ step_ok step'] ih es_eq' by simp
  moreover have "tso_clock_origin P es"
  proof -
    have "tso_clock_struct P es0 C1" using ih by (simp add: tso_clock_inv_imp_struct)
    moreover have "tso_clock_origin P es0" using ih by simp
    ultimately show ?thesis
      using tso_clock_origin_snoc[OF _ _ step_ok step'] es_eq' by simp
  qed
  ultimately show ?case by simp
qed

text \<open>
  Главная теорема: на событиях успешного воспроизведения наблюдаемость по
  часам совпадает с happens-before. Это следует из полного инварианта
  воспроизведения.
\<close>

theorem tso_clocks_characterize_hb:
  assumes rep: "tso_replay P s tso_clock0 0 w = Some (es, s', C')"
    and i: "i < length es" and j: "j < length es" and ij: "i < j"
  shows "tso_sees P es j i \<longleftrightarrow> tso_hb es i j"
proof -
  have inv: "tso_clock_inv P es C'" using tso_replay_clock_inv[OF rep] by simp
  show ?thesis by (rule tso_clock_inv_sees[OF inv i j ij])
qed

text \<open>
  Та же характеризация для формы \<open>tso_replay0\<close>, которая возвращает только
  список событий.
\<close>

theorem tso_replay0_clocks_characterize_hb:
  assumes r0: "tso_replay0 P s w = Some es"
    and i: "i < length es" and j: "j < length es" and ij: "i < j"
  shows "tso_sees P es j i \<longleftrightarrow> tso_hb es i j"
proof -
  have "\<exists>s' C'. tso_replay P s tso_clock0 0 w = Some (es, s', C')"
  proof (cases "tso_replay P s tso_clock0 0 w")
    case None
    then show ?thesis using r0 by (simp add: tso_replay0_def)
  next
    case (Some triple)
    then obtain s' C' where "tso_replay P s tso_clock0 0 w = Some (es, s', C')"
      using r0 by (cases triple) (auto simp: tso_replay0_def)
    then show ?thesis by blast
  qed
  then obtain s' C' where "tso_replay P s tso_clock0 0 w = Some (es, s', C')"
    by blast
  then show ?thesis by (rule tso_clocks_characterize_hb[OF _ i j ij])
qed

end
