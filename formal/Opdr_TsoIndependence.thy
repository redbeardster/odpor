theory Opdr_TsoIndependence
  imports Opdr_Tso
begin

text \<open>
  Independence of TSO steps follows the checker.
  A TSO write is local. A read forwarded from the local buffer is local.
  A flush is a global write of the buffer head.
  Two distinct actors are independent when either step is local, they touch
  different resources, or neither step is a global write.
\<close>

text \<open>
  Структура файла. Сначала задаются ресурсы, локальность и конфликт акторов
  TSO, а также отношение независимости. Затем доказываются симметрия этих
  отношений и рамочные свойства шагов процессов и сброса. После этого
  независимость используется, чтобы сохранить разрешённость, чтение и
  значения памяти. В конце доказана коммутативность независимых шагов и
  ромбовидное свойство \<open>tso_diamond\<close>.
\<close>

section \<open>Ресурсы, локальность и конфликт акторов\<close>

text \<open>
  Ресурс TSO-операции. Чтение и \<open>Cas\<close> обращаются к памяти переменной.
  Записи в этой модели локальны: они только кладут значение в буфер.
  \<open>Lock\<close> и \<open>Unlock\<close> обращаются к мьютексу. Переход и барьер локальны.
  В отличие от SC-модели, обычная запись ещё не является глобальной
  записью в память.
\<close>

fun tso_op_resource :: "op \<Rightarrow> resource" where
  "tso_op_resource (Read x _) = RMem x"
| "tso_op_resource (WriteConst _ _) = RLocal"
| "tso_op_resource (WriteRegAdd _ _ _) = RLocal"
| "tso_op_resource (Cas x _ _ _) = RMem x"
| "tso_op_resource (Lock m) = RMutex m"
| "tso_op_resource (Unlock m) = RMutex m"
| "tso_op_resource (JumpIfZero _ _) = RLocal"
| "tso_op_resource Fence = RLocal"

text \<open>
  Признак глобальной записи операции. Истинно только для \<open>Cas\<close>, \<open>Lock\<close> и
  \<open>Unlock\<close>. Обычные TSO-записи здесь ложны, потому что они не меняют
  разделяемую память сразу. Это нужно, чтобы две локальные записи разных
  процессов считались независимыми.
\<close>

fun tso_op_write :: "op \<Rightarrow> bool" where
  "tso_op_write (Read _ _) = False"
| "tso_op_write (WriteConst _ _) = False"
| "tso_op_write (WriteRegAdd _ _ _) = False"
| "tso_op_write (Cas _ _ _ _) = True"
| "tso_op_write (Lock _) = True"
| "tso_op_write (Unlock _) = True"
| "tso_op_write (JumpIfZero _ _) = False"
| "tso_op_write Fence = False"

text \<open>
  Переменная в голове буфера процесса \<open>p\<close>. Если буфер пуст, результат
  \<open>None\<close>. Сброс пишет именно эту переменную, поэтому она задаёт ресурс
  актора \<open>AFlush p\<close>.
\<close>

definition flush_var :: "tso_state \<Rightarrow> pid \<Rightarrow> var option" where
  "flush_var s p =
     (case tbuf_of s p of
        [] \<Rightarrow> None
      | (x, _) # _ \<Rightarrow> Some x)"

text \<open>
  Локальность актора в данном состоянии. Процесс локален, если его операция
  есть локальное чтение из буфера или её ресурс равен \<open>RLocal\<close>. Сброс
  никогда не локален: он пишет в разделяемую память. Локальный шаг не
  конфликтует с шагами других акторов.
\<close>

definition tso_local_actor :: "tso_state \<Rightarrow> tactor \<Rightarrow> op option \<Rightarrow> bool" where
  "tso_local_actor s actor aopt \<longleftrightarrow>
     (case actor of
        AProc p \<Rightarrow>
          (case aopt of
             None \<Rightarrow> False
           | Some a \<Rightarrow> local_read s p a \<or> tso_op_resource a = RLocal)
      | AFlush _ \<Rightarrow> False)"

text \<open>
  Ресурс актора. Для процесса это ресурс его операции, если операция есть.
  Для сброса это память переменной в голове буфера. Значение \<open>None\<close>
  означает, что актор сейчас не обращается к глобальному ресурсу.
\<close>

definition tso_actor_resource :: "tso_state \<Rightarrow> tactor \<Rightarrow> op option \<Rightarrow> resource option" where
  "tso_actor_resource s actor aopt =
     (case actor of
        AProc _ \<Rightarrow>
          (case aopt of
             None \<Rightarrow> None
           | Some a \<Rightarrow> Some (tso_op_resource a))
      | AFlush p \<Rightarrow> map_option RMem (flush_var s p))"

text \<open>
  Признак глобальной записи актора. Для процесса это \<open>tso_op_write\<close> его
  операции. Сброс всегда считается записью, потому что он меняет память.
  Конфликт требует, чтобы хотя бы один из двух акторов был записью.
\<close>

definition tso_actor_write :: "tactor \<Rightarrow> op option \<Rightarrow> bool" where
  "tso_actor_write actor aopt \<longleftrightarrow>
     (case actor of
        AProc _ \<Rightarrow> (case aopt of None \<Rightarrow> False | Some a \<Rightarrow> tso_op_write a)
      | AFlush _ \<Rightarrow> True)"

text \<open>
  Операция актора в состоянии. Для процесса это следующая операция, для
  сброса — \<open>None\<close>. Определение совпадает по смыслу с \<open>tso_actor_op\<close> и
  используется при вычислении локальности, ресурса и конфликта.
\<close>

definition tso_actor_op_of :: "program \<Rightarrow> tactor \<Rightarrow> tso_state \<Rightarrow> op option" where
  "tso_actor_op_of P actor s =
     (case actor of
        AProc p \<Rightarrow> tso_next_op P p s
      | AFlush _ \<Rightarrow> None)"

text \<open>
  Конфликт двух акторов в состоянии \<open>s\<close>. Акторы различны, ни один не
  локален, они обращаются к одному и тому же существующему ресурсу, и хотя
  бы один из них выполняет глобальную запись. Два чтения одной переменной
  не конфликтуют. Конфликт запрещает безопасную перестановку шагов.
\<close>

definition tso_conflict :: "program \<Rightarrow> tso_state \<Rightarrow> tactor \<Rightarrow> tactor \<Rightarrow> bool" where
  "tso_conflict P s A B \<longleftrightarrow>
     A \<noteq> B \<and>
     \<not> tso_local_actor s A (tso_actor_op_of P A s) \<and>
     \<not> tso_local_actor s B (tso_actor_op_of P B s) \<and>
     tso_actor_resource s A (tso_actor_op_of P A s) =
       tso_actor_resource s B (tso_actor_op_of P B s) \<and>
     tso_actor_resource s A (tso_actor_op_of P A s) \<noteq> None \<and>
     (tso_actor_write A (tso_actor_op_of P A s) \<or>
      tso_actor_write B (tso_actor_op_of P B s))"

text \<open>
  Независимость двух акторов: они различны и не конфликтуют в состоянии
  \<open>s\<close>. Независимые шаги можно переставлять, сохраняя конечное состояние.
  Отношение зависит от состояния, потому что локальность чтения и ресурс
  сброса определяются буферами.
\<close>

definition tso_independent :: "program \<Rightarrow> tso_state \<Rightarrow> tactor \<Rightarrow> tactor \<Rightarrow> bool" where
  "tso_independent P s A B \<longleftrightarrow> A \<noteq> B \<and> \<not> tso_conflict P s A B"

section \<open>Симметрия конфликта и независимости\<close>

text \<open>
  Конфликт симметричен: если \<open>A\<close> конфликтует с \<open>B\<close>, то \<open>B\<close> конфликтует с
  \<open>A\<close>. Это нужно, чтобы независимость тоже была симметричной и ромб можно
  было применять в обоих порядках.
\<close>

lemma tso_conflict_sym:
  assumes conf: "tso_conflict P s A B"
  shows "tso_conflict P s B A"
proof -
  have parts: "A \<noteq> B \<and>
      \<not> tso_local_actor s A (tso_actor_op_of P A s) \<and>
      \<not> tso_local_actor s B (tso_actor_op_of P B s) \<and>
      tso_actor_resource s A (tso_actor_op_of P A s) =
        tso_actor_resource s B (tso_actor_op_of P B s) \<and>
      tso_actor_resource s A (tso_actor_op_of P A s) \<noteq> None \<and>
      (tso_actor_write A (tso_actor_op_of P A s) \<or>
       tso_actor_write B (tso_actor_op_of P B s))"
  proof -
    have "tso_conflict P s A B" using conf by simp
    then show ?thesis unfolding tso_conflict_def by this
  qed
  have ne: "B \<noteq> A" using parts by blast
  have lb: "\<not> tso_local_actor s B (tso_actor_op_of P B s)" using parts by blast
  have la: "\<not> tso_local_actor s A (tso_actor_op_of P A s)" using parts by blast
  have resAB: "tso_actor_resource s A (tso_actor_op_of P A s) =
      tso_actor_resource s B (tso_actor_op_of P B s)"
    using parts by blast
  have res: "tso_actor_resource s B (tso_actor_op_of P B s) =
      tso_actor_resource s A (tso_actor_op_of P A s)"
    using resAB by (rule sym)
  have someA: "tso_actor_resource s A (tso_actor_op_of P A s) \<noteq> None"
    using parts by blast
  have some: "tso_actor_resource s B (tso_actor_op_of P B s) \<noteq> None"
  proof
    assume "tso_actor_resource s B (tso_actor_op_of P B s) = None"
    then have "tso_actor_resource s A (tso_actor_op_of P A s) = None"
      using res by simp
    then show False using someA by simp
  qed
  have wr: "tso_actor_write B (tso_actor_op_of P B s) \<or>
      tso_actor_write A (tso_actor_op_of P A s)"
    using parts by blast
  show ?thesis
    unfolding tso_conflict_def
    using ne lb la res some wr by blast
qed

text \<open>
  Независимость симметрична. Следует из симметрии конфликта и различия
  акторов.
\<close>

lemma tso_independent_sym:
  "tso_independent P s A B \<Longrightarrow> tso_independent P s B A"
  by (auto simp: tso_independent_def dest: tso_conflict_sym)

text \<open>
  Правило введения конфликта: достаточно различия акторов, нелокальности,
  совпадения ресурсов с некоторым \<open>r\<close> и наличия хотя бы одной записи.
  Этим правилом в доказательствах строят конфликт из конкретных операций.
\<close>

lemma tso_conflictI:
  assumes ne: "A \<noteq> B"
    and la: "\<not> tso_local_actor s A (tso_actor_op_of P A s)"
    and lb: "\<not> tso_local_actor s B (tso_actor_op_of P B s)"
    and ra: "tso_actor_resource s A (tso_actor_op_of P A s) = Some r"
    and rb: "tso_actor_resource s B (tso_actor_op_of P B s) = Some r"
    and wr: "tso_actor_write A (tso_actor_op_of P A s) \<or>
             tso_actor_write B (tso_actor_op_of P B s)"
  shows "tso_conflict P s A B"
  unfolding tso_conflict_def
  using ne la lb ra rb wr by simp

section \<open>Рамочные свойства шагов процесса и сброса\<close>

text \<open>
  Два TSO-состояния равны, если совпадают все пять проекций. Лемма нужна
  в доказательствах коммутативности: равенство состояний сводится к
  равенству счётчиков, памяти, регистров, владельцев и буферов.
\<close>

lemma tso_state_eqI:
  assumes "tpc_of s = tpc_of t"
    and "tmem_of s = tmem_of t"
    and "treg_of s = treg_of t"
    and "towner_of s = towner_of t"
    and "tbuf_of s = tbuf_of t"
  shows "s = t"
  using assms by (cases s; cases t) simp

text \<open>
  Исполнение операции процесса \<open>p\<close> не меняет программный счётчик другого
  процесса \<open>q\<close>.
\<close>

lemma tso_exec_frame_pc:
  "q \<noteq> p \<Longrightarrow> tpc_of (tso_exec_op p a s) q = tpc_of s q"
  by (cases a) (simp_all split: if_splits)

text \<open>
  Исполнение операции процесса \<open>p\<close> не меняет регистры другого процесса.
\<close>

lemma tso_exec_frame_reg:
  "q \<noteq> p \<Longrightarrow> treg_of (tso_exec_op p a s) q = treg_of s q"
  by (cases a) (simp_all split: if_splits)

text \<open>
  Исполнение операции процесса \<open>p\<close> не меняет буфер другого процесса.
\<close>

lemma tso_exec_frame_buf:
  "q \<noteq> p \<Longrightarrow> tbuf_of (tso_exec_op p a s) q = tbuf_of s q"
  by (cases a) (simp_all split: if_splits)

text \<open>
  Если операция не является глобальной записью в переменную \<open>x\<close>, то её
  исполнение не меняет \<open>tmem_of s x\<close>. Единственная операция процесса,
  которая пишет память, — успешный \<open>Cas\<close>.
\<close>

lemma tso_exec_frame_mem:
  assumes "tso_op_resource a \<noteq> RMem x \<or> \<not> tso_op_write a"
  shows "tmem_of (tso_exec_op p a s) x = tmem_of s x"
  using assms by (cases a) (simp_all split: if_splits)

text \<open>
  Операция с локальным ресурсом не меняет разделяемую память целиком.
\<close>

lemma tso_exec_write_mem:
  "tso_op_resource a = RLocal \<Longrightarrow> tmem_of (tso_exec_op p a s) = tmem_of s"
  by (cases a) simp_all

text \<open>
  Операция с локальным ресурсом или с ресурсом памяти не меняет владельцев
  мьютексов. Менять владельца могут только \<open>Lock\<close> и \<open>Unlock\<close>.
\<close>

lemma tso_exec_write_owner:
  "tso_op_resource a = RLocal \<or> (\<exists>x. tso_op_resource a = RMem x) \<Longrightarrow>
     towner_of (tso_exec_op p a s) = towner_of s"
  by (cases a) (simp_all split: if_splits)

text \<open>
  Если буфер непуст, сброс записывает голову в память и оставляет хвост.
  Это развёртка \<open>tso_flush\<close> для непустого буфера.
\<close>

lemma tso_flush_nonempty:
  assumes "tbuf_of s p = (x, v) # bs"
  shows "tso_flush p s =
    s \<lparr> tmem_of := (tmem_of s)(x := v), tbuf_of := (tbuf_of s)(p := bs) \<rparr>"
  using assms by (simp add: tso_flush_def)

text \<open>
  Сброс не меняет программные счётчики.
\<close>

lemma tso_flush_pc [simp]: "tpc_of (tso_flush p s) = tpc_of s"
proof (cases "tbuf_of s p")
  case Nil
  then show ?thesis by (simp add: tso_flush_def)
next
  case (Cons entry bs)
  then obtain x v where "tbuf_of s p = (x, v) # bs" by (cases entry) auto
  then show ?thesis by (simp add: tso_flush_nonempty)
qed

text \<open>
  Сброс не меняет регистры.
\<close>

lemma tso_flush_reg [simp]: "treg_of (tso_flush p s) = treg_of s"
proof (cases "tbuf_of s p")
  case Nil
  then show ?thesis by (simp add: tso_flush_def)
next
  case (Cons entry bs)
  then obtain x v where "tbuf_of s p = (x, v) # bs" by (cases entry) auto
  then show ?thesis by (simp add: tso_flush_nonempty)
qed

text \<open>
  Сброс не меняет владельцев мьютексов.
\<close>

lemma tso_flush_owner [simp]: "towner_of (tso_flush p s) = towner_of s"
proof (cases "tbuf_of s p")
  case Nil
  then show ?thesis by (simp add: tso_flush_def)
next
  case (Cons entry bs)
  then obtain x v where "tbuf_of s p = (x, v) # bs" by (cases entry) auto
  then show ?thesis by (simp add: tso_flush_nonempty)
qed

text \<open>
  Сброс процесса \<open>p\<close> не меняет буфер другого процесса \<open>q\<close>.
\<close>

lemma tso_flush_other_buf:
  assumes "q \<noteq> p"
  shows "tbuf_of (tso_flush p s) q = tbuf_of s q"
proof (cases "tbuf_of s p")
  case Nil
  then show ?thesis by (simp add: tso_flush_def)
next
  case (Cons entry bs)
  then obtain x v where buf: "tbuf_of s p = (x, v) # bs" by (cases entry) auto
  then show ?thesis using assms by (simp add: tso_flush_nonempty)
qed

text \<open>
  Если сброс пишет переменную \<open>y\<close>, то память любой другой переменной \<open>x\<close>
  не меняется.
\<close>

lemma tso_flush_mem_other:
  assumes fv: "flush_var s p = Some y" and xy: "x \<noteq> y"
  shows "tmem_of (tso_flush p s) x = tmem_of s x"
proof (cases "tbuf_of s p")
  case Nil
  then show ?thesis using fv by (simp add: flush_var_def)
next
  case (Cons entry bs)
  then obtain z v where buf: "tbuf_of s p = (z, v) # bs" by (cases entry) auto
  have "z = y" using fv buf by (simp add: flush_var_def)
  then show ?thesis using buf xy by (simp add: tso_flush_nonempty)
qed

text \<open>
  Если в хвосте буфера нет \<open>x\<close> и голова относится к другой переменной, то
  и во всём буфере нет \<open>x\<close>. Вспомогательный факт о \<open>latest_buf\<close>.
\<close>

lemma latest_buf_none_flush:
  assumes "latest_buf bs x = None" and "y \<noteq> x"
  shows "latest_buf ((y, v) # bs) x = None"
  using assms by simp

text \<open>
  Сброс собственного буфера не меняет значение, которое процесс читает.
  Если после головы в буфере ещё есть запись \<open>x\<close>, чтение берёт её. Если
  голова как раз была последней записью \<open>x\<close>, то после сброса то же
  значение уже лежит в памяти. Иначе чтение и раньше, и позже идёт из
  памяти, которую сброс другой переменной не меняет.
\<close>

lemma tso_read_own_flush:
  assumes buf: "tbuf_of s p = (y, v) # bs"
  shows "tso_read (tso_flush p s) p x = tso_read s p x"
proof (cases "latest_buf bs x")
  case (Some w)
  have after: "tbuf_of (tso_flush p s) p = bs"
    using buf by (simp add: tso_flush_def)
  have "tso_read (tso_flush p s) p x = w"
    using after Some by (simp add: tso_read_def)
  moreover have "tso_read s p x = w"
    using buf Some by (simp add: tso_read_def)
  ultimately show ?thesis by simp
next
  case None
  have after_buf: "tbuf_of (tso_flush p s) p = bs"
    using buf by (simp add: tso_flush_def)
  show ?thesis
  proof (cases "y = x")
    case True
    have "tso_read s p x = v"
      using buf None True by (simp add: tso_read_def)
    moreover have "tmem_of (tso_flush p s) x = v"
      using buf True by (simp add: tso_flush_def)
    moreover have "latest_buf (tbuf_of (tso_flush p s) p) x = None"
      using after_buf None by simp
    ultimately show ?thesis by (simp add: tso_read_def)
  next
    case False
    have "tso_read s p x = tmem_of s x"
      using buf None False by (simp add: tso_read_def)
    moreover have "tmem_of (tso_flush p s) x = tmem_of s x"
      using buf False by (simp add: tso_flush_def)
    moreover have "latest_buf (tbuf_of (tso_flush p s) p) x = None"
      using after_buf None by simp
    ultimately show ?thesis by (simp add: tso_read_def)
  qed
qed

text \<open>
  Шаг процесса \<open>p\<close> не меняет следующую операцию другого процесса.
\<close>

lemma tso_next_frame_proc:
  assumes "q \<noteq> p"
  shows "tso_next_op P q (tso_exec_op p a s) = tso_next_op P q s"
  using assms by (simp add: tso_next_op_def tso_exec_frame_pc)

text \<open>
  Сброс не меняет следующую операцию никакого процесса, потому что не
  меняет программные счётчики.
\<close>

lemma tso_next_frame_flush:
  "tso_next_op P q (tso_flush p s) = tso_next_op P q s"
  by (simp add: tso_next_op_def)

text \<open>
  Шаг процесса \<open>p\<close> не меняет признак локального чтения другого процесса:
  чужой буфер остаётся тем же.
\<close>

lemma local_read_frame_proc:
  assumes qp: "q \<noteq> p"
  shows "local_read (tso_exec_op p a s) q b = local_read s q b"
  using qp by (cases b) (simp_all add: local_read_def tso_exec_frame_buf)

text \<open>
  Сброс процесса \<open>p\<close> не меняет признак локального чтения другого процесса.
\<close>

lemma local_read_frame_flush_other:
  assumes qp: "q \<noteq> p"
  shows "local_read (tso_flush p s) q b = local_read s q b"
  using qp by (cases b) (simp_all add: local_read_def tso_flush_other_buf)

text \<open>
  Разрешённость операции процесса зависит только от его буфера и от
  владельцев мьютексов. Если эти данные совпадают в двух состояниях,
  разрешённость переносится.
\<close>

lemma tso_enabled_op_frame_buf:
  assumes "tbuf_of t p = tbuf_of s p"
    and "towner_of t = towner_of s"
    and "tso_enabled_op P p a s"
  shows "tso_enabled_op P p a t"
  using assms by (cases a) auto

text \<open>
  Шаг процесса \<open>p\<close> не меняет переменную в голове буфера другого процесса.
\<close>

lemma flush_var_frame_proc:
  assumes "q \<noteq> p"
  shows "flush_var (tso_exec_op p a s) q = flush_var s q"
  using assms by (simp add: flush_var_def tso_exec_frame_buf)

section \<open>Достаточные условия независимости\<close>

text \<open>
  Достаточное условие независимости: акторы различны, и либо один из них
  локален, либо их ресурсы различны, либо ни один не является записью.
  Это прямое отрицание определения конфликта.
\<close>

lemma tso_writes_independent:
  assumes "A \<noteq> B"
    and "tso_local_actor s A (tso_actor_op_of P A s) \<or>
         tso_local_actor s B (tso_actor_op_of P B s) \<or>
         tso_actor_resource s A (tso_actor_op_of P A s) \<noteq>
           tso_actor_resource s B (tso_actor_op_of P B s) \<or>
         (\<not> tso_actor_write A (tso_actor_op_of P A s) \<and>
          \<not> tso_actor_write B (tso_actor_op_of P B s))"
  shows "tso_independent P s A B"
  using assms by (auto simp: tso_independent_def tso_conflict_def)

text \<open>
  Две TSO-записи разных процессов независимы: обе локальны, потому что
  только добавляют значения в свои буферы.
\<close>

lemma two_tso_writes_independent:
  assumes "p \<noteq> q"
    and "tso_next_op P p s = Some (WriteConst x v)"
    and "tso_next_op P q s = Some (WriteConst y w)"
  shows "tso_independent P s (AProc p) (AProc q)"
  using assms
  by (simp add: tso_independent_def tso_conflict_def tso_local_actor_def
        tso_actor_op_of_def tso_op_resource.simps)

text \<open>
  Локальное чтение процесса независимо от любого другого актора: оно не
  обращается к разделяемой памяти.
\<close>

lemma local_read_independent:
  assumes pq: "AProc p \<noteq> B"
    and rd: "tso_next_op P p s = Some (Read x r)"
    and loc: "local_read s p (Read x r)"
  shows "tso_independent P s (AProc p) B"
  using pq rd loc
  by (simp add: tso_independent_def tso_conflict_def tso_local_actor_def
        tso_actor_op_of_def)

text \<open>
  Как исполнение операции меняет собственный буфер процесса: запись
  добавляет пару в хвост, остальные операции буфер не меняют.
\<close>

lemma tso_exec_buf_self:
  "tbuf_of (tso_exec_op p a s) p =
     (case a of
        WriteConst x v \<Rightarrow> tbuf_of s p @ [(x, v)]
      | WriteRegAdd x r d \<Rightarrow> tbuf_of s p @ [(x, treg_of s p r + d)]
      | _ \<Rightarrow> tbuf_of s p)"
  by (cases a) (simp_all split: if_splits)

section \<open>Сохранение памяти, чтения и разрешённости\<close>

text \<open>
  Если процесс \<open>q\<close> делает нелокальное чтение \<open>x\<close>, а независимый процесс
  \<open>p\<close> делает свой шаг, то память \<open>x\<close> не меняется. Иначе шаг \<open>p\<close> был бы
  глобальной записью той же переменной и возник бы конфликт.
\<close>

lemma tso_nonlocal_read_mem_stable_proc:
  assumes pq: "p \<noteq> q"
    and ind: "tso_independent P s (AProc p) (AProc q)"
    and np: "tso_next_op P p s = Some a"
    and nq: "tso_next_op P q s = Some (Read x r)"
    and nloc: "\<not> local_read s q (Read x r)"
  shows "tmem_of (tso_exec_op p a s) x = tmem_of s x"
proof (cases "tso_op_write a \<and> tso_op_resource a = RMem x")
  case False
  then show ?thesis by (cases a) (simp_all split: if_splits)
next
  case True
  have nloc_p: "\<not> tso_local_actor s (AProc p) (Some a)"
  proof
    assume "tso_local_actor s (AProc p) (Some a)"
    then have "local_read s p a \<or> tso_op_resource a = RLocal"
      by (simp add: tso_local_actor_def)
    then show False using True by (cases a) (auto simp: local_read_def)
  qed
  have nloc_q: "\<not> tso_local_actor s (AProc q) (Some (Read x r))"
    using nloc by (simp add: tso_local_actor_def local_read_def)
  have ra: "tso_actor_resource s (AProc p) (tso_actor_op_of P (AProc p) s) = Some (RMem x)"
    using True np by (simp add: tso_actor_resource_def tso_actor_op_of_def)
  have rb: "tso_actor_resource s (AProc q) (tso_actor_op_of P (AProc q) s) = Some (RMem x)"
    using nq by (simp add: tso_actor_resource_def tso_actor_op_of_def)
  have wr: "tso_actor_write (AProc p) (tso_actor_op_of P (AProc p) s)"
    using True np by (simp add: tso_actor_write_def tso_actor_op_of_def)
  have ne: "AProc p \<noteq> AProc q" using pq by simp
  have la: "\<not> tso_local_actor s (AProc p) (tso_actor_op_of P (AProc p) s)"
    using nloc_p np by (simp add: tso_actor_op_of_def)
  have lb: "\<not> tso_local_actor s (AProc q) (tso_actor_op_of P (AProc q) s)"
    using nloc_q nq by (simp add: tso_actor_op_of_def)
  have "tso_conflict P s (AProc p) (AProc q)"
    by (rule tso_conflictI[OF ne la lb ra rb]) (simp add: wr)
  then have "\<not> tso_independent P s (AProc p) (AProc q)"
    by (simp add: tso_independent_def)
  then show ?thesis using ind by simp
qed

text \<open>
  Независимый сброс не меняет память переменной, которую другой процесс
  читает нелокально. Если сброс пишет другую переменную, память \<open>x\<close>
  сохраняется по рамочному свойству. Если ту же, возникает конфликт.
\<close>

lemma tso_nonlocal_read_mem_stable_flush:
  assumes ind: "tso_independent P s (AFlush p) (AProc q)"
    and en: "tso_enabled P (AFlush p) s"
    and nq: "tso_next_op P q s = Some (Read x r)"
    and nloc: "\<not> local_read s q (Read x r)"
  shows "tmem_of (tso_flush p s) x = tmem_of s x"
proof (cases "flush_var s p = Some x")
  case False
  have buf: "tbuf_of s p \<noteq> []" using en by (simp add: flush_enabled_iff)
  then obtain y v bs where shape: "tbuf_of s p = (y, v) # bs"
    by (cases "tbuf_of s p") auto
  have "flush_var s p = Some y" using shape by (simp add: flush_var_def)
  then have "y \<noteq> x" using False by simp
  then show ?thesis using shape by (simp add: tso_flush_nonempty)
next
  case True
  have nloc_f: "\<not> tso_local_actor s (AFlush p) None"
    by (simp add: tso_local_actor_def)
  have nloc_q: "\<not> tso_local_actor s (AProc q) (Some (Read x r))"
    using nloc by (simp add: tso_local_actor_def local_read_def)
  have ra: "tso_actor_resource s (AFlush p) (tso_actor_op_of P (AFlush p) s) = Some (RMem x)"
    using True by (simp add: tso_actor_resource_def tso_actor_op_of_def)
  have rb: "tso_actor_resource s (AProc q) (tso_actor_op_of P (AProc q) s) = Some (RMem x)"
    using nq by (simp add: tso_actor_resource_def tso_actor_op_of_def)
  have wr: "tso_actor_write (AFlush p) (tso_actor_op_of P (AFlush p) s)"
    by (simp add: tso_actor_write_def tso_actor_op_of_def)
  have ne: "AFlush p \<noteq> AProc q" by simp
  have la: "\<not> tso_local_actor s (AFlush p) (tso_actor_op_of P (AFlush p) s)"
    using nloc_f by (simp add: tso_actor_op_of_def)
  have lb: "\<not> tso_local_actor s (AProc q) (tso_actor_op_of P (AProc q) s)"
    using nloc_q nq by (simp add: tso_actor_op_of_def)
  have "tso_conflict P s (AFlush p) (AProc q)"
    by (rule tso_conflictI[OF ne la lb ra rb]) (simp add: wr)
  then have "\<not> tso_independent P s (AFlush p) (AProc q)"
    by (simp add: tso_independent_def)
  then show ?thesis using ind by simp
qed

text \<open>
  Независимый шаг другого процесса не меняет память переменной, к которой
  готовится \<open>Cas\<close>. Иначе этот шаг был бы конфликтующей записью.
\<close>

lemma tso_cas_mem_stable:
  assumes pq: "p \<noteq> q"
    and ind: "tso_independent P s (AProc p) (AProc q)"
    and np: "tso_next_op P p s = Some a"
    and nq: "tso_next_op P q s = Some (Cas x e n r)"
  shows "tmem_of (tso_exec_op p a s) x = tmem_of s x"
proof (cases "tso_op_write a \<and> tso_op_resource a = RMem x")
  case False
  then show ?thesis by (cases a) (simp_all split: if_splits)
next
  case True
  have nloc_p: "\<not> tso_local_actor s (AProc p) (Some a)"
    using True by (cases a) (auto simp: tso_local_actor_def local_read_def)
  have nloc_q: "\<not> tso_local_actor s (AProc q) (Some (Cas x e n r))"
    by (simp add: tso_local_actor_def local_read_def)
  have ra: "tso_actor_resource s (AProc p) (tso_actor_op_of P (AProc p) s) = Some (RMem x)"
    using True np by (simp add: tso_actor_resource_def tso_actor_op_of_def)
  have rb: "tso_actor_resource s (AProc q) (tso_actor_op_of P (AProc q) s) = Some (RMem x)"
    using nq by (simp add: tso_actor_resource_def tso_actor_op_of_def)
  have wr: "tso_actor_write (AProc q) (tso_actor_op_of P (AProc q) s)"
    using nq by (simp add: tso_actor_write_def tso_actor_op_of_def)
  have ne: "AProc p \<noteq> AProc q" using pq by simp
  have la: "\<not> tso_local_actor s (AProc p) (tso_actor_op_of P (AProc p) s)"
    using nloc_p np by (simp add: tso_actor_op_of_def)
  have lb: "\<not> tso_local_actor s (AProc q) (tso_actor_op_of P (AProc q) s)"
    using nloc_q nq by (simp add: tso_actor_op_of_def)
  have "tso_conflict P s (AProc p) (AProc q)"
    by (rule tso_conflictI[OF ne la lb ra rb]) (simp add: wr)
  then show ?thesis using ind by (simp add: tso_independent_def)
qed

text \<open>
  Независимый сброс не меняет память переменной чужого \<open>Cas\<close>.
\<close>

lemma tso_cas_mem_stable_flush:
  assumes ind: "tso_independent P s (AFlush p) (AProc q)"
    and en: "tso_enabled P (AFlush p) s"
    and nq: "tso_next_op P q s = Some (Cas x e n r)"
  shows "tmem_of (tso_flush p s) x = tmem_of s x"
proof (cases "flush_var s p = Some x")
  case False
  have buf: "tbuf_of s p \<noteq> []" using en by (simp add: flush_enabled_iff)
  then obtain y v bs where shape: "tbuf_of s p = (y, v) # bs"
    by (cases "tbuf_of s p") auto
  have "flush_var s p = Some y" using shape by (simp add: flush_var_def)
  then have "y \<noteq> x" using False by simp
  then show ?thesis using shape by (simp add: tso_flush_nonempty)
next
  case True
  have ra: "tso_actor_resource s (AFlush p) (tso_actor_op_of P (AFlush p) s) = Some (RMem x)"
    using True by (simp add: tso_actor_resource_def tso_actor_op_of_def)
  have rb: "tso_actor_resource s (AProc q) (tso_actor_op_of P (AProc q) s) = Some (RMem x)"
    using nq by (simp add: tso_actor_resource_def tso_actor_op_of_def)
  have wr: "tso_actor_write (AProc q) (tso_actor_op_of P (AProc q) s)"
    using nq by (simp add: tso_actor_write_def tso_actor_op_of_def)
  have ne: "AFlush p \<noteq> AProc q" by simp
  have la: "\<not> tso_local_actor s (AFlush p) (tso_actor_op_of P (AFlush p) s)"
    by (simp add: tso_local_actor_def tso_actor_op_of_def)
  have lb: "\<not> tso_local_actor s (AProc q) (tso_actor_op_of P (AProc q) s)"
    using nq by (simp add: tso_local_actor_def tso_actor_op_of_def local_read_def)
  have "tso_conflict P s (AFlush p) (AProc q)"
    by (rule tso_conflictI[OF ne la lb ra rb]) (simp add: wr)
  then show ?thesis using ind by (simp add: tso_independent_def)
qed

text \<open>
  Если процесс \<open>q\<close> собирается выполнить операцию над мьютексом \<open>m\<close>, то
  независимый шаг другого процесса не меняет владельца \<open>m\<close>.
\<close>

lemma tso_owner_stable_proc:
  assumes pq: "p \<noteq> q"
    and ind: "tso_independent P s (AProc p) (AProc q)"
    and np: "tso_next_op P p s = Some a"
    and nq: "tso_next_op P q s = Some b"
    and mut: "tso_op_resource b = RMutex m"
  shows "towner_of (tso_exec_op p a s) m = towner_of s m"
proof (cases "tso_op_resource a = RMutex m")
  case False
  then show ?thesis by (cases a) (simp_all split: if_splits)
next
  case True
  have wrb: "tso_op_write b" using mut by (cases b) auto
  have nloc_p: "\<not> tso_local_actor s (AProc p) (Some a)"
    using True by (cases a) (auto simp: tso_local_actor_def local_read_def)
  have nloc_q: "\<not> tso_local_actor s (AProc q) (Some b)"
    using mut by (cases b) (auto simp: tso_local_actor_def local_read_def)
  have ra: "tso_actor_resource s (AProc p) (tso_actor_op_of P (AProc p) s) = Some (RMutex m)"
    using True np by (simp add: tso_actor_resource_def tso_actor_op_of_def)
  have rb: "tso_actor_resource s (AProc q) (tso_actor_op_of P (AProc q) s) = Some (RMutex m)"
    using mut nq by (simp add: tso_actor_resource_def tso_actor_op_of_def)
  have wr: "tso_actor_write (AProc q) (tso_actor_op_of P (AProc q) s)"
    using wrb nq by (simp add: tso_actor_write_def tso_actor_op_of_def)
  have ne: "AProc p \<noteq> AProc q" using pq by simp
  have la: "\<not> tso_local_actor s (AProc p) (tso_actor_op_of P (AProc p) s)"
    using nloc_p np by (simp add: tso_actor_op_of_def)
  have lb: "\<not> tso_local_actor s (AProc q) (tso_actor_op_of P (AProc q) s)"
    using nloc_q nq by (simp add: tso_actor_op_of_def)
  have "tso_conflict P s (AProc p) (AProc q)"
    by (rule tso_conflictI[OF ne la lb ra rb]) (simp add: wr)
  then show ?thesis using ind by (simp add: tso_independent_def)
qed

text \<open>
  Если операция процесса \<open>q\<close> разрешена, то после независимого шага другого
  процесса она остаётся разрешённой. Для \<open>Lock\<close> и \<open>Unlock\<close> сохраняется
  владелец, для операций с пустым буфером сохраняется чужой буфер.
\<close>

lemma tso_enabled_op_after_proc:
  assumes pq: "p \<noteq> q"
    and ind: "tso_independent P s (AProc p) (AProc q)"
    and np: "tso_next_op P p s = Some a"
    and nq: "tso_next_op P q s = Some b"
    and en: "tso_enabled_op P q b s"
  shows "tso_enabled_op P q b (tso_exec_op p a s)"
proof (cases b)
  case (Lock m)
  have own: "towner_of s m = None" and buf: "tbuf_of s q = []"
    using en Lock by simp_all
  have "towner_of (tso_exec_op p a s) m = None"
    using pq ind np nq Lock own by (simp add: tso_owner_stable_proc)
  moreover have "tbuf_of (tso_exec_op p a s) q = []"
    using pq buf by (simp add: tso_exec_frame_buf)
  ultimately show ?thesis using en Lock by simp
next
  case (Unlock m)
  have own: "towner_of s m = Some q" using en Unlock by simp
  have "towner_of (tso_exec_op p a s) m = Some q"
    using pq ind np nq Unlock own by (simp add: tso_owner_stable_proc)
  then show ?thesis using en Unlock by simp
next
  case (Cas x e n r)
  have buf: "tbuf_of s q = []" using en Cas by simp
  have "tbuf_of (tso_exec_op p a s) q = []"
    using pq buf by (simp add: tso_exec_frame_buf)
  then show ?thesis using en Cas by simp
next
  case Fence
  have buf: "tbuf_of s q = []" using en Fence by simp
  have "tbuf_of (tso_exec_op p a s) q = []"
    using pq buf by (simp add: tso_exec_frame_buf)
  then show ?thesis using Fence by simp
next
  case (Read x r)
  then show ?thesis using en by simp
next
  case (WriteConst x v)
  then show ?thesis using en by simp
next
  case (WriteRegAdd x r d)
  then show ?thesis using en by simp
next
  case (JumpIfZero r t)
  then show ?thesis using en by simp
qed

text \<open>
  Разрешённая операция процесса остаётся разрешённой после независимого
  сброса. Чужой сброс не меняет буфер и владельцев. Собственный сброс
  возможен только при непустом буфере, а тогда \<open>Lock\<close>, \<open>Cas\<close> и \<open>Fence\<close>
  и так не были разрешены.
\<close>

lemma tso_enabled_op_after_flush:
  assumes ind: "tso_independent P s (AFlush p) (AProc q)"
    and enf: "tso_enabled P (AFlush p) s"
    and nq: "tso_next_op P q s = Some b"
    and en: "tso_enabled_op P q b s"
  shows "tso_enabled_op P q b (tso_flush p s)"
proof (cases "p = q")
  case False
  have qp: "q \<noteq> p" using False by simp
  have buf: "tbuf_of (tso_flush p s) q = tbuf_of s q"
    by (rule tso_flush_other_buf[OF qp])
  have own: "towner_of (tso_flush p s) = towner_of s" by simp
  show ?thesis
    by (rule tso_enabled_op_frame_buf[OF buf own en])
next
  case True
  have buf_ne: "tbuf_of s q \<noteq> []" using True enf by (simp add: flush_enabled_iff)
  show ?thesis
  proof (cases b)
    case (Lock m)
    then have "tbuf_of s q = []" using en by simp
    then show ?thesis using buf_ne by simp
  next
    case (Cas x e n r)
    then have "tbuf_of s q = []" using en by simp
    then show ?thesis using buf_ne by simp
  next
    case Fence
    then have "tbuf_of s q = []" using en by simp
    then show ?thesis using buf_ne by simp
  next
    case (Unlock m)
    then show ?thesis using en by simp
  next
    case (Read x r)
    then show ?thesis using en by simp
  next
    case (WriteConst x v)
    then show ?thesis using en by simp
  next
    case (WriteRegAdd x r d)
    then show ?thesis using en by simp
  next
    case (JumpIfZero r t)
    then show ?thesis using en by simp
  qed
qed

text \<open>
  Если актор \<open>B\<close> разрешён и независимый актор \<open>A\<close> делает шаг, то \<open>B\<close>
  остаётся разрешённым в новом состоянии. Это ключевое свойство для
  перестановки шагов: второй актор не теряет возможность исполниться.
\<close>

lemma tso_enabled_after:
  assumes ind: "tso_independent P s A B"
    and step: "tso_step P A s = Some s'"
    and enB: "tso_enabled P B s"
  shows "tso_enabled P B s'"
proof (cases B)
  case Bproc: (AProc q)
  have enq: "tso_enabled P (AProc q) s" using enB Bproc by simp
  obtain b where nq: "tso_next_op P q s = Some b" and enb: "tso_enabled_op P q b s"
    using enq by (auto simp: tso_enabled_def split: option.splits)
  have next': "tso_next_op P q s' = Some b"
  proof (cases A)
    case Aproc: (AProc p)
    have pq: "p \<noteq> q"
    proof
      assume "p = q"
      then have "A = B" using Aproc Bproc by simp
      then show False using ind by (simp add: tso_independent_def)
    qed
    have s'_eq: "s' = tso_exec_op p (the (tso_next_op P p s)) s"
      using step Aproc by (auto simp: tso_step_proc_some_iff)
    show ?thesis using nq pq s'_eq by (simp add: tso_next_frame_proc)
  next
    case Aflush: (AFlush p)
    have s'_eq: "s' = tso_flush p s" using step Aflush by (auto simp: tso_step_flush_some_iff)
    show ?thesis using nq s'_eq by (simp add: tso_next_frame_flush)
  qed
  have en': "tso_enabled_op P q b s'"
  proof (cases A)
    case Aproc: (AProc p)
    have pq: "p \<noteq> q"
    proof
      assume "p = q"
      then have "A = B" using Aproc Bproc by simp
      then show False using ind by (simp add: tso_independent_def)
    qed
    obtain a where np: "tso_next_op P p s = Some a" and s'_eq: "s' = tso_exec_op p a s"
      using step Aproc by (auto simp: tso_step_proc_some_iff)
    have ind': "tso_independent P s (AProc p) (AProc q)"
      using ind Aproc Bproc by simp
    show ?thesis
      using tso_enabled_op_after_proc[OF pq ind' np nq enb] s'_eq by simp
  next
    case Aflush: (AFlush p)
    have enf: "tso_enabled P (AFlush p) s" using step Aflush by (auto simp: tso_enabled_iff_step)
    have s'_eq: "s' = tso_flush p s" using step Aflush by (auto simp: tso_step_flush_some_iff)
    have ind': "tso_independent P s (AFlush p) (AProc q)"
      using ind Aflush Bproc by simp
    show ?thesis
      using tso_enabled_op_after_flush[OF ind' enf nq enb] s'_eq by simp
  qed
  show ?thesis using Bproc next' en' by (simp add: tso_enabled_def)
next
  case Bflush: (AFlush q)
  have qn: "q < n_procs P" and buf: "tbuf_of s q \<noteq> []"
    using enB Bflush by (auto simp: flush_enabled_iff)
  have buf': "tbuf_of s' q \<noteq> []"
  proof (cases A)
    case Aproc: (AProc p)
    obtain a where s'_eq: "s' = tso_exec_op p a s"
      using step Aproc by (auto simp: tso_step_proc_some_iff)
    show ?thesis
    proof (cases "p = q")
      case False
      then show ?thesis using buf s'_eq by (simp add: tso_exec_frame_buf)
    next
      case True
      have "tbuf_of s' q = tbuf_of s q \<or> (\<exists>e. tbuf_of s' q = tbuf_of s q @ [e])"
        using s'_eq True by (cases a) (auto simp: tso_exec_buf_self split: if_splits)
      then show ?thesis using buf by auto
    qed
  next
    case Aflush: (AFlush p)
    have pq: "p \<noteq> q"
    proof
      assume "p = q"
      then have "A = B" using Aflush Bflush by simp
      then show False using ind by (simp add: tso_independent_def)
    qed
    have qp: "q \<noteq> p" using pq by simp
    have s'_eq: "s' = tso_flush p s" using step Aflush by (auto simp: tso_step_flush_some_iff)
    show ?thesis using buf s'_eq tso_flush_other_buf[OF qp] by simp
  qed
  show ?thesis using Bflush qn buf' by (simp add: flush_enabled_iff)
qed

text \<open>
  Независимый шаг другого процесса не меняет значение, которое процесс
  читает. Локальное чтение зависит только от своего буфера, нелокальное —
  от памяти, которую независимый шаг не меняет.
\<close>

lemma tso_read_after_proc:
  assumes pq: "p \<noteq> q"
    and ind: "tso_independent P s (AProc p) (AProc q)"
    and np: "tso_next_op P p s = Some a"
    and nq: "tso_next_op P q s = Some (Read x r)"
  shows "tso_read (tso_exec_op p a s) q x = tso_read s q x"
proof (cases "local_read s q (Read x r)")
  case True
  have qp: "q \<noteq> p" using pq by simp
  have buf: "tbuf_of (tso_exec_op p a s) q = tbuf_of s q"
    by (rule tso_exec_frame_buf[OF qp])
  obtain v where lv: "latest_buf (tbuf_of s q) x = Some v"
    using True by (auto simp: local_read_def)
  have "tso_read s q x = v" using lv by (simp add: tso_read_def)
  moreover have "tso_read (tso_exec_op p a s) q x = v"
    using buf lv by (simp add: tso_read_def)
  ultimately show ?thesis by simp
next
  case False
  have qp: "q \<noteq> p" using pq by simp
  have buf: "tbuf_of (tso_exec_op p a s) q = tbuf_of s q"
    by (rule tso_exec_frame_buf[OF qp])
  have none: "latest_buf (tbuf_of s q) x = None"
    using False by (simp add: local_read_def)
  have mem: "tmem_of (tso_exec_op p a s) x = tmem_of s x"
    by (rule tso_nonlocal_read_mem_stable_proc[OF pq ind np nq False])
  have "tso_read s q x = tmem_of s x" using none by (simp add: tso_read_def)
  moreover have "tso_read (tso_exec_op p a s) q x = tmem_of (tso_exec_op p a s) x"
    using buf none by (simp add: tso_read_def)
  ultimately show ?thesis using mem by simp
qed

text \<open>
  Независимый сброс не меняет значение чтения процесса. Собственный сброс
  сохраняет читаемое значение по лемме \<open>tso_read_own_flush\<close>. Чужой сброс
  сохраняет буфер читателя и, при независимости, нужную ячейку памяти.
\<close>

lemma tso_read_after_flush:
  assumes ind: "tso_independent P s (AFlush p) (AProc q)"
    and enf: "tso_enabled P (AFlush p) s"
    and nq: "tso_next_op P q s = Some (Read x r)"
  shows "tso_read (tso_flush p s) q x = tso_read s q x"
proof (cases "p = q")
  case True
  have buf: "tbuf_of s p \<noteq> []" using enf by (simp add: flush_enabled_iff)
  then obtain y v bs where shape: "tbuf_of s p = (y, v) # bs"
    by (cases "tbuf_of s p") auto
  have "tso_read (tso_flush p s) p x = tso_read s p x"
    by (rule tso_read_own_flush[OF shape])
  then show ?thesis using True by simp
next
  case False
  have qp: "q \<noteq> p" using False by simp
  have buf: "tbuf_of (tso_flush p s) q = tbuf_of s q"
    by (rule tso_flush_other_buf[OF qp])
  show ?thesis
  proof (cases "local_read s q (Read x r)")
    case True
    obtain v where lv: "latest_buf (tbuf_of s q) x = Some v"
      using True by (auto simp: local_read_def)
    have "tso_read s q x = v" using lv by (simp add: tso_read_def)
    moreover have "tso_read (tso_flush p s) q x = v"
      using buf lv by (simp add: tso_read_def)
    ultimately show ?thesis by simp
  next
    case False
    have none: "latest_buf (tbuf_of s q) x = None"
      using False by (simp add: local_read_def)
    have mem: "tmem_of (tso_flush p s) x = tmem_of s x"
      by (rule tso_nonlocal_read_mem_stable_flush[OF ind enf nq False])
    have "tso_read s q x = tmem_of s x" using none by (simp add: tso_read_def)
    moreover have "tso_read (tso_flush p s) q x = tmem_of (tso_flush p s) x"
      using buf none by (simp add: tso_read_def)
    ultimately show ?thesis using mem by simp
  qed
qed

section \<open>Коммутативность независимых шагов\<close>

text \<open>
  Как исполнение операции меняет собственный счётчик процесса: переход
  ставит цель или следующий адрес, остальные операции увеличивают счётчик.
\<close>

lemma tso_exec_pc_self:
  "tpc_of (tso_exec_op p a s) p =
     (case a of
        JumpIfZero r t \<Rightarrow> if treg_of s p r = 0 then t else Suc (tpc_of s p)
      | _ \<Rightarrow> Suc (tpc_of s p))"
  by (cases a) simp_all

text \<open>
  Как исполнение операции меняет регистры процесса: чтение и \<open>Cas\<close> пишут
  целевой регистр, остальные операции регистры не меняют.
\<close>

lemma tso_exec_reg_self:
  "treg_of (tso_exec_op p a s) p r =
     (case a of
        Read x r' \<Rightarrow> if r = r' then tso_read s p x else treg_of s p r
      | Cas x e n r' \<Rightarrow>
          if r = r' then (if tmem_of s x = e then 1 else 0) else treg_of s p r
      | _ \<Rightarrow> treg_of s p r)"
  by (cases a) (simp_all split: if_splits)

text \<open>
  Независимые операции двух разных процессов коммутируют: исполнение в
  любом порядке даёт одно и то же состояние. Доказательство сравнивает
  все проекции и использует сохранение чтения, памяти \<open>Cas\<close> и владельцев.
\<close>

lemma tso_commute_procs:
  assumes pq: "p \<noteq> q"
    and ind: "tso_independent P s (AProc p) (AProc q)"
    and np: "tso_next_op P p s = Some a"
    and nq: "tso_next_op P q s = Some b"
  shows "tso_exec_op q b (tso_exec_op p a s) = tso_exec_op p a (tso_exec_op q b s)"
proof (rule tso_state_eqI)
  let ?L = "tso_exec_op q b (tso_exec_op p a s)"
  let ?R = "tso_exec_op p a (tso_exec_op q b s)"
  have reg_p: "treg_of (tso_exec_op q b s) p = treg_of s p"
    using pq by (simp add: tso_exec_frame_reg)
  have reg_q: "treg_of (tso_exec_op p a s) q = treg_of s q"
    using pq by (simp add: tso_exec_frame_reg)
  have pc_p: "tpc_of (tso_exec_op q b s) p = tpc_of s p"
    using pq by (simp add: tso_exec_frame_pc)
  have pc_q: "tpc_of (tso_exec_op p a s) q = tpc_of s q"
    using pq by (simp add: tso_exec_frame_pc)
  show "tpc_of ?L = tpc_of ?R"
  proof (rule ext)
    fix r
    show "tpc_of ?L r = tpc_of ?R r"
    proof (cases "r = p")
      case True
      have "tpc_of ?L p = tpc_of (tso_exec_op p a s) p"
        using pq by (simp add: tso_exec_frame_pc)
      moreover have "tpc_of ?R p = tpc_of (tso_exec_op p a (tso_exec_op q b s)) p"
        by simp
      moreover have "tpc_of (tso_exec_op p a s) p = tpc_of (tso_exec_op p a (tso_exec_op q b s)) p"
        using reg_p pc_p by (cases a) (simp_all add: tso_exec_pc_self)
      ultimately show ?thesis using True by simp
    next
      case False
      show ?thesis
      proof (cases "r = q")
        case True
        have "tpc_of ?L q = tpc_of (tso_exec_op q b (tso_exec_op p a s)) q" by simp
        moreover have "tpc_of ?R q = tpc_of (tso_exec_op q b s) q"
          using pq by (simp add: tso_exec_frame_pc)
        moreover have "tpc_of (tso_exec_op q b (tso_exec_op p a s)) q =
            tpc_of (tso_exec_op q b s) q"
          using reg_q pc_q by (cases b) (simp_all add: tso_exec_pc_self)
        ultimately show ?thesis using True by simp
      next
        case False
        then show ?thesis using \<open>r \<noteq> p\<close> pq
          by (simp add: tso_exec_frame_pc)
      qed
    qed
  qed
  show "treg_of ?L = treg_of ?R"
  proof (rule ext)+
    fix r k
    show "treg_of ?L r k = treg_of ?R r k"
    proof (cases "r = p")
      case True
      have read_p: "tso_read (tso_exec_op q b s) p x = tso_read s p x"
        if "a = Read x k'" for x k'
      proof -
        have ind': "tso_independent P s (AProc q) (AProc p)"
          using ind by (rule tso_independent_sym)
        have np': "tso_next_op P p s = Some (Read x k')" using np that by simp
        have qp: "q \<noteq> p" using pq by simp
        show ?thesis
          by (rule tso_read_after_proc[OF qp ind' nq np'])
      qed
      have cas_p: "tmem_of (tso_exec_op q b s) x = tmem_of s x"
        if "a = Cas x e n k'" for x e n k'
      proof -
        have ind': "tso_independent P s (AProc q) (AProc p)"
          using ind by (rule tso_independent_sym)
        have qp: "q \<noteq> p" using pq by simp
        have np': "tso_next_op P p s = Some (Cas x e n k')" using np that by simp
        show ?thesis
          by (rule tso_cas_mem_stable[OF qp ind' nq np'])
      qed
      have "treg_of ?L p k = treg_of (tso_exec_op p a s) p k"
        using pq by (simp add: tso_exec_frame_reg)
      moreover have "treg_of ?R p k = treg_of (tso_exec_op p a (tso_exec_op q b s)) p k"
        by simp
      moreover have "treg_of (tso_exec_op p a s) p k =
          treg_of (tso_exec_op p a (tso_exec_op q b s)) p k"
        using read_p cas_p reg_p by (cases a) (simp_all add: tso_exec_reg_self)
      ultimately show ?thesis using True by simp
    next
      case False
      show ?thesis
      proof (cases "r = q")
        case True
        have read_q: "tso_read (tso_exec_op p a s) q x = tso_read s q x"
          if "b = Read x k'" for x k'
        proof -
          have nq': "tso_next_op P q s = Some (Read x k')" using nq that by simp
          show ?thesis by (rule tso_read_after_proc[OF pq ind np nq'])
        qed
        have cas_q: "tmem_of (tso_exec_op p a s) x = tmem_of s x"
          if "b = Cas x e n k'" for x e n k'
          by (rule tso_cas_mem_stable[OF pq ind np]) (simp_all add: nq that)
        have "treg_of ?L q k = treg_of (tso_exec_op q b (tso_exec_op p a s)) q k" by simp
        moreover have "treg_of ?R q k = treg_of (tso_exec_op q b s) q k"
          using pq by (simp add: tso_exec_frame_reg)
        moreover have "treg_of (tso_exec_op q b (tso_exec_op p a s)) q k =
            treg_of (tso_exec_op q b s) q k"
          using read_q cas_q reg_q by (cases b) (simp_all add: tso_exec_reg_self)
        ultimately show ?thesis using True by simp
      next
        case False
        then show ?thesis using \<open>r \<noteq> p\<close>
          by (simp add: tso_exec_frame_reg)
      qed
    qed
  qed
  show "tmem_of ?L = tmem_of ?R"
  proof (rule ext)
    fix x
    have mem_a: "tmem_of (tso_exec_op p a t) x =
        (case a of Cas y e n _ \<Rightarrow> if y = x \<and> tmem_of t y = e then n else tmem_of t x
         | _ \<Rightarrow> tmem_of t x)" for t
      by (cases a) (simp_all split: if_splits)
    have mem_b: "tmem_of (tso_exec_op q b t) x =
        (case b of Cas y e n _ \<Rightarrow> if y = x \<and> tmem_of t y = e then n else tmem_of t x
         | _ \<Rightarrow> tmem_of t x)" for t
      by (cases b) (simp_all split: if_splits)
    show "tmem_of ?L x = tmem_of ?R x"
    proof (cases "\<exists>x1 e1 n1 r1. a = Cas x1 e1 n1 r1")
      case True
      then obtain x1 e1 n1 r1 where aCas: "a = Cas x1 e1 n1 r1" by blast
      show ?thesis
      proof (cases "\<exists>x2 e2 n2 r2. b = Cas x2 e2 n2 r2")
        case True
        then obtain x2 e2 n2 r2 where bCas: "b = Cas x2 e2 n2 r2" by blast
        show ?thesis
        proof (cases "x1 = x2")
          case True
          have "tso_conflict P s (AProc p) (AProc q)"
          proof -
            have ra: "tso_actor_resource s (AProc p) (tso_actor_op_of P (AProc p) s) = Some (RMem x1)"
              using np aCas by (simp add: tso_actor_resource_def tso_actor_op_of_def)
            have rb: "tso_actor_resource s (AProc q) (tso_actor_op_of P (AProc q) s) = Some (RMem x1)"
              using nq bCas True by (simp add: tso_actor_resource_def tso_actor_op_of_def)
            have wr: "tso_actor_write (AProc p) (tso_actor_op_of P (AProc p) s)"
              using np aCas by (simp add: tso_actor_write_def tso_actor_op_of_def)
            have ne: "AProc p \<noteq> AProc q" using pq by simp
            have la: "\<not> tso_local_actor s (AProc p) (tso_actor_op_of P (AProc p) s)"
              using np aCas by (simp add: tso_local_actor_def tso_actor_op_of_def local_read_def)
            have lb: "\<not> tso_local_actor s (AProc q) (tso_actor_op_of P (AProc q) s)"
              using nq bCas by (simp add: tso_local_actor_def tso_actor_op_of_def local_read_def)
            show ?thesis by (rule tso_conflictI[OF ne la lb ra rb]) (simp add: wr)
          qed
          then show ?thesis using ind by (simp add: tso_independent_def)
        next
          case False
          have "tmem_of (tso_exec_op p a s) x2 = tmem_of s x2"
            using aCas bCas False by (simp add: mem_a)
          moreover have "tmem_of (tso_exec_op q b s) x1 = tmem_of s x1"
            using aCas bCas False by (simp add: mem_b)
          ultimately show ?thesis using aCas bCas mem_a mem_b by (simp split: if_splits)
        qed
      next
        case False
        have not_cas: "\<not> (\<exists>x2 e2 n2 r2. b = Cas x2 e2 n2 r2)" using False by simp
        have "tmem_of (tso_exec_op q b s) x1 = tmem_of s x1"
        proof (cases "b = Cas x1 e1 n1 r1")
          case True
          then show ?thesis using not_cas by simp
        next
          case False
          have ind': "tso_independent P s (AProc q) (AProc p)"
            using ind by (rule tso_independent_sym)
          have np': "tso_next_op P p s = Some (Cas x1 e1 n1 r1)" using np aCas by simp
          have qp: "q \<noteq> p" using pq by simp
          show ?thesis by (rule tso_cas_mem_stable[OF qp ind' nq np'])
        qed
        then show ?thesis using aCas mem_a mem_b not_cas by (cases b) (simp_all split: if_splits)
      qed
    next
      case False
      have not_cas_a: "\<not> (\<exists>x1 e1 n1 r1. a = Cas x1 e1 n1 r1)" using False by simp
      show ?thesis
      proof (cases "\<exists>x2 e2 n2 r2. b = Cas x2 e2 n2 r2")
        case True
        then obtain x2 e2 n2 r2 where bCas: "b = Cas x2 e2 n2 r2" by blast
        have npCas: "tso_next_op P q s = Some (Cas x2 e2 n2 r2)" using nq bCas by simp
        have "tmem_of (tso_exec_op p a s) x2 = tmem_of s x2"
          by (rule tso_cas_mem_stable[OF pq ind np npCas])
        then show ?thesis using not_cas_a bCas mem_a mem_b by (cases a) (simp_all split: if_splits)
      next
        case False
        have not_cas_b: "\<not> (\<exists>x2 e2 n2 r2. b = Cas x2 e2 n2 r2)" using False by simp
        show ?thesis using not_cas_a not_cas_b mem_a mem_b by (cases a; cases b) simp_all
      qed
    qed
  qed
  show "towner_of ?L = towner_of ?R"
  proof (rule ext)
    fix m
    have own_a: "towner_of (tso_exec_op p a t) m =
        (case a of Lock m' \<Rightarrow> if m' = m then Some p else towner_of t m
         | Unlock m' \<Rightarrow> if m' = m then None else towner_of t m
         | _ \<Rightarrow> towner_of t m)" for t
      by (cases a) simp_all
    have own_b: "towner_of (tso_exec_op q b t) m =
        (case b of Lock m' \<Rightarrow> if m' = m then Some q else towner_of t m
         | Unlock m' \<Rightarrow> if m' = m then None else towner_of t m
         | _ \<Rightarrow> towner_of t m)" for t
      by (cases b) simp_all
    show "towner_of ?L m = towner_of ?R m"
    proof (cases "tso_op_resource a = RMutex m \<and> tso_op_resource b = RMutex m")
      case True
      have "tso_conflict P s (AProc p) (AProc q)"
      proof -
        have ra: "tso_actor_resource s (AProc p) (tso_actor_op_of P (AProc p) s) = Some (RMutex m)"
          using np True by (simp add: tso_actor_resource_def tso_actor_op_of_def)
        have rb: "tso_actor_resource s (AProc q) (tso_actor_op_of P (AProc q) s) = Some (RMutex m)"
          using nq True by (simp add: tso_actor_resource_def tso_actor_op_of_def)
        have wr: "tso_actor_write (AProc p) (tso_actor_op_of P (AProc p) s)"
          using np True by (cases a) (auto simp: tso_actor_write_def tso_actor_op_of_def)
        have ne: "AProc p \<noteq> AProc q" using pq by simp
        have la: "\<not> tso_local_actor s (AProc p) (tso_actor_op_of P (AProc p) s)"
          using np True by (cases a) (auto simp: tso_local_actor_def tso_actor_op_of_def local_read_def)
        have lb: "\<not> tso_local_actor s (AProc q) (tso_actor_op_of P (AProc q) s)"
          using nq True by (cases b) (auto simp: tso_local_actor_def tso_actor_op_of_def local_read_def)
        show ?thesis by (rule tso_conflictI[OF ne la lb ra rb]) (simp add: wr)
      qed
      then show ?thesis using ind by (simp add: tso_independent_def)
    next
      case False
      then show ?thesis using own_a own_b pq by (cases a; cases b) auto
    qed
  qed
  show "tbuf_of ?L = tbuf_of ?R"
  proof (rule ext)
    fix r
    show "tbuf_of ?L r = tbuf_of ?R r"
    proof (cases "r = p")
      case True
      have "tbuf_of ?L p = tbuf_of (tso_exec_op p a s) p"
        using pq by (simp add: tso_exec_frame_buf)
      moreover have "tbuf_of ?R p = tbuf_of (tso_exec_op p a (tso_exec_op q b s)) p"
        by simp
      moreover have "tbuf_of (tso_exec_op p a s) p =
          tbuf_of (tso_exec_op p a (tso_exec_op q b s)) p"
        using pq by (cases a) (simp_all add: tso_exec_buf_self tso_exec_frame_buf tso_exec_frame_reg)
      ultimately show ?thesis using True by simp
    next
      case False
      show ?thesis
      proof (cases "r = q")
        case True
        have "tbuf_of ?L q = tbuf_of (tso_exec_op q b (tso_exec_op p a s)) q" by simp
        moreover have "tbuf_of ?R q = tbuf_of (tso_exec_op q b s) q"
          using pq by (simp add: tso_exec_frame_buf)
        moreover have "tbuf_of (tso_exec_op q b (tso_exec_op p a s)) q =
            tbuf_of (tso_exec_op q b s) q"
          using pq by (cases b) (simp_all add: tso_exec_buf_self tso_exec_frame_buf tso_exec_frame_reg)
        ultimately show ?thesis using True by simp
      next
        case False
        then show ?thesis using \<open>r \<noteq> p\<close>
          by (simp add: tso_exec_frame_buf)
      qed
    qed
  qed
qed

text \<open>
  После сброса непустого буфера собственный буфер процесса равен хвосту.
\<close>

lemma tso_flush_buf_self:
  assumes "tbuf_of s p = (x, v) # bs"
  shows "tbuf_of (tso_flush p s) p = bs"
  using assms by (simp add: tso_flush_nonempty)

text \<open>
  Шаг процесса коммутирует с независимым сбросом другого процесса.
  Сброс не меняет локальные данные процесса, а шаг процесса не меняет
  чужой буфер; конфликт по памяти исключается независимостью.
\<close>

lemma tso_commute_proc_flush_other:
  assumes pq: "p \<noteq> q"
    and ind: "tso_independent P s (AProc p) (AFlush q)"
    and np: "tso_next_op P p s = Some a"
    and enf: "tso_enabled P (AFlush q) s"
  shows "tso_flush q (tso_exec_op p a s) = tso_exec_op p a (tso_flush q s)"
proof (rule tso_state_eqI)
  let ?L = "tso_flush q (tso_exec_op p a s)"
  let ?R = "tso_exec_op p a (tso_flush q s)"
  have qp: "q \<noteq> p" using pq by simp
  have bufq: "tbuf_of s q \<noteq> []" using enf by (simp add: flush_enabled_iff)
  then obtain y v bs where shape: "tbuf_of s q = (y, v) # bs"
    by (cases "tbuf_of s q") auto
  have buf_after: "tbuf_of (tso_exec_op p a s) q = (y, v) # bs"
    using shape qp by (simp add: tso_exec_frame_buf)
  show "tpc_of ?L = tpc_of ?R"
  proof (rule ext)
    fix r
    show "tpc_of ?L r = tpc_of ?R r"
    proof (cases "r = p")
      case True
      have "tpc_of ?L p = tpc_of (tso_exec_op p a s) p" by simp
      moreover have "tpc_of ?R p = tpc_of (tso_exec_op p a (tso_flush q s)) p" by simp
      moreover have "tpc_of (tso_exec_op p a s) p = tpc_of (tso_exec_op p a (tso_flush q s)) p"
        by (cases a) (simp_all add: tso_exec_pc_self)
      ultimately show ?thesis using True by simp
    next
      case False
      have "tpc_of ?L r = tpc_of s r"
        using False by (simp add: tso_exec_frame_pc)
      moreover have "tpc_of ?R r = tpc_of s r"
        using False by (simp add: tso_exec_frame_pc)
      ultimately show ?thesis by simp
    qed
  qed
  show "treg_of ?L = treg_of ?R"
  proof (rule ext)+
    fix r k
    show "treg_of ?L r k = treg_of ?R r k"
    proof (cases "r = p")
      case True
      have read_stable: "tso_read (tso_flush q s) p x = tso_read s p x"
        if "a = Read x k'" for x k'
      proof -
        have ind': "tso_independent P s (AFlush q) (AProc p)"
          using ind by (rule tso_independent_sym)
        have np': "tso_next_op P p s = Some (Read x k')" using np that by simp
        show ?thesis by (rule tso_read_after_flush[OF ind' enf np'])
      qed
      have cas_stable: "tmem_of (tso_flush q s) x = tmem_of s x"
        if "a = Cas x e n k'" for x e n k'
      proof -
        have ind': "tso_independent P s (AFlush q) (AProc p)"
          using ind by (rule tso_independent_sym)
        have np': "tso_next_op P p s = Some (Cas x e n k')" using np that by simp
        show ?thesis by (rule tso_cas_mem_stable_flush[OF ind' enf np'])
      qed
      have "treg_of ?L p k = treg_of (tso_exec_op p a s) p k" by simp
      moreover have "treg_of ?R p k = treg_of (tso_exec_op p a (tso_flush q s)) p k" by simp
      moreover have "treg_of (tso_exec_op p a s) p k =
          treg_of (tso_exec_op p a (tso_flush q s)) p k"
        using read_stable cas_stable by (cases a) (simp_all add: tso_exec_reg_self)
      ultimately show ?thesis using True by simp
    next
      case False
      then show ?thesis by (simp add: tso_exec_frame_reg pq)
    qed
  qed
  show "tmem_of ?L = tmem_of ?R"
  proof (rule ext)
    fix x
    have memL: "tmem_of ?L x = (if x = y then v else tmem_of (tso_exec_op p a s) x)"
      using buf_after by (simp add: tso_flush_nonempty)
    have memF: "tmem_of (tso_flush q s) x = (if x = y then v else tmem_of s x)"
      using shape by (simp add: tso_flush_nonempty)
    show "tmem_of ?L x = tmem_of ?R x"
    proof (cases "\<exists>e n r. a = Cas x e n r")
      case True
      then obtain e n r where cas: "a = Cas x e n r" by blast
      have npCas: "tso_next_op P p s = Some (Cas x e n r)" using np cas by simp
      have ind': "tso_independent P s (AFlush q) (AProc p)"
        using ind by (rule tso_independent_sym)
      have stable: "tmem_of (tso_flush q s) x = tmem_of s x"
        by (rule tso_cas_mem_stable_flush[OF ind' enf npCas])
      have xy: "x \<noteq> y"
      proof
        assume "x = y"
        then have fv: "flush_var s q = Some x" using shape by (simp add: flush_var_def)
        have "tso_conflict P s (AFlush q) (AProc p)"
        proof -
          have ra: "tso_actor_resource s (AFlush q) (tso_actor_op_of P (AFlush q) s) = Some (RMem x)"
            using fv by (simp add: tso_actor_resource_def tso_actor_op_of_def)
          have rb: "tso_actor_resource s (AProc p) (tso_actor_op_of P (AProc p) s) = Some (RMem x)"
            using npCas by (simp add: tso_actor_resource_def tso_actor_op_of_def)
          have wr: "tso_actor_write (AFlush q) (tso_actor_op_of P (AFlush q) s)"
            by (simp add: tso_actor_write_def tso_actor_op_of_def)
          have ne: "AFlush q \<noteq> AProc p" by simp
          have la: "\<not> tso_local_actor s (AFlush q) (tso_actor_op_of P (AFlush q) s)"
            by (simp add: tso_local_actor_def tso_actor_op_of_def)
          have lb: "\<not> tso_local_actor s (AProc p) (tso_actor_op_of P (AProc p) s)"
            using npCas by (simp add: tso_local_actor_def tso_actor_op_of_def local_read_def)
          show ?thesis by (rule tso_conflictI[OF ne la lb ra rb]) (simp add: wr)
        qed
        then show False using ind' by (simp add: tso_independent_def)
      qed
      have "tmem_of (tso_exec_op p a s) x = (if tmem_of s x = e then n else tmem_of s x)"
        using cas by (simp split: if_splits)
      moreover have "tmem_of ?L x = tmem_of (tso_exec_op p a s) x"
        using memL xy by simp
      moreover have "tmem_of ?R x = (if tmem_of (tso_flush q s) x = e then n else tmem_of (tso_flush q s) x)"
        using cas by (simp split: if_splits)
      ultimately show ?thesis using stable by simp
    next
      case False
      have no_cas: "\<not> (\<exists>e n r. a = Cas x e n r)" using False by simp
      have mem_exec: "tmem_of (tso_exec_op p a s) x = tmem_of s x"
        using no_cas by (cases a) (simp_all split: if_splits)
      have mem_exec_f: "tmem_of (tso_exec_op p a (tso_flush q s)) x = tmem_of (tso_flush q s) x"
        using no_cas by (cases a) (simp_all split: if_splits)
      show ?thesis
      proof (cases "x = y")
        case True
        have "tmem_of ?L x = v" using memL True mem_exec by simp
        moreover have "tmem_of ?R x = v" using mem_exec_f memF True by simp
        ultimately show ?thesis by simp
      next
        case False
        have "tmem_of ?L x = tmem_of s x" using memL False mem_exec by simp
        moreover have "tmem_of ?R x = tmem_of s x" using mem_exec_f memF False by simp
        ultimately show ?thesis by simp
      qed
    qed
  qed
  show "towner_of ?L = towner_of ?R"
  proof (rule ext)
    fix m
    have Lown: "towner_of ?L m = towner_of (tso_exec_op p a s) m" by simp
    have Rown: "towner_of ?R m = towner_of (tso_exec_op p a (tso_flush q s)) m" by simp
    have eqown: "towner_of (tso_exec_op p a s) m = towner_of (tso_exec_op p a (tso_flush q s)) m"
      by (cases a) simp_all
    show "towner_of ?L m = towner_of ?R m" using Lown Rown eqown by simp
  qed
  show "tbuf_of ?L = tbuf_of ?R"
  proof (rule ext)
    fix r
    show "tbuf_of ?L r = tbuf_of ?R r"
    proof (cases "r = q")
      case True
      have "tbuf_of ?L q = bs" using buf_after by (simp add: tso_flush_nonempty)
      moreover have "tbuf_of ?R q = bs"
      proof -
        have "tbuf_of (tso_flush q s) q = bs" using shape by (simp add: tso_flush_nonempty)
        moreover have "tbuf_of (tso_exec_op p a (tso_flush q s)) q = tbuf_of (tso_flush q s) q"
          using qp by (simp add: tso_exec_frame_buf)
        ultimately show ?thesis by simp
      qed
      ultimately show ?thesis using True by simp
    next
      case False
      show ?thesis
      proof (cases "r = p")
        case True
        have "tbuf_of ?L p = tbuf_of (tso_exec_op p a s) p"
          using pq by (simp add: tso_flush_other_buf)
        moreover have "tbuf_of ?R p = tbuf_of (tso_exec_op p a (tso_flush q s)) p" by simp
        moreover have "tbuf_of (tso_exec_op p a s) p = tbuf_of (tso_exec_op p a (tso_flush q s)) p"
          using pq by (cases a) (simp_all add: tso_exec_buf_self tso_flush_other_buf tso_exec_frame_reg)
        ultimately show ?thesis using True by simp
      next
        case False
        then show ?thesis using \<open>r \<noteq> q\<close> pq
          by (simp add: tso_flush_other_buf tso_exec_frame_buf)
      qed
    qed
  qed
qed

text \<open>
  Если список непуст, то снятие головы и последующее добавление элемента
  совпадает со снятием головы после добавления, а голова при добавлении
  в хвост не меняется. Это FIFO-тождество для буфера. Дальше в
  развитии модели лемма не используется; её смысл — сохранить порядок
  головы и хвоста при перестановке записи и сброса.
\<close>

lemma tso_append_pop:
  assumes "bs \<noteq> []"
  shows "tl bs @ [e] = tl (bs @ [e]) \<and> hd (bs @ [e]) = hd bs"
  using assms by (cases bs) auto

text \<open>
  Операция процесса коммутирует с собственным сбросом, если оба шага
  разрешены и независимы. Запись добавляется в хвост, поэтому порядок
  «сначала запись, потом сброс головы» совпадает с обратным. Чтение
  сохраняет значение по \<open>tso_read_own_flush\<close>. \<open>Lock\<close>, \<open>Cas\<close> и \<open>Fence\<close>
  при разрешённом сбросе невозможны, потому что требуют пустого буфера.
\<close>

lemma tso_commute_own_flush:
  assumes ind: "tso_independent P s (AProc p) (AFlush p)"
    and np: "tso_next_op P p s = Some a"
    and enp: "tso_enabled_op P p a s"
    and enf: "tso_enabled P (AFlush p) s"
  shows "tso_flush p (tso_exec_op p a s) = tso_exec_op p a (tso_flush p s)"
proof -
  have buf: "tbuf_of s p \<noteq> []" using enf by (simp add: flush_enabled_iff)
  then obtain y v bs where shape: "tbuf_of s p = (y, v) # bs"
    by (cases "tbuf_of s p") auto
  show ?thesis
  proof (cases a)
    case (WriteConst x w)
    have bufL: "tbuf_of (tso_exec_op p a s) p = (y, v) # bs @ [(x, w)]"
      using WriteConst shape by simp
    have bufR: "tbuf_of (tso_flush p s) p = bs"
      using shape by (simp add: tso_flush_nonempty)
    show ?thesis
    proof (rule tso_state_eqI)
      show "tpc_of (tso_flush p (tso_exec_op p a s)) = tpc_of (tso_exec_op p a (tso_flush p s))"
        using WriteConst by simp
      show "tmem_of (tso_flush p (tso_exec_op p a s)) = tmem_of (tso_exec_op p a (tso_flush p s))"
        using WriteConst bufL shape by (simp add: tso_flush_nonempty)
      show "treg_of (tso_flush p (tso_exec_op p a s)) = treg_of (tso_exec_op p a (tso_flush p s))"
        using WriteConst by simp
      show "towner_of (tso_flush p (tso_exec_op p a s)) = towner_of (tso_exec_op p a (tso_flush p s))"
        using WriteConst by simp
      show "tbuf_of (tso_flush p (tso_exec_op p a s)) = tbuf_of (tso_exec_op p a (tso_flush p s))"
      proof (rule ext)
        fix r
        show "tbuf_of (tso_flush p (tso_exec_op p a s)) r =
            tbuf_of (tso_exec_op p a (tso_flush p s)) r"
        proof (cases "r = p")
          case True
          have "tbuf_of (tso_flush p (tso_exec_op p a s)) p = bs @ [(x, w)]"
            using bufL by (simp add: tso_flush_nonempty)
          moreover have "tbuf_of (tso_exec_op p a (tso_flush p s)) p = bs @ [(x, w)]"
            using WriteConst bufR by simp
          ultimately show ?thesis using True by simp
        next
          case False
          have "tbuf_of (tso_flush p (tso_exec_op p a s)) r = tbuf_of s r"
            using False WriteConst by (simp add: tso_flush_other_buf)
          moreover have "tbuf_of (tso_exec_op p a (tso_flush p s)) r = tbuf_of s r"
            using False by (simp add: tso_exec_frame_buf tso_flush_other_buf)
          ultimately show ?thesis by simp
        qed
      qed
    qed
  next
    case (WriteRegAdd x r d)
    let ?w = "treg_of s p r + d"
    have bufL: "tbuf_of (tso_exec_op p a s) p = (y, v) # bs @ [(x, ?w)]"
      using WriteRegAdd shape by simp
    have bufR: "tbuf_of (tso_flush p s) p = bs"
      using shape by (simp add: tso_flush_nonempty)
    show ?thesis
    proof (rule tso_state_eqI)
      show "tpc_of (tso_flush p (tso_exec_op p a s)) = tpc_of (tso_exec_op p a (tso_flush p s))"
        using WriteRegAdd by simp
      show "tmem_of (tso_flush p (tso_exec_op p a s)) = tmem_of (tso_exec_op p a (tso_flush p s))"
        using WriteRegAdd bufL shape by (simp add: tso_flush_nonempty)
      show "treg_of (tso_flush p (tso_exec_op p a s)) = treg_of (tso_exec_op p a (tso_flush p s))"
        using WriteRegAdd by simp
      show "towner_of (tso_flush p (tso_exec_op p a s)) = towner_of (tso_exec_op p a (tso_flush p s))"
        using WriteRegAdd by simp
      show "tbuf_of (tso_flush p (tso_exec_op p a s)) = tbuf_of (tso_exec_op p a (tso_flush p s))"
      proof (rule ext)
        fix u
        show "tbuf_of (tso_flush p (tso_exec_op p a s)) u =
            tbuf_of (tso_exec_op p a (tso_flush p s)) u"
        proof (cases "u = p")
          case True
          have "tbuf_of (tso_flush p (tso_exec_op p a s)) p = bs @ [(x, ?w)]"
            using bufL by (simp add: tso_flush_nonempty)
          moreover have "tbuf_of (tso_exec_op p a (tso_flush p s)) p = bs @ [(x, ?w)]"
            using WriteRegAdd bufR by simp
          ultimately show ?thesis using True by simp
        next
          case False
          have "tbuf_of (tso_flush p (tso_exec_op p a s)) u = tbuf_of s u"
            using False WriteRegAdd by (simp add: tso_flush_other_buf)
          moreover have "tbuf_of (tso_exec_op p a (tso_flush p s)) u = tbuf_of s u"
            using False by (simp add: tso_exec_frame_buf tso_flush_other_buf)
          ultimately show ?thesis by simp
        qed
      qed
    qed
  next
    case (Read x r)
    have read_eq: "tso_read (tso_flush p s) p x = tso_read s p x"
      by (rule tso_read_own_flush[OF shape])
    have exec: "tbuf_of (tso_exec_op p a s) p = (y, v) # bs"
      using Read shape by simp
    show ?thesis
    proof (rule tso_state_eqI)
      show "tpc_of (tso_flush p (tso_exec_op p a s)) = tpc_of (tso_exec_op p a (tso_flush p s))"
        using Read by simp
      show "tmem_of (tso_flush p (tso_exec_op p a s)) = tmem_of (tso_exec_op p a (tso_flush p s))"
        using Read exec shape by (simp add: tso_flush_nonempty)
      show "treg_of (tso_flush p (tso_exec_op p a s)) = treg_of (tso_exec_op p a (tso_flush p s))"
        using Read read_eq by (simp add: tso_exec_reg_self)
      show "towner_of (tso_flush p (tso_exec_op p a s)) = towner_of (tso_exec_op p a (tso_flush p s))"
        using Read by simp
      show "tbuf_of (tso_flush p (tso_exec_op p a s)) = tbuf_of (tso_exec_op p a (tso_flush p s))"
      proof (rule ext)
        fix u
        show "tbuf_of (tso_flush p (tso_exec_op p a s)) u =
            tbuf_of (tso_exec_op p a (tso_flush p s)) u"
        proof (cases "u = p")
          case True
          have "tbuf_of (tso_flush p (tso_exec_op p a s)) p = bs"
            using exec by (simp add: tso_flush_nonempty)
          moreover have "tbuf_of (tso_flush p s) p = bs"
            using shape by (simp add: tso_flush_nonempty)
          moreover have "tbuf_of (tso_exec_op p a (tso_flush p s)) p = bs"
            using Read calculation(2) by simp
          ultimately show ?thesis using True by simp
        next
          case False
          have "tbuf_of (tso_flush p (tso_exec_op p a s)) u = tbuf_of s u"
            using False Read by (simp add: tso_flush_other_buf)
          moreover have "tbuf_of (tso_exec_op p a (tso_flush p s)) u = tbuf_of s u"
            using False by (simp add: tso_exec_frame_buf tso_flush_other_buf)
          ultimately show ?thesis by simp
        qed
      qed
    qed
  next
    case (JumpIfZero r t)
    show ?thesis
      using JumpIfZero shape by (simp add: tso_flush_nonempty tso_state_eqI)
  next
    case (Unlock m)
    show ?thesis
      using Unlock shape by (simp add: tso_flush_nonempty tso_state_eqI)
  next
    case (Lock m)
    then have "tbuf_of s p = []" using enp by simp
    then show ?thesis using buf by simp
  next
    case (Cas x e n r)
    then have "tbuf_of s p = []" using enp by simp
    then show ?thesis using buf by simp
  next
    case Fence
    then have "tbuf_of s p = []" using enp by simp
    then show ?thesis using buf by simp
  qed
qed

text \<open>
  Два независимых сброса разных процессов коммутируют. Независимость
  означает, что они пишут разные переменные, поэтому итоговая память и
  буферы не зависят от порядка.
\<close>

lemma tso_commute_flushes:
  assumes pq: "p \<noteq> q"
    and ind: "tso_independent P s (AFlush p) (AFlush q)"
    and enp: "tso_enabled P (AFlush p) s"
    and enq: "tso_enabled P (AFlush q) s"
  shows "tso_flush q (tso_flush p s) = tso_flush p (tso_flush q s)"
proof -
  have bufp: "tbuf_of s p \<noteq> []" using enp by (simp add: flush_enabled_iff)
  have bufq: "tbuf_of s q \<noteq> []" using enq by (simp add: flush_enabled_iff)
  then obtain x v bsp where shapep: "tbuf_of s p = (x, v) # bsp"
    using bufp by (cases "tbuf_of s p") auto
  obtain y w bsq where shapeq: "tbuf_of s q = (y, w) # bsq"
    using bufq by (cases "tbuf_of s q") auto
  have xy: "x \<noteq> y"
  proof
    assume "x = y"
    then have "tso_conflict P s (AFlush p) (AFlush q)"
    proof -
      have ra: "tso_actor_resource s (AFlush p) (tso_actor_op_of P (AFlush p) s) = Some (RMem x)"
        using shapep by (simp add: tso_actor_resource_def tso_actor_op_of_def flush_var_def)
      have rb: "tso_actor_resource s (AFlush q) (tso_actor_op_of P (AFlush q) s) = Some (RMem x)"
        using shapeq \<open>x = y\<close> by (simp add: tso_actor_resource_def tso_actor_op_of_def flush_var_def)
      have wr: "tso_actor_write (AFlush p) (tso_actor_op_of P (AFlush p) s)"
        by (simp add: tso_actor_write_def tso_actor_op_of_def)
      have ne: "AFlush p \<noteq> AFlush q" using pq by simp
      have la: "\<not> tso_local_actor s (AFlush p) (tso_actor_op_of P (AFlush p) s)"
        by (simp add: tso_local_actor_def tso_actor_op_of_def)
      have lb: "\<not> tso_local_actor s (AFlush q) (tso_actor_op_of P (AFlush q) s)"
        by (simp add: tso_local_actor_def tso_actor_op_of_def)
      show ?thesis by (rule tso_conflictI[OF ne la lb ra rb]) (simp add: wr)
    qed
    then show False using ind by (simp add: tso_independent_def)
  qed
  have qp: "q \<noteq> p" using pq by simp
  show ?thesis
  proof (rule tso_state_eqI)
    show "tpc_of (tso_flush q (tso_flush p s)) = tpc_of (tso_flush p (tso_flush q s))" by simp
    show "treg_of (tso_flush q (tso_flush p s)) = treg_of (tso_flush p (tso_flush q s))" by simp
    show "towner_of (tso_flush q (tso_flush p s)) = towner_of (tso_flush p (tso_flush q s))" by simp
    show "tbuf_of (tso_flush q (tso_flush p s)) = tbuf_of (tso_flush p (tso_flush q s))"
    proof (rule ext)
      fix r
      show "tbuf_of (tso_flush q (tso_flush p s)) r = tbuf_of (tso_flush p (tso_flush q s)) r"
      proof (cases "r = p")
        case True
        have bufp1: "tbuf_of (tso_flush p s) p = bsp" using shapep by (simp add: tso_flush_nonempty)
        have "tbuf_of (tso_flush q (tso_flush p s)) p = bsp"
          using pq bufp1 by (simp add: tso_flush_other_buf)
        moreover have bufq1: "tbuf_of (tso_flush q s) p = (x, v) # bsp"
          using pq shapep by (simp add: tso_flush_other_buf)
        moreover have "tbuf_of (tso_flush p (tso_flush q s)) p = bsp"
          using bufq1 by (simp add: tso_flush_nonempty)
        ultimately show ?thesis using True by simp
      next
        case False
        show ?thesis
        proof (cases "r = q")
          case True
          have bufq1: "tbuf_of (tso_flush q s) q = bsq" using shapeq by (simp add: tso_flush_nonempty)
          have "tbuf_of (tso_flush p (tso_flush q s)) q = bsq"
            using qp bufq1 by (simp add: tso_flush_other_buf)
          moreover have bufp1: "tbuf_of (tso_flush p s) q = (y, w) # bsq"
            using qp shapeq by (simp add: tso_flush_other_buf)
          moreover have "tbuf_of (tso_flush q (tso_flush p s)) q = bsq"
            using bufp1 by (simp add: tso_flush_nonempty)
          ultimately show ?thesis using True by simp
        next
          case False
          then show ?thesis using \<open>r \<noteq> p\<close>
            by (simp add: tso_flush_other_buf)
        qed
      qed
    qed
    show "tmem_of (tso_flush q (tso_flush p s)) = tmem_of (tso_flush p (tso_flush q s))"
    proof (rule ext)
      fix z
      have fp: "tmem_of (tso_flush p s) z = (if z = x then v else tmem_of s z)"
        using shapep by (simp add: tso_flush_nonempty)
      have fq: "tmem_of (tso_flush q s) z = (if z = y then w else tmem_of s z)"
        using shapeq by (simp add: tso_flush_nonempty)
      have bufq': "tbuf_of (tso_flush p s) q = (y, w) # bsq"
        using shapeq qp by (simp add: tso_flush_other_buf)
      have bufp': "tbuf_of (tso_flush q s) p = (x, v) # bsp"
        using shapep pq by (simp add: tso_flush_other_buf)
      have left: "tmem_of (tso_flush q (tso_flush p s)) z =
          (if z = y then w else tmem_of (tso_flush p s) z)"
        using bufq' by (simp add: tso_flush_nonempty)
      have right: "tmem_of (tso_flush p (tso_flush q s)) z =
          (if z = x then v else tmem_of (tso_flush q s) z)"
        using bufp' by (simp add: tso_flush_nonempty)
      show "tmem_of (tso_flush q (tso_flush p s)) z = tmem_of (tso_flush p (tso_flush q s)) z"
        using left right fp fq xy by auto
    qed
  qed
qed

section \<open>Ромбовидное свойство\<close>

text \<open>
  Ромбовидное свойство TSO. Если два различных актора независимы и оба
  разрешены, то каждый может сделать шаг после другого, и оба порядка
  приводят к одному состоянию. Теорема собирает сохранение разрешённости
  и коммутативность всех пар видов акторов. На ней основана перестановка
  соседних независимых шагов в трассах.
\<close>

theorem tso_diamond:
  assumes ind: "tso_independent P s A B"
    and enA: "tso_enabled P A s"
    and enB: "tso_enabled P B s"
  shows "\<exists>sA sB sAB sBA.
      tso_step P A s = Some sA \<and>
      tso_step P B s = Some sB \<and>
      tso_step P B sA = Some sBA \<and>
      tso_step P A sB = Some sAB \<and>
      sAB = sBA"
proof -
  obtain sA where stepA: "tso_step P A s = Some sA"
    using enA by (auto simp: tso_enabled_iff_step)
  obtain sB where stepB: "tso_step P B s = Some sB"
    using enB by (auto simp: tso_enabled_iff_step)
  have enB': "tso_enabled P B sA" by (rule tso_enabled_after[OF ind stepA enB])
  have indBA: "tso_independent P s B A" using ind by (rule tso_independent_sym)
  have enA': "tso_enabled P A sB" by (rule tso_enabled_after[OF indBA stepB enA])
  obtain sBA where stepBA: "tso_step P B sA = Some sBA"
    using enB' by (auto simp: tso_enabled_iff_step)
  obtain sAB where stepAB: "tso_step P A sB = Some sAB"
    using enA' by (auto simp: tso_enabled_iff_step)
  have same: "sAB = sBA"
  proof (cases A)
    case Aproc: (AProc p)
    obtain a where np: "tso_next_op P p s = Some a" and sAeq: "sA = tso_exec_op p a s"
      and enp: "tso_enabled_op P p a s"
      using stepA Aproc by (auto simp: tso_step_proc_some_iff)
    show ?thesis
    proof (cases B)
      case Bproc: (AProc q)
      have pq: "p \<noteq> q"
      proof
        assume "p = q"
        then have "A = B" using Aproc Bproc by simp
        then show False using ind by (simp add: tso_independent_def)
      qed
      obtain b where nq: "tso_next_op P q s = Some b" and sBeq: "sB = tso_exec_op q b s"
        using stepB Bproc by (auto simp: tso_step_proc_some_iff)
      have ind': "tso_independent P s (AProc p) (AProc q)"
        using ind Aproc Bproc by simp
      have comm: "tso_exec_op q b (tso_exec_op p a s) = tso_exec_op p a (tso_exec_op q b s)"
        by (rule tso_commute_procs[OF pq ind' np nq])
      have nq': "tso_next_op P q sA = Some b"
        using nq pq sAeq by (simp add: tso_next_frame_proc)
      have np': "tso_next_op P p sB = Some a"
        using np pq sBeq by (simp add: tso_next_frame_proc)
      have "sBA = tso_exec_op q b sA"
        using stepBA Bproc nq' by (auto simp: tso_step_proc_some_iff)
      moreover have "sAB = tso_exec_op p a sB"
        using stepAB Aproc np' by (auto simp: tso_step_proc_some_iff)
      ultimately show ?thesis using comm sAeq sBeq by simp
    next
      case Bflush: (AFlush q)
      have sBeq: "sB = tso_flush q s" using stepB Bflush by (auto simp: tso_step_flush_some_iff)
      have enf: "tso_enabled P (AFlush q) s" using enB Bflush by simp
      show ?thesis
      proof (cases "p = q")
        case True
        have ind': "tso_independent P s (AProc p) (AFlush p)"
          using ind Aproc Bflush True by simp
        have enf_p: "tso_enabled P (AFlush p) s" using enf True by simp
        have comm: "tso_flush p (tso_exec_op p a s) = tso_exec_op p a (tso_flush p s)"
          by (rule tso_commute_own_flush[OF ind' np enp enf_p])
        have "sBA = tso_flush p sA"
          using stepBA Bflush True by (auto simp: tso_step_flush_some_iff)
        moreover have np': "tso_next_op P p sB = Some a"
          using np sBeq by (simp add: tso_next_frame_flush)
        moreover have "sAB = tso_exec_op p a sB"
          using stepAB Aproc np' by (auto simp: tso_step_proc_some_iff)
        ultimately show ?thesis using comm sAeq sBeq True by simp
      next
        case False
        have ind': "tso_independent P s (AProc p) (AFlush q)"
          using ind Aproc Bflush by simp
        have comm: "tso_flush q (tso_exec_op p a s) = tso_exec_op p a (tso_flush q s)"
          by (rule tso_commute_proc_flush_other[OF False ind' np enf])
        have "sBA = tso_flush q sA"
          using stepBA Bflush by (auto simp: tso_step_flush_some_iff)
        moreover have np': "tso_next_op P p sB = Some a"
          using np sBeq by (simp add: tso_next_frame_flush)
        moreover have "sAB = tso_exec_op p a sB"
          using stepAB Aproc np' by (auto simp: tso_step_proc_some_iff)
        ultimately show ?thesis using comm sAeq sBeq by simp
      qed
    qed
  next
    case Aflush: (AFlush p)
    have sAeq: "sA = tso_flush p s" using stepA Aflush by (auto simp: tso_step_flush_some_iff)
    have enf: "tso_enabled P (AFlush p) s" using enA Aflush by simp
    show ?thesis
    proof (cases B)
      case Bproc: (AProc q)
      obtain b where nq: "tso_next_op P q s = Some b" and sBeq: "sB = tso_exec_op q b s"
        and enq: "tso_enabled_op P q b s"
        using stepB Bproc by (auto simp: tso_step_proc_some_iff)
      have ind': "tso_independent P s (AProc q) (AFlush p)"
        using ind Aflush Bproc by (simp add: tso_independent_sym)
      show ?thesis
      proof (cases "p = q")
        case True
        have nq_p: "tso_next_op P p s = Some b" using nq True by simp
        have enq_p: "tso_enabled_op P p b s" using enq True by simp
        have ind_p: "tso_independent P s (AProc p) (AFlush p)" using ind' True by simp
        have comm: "tso_flush p (tso_exec_op p b s) = tso_exec_op p b (tso_flush p s)"
          by (rule tso_commute_own_flush[OF ind_p nq_p enq_p enf])
        have nq': "tso_next_op P p sA = Some b"
          using nq sAeq True by (simp add: tso_next_frame_flush)
        have "sBA = tso_exec_op p b sA"
          using stepBA Bproc nq' True by (auto simp: tso_step_proc_some_iff)
        moreover have "sAB = tso_flush p sB"
          using stepAB Aflush by (auto simp: tso_step_flush_some_iff)
        ultimately show ?thesis using comm sAeq sBeq True by simp
      next
        case False
        have qp: "q \<noteq> p" using False by simp
        have comm: "tso_flush p (tso_exec_op q b s) = tso_exec_op q b (tso_flush p s)"
          by (rule tso_commute_proc_flush_other[OF qp ind' nq enf])
        have nq': "tso_next_op P q sA = Some b"
          using nq sAeq by (simp add: tso_next_frame_flush)
        have "sBA = tso_exec_op q b sA"
          using stepBA Bproc nq' by (auto simp: tso_step_proc_some_iff)
        moreover have "sAB = tso_flush p sB"
          using stepAB Aflush by (auto simp: tso_step_flush_some_iff)
        ultimately show ?thesis using comm sAeq sBeq by simp
      qed
    next
      case Bflush: (AFlush q)
      have pq: "p \<noteq> q"
      proof
        assume "p = q"
        then have "A = B" using Aflush Bflush by simp
        then show False using ind by (simp add: tso_independent_def)
      qed
      have sBeq: "sB = tso_flush q s" using stepB Bflush by (auto simp: tso_step_flush_some_iff)
      have enq: "tso_enabled P (AFlush q) s" using enB Bflush by simp
      have ind': "tso_independent P s (AFlush p) (AFlush q)"
        using ind Aflush Bflush by simp
      have comm: "tso_flush q (tso_flush p s) = tso_flush p (tso_flush q s)"
        by (rule tso_commute_flushes[OF pq ind' enf enq])
      have "sBA = tso_flush q sA"
        using stepBA Bflush by (auto simp: tso_step_flush_some_iff)
      moreover have "sAB = tso_flush p sB"
        using stepAB Aflush by (auto simp: tso_step_flush_some_iff)
      ultimately show ?thesis using comm sAeq sBeq by simp
    qed
  qed
  show ?thesis using stepA stepB stepBA stepAB same by blast
qed

end
