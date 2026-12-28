theory Opdr_Tso
  imports Opdr_Language "HOL-Library.Datatype_Records"
begin

declare datatype_record_update [simp]

text \<open>
  Operational TSO semantics of the checker.
  Each process has a FIFO store buffer. A write is appended to that buffer.
  A read takes the latest matching buffered value, otherwise shared memory.
  The flush actor of a process writes the oldest buffered entry to memory.
  \<open>Fence\<close>, \<open>Cas\<close> and \<open>Lock\<close> are enabled only when the local buffer is empty.
  \<open>Unlock\<close> is enabled only for the current owner, as in the SC model.
  The Rust checker uses the same ownership condition and, like this model,
  does not require an empty buffer for \<open>Unlock\<close>.
\<close>

text \<open>
  Структура файла. Сначала задаются акторы TSO и состояние с FIFO-буферами
  записи. Затем определяются чтение с пересылкой из буфера, условия
  разрешённости операций и шаги процессов и сброса. После этого вводятся
  захват и откат шага для поиска в глубину. Вспомогательные леммы о
  проекциях записи, чтении буфера и корректности отката завершают теорию
  понятиями терминального и завершённого состояния.
\<close>

section \<open>Акторы, состояние и начальные данные\<close>

text \<open>
  Тип актора TSO. \<open>AProc p\<close> — процесс \<open>p\<close>, выполняющий очередную операцию
  программы. \<open>AFlush p\<close> — актор сброса, который переносит голову буфера
  процесса \<open>p\<close> в разделяемую память. Оба вида шагов нужны, потому что
  запись в модели TSO сначала попадает в локальный буфер и лишь позже
  становится видимой другим процессам.
\<close>

datatype tactor = AProc pid | AFlush pid

text \<open>
  Состояние TSO-исполнения. \<open>tpc_of\<close> хранит программные счётчики,
  \<open>tmem_of\<close> — разделяемую память, \<open>treg_of\<close> — регистры процессов,
  \<open>towner_of\<close> — владельцев мьютексов, \<open>tbuf_of\<close> — FIFO-буфер записи
  каждого процесса. Буфер отличает эту модель от последовательной
  согласованности: запись ещё не обязана быть видна в памяти.
\<close>

datatype_record tso_state =
  tpc_of :: "pid \<Rightarrow> nat"
  tmem_of :: "var \<Rightarrow> val"
  treg_of :: "pid \<Rightarrow> reg \<Rightarrow> val"
  towner_of :: "mutex \<Rightarrow> pid option"
  tbuf_of :: "pid \<Rightarrow> (var \<times> val) list"

text \<open>
  Начальное состояние: все счётчики и ячейки равны нулю, мьютексы свободны,
  буферы пусты. С этого состояния начинаются все TSO-исполнения проверщика.
\<close>

definition initial_tso_state :: tso_state where
  "initial_tso_state =
     \<lparr> tpc_of = (\<lambda>_. 0),
       tmem_of = (\<lambda>_. 0),
       treg_of = (\<lambda>_ _. 0),
       towner_of = (\<lambda>_. None),
       tbuf_of = (\<lambda>_. []) \<rparr>"

section \<open>Чтение из буфера, разрешённость и шаги\<close>

text \<open>
  Следующая операция процесса \<open>p\<close> в состоянии \<open>s\<close>. Если процесс существует
  и его счётчик ещё не вышел за конец кода, возвращается операция по текущему
  счётчику; иначе \<open>None\<close>. Это позволяет шагу процесса отличить завершение
  кода от отсутствия разрешённой операции.
\<close>

definition tso_next_op :: "program \<Rightarrow> pid \<Rightarrow> tso_state \<Rightarrow> op option" where
  "tso_next_op P p s =
     (if p < n_procs P \<and> tpc_of s p < length (code P p)
      then Some (code P p ! tpc_of s p)
      else None)"

text \<open>
  Последнее значение переменной \<open>x\<close> в FIFO-буфере. Функция просматривает
  список от головы к хвосту и берёт самое позднее вхождение \<open>x\<close>, то есть
  запись, добавленную позже всех. Если переменной в буфере нет, результат
  \<open>None\<close>. Именно это значение читает процесс, пока запись ещё не сброшена.
\<close>

fun latest_buf :: "(var \<times> val) list \<Rightarrow> var \<Rightarrow> val option" where
  "latest_buf [] _ = None"
| "latest_buf ((y, v) # bs) x =
     (case latest_buf bs x of
        Some w \<Rightarrow> Some w
      | None \<Rightarrow> if y = x then Some v else None)"

text \<open>
  TSO-чтение переменной \<open>x\<close> процессом \<open>p\<close>. Если в локальном буфере есть
  запись этой переменной, берётся последнее такое значение; иначе читается
  разделяемая память. Так моделируется пересылка из буфера записи.
\<close>

definition tso_read :: "tso_state \<Rightarrow> pid \<Rightarrow> var \<Rightarrow> val" where
  "tso_read s p x =
     (case latest_buf (tbuf_of s p) x of
        Some v \<Rightarrow> v
      | None \<Rightarrow> tmem_of s x)"

text \<open>
  Признак локального чтения: операция является чтением, и переменная уже
  есть в буфере процесса. Такое чтение не обращается к разделяемой памяти
  и потому не конфликтует с чужими записями той же переменной.
\<close>

definition local_read :: "tso_state \<Rightarrow> pid \<Rightarrow> op \<Rightarrow> bool" where
  "local_read s p a \<longleftrightarrow>
     (case a of
        Read x _ \<Rightarrow> latest_buf (tbuf_of s p) x \<noteq> None
      | _ \<Rightarrow> False)"

text \<open>
  Разрешённость конкретной операции процесса. \<open>Lock\<close>, \<open>Cas\<close> и \<open>Fence\<close>
  требуют пустого локального буфера; \<open>Lock\<close> дополнительно требует свободный
  мьютекс. \<open>Unlock\<close> требует, чтобы процесс был текущим владельцем, и, как
  в проверщике, не требует пустого буфера. Остальные операции разрешены, если
  они корректны относительно программы.
\<close>

fun tso_enabled_op :: "program \<Rightarrow> pid \<Rightarrow> op \<Rightarrow> tso_state \<Rightarrow> bool" where
  "tso_enabled_op P p (Lock m) s \<longleftrightarrow>
     op_wf P (Lock m) \<and> towner_of s m = None \<and> tbuf_of s p = []"
| "tso_enabled_op P p (Unlock m) s \<longleftrightarrow>
     op_wf P (Unlock m) \<and> towner_of s m = Some p"
| "tso_enabled_op P p (Cas x e n r) s \<longleftrightarrow>
     op_wf P (Cas x e n r) \<and> tbuf_of s p = []"
| "tso_enabled_op P p Fence s \<longleftrightarrow> tbuf_of s p = []"
| "tso_enabled_op P p a s \<longleftrightarrow> op_wf P a"

text \<open>
  Разрешённость актора. Процесс разрешён, если у него есть следующая операция
  и она разрешена. Сброс разрешён, если процесс существует и его буфер непуст.
  Это множество разрешённых акторов задаёт возможные шаги из состояния.
\<close>

definition tso_enabled :: "program \<Rightarrow> tactor \<Rightarrow> tso_state \<Rightarrow> bool" where
  "tso_enabled P actor s \<longleftrightarrow>
     (case actor of
        AProc p \<Rightarrow>
          (case tso_next_op P p s of
             None \<Rightarrow> False
           | Some a \<Rightarrow> tso_enabled_op P p a s)
      | AFlush p \<Rightarrow> p < n_procs P \<and> tbuf_of s p \<noteq> [])"

text \<open>
  Исполнение операции процесса \<open>p\<close> без проверки разрешённости. Чтение пишет
  результат \<open>tso_read\<close> в регистр. Записи добавляют пару в хвост буфера.
  Успешный \<open>Cas\<close> меняет память и пишет 1, неуспешный пишет 0. \<open>Lock\<close> и
  \<open>Unlock\<close> меняют владельца мьютекса. \<open>JumpIfZero\<close> меняет счётчик по регистру.
  \<open>Fence\<close> только продвигает счётчик. Все операции, кроме перехода, увеличивают
  счётчик на единицу.
\<close>

fun tso_exec_op :: "pid \<Rightarrow> op \<Rightarrow> tso_state \<Rightarrow> tso_state" where
  "tso_exec_op p (Read x r) s =
     s \<lparr> tpc_of := (tpc_of s)(p := Suc (tpc_of s p)),
         treg_of := (treg_of s)(p := (treg_of s p)(r := tso_read s p x)) \<rparr>"
| "tso_exec_op p (WriteConst x v) s =
     s \<lparr> tpc_of := (tpc_of s)(p := Suc (tpc_of s p)),
         tbuf_of := (tbuf_of s)(p := tbuf_of s p @ [(x, v)]) \<rparr>"
| "tso_exec_op p (WriteRegAdd x r d) s =
     s \<lparr> tpc_of := (tpc_of s)(p := Suc (tpc_of s p)),
         tbuf_of := (tbuf_of s)(p := tbuf_of s p @ [(x, treg_of s p r + d)]) \<rparr>"
| "tso_exec_op p (Cas x e n r) s =
     (if tmem_of s x = e
      then s \<lparr> tpc_of := (tpc_of s)(p := Suc (tpc_of s p)),
               tmem_of := (tmem_of s)(x := n),
               treg_of := (treg_of s)(p := (treg_of s p)(r := 1)) \<rparr>
      else s \<lparr> tpc_of := (tpc_of s)(p := Suc (tpc_of s p)),
               treg_of := (treg_of s)(p := (treg_of s p)(r := 0)) \<rparr>)"
| "tso_exec_op p (Lock m) s =
     s \<lparr> tpc_of := (tpc_of s)(p := Suc (tpc_of s p)),
         towner_of := (towner_of s)(m := Some p) \<rparr>"
| "tso_exec_op p (Unlock m) s =
     s \<lparr> tpc_of := (tpc_of s)(p := Suc (tpc_of s p)),
         towner_of := (towner_of s)(m := None) \<rparr>"
| "tso_exec_op p (JumpIfZero r t) s =
     s \<lparr> tpc_of := (tpc_of s)(p := if treg_of s p r = 0 then t else Suc (tpc_of s p)) \<rparr>"
| "tso_exec_op p Fence s =
     s \<lparr> tpc_of := (tpc_of s)(p := Suc (tpc_of s p)) \<rparr>"

text \<open>
  Сброс головы буфера процесса \<open>p\<close> в разделяемую память. Если буфер пуст,
  состояние не меняется. Иначе самая старая пара \<open>(x, v)\<close> записывается в
  память, а хвост буфера сохраняется. Так отложенная запись становится
  видимой другим процессам.
\<close>

definition tso_flush :: "pid \<Rightarrow> tso_state \<Rightarrow> tso_state" where
  "tso_flush p s =
     (case tbuf_of s p of
        [] \<Rightarrow> s
      | (x, v) # bs \<Rightarrow>
          s \<lparr> tmem_of := (tmem_of s)(x := v),
              tbuf_of := (tbuf_of s)(p := bs) \<rparr>)"

text \<open>
  Один шаг TSO. Для процесса шаг возможен, только если есть следующая
  операция и она разрешена; тогда исполняется \<open>tso_exec_op\<close>. Для сброса шаг
  возможен, если буфер непуст; тогда исполняется \<open>tso_flush\<close>. Иначе шаг
  не определён. Это основная переходная функция модели.
\<close>

definition tso_step :: "program \<Rightarrow> tactor \<Rightarrow> tso_state \<Rightarrow> tso_state option" where
  "tso_step P actor s =
     (case actor of
        AProc p \<Rightarrow>
          (case tso_next_op P p s of
             None \<Rightarrow> None
           | Some a \<Rightarrow> if tso_enabled_op P p a s then Some (tso_exec_op p a s) else None)
      | AFlush p \<Rightarrow>
          if p < n_procs P \<and> tbuf_of s p \<noteq> [] then Some (tso_flush p s) else None)"

text \<open>
  Исполнение конечной последовательности акторов из состояния \<open>s\<close>. Пустой
  список оставляет состояние без изменения. Если очередной шаг невозможен,
  всё исполнение считается неуспешным. Результат — конечное состояние либо
  \<open>None\<close>.
\<close>

fun tso_run :: "program \<Rightarrow> tso_state \<Rightarrow> tactor list \<Rightarrow> tso_state option" where
  "tso_run P s [] = Some s"
| "tso_run P s (actor # w) =
     (case tso_step P actor s of
        None \<Rightarrow> None
      | Some s' \<Rightarrow> tso_run P s' w)"

section \<open>Захват и откат шага\<close>

text \<open>
  Запись для отката одного TSO-шага. Варианты сохраняют ровно те поля,
  которые шаг мог изменить: счётчик, регистр, длину буфера, сброшенную
  ячейку памяти вместе со старым буфером, результат \<open>Cas\<close> или владельца
  мьютекса. Эти данные нужны поиску, чтобы вернуться к предыдущему состоянию
  без полного копирования.
\<close>

datatype tso_undo =
    TUPc pid nat
  | TUReg pid nat reg val
  | TUBuf pid nat
  | TUFlush pid var val "(var \<times> val) list"
  | TUCas pid nat var val reg val
  | TUMutex pid nat mutex "pid option"

text \<open>
  Захват данных для отката шага в состоянии до исполнения. Для сброса
  сохраняются переменная головы буфера, старое значение памяти и весь буфер.
  Для процесса вид записи зависит от операции: чтение сохраняет регистр,
  запись — только счётчик, \<open>Cas\<close> — память и регистр, операции с мьютексом —
  владельца. Пустой буфер при сбросе даёт фиктивную запись, потому что такой
  шаг в корректном исполнении не происходит.
\<close>

fun tso_capture :: "tactor \<Rightarrow> op option \<Rightarrow> tso_state \<Rightarrow> tso_undo" where
  "tso_capture (AFlush p) _ s =
     (case tbuf_of s p of
        [] \<Rightarrow> TUFlush p 0 (tmem_of s 0) []
      | (x, _) # _ \<Rightarrow> TUFlush p x (tmem_of s x) (tbuf_of s p))"
| "tso_capture (AProc p) None s = TUPc p (tpc_of s p)"
| "tso_capture (AProc p) (Some (Read _ r)) s = TUReg p (tpc_of s p) r (treg_of s p r)"
| "tso_capture (AProc p) (Some (WriteConst _ _)) s = TUBuf p (tpc_of s p)"
| "tso_capture (AProc p) (Some (WriteRegAdd _ _ _)) s = TUBuf p (tpc_of s p)"
| "tso_capture (AProc p) (Some (Cas x _ _ r)) s =
     TUCas p (tpc_of s p) x (tmem_of s x) r (treg_of s p r)"
| "tso_capture (AProc p) (Some (Lock m)) s = TUMutex p (tpc_of s p) m (towner_of s m)"
| "tso_capture (AProc p) (Some (Unlock m)) s = TUMutex p (tpc_of s p) m (towner_of s m)"
| "tso_capture (AProc p) (Some (JumpIfZero _ _)) s = TUPc p (tpc_of s p)"
| "tso_capture (AProc p) (Some Fence) s = TUPc p (tpc_of s p)"

text \<open>
  Применение записи отката к состоянию после шага. Счётчик возвращается к
  сохранённому значению; при необходимости восстанавливаются регистр, хвост
  буфера через \<open>butlast\<close>, память после сброса или \<open>Cas\<close> и владелец мьютекса.
  Вместе с \<open>tso_capture\<close> это даёт обратимость шага.
\<close>

fun tso_undo_op :: "tso_undo \<Rightarrow> tso_state \<Rightarrow> tso_state" where
  "tso_undo_op (TUPc p k) s = s \<lparr> tpc_of := (tpc_of s)(p := k) \<rparr>"
| "tso_undo_op (TUReg p k r v) s =
     s \<lparr> tpc_of := (tpc_of s)(p := k),
         treg_of := (treg_of s)(p := (treg_of s p)(r := v)) \<rparr>"
| "tso_undo_op (TUBuf p k) s =
     s \<lparr> tpc_of := (tpc_of s)(p := k),
         tbuf_of := (tbuf_of s)(p := butlast (tbuf_of s p)) \<rparr>"
| "tso_undo_op (TUFlush p x old bs) s =
     s \<lparr> tmem_of := (tmem_of s)(x := old),
         tbuf_of := (tbuf_of s)(p := bs) \<rparr>"
| "tso_undo_op (TUCas p k x v r w) s =
     s \<lparr> tpc_of := (tpc_of s)(p := k),
         tmem_of := (tmem_of s)(x := v),
         treg_of := (treg_of s)(p := (treg_of s p)(r := w)) \<rparr>"
| "tso_undo_op (TUMutex p k m own) s =
     s \<lparr> tpc_of := (tpc_of s)(p := k),
         towner_of := (towner_of s)(m := own) \<rparr>"

section \<open>Рамочные леммы записи состояния\<close>

text \<open>
  Рамочные леммы проекций \<open>tso_state\<close>: обновление одного поля записи не
  меняет остальные поля. Они нужны, чтобы упрощать доказательства после
  обновлений состояния в шагах, сбросе и откате.
\<close>

text \<open>
  Обновление памяти не меняет программные счётчики.
\<close>

lemma tpc_of_update_mem [simp]: "tpc_of (update_tmem_of fm s) = tpc_of s"
  by (cases s) (simp add: datatype_record_update)

text \<open>
  Обновление регистров не меняет программные счётчики.
\<close>

lemma tpc_of_update_reg [simp]: "tpc_of (update_treg_of fr s) = tpc_of s"
  by (cases s) (simp add: datatype_record_update)

text \<open>
  Обновление владельцев мьютексов не меняет программные счётчики.
\<close>

lemma tpc_of_update_owner [simp]: "tpc_of (update_towner_of fo s) = tpc_of s"
  by (cases s) (simp add: datatype_record_update)

text \<open>
  Обновление буферов не меняет программные счётчики.
\<close>

lemma tpc_of_update_buf [simp]: "tpc_of (update_tbuf_of fb s) = tpc_of s"
  by (cases s) (simp add: datatype_record_update)

text \<open>
  Обновление счётчиков не меняет разделяемую память.
\<close>

lemma tmem_of_update_pc [simp]: "tmem_of (update_tpc_of fp s) = tmem_of s"
  by (cases s) (simp add: datatype_record_update)

text \<open>
  Обновление регистров не меняет разделяемую память.
\<close>

lemma tmem_of_update_reg [simp]: "tmem_of (update_treg_of fr s) = tmem_of s"
  by (cases s) (simp add: datatype_record_update)

text \<open>
  Обновление владельцев мьютексов не меняет разделяемую память.
\<close>

lemma tmem_of_update_owner [simp]: "tmem_of (update_towner_of fo s) = tmem_of s"
  by (cases s) (simp add: datatype_record_update)

text \<open>
  Обновление буферов не меняет разделяемую память.
\<close>

lemma tmem_of_update_buf [simp]: "tmem_of (update_tbuf_of fb s) = tmem_of s"
  by (cases s) (simp add: datatype_record_update)

text \<open>
  Обновление счётчиков не меняет регистры.
\<close>

lemma treg_of_update_pc [simp]: "treg_of (update_tpc_of fp s) = treg_of s"
  by (cases s) (simp add: datatype_record_update)

text \<open>
  Обновление памяти не меняет регистры.
\<close>

lemma treg_of_update_mem [simp]: "treg_of (update_tmem_of fm s) = treg_of s"
  by (cases s) (simp add: datatype_record_update)

text \<open>
  Обновление владельцев мьютексов не меняет регистры.
\<close>

lemma treg_of_update_owner [simp]: "treg_of (update_towner_of fo s) = treg_of s"
  by (cases s) (simp add: datatype_record_update)

text \<open>
  Обновление буферов не меняет регистры.
\<close>

lemma treg_of_update_buf [simp]: "treg_of (update_tbuf_of fb s) = treg_of s"
  by (cases s) (simp add: datatype_record_update)

text \<open>
  Обновление счётчиков не меняет владельцев мьютексов.
\<close>

lemma towner_of_update_pc [simp]: "towner_of (update_tpc_of fp s) = towner_of s"
  by (cases s) (simp add: datatype_record_update)

text \<open>
  Обновление памяти не меняет владельцев мьютексов.
\<close>

lemma towner_of_update_mem [simp]: "towner_of (update_tmem_of fm s) = towner_of s"
  by (cases s) (simp add: datatype_record_update)

text \<open>
  Обновление регистров не меняет владельцев мьютексов.
\<close>

lemma towner_of_update_reg [simp]: "towner_of (update_treg_of fr s) = towner_of s"
  by (cases s) (simp add: datatype_record_update)

text \<open>
  Обновление буферов не меняет владельцев мьютексов.
\<close>

lemma towner_of_update_buf [simp]: "towner_of (update_tbuf_of fb s) = towner_of s"
  by (cases s) (simp add: datatype_record_update)

text \<open>
  Обновление счётчиков не меняет буферы записи.
\<close>

lemma tbuf_of_update_pc [simp]: "tbuf_of (update_tpc_of fp s) = tbuf_of s"
  by (cases s) (simp add: datatype_record_update)

text \<open>
  Обновление памяти не меняет буферы записи.
\<close>

lemma tbuf_of_update_mem [simp]: "tbuf_of (update_tmem_of fm s) = tbuf_of s"
  by (cases s) (simp add: datatype_record_update)

text \<open>
  Обновление регистров не меняет буферы записи.
\<close>

lemma tbuf_of_update_reg [simp]: "tbuf_of (update_treg_of fr s) = tbuf_of s"
  by (cases s) (simp add: datatype_record_update)

text \<open>
  Обновление владельцев мьютексов не меняет буферы записи.
\<close>

lemma tbuf_of_update_owner [simp]: "tbuf_of (update_towner_of fo s) = tbuf_of s"
  by (cases s) (simp add: datatype_record_update)

text \<open>
  Леммы собственного обновления: проекция изменённого поля равна применённой
  функции обновления. Вместе с рамочными леммами они полностью описывают
  эффект записи в \<open>tso_state\<close>.
\<close>

text \<open>
  После обновления счётчиков проекция \<open>tpc_of\<close> равна новой функции счётчиков.
\<close>

lemma tpc_of_update_pc [simp]: "tpc_of (update_tpc_of fp s) = fp (tpc_of s)"
  by (cases s) (simp add: datatype_record_update)

text \<open>
  После обновления памяти проекция \<open>tmem_of\<close> равна новой функции памяти.
\<close>

lemma tmem_of_update_mem [simp]: "tmem_of (update_tmem_of fm s) = fm (tmem_of s)"
  by (cases s) (simp add: datatype_record_update)

text \<open>
  После обновления регистров проекция \<open>treg_of\<close> равна новой функции регистров.
\<close>

lemma treg_of_update_reg [simp]: "treg_of (update_treg_of fr s) = fr (treg_of s)"
  by (cases s) (simp add: datatype_record_update)

text \<open>
  После обновления владельцев проекция \<open>towner_of\<close> равна новой функции владельцев.
\<close>

lemma towner_of_update_owner [simp]: "towner_of (update_towner_of fo s) = fo (towner_of s)"
  by (cases s) (simp add: datatype_record_update)

text \<open>
  После обновления буферов проекция \<open>tbuf_of\<close> равна новой функции буферов.
\<close>

lemma tbuf_of_update_buf [simp]: "tbuf_of (update_tbuf_of fb s) = fb (tbuf_of s)"
  by (cases s) (simp add: datatype_record_update)

section \<open>Характеризация шагов и свойства чтения\<close>

text \<open>
  Характеризация успешного выбора следующей операции: процесс существует,
  счётчик внутри кода, и операция совпадает с командой по этому счётчику.
  Лемма нужна, чтобы из шага процесса извлекать границы и саму операцию.
\<close>

lemma tso_next_op_some_iff:
  "tso_next_op P p s = Some a \<longleftrightarrow>
     p < n_procs P \<and> tpc_of s p < length (code P p) \<and> a = code P p ! tpc_of s p"
  by (auto simp: tso_next_op_def)

text \<open>
  Шаг процесса определён тогда и только тогда, когда есть следующая операция,
  она разрешена, и новое состояние есть результат её исполнения. Это связывает
  \<open>tso_step\<close> с \<open>tso_exec_op\<close>.
\<close>

lemma tso_step_proc_some_iff:
  "tso_step P (AProc p) s = Some s' \<longleftrightarrow>
     (\<exists>a. tso_next_op P p s = Some a \<and> tso_enabled_op P p a s \<and> s' = tso_exec_op p a s)"
  by (auto simp: tso_step_def split: option.splits)

text \<open>
  Шаг сброса определён тогда и только тогда, когда процесс существует, буфер
  непуст, и новое состояние есть результат \<open>tso_flush\<close>.
\<close>

lemma tso_step_flush_some_iff:
  "tso_step P (AFlush p) s = Some s' \<longleftrightarrow>
     p < n_procs P \<and> tbuf_of s p \<noteq> [] \<and> s' = tso_flush p s"
  by (auto simp: tso_step_def)

text \<open>
  Актор разрешён тогда и только тогда, когда его шаг определён. Это позволяет
  в доказательствах переходить от разрешённости к существованию следующего
  состояния и обратно.
\<close>

lemma tso_enabled_iff_step:
  "tso_enabled P actor s \<longleftrightarrow> (\<exists>s'. tso_step P actor s = Some s')"
  by (cases actor) (auto simp: tso_enabled_def tso_step_def split: option.splits)

text \<open>
  После добавления записи \<open>(x, v)\<close> в хвост буфера последнее значение \<open>x\<close>
  равно \<open>v\<close>. Лемма выражает FIFO-свойство: более поздняя запись той же
  переменной перекрывает более ранние.
\<close>

lemma latest_buf_append:
  "latest_buf (bs @ [(x, v)]) x = Some v"
  by (induct bs) (auto split: option.splits)

text \<open>
  Добавление записи другой переменной не меняет последнее значение \<open>x\<close>.
  Это нужно, чтобы отделить эффект записи одной переменной от чтения другой.
\<close>

lemma latest_buf_append_other:
  "y \<noteq> x \<Longrightarrow> latest_buf (bs @ [(y, v)]) x = latest_buf bs x"
  by (induct bs) (auto split: option.splits)

text \<open>
  Сразу после записи константы процесс читает только что записанное значение
  той же переменной. Это прямое следствие пересылки из локального буфера.
\<close>

lemma tso_read_after_write:
  "tso_read (tso_exec_op p (WriteConst x v) s) p x = v"
  by (simp add: tso_read_def latest_buf_append)

text \<open>
  Если в буфере есть последнее значение \<open>v\<close> переменной \<open>x\<close>, то TSO-чтение
  возвращает именно \<open>v\<close>, а не значение из памяти.
\<close>

lemma tso_read_forwards:
  assumes "latest_buf (tbuf_of s p) x = Some v"
  shows "tso_read s p x = v"
  using assms by (simp add: tso_read_def)

text \<open>
  Если переменной нет в локальном буфере, TSO-чтение совпадает с чтением
  разделяемой памяти.
\<close>

lemma tso_read_memory:
  assumes "latest_buf (tbuf_of s p) x = None"
  shows "tso_read s p x = tmem_of s x"
  using assms by (simp add: tso_read_def)

text \<open>
  \<open>Fence\<close> разрешён тогда и только тогда, когда локальный буфер пуст. Барьер
  в этой модели ждёт, пока все локальные записи станут видимы в памяти.
\<close>

lemma fence_requires_empty_buffer:
  "tso_enabled_op P p Fence s \<longleftrightarrow> tbuf_of s p = []"
  by simp

text \<open>
  Разрешённый \<open>Cas\<close> требует пустого локального буфера. Иначе атомарная
  операция могла бы увидеть устаревшее состояние памяти относительно
  собственных ещё не сброшенных записей.
\<close>

lemma cas_requires_empty_buffer:
  "tso_enabled_op P p (Cas x e n r) s \<Longrightarrow> tbuf_of s p = []"
  by simp

text \<open>
  Разрешённый \<open>Lock\<close> требует пустого локального буфера. Захват мьютекса в
  этой модели происходит только после сброса собственных записей.
\<close>

lemma lock_requires_empty_buffer:
  "tso_enabled_op P p (Lock m) s \<Longrightarrow> tbuf_of s p = []"
  by simp

section \<open>Корректность отката\<close>

text \<open>
  Техническая лемма восстановления функции: если сначала заменить значение
  в точке \<open>x\<close> на \<open>v\<close>, а затем вернуть исходное \<open>f x\<close>, получается исходная
  функция. Нужна в доказательстве отката шага.
\<close>

lemma tso_restore_if:
  "(\<lambda>a. if a = x then v else f a)(x := f x) = f"
  by (rule ext) simp

text \<open>
  Та же идея восстановления в синтаксисе обновления функции: запись нового
  значения и последующий возврат старого дают исходную функцию.
\<close>

lemma tso_restore_upd:
  "(f(x := v))(x := f x) = f"
  by (rule ext) simp

text \<open>
  Если обновить поле только что собранной записи той же функцией, которая
  уже стоит в этом поле, запись не меняется. Лемма закрывает случаи отката,
  где Isabelle должен увидеть тождество после двух обновлений.
\<close>

lemma tso_update_make_id:
  "update_tpc_of (\<lambda>_. f) (make_tso_state f m r own bs) = make_tso_state f m r own bs"
  "update_tmem_of (\<lambda>_. m) (make_tso_state f m r own bs) = make_tso_state f m r own bs"
  "update_treg_of (\<lambda>_. r) (make_tso_state f m r own bs) = make_tso_state f m r own bs"
  "update_towner_of (\<lambda>_. own) (make_tso_state f m r own bs) = make_tso_state f m r own bs"
  "update_tbuf_of (\<lambda>_. bs) (make_tso_state f m r own bs) = make_tso_state f m r own bs"
  by (simp_all add: datatype_record_update)

text \<open>
  Удаление последнего элемента списка, полученного добавлением \<open>e\<close> в конец,
  возвращает исходный список. Это нужно откату записи: шаг добавляет пару
  в хвост буфера, а откат снимает её через \<open>butlast\<close>.
\<close>

lemma butlast_snoc [simp]: "butlast (bs @ [e]) = bs"
  by simp

text \<open>
  Откат исполнения операции процесса восстанавливает исходное состояние.
  Доказательство разбирает все виды операций и опирается на леммы
  восстановления функций и буфера.
\<close>

lemma tso_undo_exec_op:
  "tso_undo_op (tso_capture (AProc p) (Some a) s) (tso_exec_op p a s) = s"
  apply (cases a; cases s)
  apply (auto simp: tso_restore_if tso_restore_upd tso_read_def split: if_splits option.splits)
  apply (simp_all add: tso_update_make_id)
  done

text \<open>
  Операция, которую собирается выполнить актор. Для процесса это следующая
  операция программы, для сброса — \<open>None\<close>. Значение передаётся в
  \<open>tso_capture\<close>, чтобы выбрать нужный вид записи отката.
\<close>

definition tso_actor_op :: "program \<Rightarrow> tactor \<Rightarrow> tso_state \<Rightarrow> op option" where
  "tso_actor_op P actor s =
     (case actor of
        AProc p \<Rightarrow> tso_next_op P p s
      | AFlush _ \<Rightarrow> None)"

text \<open>
  Если буфер процесса имеет вид \<open>(x, v) # bs\<close>, то откат сброса
  восстанавливает исходное состояние: память возвращает старое значение
  \<open>x\<close>, а буфер — полный список до сброса.
\<close>

lemma tso_undo_flush:
  assumes buf: "tbuf_of s p = (x, v) # bs"
  shows "tso_undo_op (tso_capture (AFlush p) None s) (tso_flush p s) = s"
proof -
  obtain f m r own b where s_eq: "s = make_tso_state f m r own b"
    by (cases s) auto
  have bp: "b p = (x, v) # bs" using buf s_eq by simp
  have cap: "tso_capture (AFlush p) None s = TUFlush p x (m x) ((x, v) # bs)"
    using s_eq bp by simp
  have fl: "tso_flush p s =
      make_tso_state f (m(x := v)) r own (b(p := bs))"
  proof -
    have "tso_flush p (make_tso_state f m r own b) =
        make_tso_state f (m(x := v)) r own (b(p := bs))"
      using bp
      apply (simp add: tso_flush_def)
      apply (simp add: datatype_record_update)
      done
    then show ?thesis using s_eq by simp
  qed
  have mem_back: "(m(x := v))(x := m x) = m" by (rule tso_restore_upd)
  have buf_back: "b(p := (x, v) # bs) = b"
  proof (rule ext)
    fix q
    show "(b(p := (x, v) # bs)) q = b q"
    proof (cases "q = p")
      case True
      then show ?thesis using bp by simp
    next
      case False
      then show ?thesis by simp
    qed
  qed
  have "tso_undo_op (TUFlush p x (m x) ((x, v) # bs))
        (make_tso_state f (m(x := v)) r own (b(p := bs))) =
      make_tso_state f m r own b"
  proof -
    have "tso_undo_op (TUFlush p x (m x) ((x, v) # bs))
          (make_tso_state f (m(x := v)) r own (b(p := bs))) =
        update_tbuf_of (\<lambda>_. b)
          (update_tmem_of (\<lambda>_. m)
            (make_tso_state f (m(x := v)) r own (b(p := bs))))"
      using buf_back mem_back by simp
    also have "\<dots> = make_tso_state f m r own b"
      by (simp add: datatype_record_update)
    finally show ?thesis .
  qed
  then show ?thesis using cap fl s_eq by simp
qed

text \<open>
  Любой успешный шаг обратим: захват в исходном состоянии и последующий
  откат из нового состояния возвращают исходное состояние. Это основной
  факт корректности механизма undo для поиска.
\<close>

lemma tso_undo_step:
  assumes "tso_step P actor s = Some s'"
  shows "tso_undo_op (tso_capture actor (tso_actor_op P actor s) s) s' = s"
proof (cases actor)
  case (AProc p)
  have step_p: "tso_step P (AProc p) s = Some s'" using AProc assms by simp
  obtain a where nop: "tso_next_op P p s = Some a"
    and exec: "s' = tso_exec_op p a s"
    using step_p by (auto simp: tso_step_proc_some_iff)
  have "tso_undo_op (tso_capture (AProc p) (Some a) s) s' = s"
    using exec by (simp add: tso_undo_exec_op)
  then show ?thesis using AProc nop by (simp add: tso_actor_op_def)
next
  case (AFlush p)
  have step_f: "tso_step P (AFlush p) s = Some s'" using AFlush assms by simp
  have buf: "tbuf_of s p \<noteq> []" and exec: "s' = tso_flush p s"
    using step_f by (auto simp: tso_step_flush_some_iff)
  obtain x v bs where shape: "tbuf_of s p = (x, v) # bs"
    using buf by (cases "tbuf_of s p") auto
  have "tso_undo_op (tso_capture (AFlush p) None s) (tso_flush p s) = s"
    by (rule tso_undo_flush[OF shape])
  then show ?thesis using AFlush exec by (simp add: tso_actor_op_def)
qed

section \<open>Терминальные и завершённые состояния\<close>

text \<open>
  Терминальное состояние: ни один актор не разрешён. Из такого состояния
  исполнение не может сделать шаг.
\<close>

definition tso_terminal :: "program \<Rightarrow> tso_state \<Rightarrow> bool" where
  "tso_terminal P s \<longleftrightarrow> (\<forall>actor. \<not> tso_enabled P actor s)"

text \<open>
  Завершённое состояние: каждый процесс дошёл до конца своего кода, и все
  буферы пусты. Это более сильное условие, чем терминальность: программа
  не только остановилась, но и сбросила все отложенные записи.
\<close>

definition tso_finished :: "program \<Rightarrow> tso_state \<Rightarrow> bool" where
  "tso_finished P s \<longleftrightarrow>
     (\<forall>p < n_procs P. tpc_of s p = length (code P p) \<and> tbuf_of s p = [])"

text \<open>
  Сброс процесса \<open>p\<close> разрешён тогда и только тогда, когда процесс существует
  и его буфер непуст. Удобная развёртка определения \<open>tso_enabled\<close>.
\<close>

lemma flush_enabled_iff:
  "tso_enabled P (AFlush p) s \<longleftrightarrow> p < n_procs P \<and> tbuf_of s p \<noteq> []"
  by (simp add: tso_enabled_def)

text \<open>
  Завершённое состояние терминально: процессы уже не имеют следующей
  операции, а пустые буферы не позволяют сброс. Лемма связывает два
  понятия остановки TSO-исполнения.
\<close>

lemma finished_imp_terminal:
  assumes fin: "tso_finished P s"
  shows "tso_terminal P s"
proof (unfold tso_terminal_def, rule allI, rule notI)
  fix actor
  assume en: "tso_enabled P actor s"
  show False
  proof (cases actor)
    case (AProc p)
    have en_p: "tso_enabled P (AProc p) s" using AProc en by simp
    obtain a where nop: "tso_next_op P p s = Some a"
      using en_p by (auto simp: tso_enabled_def split: option.splits)
    have "p < n_procs P" and "tpc_of s p < length (code P p)"
      using nop by (auto simp: tso_next_op_some_iff)
    then show False using fin by (auto simp: tso_finished_def)
  next
    case (AFlush p)
    have en_f: "tso_enabled P (AFlush p) s" using AFlush en by simp
    have "p < n_procs P" and "tbuf_of s p \<noteq> []"
      using en_f by (auto simp: flush_enabled_iff)
    then show False using fin by (auto simp: tso_finished_def)
  qed
qed

end
