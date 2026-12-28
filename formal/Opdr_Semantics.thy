theory Opdr_Semantics
  imports Opdr_Language "HOL-Library.Datatype_Records"
begin

declare datatype_record_update [simp]

text \<open>
  Operational semantics of the SC fragment.
  \<open>Unlock\<close> is enabled only for the current owner, which is the intended
  mutex semantics. The Rust checker uses the same ownership condition.
\<close>

text \<open>
  Теория задаёт состояние SC, шаг процесса и отмену шага. Отмена нужна
  проверщику: после исследования ветви состояние восстанавливается без
  повторного исполнения префикса. Леммы о рамках шага используются в
  доказательстве независимости.
\<close>

section \<open>Состояние и шаг\<close>

text \<open>
  Состояние SC: счётчики команд, память, регистры процессов и владельцы
  мьютексов. \<open>None\<close> означает свободный мьютекс.
\<close>
datatype_record state =
  pc_of :: "pid \<Rightarrow> nat"
  mem_of :: "var \<Rightarrow> val"
  reg_of :: "pid \<Rightarrow> reg \<Rightarrow> val"
  owner_of :: "mutex \<Rightarrow> pid option"

text \<open>
  Начальное состояние: все счётчики, ячейки и регистры равны нулю, все
  мьютексы свободны.
\<close>
definition initial_state :: state where
  "initial_state =
     \<lparr> pc_of = (\<lambda>_. 0),
       mem_of = (\<lambda>_. 0),
       reg_of = (\<lambda>_ _. 0),
       owner_of = (\<lambda>_. None) \<rparr>"

text \<open>
  \<open>next_op\<close> возвращает текущую операцию процесса, если процесс существует и
  его счётчик команд ещё внутри кода.
\<close>
definition next_op :: "program \<Rightarrow> pid \<Rightarrow> state \<Rightarrow> op option" where
  "next_op P p s =
     (if p < n_procs P \<and> pc_of s p < length (code P p)
      then Some (code P p ! pc_of s p)
      else None)"

text \<open>
  Разрешённость операции. \<open>Lock\<close> разрешён только на свободном мьютексе.
  \<open>Unlock\<close> разрешён только владельцу. Остальные корректные операции
  разрешены всегда.
\<close>
fun enabled_op :: "program \<Rightarrow> pid \<Rightarrow> op \<Rightarrow> state \<Rightarrow> bool" where
  "enabled_op P p (Lock m) s \<longleftrightarrow> op_wf P (Lock m) \<and> owner_of s m = None"
| "enabled_op P p (Unlock m) s \<longleftrightarrow> op_wf P (Unlock m) \<and> owner_of s m = Some p"
| "enabled_op P p a s \<longleftrightarrow> op_wf P a"

text \<open>
  Процесс разрешён, если у него есть следующая операция и она разрешена в
  текущем состоянии.
\<close>
definition enabled :: "program \<Rightarrow> pid \<Rightarrow> state \<Rightarrow> bool" where
  "enabled P p s \<longleftrightarrow>
     (case next_op P p s of
        None \<Rightarrow> False
      | Some a \<Rightarrow> enabled_op P p a s)"

text \<open>
  \<open>exec_op\<close> исполняет операцию процесса. Счётчик команд обычно увеличивается
  на единицу; \<open>JumpIfZero\<close> ставит его в цель при нулевом регистре. \<open>Cas\<close>
  пишет в память только при совпадении ожидаемого значения. \<open>Fence\<close> в SC
  только продвигает счётчик команд.
\<close>
fun exec_op :: "pid \<Rightarrow> op \<Rightarrow> state \<Rightarrow> state" where
  "exec_op p (Read x r) s =
     s \<lparr> pc_of := (pc_of s)(p := Suc (pc_of s p)),
         reg_of := (reg_of s)(p := (reg_of s p)(r := mem_of s x)) \<rparr>"
| "exec_op p (WriteConst x v) s =
     s \<lparr> pc_of := (pc_of s)(p := Suc (pc_of s p)),
         mem_of := (mem_of s)(x := v) \<rparr>"
| "exec_op p (WriteRegAdd x r d) s =
     s \<lparr> pc_of := (pc_of s)(p := Suc (pc_of s p)),
         mem_of := (mem_of s)(x := reg_of s p r + d) \<rparr>"
| "exec_op p (Cas x e n r) s =
     (if mem_of s x = e
      then s \<lparr> pc_of := (pc_of s)(p := Suc (pc_of s p)),
               mem_of := (mem_of s)(x := n),
               reg_of := (reg_of s)(p := (reg_of s p)(r := 1)) \<rparr>
      else s \<lparr> pc_of := (pc_of s)(p := Suc (pc_of s p)),
               reg_of := (reg_of s)(p := (reg_of s p)(r := 0)) \<rparr>)"
| "exec_op p (Lock m) s =
     s \<lparr> pc_of := (pc_of s)(p := Suc (pc_of s p)),
         owner_of := (owner_of s)(m := Some p) \<rparr>"
| "exec_op p (Unlock m) s =
     s \<lparr> pc_of := (pc_of s)(p := Suc (pc_of s p)),
         owner_of := (owner_of s)(m := None) \<rparr>"
| "exec_op p (JumpIfZero r t) s =
     s \<lparr> pc_of := (pc_of s)(p := if reg_of s p r = 0 then t else Suc (pc_of s p)) \<rparr>"
| "exec_op p Fence s =
     s \<lparr> pc_of := (pc_of s)(p := Suc (pc_of s p)) \<rparr>"

text \<open>
  Шаг процесса успешен, если следующая операция существует и разрешена.
  Иначе шаг не определён.
\<close>
definition step :: "program \<Rightarrow> pid \<Rightarrow> state \<Rightarrow> state option" where
  "step P p s =
     (case next_op P p s of
        None \<Rightarrow> None
      | Some a \<Rightarrow> if enabled_op P p a s then Some (exec_op p a s) else None)"

section \<open>Отмена шага\<close>

text \<open>
  Запись отмены хранит процесс, прежний счётчик команд и изменённые поля
  состояния. Это формальная запись того, что проверщик сохраняет перед шагом.
\<close>
datatype undo_info =
    UPc pid pct
  | UReg pid pct reg val
  | UMem pid pct var val
  | UCas pid pct var val reg val
  | UMutex pid pct mutex "pid option"

text \<open>
  \<open>capture_undo\<close> снимает поля, которые данная операция может изменить.
\<close>
fun capture_undo :: "pid \<Rightarrow> op \<Rightarrow> state \<Rightarrow> undo_info" where
  "capture_undo p (Read _ r) s = UReg p (pc_of s p) r (reg_of s p r)"
| "capture_undo p (WriteConst x _) s = UMem p (pc_of s p) x (mem_of s x)"
| "capture_undo p (WriteRegAdd x _ _) s = UMem p (pc_of s p) x (mem_of s x)"
| "capture_undo p (Cas x _ _ r) s = UCas p (pc_of s p) x (mem_of s x) r (reg_of s p r)"
| "capture_undo p (Lock m) s = UMutex p (pc_of s p) m (owner_of s m)"
| "capture_undo p (Unlock m) s = UMutex p (pc_of s p) m (owner_of s m)"
| "capture_undo p (JumpIfZero _ _) s = UPc p (pc_of s p)"
| "capture_undo p Fence s = UPc p (pc_of s p)"

text \<open>
  \<open>undo_op\<close> возвращает сохранённые поля. После корректного шага это
  восстанавливает исходное состояние.
\<close>
fun undo_op :: "undo_info \<Rightarrow> state \<Rightarrow> state" where
  "undo_op (UPc p k) s = s \<lparr> pc_of := (pc_of s)(p := k) \<rparr>"
| "undo_op (UReg p k r v) s =
     s \<lparr> pc_of := (pc_of s)(p := k),
         reg_of := (reg_of s)(p := (reg_of s p)(r := v)) \<rparr>"
| "undo_op (UMem p k x v) s =
     s \<lparr> pc_of := (pc_of s)(p := k),
         mem_of := (mem_of s)(x := v) \<rparr>"
| "undo_op (UCas p k x v r w) s =
     s \<lparr> pc_of := (pc_of s)(p := k),
         mem_of := (mem_of s)(x := v),
         reg_of := (reg_of s)(p := (reg_of s p)(r := w)) \<rparr>"
| "undo_op (UMutex p k m own) s =
     s \<lparr> pc_of := (pc_of s)(p := k),
         owner_of := (owner_of s)(m := own) \<rparr>"

section \<open>Характеризация шага\<close>

text \<open>
  Следующая операция определена в точности тогда, когда процесс существует,
  его счётчик внутри кода, и операция совпадает с командой по этому счётчику.
\<close>
lemma next_op_some_iff:
  "next_op P p s = Some a \<longleftrightarrow>
     p < n_procs P \<and> pc_of s p < length (code P p) \<and> a = code P p ! pc_of s p"
  by (auto simp: next_op_def)

text \<open>
  Шаг определён в точности тогда, когда есть разрешённая следующая операция,
  и результат равен её исполнению.
\<close>
lemma step_some_iff:
  "step P p s = Some s' \<longleftrightarrow>
     (\<exists>a. next_op P p s = Some a \<and> enabled_op P p a s \<and> s' = exec_op p a s)"
  by (auto simp: step_def split: option.splits)

text \<open>
  Разрешённость процесса равносильна существованию успешного шага.
\<close>
lemma enabled_iff_step:
  "enabled P p s \<longleftrightarrow> (\<exists>s'. step P p s = Some s')"
  by (auto simp: enabled_def step_def split: option.splits)

section \<open>Рамки обновления записи\<close>

text \<open>
  Следующие леммы говорят, что обновление одного поля записи состояния не
  меняет остальные поля. Они нужны, чтобы упрощать \<open>exec_op\<close> и \<open>undo_op\<close>.
\<close>

text \<open>Обновление памяти не меняет счётчики команд.\<close>
lemma pc_of_update_mem [simp]: "pc_of (update_mem_of fm s) = pc_of s"
  by (cases s) (simp add: datatype_record_update)
text \<open>Обновление регистров не меняет счётчики команд.\<close>
lemma pc_of_update_reg [simp]: "pc_of (update_reg_of fr s) = pc_of s"
  by (cases s) (simp add: datatype_record_update)
text \<open>Обновление владельцев не меняет счётчики команд.\<close>
lemma pc_of_update_owner [simp]: "pc_of (update_owner_of fo s) = pc_of s"
  by (cases s) (simp add: datatype_record_update)
text \<open>Обновление счётчиков команд не меняет память.\<close>
lemma mem_of_update_pc [simp]: "mem_of (update_pc_of fp s) = mem_of s"
  by (cases s) (simp add: datatype_record_update)
text \<open>Обновление регистров не меняет память.\<close>
lemma mem_of_update_reg [simp]: "mem_of (update_reg_of fr s) = mem_of s"
  by (cases s) (simp add: datatype_record_update)
text \<open>Обновление владельцев не меняет память.\<close>
lemma mem_of_update_owner [simp]: "mem_of (update_owner_of fo s) = mem_of s"
  by (cases s) (simp add: datatype_record_update)
text \<open>Обновление счётчиков команд не меняет регистры.\<close>
lemma reg_of_update_pc [simp]: "reg_of (update_pc_of fp s) = reg_of s"
  by (cases s) (simp add: datatype_record_update)
text \<open>Обновление памяти не меняет регистры.\<close>
lemma reg_of_update_mem [simp]: "reg_of (update_mem_of fm s) = reg_of s"
  by (cases s) (simp add: datatype_record_update)
text \<open>Обновление владельцев не меняет регистры.\<close>
lemma reg_of_update_owner [simp]: "reg_of (update_owner_of fo s) = reg_of s"
  by (cases s) (simp add: datatype_record_update)
text \<open>Обновление счётчиков команд не меняет владельцев мьютексов.\<close>
lemma owner_of_update_pc [simp]: "owner_of (update_pc_of fp s) = owner_of s"
  by (cases s) (simp add: datatype_record_update)
text \<open>Обновление памяти не меняет владельцев мьютексов.\<close>
lemma owner_of_update_mem [simp]: "owner_of (update_mem_of fm s) = owner_of s"
  by (cases s) (simp add: datatype_record_update)
text \<open>Обновление регистров не меняет владельцев мьютексов.\<close>
lemma owner_of_update_reg [simp]: "owner_of (update_reg_of fr s) = owner_of s"
  by (cases s) (simp add: datatype_record_update)

text \<open>Обновление счётчиков команд применяет заданную функцию к этому полю.\<close>
lemma pc_of_update_pc [simp]: "pc_of (update_pc_of fp s) = fp (pc_of s)"
  by (cases s) (simp add: datatype_record_update)
text \<open>Обновление памяти применяет заданную функцию к этому полю.\<close>
lemma mem_of_update_mem [simp]: "mem_of (update_mem_of fm s) = fm (mem_of s)"
  by (cases s) (simp add: datatype_record_update)
text \<open>Обновление регистров применяет заданную функцию к этому полю.\<close>
lemma reg_of_update_reg [simp]: "reg_of (update_reg_of fr s) = fr (reg_of s)"
  by (cases s) (simp add: datatype_record_update)
text \<open>Обновление владельцев применяет заданную функцию к этому полю.\<close>
lemma owner_of_update_owner [simp]: "owner_of (update_owner_of fo s) = fo (owner_of s)"
  by (cases s) (simp add: datatype_record_update)

section \<open>Рамки исполнения\<close>

text \<open>
  Шаг процесса \<open>p\<close> не меняет счётчик команд другого процесса. Это нужно для
  сохранения следующей операции независимого соседа.
\<close>
lemma exec_frame_pc:
  "q \<noteq> p \<Longrightarrow> pc_of (exec_op p a s) q = pc_of s q"
  by (cases a) simp_all

text \<open>
  Шаг процесса \<open>p\<close> не меняет регистры другого процесса.
\<close>
lemma exec_frame_reg:
  "q \<noteq> p \<Longrightarrow> reg_of (exec_op p a s) q = reg_of s q"
  by (cases a) (simp_all split: if_splits)

text \<open>
  Если операция не обращается к ячейке \<open>x\<close>, исполнение не меняет эту ячейку.
\<close>
lemma exec_frame_mem:
  "resource_of a \<noteq> RMem x \<Longrightarrow> mem_of (exec_op p a s) x = mem_of s x"
  by (cases a) (simp_all split: if_splits)

text \<open>
  Если операция не обращается к мьютексу \<open>m\<close>, исполнение не меняет его
  владельца.
\<close>
lemma exec_frame_owner:
  "resource_of a \<noteq> RMutex m \<Longrightarrow> owner_of (exec_op p a s) m = owner_of s m"
  by (cases a) (simp_all split: if_splits)

text \<open>Локальная операция не меняет память.\<close>
lemma exec_local_mem:
  "resource_of a = RLocal \<Longrightarrow> mem_of (exec_op p a s) = mem_of s"
  by (cases a) simp_all

text \<open>Локальная операция не меняет владельцев мьютексов.\<close>
lemma exec_local_owner:
  "resource_of a = RLocal \<Longrightarrow> owner_of (exec_op p a s) = owner_of s"
  by (cases a) simp_all

text \<open>Операция над памятью не меняет владельцев мьютексов.\<close>
lemma exec_owner_of_mem:
  "resource_of a = RMem x \<Longrightarrow> owner_of (exec_op p a s) = owner_of s"
  by (cases a) (simp_all split: if_splits)

text \<open>Операция над мьютексом не меняет память.\<close>
lemma exec_mem_of_mutex:
  "resource_of a = RMutex m \<Longrightarrow> mem_of (exec_op p a s) = mem_of s"
  by (cases a) simp_all

text \<open>Операция над мьютексом не меняет регистры.\<close>
lemma exec_reg_of_mutex:
  "resource_of a = RMutex m \<Longrightarrow> reg_of (exec_op p a s) = reg_of s"
  by (cases a) simp_all

text \<open>
  Если два состояния имеют одинаковых владельцев, исполнение одной и той же
  операции сохраняет равенство владельцев. Это нужно, чтобы переносить
  локальный или memory-шаг через последующую операцию.
\<close>
lemma owner_of_exec_cong:
  assumes "owner_of s = owner_of t"
  shows "owner_of (exec_op p a s) = owner_of (exec_op p a t)"
  using assms by (cases a; cases s; cases t) (auto split: if_splits)

text \<open>
  Локальный шаг не влияет на владельцев, которых затем меняет другая операция.
\<close>
lemma exec_local_preserves_owner_step:
  assumes "resource_of a = RLocal"
  shows "owner_of (exec_op q b (exec_op p a s)) = owner_of (exec_op q b s)"
proof -
  have "owner_of (exec_op p a s) = owner_of s"
    using assms by (rule exec_local_owner)
  then show ?thesis by (rule owner_of_exec_cong)
qed

text \<open>
  Шаг над памятью не влияет на владельцев, которых затем меняет другая
  операция.
\<close>
lemma exec_mem_preserves_owner_step:
  assumes "resource_of a = RMem x"
  shows "owner_of (exec_op q b (exec_op p a s)) = owner_of (exec_op q b s)"
proof -
  have "owner_of (exec_op p a s) = owner_of s"
    using assms by (rule exec_owner_of_mem)
  then show ?thesis by (rule owner_of_exec_cong)
qed

section \<open>Корректность отмены\<close>

text \<open>
  Точечное восстановление функции: если сначала заменить значение в \<open>x\<close>, а
  затем вернуть прежнее, получается исходная функция.
\<close>
lemma restore_if:
  "(\<lambda>a. if a = x then v else f a)(x := f x) = f"
  by (rule ext) simp

text \<open>
  То же для обновления функции: запись прежнего значения отменяет обновление.
\<close>
lemma restore_upd:
  "(f(x := v))(x := f x) = f"
  by (rule ext) simp

text \<open>
  Повторная сборка записи состояния из её собственных полей даёт ту же
  запись. Это закрывает случаи отмены, где обновление уже совпало с исходным
  полем.
\<close>
lemma update_make_id:
  "update_pc_of (\<lambda>_. f) (make_state f m r own) = make_state f m r own"
  "update_mem_of (\<lambda>_. m) (make_state f m r own) = make_state f m r own"
  "update_reg_of (\<lambda>_. r) (make_state f m r own) = make_state f m r own"
  "update_owner_of (\<lambda>_. own) (make_state f m r own) = make_state f m r own"
  by (simp_all add: datatype_record_update)

text \<open>
  Отмена исполнения операции возвращает исходное состояние. На этом стоит
  цикл проверщика: после исследования потомка состояние восстанавливается.
\<close>
lemma undo_exec_op:
  "undo_op (capture_undo p a s) (exec_op p a s) = s"
  apply (cases a; cases s)
  apply (auto simp: restore_if restore_upd split: if_splits)
  apply (simp_all add: update_make_id)
  done

text \<open>
  То же для успешного шага: отмена по операции, снятой до шага, возвращает
  состояние, из которого шаг был сделан.
\<close>
lemma undo_step:
  assumes "step P p s = Some s'"
  shows "undo_op (capture_undo p (the (next_op P p s)) s) s' = s"
  using assms undo_exec_op by (auto simp: step_some_iff)

end
