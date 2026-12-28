theory Opdr_Language
  imports Main
begin

text \<open>
  Sequential-consistency fragment of the language implemented in \<open>src/main.rs\<close>.
  TSO store buffers and flush actors are left for a later stage.
\<close>

text \<open>
  Эта теория задаёт язык последовательной согласованности: идентификаторы,
  операции, ресурсы, признак записи и корректность программы. Дальнейшие
  теории опираются на эти определения и не вводят новых синтаксических форм.
\<close>

text \<open>
  \<open>pid\<close>, \<open>var\<close>, \<open>reg\<close>, \<open>mutex\<close> и \<open>pct\<close> — натуральные индексы процесса,
  переменной, регистра, мьютекса и точки программы. \<open>val\<close> — целое значение,
  как \<open>BigInt\<close> в проверщике.
\<close>
type_synonym pid = nat

text \<open>Индекс переменной в общей памяти.\<close>
type_synonym var = nat

text \<open>Индекс регистра процесса.\<close>
type_synonym reg = nat

text \<open>Индекс мьютекса.\<close>
type_synonym mutex = nat

text \<open>Целое значение ячейки или регистра.\<close>
type_synonym val = int

text \<open>Значение счётчика команд.\<close>
type_synonym pct = nat

text \<open>
  Операции языка. \<open>Read\<close> читает переменную в регистр. \<open>WriteConst\<close> пишет
  константу. \<open>WriteRegAdd\<close> пишет сумму регистра и константы. \<open>Cas\<close> сравнивает
  и записывает, оставляя в регистре 1 или 0. \<open>Lock\<close> и \<open>Unlock\<close> работают с
  мьютексом. \<open>JumpIfZero\<close> меняет счётчик команд. \<open>Fence\<close> в модели SC только
  продвигает счётчик команд.
\<close>
datatype op =
    Read var reg
  | WriteConst var val
  | WriteRegAdd var reg val
  | Cas var val val reg
  | Lock mutex
  | Unlock mutex
  | JumpIfZero reg pct
  | Fence

text \<open>
  Ресурс операции: локальный шаг, ячейка памяти или мьютекс. Конфликт шагов
  определяется через совпадение нелокального ресурса.
\<close>
datatype resource = RLocal | RMem var | RMutex mutex

text \<open>
  \<open>resource_of\<close> сопоставляет операции её ресурс. Локальными считаются
  \<open>JumpIfZero\<close> и \<open>Fence\<close>: они не обращаются к общей памяти и мьютексам.
\<close>
fun resource_of :: "op \<Rightarrow> resource" where
  "resource_of (Read x _) = RMem x"
| "resource_of (WriteConst x _) = RMem x"
| "resource_of (WriteRegAdd x _ _) = RMem x"
| "resource_of (Cas x _ _ _) = RMem x"
| "resource_of (Lock m) = RMutex m"
| "resource_of (Unlock m) = RMutex m"
| "resource_of (JumpIfZero _ _) = RLocal"
| "resource_of Fence = RLocal"

text \<open>
  \<open>is_write\<close> отмечает операции, которые меняют общий ресурс. Записью считаются
  запись в память, успешный или неуспешный \<open>Cas\<close>, захват и освобождение
  мьютекса. Чтение, переход и барьер записью не являются.
\<close>
fun is_write :: "op \<Rightarrow> bool" where
  "is_write (Read _ _) = False"
| "is_write (WriteConst _ _) = True"
| "is_write (WriteRegAdd _ _ _) = True"
| "is_write (Cas _ _ _ _) = True"
| "is_write (Lock _) = True"
| "is_write (Unlock _) = True"
| "is_write (JumpIfZero _ _) = False"
| "is_write Fence = False"

text \<open>
  Программа: число процессов, переменных, регистров и мьютексов, а также код
  каждого процесса как список операций.
\<close>
record program =
  n_procs :: nat
  n_vars :: nat
  n_regs :: nat
  n_mutexes :: nat
  code :: "pid \<Rightarrow> op list"

text \<open>
  \<open>op_wf\<close> проверяет, что индексы операции лежат в объявленных размерах
  программы. Цель перехода в \<open>JumpIfZero\<close> здесь не ограничивается: выход за
  конец кода просто делает процесс завершённым.
\<close>
definition op_wf :: "program \<Rightarrow> op \<Rightarrow> bool" where
  "op_wf P a \<longleftrightarrow>
     (case a of
        Read x r \<Rightarrow> x < n_vars P \<and> r < n_regs P
      | WriteConst x _ \<Rightarrow> x < n_vars P
      | WriteRegAdd x r _ \<Rightarrow> x < n_vars P \<and> r < n_regs P
      | Cas x _ _ r \<Rightarrow> x < n_vars P \<and> r < n_regs P
      | Lock m \<Rightarrow> m < n_mutexes P
      | Unlock m \<Rightarrow> m < n_mutexes P
      | JumpIfZero r _ \<Rightarrow> r < n_regs P
      | Fence \<Rightarrow> True)"

text \<open>
  \<open>program_wf\<close> требует хотя бы один процесс и корректность каждой операции
  каждого процесса. Это условие входа для семантики и поиска.
\<close>
definition program_wf :: "program \<Rightarrow> bool" where
  "program_wf P \<longleftrightarrow>
     n_procs P > 0 \<and>
     (\<forall>p < n_procs P. \<forall>a \<in> set (code P p). op_wf P a)"

text \<open>
  Локальный ресурс бывает только у перехода и барьера. Лемма нужна, чтобы
  разбирать случаи \<open>resource_of a = RLocal\<close> без полного перебора операций.
\<close>
lemma resource_of_local_iff:
  "resource_of a = RLocal \<longleftrightarrow> (\<exists>r t. a = JumpIfZero r t) \<or> a = Fence"
  by (cases a) auto

text \<open>
  Локальная операция не пишет в общий ресурс. Это связывает локальность с
  определением конфликта: локальный шаг независим от любого другого.
\<close>
lemma is_write_local:
  "resource_of a = RLocal \<Longrightarrow> \<not> is_write a"
  by (cases a) auto

end
