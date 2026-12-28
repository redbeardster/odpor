theory Opdr_Export
  imports Opdr_Spinlock Opdr_Tso Opdr_Independence
begin

text \<open>
  Executable counterparts of the unbounded predicates used by the checker.
  A process is enabled only when its identifier is below \<open>n_procs\<close>, so the
  finite quantifiers agree with the formal predicates.
\<close>

text \<open>
  Эта теория готовит исполняемые копии предикатов и конструкторов для выгрузки
  в OCaml. Формальные кванторы по всем процессам заменяются конечными, потому
  что процесс с номером не меньше \<open>n_procs\<close> не делает шага. Отдельные обёртки
  для нуля, преемника и сравнений нужны генератору кода: он должен получить
  явные константы, а не встроенные операции HOL.
\<close>

section \<open>Конечные предикаты завершения\<close>

text \<open>
  \<open>terminal_exec\<close> истинно, когда ни один процесс с номером меньше \<open>n_procs\<close>
  не разрешён. Это исполняемый признак тупика или остановки: поиск в OCaml
  не может квантифицировать по всем натуральным номерам.
\<close>
definition terminal_exec :: "program \<Rightarrow> state \<Rightarrow> bool" where
  "terminal_exec P s \<longleftrightarrow> (\<forall>p < n_procs P. \<not> enabled P p s)"

text \<open>
  \<open>finished_exec\<close> истинно, когда каждый процесс программы дошёл до конца
  своего кода. Определение совпадает с \<open>finished\<close> из \<open>Opdr_Spinlock\<close> и даёт
  исполняемую проверку успешного завершения прогона.
\<close>
definition finished_exec :: "program \<Rightarrow> state \<Rightarrow> bool" where
  "finished_exec P s \<longleftrightarrow> (\<forall>p < n_procs P. pc_of s p = length (code P p))"

text \<open>
  \<open>tso_terminal_exec\<close> требует, чтобы ни один процесс не мог сделать шаг TSO
  и чтобы буферы записи всех процессов были пусты. Пустые буферы нужны,
  потому что иначе ещё разрешён актор сброса \<open>AFlush\<close>.
\<close>
definition tso_terminal_exec :: "program \<Rightarrow> tso_state \<Rightarrow> bool" where
  "tso_terminal_exec P s \<longleftrightarrow>
     (\<forall>p < n_procs P. \<not> tso_enabled P (AProc p) s) \<and>
     (\<forall>p < n_procs P. tbuf_of s p = [])"

text \<open>
  \<open>tso_finished_exec\<close> истинно, когда все процессы дошли до конца кода и все
  буферы записи пусты. Без опустошения буферов запись ещё не попала в общую
  память, и прогон TSO нельзя считать завершённым.
\<close>
definition tso_finished_exec :: "program \<Rightarrow> tso_state \<Rightarrow> bool" where
  "tso_finished_exec P s \<longleftrightarrow>
     (\<forall>p < n_procs P. tpc_of s p = length (code P p)) \<and>
     (\<forall>p < n_procs P. tbuf_of s p = [])"

text \<open>
  Конечный квантор в \<open>terminal_exec\<close> совпадает с квантором по всем номерам
  процессов: если \<open>p\<close> не меньше \<open>n_procs\<close>, то \<open>enabled\<close> ложно. Лемма связывает
  исполняемый предикат с формальным понятием терминального состояния.
\<close>
lemma terminal_exec_iff:
  "terminal_exec P s \<longleftrightarrow> (\<forall>p. \<not> enabled P p s)"
proof
  assume exec: "terminal_exec P s"
  show "\<forall>p. \<not> enabled P p s"
  proof
    fix p
    show "\<not> enabled P p s"
    proof (cases "p < n_procs P")
      case True
      then show ?thesis using exec by (simp add: terminal_exec_def)
    next
      case False
      then show ?thesis by (auto simp: enabled_def next_op_def)
    qed
  qed
next
  assume "\<forall>p. \<not> enabled P p s"
  then show "terminal_exec P s" by (simp add: terminal_exec_def)
qed

text \<open>
  \<open>finished_exec\<close> совпадает с \<open>finished\<close>: оба требуют, чтобы счётчик команд
  каждого процесса программы равнялся длине его кода. Равенство нужно, чтобы
  результаты OCaml читать в терминах формального предиката завершения.
\<close>
lemma finished_exec_iff:
  "finished_exec P s \<longleftrightarrow> finished P s"
  by (simp add: finished_exec_def finished_def)

section \<open>Конструкторы для генерации кода\<close>

text \<open>
  \<open>mk_program\<close> собирает запись программы из числа процессов, переменных,
  регистров, мьютексов и функции кода. Выгрузка в OCaml не умеет строить
  HOL-запись через синтаксис \<open>\<lparr> ... \<rparr>\<close>, поэтому нужен обычный конструктор.
\<close>
definition mk_program ::
  "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (pid \<Rightarrow> op list) \<Rightarrow> program"
where
  "mk_program np nv nr nm c =
     \<lparr> n_procs = np, n_vars = nv, n_regs = nr, n_mutexes = nm, code = c \<rparr>"

text \<open>
  Следующие обёртки дают генератору кода именованные константы для нуля,
  преемника, перевода натурального в целое, смены знака и равенства.
  Без них целевой модуль опирался бы на встроенные операции HOL, которые
  \<open>export_code\<close> не всегда печатает как отдельные функции.
\<close>

text \<open>
  \<open>nat_zero\<close> — константа нуля для натуральных чисел в выгруженном коде.
\<close>
definition nat_zero :: nat where
  "nat_zero = 0"

text \<open>
  \<open>nat_suc\<close> — функция преемника натурального числа.
\<close>
definition nat_suc :: "nat \<Rightarrow> nat" where
  "nat_suc = Suc"

text \<open>
  \<open>int_of_nat_exec\<close> переводит натуральное число в целое, как это делает
  вложение \<open>int\<close> в HOL.
\<close>
definition int_of_nat_exec :: "nat \<Rightarrow> int" where
  "int_of_nat_exec = int"

text \<open>
  \<open>int_neg_exec\<close> меняет знак целого числа.
\<close>
definition int_neg_exec :: "int \<Rightarrow> int" where
  "int_neg_exec = uminus"

text \<open>
  \<open>int_eq_exec\<close> — равенство целых чисел как отдельная функция.
\<close>
definition int_eq_exec :: "int \<Rightarrow> int \<Rightarrow> bool" where
  "int_eq_exec = (=)"

text \<open>
  \<open>nat_eq_exec\<close> — равенство натуральных чисел как отдельная функция.
\<close>
definition nat_eq_exec :: "nat \<Rightarrow> nat \<Rightarrow> bool" where
  "nat_eq_exec = (=)"

text \<open>
  Команда \<open>export_code\<close> печатает в модуль OCaml \<open>Opdr\<close> семантику SC и TSO,
  конечные предикаты завершения, независимость шагов и контрольные программы
  спинлока и взаимной блокировки. Этот модуль сравнивают с проверщиком на Rust.
\<close>
export_code
  nat_zero nat_suc nat_eq_exec int_of_nat_exec int_neg_exec int_eq_exec
  mk_program
  step run enabled next_op exec_op initial_state
  terminal_exec finished_exec
  conflict independent_ops
  tso_step tso_run tso_enabled tso_next_op tso_exec_op tso_flush
  initial_tso_state tso_terminal_exec tso_finished_exec
  prog_spinlock prog_spinlock_n prog_mutex_deadlock prog_mutex_cycle
  n_procs n_vars n_regs n_mutexes code
  pc_of mem_of reg_of owner_of
  tpc_of tmem_of treg_of towner_of tbuf_of
  Read WriteConst WriteRegAdd Cas Lock Unlock JumpIfZero Fence
  AProc AFlush
  in OCaml module_name Opdr file_prefix opdr_export

end
