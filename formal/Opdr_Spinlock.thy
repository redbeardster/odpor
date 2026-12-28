theory Opdr_Spinlock
  imports Opdr_Traces
begin

text \<open>
  The CAS spinlock of \<open>src/main.rs\<close> can spin while the lock is held, so a
  finished execution of at least two threads may be arbitrarily long. A
  fixed \<open>max_steps\<close> therefore misses some finished executions. Every
  finished execution of \<open>n\<close> spinlock threads leaves the shared counter
  equal to \<open>n\<close>. A cycle of \<open>n\<close> mutexes, with thread \<open>p\<close> locking \<open>p\<close> and
  then \<open>(p + 1) mod n\<close>, reaches a deadlock for every \<open>n \<ge> 2\<close>: no process
  is enabled and the run is unfinished. The two-thread programs are
  special cases of these statements.
\<close>

text \<open>
  Эта теория разбирает две контрольные программы проверщика. Сначала задаются
  двухпоточный CAS-спинлок и двухпоточная взаимная блокировка. Затем для
  спинлока строятся сколь угодно длинные незавершённые и завершённые прогоны
  и инвариант, из которого следует, что в конце счётчик равен двум. Те же
  утверждения обобщаются на \<open>n\<close> потоков. В конце цикл из \<open>n\<close> мьютексов
  доходит до тупика при любом \<open>n \<ge> 2\<close>.
\<close>

section \<open>Контрольные программы и завершённость\<close>

text \<open>
  \<open>spinlock_body\<close> — код одного потока спинлока. Сначала \<open>Cas 0 0 1 0\<close>
  пытается записать единицу в ячейку замка, если там ноль, и кладёт успех
  в регистр 0. \<open>JumpIfZero 0 0\<close> при неудаче возвращает поток к попытке.
  Затем поток читает счётчик в регистр 1, увеличивает его на единицу и
  освобождает замок записью нуля. Этот список общий для двух потоков и для
  обобщения на \<open>n\<close> потоков.
\<close>
definition spinlock_body :: "op list" where
  "spinlock_body =
     [Cas 0 0 1 0,
      JumpIfZero 0 0,
      Read 1 1,
      WriteRegAdd 1 1 1,
      WriteConst 0 0]"

text \<open>
  \<open>prog_spinlock\<close> — программа из двух процессов с тем же телом спинлока,
  двумя переменными и двумя регистрами, без мьютексов. Переменная 0 служит
  замком, переменная 1 — общим счётчиком. На этой программе доказываются
  первые утверждения о неограниченной длине прогонов.
\<close>
definition prog_spinlock :: program where
  "prog_spinlock =
     \<lparr> n_procs = 2,
       n_vars = 2,
       n_regs = 2,
       n_mutexes = 0,
       code = (\<lambda>p. if p < 2 then spinlock_body else []) \<rparr>"

text \<open>
  \<open>prog_mutex_deadlock\<close> — два процесса и два мьютекса. Процесс 0 захватывает
  мьютексы 0 и 1, процесс 1 — мьютексы 1 и 0. Если каждый успевает взять
  свой первый мьютекс, оба ждут чужой и возникает взаимная блокировка.
\<close>
definition prog_mutex_deadlock :: program where
  "prog_mutex_deadlock =
     \<lparr> n_procs = 2,
       n_vars = 0,
       n_regs = 0,
       n_mutexes = 2,
       code = (\<lambda>p. if p = 0 then [Lock 0, Lock 1, Unlock 1, Unlock 0]
                   else if p = 1 then [Lock 1, Lock 0, Unlock 0, Unlock 1]
                   else []) \<rparr>"

text \<open>
  \<open>finished\<close> истинно, когда счётчик команд каждого процесса программы равен
  длине его кода. Предикат отличает успешное завершение всех потоков от
  остановки из-за тупика, где процессы ещё не дошли до конца.
\<close>
definition finished :: "program \<Rightarrow> state \<Rightarrow> bool" where
  "finished P s \<longleftrightarrow> (\<forall>p < n_procs P. pc_of s p = length (code P p))"

text \<open>
  Программа \<open>prog_spinlock\<close> корректна: процессов больше нуля, и каждая
  операция тела укладывается в объявленные переменные и регистры. Это
  условие входа семантики для контрольного примера.
\<close>
lemma prog_spinlock_wf: "program_wf prog_spinlock"
  unfolding program_wf_def prog_spinlock_def spinlock_body_def op_wf_def
  by auto

text \<open>
  Программа \<open>prog_mutex_deadlock\<close> корректна: оба процесса используют только
  мьютексы 0 и 1. Лемма подтверждает, что пример взаимной блокировки
  допустим для модели.
\<close>
lemma prog_mutex_deadlock_wf: "program_wf prog_mutex_deadlock"
  unfolding program_wf_def prog_mutex_deadlock_def op_wf_def
  by auto

text \<open>
  Набор \<open>spinlock_simps\<close> раскрывает программу спинлока, её тело, начальное
  состояние и определения шага. Им пользуются вычислительные леммы о
  конкретных прогонах, где нужно упростить \<open>run\<close> и \<open>step\<close>.
\<close>
lemmas spinlock_simps =
  prog_spinlock_def spinlock_body_def initial_state_def
  step_def next_op_def op_wf_def

text \<open>
  Два состояния равны, если совпадают счётчики команд, память, регистры и
  владельцы мьютексов. Правило нужно, когда после шага состояние задано
  обновлением полей и его надо отождествить с явно выписанным состоянием.
\<close>
lemma state_eqI:
  assumes "pc_of s = pc_of t"
    and "mem_of s = mem_of t"
    and "reg_of s = reg_of t"
    and "owner_of s = owner_of t"
  shows "s = t"
  using assms by (cases s, cases t) simp

section \<open>Двухпоточный спинлок: конкретные прогоны\<close>

text \<open>
  Прогон \<open>[0, 0]\<close> из начального состояния определён: процесс 0 успешно
  выполняет CAS и переход в критическую секцию. Существование этого прогона
  позволяет затем взять его конечное состояние через \<open>the\<close>.
\<close>
lemma spinlock_acquire_run:
  "run prog_spinlock initial_state [0, 0] \<noteq> None"
  by (simp add: spinlock_simps)

text \<open>
  \<open>spin_held\<close> — состояние после того, как процесс 0 захватил замок и вошёл
  в критическую секцию, а процесс 1 ещё не начинал работу. От этого состояния
  строится цикл ожидания второго потока.
\<close>
definition spin_held :: state where
  "spin_held = the (run prog_spinlock initial_state [0, 0])"

text \<open>
  Прогон \<open>[0, 0]\<close> заканчивается именно в \<open>spin_held\<close>. Равенство нужно, чтобы
  дальше рассуждать о шагах из этого состояния, а не о неопределённом \<open>the\<close>.
\<close>
lemma spin_held_run:
  "run prog_spinlock initial_state [0, 0] = Some spin_held"
proof -
  obtain s where "run prog_spinlock initial_state [0, 0] = Some s"
    using spinlock_acquire_run by auto
  then show ?thesis by (simp add: spin_held_def)
qed

text \<open>
  В \<open>spin_held\<close> процесс 0 стоит на чтении счётчика, процесс 1 ещё на CAS,
  замок занят, счётчик нулевой, регистр успеха процесса 0 равен единице.
  Эти поля нужны, чтобы вычислить неудачный CAS и возврат процесса 1.
\<close>
lemma spin_held_fields:
  "pc_of spin_held 0 = 2 \<and>
   pc_of spin_held 1 = 0 \<and>
   mem_of spin_held 0 = 1 \<and>
   mem_of spin_held 1 = 0 \<and>
   reg_of spin_held 0 0 = 1 \<and>
   reg_of spin_held 1 0 = 0 \<and>
   (\<forall>p r. p \<noteq> 0 \<or> r \<noteq> 0 \<longrightarrow> p \<noteq> 1 \<or> r \<noteq> 0 \<longrightarrow> reg_of spin_held p r = 0) \<and>
   owner_of spin_held = owner_of initial_state"
  by (simp add: spin_held_def spinlock_simps)

text \<open>
  Короткий прогон, в котором сначала полностью отрабатывает процесс 0, затем
  процесс 1, определён. Он даёт конкретный завершённый пример без ожидания.
\<close>
lemma spinlock_terminating_run:
  "run prog_spinlock initial_state [0, 0, 0, 0, 0, 1, 1, 1, 1, 1] \<noteq> None"
  by (simp add: spinlock_simps)

text \<open>
  В конце короткого завершённого прогона счётчик равен двум: каждый поток
  увеличил его один раз. Это частный случай общего утверждения о счётчике.
\<close>
lemma spinlock_terminating_counter:
  "mem_of (the (run prog_spinlock initial_state [0, 0, 0, 0, 0, 1, 1, 1, 1, 1])) 1 = 2"
  by (simp add: spinlock_simps)

text \<open>
  Короткий прогон завершает оба процесса. Вместе с длиной более длинных
  прогонов это показывает, что завершение возможно и после произвольного
  ожидания.
\<close>
lemma spinlock_terminating_finished:
  "finished prog_spinlock
     (the (run prog_spinlock initial_state [0, 0, 0, 0, 0, 1, 1, 1, 1, 1]))"
  by (auto simp: finished_def spinlock_simps)

text \<open>
  \<open>spin_wait n\<close> — последовательность из \<open>n\<close> пар шагов процесса 1. Каждая пара
  — неудачный CAS и возврат к началу цикла ожидания, пока замок держит
  процесс 0.
\<close>
fun spin_wait :: "nat \<Rightarrow> pid list" where
  "spin_wait 0 = []"
| "spin_wait (Suc n) = spin_wait n @ [1, 1]"

text \<open>
  Длина \<open>spin_wait n\<close> равна \<open>2 * n\<close>. Оценка нужна, чтобы построить прогон
  длиннее любой заданной границы.
\<close>
lemma spin_wait_length: "length (spin_wait n) = 2 * n"
  by (induct n) simp_all

text \<open>
  Из \<open>spin_held\<close> шаг процесса 1 — неудачный CAS: замок уже равен единице,
  поэтому память не меняется, счётчик команд процесса 1 становится 1, а
  регистр успеха обнуляется. Это первый шаг одного оборота ожидания.
\<close>
lemma spin_held_fail_cas:
  "step prog_spinlock 1 spin_held =
     Some (spin_held \<lparr> pc_of := (pc_of spin_held)(1 := 1),
                      reg_of := (reg_of spin_held)(1 := (reg_of spin_held 1)(0 := 0)) \<rparr>)"
proof -
  have pc: "pc_of spin_held 1 = 0" and mem: "mem_of spin_held 0 = 1"
    using spin_held_fields by simp_all
  show ?thesis
    using pc mem
    by (simp add: prog_spinlock_def spinlock_body_def step_def next_op_def op_wf_def)
qed

text \<open>
  После неудачного CAS процесс 1 выполняет \<open>JumpIfZero\<close> и возвращается в
  \<open>spin_held\<close>: регистр успеха равен нулю, поэтому счётчик команд снова 0,
  а остальные поля совпадают с состоянием удержания замка.
\<close>
lemma spin_held_jump_back:
  "step prog_spinlock 1
      (spin_held \<lparr> pc_of := (pc_of spin_held)(1 := 1),
                  reg_of := (reg_of spin_held)(1 := (reg_of spin_held 1)(0 := 0)) \<rparr>) =
     Some spin_held"
proof -
  let ?after = "spin_held \<lparr> pc_of := (pc_of spin_held)(1 := 1),
                          reg_of := (reg_of spin_held)(1 := (reg_of spin_held 1)(0 := 0)) \<rparr>"
  have pc: "pc_of ?after 1 = 1" by simp
  have reg: "reg_of ?after 1 0 = 0" by simp
  have jumped: "step prog_spinlock 1 ?after =
      Some (?after \<lparr> pc_of := (pc_of ?after)(1 := 0) \<rparr>)"
    using pc reg
    by (simp add: prog_spinlock_def spinlock_body_def step_def next_op_def op_wf_def)
  have restored: "?after \<lparr> pc_of := (pc_of ?after)(1 := 0) \<rparr> = spin_held"
  proof (rule state_eqI)
    show "pc_of (?after \<lparr> pc_of := (pc_of ?after)(1 := 0) \<rparr>) = pc_of spin_held"
    proof (rule ext)
      fix p
      show "pc_of (?after \<lparr> pc_of := (pc_of ?after)(1 := 0) \<rparr>) p = pc_of spin_held p"
      proof (cases "p = 1")
        case True
        then show ?thesis using spin_held_fields by simp
      next
        case False
        then show ?thesis by simp
      qed
    qed
    show "mem_of (?after \<lparr> pc_of := (pc_of ?after)(1 := 0) \<rparr>) = mem_of spin_held" by simp
    show "reg_of (?after \<lparr> pc_of := (pc_of ?after)(1 := 0) \<rparr>) = reg_of spin_held"
    proof (rule ext)
      fix p
      show "reg_of (?after \<lparr> pc_of := (pc_of ?after)(1 := 0) \<rparr>) p = reg_of spin_held p"
      proof (rule ext)
        fix r
        show "reg_of (?after \<lparr> pc_of := (pc_of ?after)(1 := 0) \<rparr>) p r = reg_of spin_held p r"
        proof (cases "p = 1 \<and> r = 0")
          case True
          then show ?thesis using spin_held_fields by simp
        next
          case False
          then show ?thesis by (auto simp: fun_upd_def)
        qed
      qed
    qed
    show "owner_of (?after \<lparr> pc_of := (pc_of ?after)(1 := 0) \<rparr>) = owner_of spin_held" by simp
  qed
  show ?thesis using jumped restored by simp
qed

text \<open>
  Два шага процесса 1 из \<open>spin_held\<close> возвращают то же состояние. Это один
  полный оборот цикла ожидания, из которого собирается сколь угодно длинный
  незавершённый прогон.
\<close>
lemma spinlock_spin_returns:
  "run prog_spinlock spin_held [1, 1] = Some spin_held"
  using spin_held_fail_cas spin_held_jump_back by simp

text \<open>
  После захвата замка процессом 0 любое число оборотов ожидания процесса 1
  оставляет систему в \<open>spin_held\<close>. Индукция по числу оборотов опирается на
  возврат \<open>[1, 1]\<close>.
\<close>
lemma spinlock_spin_run:
  "run prog_spinlock initial_state ([0, 0] @ spin_wait n) = Some spin_held"
proof (induct n)
  case 0
  show ?case using spin_held_run by simp
next
  case (Suc n)
  have assoc: "[0, 0] @ spin_wait (Suc n) = ([0, 0] @ spin_wait n) @ [1, 1]"
    by simp
  have "run prog_spinlock initial_state ([0, 0] @ spin_wait (Suc n)) =
      (case run prog_spinlock initial_state ([0, 0] @ spin_wait n) of
         None \<Rightarrow> None
       | Some s' \<Rightarrow> run prog_spinlock s' [1, 1])"
    unfolding assoc by (rule run_append)
  then show ?case using Suc.hyps spinlock_spin_returns by simp
qed

text \<open>
  Состояние \<open>spin_held\<close> не завершено: процесс 0 ещё не дошёл до конца кода.
  Поэтому длинный прогон ожидания остаётся незавершённым.
\<close>
lemma spinlock_spin_not_finished:
  "\<not> finished prog_spinlock spin_held"
proof -
  have "pc_of spin_held 0 = 2" using spin_held_fields by simp
  moreover have "length (code prog_spinlock 0) = 5"
    by (simp add: prog_spinlock_def spinlock_body_def)
  ultimately have ne: "pc_of spin_held 0 \<noteq> length (code prog_spinlock 0)" by simp
  show ?thesis
  proof
    assume "finished prog_spinlock spin_held"
    then have "pc_of spin_held 0 = length (code prog_spinlock 0)"
      by (simp add: finished_def prog_spinlock_def)
    then show False using ne by simp
  qed
qed

text \<open>
  Для любой границы \<open>n\<close> есть незавершённый прогон длиннее \<open>n\<close>: процесс 0
  держит замок, а процесс 1 крутится в цикле ожидания. Значит, ограничение
  длины само по себе не исчерпывает незавершённые исполнения спинлока.
\<close>
theorem spinlock_unfinished_runs_unbounded:
  "\<exists>w s. run prog_spinlock initial_state w = Some s \<and>
      length w > n \<and> \<not> finished prog_spinlock s"
proof -
  let ?w = "[0, 0] @ spin_wait (Suc n)"
  have "run prog_spinlock initial_state ?w = Some spin_held"
    by (rule spinlock_spin_run)
  moreover have "length ?w > n" by (simp add: spin_wait_length)
  moreover have "\<not> finished prog_spinlock spin_held"
    by (rule spinlock_spin_not_finished)
  ultimately show ?thesis by blast
qed

text \<open>
  \<open>spinlock_long_finish n\<close> сначала даёт процессу 0 захватить замок, затем
  крутит процесс 1 \<open>n\<close> оборотов и после этого доводит оба потока до конца.
  Так получается завершённый прогон произвольной длины.
\<close>
definition spinlock_long_finish :: "nat \<Rightarrow> pid list" where
  "spinlock_long_finish n =
     [0, 0] @ spin_wait n @ [0, 0, 0, 1, 1, 1, 1, 1]"

text \<open>
  Длина \<open>spinlock_long_finish n\<close> равна \<open>10 + 2 * n\<close>. Оценка позволяет выбрать
  число оборотов так, чтобы прогон стал длиннее заданной границы.
\<close>
lemma spinlock_long_finish_length:
  "length (spinlock_long_finish n) = 10 + 2 * n"
  by (simp add: spinlock_long_finish_def spin_wait_length)

text \<open>
  Если продолжить \<open>spin_held\<close> хвостом завершения, получится то же состояние,
  что и у короткого прогона без ожидания. Ожидание не меняет итог, потому
  что цикл возвращает систему в \<open>spin_held\<close>.
\<close>
lemma spinlock_finish_from_held:
  "run prog_spinlock spin_held [0, 0, 0, 1, 1, 1, 1, 1] =
     run prog_spinlock initial_state [0, 0, 0, 0, 0, 1, 1, 1, 1, 1]"
proof -
  have held: "run prog_spinlock initial_state [0, 0] = Some spin_held"
    by (rule spin_held_run)
  have "run prog_spinlock initial_state ([0, 0] @ [0, 0, 0, 1, 1, 1, 1, 1]) =
      (case run prog_spinlock initial_state [0, 0] of
         None \<Rightarrow> None
       | Some s' \<Rightarrow> run prog_spinlock s' [0, 0, 0, 1, 1, 1, 1, 1])"
    by (rule run_append)
  then show ?thesis using held by simp
qed

text \<open>
  Длинный завершающий прогон даёт то же конечное состояние, что и короткий
  прогон без ожидания. Поэтому свойства короткого прогона переносятся на
  прогоны произвольной длины.
\<close>
lemma spinlock_long_finish_run:
  "run prog_spinlock initial_state (spinlock_long_finish n) =
     run prog_spinlock initial_state [0, 0, 0, 0, 0, 1, 1, 1, 1, 1]"
proof -
  have spin: "run prog_spinlock initial_state ([0, 0] @ spin_wait n) = Some spin_held"
    by (rule spinlock_spin_run)
  have assoc: "spinlock_long_finish n =
      ([0, 0] @ spin_wait n) @ [0, 0, 0, 1, 1, 1, 1, 1]"
    by (simp add: spinlock_long_finish_def)
  have "run prog_spinlock initial_state (spinlock_long_finish n) =
      (case run prog_spinlock initial_state ([0, 0] @ spin_wait n) of
         None \<Rightarrow> None
       | Some s' \<Rightarrow> run prog_spinlock s' [0, 0, 0, 1, 1, 1, 1, 1])"
    unfolding assoc by (rule run_append)
  then show ?thesis using spin spinlock_finish_from_held by simp
qed

text \<open>
  Для любой границы \<open>n\<close> есть завершённый прогон длиннее \<open>n\<close>, и в его конце
  счётчик равен двум. Ожидание второго потока удлиняет исполнение, но не
  мешает обоим потокам закончить работу.
\<close>
theorem spinlock_finished_runs_unbounded:
  "\<exists>w s. run prog_spinlock initial_state w = Some s \<and>
      finished prog_spinlock s \<and> length w > n \<and> mem_of s 1 = 2"
proof -
  let ?w = "spinlock_long_finish (Suc n)"
  let ?short = "[0, 0, 0, 0, 0, 1, 1, 1, 1, 1]"
  have run_eq: "run prog_spinlock initial_state ?w =
      run prog_spinlock initial_state ?short"
    by (rule spinlock_long_finish_run)
  have some: "run prog_spinlock initial_state ?short \<noteq> None"
    by (rule spinlock_terminating_run)
  then obtain s where run: "run prog_spinlock initial_state ?w = Some s"
    using run_eq by auto
  have fin: "finished prog_spinlock s"
    using run run_eq spinlock_terminating_finished by simp
  have len: "length ?w > n" by (simp add: spinlock_long_finish_length)
  have mem: "mem_of s 1 = 2"
    using run run_eq spinlock_terminating_counter by simp
  show ?thesis using run fin len mem by blast
qed

text \<open>
  Для любой границы \<open>max_steps\<close> существует завершённый прогон спинлока
  длиннее этой границы. Здесь \<open>max_steps\<close> — произвольное натуральное число,
  а не отдельная константа теории. Утверждение показывает, что фиксированный
  предел шагов проверщика пропускает некоторые завершённые исполнения.
\<close>
theorem max_steps_misses_spinlock_finish:
  "\<exists>w s. run prog_spinlock initial_state w = Some s \<and>
      finished prog_spinlock s \<and> length w > max_steps"
  using spinlock_finished_runs_unbounded[where n = max_steps] by blast

section \<open>Двухпоточная взаимная блокировка\<close>

text \<open>
  Набор \<open>deadlock_simps\<close> раскрывает программу взаимной блокировки и определения
  шага. Им пользуются вычислительные леммы о прогоне \<open>[0, 1]\<close>.
\<close>
lemmas deadlock_simps =
  prog_mutex_deadlock_def initial_state_def step_def next_op_def op_wf_def

text \<open>
  Прогон \<open>[0, 1]\<close> определён: каждый процесс успевает захватить свой первый
  мьютекс. После этого оба ждут второй мьютекс, уже занятый другим процессом.
\<close>
lemma mutex_deadlock_run:
  "run prog_mutex_deadlock initial_state [0, 1] \<noteq> None"
  by (simp add: deadlock_simps)

text \<open>
  После прогона \<open>[0, 1]\<close> ни один из двух процессов не разрешён, и состояние
  не завершено. Это явный тупик двухпоточной программы: поиск, который
  останавливается только на завершённых состояниях, должен учитывать такие
  остановки отдельно.
\<close>
theorem mutex_deadlock_reached:
  "\<exists>s. run prog_mutex_deadlock initial_state [0, 1] = Some s \<and>
      \<not> enabled prog_mutex_deadlock 0 s \<and>
      \<not> enabled prog_mutex_deadlock 1 s \<and>
      \<not> finished prog_mutex_deadlock s"
proof -
  let ?s = "the (run prog_mutex_deadlock initial_state [0, 1])"
  have run: "run prog_mutex_deadlock initial_state [0, 1] = Some ?s"
  proof -
    obtain s where "run prog_mutex_deadlock initial_state [0, 1] = Some s"
      using mutex_deadlock_run by auto
    then show ?thesis by simp
  qed
  have en0: "\<not> enabled prog_mutex_deadlock 0 ?s"
    by (simp add: deadlock_simps enabled_def)
  have en1: "\<not> enabled prog_mutex_deadlock 1 ?s"
    by (simp add: deadlock_simps enabled_def)
  have fin: "\<not> finished prog_mutex_deadlock ?s"
    by (auto simp: finished_def deadlock_simps)
  show ?thesis using run en0 en1 fin by blast
qed

section \<open>Инвариант двухпоточного спинлока\<close>

text \<open>
  \<open>spin_holder s p\<close> означает, что процесс \<open>p\<close> уже владеет замком: он либо
  прошёл успешный CAS и ещё не освободил замок, либо стоит в критической
  секции. Условие на счётчик команд 1 и регистр 0 отделяет успешный CAS от
  неудачного, после которого процесс только ждёт.
\<close>
definition spin_holder :: "state \<Rightarrow> pid \<Rightarrow> bool" where
  "spin_holder s p \<longleftrightarrow>
     pc_of s p = 2 \<or> pc_of s p = 3 \<or> pc_of s p = 4 \<or>
     (pc_of s p = 1 \<and> reg_of s p 0 = 1)"

text \<open>
  \<open>spin_counted s p\<close> означает, что процесс \<open>p\<close> уже увеличил общий счётчик:
  он стоит на освобождении замка или уже закончил работу. По этому признаку
  инвариант считает значение счётчика.
\<close>
definition spin_counted :: "state \<Rightarrow> pid \<Rightarrow> bool" where
  "spin_counted s p \<longleftrightarrow> pc_of s p = 4 \<or> pc_of s p = 5"

text \<open>
  \<open>spin_inv\<close> — инвариант двухпоточного спинлока. Счётчики команд двух
  процессов не выходят за длину тела, остальные процессы стоят в нуле.
  Замок равен нулю или единице и занят тогда и только тогда, когда есть
  ровно один владелец. Владелец хранит в регистре 0 единицу. Счётчик равен
  числу процессов, которые уже выполнили увеличение. Регистр 1 владельца
  согласован со счётчиком на шагах чтения и записи. Инвариант нужен, чтобы
  из завершённости вывести значение счётчика для любого прогона, а не только
  для явно построенных последовательностей.
\<close>
definition spin_inv :: "state \<Rightarrow> bool" where
  "spin_inv s \<longleftrightarrow>
     pc_of s 0 \<le> 5 \<and> pc_of s 1 \<le> 5 \<and>
     (\<forall>p. 2 \<le> p \<longrightarrow> pc_of s p = 0) \<and>
     (mem_of s 0 = 0 \<or> mem_of s 0 = 1) \<and>
     (mem_of s 0 = 1 \<longleftrightarrow> spin_holder s 0 \<or> spin_holder s 1) \<and>
     \<not> (spin_holder s 0 \<and> spin_holder s 1) \<and>
     (\<forall>p<2. spin_holder s p \<longrightarrow> reg_of s p 0 = 1) \<and>
     (\<forall>p<2. pc_of s p = 0 \<longrightarrow> reg_of s p 0 = 0) \<and>
     (\<forall>p<2. pc_of s p = 1 \<longrightarrow> reg_of s p 0 = 0 \<or> reg_of s p 0 = 1) \<and>
     mem_of s 1 =
       (if spin_counted s 0 then 1 else 0) + (if spin_counted s 1 then 1 else 0) \<and>
     (\<forall>p<2. pc_of s p = 3 \<longrightarrow> reg_of s p 1 = mem_of s 1) \<and>
     (\<forall>p<2. pc_of s p = 4 \<longrightarrow> reg_of s p 1 + 1 = mem_of s 1)"

text \<open>
  Начальное состояние удовлетворяет \<open>spin_inv\<close>: все счётчики команд нулевые,
  замок свободен, счётчик нулевой, владельцев нет. Это база сохранения
  инварианта вдоль прогона.
\<close>
lemma spin_inv_initial: "spin_inv initial_state"
  by (simp add: spin_inv_def spin_holder_def spin_counted_def initial_state_def)

text \<open>
  Если шаг программы \<open>prog_spinlock\<close> определён, то номер процесса меньше двух.
  Лемма отсекает процессы с пустым кодом при разборе сохранения инварианта.
\<close>
lemma spinlock_step_pid:
  assumes "step prog_spinlock p s = Some s'"
  shows "p < 2"
  using assms by (auto simp: step_some_iff next_op_some_iff prog_spinlock_def)

text \<open>
  Пока процесс спинлока не закончил тело, его следующая операция — элемент
  \<open>spinlock_body\<close> с номером текущего счётчика команд. Лемма позволяет разбирать
  шаг по позиции в теле.
\<close>
lemma spinlock_next_body:
  assumes "p < 2" and "pc_of s p < 5"
  shows "next_op prog_spinlock p s = Some (spinlock_body ! pc_of s p)"
  using assms by (simp add: next_op_def prog_spinlock_def spinlock_body_def)

text \<open>
  Правило введения \<open>spin_inv\<close>: если выполнены все пункты инварианта, то
  состояние ему удовлетворяет. Им пользуются все ветви доказательства
  сохранения, чтобы не раскрывать определение заново.
\<close>
lemma spin_invI:
  assumes "pc_of s 0 \<le> 5" and "pc_of s 1 \<le> 5"
    and "\<forall>p. 2 \<le> p \<longrightarrow> pc_of s p = 0"
    and "mem_of s 0 = 0 \<or> mem_of s 0 = 1"
    and "mem_of s 0 = 1 \<longleftrightarrow> spin_holder s 0 \<or> spin_holder s 1"
    and "\<not> (spin_holder s 0 \<and> spin_holder s 1)"
    and "\<forall>p<2. spin_holder s p \<longrightarrow> reg_of s p 0 = 1"
    and "\<forall>p<2. pc_of s p = 0 \<longrightarrow> reg_of s p 0 = 0"
    and "\<forall>p<2. pc_of s p = 1 \<longrightarrow> reg_of s p 0 = 0 \<or> reg_of s p 0 = 1"
    and "mem_of s 1 =
      (if spin_counted s 0 then 1 else 0) + (if spin_counted s 1 then 1 else 0)"
    and "\<forall>p<2. pc_of s p = 3 \<longrightarrow> reg_of s p 1 = mem_of s 1"
    and "\<forall>p<2. pc_of s p = 4 \<longrightarrow> reg_of s p 1 + 1 = mem_of s 1"
  shows "spin_inv s"
  using assms by (simp add: spin_inv_def)

text \<open>
  Признак владельца зависит только от счётчика команд и регистра 0 данного
  процесса. Если шаг другого процесса эти поля не меняет, владение сохраняется.
\<close>
lemma spin_holder_other:
  assumes pc: "pc_of t q = pc_of s q" and reg: "reg_of t q = reg_of s q"
  shows "spin_holder t q = spin_holder s q"
  using assms by (simp add: spin_holder_def)

text \<open>
  Признак уже увеличенного счётчика зависит только от счётчика команд
  процесса. Если чужой шаг этот счётчик не меняет, признак сохраняется.
\<close>
lemma spin_counted_other:
  assumes "pc_of t q = pc_of s q"
  shows "spin_counted t q = spin_counted s q"
  using assms by (simp add: spin_counted_def)

text \<open>
  Один шаг двухпоточного спинлока сохраняет \<open>spin_inv\<close>. Доказательство
  разбирает позицию процесса в теле: успешный и неудачный CAS, возврат или
  вход в критическую секцию, чтение счётчика, увеличение счётчика и
  освобождение замка. Это главный шаг индукции по прогону.
\<close>
lemma spin_inv_step:
  assumes inv: "spin_inv s" and step: "step prog_spinlock p s = Some s'"
  shows "spin_inv s'"
proof -
  have p2: "p < 2" by (rule spinlock_step_pid[OF step])
  obtain a where np: "next_op prog_spinlock p s = Some a"
    and s': "s' = exec_op p a s"
    using step by (auto simp: step_some_iff)
  have pc_lt: "pc_of s p < 5"
    using np p2 inv by (simp add: next_op_some_iff prog_spinlock_def spinlock_body_def spin_inv_def)
  have a_eq: "a = spinlock_body ! pc_of s p"
    using np spinlock_next_body[OF p2 pc_lt] by simp
  have pc0b: "pc_of s 0 \<le> 5" using inv unfolding spin_inv_def by blast
  have pc1b: "pc_of s 1 \<le> 5" using inv unfolding spin_inv_def by blast
  have restpc: "\<forall>q. 2 \<le> q \<longrightarrow> pc_of s q = 0" using inv unfolding spin_inv_def by blast
  have mem01: "mem_of s 0 = 0 \<or> mem_of s 0 = 1" using inv unfolding spin_inv_def by blast
  have lock: "mem_of s 0 = 1 \<longleftrightarrow> spin_holder s 0 \<or> spin_holder s 1"
    using inv unfolding spin_inv_def by blast
  have excl: "\<not> (spin_holder s 0 \<and> spin_holder s 1)" using inv unfolding spin_inv_def by blast
  have hreg: "\<forall>q<2. spin_holder s q \<longrightarrow> reg_of s q 0 = 1"
    using inv unfolding spin_inv_def by blast
  have zreg: "\<forall>q<2. pc_of s q = 0 \<longrightarrow> reg_of s q 0 = 0"
    using inv unfolding spin_inv_def by blast
  have oreg: "\<forall>q<2. pc_of s q = 1 \<longrightarrow> reg_of s q 0 = 0 \<or> reg_of s q 0 = 1"
    using inv unfolding spin_inv_def by blast
  have cnt: "mem_of s 1 =
      (if spin_counted s 0 then 1 else 0) + (if spin_counted s 1 then 1 else 0)"
    using inv unfolding spin_inv_def by blast
  have r3: "\<forall>q<2. pc_of s q = 3 \<longrightarrow> reg_of s q 1 = mem_of s 1"
    using inv unfolding spin_inv_def by blast
  have r4: "\<forall>q<2. pc_of s q = 4 \<longrightarrow> reg_of s q 1 + 1 = mem_of s 1"
    using inv unfolding spin_inv_def by blast
  show ?thesis
  proof (cases "pc_of s p")
    case 0
    have a: "a = Cas 0 0 1 0" using a_eq 0 by (simp add: spinlock_body_def)
    show ?thesis
    proof (cases "mem_of s 0 = 0")
      case True
      have s'_eq: "s' =
          s \<lparr> pc_of := (pc_of s)(p := 1),
              mem_of := (mem_of s)(0 := 1),
              reg_of := (reg_of s)(p := (reg_of s p)(0 := 1)) \<rparr>"
        using s' a True 0 by simp
      have no_holder: "\<not> spin_holder s 0 \<and> \<not> spin_holder s 1"
        using lock True by simp
      show ?thesis
      proof (rule spin_invI)
        show "pc_of s' 0 \<le> 5" using pc0b pc1b restpc mem01 lock excl hreg zreg oreg cnt r3 r4 s'_eq p2 by (cases "p = 0") simp_all
        show "pc_of s' 1 \<le> 5" using pc0b pc1b restpc mem01 lock excl hreg zreg oreg cnt r3 r4 s'_eq p2 by (cases "p = 0") simp_all
        show "\<forall>q. 2 \<le> q \<longrightarrow> pc_of s' q = 0" using pc0b pc1b restpc mem01 lock excl hreg zreg oreg cnt r3 r4 s'_eq p2 by simp
        show "mem_of s' 0 = 0 \<or> mem_of s' 0 = 1" using s'_eq by simp
        show "mem_of s' 0 = 1 \<longleftrightarrow> spin_holder s' 0 \<or> spin_holder s' 1"
          using s'_eq p2 no_holder by (cases "p = 0") (simp_all add: spin_holder_def)
        show "\<not> (spin_holder s' 0 \<and> spin_holder s' 1)"
          using s'_eq p2 no_holder by (cases "p = 0") (simp_all add: spin_holder_def)
        show "\<forall>q<2. spin_holder s' q \<longrightarrow> reg_of s' q 0 = 1"
        proof (intro allI impI)
          fix q assume q2: "q < 2" and hq: "spin_holder s' q"
          show "reg_of s' q 0 = 1"
          proof (cases "q = p")
            case True
            then show ?thesis using s'_eq by simp
          next
            case False
            have "\<not> spin_holder s q"
            proof (cases "q = 0")
              case True
              then show ?thesis using no_holder by simp
            next
              case False
              have "q = 1" using q2 False by simp
              then show ?thesis using no_holder by simp
            qed
            moreover have "spin_holder s' q = spin_holder s q"
              using s'_eq False by (simp add: spin_holder_def)
            ultimately show ?thesis using hq by simp
          qed
        qed
        show "\<forall>q<2. pc_of s' q = 0 \<longrightarrow> reg_of s' q 0 = 0"
          using pc0b pc1b restpc mem01 lock excl hreg zreg oreg cnt r3 r4 s'_eq p2 by (cases "p = 0") simp_all
        show "\<forall>q<2. pc_of s' q = 1 \<longrightarrow> reg_of s' q 0 = 0 \<or> reg_of s' q 0 = 1"
          using pc0b pc1b restpc mem01 lock excl hreg zreg oreg cnt r3 r4 s'_eq p2 by (cases "p = 0") simp_all
        show "mem_of s' 1 =
            (if spin_counted s' 0 then 1 else 0) + (if spin_counted s' 1 then 1 else 0)"
        proof (cases "p = 0")
          case True
          have "pc_of s 0 = 0" using 0 True by simp
          then have nc0: "\<not> spin_counted s 0" by (simp add: spin_counted_def)
          have nc0': "\<not> spin_counted s' 0" using s'_eq True by (simp add: spin_counted_def)
          have c1: "spin_counted s' 1 = spin_counted s 1" using s'_eq True by (simp add: spin_counted_def)
          show ?thesis using cnt s'_eq nc0 nc0' c1 by simp
        next
          case False
          have p1: "p = 1" using p2 False by simp
          have "pc_of s 1 = 0" using 0 p1 by simp
          then have nc1: "\<not> spin_counted s 1" by (simp add: spin_counted_def)
          have nc1': "\<not> spin_counted s' 1" using s'_eq p1 by (simp add: spin_counted_def)
          have c0: "spin_counted s' 0 = spin_counted s 0" using s'_eq p1 by (simp add: spin_counted_def)
          show ?thesis using cnt s'_eq nc1 nc1' c0 by simp
        qed
        show "\<forall>q<2. pc_of s' q = 3 \<longrightarrow> reg_of s' q 1 = mem_of s' 1"
        proof (intro allI impI)
          fix q assume q2: "q < 2" and pc3: "pc_of s' q = 3"
          have qp: "q \<noteq> p"
          proof
            assume "q = p"
            then have "pc_of s' p = 3" using pc3 by simp
            moreover have "pc_of s' p = 1" using s'_eq by simp
            ultimately show False by simp
          qed
          have "pc_of s q = 3" using pc3 s'_eq qp by simp
          moreover have "reg_of s' q 1 = reg_of s q 1" using s'_eq qp by simp
          moreover have "mem_of s' 1 = mem_of s 1" using s'_eq by simp
          ultimately show "reg_of s' q 1 = mem_of s' 1" using r3 q2 by simp
        qed
        show "\<forall>q<2. pc_of s' q = 4 \<longrightarrow> reg_of s' q 1 + 1 = mem_of s' 1"
        proof (intro allI impI)
          fix q assume q2: "q < 2" and pc4: "pc_of s' q = 4"
          have qp: "q \<noteq> p"
          proof
            assume "q = p"
            then have "pc_of s' p = 4" using pc4 by simp
            moreover have "pc_of s' p = 1" using s'_eq by simp
            ultimately show False by simp
          qed
          have "pc_of s q = 4" using pc4 s'_eq qp by simp
          moreover have "reg_of s' q 1 = reg_of s q 1" using s'_eq qp by simp
          moreover have "mem_of s' 1 = mem_of s 1" using s'_eq by simp
          ultimately show "reg_of s' q 1 + 1 = mem_of s' 1" using r4 q2 by simp
        qed
      qed
    next
      case False
      have mem1: "mem_of s 0 = 1" using mem01 False by simp
      have s'_eq: "s' =
          s \<lparr> pc_of := (pc_of s)(p := 1),
              reg_of := (reg_of s)(p := (reg_of s p)(0 := 0)) \<rparr>"
        using s' a mem1 0 by simp
      have held: "spin_holder s 0 \<or> spin_holder s 1" using lock mem1 by simp
      have not_self: "\<not> spin_holder s p" using 0 by (simp add: spin_holder_def)
      show ?thesis
      proof (rule spin_invI)
        show "pc_of s' 0 \<le> 5" using pc0b pc1b restpc mem01 lock excl hreg zreg oreg cnt r3 r4 s'_eq p2 by (cases "p = 0") simp_all
        show "pc_of s' 1 \<le> 5" using pc0b pc1b restpc mem01 lock excl hreg zreg oreg cnt r3 r4 s'_eq p2 by (cases "p = 0") simp_all
        show "\<forall>q. 2 \<le> q \<longrightarrow> pc_of s' q = 0" using pc0b pc1b restpc mem01 lock excl hreg zreg oreg cnt r3 r4 s'_eq p2 by simp
        show "mem_of s' 0 = 0 \<or> mem_of s' 0 = 1" using pc0b pc1b restpc mem01 lock excl hreg zreg oreg cnt r3 r4 s'_eq by simp
        show "mem_of s' 0 = 1 \<longleftrightarrow> spin_holder s' 0 \<or> spin_holder s' 1"
        proof (cases "p = 0")
          case True
          have h0: "\<not> spin_holder s 0" using not_self True by simp
          have h1: "spin_holder s 1" using held h0 by simp
          have h0': "\<not> spin_holder s' 0" using s'_eq True by (simp add: spin_holder_def)
          have h1': "spin_holder s' 1" using s'_eq True h1 by (simp add: spin_holder_def)
          show ?thesis using mem1 s'_eq h0' h1' by simp
        next
          case False
          have p1: "p = 1" using p2 False by simp
          have h1: "\<not> spin_holder s 1" using not_self p1 by simp
          have h0: "spin_holder s 0" using held h1 by simp
          have h1': "\<not> spin_holder s' 1" using s'_eq p1 by (simp add: spin_holder_def)
          have h0': "spin_holder s' 0" using s'_eq p1 h0 by (simp add: spin_holder_def)
          show ?thesis using mem1 s'_eq h0' h1' by simp
        qed
        show "\<not> (spin_holder s' 0 \<and> spin_holder s' 1)"
        proof (cases "p = 0")
          case True
          have "\<not> spin_holder s' 0" using s'_eq True by (simp add: spin_holder_def)
          then show ?thesis by simp
        next
          case False
          have p1: "p = 1" using p2 False by simp
          have "\<not> spin_holder s' 1" using s'_eq p1 by (simp add: spin_holder_def)
          then show ?thesis by simp
        qed
        show "\<forall>q<2. spin_holder s' q \<longrightarrow> reg_of s' q 0 = 1"
        proof (intro allI impI)
          fix q assume q2: "q < 2" and hq: "spin_holder s' q"
          have qp: "q \<noteq> p"
          proof
            assume "q = p"
            then have "\<not> spin_holder s' p" using s'_eq by (simp add: spin_holder_def)
            then show False using hq \<open>q = p\<close> by simp
          qed
          have "spin_holder s q" using hq s'_eq qp by (simp add: spin_holder_def)
          moreover have "reg_of s' q 0 = reg_of s q 0" using s'_eq qp by simp
          ultimately show "reg_of s' q 0 = 1" using hreg q2 by simp
        qed
        show "\<forall>q<2. pc_of s' q = 0 \<longrightarrow> reg_of s' q 0 = 0"
          using pc0b pc1b restpc mem01 lock excl hreg zreg oreg cnt r3 r4 s'_eq p2 by (cases "p = 0") simp_all
        show "\<forall>q<2. pc_of s' q = 1 \<longrightarrow> reg_of s' q 0 = 0 \<or> reg_of s' q 0 = 1"
          using s'_eq p2 oreg by (cases "p = 0") simp_all
        show "mem_of s' 1 =
            (if spin_counted s' 0 then 1 else 0) + (if spin_counted s' 1 then 1 else 0)"
        proof (cases "p = 0")
          case True
          have "\<not> spin_counted s 0" using 0 True by (simp add: spin_counted_def)
          moreover have "\<not> spin_counted s' 0" using s'_eq True by (simp add: spin_counted_def)
          moreover have "spin_counted s' 1 = spin_counted s 1" using s'_eq True by (simp add: spin_counted_def)
          ultimately show ?thesis using cnt s'_eq by simp
        next
          case False
          have p1: "p = 1" using p2 False by simp
          have "\<not> spin_counted s 1" using 0 p1 by (simp add: spin_counted_def)
          moreover have "\<not> spin_counted s' 1" using s'_eq p1 by (simp add: spin_counted_def)
          moreover have "spin_counted s' 0 = spin_counted s 0" using s'_eq p1 by (simp add: spin_counted_def)
          ultimately show ?thesis using cnt s'_eq by simp
        qed
        show "\<forall>q<2. pc_of s' q = 3 \<longrightarrow> reg_of s' q 1 = mem_of s' 1"
        proof (intro allI impI)
          fix q assume q2: "q < 2" and pc3: "pc_of s' q = 3"
          have qp: "q \<noteq> p"
          proof
            assume "q = p"
            then have "pc_of s' p = 3" using pc3 by simp
            moreover have "pc_of s' p = 1" using s'_eq by simp
            ultimately show False by simp
          qed
          have "pc_of s q = 3" using pc3 s'_eq qp by simp
          moreover have "reg_of s' q 1 = reg_of s q 1" using s'_eq qp by simp
          moreover have "mem_of s' 1 = mem_of s 1" using s'_eq by simp
          ultimately show "reg_of s' q 1 = mem_of s' 1" using r3 q2 by simp
        qed
        show "\<forall>q<2. pc_of s' q = 4 \<longrightarrow> reg_of s' q 1 + 1 = mem_of s' 1"
        proof (intro allI impI)
          fix q assume q2: "q < 2" and pc4: "pc_of s' q = 4"
          have qp: "q \<noteq> p"
          proof
            assume "q = p"
            then have "pc_of s' p = 4" using pc4 by simp
            moreover have "pc_of s' p = 1" using s'_eq by simp
            ultimately show False by simp
          qed
          have "pc_of s q = 4" using pc4 s'_eq qp by simp
          moreover have "reg_of s' q 1 = reg_of s q 1" using s'_eq qp by simp
          moreover have "mem_of s' 1 = mem_of s 1" using s'_eq by simp
          ultimately show "reg_of s' q 1 + 1 = mem_of s' 1" using r4 q2 by simp
        qed
      qed
    qed
  next
    case (Suc pc)
    have pc_eq: "pc_of s p = Suc pc" using Suc by simp
    then show ?thesis
    proof (cases pc)
      case 0
      have pc1: "pc_of s p = 1" using pc_eq 0 by simp
      have a: "a = JumpIfZero 0 0" using a_eq pc1 by (simp add: spinlock_body_def)
      have reg01: "reg_of s p 0 = 0 \<or> reg_of s p 0 = 1"
        using oreg p2 pc1 by simp
      show ?thesis
      proof (cases "reg_of s p 0 = 0")
        case True
        have s'_eq: "s' = s \<lparr> pc_of := (pc_of s)(p := 0) \<rparr>"
          using s' a True pc1 by simp
        have not_holder: "\<not> spin_holder s p"
          using pc1 True by (simp add: spin_holder_def)
        show ?thesis
        proof (rule spin_invI)
          show "pc_of s' 0 \<le> 5" using pc0b pc1b restpc mem01 lock excl hreg zreg oreg cnt r3 r4 s'_eq p2 by (cases "p = 0") simp_all
          show "pc_of s' 1 \<le> 5" using pc0b pc1b restpc mem01 lock excl hreg zreg oreg cnt r3 r4 s'_eq p2 by (cases "p = 0") simp_all
          show "\<forall>q. 2 \<le> q \<longrightarrow> pc_of s' q = 0" using pc0b pc1b restpc mem01 lock excl hreg zreg oreg cnt r3 r4 s'_eq p2 by simp
          show "mem_of s' 0 = 0 \<or> mem_of s' 0 = 1" using pc0b pc1b restpc mem01 lock excl hreg zreg oreg cnt r3 r4 s'_eq by simp
          show "mem_of s' 0 = 1 \<longleftrightarrow> spin_holder s' 0 \<or> spin_holder s' 1"
          proof (cases "p = 0")
            case True
            have h0': "\<not> spin_holder s' 0" using s'_eq True by (simp add: spin_holder_def)
            have h1': "spin_holder s' 1 = spin_holder s 1"
              using s'_eq True by (simp add: spin_holder_def)
            have "mem_of s 0 = 1 \<longleftrightarrow> spin_holder s 1" using lock not_holder True by simp
            then show ?thesis using s'_eq h0' h1' by simp
          next
            case False
            have p1: "p = 1" using p2 False by simp
            have h1': "\<not> spin_holder s' 1" using s'_eq p1 by (simp add: spin_holder_def)
            have h0': "spin_holder s' 0 = spin_holder s 0"
              using s'_eq p1 by (simp add: spin_holder_def)
            have "mem_of s 0 = 1 \<longleftrightarrow> spin_holder s 0" using lock not_holder p1 by simp
            then show ?thesis using s'_eq h0' h1' by simp
          qed
          show "\<not> (spin_holder s' 0 \<and> spin_holder s' 1)"
          proof (cases "p = 0")
            case True
            have "\<not> spin_holder s' 0" using s'_eq True by (simp add: spin_holder_def)
            then show ?thesis by simp
          next
            case False
            have p1: "p = 1" using p2 False by simp
            have "\<not> spin_holder s' 1" using s'_eq p1 by (simp add: spin_holder_def)
            then show ?thesis by simp
          qed
          show "\<forall>q<2. spin_holder s' q \<longrightarrow> reg_of s' q 0 = 1"
            using pc0b pc1b restpc mem01 lock excl hreg zreg oreg cnt r3 r4 s'_eq p2 not_holder by (cases "p = 0") (simp_all add: spin_holder_def)
          show "\<forall>q<2. pc_of s' q = 0 \<longrightarrow> reg_of s' q 0 = 0"
            using pc0b pc1b restpc mem01 lock excl hreg zreg oreg cnt r3 r4 s'_eq p2 pc1 True by (cases "p = 0") simp_all
          show "\<forall>q<2. pc_of s' q = 1 \<longrightarrow> reg_of s' q 0 = 0 \<or> reg_of s' q 0 = 1"
            using pc0b pc1b restpc mem01 lock excl hreg zreg oreg cnt r3 r4 s'_eq p2 by (cases "p = 0") simp_all
          show "mem_of s' 1 =
              (if spin_counted s' 0 then 1 else 0) + (if spin_counted s' 1 then 1 else 0)"
          proof (cases "p = 0")
            case True
            have "\<not> spin_counted s 0" using pc1 True by (simp add: spin_counted_def)
            moreover have "\<not> spin_counted s' 0" using s'_eq True by (simp add: spin_counted_def)
            moreover have "spin_counted s' 1 = spin_counted s 1" using s'_eq True by (simp add: spin_counted_def)
            ultimately show ?thesis using cnt s'_eq by simp
          next
            case False
            have p1: "p = 1" using p2 False by simp
            have "\<not> spin_counted s 1" using pc1 p1 by (simp add: spin_counted_def)
            moreover have "\<not> spin_counted s' 1" using s'_eq p1 by (simp add: spin_counted_def)
            moreover have "spin_counted s' 0 = spin_counted s 0" using s'_eq p1 by (simp add: spin_counted_def)
            ultimately show ?thesis using cnt s'_eq by simp
          qed
          show "\<forall>q<2. pc_of s' q = 3 \<longrightarrow> reg_of s' q 1 = mem_of s' 1"
          proof (intro allI impI)
            fix q assume q2: "q < 2" and pc3: "pc_of s' q = 3"
            have qp: "q \<noteq> p"
            proof
              assume "q = p"
              then have "pc_of s' p = 3" using pc3 by simp
              moreover have "pc_of s' p = 0" using s'_eq by simp
              ultimately show False by simp
            qed
            have "pc_of s q = 3" using pc3 s'_eq qp by simp
            moreover have "reg_of s' q 1 = reg_of s q 1" using s'_eq qp by simp
            moreover have "mem_of s' 1 = mem_of s 1" using s'_eq by simp
            ultimately show "reg_of s' q 1 = mem_of s' 1" using r3 q2 by simp
          qed
          show "\<forall>q<2. pc_of s' q = 4 \<longrightarrow> reg_of s' q 1 + 1 = mem_of s' 1"
          proof (intro allI impI)
            fix q assume q2: "q < 2" and pc4: "pc_of s' q = 4"
            have qp: "q \<noteq> p"
            proof
              assume "q = p"
              then have "pc_of s' p = 4" using pc4 by simp
              moreover have "pc_of s' p = 0" using s'_eq by simp
              ultimately show False by simp
            qed
            have "pc_of s q = 4" using pc4 s'_eq qp by simp
            moreover have "reg_of s' q 1 = reg_of s q 1" using s'_eq qp by simp
            moreover have "mem_of s' 1 = mem_of s 1" using s'_eq by simp
            ultimately show "reg_of s' q 1 + 1 = mem_of s' 1" using r4 q2 by simp
          qed
        qed
      next
        case False
        have reg1: "reg_of s p 0 = 1" using reg01 False by simp
        have s'_eq: "s' = s \<lparr> pc_of := (pc_of s)(p := 2) \<rparr>"
          using s' a False pc1 by (simp add: eval_nat_numeral)
        have holder: "spin_holder s p" using pc1 reg1 by (simp add: spin_holder_def)
        show ?thesis
        proof (rule spin_invI)
          show "pc_of s' 0 \<le> 5" using pc0b pc1b restpc mem01 lock excl hreg zreg oreg cnt r3 r4 s'_eq p2 by (cases "p = 0") simp_all
          show "pc_of s' 1 \<le> 5" using pc0b pc1b restpc mem01 lock excl hreg zreg oreg cnt r3 r4 s'_eq p2 by (cases "p = 0") simp_all
          show "\<forall>q. 2 \<le> q \<longrightarrow> pc_of s' q = 0" using pc0b pc1b restpc mem01 lock excl hreg zreg oreg cnt r3 r4 s'_eq p2 by simp
          show "mem_of s' 0 = 0 \<or> mem_of s' 0 = 1" using pc0b pc1b restpc mem01 lock excl hreg zreg oreg cnt r3 r4 s'_eq by simp
          show "mem_of s' 0 = 1 \<longleftrightarrow> spin_holder s' 0 \<or> spin_holder s' 1"
          proof (cases "p = 0")
            case True
            have h0': "spin_holder s' 0" using s'_eq True by (simp add: spin_holder_def)
            have h1': "spin_holder s' 1 = spin_holder s 1"
              using s'_eq True by (simp add: spin_holder_def)
            have "mem_of s 0 = 1" using lock holder True by simp
            then show ?thesis using s'_eq h0' h1' by simp
          next
            case False
            have p1: "p = 1" using p2 False by simp
            have h1': "spin_holder s' 1" using s'_eq p1 by (simp add: spin_holder_def)
            have h0': "spin_holder s' 0 = spin_holder s 0"
              using s'_eq p1 by (simp add: spin_holder_def)
            have "mem_of s 0 = 1" using lock holder p1 by simp
            then show ?thesis using s'_eq h0' h1' by simp
          qed
          show "\<not> (spin_holder s' 0 \<and> spin_holder s' 1)"
          proof (cases "p = 0")
            case True
            have "\<not> spin_holder s 1" using excl holder True by simp
            then have "\<not> spin_holder s' 1" using s'_eq True by (simp add: spin_holder_def)
            then show ?thesis by simp
          next
            case False
            have p1: "p = 1" using p2 False by simp
            have "\<not> spin_holder s 0" using excl holder p1 by simp
            then have "\<not> spin_holder s' 0" using s'_eq p1 by (simp add: spin_holder_def)
            then show ?thesis by simp
          qed
          show "\<forall>q<2. spin_holder s' q \<longrightarrow> reg_of s' q 0 = 1"
            using pc0b pc1b restpc mem01 lock excl hreg zreg oreg cnt r3 r4 s'_eq p2 reg1 by (cases "p = 0") (simp_all add: spin_holder_def)
          show "\<forall>q<2. pc_of s' q = 0 \<longrightarrow> reg_of s' q 0 = 0"
            using pc0b pc1b restpc mem01 lock excl hreg zreg oreg cnt r3 r4 s'_eq p2 by (cases "p = 0") simp_all
          show "\<forall>q<2. pc_of s' q = 1 \<longrightarrow> reg_of s' q 0 = 0 \<or> reg_of s' q 0 = 1"
            using pc0b pc1b restpc mem01 lock excl hreg zreg oreg cnt r3 r4 s'_eq p2 by (cases "p = 0") simp_all
          show "mem_of s' 1 =
              (if spin_counted s' 0 then 1 else 0) + (if spin_counted s' 1 then 1 else 0)"
          proof (cases "p = 0")
            case True
            have "\<not> spin_counted s 0" using pc1 True by (simp add: spin_counted_def)
            moreover have "\<not> spin_counted s' 0" using s'_eq True by (simp add: spin_counted_def)
            moreover have "spin_counted s' 1 = spin_counted s 1" using s'_eq True by (simp add: spin_counted_def)
            ultimately show ?thesis using cnt s'_eq by simp
          next
            case False
            have p1: "p = 1" using p2 False by simp
            have "\<not> spin_counted s 1" using pc1 p1 by (simp add: spin_counted_def)
            moreover have "\<not> spin_counted s' 1" using s'_eq p1 by (simp add: spin_counted_def)
            moreover have "spin_counted s' 0 = spin_counted s 0" using s'_eq p1 by (simp add: spin_counted_def)
            ultimately show ?thesis using cnt s'_eq by simp
          qed
          show "\<forall>q<2. pc_of s' q = 3 \<longrightarrow> reg_of s' q 1 = mem_of s' 1"
          proof (intro allI impI)
            fix q assume q2: "q < 2" and pc3: "pc_of s' q = 3"
            have qp: "q \<noteq> p"
            proof
              assume "q = p"
              then have "pc_of s' p = 3" using pc3 by simp
              moreover have "pc_of s' p = 2" using s'_eq by simp
              ultimately show False by simp
            qed
            have "pc_of s q = 3" using pc3 s'_eq qp by simp
            moreover have "reg_of s' q 1 = reg_of s q 1" using s'_eq qp by simp
            moreover have "mem_of s' 1 = mem_of s 1" using s'_eq by simp
            ultimately show "reg_of s' q 1 = mem_of s' 1" using r3 q2 by simp
          qed
          show "\<forall>q<2. pc_of s' q = 4 \<longrightarrow> reg_of s' q 1 + 1 = mem_of s' 1"
          proof (intro allI impI)
            fix q assume q2: "q < 2" and pc4: "pc_of s' q = 4"
            have qp: "q \<noteq> p"
            proof
              assume "q = p"
              then have "pc_of s' p = 4" using pc4 by simp
              moreover have "pc_of s' p = 2" using s'_eq by simp
              ultimately show False by simp
            qed
            have "pc_of s q = 4" using pc4 s'_eq qp by simp
            moreover have "reg_of s' q 1 = reg_of s q 1" using s'_eq qp by simp
            moreover have "mem_of s' 1 = mem_of s 1" using s'_eq by simp
            ultimately show "reg_of s' q 1 + 1 = mem_of s' 1" using r4 q2 by simp
          qed
        qed
      qed
    next
      case (Suc pc1)
      have pc_eq1: "pc = Suc pc1" using Suc by simp
      then show ?thesis
      proof (cases pc1)
        case 0
        have pc2: "pc_of s p = 2" using pc_eq pc_eq1 0 by simp
        have a: "a = Read 1 1" using a_eq pc2 by (simp add: spinlock_body_def)
        have s'_eq: "s' =
            s \<lparr> pc_of := (pc_of s)(p := 3),
                reg_of := (reg_of s)(p := (reg_of s p)(1 := mem_of s 1)) \<rparr>"
          using s' a pc2 by simp
        have holder: "spin_holder s p" using pc2 by (simp add: spin_holder_def)
        have reg0: "reg_of s p 0 = 1" using hreg p2 holder by simp
        show ?thesis
        proof (rule spin_invI)
          show "pc_of s' 0 \<le> 5" using pc0b pc1b restpc mem01 lock excl hreg zreg oreg cnt r3 r4 s'_eq p2 by (cases "p = 0") simp_all
          show "pc_of s' 1 \<le> 5" using pc0b pc1b restpc mem01 lock excl hreg zreg oreg cnt r3 r4 s'_eq p2 by (cases "p = 0") simp_all
          show "\<forall>q. 2 \<le> q \<longrightarrow> pc_of s' q = 0" using pc0b pc1b restpc mem01 lock excl hreg zreg oreg cnt r3 r4 s'_eq p2 by simp
          show "mem_of s' 0 = 0 \<or> mem_of s' 0 = 1" using pc0b pc1b restpc mem01 lock excl hreg zreg oreg cnt r3 r4 s'_eq by simp
          show "mem_of s' 0 = 1 \<longleftrightarrow> spin_holder s' 0 \<or> spin_holder s' 1"
          proof (cases "p = 0")
            case True
            have h0': "spin_holder s' 0" using s'_eq True reg0 by (simp add: spin_holder_def)
            have h1': "spin_holder s' 1 = spin_holder s 1"
              using s'_eq True by (simp add: spin_holder_def)
            have "mem_of s 0 = 1" using lock holder True by simp
            then show ?thesis using s'_eq h0' h1' by simp
          next
            case False
            have p1: "p = 1" using p2 False by simp
            have h1': "spin_holder s' 1" using s'_eq p1 reg0 by (simp add: spin_holder_def)
            have h0': "spin_holder s' 0 = spin_holder s 0"
              using s'_eq p1 by (simp add: spin_holder_def)
            have "mem_of s 0 = 1" using lock holder p1 by simp
            then show ?thesis using s'_eq h0' h1' by simp
          qed
          show "\<not> (spin_holder s' 0 \<and> spin_holder s' 1)"
          proof (cases "p = 0")
            case True
            have "\<not> spin_holder s 1" using excl holder True by simp
            then have "\<not> spin_holder s' 1" using s'_eq True by (simp add: spin_holder_def)
            then show ?thesis by simp
          next
            case False
            have p1: "p = 1" using p2 False by simp
            have "\<not> spin_holder s 0" using excl holder p1 by simp
            then have "\<not> spin_holder s' 0" using s'_eq p1 by (simp add: spin_holder_def)
            then show ?thesis by simp
          qed
          show "\<forall>q<2. spin_holder s' q \<longrightarrow> reg_of s' q 0 = 1"
            using pc0b pc1b restpc mem01 lock excl hreg zreg oreg cnt r3 r4 s'_eq p2 reg0 by (cases "p = 0") (simp_all add: spin_holder_def)
          show "\<forall>q<2. pc_of s' q = 0 \<longrightarrow> reg_of s' q 0 = 0"
            using pc0b pc1b restpc mem01 lock excl hreg zreg oreg cnt r3 r4 s'_eq p2 by (cases "p = 0") simp_all
          show "\<forall>q<2. pc_of s' q = 1 \<longrightarrow> reg_of s' q 0 = 0 \<or> reg_of s' q 0 = 1"
            using pc0b pc1b restpc mem01 lock excl hreg zreg oreg cnt r3 r4 s'_eq p2 by (cases "p = 0") simp_all
          show "mem_of s' 1 =
              (if spin_counted s' 0 then 1 else 0) + (if spin_counted s' 1 then 1 else 0)"
          proof (cases "p = 0")
            case True
            have "\<not> spin_counted s 0" using pc2 True by (simp add: spin_counted_def)
            moreover have "\<not> spin_counted s' 0" using s'_eq True by (simp add: spin_counted_def)
            moreover have "spin_counted s' 1 = spin_counted s 1" using s'_eq True by (simp add: spin_counted_def)
            ultimately show ?thesis using cnt s'_eq by simp
          next
            case False
            have p1: "p = 1" using p2 False by simp
            have "\<not> spin_counted s 1" using pc2 p1 by (simp add: spin_counted_def)
            moreover have "\<not> spin_counted s' 1" using s'_eq p1 by (simp add: spin_counted_def)
            moreover have "spin_counted s' 0 = spin_counted s 0" using s'_eq p1 by (simp add: spin_counted_def)
            ultimately show ?thesis using cnt s'_eq by simp
          qed
          show "\<forall>q<2. pc_of s' q = 3 \<longrightarrow> reg_of s' q 1 = mem_of s' 1"
          proof (intro allI impI)
            fix q assume q2: "q < 2" and pc3q: "pc_of s' q = 3"
            show "reg_of s' q 1 = mem_of s' 1"
            proof (cases "q = p")
              case True
              then show ?thesis using s'_eq by simp
            next
              case False
              have "pc_of s q = 3" using pc3q s'_eq False by simp
              moreover have "reg_of s' q 1 = reg_of s q 1" using s'_eq False by simp
              moreover have "mem_of s' 1 = mem_of s 1" using s'_eq by simp
              ultimately show ?thesis using r3 q2 by simp
            qed
          qed
          show "\<forall>q<2. pc_of s' q = 4 \<longrightarrow> reg_of s' q 1 + 1 = mem_of s' 1"
          proof (intro allI impI)
            fix q assume q2: "q < 2" and pc4: "pc_of s' q = 4"
            have qp: "q \<noteq> p"
            proof
              assume "q = p"
              then have "pc_of s' p = 4" using pc4 by simp
              moreover have "pc_of s' p = 3" using s'_eq by simp
              ultimately show False by simp
            qed
            have "pc_of s q = 4" using pc4 s'_eq qp by simp
            moreover have "reg_of s' q 1 = reg_of s q 1" using s'_eq qp by simp
            moreover have "mem_of s' 1 = mem_of s 1" using s'_eq by simp
            ultimately show "reg_of s' q 1 + 1 = mem_of s' 1" using r4 q2 by simp
          qed
        qed
      next
        case (Suc pc2)
        have pc_eq2: "pc1 = Suc pc2" using Suc by simp
        then show ?thesis
        proof (cases pc2)
          case 0
          have pc3: "pc_of s p = 3" using pc_eq pc_eq1 pc_eq2 0 by simp
          have a: "a = WriteRegAdd 1 1 1" using a_eq pc3 by (simp add: spinlock_body_def)
          have reg: "reg_of s p 1 = mem_of s 1" using r3 p2 pc3 by simp
          have s'_eq: "s' =
              s \<lparr> pc_of := (pc_of s)(p := 4),
                  mem_of := (mem_of s)(1 := reg_of s p 1 + 1) \<rparr>"
            using s' a pc3 by simp
          have holder: "spin_holder s p" using pc3 by (simp add: spin_holder_def)
          have reg0: "reg_of s p 0 = 1" using hreg p2 holder by simp
          have not_counted: "\<not> spin_counted s p" using pc3 by (simp add: spin_counted_def)
          show ?thesis
          proof (rule spin_invI)
            show "pc_of s' 0 \<le> 5" using pc0b pc1b restpc mem01 lock excl hreg zreg oreg cnt r3 r4 s'_eq p2 by (cases "p = 0") simp_all
            show "pc_of s' 1 \<le> 5" using pc0b pc1b restpc mem01 lock excl hreg zreg oreg cnt r3 r4 s'_eq p2 by (cases "p = 0") simp_all
            show "\<forall>q. 2 \<le> q \<longrightarrow> pc_of s' q = 0" using pc0b pc1b restpc mem01 lock excl hreg zreg oreg cnt r3 r4 s'_eq p2 by simp
            show "mem_of s' 0 = 0 \<or> mem_of s' 0 = 1" using pc0b pc1b restpc mem01 lock excl hreg zreg oreg cnt r3 r4 s'_eq by simp
            show "mem_of s' 0 = 1 \<longleftrightarrow> spin_holder s' 0 \<or> spin_holder s' 1"
            proof (cases "p = 0")
              case True
              have h0': "spin_holder s' 0" using s'_eq True by (simp add: spin_holder_def)
              have h1': "spin_holder s' 1 = spin_holder s 1"
                using s'_eq True by (simp add: spin_holder_def)
              have "mem_of s 0 = 1" using lock holder True by simp
              then show ?thesis using s'_eq h0' h1' by simp
            next
              case False
              have p1: "p = 1" using p2 False by simp
              have h1': "spin_holder s' 1" using s'_eq p1 by (simp add: spin_holder_def)
              have h0': "spin_holder s' 0 = spin_holder s 0"
                using s'_eq p1 by (simp add: spin_holder_def)
              have "mem_of s 0 = 1" using lock holder p1 by simp
              then show ?thesis using s'_eq h0' h1' by simp
            qed
            show "\<not> (spin_holder s' 0 \<and> spin_holder s' 1)"
            proof (cases "p = 0")
              case True
              have "\<not> spin_holder s 1" using excl holder True by simp
              then have "\<not> spin_holder s' 1" using s'_eq True by (simp add: spin_holder_def)
              then show ?thesis by simp
            next
              case False
              have p1: "p = 1" using p2 False by simp
              have "\<not> spin_holder s 0" using excl holder p1 by simp
              then have "\<not> spin_holder s' 0" using s'_eq p1 by (simp add: spin_holder_def)
              then show ?thesis by simp
            qed
            show "\<forall>q<2. spin_holder s' q \<longrightarrow> reg_of s' q 0 = 1"
              using pc0b pc1b restpc mem01 lock excl hreg zreg oreg cnt r3 r4 s'_eq p2 reg0 by (cases "p = 0") (simp_all add: spin_holder_def)
            show "\<forall>q<2. pc_of s' q = 0 \<longrightarrow> reg_of s' q 0 = 0"
              using pc0b pc1b restpc mem01 lock excl hreg zreg oreg cnt r3 r4 s'_eq p2 by (cases "p = 0") simp_all
            show "\<forall>q<2. pc_of s' q = 1 \<longrightarrow> reg_of s' q 0 = 0 \<or> reg_of s' q 0 = 1"
              using pc0b pc1b restpc mem01 lock excl hreg zreg oreg cnt r3 r4 s'_eq p2 by (cases "p = 0") simp_all
            show "mem_of s' 1 =
                (if spin_counted s' 0 then 1 else 0) + (if spin_counted s' 1 then 1 else 0)"
            proof (cases "p = 0")
              case True
              have "\<not> spin_counted s 0" using not_counted True by simp
              moreover have "spin_counted s' 0" using s'_eq True by (simp add: spin_counted_def)
              moreover have "spin_counted s' 1 = spin_counted s 1"
                using s'_eq True by (simp add: spin_counted_def)
              moreover have "mem_of s' 1 = mem_of s 1 + 1" using s'_eq reg by simp
              ultimately show ?thesis using cnt by simp
            next
              case False
              have p1: "p = 1" using p2 False by simp
              have "\<not> spin_counted s 1" using not_counted p1 by simp
              moreover have "spin_counted s' 1" using s'_eq p1 by (simp add: spin_counted_def)
              moreover have "spin_counted s' 0 = spin_counted s 0"
                using s'_eq p1 by (simp add: spin_counted_def)
              moreover have "mem_of s' 1 = mem_of s 1 + 1" using s'_eq reg by simp
              ultimately show ?thesis using cnt by simp
            qed
            show "\<forall>q<2. pc_of s' q = 3 \<longrightarrow> reg_of s' q 1 = mem_of s' 1"
            proof (intro allI impI)
              fix q assume q2: "q < 2" and pc3q: "pc_of s' q = 3"
              have qp: "q \<noteq> p"
              proof
                assume "q = p"
                then have "pc_of s' p = 3" using pc3q by simp
                moreover have "pc_of s' p = 4" using s'_eq by simp
                ultimately show False by simp
              qed
              have "pc_of s q = 3" using pc3q s'_eq qp by simp
              moreover have "reg_of s' q 1 = reg_of s q 1" using s'_eq qp by simp
              moreover have False
              proof -
                have "spin_holder s q" using \<open>pc_of s q = 3\<close> by (simp add: spin_holder_def)
                then show False
                proof (cases "p = 0")
                  case True
                  have "q = 1" using q2 qp True by simp
                  then show False using excl holder True \<open>spin_holder s q\<close> by simp
                next
                  case False
                  have p1: "p = 1" using p2 False by simp
                  have "q = 0" using q2 qp p1 by simp
                  then show False using excl holder p1 \<open>spin_holder s q\<close> by simp
                qed
              qed
              ultimately show "reg_of s' q 1 = mem_of s' 1" by simp
            qed
            show "\<forall>q<2. pc_of s' q = 4 \<longrightarrow> reg_of s' q 1 + 1 = mem_of s' 1"
            proof (intro allI impI)
              fix q assume q2: "q < 2" and pc4q: "pc_of s' q = 4"
              show "reg_of s' q 1 + 1 = mem_of s' 1"
              proof (cases "q = p")
                case True
                have "reg_of s' q 1 = reg_of s p 1" using s'_eq True by simp
                moreover have "mem_of s' 1 = reg_of s p 1 + 1" using s'_eq by simp
                ultimately show ?thesis by simp
              next
                case False
                have "pc_of s q = 4" using pc4q s'_eq False by simp
                then have "spin_holder s q" by (simp add: spin_holder_def)
                then have False
                proof (cases "p = 0")
                  case True
                  have "q = 1" using q2 False True by simp
                  then show ?thesis using excl holder True \<open>spin_holder s q\<close> by simp
                next
                  case False
                  have p1: "p = 1" using p2 False by simp
                  have "q = 0" using q2 \<open>q \<noteq> p\<close> p1 by simp
                  then show ?thesis using excl holder p1 \<open>spin_holder s q\<close> by simp
                qed
                then show ?thesis by simp
              qed
            qed
          qed
        next
          case (Suc pc3)
          have pc4: "pc_of s p = 4"
            using pc_eq pc_eq1 pc_eq2 Suc pc_lt by simp
          have a: "a = WriteConst 0 0" using a_eq pc4 by (simp add: spinlock_body_def)
          have s'_eq: "s' =
              s \<lparr> pc_of := (pc_of s)(p := 5),
                  mem_of := (mem_of s)(0 := 0) \<rparr>"
            using s' a pc4 by simp
          have holder: "spin_holder s p" using pc4 by (simp add: spin_holder_def)
          have counted: "spin_counted s p" using pc4 by (simp add: spin_counted_def)
          have other_free: "p = 0 \<Longrightarrow> \<not> spin_holder s 1"
            using excl holder by simp
          have other_free1: "p = 1 \<Longrightarrow> \<not> spin_holder s 0"
            using excl holder by simp
          show ?thesis
          proof (rule spin_invI)
            show "pc_of s' 0 \<le> 5" using pc0b pc1b restpc mem01 lock excl hreg zreg oreg cnt r3 r4 s'_eq p2 by (cases "p = 0") simp_all
            show "pc_of s' 1 \<le> 5" using pc0b pc1b restpc mem01 lock excl hreg zreg oreg cnt r3 r4 s'_eq p2 by (cases "p = 0") simp_all
            show "\<forall>q. 2 \<le> q \<longrightarrow> pc_of s' q = 0" using pc0b pc1b restpc mem01 lock excl hreg zreg oreg cnt r3 r4 s'_eq p2 by simp
            show "mem_of s' 0 = 0 \<or> mem_of s' 0 = 1" using s'_eq by simp
            show "mem_of s' 0 = 1 \<longleftrightarrow> spin_holder s' 0 \<or> spin_holder s' 1"
            proof (cases "p = 0")
              case True
              have "\<not> spin_holder s 1" by (rule other_free[OF True])
              then show ?thesis using s'_eq True by (simp add: spin_holder_def)
            next
              case False
              have p1: "p = 1" using p2 False by simp
              have "\<not> spin_holder s 0" by (rule other_free1[OF p1])
              then show ?thesis using s'_eq p1 by (simp add: spin_holder_def)
            qed
            show "\<not> (spin_holder s' 0 \<and> spin_holder s' 1)"
              using s'_eq p2 by (cases "p = 0") (simp_all add: spin_holder_def)
            show "\<forall>q<2. spin_holder s' q \<longrightarrow> reg_of s' q 0 = 1"
              using pc0b pc1b restpc mem01 lock excl hreg zreg oreg cnt r3 r4 s'_eq p2 by (cases "p = 0") (simp_all add: spin_holder_def)
            show "\<forall>q<2. pc_of s' q = 0 \<longrightarrow> reg_of s' q 0 = 0"
              using pc0b pc1b restpc mem01 lock excl hreg zreg oreg cnt r3 r4 s'_eq p2 by (cases "p = 0") simp_all
            show "\<forall>q<2. pc_of s' q = 1 \<longrightarrow> reg_of s' q 0 = 0 \<or> reg_of s' q 0 = 1"
              using pc0b pc1b restpc mem01 lock excl hreg zreg oreg cnt r3 r4 s'_eq p2 by (cases "p = 0") simp_all
            show "mem_of s' 1 =
                (if spin_counted s' 0 then 1 else 0) + (if spin_counted s' 1 then 1 else 0)"
            proof (cases "p = 0")
              case True
              have "spin_counted s 0" using counted True by simp
              moreover have "spin_counted s' 0" using s'_eq True by (simp add: spin_counted_def)
              moreover have "spin_counted s' 1 = spin_counted s 1" using s'_eq True by (simp add: spin_counted_def)
              ultimately show ?thesis using cnt s'_eq by simp
            next
              case False
              have p1: "p = 1" using p2 False by simp
              have "spin_counted s 1" using counted p1 by simp
              moreover have "spin_counted s' 1" using s'_eq p1 by (simp add: spin_counted_def)
              moreover have "spin_counted s' 0 = spin_counted s 0" using s'_eq p1 by (simp add: spin_counted_def)
              ultimately show ?thesis using cnt s'_eq by simp
            qed
            show "\<forall>q<2. pc_of s' q = 3 \<longrightarrow> reg_of s' q 1 = mem_of s' 1"
            proof (intro allI impI)
              fix q assume q2: "q < 2" and pc3q: "pc_of s' q = 3"
              have qp: "q \<noteq> p"
              proof
                assume "q = p"
                then have "pc_of s' p = 3" using pc3q by simp
                moreover have "pc_of s' p = 5" using s'_eq by simp
                ultimately show False by simp
              qed
              have "pc_of s q = 3" using pc3q s'_eq qp by simp
              moreover have "reg_of s' q 1 = reg_of s q 1" using s'_eq qp by simp
              moreover have "mem_of s' 1 = mem_of s 1" using s'_eq by simp
              ultimately show "reg_of s' q 1 = mem_of s' 1" using r3 q2 by simp
            qed
            show "\<forall>q<2. pc_of s' q = 4 \<longrightarrow> reg_of s' q 1 + 1 = mem_of s' 1"
            proof (intro allI impI)
              fix q assume q2: "q < 2" and pc4q: "pc_of s' q = 4"
              have qp: "q \<noteq> p"
              proof
                assume "q = p"
                then have "pc_of s' p = 4" using pc4q by simp
                moreover have "pc_of s' p = 5" using s'_eq by simp
                ultimately show False by simp
              qed
              have "pc_of s q = 4" using pc4q s'_eq qp by simp
              moreover have "reg_of s' q 1 = reg_of s q 1" using s'_eq qp by simp
              moreover have "mem_of s' 1 = mem_of s 1" using s'_eq by simp
              ultimately show "reg_of s' q 1 + 1 = mem_of s' 1" using r4 q2 by simp
            qed
          qed
        qed
      qed
    qed
  qed
qed

text \<open>
  Любой определённый прогон двухпоточного спинлока сохраняет \<open>spin_inv\<close>.
  Индукция по последовательности шагов опирается на сохранение одним шагом.
\<close>
lemma spin_inv_run:
  assumes "run prog_spinlock s w = Some s'" and "spin_inv s"
  shows "spin_inv s'"
  using assms
proof (induct w arbitrary: s)
  case Nil
  then show ?case by simp
next
  case (Cons p ps)
  obtain s1 where step: "step prog_spinlock p s = Some s1"
    and rest: "run prog_spinlock s1 ps = Some s'"
    using Cons.prems by (auto split: option.splits)
  have "spin_inv s1" by (rule spin_inv_step[OF Cons.prems(2) step])
  then show ?case by (rule Cons.hyps[OF rest])
qed

text \<open>
  В любом завершённом прогоне двухпоточного спинлока счётчик равен двум.
  Завершённость означает, что оба процесса стоят в конце тела, поэтому оба
  уже увеличили счётчик, а инвариант связывает счётчик с числом таких
  процессов. Утверждение верно для произвольного чередования, не только для
  построенных примеров.
\<close>
theorem spinlock_finished_counter:
  assumes run: "run prog_spinlock initial_state w = Some s"
    and fin: "finished prog_spinlock s"
  shows "mem_of s 1 = 2"
proof -
  have inv: "spin_inv s" by (rule spin_inv_run[OF run spin_inv_initial])
  have pc0: "pc_of s 0 = 5" and pc1: "pc_of s 1 = 5"
    using fin by (auto simp: finished_def prog_spinlock_def spinlock_body_def)
  have "spin_counted s 0" and "spin_counted s 1"
    using pc0 pc1 by (simp_all add: spin_counted_def)
  then show ?thesis using inv by (simp add: spin_inv_def)
qed

section \<open>Спинлок из \<open>n\<close> потоков: инвариант и счётчик\<close>

text \<open>
  \<open>prog_spinlock_n n\<close> — программа из \<open>n\<close> процессов с тем же телом спинлока.
  Двухпоточная программа получается при \<open>n = 2\<close>. Обобщение нужно, чтобы
  утверждения о счётчике и длине прогонов не зависели от числа потоков.
\<close>
definition prog_spinlock_n :: "nat \<Rightarrow> program" where
  "prog_spinlock_n n =
     \<lparr> n_procs = n,
       n_vars = 2,
       n_regs = 2,
       n_mutexes = 0,
       code = (\<lambda>p. if p < n then spinlock_body else []) \<rparr>"

text \<open>
  Двухпоточный спинлок совпадает с \<open>prog_spinlock_n 2\<close>. Равенство позволяет
  переносить общие теоремы на исходный пример.
\<close>
lemma prog_spinlock_n_eq: "prog_spinlock = prog_spinlock_n 2"
  by (simp add: prog_spinlock_def prog_spinlock_n_def)

text \<open>
  При положительном \<open>n\<close> программа \<open>prog_spinlock_n n\<close> корректна. Условие
  \<open>0 < n\<close> нужно, потому что \<open>program_wf\<close> требует хотя бы один процесс.
\<close>
lemma prog_spinlock_n_wf:
  assumes "0 < n"
  shows "program_wf (prog_spinlock_n n)"
  using assms
  unfolding program_wf_def prog_spinlock_n_def spinlock_body_def op_wf_def
  by auto

text \<open>
  \<open>spin_counted_set n s\<close> — множество процессов с номерами меньше \<open>n\<close>, которые
  уже увеличили счётчик. Мощность этого множества в инварианте равна значению
  счётчика.
\<close>
definition spin_counted_set :: "nat \<Rightarrow> state \<Rightarrow> pid set" where
  "spin_counted_set n s = {p. p < n \<and> spin_counted s p}"

text \<open>
  Множество \<open>spin_counted_set n s\<close> конечно, потому что содержится в
  \<open>{..<n}\<close>. Конечность нужна, чтобы говорить о мощности и о её увеличении
  на единицу после шага записи счётчика.
\<close>
lemma spin_counted_set_finite: "finite (spin_counted_set n s)"
  by (rule finite_subset[where B = "{..<n}"]) (auto simp: spin_counted_set_def)

text \<open>
  \<open>spin_inv_n n\<close> обобщает двухпоточный инвариант. Счётчики команд процессов
  программы не выходят за длину тела. Замок занят тогда и только тогда, когда
  есть владелец, и владелец не больше одного. Счётчик равен числу процессов,
  которые уже выполнили увеличение. Регистры владельца согласованы с замком
  и счётчиком так же, как в двухпоточном случае.
\<close>
definition spin_inv_n :: "nat \<Rightarrow> state \<Rightarrow> bool" where
  "spin_inv_n n s \<longleftrightarrow>
     (\<forall>p < n. pc_of s p \<le> 5) \<and>
     (\<forall>p. n \<le> p \<longrightarrow> pc_of s p = 0) \<and>
     (mem_of s 0 = 0 \<or> mem_of s 0 = 1) \<and>
     (mem_of s 0 = 1 \<longleftrightarrow> (\<exists>p < n. spin_holder s p)) \<and>
     (\<forall>p < n. \<forall>q < n. spin_holder s p \<and> spin_holder s q \<longrightarrow> p = q) \<and>
     (\<forall>p < n. spin_holder s p \<longrightarrow> reg_of s p 0 = 1) \<and>
     (\<forall>p < n. pc_of s p = 0 \<longrightarrow> reg_of s p 0 = 0) \<and>
     (\<forall>p < n. pc_of s p = 1 \<longrightarrow> reg_of s p 0 = 0 \<or> reg_of s p 0 = 1) \<and>
     mem_of s 1 = int (card (spin_counted_set n s)) \<and>
     (\<forall>p < n. pc_of s p = 3 \<longrightarrow> reg_of s p 1 = mem_of s 1) \<and>
     (\<forall>p < n. pc_of s p = 4 \<longrightarrow> reg_of s p 1 + 1 = mem_of s 1)"

text \<open>
  Начальное состояние удовлетворяет \<open>spin_inv_n n\<close> при любом \<open>n\<close>: никто ещё
  не владеет замком и никто не увеличил счётчик.
\<close>
lemma spin_inv_n_initial: "spin_inv_n n initial_state"
  by (simp add: spin_inv_n_def spin_holder_def spin_counted_def
        spin_counted_set_def initial_state_def)

text \<open>
  Правило введения \<open>spin_inv_n\<close>: из всех пунктов инварианта следует сам
  инвариант. Им пользуются ветви доказательства сохранения шага.
\<close>
lemma spin_inv_nI:
  assumes "\<forall>p < n. pc_of s p \<le> 5"
    and "\<forall>p. n \<le> p \<longrightarrow> pc_of s p = 0"
    and "mem_of s 0 = 0 \<or> mem_of s 0 = 1"
    and "mem_of s 0 = 1 \<longleftrightarrow> (\<exists>p < n. spin_holder s p)"
    and "\<forall>p < n. \<forall>q < n. spin_holder s p \<and> spin_holder s q \<longrightarrow> p = q"
    and "\<forall>p < n. spin_holder s p \<longrightarrow> reg_of s p 0 = 1"
    and "\<forall>p < n. pc_of s p = 0 \<longrightarrow> reg_of s p 0 = 0"
    and "\<forall>p < n. pc_of s p = 1 \<longrightarrow> reg_of s p 0 = 0 \<or> reg_of s p 0 = 1"
    and "mem_of s 1 = int (card (spin_counted_set n s))"
    and "\<forall>p < n. pc_of s p = 3 \<longrightarrow> reg_of s p 1 = mem_of s 1"
    and "\<forall>p < n. pc_of s p = 4 \<longrightarrow> reg_of s p 1 + 1 = mem_of s 1"
  shows "spin_inv_n n s"
  using assms by (simp add: spin_inv_n_def)

text \<open>
  Определённый шаг \<open>prog_spinlock_n n\<close> может сделать только процесс с номером
  меньше \<open>n\<close>. Лемма отсекает процессы вне программы.
\<close>
lemma spinlock_n_step_pid:
  assumes "step (prog_spinlock_n n) p s = Some s'"
  shows "p < n"
  using assms by (auto simp: step_some_iff next_op_some_iff prog_spinlock_n_def)

text \<open>
  Пока процесс \<open>prog_spinlock_n n\<close> не закончил тело, следующая операция —
  соответствующий элемент \<open>spinlock_body\<close>.
\<close>
lemma spinlock_n_next_body:
  assumes "p < n" and "pc_of s p < 5"
  shows "next_op (prog_spinlock_n n) p s = Some (spinlock_body ! pc_of s p)"
  using assms by (simp add: next_op_def prog_spinlock_n_def spinlock_body_def)

text \<open>
  Следующие четыре леммы — технические следствия определения \<open>spin_holder\<close>.
  Они нужны при разборе шагов увеличения счётчика и освобождения замка, где
  владение читается прямо из счётчика команд.
\<close>

text \<open>
  Процесс на позиции 3 тела уже владеет замком.
\<close>
lemma spin_holder_of_pc3: "pc_of s p = 3 \<Longrightarrow> spin_holder s p"
  by (simp add: spin_holder_def)

text \<open>
  Процесс на позиции 4 тела уже владеет замком.
\<close>
lemma spin_holder_of_pc4: "pc_of s p = 4 \<Longrightarrow> spin_holder s p"
  by (simp add: spin_holder_def)

text \<open>
  Процесс на позиции 0 ещё не владеет замком: он только собирается выполнить CAS.
\<close>
lemma spin_not_holder_pc0: "pc_of s p = 0 \<Longrightarrow> \<not> spin_holder s p"
  by (simp add: spin_holder_def)

text \<open>
  Процесс на позиции 5 уже освободил замок и больше не является владельцем.
\<close>
lemma spin_not_holder_pc5: "pc_of s p = 5 \<Longrightarrow> \<not> spin_holder s p"
  by (simp add: spin_holder_def)

text \<open>
  Если шаг процесса \<open>p\<close> не меняет счётчики команд остальных процессов, то
  множество уже посчитавших процессов вне \<open>p\<close> сохраняется. Лемма отделяет
  изменение счётчика текущим процессом от вклада остальных.
\<close>
lemma spin_counted_set_other:
  assumes pc: "\<forall>q. q \<noteq> p \<longrightarrow> pc_of s' q = pc_of s q"
  shows "spin_counted_set n s' - {p} = spin_counted_set n s - {p}"
  using pc by (auto simp: spin_counted_set_def spin_counted_def)

text \<open>
  Один шаг \<open>prog_spinlock_n n\<close> сохраняет \<open>spin_inv_n n\<close>. Разбор тот же, что
  у двухпоточного инварианта, но владение и счётчик формулируются через
  существование единственного владельца и мощность \<open>spin_counted_set\<close>.
\<close>
lemma spin_inv_n_step:
  assumes inv: "spin_inv_n n s" and step: "step (prog_spinlock_n n) p s = Some s'"
  shows "spin_inv_n n s'"
proof -
  have pn: "p < n" by (rule spinlock_n_step_pid[OF step])
  obtain a where np: "next_op (prog_spinlock_n n) p s = Some a"
    and s': "s' = exec_op p a s"
    using step by (auto simp: step_some_iff)
  have pc_lt: "pc_of s p < 5"
    using np pn inv by (simp add: next_op_some_iff prog_spinlock_n_def spinlock_body_def spin_inv_n_def)
  have a_eq: "a = spinlock_body ! pc_of s p"
    using np spinlock_n_next_body[OF pn pc_lt] by simp
  have pcb: "\<forall>q < n. pc_of s q \<le> 5" using inv unfolding spin_inv_n_def by blast
  have restpc: "\<forall>q. n \<le> q \<longrightarrow> pc_of s q = 0" using inv unfolding spin_inv_n_def by blast
  have mem01: "mem_of s 0 = 0 \<or> mem_of s 0 = 1" using inv unfolding spin_inv_n_def by blast
  have lock: "mem_of s 0 = 1 \<longleftrightarrow> (\<exists>q < n. spin_holder s q)"
    using inv unfolding spin_inv_n_def by blast
  have excl: "\<forall>q < n. \<forall>r < n. spin_holder s q \<and> spin_holder s r \<longrightarrow> q = r"
    using inv unfolding spin_inv_n_def by blast
  have hreg: "\<forall>q < n. spin_holder s q \<longrightarrow> reg_of s q 0 = 1"
    using inv unfolding spin_inv_n_def by blast
  have zreg: "\<forall>q < n. pc_of s q = 0 \<longrightarrow> reg_of s q 0 = 0"
    using inv unfolding spin_inv_n_def by blast
  have oreg: "\<forall>q < n. pc_of s q = 1 \<longrightarrow> reg_of s q 0 = 0 \<or> reg_of s q 0 = 1"
    using inv unfolding spin_inv_n_def by blast
  have cnt: "mem_of s 1 = int (card (spin_counted_set n s))"
    using inv unfolding spin_inv_n_def by blast
  have r3: "\<forall>q < n. pc_of s q = 3 \<longrightarrow> reg_of s q 1 = mem_of s 1"
    using inv unfolding spin_inv_n_def by blast
  have r4: "\<forall>q < n. pc_of s q = 4 \<longrightarrow> reg_of s q 1 + 1 = mem_of s 1"
    using inv unfolding spin_inv_n_def by blast
  have finset: "finite (spin_counted_set n s)" by (rule spin_counted_set_finite)
  show ?thesis
  proof (cases "pc_of s p")
    case 0
    have a: "a = Cas 0 0 1 0" using a_eq 0 by (simp add: spinlock_body_def)
    show ?thesis
    proof (cases "mem_of s 0 = 0")
      case True
      have s'_eq: "s' =
          s \<lparr> pc_of := (pc_of s)(p := 1),
              mem_of := (mem_of s)(0 := 1),
              reg_of := (reg_of s)(p := (reg_of s p)(0 := 1)) \<rparr>"
        using s' a True 0 by simp
      have no_holder: "\<not> (\<exists>q < n. spin_holder s q)" using lock True by simp
      have other_pc: "\<forall>q. q \<noteq> p \<longrightarrow> pc_of s' q = pc_of s q" using s'_eq by simp
      have other_reg: "\<forall>q. q \<noteq> p \<longrightarrow> reg_of s' q = reg_of s q" using s'_eq by simp
      have holder_p: "spin_holder s' p" using s'_eq by (simp add: spin_holder_def)
      have holder_other: "\<forall>q. q \<noteq> p \<longrightarrow> spin_holder s' q = spin_holder s q"
        using s'_eq by (simp add: spin_holder_def)
      have counted_same: "spin_counted_set n s' = spin_counted_set n s"
      proof -
        have "\<not> spin_counted s p" using 0 by (simp add: spin_counted_def)
        moreover have "\<not> spin_counted s' p" using s'_eq by (simp add: spin_counted_def)
        ultimately show ?thesis using other_pc by (auto simp: spin_counted_set_def spin_counted_def)
      qed
      show ?thesis
      proof (rule spin_inv_nI)
        show "\<forall>q < n. pc_of s' q \<le> 5"
        proof (intro allI impI)
          fix q assume qn: "q < n"
          show "pc_of s' q \<le> 5"
          proof (cases "q = p")
            case True then show ?thesis using s'_eq by simp
          next
            case False then show ?thesis using pcb qn other_pc by simp
          qed
        qed
        show "\<forall>q. n \<le> q \<longrightarrow> pc_of s' q = 0"
        proof (intro allI impI)
          fix q assume "n \<le> q"
          then have "q \<noteq> p" using pn by simp
          then show "pc_of s' q = 0" using restpc \<open>n \<le> q\<close> other_pc by simp
        qed
        show "mem_of s' 0 = 0 \<or> mem_of s' 0 = 1" using s'_eq by simp
        show "mem_of s' 0 = 1 \<longleftrightarrow> (\<exists>q < n. spin_holder s' q)"
        proof
          assume "mem_of s' 0 = 1"
          show "\<exists>q < n. spin_holder s' q" using holder_p pn by blast
        next
          assume "\<exists>q < n. spin_holder s' q"
          show "mem_of s' 0 = 1" using s'_eq by simp
        qed
        show "\<forall>q < n. \<forall>r < n. spin_holder s' q \<and> spin_holder s' r \<longrightarrow> q = r"
        proof -
          { fix q r
            assume qn: "q < n" and rn: "r < n"
              and hq: "spin_holder s' q" and hr: "spin_holder s' r"
            have qp: "q = p"
            proof (cases "q = p")
              case True then show ?thesis by simp
            next
              case False
              then have "spin_holder s q" using holder_other hq by simp
              then have False using no_holder qn by blast
              then show ?thesis by simp
            qed
            have rp: "r = p"
            proof (cases "r = p")
              case True then show ?thesis by simp
            next
              case False
              then have "spin_holder s r" using holder_other hr by simp
              then have False using no_holder rn by blast
              then show ?thesis by simp
            qed
            have "q = r" using qp rp by simp
          }
          then show ?thesis by blast
        qed
        show "\<forall>q < n. spin_holder s' q \<longrightarrow> reg_of s' q 0 = 1"
        proof (intro allI impI)
          fix q assume qn: "q < n" and hq: "spin_holder s' q"
          show "reg_of s' q 0 = 1"
          proof (cases "q = p")
            case True then show ?thesis using s'_eq by simp
          next
            case False
            then have "spin_holder s q" using holder_other hq by simp
            then show ?thesis using no_holder qn by blast
          qed
        qed
        show "\<forall>q < n. pc_of s' q = 0 \<longrightarrow> reg_of s' q 0 = 0"
        proof (intro allI impI)
          fix q assume qn: "q < n" and pc0: "pc_of s' q = 0"
          have qp: "q \<noteq> p" using pc0 s'_eq by auto
          then have "pc_of s q = 0" using pc0 other_pc by simp
          moreover have "reg_of s' q 0 = reg_of s q 0" using other_reg qp by simp
          ultimately show "reg_of s' q 0 = 0" using zreg qn by simp
        qed
        show "\<forall>q < n. pc_of s' q = 1 \<longrightarrow> reg_of s' q 0 = 0 \<or> reg_of s' q 0 = 1"
        proof (intro allI impI)
          fix q assume qn: "q < n" and pc1: "pc_of s' q = 1"
          show "reg_of s' q 0 = 0 \<or> reg_of s' q 0 = 1"
          proof (cases "q = p")
            case True then show ?thesis using s'_eq by simp
          next
            case False
            then have "pc_of s q = 1" using pc1 other_pc by simp
            moreover have "reg_of s' q 0 = reg_of s q 0" using other_reg False by simp
            ultimately show ?thesis using oreg qn by simp
          qed
        qed
        show "mem_of s' 1 = int (card (spin_counted_set n s'))"
          using cnt counted_same s'_eq by simp
        show "\<forall>q < n. pc_of s' q = 3 \<longrightarrow> reg_of s' q 1 = mem_of s' 1"
        proof (intro allI impI)
          fix q assume qn: "q < n" and pc3: "pc_of s' q = 3"
          have qp: "q \<noteq> p" using pc3 s'_eq by auto
          then have "pc_of s q = 3" using pc3 other_pc by simp
          moreover have "reg_of s' q 1 = reg_of s q 1" using other_reg qp by simp
          moreover have "mem_of s' 1 = mem_of s 1" using s'_eq by simp
          ultimately show "reg_of s' q 1 = mem_of s' 1" using r3 qn by simp
        qed
        show "\<forall>q < n. pc_of s' q = 4 \<longrightarrow> reg_of s' q 1 + 1 = mem_of s' 1"
        proof (intro allI impI)
          fix q assume qn: "q < n" and pc4: "pc_of s' q = 4"
          have qp: "q \<noteq> p" using pc4 s'_eq by auto
          then have "pc_of s q = 4" using pc4 other_pc by simp
          moreover have "reg_of s' q 1 = reg_of s q 1" using other_reg qp by simp
          moreover have "mem_of s' 1 = mem_of s 1" using s'_eq by simp
          ultimately show "reg_of s' q 1 + 1 = mem_of s' 1" using r4 qn by simp
        qed
      qed
    next
      case False
      have mem1: "mem_of s 0 = 1" using mem01 False by simp
      have s'_eq: "s' =
          s \<lparr> pc_of := (pc_of s)(p := 1),
              reg_of := (reg_of s)(p := (reg_of s p)(0 := 0)) \<rparr>"
        using s' a mem1 0 by simp
      have other_pc: "\<forall>q. q \<noteq> p \<longrightarrow> pc_of s' q = pc_of s q" using s'_eq by simp
      have other_reg: "\<forall>q. q \<noteq> p \<longrightarrow> reg_of s' q = reg_of s q" using s'_eq by simp
      have not_self: "\<not> spin_holder s p" using 0 by (rule spin_not_holder_pc0)
      have holder_p: "\<not> spin_holder s' p" using s'_eq by (simp add: spin_holder_def)
      have holder_other: "\<forall>q. q \<noteq> p \<longrightarrow> spin_holder s' q = spin_holder s q"
        using s'_eq by (simp add: spin_holder_def)
      have counted_same: "spin_counted_set n s' = spin_counted_set n s"
      proof -
        have "\<not> spin_counted s p" using 0 by (simp add: spin_counted_def)
        moreover have "\<not> spin_counted s' p" using s'_eq by (simp add: spin_counted_def)
        ultimately show ?thesis using other_pc by (auto simp: spin_counted_set_def spin_counted_def)
      qed
      have held: "\<exists>q < n. spin_holder s q" using lock mem1 by simp
      show ?thesis
      proof (rule spin_inv_nI)
        show "\<forall>q < n. pc_of s' q \<le> 5"
        proof (intro allI impI)
          fix q assume qn: "q < n"
          show "pc_of s' q \<le> 5"
          proof (cases "q = p")
            case True then show ?thesis using s'_eq by simp
          next
            case False then show ?thesis using pcb qn other_pc by simp
          qed
        qed
        show "\<forall>q. n \<le> q \<longrightarrow> pc_of s' q = 0"
        proof (intro allI impI)
          fix q assume "n \<le> q"
          then have "q \<noteq> p" using pn by simp
          then show "pc_of s' q = 0" using restpc \<open>n \<le> q\<close> other_pc by simp
        qed
        show "mem_of s' 0 = 0 \<or> mem_of s' 0 = 1" using s'_eq mem1 by simp
        show "mem_of s' 0 = 1 \<longleftrightarrow> (\<exists>q < n. spin_holder s' q)"
        proof
          assume "mem_of s' 0 = 1"
          obtain q where qn: "q < n" and hq: "spin_holder s q" using held by blast
          have qp: "q \<noteq> p" using hq not_self by auto
          then have "spin_holder s' q" using holder_other hq by simp
          then show "\<exists>q < n. spin_holder s' q" using qn by blast
        next
          assume "\<exists>q < n. spin_holder s' q"
          then show "mem_of s' 0 = 1" using s'_eq mem1 by simp
        qed
        show "\<forall>q < n. \<forall>r < n. spin_holder s' q \<and> spin_holder s' r \<longrightarrow> q = r"
        proof -
          { fix q r
            assume qn: "q < n" and rn: "r < n"
              and hq: "spin_holder s' q" and hr: "spin_holder s' r"
            have qp: "q \<noteq> p" using hq holder_p by auto
            have rp: "r \<noteq> p" using hr holder_p by auto
            have hq_old: "spin_holder s q" using holder_other qp hq by simp
            have hr_old: "spin_holder s r" using holder_other rp hr by simp
            have "q = r" using excl qn rn hq_old hr_old by blast
          }
          then show ?thesis by blast
        qed
        show "\<forall>q < n. spin_holder s' q \<longrightarrow> reg_of s' q 0 = 1"
        proof (intro allI impI)
          fix q assume qn: "q < n" and hq: "spin_holder s' q"
          have qp: "q \<noteq> p" using hq holder_p by auto
          then have "spin_holder s q" using holder_other hq by simp
          moreover have "reg_of s' q 0 = reg_of s q 0" using other_reg qp by simp
          ultimately show "reg_of s' q 0 = 1" using hreg qn by simp
        qed
        show "\<forall>q < n. pc_of s' q = 0 \<longrightarrow> reg_of s' q 0 = 0"
        proof (intro allI impI)
          fix q assume qn: "q < n" and pc0: "pc_of s' q = 0"
          have qp: "q \<noteq> p" using pc0 s'_eq by auto
          then have "pc_of s q = 0" using pc0 other_pc by simp
          moreover have "reg_of s' q 0 = reg_of s q 0" using other_reg qp by simp
          ultimately show "reg_of s' q 0 = 0" using zreg qn by simp
        qed
        show "\<forall>q < n. pc_of s' q = 1 \<longrightarrow> reg_of s' q 0 = 0 \<or> reg_of s' q 0 = 1"
        proof (intro allI impI)
          fix q assume qn: "q < n" and pc1: "pc_of s' q = 1"
          show "reg_of s' q 0 = 0 \<or> reg_of s' q 0 = 1"
          proof (cases "q = p")
            case True then show ?thesis using s'_eq by simp
          next
            case False
            then have "pc_of s q = 1" using pc1 other_pc by simp
            moreover have "reg_of s' q 0 = reg_of s q 0" using other_reg False by simp
            ultimately show ?thesis using oreg qn by simp
          qed
        qed
        show "mem_of s' 1 = int (card (spin_counted_set n s'))"
          using cnt counted_same s'_eq by simp
        show "\<forall>q < n. pc_of s' q = 3 \<longrightarrow> reg_of s' q 1 = mem_of s' 1"
        proof (intro allI impI)
          fix q assume qn: "q < n" and pc3: "pc_of s' q = 3"
          have qp: "q \<noteq> p" using pc3 s'_eq by auto
          then have "pc_of s q = 3" using pc3 other_pc by simp
          moreover have "reg_of s' q 1 = reg_of s q 1" using other_reg qp by simp
          moreover have "mem_of s' 1 = mem_of s 1" using s'_eq by simp
          ultimately show "reg_of s' q 1 = mem_of s' 1" using r3 qn by simp
        qed
        show "\<forall>q < n. pc_of s' q = 4 \<longrightarrow> reg_of s' q 1 + 1 = mem_of s' 1"
        proof (intro allI impI)
          fix q assume qn: "q < n" and pc4: "pc_of s' q = 4"
          have qp: "q \<noteq> p" using pc4 s'_eq by auto
          then have "pc_of s q = 4" using pc4 other_pc by simp
          moreover have "reg_of s' q 1 = reg_of s q 1" using other_reg qp by simp
          moreover have "mem_of s' 1 = mem_of s 1" using s'_eq by simp
          ultimately show "reg_of s' q 1 + 1 = mem_of s' 1" using r4 qn by simp
        qed
      qed
    qed
  next
    case (Suc pc)
    have pc_eq: "pc_of s p = Suc pc" using Suc by simp
    then show ?thesis
    proof (cases pc)
      case 0
      have pc1: "pc_of s p = 1" using pc_eq 0 by simp
      have a: "a = JumpIfZero 0 0" using a_eq pc1 by (simp add: spinlock_body_def)
      have reg01: "reg_of s p 0 = 0 \<or> reg_of s p 0 = 1" using oreg pn pc1 by simp
      show ?thesis
      proof (cases "reg_of s p 0 = 0")
        case True
        have reg0: "reg_of s p 0 = 0" using True by simp
        have s'_eq: "s' = s \<lparr> pc_of := (pc_of s)(p := 0) \<rparr>"
          using s' a reg0 pc1 by simp
        have other_pc: "\<forall>q. q \<noteq> p \<longrightarrow> pc_of s' q = pc_of s q" using s'_eq by simp
        have other_reg: "\<forall>q. q \<noteq> p \<longrightarrow> reg_of s' q = reg_of s q" using s'_eq by simp
        have not_holder: "\<not> spin_holder s p" using pc1 reg0 by (simp add: spin_holder_def)
        have holder_same: "\<forall>q. spin_holder s' q = spin_holder s q"
          using s'_eq reg0 pc1 by (simp add: spin_holder_def)
        have counted_same: "spin_counted_set n s' = spin_counted_set n s"
        proof -
          have "\<not> spin_counted s p" using pc1 by (simp add: spin_counted_def)
          moreover have "\<not> spin_counted s' p" using s'_eq by (simp add: spin_counted_def)
          ultimately show ?thesis using other_pc by (auto simp: spin_counted_set_def spin_counted_def)
        qed
        show ?thesis
        proof (rule spin_inv_nI)
          show "\<forall>q < n. pc_of s' q \<le> 5"
          proof (intro allI impI)
            fix q assume qn: "q < n"
            show "pc_of s' q \<le> 5"
            proof (cases "q = p")
              case True then show ?thesis using s'_eq by simp
            next
              case False then show ?thesis using pcb qn other_pc by simp
            qed
          qed
          show "\<forall>q. n \<le> q \<longrightarrow> pc_of s' q = 0"
          proof (intro allI impI)
            fix q assume "n \<le> q"
            then have "q \<noteq> p" using pn by simp
            then show "pc_of s' q = 0" using restpc \<open>n \<le> q\<close> other_pc by simp
          qed
          show "mem_of s' 0 = 0 \<or> mem_of s' 0 = 1" using s'_eq mem01 by simp
          show "mem_of s' 0 = 1 \<longleftrightarrow> (\<exists>q < n. spin_holder s' q)"
            using lock holder_same s'_eq by simp
          show "\<forall>q < n. \<forall>r < n. spin_holder s' q \<and> spin_holder s' r \<longrightarrow> q = r"
            using excl holder_same by simp
          show "\<forall>q < n. spin_holder s' q \<longrightarrow> reg_of s' q 0 = 1"
            using hreg holder_same s'_eq by simp
          show "\<forall>q < n. pc_of s' q = 0 \<longrightarrow> reg_of s' q 0 = 0"
          proof (intro allI impI)
            fix q assume qn: "q < n" and pc0: "pc_of s' q = 0"
            show "reg_of s' q 0 = 0"
            proof (cases "q = p")
              case True
              then show ?thesis using s'_eq reg0 by simp
            next
              case False
              then have "pc_of s q = 0" using pc0 other_pc by simp
              moreover have "reg_of s' q 0 = reg_of s q 0" using other_reg False by simp
              ultimately show ?thesis using zreg qn by simp
            qed
          qed
          show "\<forall>q < n. pc_of s' q = 1 \<longrightarrow> reg_of s' q 0 = 0 \<or> reg_of s' q 0 = 1"
          proof (intro allI impI)
            fix q assume qn: "q < n" and pc1q: "pc_of s' q = 1"
            have qp: "q \<noteq> p" using pc1q s'_eq by auto
            then have "pc_of s q = 1" using pc1q other_pc by simp
            moreover have "reg_of s' q 0 = reg_of s q 0" using other_reg qp by simp
            ultimately show "reg_of s' q 0 = 0 \<or> reg_of s' q 0 = 1" using oreg qn by simp
          qed
          show "mem_of s' 1 = int (card (spin_counted_set n s'))"
            using cnt counted_same s'_eq by simp
          show "\<forall>q < n. pc_of s' q = 3 \<longrightarrow> reg_of s' q 1 = mem_of s' 1"
          proof (intro allI impI)
            fix q assume qn: "q < n" and pc3: "pc_of s' q = 3"
            have qp: "q \<noteq> p" using pc3 s'_eq by auto
            then have "pc_of s q = 3" using pc3 other_pc by simp
            moreover have "reg_of s' q 1 = reg_of s q 1" using other_reg qp by simp
            moreover have "mem_of s' 1 = mem_of s 1" using s'_eq by simp
            ultimately show "reg_of s' q 1 = mem_of s' 1" using r3 qn by simp
          qed
          show "\<forall>q < n. pc_of s' q = 4 \<longrightarrow> reg_of s' q 1 + 1 = mem_of s' 1"
          proof (intro allI impI)
            fix q assume qn: "q < n" and pc4: "pc_of s' q = 4"
            have qp: "q \<noteq> p" using pc4 s'_eq by auto
            then have "pc_of s q = 4" using pc4 other_pc by simp
            moreover have "reg_of s' q 1 = reg_of s q 1" using other_reg qp by simp
            moreover have "mem_of s' 1 = mem_of s 1" using s'_eq by simp
            ultimately show "reg_of s' q 1 + 1 = mem_of s' 1" using r4 qn by simp
          qed
        qed
      next
        case False
        have reg1: "reg_of s p 0 = 1" using reg01 False by simp
        have s'_eq: "s' = s \<lparr> pc_of := (pc_of s)(p := 2) \<rparr>"
          using s' a False pc1 by (simp add: eval_nat_numeral)
        have other_pc: "\<forall>q. q \<noteq> p \<longrightarrow> pc_of s' q = pc_of s q" using s'_eq by simp
        have other_reg: "\<forall>q. q \<noteq> p \<longrightarrow> reg_of s' q = reg_of s q" using s'_eq by simp
        have holder: "spin_holder s p" using pc1 reg1 by (simp add: spin_holder_def)
        have holder_same: "\<forall>q. spin_holder s' q = spin_holder s q"
        proof (rule allI)
          fix q
          show "spin_holder s' q = spin_holder s q"
          proof (cases "q = p")
            case True
            then show ?thesis using s'_eq pc1 reg1 by (simp add: spin_holder_def)
          next
            case False
            then show ?thesis using s'_eq by (simp add: spin_holder_def)
          qed
        qed
        have counted_same: "spin_counted_set n s' = spin_counted_set n s"
        proof -
          have "\<not> spin_counted s p" using pc1 by (simp add: spin_counted_def)
          moreover have "\<not> spin_counted s' p" using s'_eq by (simp add: spin_counted_def)
          ultimately show ?thesis using other_pc by (auto simp: spin_counted_set_def spin_counted_def)
        qed
        show ?thesis
        proof (rule spin_inv_nI)
          show "\<forall>q < n. pc_of s' q \<le> 5"
          proof (intro allI impI)
            fix q assume qn: "q < n"
            show "pc_of s' q \<le> 5"
            proof (cases "q = p")
              case True then show ?thesis using s'_eq by simp
            next
              case False then show ?thesis using pcb qn other_pc by simp
            qed
          qed
          show "\<forall>q. n \<le> q \<longrightarrow> pc_of s' q = 0"
          proof (intro allI impI)
            fix q assume "n \<le> q"
            then have "q \<noteq> p" using pn by simp
            then show "pc_of s' q = 0" using restpc \<open>n \<le> q\<close> other_pc by simp
          qed
          show "mem_of s' 0 = 0 \<or> mem_of s' 0 = 1" using s'_eq mem01 by simp
          show "mem_of s' 0 = 1 \<longleftrightarrow> (\<exists>q < n. spin_holder s' q)"
            using lock holder_same s'_eq by simp
          show "\<forall>q < n. \<forall>r < n. spin_holder s' q \<and> spin_holder s' r \<longrightarrow> q = r"
            using excl holder_same by simp
          show "\<forall>q < n. spin_holder s' q \<longrightarrow> reg_of s' q 0 = 1"
            using hreg holder_same s'_eq by simp
          show "\<forall>q < n. pc_of s' q = 0 \<longrightarrow> reg_of s' q 0 = 0"
          proof (intro allI impI)
            fix q assume qn: "q < n" and pc0: "pc_of s' q = 0"
            have qp: "q \<noteq> p" using pc0 s'_eq by auto
            then have "pc_of s q = 0" using pc0 other_pc by simp
            moreover have "reg_of s' q 0 = reg_of s q 0" using other_reg qp by simp
            ultimately show "reg_of s' q 0 = 0" using zreg qn by simp
          qed
          show "\<forall>q < n. pc_of s' q = 1 \<longrightarrow> reg_of s' q 0 = 0 \<or> reg_of s' q 0 = 1"
          proof (intro allI impI)
            fix q assume qn: "q < n" and pc1q: "pc_of s' q = 1"
            have qp: "q \<noteq> p" using pc1q s'_eq by auto
            then have "pc_of s q = 1" using pc1q other_pc by simp
            moreover have "reg_of s' q 0 = reg_of s q 0" using other_reg qp by simp
            ultimately show "reg_of s' q 0 = 0 \<or> reg_of s' q 0 = 1" using oreg qn by simp
          qed
          show "mem_of s' 1 = int (card (spin_counted_set n s'))"
            using cnt counted_same s'_eq by simp
          show "\<forall>q < n. pc_of s' q = 3 \<longrightarrow> reg_of s' q 1 = mem_of s' 1"
          proof (intro allI impI)
            fix q assume qn: "q < n" and pc3: "pc_of s' q = 3"
            have qp: "q \<noteq> p" using pc3 s'_eq by auto
            then have "pc_of s q = 3" using pc3 other_pc by simp
            moreover have "reg_of s' q 1 = reg_of s q 1" using other_reg qp by simp
            moreover have "mem_of s' 1 = mem_of s 1" using s'_eq by simp
            ultimately show "reg_of s' q 1 = mem_of s' 1" using r3 qn by simp
          qed
          show "\<forall>q < n. pc_of s' q = 4 \<longrightarrow> reg_of s' q 1 + 1 = mem_of s' 1"
          proof (intro allI impI)
            fix q assume qn: "q < n" and pc4: "pc_of s' q = 4"
            have qp: "q \<noteq> p" using pc4 s'_eq by auto
            then have "pc_of s q = 4" using pc4 other_pc by simp
            moreover have "reg_of s' q 1 = reg_of s q 1" using other_reg qp by simp
            moreover have "mem_of s' 1 = mem_of s 1" using s'_eq by simp
            ultimately show "reg_of s' q 1 + 1 = mem_of s' 1" using r4 qn by simp
          qed
        qed
      qed
    next
      case (Suc pc1)
      have pc_eq1: "pc = Suc pc1" using Suc by simp
      then show ?thesis
      proof (cases pc1)
        case 0
        have pc2: "pc_of s p = 2" using pc_eq pc_eq1 0 by simp
        have a: "a = Read 1 1" using a_eq pc2 by (simp add: spinlock_body_def)
        have s'_eq: "s' =
            s \<lparr> pc_of := (pc_of s)(p := 3),
                reg_of := (reg_of s)(p := (reg_of s p)(1 := mem_of s 1)) \<rparr>"
          using s' a pc2 by simp
        have other_pc: "\<forall>q. q \<noteq> p \<longrightarrow> pc_of s' q = pc_of s q" using s'_eq by simp
        have other_reg: "\<forall>q. q \<noteq> p \<longrightarrow> reg_of s' q = reg_of s q" using s'_eq by simp
        have holder: "spin_holder s p" using pc2 by (simp add: spin_holder_def)
        have holder_same: "\<forall>q. spin_holder s' q = spin_holder s q"
          using s'_eq holder hreg pn by (simp add: spin_holder_def)
        have counted_same: "spin_counted_set n s' = spin_counted_set n s"
        proof -
          have "\<not> spin_counted s p" using pc2 by (simp add: spin_counted_def)
          moreover have "\<not> spin_counted s' p" using s'_eq by (simp add: spin_counted_def)
          ultimately show ?thesis using other_pc by (auto simp: spin_counted_set_def spin_counted_def)
        qed
        show ?thesis
        proof (rule spin_inv_nI)
          show "\<forall>q < n. pc_of s' q \<le> 5"
          proof (intro allI impI)
            fix q assume qn: "q < n"
            show "pc_of s' q \<le> 5"
            proof (cases "q = p")
              case True then show ?thesis using s'_eq by simp
            next
              case False then show ?thesis using pcb qn other_pc by simp
            qed
          qed
          show "\<forall>q. n \<le> q \<longrightarrow> pc_of s' q = 0"
          proof (intro allI impI)
            fix q assume "n \<le> q"
            then have "q \<noteq> p" using pn by simp
            then show "pc_of s' q = 0" using restpc \<open>n \<le> q\<close> other_pc by simp
          qed
          show "mem_of s' 0 = 0 \<or> mem_of s' 0 = 1" using s'_eq mem01 by simp
          show "mem_of s' 0 = 1 \<longleftrightarrow> (\<exists>q < n. spin_holder s' q)"
            using lock holder_same s'_eq by simp
          show "\<forall>q < n. \<forall>r < n. spin_holder s' q \<and> spin_holder s' r \<longrightarrow> q = r"
            using excl holder_same by simp
          show "\<forall>q < n. spin_holder s' q \<longrightarrow> reg_of s' q 0 = 1"
          proof (intro allI impI)
            fix q assume qn: "q < n" and hq: "spin_holder s' q"
            have "spin_holder s q" using holder_same hq by simp
            moreover have "reg_of s' q 0 = reg_of s q 0"
            proof (cases "q = p")
              case True then show ?thesis using s'_eq by simp
            next
              case False then show ?thesis using other_reg by simp
            qed
            ultimately show "reg_of s' q 0 = 1" using hreg qn by simp
          qed
          show "\<forall>q < n. pc_of s' q = 0 \<longrightarrow> reg_of s' q 0 = 0"
          proof (intro allI impI)
            fix q assume qn: "q < n" and pc0: "pc_of s' q = 0"
            have qp: "q \<noteq> p" using pc0 s'_eq by auto
            then have "pc_of s q = 0" using pc0 other_pc by simp
            moreover have "reg_of s' q 0 = reg_of s q 0" using other_reg qp by simp
            ultimately show "reg_of s' q 0 = 0" using zreg qn by simp
          qed
          show "\<forall>q < n. pc_of s' q = 1 \<longrightarrow> reg_of s' q 0 = 0 \<or> reg_of s' q 0 = 1"
          proof (intro allI impI)
            fix q assume qn: "q < n" and pc1q: "pc_of s' q = 1"
            have qp: "q \<noteq> p" using pc1q s'_eq by auto
            then have "pc_of s q = 1" using pc1q other_pc by simp
            moreover have "reg_of s' q 0 = reg_of s q 0" using other_reg qp by simp
            ultimately show "reg_of s' q 0 = 0 \<or> reg_of s' q 0 = 1" using oreg qn by simp
          qed
          show "mem_of s' 1 = int (card (spin_counted_set n s'))"
            using cnt counted_same s'_eq by simp
          show "\<forall>q < n. pc_of s' q = 3 \<longrightarrow> reg_of s' q 1 = mem_of s' 1"
          proof (intro allI impI)
            fix q assume qn: "q < n" and pc3q: "pc_of s' q = 3"
            show "reg_of s' q 1 = mem_of s' 1"
            proof (cases "q = p")
              case True then show ?thesis using s'_eq by simp
            next
              case False
              then have "pc_of s q = 3" using pc3q other_pc by simp
              moreover have "reg_of s' q 1 = reg_of s q 1" using other_reg False by simp
              moreover have "mem_of s' 1 = mem_of s 1" using s'_eq by simp
              ultimately show ?thesis using r3 qn by simp
            qed
          qed
          show "\<forall>q < n. pc_of s' q = 4 \<longrightarrow> reg_of s' q 1 + 1 = mem_of s' 1"
          proof (intro allI impI)
            fix q assume qn: "q < n" and pc4: "pc_of s' q = 4"
            have qp: "q \<noteq> p" using pc4 s'_eq by auto
            then have "pc_of s q = 4" using pc4 other_pc by simp
            moreover have "reg_of s' q 1 = reg_of s q 1" using other_reg qp by simp
            moreover have "mem_of s' 1 = mem_of s 1" using s'_eq by simp
            ultimately show "reg_of s' q 1 + 1 = mem_of s' 1" using r4 qn by simp
          qed
        qed
      next
        case (Suc pc2)
        have pc_eq2: "pc1 = Suc pc2" using Suc by simp
        then show ?thesis
        proof (cases pc2)
          case 0
          have pc3: "pc_of s p = 3" using pc_eq pc_eq1 pc_eq2 0 by simp
          have a: "a = WriteRegAdd 1 1 1" using a_eq pc3 by (simp add: spinlock_body_def)
          have reg: "reg_of s p 1 = mem_of s 1" using r3 pn pc3 by simp
          have s'_eq: "s' =
              s \<lparr> pc_of := (pc_of s)(p := 4),
                  mem_of := (mem_of s)(1 := reg_of s p 1 + 1) \<rparr>"
            using s' a pc3 by simp
          have other_pc: "\<forall>q. q \<noteq> p \<longrightarrow> pc_of s' q = pc_of s q" using s'_eq by simp
          have other_reg: "\<forall>q. q \<noteq> p \<longrightarrow> reg_of s' q = reg_of s q" using s'_eq by simp
          have holder: "spin_holder s p" using pc3 by (rule spin_holder_of_pc3)
          have holder_same: "\<forall>q. spin_holder s' q = spin_holder s q"
          proof (rule allI)
            fix q
            show "spin_holder s' q = spin_holder s q"
            proof (cases "q = p")
              case True
              then show ?thesis using s'_eq pc3 by (simp add: spin_holder_def)
            next
              case False
              then show ?thesis using s'_eq by (simp add: spin_holder_def)
            qed
          qed
          have not_counted: "\<not> spin_counted s p" using pc3 by (simp add: spin_counted_def)
          have counted_p: "spin_counted s' p" using s'_eq by (simp add: spin_counted_def)
          have counted_ins: "spin_counted_set n s' = insert p (spin_counted_set n s)"
            using other_pc counted_p pn by (auto simp: spin_counted_set_def spin_counted_def)
          have p_notin: "p \<notin> spin_counted_set n s" using not_counted by (simp add: spin_counted_set_def)
          show ?thesis
          proof (rule spin_inv_nI)
            show "\<forall>q < n. pc_of s' q \<le> 5"
            proof (intro allI impI)
              fix q assume qn: "q < n"
              show "pc_of s' q \<le> 5"
              proof (cases "q = p")
                case True then show ?thesis using s'_eq by simp
              next
                case False then show ?thesis using pcb qn other_pc by simp
              qed
            qed
            show "\<forall>q. n \<le> q \<longrightarrow> pc_of s' q = 0"
            proof (intro allI impI)
              fix q assume "n \<le> q"
              then have "q \<noteq> p" using pn by simp
              then show "pc_of s' q = 0" using restpc \<open>n \<le> q\<close> other_pc by simp
            qed
            show "mem_of s' 0 = 0 \<or> mem_of s' 0 = 1" using s'_eq mem01 by simp
            show "mem_of s' 0 = 1 \<longleftrightarrow> (\<exists>q < n. spin_holder s' q)"
              using lock holder_same s'_eq by simp
            show "\<forall>q < n. \<forall>r < n. spin_holder s' q \<and> spin_holder s' r \<longrightarrow> q = r"
              using excl holder_same by simp
            show "\<forall>q < n. spin_holder s' q \<longrightarrow> reg_of s' q 0 = 1"
              using hreg holder_same s'_eq by simp
            show "\<forall>q < n. pc_of s' q = 0 \<longrightarrow> reg_of s' q 0 = 0"
            proof (intro allI impI)
              fix q assume qn: "q < n" and pc0: "pc_of s' q = 0"
              have qp: "q \<noteq> p" using pc0 s'_eq by auto
              then have "pc_of s q = 0" using pc0 other_pc by simp
              moreover have "reg_of s' q 0 = reg_of s q 0" using other_reg qp by simp
              ultimately show "reg_of s' q 0 = 0" using zreg qn by simp
            qed
            show "\<forall>q < n. pc_of s' q = 1 \<longrightarrow> reg_of s' q 0 = 0 \<or> reg_of s' q 0 = 1"
            proof (intro allI impI)
              fix q assume qn: "q < n" and pc1q: "pc_of s' q = 1"
              have qp: "q \<noteq> p" using pc1q s'_eq by auto
              then have "pc_of s q = 1" using pc1q other_pc by simp
              moreover have "reg_of s' q 0 = reg_of s q 0" using other_reg qp by simp
              ultimately show "reg_of s' q 0 = 0 \<or> reg_of s' q 0 = 1" using oreg qn by simp
            qed
            show "mem_of s' 1 = int (card (spin_counted_set n s'))"
            proof -
              have "card (spin_counted_set n s') = Suc (card (spin_counted_set n s))"
                using counted_ins p_notin finset by simp
              moreover have "mem_of s' 1 = mem_of s 1 + 1" using s'_eq reg by simp
              ultimately show ?thesis using cnt by simp
            qed
            show "\<forall>q < n. pc_of s' q = 3 \<longrightarrow> reg_of s' q 1 = mem_of s' 1"
            proof (intro allI impI)
              fix q assume qn: "q < n" and pc3q: "pc_of s' q = 3"
              have qp: "q \<noteq> p" using pc3q s'_eq by auto
              then have pc3old: "pc_of s q = 3" using pc3q other_pc by simp
              then have "spin_holder s q" by (rule spin_holder_of_pc3)
              then have "q = p" using excl qn pn holder by blast
              then show "reg_of s' q 1 = mem_of s' 1" using qp by simp
            qed
            show "\<forall>q < n. pc_of s' q = 4 \<longrightarrow> reg_of s' q 1 + 1 = mem_of s' 1"
            proof (intro allI impI)
              fix q assume qn: "q < n" and pc4q: "pc_of s' q = 4"
              show "reg_of s' q 1 + 1 = mem_of s' 1"
              proof (cases "q = p")
                case True
                have "reg_of s' q 1 = reg_of s p 1" using s'_eq True by simp
                moreover have "mem_of s' 1 = reg_of s p 1 + 1" using s'_eq by simp
                ultimately show ?thesis by simp
              next
                case False
                then have "pc_of s q = 4" using pc4q other_pc by simp
                then have "spin_holder s q" by (rule spin_holder_of_pc4)
                then have "q = p" using excl qn pn holder by blast
                then show ?thesis using False by simp
              qed
            qed
          qed
        next
          case (Suc pc3)
          have pc4: "pc_of s p = 4"
            using pc_eq pc_eq1 pc_eq2 Suc pc_lt by simp
          have a: "a = WriteConst 0 0" using a_eq pc4 by (simp add: spinlock_body_def)
          have s'_eq: "s' =
              s \<lparr> pc_of := (pc_of s)(p := 5),
                  mem_of := (mem_of s)(0 := 0) \<rparr>"
            using s' a pc4 by simp
          have other_pc: "\<forall>q. q \<noteq> p \<longrightarrow> pc_of s' q = pc_of s q" using s'_eq by simp
          have other_reg: "\<forall>q. q \<noteq> p \<longrightarrow> reg_of s' q = reg_of s q" using s'_eq by simp
          have holder: "spin_holder s p" using pc4 by (rule spin_holder_of_pc4)
          have pc5': "pc_of s' p = 5" using s'_eq by simp
          have holder_p: "\<not> spin_holder s' p" by (rule spin_not_holder_pc5[OF pc5'])
          have holder_other: "\<forall>q. q \<noteq> p \<longrightarrow> spin_holder s' q = spin_holder s q"
            using s'_eq by (simp add: spin_holder_def)
          have other_free: "\<not> (\<exists>q < n. q \<noteq> p \<and> spin_holder s q)"
            using excl holder pn by blast
          have counted: "spin_counted s p" using pc4 by (simp add: spin_counted_def)
          have counted_same: "spin_counted_set n s' = spin_counted_set n s"
          proof -
            have "spin_counted s' p" using s'_eq by (simp add: spin_counted_def)
            then show ?thesis using other_pc counted pn by (auto simp: spin_counted_set_def spin_counted_def)
          qed
          show ?thesis
          proof (rule spin_inv_nI)
            show "\<forall>q < n. pc_of s' q \<le> 5"
            proof (intro allI impI)
              fix q assume qn: "q < n"
              show "pc_of s' q \<le> 5"
              proof (cases "q = p")
                case True then show ?thesis using s'_eq by simp
              next
                case False then show ?thesis using pcb qn other_pc by simp
              qed
            qed
            show "\<forall>q. n \<le> q \<longrightarrow> pc_of s' q = 0"
            proof (intro allI impI)
              fix q assume "n \<le> q"
              then have "q \<noteq> p" using pn by simp
              then show "pc_of s' q = 0" using restpc \<open>n \<le> q\<close> other_pc by simp
            qed
            show "mem_of s' 0 = 0 \<or> mem_of s' 0 = 1" using s'_eq by simp
            show "mem_of s' 0 = 1 \<longleftrightarrow> (\<exists>q < n. spin_holder s' q)"
            proof
              assume "mem_of s' 0 = 1"
              then show "\<exists>q < n. spin_holder s' q" using s'_eq by simp
            next
              assume "\<exists>q < n. spin_holder s' q"
              then obtain q where qn: "q < n" and hq: "spin_holder s' q" by blast
              have qp: "q \<noteq> p" using hq holder_p by auto
              then have "spin_holder s q" using holder_other hq by simp
              then show "mem_of s' 0 = 1" using other_free qn qp by blast
            qed
            show "\<forall>q < n. \<forall>r < n. spin_holder s' q \<and> spin_holder s' r \<longrightarrow> q = r"
            proof -
              { fix q r
                assume qn: "q < n" and rn: "r < n"
                  and hq: "spin_holder s' q" and hr: "spin_holder s' r"
                have qp: "q \<noteq> p" using hq holder_p by auto
                have rp: "r \<noteq> p" using hr holder_p by auto
                have hq_old: "spin_holder s q" using holder_other qp hq by simp
                have hr_old: "spin_holder s r" using holder_other rp hr by simp
                have "q = r" using excl qn rn hq_old hr_old by blast
              }
              then show ?thesis by blast
            qed
            show "\<forall>q < n. spin_holder s' q \<longrightarrow> reg_of s' q 0 = 1"
            proof (intro allI impI)
              fix q assume qn: "q < n" and hq: "spin_holder s' q"
              have qp: "q \<noteq> p" using hq holder_p by auto
              then have "spin_holder s q" using holder_other hq by simp
              moreover have "reg_of s' q 0 = reg_of s q 0" using other_reg qp by simp
              ultimately show "reg_of s' q 0 = 1" using hreg qn by simp
            qed
            show "\<forall>q < n. pc_of s' q = 0 \<longrightarrow> reg_of s' q 0 = 0"
            proof (intro allI impI)
              fix q assume qn: "q < n" and pc0: "pc_of s' q = 0"
              have qp: "q \<noteq> p" using pc0 s'_eq by auto
              then have "pc_of s q = 0" using pc0 other_pc by simp
              moreover have "reg_of s' q 0 = reg_of s q 0" using other_reg qp by simp
              ultimately show "reg_of s' q 0 = 0" using zreg qn by simp
            qed
            show "\<forall>q < n. pc_of s' q = 1 \<longrightarrow> reg_of s' q 0 = 0 \<or> reg_of s' q 0 = 1"
            proof (intro allI impI)
              fix q assume qn: "q < n" and pc1q: "pc_of s' q = 1"
              have qp: "q \<noteq> p" using pc1q s'_eq by auto
              then have "pc_of s q = 1" using pc1q other_pc by simp
              moreover have "reg_of s' q 0 = reg_of s q 0" using other_reg qp by simp
              ultimately show "reg_of s' q 0 = 0 \<or> reg_of s' q 0 = 1" using oreg qn by simp
            qed
            show "mem_of s' 1 = int (card (spin_counted_set n s'))"
              using cnt counted_same s'_eq by simp
            show "\<forall>q < n. pc_of s' q = 3 \<longrightarrow> reg_of s' q 1 = mem_of s' 1"
            proof (intro allI impI)
              fix q assume qn: "q < n" and pc3q: "pc_of s' q = 3"
              have qp: "q \<noteq> p" using pc3q s'_eq by auto
              then have "pc_of s q = 3" using pc3q other_pc by simp
              moreover have "reg_of s' q 1 = reg_of s q 1" using other_reg qp by simp
              moreover have "mem_of s' 1 = mem_of s 1" using s'_eq by simp
              ultimately show "reg_of s' q 1 = mem_of s' 1" using r3 qn by simp
            qed
            show "\<forall>q < n. pc_of s' q = 4 \<longrightarrow> reg_of s' q 1 + 1 = mem_of s' 1"
            proof (intro allI impI)
              fix q assume qn: "q < n" and pc4q: "pc_of s' q = 4"
              have qp: "q \<noteq> p" using pc4q s'_eq by auto
              then have "pc_of s q = 4" using pc4q other_pc by simp
              moreover have "reg_of s' q 1 = reg_of s q 1" using other_reg qp by simp
              moreover have "mem_of s' 1 = mem_of s 1" using s'_eq by simp
              ultimately show "reg_of s' q 1 + 1 = mem_of s' 1" using r4 qn by simp
            qed
          qed
        qed
      qed
    qed
  qed
qed

text \<open>
  Любой определённый прогон \<open>prog_spinlock_n n\<close> сохраняет \<open>spin_inv_n n\<close>.
\<close>
lemma spin_inv_n_run:
  assumes "run (prog_spinlock_n n) s w = Some s'" and "spin_inv_n n s"
  shows "spin_inv_n n s'"
  using assms
proof (induct w arbitrary: s)
  case Nil
  then show ?case by simp
next
  case (Cons p ps)
  obtain s1 where step: "step (prog_spinlock_n n) p s = Some s1"
    and rest: "run (prog_spinlock_n n) s1 ps = Some s'"
    using Cons.prems by (auto split: option.splits)
  have "spin_inv_n n s1" by (rule spin_inv_n_step[OF Cons.prems(2) step])
  then show ?case by (rule Cons.hyps[OF rest])
qed

text \<open>
  В любом завершённом прогоне \<open>n\<close> потоков спинлока счётчик равен \<open>n\<close>.
  Завершённость означает, что каждый процесс программы дошёл до конца тела
  и потому уже увеличил счётчик, а инвариант отождествляет счётчик с числом
  таких процессов.
\<close>
theorem spinlock_n_finished_counter:
  assumes run: "run (prog_spinlock_n n) initial_state w = Some s"
    and fin: "finished (prog_spinlock_n n) s"
  shows "mem_of s 1 = int n"
proof -
  have inv: "spin_inv_n n s" by (rule spin_inv_n_run[OF run spin_inv_n_initial])
  have pcs: "\<forall>p < n. pc_of s p = 5"
    using fin by (auto simp: finished_def prog_spinlock_n_def spinlock_body_def)
  have counted: "spin_counted_set n s = {..<n}"
  proof (rule set_eqI)
    fix p
    show "p \<in> spin_counted_set n s \<longleftrightarrow> p \<in> {..<n}"
    proof
      assume "p \<in> spin_counted_set n s"
      then show "p \<in> {..<n}" by (simp add: spin_counted_set_def)
    next
      assume "p \<in> {..<n}"
      then have "p < n" by simp
      then have "pc_of s p = 5" using pcs by simp
      then show "p \<in> spin_counted_set n s"
        using \<open>p < n\<close> by (simp add: spin_counted_set_def spin_counted_def)
    qed
  qed
  have "mem_of s 1 = int (card (spin_counted_set n s))"
    using inv by (simp add: spin_inv_n_def)
  then show ?thesis using counted by simp
qed

text \<open>
  Следствие для двух потоков: завершённый прогон \<open>prog_spinlock\<close> оставляет
  счётчик равным двум. Это то же утверждение, что \<open>spinlock_finished_counter\<close>,
  полученное из общего случая при \<open>n = 2\<close>.
\<close>
corollary spinlock_finished_counter_n:
  assumes run: "run prog_spinlock initial_state w = Some s"
    and fin: "finished prog_spinlock s"
  shows "mem_of s 1 = 2"
proof -
  have "mem_of s 1 = int 2"
    using spinlock_n_finished_counter[of 2 w s] run fin prog_spinlock_n_eq by simp
  then show ?thesis by simp
qed

section \<open>Спинлок из \<open>n\<close> потоков: неограниченные прогоны\<close>

text \<open>
  Набор \<open>spinlock_n_simps\<close> раскрывает программу из \<open>n\<close> потоков и определения
  шага. Им пользуются вычислительные леммы о конкретных прогонах.
\<close>
lemmas spinlock_n_simps =
  prog_spinlock_n_def spinlock_body_def initial_state_def
  step_def next_op_def op_wf_def enabled_def

text \<open>
  Код процесса с номером меньше \<open>n\<close> совпадает с \<open>spinlock_body\<close>.
\<close>
lemma spinlock_n_code:
  assumes "p < n"
  shows "code (prog_spinlock_n n) p = spinlock_body"
  using assms by (simp add: prog_spinlock_n_def)

text \<open>
  Тело спинлока состоит из пяти операций. Длина нужна, чтобы сравнивать
  счётчик команд с концом кода.
\<close>
lemma spinlock_n_body_len: "length spinlock_body = 5"
  by (simp add: spinlock_body_def)

text \<open>
  Если процесс ещё внутри тела и его текущая операция разрешена, шаг равен
  исполнению этой операции. Лемма сводит конкретные шаги построенных прогонов
  к \<open>exec_op\<close>.
\<close>
lemma spinlock_n_step_body:
  assumes pn: "p < n" and pc: "pc_of s p < 5"
    and en: "enabled_op (prog_spinlock_n n) p (spinlock_body ! pc_of s p) s"
  shows "step (prog_spinlock_n n) p s =
     Some (exec_op p (spinlock_body ! pc_of s p) s)"
  using pn pc en by (simp add: step_def next_op_def prog_spinlock_n_def spinlock_body_def)

text \<open>
  \<open>spin_n_held n\<close> — состояние, в котором процесс 0 уже захватил замок и стоит
  в начале критической секции, а остальные процессы ещё не начинали работу.
  Параметр \<open>n\<close> в самом состоянии не используется: поля зависят только от
  начального состояния. Он сохранён, чтобы имя согласовывалось с программой
  из \<open>n\<close> потоков.
\<close>
definition spin_n_held :: "nat \<Rightarrow> state" where
  "spin_n_held n =
     initial_state
       \<lparr> pc_of := (\<lambda>p. if p = 0 then 2 else 0),
         mem_of := (\<lambda>x. if x = 0 then 1 else 0),
         reg_of := (\<lambda>p r. if p = 0 \<and> r = 0 then 1 else 0) \<rparr>"

text \<open>
  При \<open>n \<ge> 2\<close> прогон \<open>[0, 0]\<close> переводит начальное состояние в \<open>spin_n_held n\<close>:
  процесс 0 успешно выполняет CAS и входит в критическую секцию.
\<close>
lemma spinlock_n_acquire_run:
  assumes n2: "2 \<le> n"
  shows "run (prog_spinlock_n n) initial_state [0, 0] = Some (spin_n_held n)"
proof -
  have n0: "0 < n" using n2 by simp
  have cas: "step (prog_spinlock_n n) 0 initial_state =
      Some (exec_op 0 (Cas 0 0 1 0) initial_state)"
    using n0 by (simp add: spinlock_n_simps)
  let ?s1 = "exec_op 0 (Cas 0 0 1 0) initial_state"
  have s1_pc: "pc_of ?s1 0 = 1" by (simp add: initial_state_def)
  have s1_reg: "reg_of ?s1 0 0 = 1" by (simp add: initial_state_def)
  have jmp: "step (prog_spinlock_n n) 0 ?s1 =
      Some (exec_op 0 (JumpIfZero 0 0) ?s1)"
    using n0 s1_pc by (simp add: spinlock_n_simps)
  have held: "exec_op 0 (JumpIfZero 0 0) ?s1 = spin_n_held n"
  proof (rule state_eqI)
    show "pc_of (exec_op 0 (JumpIfZero 0 0) ?s1) = pc_of (spin_n_held n)"
      using s1_reg by (auto simp: spin_n_held_def initial_state_def fun_eq_iff)
    show "mem_of (exec_op 0 (JumpIfZero 0 0) ?s1) = mem_of (spin_n_held n)"
      by (auto simp: spin_n_held_def initial_state_def fun_eq_iff)
    show "reg_of (exec_op 0 (JumpIfZero 0 0) ?s1) = reg_of (spin_n_held n)"
      by (auto simp: spin_n_held_def initial_state_def fun_eq_iff)
    show "owner_of (exec_op 0 (JumpIfZero 0 0) ?s1) = owner_of (spin_n_held n)"
      by (simp add: spin_n_held_def initial_state_def)
  qed
  show ?thesis using cas jmp held by simp
qed

text \<open>
  Поля \<open>spin_n_held n\<close>: процесс 0 стоит на позиции 2, остальные на нуле,
  замок занят, счётчик нулевой, регистр успеха процесса 0 равен единице.
\<close>
lemma spinlock_n_held_fields:
  "pc_of (spin_n_held n) 0 = 2 \<and>
   (\<forall>p. p \<noteq> 0 \<longrightarrow> pc_of (spin_n_held n) p = 0) \<and>
   mem_of (spin_n_held n) 0 = 1 \<and>
   mem_of (spin_n_held n) 1 = 0 \<and>
   reg_of (spin_n_held n) 0 0 = 1 \<and>
   (\<forall>p r. p \<noteq> 0 \<or> r \<noteq> 0 \<longrightarrow> reg_of (spin_n_held n) p r = 0)"
  by (simp add: spin_n_held_def initial_state_def)

text \<open>
  Из \<open>spin_n_held n\<close> процесс 1 может выполнить CAS. Операция неудачна, потому
  что замок уже занят, но сам шаг определён.
\<close>
lemma spinlock_n_spin_cas:
  assumes n2: "2 \<le> n"
  shows "step (prog_spinlock_n n) 1 (spin_n_held n) =
     Some (exec_op 1 (Cas 0 0 1 0) (spin_n_held n))"
proof -
  have p1: "1 < n" using n2 by simp
  have pc: "pc_of (spin_n_held n) 1 = 0" using spinlock_n_held_fields by simp
  have mem: "mem_of (spin_n_held n) 0 = 1" using spinlock_n_held_fields by simp
  show ?thesis using p1 pc by (simp add: spinlock_n_simps spin_n_held_def)
qed

text \<open>
  После неудачного CAS процесс 1 выполняет переход по нулю и возвращает
  систему в \<open>spin_n_held n\<close>. Это второй шаг одного оборота ожидания.
\<close>
lemma spinlock_n_spin_jump:
  assumes n2: "2 \<le> n"
  shows "step (prog_spinlock_n n) 1
      (exec_op 1 (Cas 0 0 1 0) (spin_n_held n)) =
     Some (spin_n_held n)"
proof -
  have p1: "1 < n" using n2 by simp
  let ?s1 = "exec_op 1 (Cas 0 0 1 0) (spin_n_held n)"
  have mem: "mem_of (spin_n_held n) 0 = 1" using spinlock_n_held_fields by simp
  have pc0: "pc_of (spin_n_held n) 1 = 0" using spinlock_n_held_fields by simp
  have s1_pc: "pc_of ?s1 1 = 1" using pc0 mem by simp
  have s1_reg: "reg_of ?s1 1 0 = 0" using mem by simp
  have jmp: "step (prog_spinlock_n n) 1 ?s1 =
      Some (exec_op 1 (JumpIfZero 0 0) ?s1)"
    using p1 s1_pc by (simp add: spinlock_n_simps)
  have jumped_back: "exec_op 1 (JumpIfZero 0 0) ?s1 = spin_n_held n"
  proof (rule state_eqI)
    show "pc_of (exec_op 1 (JumpIfZero 0 0) ?s1) = pc_of (spin_n_held n)"
      using s1_reg pc0 by (auto simp: spin_n_held_def initial_state_def fun_eq_iff)
    show "mem_of (exec_op 1 (JumpIfZero 0 0) ?s1) = mem_of (spin_n_held n)"
      using mem by (auto simp: spin_n_held_def initial_state_def fun_eq_iff)
    show "reg_of (exec_op 1 (JumpIfZero 0 0) ?s1) = reg_of (spin_n_held n)"
    proof (rule ext)
      fix p
      show "reg_of (exec_op 1 (JumpIfZero 0 0) ?s1) p = reg_of (spin_n_held n) p"
      proof (rule ext)
        fix r
        show "reg_of (exec_op 1 (JumpIfZero 0 0) ?s1) p r = reg_of (spin_n_held n) p r"
        proof (cases "p = 1 \<and> r = 0")
          case True
          then show ?thesis using mem by (simp add: spin_n_held_def initial_state_def)
        next
          case False
          then show ?thesis by (auto simp: spin_n_held_def initial_state_def)
        qed
      qed
    qed
    show "owner_of (exec_op 1 (JumpIfZero 0 0) ?s1) = owner_of (spin_n_held n)"
      by (simp add: spin_n_held_def initial_state_def)
  qed
  show ?thesis using jmp jumped_back by simp
qed

text \<open>
  Два шага процесса 1 из \<open>spin_n_held n\<close> возвращают то же состояние.
\<close>
lemma spinlock_n_spin_returns:
  assumes n2: "2 \<le> n"
  shows "run (prog_spinlock_n n) (spin_n_held n) [1, 1] = Some (spin_n_held n)"
  using spinlock_n_spin_cas[OF n2] spinlock_n_spin_jump[OF n2] by simp

text \<open>
  \<open>spin_wait_n n\<close> — \<open>n\<close> оборотов ожидания процесса 1, как \<open>spin_wait\<close> в
  двухпоточном случае. Отдельное имя нужно, чтобы не смешивать параметр
  числа оборотов с числом потоков.
\<close>
fun spin_wait_n :: "nat \<Rightarrow> pid list" where
  "spin_wait_n 0 = []"
| "spin_wait_n (Suc n) = spin_wait_n n @ [1, 1]"

text \<open>
  Длина \<open>spin_wait_n n\<close> равна \<open>2 * n\<close>.
\<close>
lemma spin_wait_n_length: "length (spin_wait_n n) = 2 * n"
  by (induct n) simp_all

text \<open>
  После захвата замка процессом 0 любое число оборотов ожидания процесса 1
  оставляет систему в \<open>spin_n_held n\<close>. Остальные процессы в этом прогоне
  не участвуют.
\<close>
lemma spinlock_n_spin_run:
  assumes n2: "2 \<le> n"
  shows "run (prog_spinlock_n n) initial_state ([0, 0] @ spin_wait_n k) =
     Some (spin_n_held n)"
proof (induct k)
  case 0
  then show ?case using spinlock_n_acquire_run[OF n2] by simp
next
  case (Suc k)
  have acq: "run (prog_spinlock_n n) initial_state ([0, 0] @ spin_wait_n k) =
      Some (spin_n_held n)"
    by (rule Suc.hyps)
  have assoc: "[0, 0] @ spin_wait_n (Suc k) = ([0, 0] @ spin_wait_n k) @ [1, 1]"
    by simp
  have "run (prog_spinlock_n n) initial_state ([0, 0] @ spin_wait_n (Suc k)) =
      (case run (prog_spinlock_n n) initial_state ([0, 0] @ spin_wait_n k) of
         None \<Rightarrow> None
       | Some s' \<Rightarrow> run (prog_spinlock_n n) s' [1, 1])"
    unfolding assoc by (rule run_append)
  then show ?case using acq spinlock_n_spin_returns[OF n2] by simp
qed

text \<open>
  Состояние \<open>spin_n_held n\<close> не завершено: процесс 0 ещё не дошёл до конца тела.
\<close>
lemma spinlock_n_held_not_finished:
  assumes n2: "2 \<le> n"
  shows "\<not> finished (prog_spinlock_n n) (spin_n_held n)"
proof
  assume fin: "finished (prog_spinlock_n n) (spin_n_held n)"
  have "pc_of (spin_n_held n) 0 = 2" using spinlock_n_held_fields by simp
  moreover have "length (code (prog_spinlock_n n) 0) = 5"
    using n2 by (simp add: prog_spinlock_n_def spinlock_body_def)
  ultimately have "pc_of (spin_n_held n) 0 \<noteq> length (code (prog_spinlock_n n) 0)"
    by simp
  moreover have "0 < n_procs (prog_spinlock_n n)"
    using n2 by (simp add: prog_spinlock_n_def)
  ultimately show False using fin by (auto simp: finished_def)
qed

text \<open>
  При \<open>n \<ge> 2\<close> для любой границы \<open>k\<close> есть незавершённый прогон длиннее \<open>k\<close>:
  процесс 0 держит замок, процесс 1 крутится в ожидании.
\<close>
theorem spinlock_n_unfinished_runs_unbounded:
  assumes n2: "2 \<le> n"
  shows "\<exists>w s. run (prog_spinlock_n n) initial_state w = Some s \<and>
      length w > k \<and> \<not> finished (prog_spinlock_n n) s"
proof -
  let ?w = "[0, 0] @ spin_wait_n (Suc k)"
  have "run (prog_spinlock_n n) initial_state ?w = Some (spin_n_held n)"
    by (rule spinlock_n_spin_run[OF n2])
  moreover have "length ?w > k" by (simp add: spin_wait_n_length)
  moreover have "\<not> finished (prog_spinlock_n n) (spin_n_held n)"
    by (rule spinlock_n_held_not_finished[OF n2])
  ultimately show ?thesis by blast
qed

text \<open>
  \<open>spin_n_thread p\<close> — пять шагов процесса \<open>p\<close>: полное исполнение тела спинлока
  без ожидания, когда замок свободен.
\<close>
definition spin_n_thread :: "pid \<Rightarrow> pid list" where
  "spin_n_thread p = [p, p, p, p, p]"

text \<open>
  \<open>spin_n_finish_tail n k\<close> последовательно запускает полное тело процессов
  с номерами от \<open>k\<close> до \<open>n - 1\<close>. Так оставшиеся потоки завершают работу после
  того, как предыдущие уже увеличили счётчик и освободили замок.
\<close>
definition spin_n_finish_tail :: "nat \<Rightarrow> nat \<Rightarrow> pid list" where
  "spin_n_finish_tail n k = concat (map spin_n_thread [k..<n])"

text \<open>
  Если \<open>k\<close> уже не меньше \<open>n\<close>, хвост завершения пуст: запускать больше некого.
\<close>
lemma spin_n_finish_tail_done:
  assumes "n \<le> k"
  shows "spin_n_finish_tail n k = []"
  using assms by (simp add: spin_n_finish_tail_def)

text \<open>
  При \<open>k < n\<close> хвост начинается с полного тела процесса \<open>k\<close> и продолжается
  хвостом со следующего номера. Равенство нужно для индукции по оставшимся
  процессам.
\<close>
lemma spin_n_finish_tail_step:
  assumes "k < n"
  shows "spin_n_finish_tail n k = spin_n_thread k @ spin_n_finish_tail n (Suc k)"
  using assms by (simp add: spin_n_finish_tail_def upt_conv_Cons)

text \<open>
  \<open>spin_n_short_finish n\<close> доводит процесс 0 из критической секции до конца
  тремя шагами, затем последовательно завершает процессы 1, ..., \<open>n - 1\<close>.
  Это завершение без дополнительного ожидания.
\<close>
definition spin_n_short_finish :: "nat \<Rightarrow> pid list" where
  "spin_n_short_finish n = [0, 0, 0] @ spin_n_finish_tail n 1"

text \<open>
  \<open>spin_n_long_finish n m\<close> сначала даёт процессу 0 захватить замок, затем
  крутит процесс 1 \<open>m\<close> оборотов и после этого выполняет короткое завершение.
  Так получается завершённый прогон произвольной длины.
\<close>
definition spin_n_long_finish :: "nat \<Rightarrow> nat \<Rightarrow> pid list" where
  "spin_n_long_finish n m =
     [0, 0] @ spin_wait_n m @ spin_n_short_finish n"

text \<open>
  Длина хвоста завершения равна пяти шагам на каждый оставшийся процесс.
\<close>
lemma spin_n_finish_tail_length:
  "length (spin_n_finish_tail n k) = 5 * (n - k)"
proof (induct "n - k" arbitrary: k)
  case 0
  then have "n \<le> k" by simp
  then show ?case by (simp add: spin_n_finish_tail_done)
next
  case (Suc d)
  then have nk: "k < n" by simp
  have "length (spin_n_finish_tail n k) =
      5 + length (spin_n_finish_tail n (Suc k))"
    using nk by (simp add: spin_n_finish_tail_step spin_n_thread_def)
  moreover have "n - Suc k = d" using Suc.hyps nk by simp
  moreover have "length (spin_n_finish_tail n (Suc k)) = 5 * d"
    using Suc.hyps \<open>n - Suc k = d\<close> by simp
  ultimately show ?case using Suc.hyps by simp
qed

text \<open>
  \<open>spin_n_done n k\<close> — состояние, в котором первые \<open>k\<close> процессов уже закончили
  тело, замок свободен, счётчик равен \<open>k\<close>, а остальные процессы ещё не
  начинали работу. Регистр 1 завершившегося процесса хранит номер этого
  процесса: он прочитал счётчик, когда тот был равен его номеру. Параметр
  \<open>n\<close> в полях не используется и нужен для согласования имён.
\<close>
definition spin_n_done :: "nat \<Rightarrow> nat \<Rightarrow> state" where
  "spin_n_done n k =
     initial_state
       \<lparr> pc_of := (\<lambda>p. if p < k then 5 else 0),
         mem_of := (\<lambda>x. if x = 1 then int k else 0),
         reg_of := (\<lambda>p r. if p < k \<and> r = 0 then 1
                          else if p < k \<and> r = 1 then int p
                          else 0) \<rparr>"

text \<open>
  Если ещё никто не завершился, \<open>spin_n_done n 0\<close> совпадает с начальным
  состоянием.
\<close>
lemma spin_n_done_zero: "spin_n_done n 0 = initial_state"
  by (simp add: spin_n_done_def initial_state_def state_eqI fun_eq_iff)

text \<open>
  Из \<open>spin_n_done n k\<close> полное тело процесса \<open>k\<close> переводит систему в
  \<open>spin_n_done n (Suc k)\<close>, если замок свободен. При \<open>k = 0\<close> свобода замка
  следует из начального состояния. Лемма — шаг последовательного завершения
  потоков.
\<close>
lemma spinlock_n_thread_run:
  assumes n2: "2 \<le> n" and kn: "k < n" and start: "k = 0 \<or> mem_of (spin_n_done n k) 0 = 0"
  shows "run (prog_spinlock_n n) (spin_n_done n k) (spin_n_thread k) =
     Some (spin_n_done n (Suc k))"
proof -
  let ?P = "prog_spinlock_n n"
  let ?s0 = "spin_n_done n k"
  have pc0: "pc_of ?s0 k = 0" using kn by (simp add: spin_n_done_def)
  have mem0: "mem_of ?s0 0 = 0" using start kn by (simp add: spin_n_done_def)
  have cas: "step ?P k ?s0 = Some (exec_op k (Cas 0 0 1 0) ?s0)"
    using kn pc0 by (simp add: spinlock_n_simps spin_n_done_def)
  let ?s1 = "exec_op k (Cas 0 0 1 0) ?s0"
  have s1_pc: "pc_of ?s1 k = 1" using pc0 by simp
  have s1_reg: "reg_of ?s1 k 0 = 1" using mem0 by simp
  have jmp: "step ?P k ?s1 = Some (exec_op k (JumpIfZero 0 0) ?s1)"
    using kn s1_pc by (simp add: spinlock_n_simps spin_n_done_def)
  let ?s2 = "exec_op k (JumpIfZero 0 0) ?s1"
  have s2_pc: "pc_of ?s2 k = 2" using s1_pc s1_reg by simp
  have rd: "step ?P k ?s2 = Some (exec_op k (Read 1 1) ?s2)"
    using kn s2_pc by (simp add: spinlock_n_simps spin_n_done_def)
  let ?s3 = "exec_op k (Read 1 1) ?s2"
  have s3_pc: "pc_of ?s3 k = 3" using s2_pc by simp
  have add: "step ?P k ?s3 = Some (exec_op k (WriteRegAdd 1 1 1) ?s3)"
    using kn s3_pc by (simp add: spinlock_n_simps spin_n_done_def)
  let ?s4 = "exec_op k (WriteRegAdd 1 1 1) ?s3"
  have s4_pc: "pc_of ?s4 k = 4" using s3_pc by simp
  have unl: "step ?P k ?s4 = Some (exec_op k (WriteConst 0 0) ?s4)"
    using kn s4_pc by (simp add: spinlock_n_simps spin_n_done_def)
  have state_eq: "exec_op k (WriteConst 0 0) ?s4 = spin_n_done n (Suc k)"
  proof (rule state_eqI)
    show "pc_of (exec_op k (WriteConst 0 0) ?s4) = pc_of (spin_n_done n (Suc k))"
    proof (rule ext)
      fix p
      show "pc_of (exec_op k (WriteConst 0 0) ?s4) p = pc_of (spin_n_done n (Suc k)) p"
      proof (cases "p = k")
        case True
        then show ?thesis using s4_pc by (simp add: spin_n_done_def)
      next
        case False
        then show ?thesis by (auto simp: spin_n_done_def initial_state_def)
      qed
    qed
    show "mem_of (exec_op k (WriteConst 0 0) ?s4) = mem_of (spin_n_done n (Suc k))"
    proof (rule ext)
      fix x
      show "mem_of (exec_op k (WriteConst 0 0) ?s4) x = mem_of (spin_n_done n (Suc k)) x"
      proof (cases "x = 0")
        case True
        then show ?thesis by (simp add: spin_n_done_def)
      next
        case False
        show ?thesis
        proof (cases "x = 1")
          case True
          have "mem_of ?s3 1 = int k" using kn by (simp add: spin_n_done_def)
          moreover have "reg_of ?s3 k 1 = int k"
            using kn s2_pc by (simp add: spin_n_done_def)
          ultimately show ?thesis using True by (simp add: spin_n_done_def)
        next
          case False
          then show ?thesis using \<open>x \<noteq> 0\<close> by (simp add: spin_n_done_def)
        qed
      qed
    qed
    show "reg_of (exec_op k (WriteConst 0 0) ?s4) = reg_of (spin_n_done n (Suc k))"
    proof (rule ext)
      fix p
      show "reg_of (exec_op k (WriteConst 0 0) ?s4) p =
          reg_of (spin_n_done n (Suc k)) p"
      proof (rule ext)
        fix r
        show "reg_of (exec_op k (WriteConst 0 0) ?s4) p r =
            reg_of (spin_n_done n (Suc k)) p r"
        proof (cases "p = k")
          case True
          show ?thesis
          proof (cases "r = 0")
            case True
            then show ?thesis using \<open>p = k\<close> s1_reg by (simp add: spin_n_done_def)
          next
            case False
            show ?thesis
            proof (cases "r = 1")
              case True
              have "reg_of ?s3 k 1 = int k" using kn by (simp add: spin_n_done_def)
              then show ?thesis using \<open>p = k\<close> True by (simp add: spin_n_done_def)
            next
              case False
              then show ?thesis using \<open>p = k\<close> \<open>r \<noteq> 0\<close>
                by (simp add: spin_n_done_def initial_state_def)
            qed
          qed
        next
          case False
          then show ?thesis by (auto simp: spin_n_done_def initial_state_def)
        qed
      qed
    qed
    show "owner_of (exec_op k (WriteConst 0 0) ?s4) = owner_of (spin_n_done n (Suc k))"
      by (simp add: spin_n_done_def initial_state_def)
  qed
  show ?thesis
    using cas jmp rd add unl state_eq by (simp add: spin_n_thread_def)
qed

text \<open>
  Вспомогательная индукция: если осталось \<open>m\<close> процессов, хвост завершения
  из \<open>spin_n_done n k\<close> доводит систему до \<open>spin_n_done n n\<close>. Параметр \<open>m\<close>
  делает индукцию обычной индукцией по натуральному числу.
\<close>
lemma spinlock_n_finish_tail_run_aux:
  assumes n2: "2 \<le> n"
  shows "n - k = m \<Longrightarrow> k \<le> n \<Longrightarrow>
     run (prog_spinlock_n n) (spin_n_done n k) (spin_n_finish_tail n k) =
       Some (spin_n_done n n)"
proof (induct m arbitrary: k)
  case 0
  have diff0: "n - k = 0" using 0 by blast
  have kn0: "k \<le> n" using 0 by blast
  have nk: "n \<le> k" using diff0 kn0 by simp
  have keq: "k = n" using nk kn0 by simp
  show ?case using keq nk by (simp add: spin_n_finish_tail_done)
next
  case (Suc m)
  have kn0: "k \<le> n" using Suc.prems(2) by simp
  have diff: "n - k = Suc m" using Suc.prems(1) by simp
  have k_lt: "k < n" using diff kn0 by simp
  have start: "k = 0 \<or> mem_of (spin_n_done n k) 0 = 0"
    by (simp add: spin_n_done_def)
  have one: "run (prog_spinlock_n n) (spin_n_done n k) (spin_n_thread k) =
      Some (spin_n_done n (Suc k))"
    by (rule spinlock_n_thread_run[OF n2 k_lt start])
  have rest_diff: "n - Suc k = m" using diff by simp
  have rest_le: "Suc k \<le> n" using k_lt by simp
  have rest: "run (prog_spinlock_n n) (spin_n_done n (Suc k))
      (spin_n_finish_tail n (Suc k)) = Some (spin_n_done n n)"
    by (rule Suc.hyps[OF rest_diff rest_le])
  have assoc: "spin_n_finish_tail n k =
      spin_n_thread k @ spin_n_finish_tail n (Suc k)"
    by (rule spin_n_finish_tail_step[OF k_lt])
  have "run (prog_spinlock_n n) (spin_n_done n k) (spin_n_finish_tail n k) =
      (case run (prog_spinlock_n n) (spin_n_done n k) (spin_n_thread k) of
         None \<Rightarrow> None
       | Some s' \<Rightarrow> run (prog_spinlock_n n) s' (spin_n_finish_tail n (Suc k)))"
    unfolding assoc by (rule run_append)
  then show ?case using one rest by simp
qed

text \<open>
  Хвост завершения из \<open>spin_n_done n k\<close> при \<open>k \<le> n\<close> приводит к состоянию,
  где все \<open>n\<close> процессов закончили работу.
\<close>
lemma spinlock_n_finish_tail_run:
  assumes n2: "2 \<le> n" and kn: "k \<le> n"
  shows "run (prog_spinlock_n n) (spin_n_done n k) (spin_n_finish_tail n k) =
     Some (spin_n_done n n)"
  by (rule spinlock_n_finish_tail_run_aux[OF n2 _ kn]) simp

text \<open>
  Короткое завершение из \<open>spin_n_held n\<close> доводит все процессы до конца:
  процесс 0 заканчивает критическую секцию, затем остальные потоки
  отрабатывают по очереди.
\<close>
lemma spinlock_n_short_finish_run:
  assumes n2: "2 \<le> n"
  shows "run (prog_spinlock_n n) (spin_n_held n) (spin_n_short_finish n) =
     Some (spin_n_done n n)"
proof -
  have n0: "0 < n" using n2 by simp
  have held_eq: "spin_n_held n =
      exec_op 0 (JumpIfZero 0 0) (exec_op 0 (Cas 0 0 1 0) initial_state)"
  proof -
    have "run (prog_spinlock_n n) initial_state [0, 0] = Some (spin_n_held n)"
      by (rule spinlock_n_acquire_run[OF n2])
    moreover have "run (prog_spinlock_n n) initial_state [0, 0] =
        Some (exec_op 0 (JumpIfZero 0 0) (exec_op 0 (Cas 0 0 1 0) initial_state))"
    proof -
      have cas: "step (prog_spinlock_n n) 0 initial_state =
          Some (exec_op 0 (Cas 0 0 1 0) initial_state)"
        using n0 by (simp add: spinlock_n_simps)
      let ?s1 = "exec_op 0 (Cas 0 0 1 0) initial_state"
      have s1_pc: "pc_of ?s1 0 = 1" by (simp add: initial_state_def)
      have jmp: "step (prog_spinlock_n n) 0 ?s1 =
          Some (exec_op 0 (JumpIfZero 0 0) ?s1)"
        using n0 s1_pc by (simp add: spinlock_n_simps)
      show ?thesis using cas jmp by simp
    qed
    ultimately show ?thesis by simp
  qed
  have done0: "spin_n_done n 0 = initial_state" by (rule spin_n_done_zero)
  have first: "run (prog_spinlock_n n) (spin_n_done n 0) (spin_n_thread 0) =
      Some (spin_n_done n 1)"
  proof -
    have start0: "(0::nat) = 0 \<or> mem_of (spin_n_done n 0) 0 = 0"
      by (rule disjI1) simp
    have "run (prog_spinlock_n n) (spin_n_done n 0) (spin_n_thread 0) =
        Some (spin_n_done n (Suc 0))"
      by (rule spinlock_n_thread_run[OF n2 n0 start0])
    then show ?thesis by simp
  qed
  have acq_done: "run (prog_spinlock_n n) (spin_n_held n) [0, 0, 0] =
      Some (spin_n_done n 1)"
  proof -
    have full: "run (prog_spinlock_n n) initial_state (spin_n_thread 0) =
        Some (spin_n_done n 1)"
      using first done0 by simp
    have assoc: "spin_n_thread 0 = [0, 0] @ [0, 0, 0]" by (simp add: spin_n_thread_def)
    have "run (prog_spinlock_n n) initial_state (spin_n_thread 0) =
        (case run (prog_spinlock_n n) initial_state [0, 0] of
           None \<Rightarrow> None
         | Some s' \<Rightarrow> run (prog_spinlock_n n) s' [0, 0, 0])"
      unfolding assoc by (rule run_append)
    then show ?thesis
      using full spinlock_n_acquire_run[OF n2] by simp
  qed
  have rest: "run (prog_spinlock_n n) (spin_n_done n 1) (spin_n_finish_tail n 1) =
      Some (spin_n_done n n)"
    by (rule spinlock_n_finish_tail_run[OF n2]) (use n2 in simp)
  have assoc: "spin_n_short_finish n = [0, 0, 0] @ spin_n_finish_tail n 1"
    by (simp add: spin_n_short_finish_def)
  have "run (prog_spinlock_n n) (spin_n_held n) (spin_n_short_finish n) =
      (case run (prog_spinlock_n n) (spin_n_held n) [0, 0, 0] of
         None \<Rightarrow> None
       | Some s' \<Rightarrow> run (prog_spinlock_n n) s' (spin_n_finish_tail n 1))"
    unfolding assoc by (rule run_append)
  then show ?thesis using acq_done rest by simp
qed

text \<open>
  Состояние \<open>spin_n_done n n\<close> завершено: каждый процесс программы стоит в
  конце тела.
\<close>
lemma spin_n_done_finished:
  "finished (prog_spinlock_n n) (spin_n_done n n)"
proof (unfold finished_def, intro allI impI)
  fix p
  assume "p < n_procs (prog_spinlock_n n)"
  then have pn: "p < n" by (simp add: prog_spinlock_n_def)
  then have "pc_of (spin_n_done n n) p = 5" by (simp add: spin_n_done_def)
  moreover have "length (code (prog_spinlock_n n) p) = 5"
    using pn by (simp add: prog_spinlock_n_def spinlock_body_def)
  ultimately show "pc_of (spin_n_done n n) p = length (code (prog_spinlock_n n) p)"
    by simp
qed

text \<open>
  В \<open>spin_n_done n n\<close> счётчик равен \<open>n\<close>: каждый из \<open>n\<close> процессов увеличил его
  один раз.
\<close>
lemma spin_n_done_counter:
  "mem_of (spin_n_done n n) 1 = int n"
  by (simp add: spin_n_done_def)

text \<open>
  Длинный завершающий прогон из начального состояния приходит в
  \<open>spin_n_done n n\<close>: сначала захват и ожидание, затем короткое завершение.
\<close>
lemma spinlock_n_long_finish_run:
  assumes n2: "2 \<le> n"
  shows "run (prog_spinlock_n n) initial_state (spin_n_long_finish n m) =
     Some (spin_n_done n n)"
proof -
  have spin: "run (prog_spinlock_n n) initial_state ([0, 0] @ spin_wait_n m) =
      Some (spin_n_held n)"
    by (rule spinlock_n_spin_run[OF n2])
  have fin: "run (prog_spinlock_n n) (spin_n_held n) (spin_n_short_finish n) =
      Some (spin_n_done n n)"
    by (rule spinlock_n_short_finish_run[OF n2])
  have assoc: "spin_n_long_finish n m =
      ([0, 0] @ spin_wait_n m) @ spin_n_short_finish n"
    by (simp add: spin_n_long_finish_def)
  have "run (prog_spinlock_n n) initial_state (spin_n_long_finish n m) =
      (case run (prog_spinlock_n n) initial_state ([0, 0] @ spin_wait_n m) of
         None \<Rightarrow> None
       | Some s' \<Rightarrow> run (prog_spinlock_n n) s' (spin_n_short_finish n))"
    unfolding assoc by (rule run_append)
  then show ?thesis using spin fin by simp
qed

text \<open>
  Длина длинного завершающего прогона равна \<open>5 * n + 2 * m\<close>: пять шагов на
  каждый поток и два шага на каждый оборот ожидания. Процесс 0 в коротком
  завершении делает только три шага, потому что два шага захвата уже учтены
  в начале прогона.
\<close>
lemma spin_n_long_finish_length:
  assumes n2: "2 \<le> n"
  shows "length (spin_n_long_finish n m) = 5 * n + 2 * m"
proof -
  have tail: "length (spin_n_finish_tail n 1) = 5 * (n - 1)"
    by (rule spin_n_finish_tail_length)
  have "length (spin_n_short_finish n) = 3 + 5 * (n - 1)"
    using tail by (simp add: spin_n_short_finish_def)
  moreover have "3 + 5 * (n - 1) = 5 * n - 2" using n2 by simp
  moreover have "length ([0, 0] @ spin_wait_n m) = 2 + 2 * m"
    by (simp add: spin_wait_n_length)
  ultimately show ?thesis
    using n2 by (simp add: spin_n_long_finish_def)
qed

text \<open>
  При \<open>n \<ge> 2\<close> для любой границы \<open>k\<close> есть завершённый прогон длиннее \<open>k\<close>,
  и в его конце счётчик равен \<open>n\<close>.
\<close>
theorem spinlock_n_finished_runs_unbounded:
  assumes n2: "2 \<le> n"
  shows "\<exists>w s. run (prog_spinlock_n n) initial_state w = Some s \<and>
      finished (prog_spinlock_n n) s \<and> length w > k \<and> mem_of s 1 = int n"
proof -
  let ?w = "spin_n_long_finish n (Suc k)"
  have run: "run (prog_spinlock_n n) initial_state ?w = Some (spin_n_done n n)"
    by (rule spinlock_n_long_finish_run[OF n2])
  have fin: "finished (prog_spinlock_n n) (spin_n_done n n)"
    by (rule spin_n_done_finished)
  have len: "length ?w > k"
  proof -
    have "length ?w = 5 * n + 2 * Suc k"
      by (rule spin_n_long_finish_length[OF n2])
    then show ?thesis using n2 by simp
  qed
  have mem: "mem_of (spin_n_done n n) 1 = int n" by (rule spin_n_done_counter)
  show ?thesis using run fin len mem by blast
qed

text \<open>
  При \<open>n \<ge> 2\<close> фиксированная граница \<open>max_steps\<close> пропускает некоторый
  завершённый прогон спинлока из \<open>n\<close> потоков. Как и выше, \<open>max_steps\<close> —
  произвольное натуральное число в формулировке теоремы.
\<close>
theorem max_steps_misses_spinlock_n_finish:
  assumes n2: "2 \<le> n"
  shows "\<exists>w s. run (prog_spinlock_n n) initial_state w = Some s \<and>
      finished (prog_spinlock_n n) s \<and> length w > max_steps"
  using spinlock_n_finished_runs_unbounded[OF n2, where k = max_steps] by blast

text \<open>
  Следствие для двух потоков: незавершённые прогоны \<open>prog_spinlock\<close> бывают
  сколь угодно длинными.
\<close>
corollary spinlock_unfinished_runs_unbounded_n:
  "\<exists>w s. run prog_spinlock initial_state w = Some s \<and>
      length w > k \<and> \<not> finished prog_spinlock s"
  using spinlock_n_unfinished_runs_unbounded[of 2 k] prog_spinlock_n_eq by simp

text \<open>
  Следствие для двух потоков: завершённые прогоны \<open>prog_spinlock\<close> бывают
  сколь угодно длинными, и в конце счётчик равен двум.
\<close>
corollary spinlock_finished_runs_unbounded_n:
  "\<exists>w s. run prog_spinlock initial_state w = Some s \<and>
      finished prog_spinlock s \<and> length w > k \<and> mem_of s 1 = 2"
proof -
  obtain w s where run: "run (prog_spinlock_n 2) initial_state w = Some s"
    and fin: "finished (prog_spinlock_n 2) s"
    and len: "length w > k"
    and mem: "mem_of s 1 = int 2"
    using spinlock_n_finished_runs_unbounded[of 2 k] by auto
  show ?thesis using run fin len mem prog_spinlock_n_eq by auto
qed

section \<open>Цикл из \<open>n\<close> мьютексов\<close>

text \<open>
  \<open>prog_mutex_cycle n\<close> — \<open>n\<close> процессов и \<open>n\<close> мьютексов. Процесс \<open>p\<close> сначала
  захватывает мьютекс \<open>p\<close>, затем мьютекс \<open>(p + 1) mod n\<close>. Если каждый успел
  взять свой первый мьютекс, все ждут следующий и возникает цикл ожидания.
\<close>
definition prog_mutex_cycle :: "nat \<Rightarrow> program" where
  "prog_mutex_cycle n =
     \<lparr> n_procs = n,
       n_vars = 0,
       n_regs = 0,
       n_mutexes = n,
       code = (\<lambda>p. if p < n
                   then [Lock p, Lock ((p + 1) mod n),
                         Unlock ((p + 1) mod n), Unlock p]
                   else []) \<rparr>"

text \<open>
  Двухпоточная взаимная блокировка совпадает с циклом при \<open>n = 2\<close>: процесс 0
  берёт мьютексы 0 и 1, процесс 1 — мьютексы 1 и 0.
\<close>
lemma prog_mutex_cycle_eq: "prog_mutex_deadlock = prog_mutex_cycle 2"
proof -
  have code_eq: "code prog_mutex_deadlock = code (prog_mutex_cycle 2)"
  proof (rule ext)
    fix p
    show "code prog_mutex_deadlock p = code (prog_mutex_cycle 2) p"
    proof (cases "p = 0")
      case True
      then show ?thesis by (simp add: prog_mutex_deadlock_def prog_mutex_cycle_def)
    next
      case False
      show ?thesis
      proof (cases "p = 1")
        case True
        then show ?thesis by (simp add: prog_mutex_deadlock_def prog_mutex_cycle_def)
      next
        case False
        then show ?thesis using \<open>p \<noteq> 0\<close>
          by (simp add: prog_mutex_deadlock_def prog_mutex_cycle_def)
      qed
    qed
  qed
  show ?thesis
    using code_eq by (simp add: prog_mutex_deadlock_def prog_mutex_cycle_def)
qed

text \<open>
  При положительном \<open>n\<close> программа цикла корректна: каждый процесс использует
  только мьютексы с номерами меньше \<open>n\<close>.
\<close>
lemma prog_mutex_cycle_wf:
  assumes "0 < n"
  shows "program_wf (prog_mutex_cycle n)"
  using assms
  unfolding program_wf_def prog_mutex_cycle_def op_wf_def
  by auto

text \<open>
  \<open>cycle_locked n k\<close> — состояние, в котором первые \<open>k\<close> процессов уже взяли
  свой первый мьютекс и стоят на втором захвате, а мьютекс \<open>m < k\<close> принадлежит
  процессу \<open>m\<close>. При \<open>k = n\<close> это состояние тупика.
\<close>
definition cycle_locked :: "nat \<Rightarrow> nat \<Rightarrow> state" where
  "cycle_locked n k =
     initial_state
       \<lparr> pc_of := (\<lambda>p. if p < k then 1 else 0),
         owner_of := (\<lambda>m. if m < k then Some m else None) \<rparr>"

text \<open>
  Если ещё никто не захватил мьютекс, \<open>cycle_locked n 0\<close> совпадает с
  начальным состоянием.
\<close>
lemma cycle_locked_zero: "cycle_locked n 0 = initial_state"
  by (simp add: cycle_locked_def initial_state_def state_eqI fun_eq_iff)

text \<open>
  Из \<open>cycle_locked n k\<close> процесс \<open>k\<close> может взять свободный мьютекс \<open>k\<close> и
  перевести систему в \<open>cycle_locked n (Suc k)\<close>. Так строится прогон, в
  котором каждый процесс берёт свой первый мьютекс.
\<close>
lemma mutex_cycle_step:
  assumes n1: "0 < n" and kn: "k < n"
  shows "step (prog_mutex_cycle n) k (cycle_locked n k) =
     Some (cycle_locked n (Suc k))"
proof -
  have pc: "pc_of (cycle_locked n k) k = 0" using kn by (simp add: cycle_locked_def)
  have own: "owner_of (cycle_locked n k) k = None" using kn by (simp add: cycle_locked_def)
  have code: "code (prog_mutex_cycle n) k =
      [Lock k, Lock ((k + 1) mod n), Unlock ((k + 1) mod n), Unlock k]"
    using kn by (simp add: prog_mutex_cycle_def)
  have nxt: "next_op (prog_mutex_cycle n) k (cycle_locked n k) = Some (Lock k)"
    using kn pc code by (simp add: next_op_def prog_mutex_cycle_def)
  have en: "enabled_op (prog_mutex_cycle n) k (Lock k) (cycle_locked n k)"
    using kn own n1 by (simp add: prog_mutex_cycle_def op_wf_def)
  have step: "step (prog_mutex_cycle n) k (cycle_locked n k) =
      Some (exec_op k (Lock k) (cycle_locked n k))"
    using nxt en by (simp add: step_def)
  have state_eq: "exec_op k (Lock k) (cycle_locked n k) = cycle_locked n (Suc k)"
  proof (rule state_eqI)
    show "pc_of (exec_op k (Lock k) (cycle_locked n k)) =
        pc_of (cycle_locked n (Suc k))"
    proof (rule ext)
      fix p
      show "pc_of (exec_op k (Lock k) (cycle_locked n k)) p =
          pc_of (cycle_locked n (Suc k)) p"
      proof (cases "p = k")
        case True
        then show ?thesis using pc by (simp add: cycle_locked_def)
      next
        case False
        then show ?thesis by (auto simp: cycle_locked_def initial_state_def)
      qed
    qed
    show "mem_of (exec_op k (Lock k) (cycle_locked n k)) =
        mem_of (cycle_locked n (Suc k))"
      by (simp add: cycle_locked_def initial_state_def)
    show "reg_of (exec_op k (Lock k) (cycle_locked n k)) =
        reg_of (cycle_locked n (Suc k))"
      by (simp add: cycle_locked_def initial_state_def)
    show "owner_of (exec_op k (Lock k) (cycle_locked n k)) =
        owner_of (cycle_locked n (Suc k))"
    proof (rule ext)
      fix m
      show "owner_of (exec_op k (Lock k) (cycle_locked n k)) m =
          owner_of (cycle_locked n (Suc k)) m"
      proof (cases "m = k")
        case True
        then show ?thesis by (simp add: cycle_locked_def)
      next
        case False
        then show ?thesis by (auto simp: cycle_locked_def initial_state_def)
      qed
    qed
  qed
  show ?thesis using step state_eq by simp
qed

text \<open>
  Прогон \<open>[0..<k]\<close> из начального состояния приходит в \<open>cycle_locked n k\<close>:
  процессы 0, ..., \<open>k - 1\<close> по очереди берут свой первый мьютекс.
\<close>
lemma mutex_cycle_run:
  assumes n1: "0 < n" and kn: "k \<le> n"
  shows "run (prog_mutex_cycle n) initial_state [0..<k] = Some (cycle_locked n k)"
  using kn
proof (induct k)
  case 0
  then show ?case using cycle_locked_zero by simp
next
  case (Suc k)
  then have k_lt: "k < n" by simp
  have pref: "run (prog_mutex_cycle n) initial_state [0..<k] =
      Some (cycle_locked n k)"
    using Suc.hyps Suc.prems by simp
  have step: "step (prog_mutex_cycle n) k (cycle_locked n k) =
      Some (cycle_locked n (Suc k))"
    by (rule mutex_cycle_step[OF n1 k_lt])
  have assoc: "[0..<Suc k] = [0..<k] @ [k]" by simp
  have "run (prog_mutex_cycle n) initial_state [0..<Suc k] =
      (case run (prog_mutex_cycle n) initial_state [0..<k] of
         None \<Rightarrow> None
       | Some s' \<Rightarrow> step (prog_mutex_cycle n) k s')"
    unfolding assoc run_append by (simp add: run_snoc split: option.splits)
  then show ?case using pref step by simp
qed

text \<open>
  В \<open>cycle_locked n n\<close> процесс \<open>p\<close> не разрешён: он уже держит мьютекс \<open>p\<close> и
  ждёт мьютекс \<open>(p + 1) mod n\<close>, которым владеет следующий процесс. Условие
  \<open>n \<ge> 2\<close> нужно, чтобы следующий номер отличался от текущего.
\<close>
lemma mutex_cycle_not_enabled:
  assumes n2: "2 \<le> n" and pn: "p < n"
  shows "\<not> enabled (prog_mutex_cycle n) p (cycle_locked n n)"
proof -
  have pc: "pc_of (cycle_locked n n) p = 1" using pn by (simp add: cycle_locked_def)
  have nxt: "next_op (prog_mutex_cycle n) p (cycle_locked n n) =
      Some (Lock ((p + 1) mod n))"
    using pn pc by (simp add: next_op_def prog_mutex_cycle_def)
  have owner: "owner_of (cycle_locked n n) ((p + 1) mod n) =
      Some ((p + 1) mod n)"
  proof -
    have "(p + 1) mod n < n" using n2 by simp
    then show ?thesis by (simp add: cycle_locked_def)
  qed
  have "\<not> enabled_op (prog_mutex_cycle n) p (Lock ((p + 1) mod n))
      (cycle_locked n n)"
    using owner by simp
  then show ?thesis using nxt by (simp add: enabled_def)
qed

text \<open>
  Состояние \<open>cycle_locked n n\<close> не завершено: процессы стоят на втором захвате,
  а не в конце кода.
\<close>
lemma mutex_cycle_not_finished:
  assumes n1: "0 < n"
  shows "\<not> finished (prog_mutex_cycle n) (cycle_locked n n)"
proof -
  have "pc_of (cycle_locked n n) 0 = 1" using n1 by (simp add: cycle_locked_def)
  moreover have "length (code (prog_mutex_cycle n) 0) = 4"
    using n1 by (simp add: prog_mutex_cycle_def)
  ultimately have "pc_of (cycle_locked n n) 0 \<noteq>
      length (code (prog_mutex_cycle n) 0)"
    by simp
  moreover have "0 < n_procs (prog_mutex_cycle n)"
    using n1 by (simp add: prog_mutex_cycle_def)
  ultimately show ?thesis by (auto simp: finished_def)
qed

text \<open>
  При \<open>n \<ge> 2\<close> прогон \<open>[0..<n]\<close> достигает тупика: ни один процесс не разрешён,
  и состояние не завершено. Каждый процесс держит свой первый мьютекс и ждёт
  мьютекс соседа.
\<close>
theorem mutex_cycle_deadlock_reached:
  assumes n2: "2 \<le> n"
  shows "\<exists>s. run (prog_mutex_cycle n) initial_state [0..<n] = Some s \<and>
      (\<forall>p < n. \<not> enabled (prog_mutex_cycle n) p s) \<and>
      \<not> finished (prog_mutex_cycle n) s"
proof -
  have n1: "0 < n" using n2 by simp
  have run: "run (prog_mutex_cycle n) initial_state [0..<n] =
      Some (cycle_locked n n)"
    by (rule mutex_cycle_run[OF n1]) simp
  have en: "\<forall>p < n. \<not> enabled (prog_mutex_cycle n) p (cycle_locked n n)"
    using mutex_cycle_not_enabled[OF n2] by simp
  have fin: "\<not> finished (prog_mutex_cycle n) (cycle_locked n n)"
    by (rule mutex_cycle_not_finished[OF n1])
  show ?thesis using run en fin by blast
qed

text \<open>
  Следствие для двух потоков: прогон \<open>[0, 1]\<close> программы
  \<open>prog_mutex_deadlock\<close> достигает тупика. Это то же утверждение, что
  \<open>mutex_deadlock_reached\<close>, полученное из цикла при \<open>n = 2\<close>.
\<close>
corollary mutex_deadlock_reached_n:
  "\<exists>s. run prog_mutex_deadlock initial_state [0, 1] = Some s \<and>
      \<not> enabled prog_mutex_deadlock 0 s \<and>
      \<not> enabled prog_mutex_deadlock 1 s \<and>
      \<not> finished prog_mutex_deadlock s"
proof -
  have "[0..<2] = [0, 1]" by (simp add: upt_conv_Cons)
  then obtain s where run: "run (prog_mutex_cycle 2) initial_state [0, 1] = Some s"
    and en: "\<forall>p < 2. \<not> enabled (prog_mutex_cycle 2) p s"
    and fin: "\<not> finished (prog_mutex_cycle 2) s"
    using mutex_cycle_deadlock_reached[of 2] by auto
  show ?thesis using run en fin prog_mutex_cycle_eq by auto
qed

end
