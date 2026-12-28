theory Opdr_TsoExamples
  imports Opdr_Tso
begin

text \<open>
  Executable checks that the formal TSO semantics matches the checker on
  the three regression programs: store buffering, forwarding of a local
  write, and message passing.
\<close>

text \<open>
  Файл содержит три короткие программы TSO и проверяемые исполнения.
  Сначала задаются программы буферизации записи, пересылки собственной
  записи и передачи сообщения. Затем леммы подтверждают, что формальная
  семантика допускает выбранные последовательности акторов и даёт
  ожидаемые значения регистров. Эти проверки связывают модель с
  регрессионными примерами проверщика.
\<close>

text \<open>
  Программа буферизации записи: два процесса, две переменные и один
  регистр. Процесс 0 пишет 1 в переменную 0 и читает переменную 1;
  процесс 1 пишет 1 в переменную 1 и читает переменную 0. Программа
  нужна, чтобы воспроизвести классический исход TSO, при котором оба
  чтения видят начальный ноль.
\<close>

definition prog_tso_sb :: program where
  "prog_tso_sb =
     \<lparr> n_procs = 2,
       n_vars = 2,
       n_regs = 1,
       n_mutexes = 0,
       code = (\<lambda>p. if p = 0 then [WriteConst 0 1, Read 1 0]
                   else if p = 1 then [WriteConst 1 1, Read 0 0]
                   else []) \<rparr>"

text \<open>
  Программа из одного процесса: запись константы 1 в переменную 0 и
  последующее чтение той же переменной в регистр 0. Она нужна, чтобы
  проверить пересылку значения из локального буфера записи.
\<close>

definition prog_tso_forward :: program where
  "prog_tso_forward =
     \<lparr> n_procs = 1,
       n_vars = 1,
       n_regs = 1,
       n_mutexes = 0,
       code = (\<lambda>p. if p = 0 then [WriteConst 0 1, Read 0 0] else []) \<rparr>"

text \<open>
  Программа передачи сообщения: процесс 0 пишет данные в переменную 0
  и флаг в переменную 1; процесс 1 читает флаг, затем данные. Она нужна,
  чтобы проверить, что после сброса буферов наблюдение флага сочетается
  с видимостью данных.
\<close>

definition prog_tso_mp :: program where
  "prog_tso_mp =
     \<lparr> n_procs = 2,
       n_vars = 2,
       n_regs = 2,
       n_mutexes = 0,
       code = (\<lambda>p. if p = 0 then [WriteConst 0 1, WriteConst 1 1]
                   else if p = 1 then [Read 1 0, Read 0 1]
                   else []) \<rparr>"

text \<open>
  Последовательность шагов процессов и сбросов буферов программы
  \<open>prog_tso_sb\<close> исполнима из начального состояния. Лемма даёт
  предусловие для последующей проверки регистров на этом исполнении.
\<close>

lemma tso_sb_run:
  "tso_run prog_tso_sb initial_tso_state
      [AProc 0, AProc 1, AProc 0, AProc 1, AFlush 0, AFlush 1] \<noteq> None"
  by (simp add: prog_tso_sb_def initial_tso_state_def tso_step_def tso_next_op_def
        tso_enabled_op.simps op_wf_def tso_flush_def tso_read_def)

text \<open>
  На исполнении \<open>tso_sb_run\<close> оба регистра чтения равны нулю. Это
  характерный исход TSO для буферизации записи: каждое чтение видит
  память до сброса чужой записи.
\<close>

lemma tso_sb_both_zero:
  "treg_of (the (tso_run prog_tso_sb initial_tso_state
      [AProc 0, AProc 1, AProc 0, AProc 1, AFlush 0, AFlush 1])) 0 0 = 0 \<and>
   treg_of (the (tso_run prog_tso_sb initial_tso_state
      [AProc 0, AProc 1, AProc 0, AProc 1, AFlush 0, AFlush 1])) 1 0 = 0"
  by (simp add: prog_tso_sb_def initial_tso_state_def tso_step_def tso_next_op_def
        tso_enabled_op.simps op_wf_def tso_flush_def tso_read_def)

text \<open>
  После записи, чтения и сброса буфера в \<open>prog_tso_forward\<close> регистр
  равен 1. Лемма фиксирует, что чтение берёт значение из собственного
  буфера процесса.
\<close>

lemma tso_forward_sees_own_write:
  "treg_of (the (tso_run prog_tso_forward initial_tso_state
      [AProc 0, AProc 0, AFlush 0])) 0 0 = 1"
  by (simp add: prog_tso_forward_def initial_tso_state_def tso_step_def tso_next_op_def
        tso_enabled_op.simps op_wf_def tso_flush_def tso_read_def)

text \<open>
  На выбранном исполнении \<open>prog_tso_mp\<close> читатель видит и флаг, и
  данные равными 1. Лемма проверяет порядок записей процесса 0 и
  сбросов его буфера перед чтениями процесса 1.
\<close>

lemma tso_mp_observed_flag_sees_data:
  "treg_of (the (tso_run prog_tso_mp initial_tso_state
      [AProc 0, AProc 0, AFlush 0, AFlush 0, AProc 1, AProc 1])) 1 0 = 1 \<and>
   treg_of (the (tso_run prog_tso_mp initial_tso_state
      [AProc 0, AProc 0, AFlush 0, AFlush 0, AProc 1, AProc 1])) 1 1 = 1"
  by (simp add: prog_tso_mp_def initial_tso_state_def tso_step_def tso_next_op_def
        tso_enabled_op.simps op_wf_def tso_flush_def tso_read_def)

end
