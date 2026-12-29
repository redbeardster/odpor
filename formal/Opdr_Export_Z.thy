theory Opdr_Export_Z
  imports Codegen_Z Opdr_Code
begin

text \<open>
  Export the specification layer of the checker to Z:
  language predicates, sequential-consistency step, independence,
  and the TSO step.
\<close>

text \<open>
  Эта теория не вводит новых определений. Она вызывает цель кода \<open>Z\<close> из
  \<open>Codegen_Z\<close> и печатает в файл \<open>docs/z/opdr.zed\<close> спецификационный слой
  проверщика и исполнимые циклы \<open>code_search\<close> и \<open>tso_code_search\<close>.
  Доказательства покрытия в Z не выгружаются. Из этой записи синтезируется
  код проверщика на Rust.
\<close>

text \<open>
  Команда \<open>export_code\<close> перечисляет константы, которые сериализатор \<open>Z\<close>
  должен напечатать. В список входят корректность операции, начальные
  состояния, разрешённость и исполнение шага SC, конфликт и независимость,
  чтение, сброс буфера и шаг модели TSO, а также исполнимые поиски
  \<open>code_search\<close> и \<open>tso_code_search\<close>.
\<close>
export_code
  resource_of is_write op_wf
  initial_state next_op enabled_op enabled exec_op step run
  conflict independent_ops independent_steps
  initial_tso_state tso_next_op tso_read tso_enabled_op tso_enabled
  tso_exec_op tso_flush tso_step tso_run
  terminal_exec finished_exec tso_terminal_exec tso_finished_exec
  code_search tso_code_search
  in Z module_name Opdr file "../docs/z/opdr.zed"

end
