theory Opdr_Export_Z
  imports Codegen_Z Opdr_Tso Opdr_Independence
begin

text \<open>
  Export the specification layer of the checker to Z:
  language predicates, sequential-consistency step, independence,
  and the TSO step.
\<close>

text \<open>
  Эта теория не вводит новых определений. Она вызывает цель кода \<open>Z\<close> из
  \<open>Codegen_Z\<close> и печатает спецификационный слой проверщика в файл
  \<open>docs/z/opdr.zed\<close>: предикаты языка, шаг последовательной согласованности,
  независимость операций и шаг TSO. Доказательства покрытия в Z не выгружаются.
\<close>

text \<open>
  Команда \<open>export_code\<close> перечисляет константы, которые сериализатор \<open>Z\<close>
  должен напечатать. В список входят корректность операции, начальные
  состояния, разрешённость и исполнение шага SC, конфликт и независимость,
  а также чтение, сброс буфера и шаг модели TSO.
\<close>
export_code
  resource_of is_write op_wf
  initial_state next_op enabled_op enabled exec_op step
  conflict independent_ops independent_steps
  initial_tso_state tso_next_op tso_read tso_enabled_op tso_enabled
  tso_exec_op tso_flush tso_step
  in Z module_name Opdr file "../docs/z/opdr.zed"

end
