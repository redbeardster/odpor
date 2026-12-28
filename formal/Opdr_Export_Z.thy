theory Opdr_Export_Z
  imports Codegen_Z Opdr_Tso Opdr_Independence
begin

text \<open>
  Export the specification layer of the checker to Z:
  language predicates, sequential-consistency step, independence,
  and the TSO step.
\<close>

export_code
  resource_of is_write op_wf
  initial_state next_op enabled_op enabled exec_op step
  conflict independent_ops independent_steps
  initial_tso_state tso_next_op tso_read tso_enabled_op tso_enabled
  tso_exec_op tso_flush tso_step
  in Z module_name Opdr file "../docs/z/opdr.zed"

end
