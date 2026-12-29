// Generated from docs/z/opdr.zed. Do not edit by hand.
#![allow(unused_variables, unused_mut, unused_parens, non_snake_case, clippy::all)]
use super::runtime::*;
use num_bigint::BigInt;
use std::collections::HashMap;

type GResult = std::result::Result<Val, String>;

pub fn generated_funs() -> HashMap<String, fn(&mut Rt, &[Val]) -> GResult> {
    let mut funs = HashMap::new();
    funs.insert("tso_ev_write".into(), z_tso_ev_write as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("tso_ev_local".into(), z_tso_ev_local as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("tso_ev_actor".into(), z_tso_ev_actor as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("tcs_write".into(), z_tcs_write as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("tso_actor_resource".into(), z_tso_actor_resource as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("tso_ev_time".into(), z_tso_ev_time as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("tcs_read".into(), z_tcs_read as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("tcs_proc".into(), z_tcs_proc as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("tso_ev_res".into(), z_tso_ev_res as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("tso_clock_notdep_indices".into(), z_tso_clock_notdep_indices as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("tso_ev_vc".into(), z_tso_ev_vc as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("tso_op_resource".into(), z_tso_op_resource as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("tso_local_actor".into(), z_tso_local_actor as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("tso_independent".into(), z_tso_independent as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("tso_actor_write".into(), z_tso_actor_write as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("tso_actor_op_of".into(), z_tso_actor_op_of as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("update_owner_of".into(), z_update_owner_of as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("tso_clock_reversal_seq".into(), z_tso_clock_reversal_seq as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("update_towner_of".into(), z_update_towner_of as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("independent_steps".into(), z_independent_steps as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("update_reg_of".into(), z_update_reg_of as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("update_mem_of".into(), z_update_mem_of as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("tso_op_write".into(), z_tso_op_write as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("tso_conflict".into(), z_tso_conflict as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("update_treg_of".into(), z_update_treg_of as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("update_tmem_of".into(), z_update_tmem_of as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("update_tbuf_of".into(), z_update_tbuf_of as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("update_pc_of".into(), z_update_pc_of as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("independent_ops".into(), z_independent_ops as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("tco_traces".into(), z_tco_traces as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("tco_pruned".into(), z_tco_pruned as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("tso_step_resource".into(), z_tso_step_resource as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("update_tpc_of".into(), z_update_tpc_of as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("tco_races".into(), z_tco_races as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("cs_write".into(), z_cs_write as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("n_mutexes".into(), z_n_mutexes as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("tso_code_race_indices".into(), z_tso_code_race_indices as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("tco_dead".into(), z_tco_dead as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("tso_clock_closed_exec".into(), z_tso_clock_closed_exec as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("cs_read".into(), z_cs_read as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("cs_proc".into(), z_cs_proc as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("tso_actor_order".into(), z_tso_actor_order as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("flush_var".into(), z_flush_var as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("tso_step_conflict".into(), z_tso_step_conflict as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("tso_ev_conflict".into(), z_tso_ev_conflict as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("clock_notdep_indices".into(), z_clock_notdep_indices as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("tso_extend_event".into(), z_tso_extend_event as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("tso_step_write".into(), z_tso_step_write as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("tso_step_local".into(), z_tso_step_local as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("tso_clock_step".into(), z_tso_clock_step as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("tso_actor_rank".into(), z_tso_actor_rank as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("owner_of".into(), z_owner_of as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("n_procs".into(), z_n_procs as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("tso_terminal_exec".into(), z_tso_terminal_exec as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("tso_finished_exec".into(), z_tso_finished_exec as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("tso_code_race_pairs".into(), z_tso_code_race_pairs as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("tso_code_race_items".into(), z_tso_code_race_items as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("tso_has_action".into(), z_tso_has_action as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("towner_of".into(), z_towner_of as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("initial_state".into(), z_initial_state as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("n_vars".into(), z_n_vars as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("n_regs".into(), z_n_regs as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("extend_event".into(), z_extend_event as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("clock_reversal_seq".into(), z_clock_reversal_seq as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("tso_code_next_race".into(), z_tso_code_next_race as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("co_traces".into(), z_co_traces as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("co_pruned".into(), z_co_pruned as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("ev_time".into(), z_ev_time as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("times_nat".into(), z_times_nat as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("tso_n_actors".into(), z_tso_n_actors as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("reg_of".into(), z_reg_of as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("mem_of".into(), z_mem_of as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("capture_undo".into(), z_capture_undo as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("code_race_indices".into(), z_code_race_indices as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("co_races".into(), z_co_races as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("code_insert_races".into(), z_code_insert_races as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("clock_closed_exec".into(), z_clock_closed_exec as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("ev_pid".into(), z_ev_pid as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("treg_of".into(), z_treg_of as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("tmem_of".into(), z_tmem_of as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("tbuf_of".into(), z_tbuf_of as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("initial_tso_state".into(), z_initial_tso_state as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("pc_of".into(), z_pc_of as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("code".into(), z_code as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("conflict".into(), z_conflict as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("tso_code_explore".into(), z_tso_code_explore as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("co_dead".into(), z_co_dead as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("ev_vc".into(), z_ev_vc as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("ev_op".into(), z_ev_op as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("plus_nat".into(), z_plus_nat as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("tso_clock0".into(), z_tso_clock0 as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("tpc_of".into(), z_tpc_of as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("enabled_op".into(), z_enabled_op as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("resource_of".into(), z_resource_of as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("terminal_exec".into(), z_terminal_exec as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("finished_exec".into(), z_finished_exec as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("tso_code_search".into(), z_tso_code_search as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("code_race_pairs".into(), z_code_race_pairs as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("code_race_items".into(), z_code_race_items as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("map_option".into(), z_map_option as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("tso_code_sleep".into(), z_tso_code_sleep as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("tso_code_ready".into(), z_tso_code_ready as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("tso_code_empty".into(), z_tso_code_empty as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("tso_code_awake".into(), z_tso_code_awake as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("code_next_race".into(), z_code_next_race as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("one_nat".into(), z_one_nat as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("max".into(), z_max as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("tso_sees".into(), z_tso_sees as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("tso_enabled_op".into(), z_tso_enabled_op as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("tso_code_next".into(), z_tso_code_next as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("tso_code_loop".into(), z_tso_code_loop as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("tso_code_join".into(), z_tso_code_join as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("code_ancestor".into(), z_code_ancestor as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("tso_exec".into(), z_tso_exec as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("undo_op".into(), z_undo_op as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("next_op".into(), z_next_op as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("exec_op".into(), z_exec_op as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("enabled".into(), z_enabled as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("proc_order".into(), z_proc_order as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("is_write".into(), z_is_write as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("code_explore".into(), z_code_explore as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("clock_step".into(), z_clock_step as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("snd".into(), z_snd as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("fst".into(), z_fst as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("tso_actor_op".into(), z_tso_actor_op as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("exists_upto".into(), z_exists_upto as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("code_search".into(), z_code_search as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("all_interval_nat".into(), z_all_interval_nat as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("tso_undo_op".into(), z_tso_undo_op as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("tso_next_op".into(), z_tso_next_op as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("tso_exec_op".into(), z_tso_exec_op as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("tso_enabled".into(), z_tso_enabled as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("tso_capture".into(), z_tso_capture as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("ct_is_root".into(), z_ct_is_root as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("code_sleep".into(), z_code_sleep as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("code_ready".into(), z_code_ready as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("code_range".into(), z_code_range as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("code_empty".into(), z_code_empty as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("code_awake".into(), z_code_awake as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("vc_merge".into(), z_vc_merge as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("local_read".into(), z_local_read as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("latest_buf".into(), z_latest_buf as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("step".into(), z_step as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("op_wf".into(), z_op_wf as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("ct_update".into(), z_ct_update as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("ct_remove".into(), z_ct_remove as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("ct_lookup".into(), z_ct_lookup as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("ct_insert".into(), z_ct_insert as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("code_next".into(), z_code_next as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("code_loop".into(), z_code_loop as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("code_join".into(), z_code_join as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("vc_zero".into(), z_vc_zero as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("vc_tick".into(), z_vc_tick as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("tso_flush".into(), z_tso_flush as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("ct_child".into(), z_ct_child as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("code_mem".into(), z_code_mem as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("code_ins".into(), z_code_ins as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("clock0".into(), z_clock0 as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("the".into(), z_the as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("tso_step".into(), z_tso_step as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("tso_read".into(), z_tso_read as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("ct_seed".into(), z_ct_seed as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("ct_open".into(), z_ct_open as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("tso_run".into(), z_tso_run as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("sees".into(), z_sees as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("run".into(), z_run as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("map".into(), z_map as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("butlast".into(), z_butlast as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("filter".into(), z_filter as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("null".into(), z_null as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("upt".into(), z_upt as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("nth".into(), z_nth as fn(&mut Rt, &[Val]) -> GResult);
    funs.insert("Let".into(), z_Let as fn(&mut Rt, &[Val]) -> GResult);
    funs
}

pub fn generated_arities() -> HashMap<String, usize> {
    let mut arities = HashMap::new();
    arities.insert("tso_ev_write".into(), 1);
    arities.insert("tso_ev_local".into(), 1);
    arities.insert("tso_ev_actor".into(), 1);
    arities.insert("tcs_write".into(), 1);
    arities.insert("tso_actor_resource".into(), 3);
    arities.insert("tso_ev_time".into(), 1);
    arities.insert("tcs_read".into(), 1);
    arities.insert("tcs_proc".into(), 1);
    arities.insert("tso_ev_res".into(), 1);
    arities.insert("tso_clock_notdep_indices".into(), 3);
    arities.insert("tso_ev_vc".into(), 1);
    arities.insert("tso_op_resource".into(), 1);
    arities.insert("tso_local_actor".into(), 3);
    arities.insert("tso_independent".into(), 4);
    arities.insert("tso_actor_write".into(), 2);
    arities.insert("tso_actor_op_of".into(), 3);
    arities.insert("update_owner_of".into(), 0);
    arities.insert("tso_clock_reversal_seq".into(), 4);
    arities.insert("update_towner_of".into(), 0);
    arities.insert("independent_steps".into(), 4);
    arities.insert("update_reg_of".into(), 0);
    arities.insert("update_mem_of".into(), 0);
    arities.insert("tso_op_write".into(), 1);
    arities.insert("tso_conflict".into(), 4);
    arities.insert("update_treg_of".into(), 0);
    arities.insert("update_tmem_of".into(), 0);
    arities.insert("update_tbuf_of".into(), 0);
    arities.insert("update_pc_of".into(), 0);
    arities.insert("independent_ops".into(), 2);
    arities.insert("tco_traces".into(), 1);
    arities.insert("tco_pruned".into(), 1);
    arities.insert("tso_step_resource".into(), 3);
    arities.insert("update_tpc_of".into(), 0);
    arities.insert("tco_races".into(), 1);
    arities.insert("cs_write".into(), 1);
    arities.insert("n_mutexes".into(), 1);
    arities.insert("tso_code_race_indices".into(), 5);
    arities.insert("tco_dead".into(), 1);
    arities.insert("tso_clock_closed_exec".into(), 3);
    arities.insert("cs_read".into(), 1);
    arities.insert("cs_proc".into(), 1);
    arities.insert("tso_actor_order".into(), 1);
    arities.insert("flush_var".into(), 2);
    arities.insert("tso_step_conflict".into(), 4);
    arities.insert("tso_ev_conflict".into(), 2);
    arities.insert("clock_notdep_indices".into(), 2);
    arities.insert("tso_extend_event".into(), 5);
    arities.insert("tso_step_write".into(), 3);
    arities.insert("tso_step_local".into(), 3);
    arities.insert("tso_clock_step".into(), 5);
    arities.insert("tso_actor_rank".into(), 2);
    arities.insert("owner_of".into(), 1);
    arities.insert("n_procs".into(), 1);
    arities.insert("tso_terminal_exec".into(), 2);
    arities.insert("tso_finished_exec".into(), 2);
    arities.insert("tso_code_race_pairs".into(), 4);
    arities.insert("tso_code_race_items".into(), 4);
    arities.insert("tso_has_action".into(), 3);
    arities.insert("towner_of".into(), 1);
    arities.insert("initial_state".into(), 0);
    arities.insert("n_vars".into(), 1);
    arities.insert("n_regs".into(), 1);
    arities.insert("extend_event".into(), 4);
    arities.insert("clock_reversal_seq".into(), 3);
    arities.insert("tso_code_next_race".into(), 5);
    arities.insert("co_traces".into(), 1);
    arities.insert("co_pruned".into(), 1);
    arities.insert("ev_time".into(), 1);
    arities.insert("times_nat".into(), 2);
    arities.insert("tso_n_actors".into(), 1);
    arities.insert("reg_of".into(), 1);
    arities.insert("mem_of".into(), 1);
    arities.insert("capture_undo".into(), 3);
    arities.insert("code_race_indices".into(), 4);
    arities.insert("co_races".into(), 1);
    arities.insert("code_insert_races".into(), 3);
    arities.insert("clock_closed_exec".into(), 2);
    arities.insert("ev_pid".into(), 1);
    arities.insert("treg_of".into(), 1);
    arities.insert("tmem_of".into(), 1);
    arities.insert("tbuf_of".into(), 1);
    arities.insert("initial_tso_state".into(), 0);
    arities.insert("pc_of".into(), 1);
    arities.insert("code".into(), 1);
    arities.insert("conflict".into(), 2);
    arities.insert("tso_code_explore".into(), 7);
    arities.insert("co_dead".into(), 1);
    arities.insert("ev_vc".into(), 1);
    arities.insert("ev_op".into(), 1);
    arities.insert("plus_nat".into(), 2);
    arities.insert("tso_clock0".into(), 0);
    arities.insert("tpc_of".into(), 1);
    arities.insert("enabled_op".into(), 4);
    arities.insert("resource_of".into(), 1);
    arities.insert("terminal_exec".into(), 2);
    arities.insert("finished_exec".into(), 2);
    arities.insert("tso_code_search".into(), 3);
    arities.insert("code_race_pairs".into(), 4);
    arities.insert("code_race_items".into(), 3);
    arities.insert("map_option".into(), 2);
    arities.insert("tso_code_sleep".into(), 4);
    arities.insert("tso_code_ready".into(), 4);
    arities.insert("tso_code_empty".into(), 0);
    arities.insert("tso_code_awake".into(), 4);
    arities.insert("code_next_race".into(), 4);
    arities.insert("one_nat".into(), 0);
    arities.insert("max".into(), 2);
    arities.insert("tso_sees".into(), 4);
    arities.insert("tso_enabled_op".into(), 4);
    arities.insert("tso_code_next".into(), 6);
    arities.insert("tso_code_loop".into(), 9);
    arities.insert("tso_code_join".into(), 4);
    arities.insert("code_ancestor".into(), 2);
    arities.insert("tso_exec".into(), 3);
    arities.insert("undo_op".into(), 2);
    arities.insert("next_op".into(), 3);
    arities.insert("exec_op".into(), 3);
    arities.insert("enabled".into(), 3);
    arities.insert("proc_order".into(), 1);
    arities.insert("is_write".into(), 1);
    arities.insert("code_explore".into(), 7);
    arities.insert("clock_step".into(), 4);
    arities.insert("snd".into(), 1);
    arities.insert("fst".into(), 1);
    arities.insert("tso_actor_op".into(), 3);
    arities.insert("exists_upto".into(), 2);
    arities.insert("code_search".into(), 3);
    arities.insert("all_interval_nat".into(), 3);
    arities.insert("tso_undo_op".into(), 2);
    arities.insert("tso_next_op".into(), 3);
    arities.insert("tso_exec_op".into(), 3);
    arities.insert("tso_enabled".into(), 3);
    arities.insert("tso_capture".into(), 3);
    arities.insert("ct_is_root".into(), 2);
    arities.insert("code_sleep".into(), 4);
    arities.insert("code_ready".into(), 4);
    arities.insert("code_range".into(), 1);
    arities.insert("code_empty".into(), 0);
    arities.insert("code_awake".into(), 4);
    arities.insert("vc_merge".into(), 2);
    arities.insert("local_read".into(), 3);
    arities.insert("latest_buf".into(), 2);
    arities.insert("step".into(), 3);
    arities.insert("op_wf".into(), 2);
    arities.insert("ct_update".into(), 3);
    arities.insert("ct_remove".into(), 2);
    arities.insert("ct_lookup".into(), 2);
    arities.insert("ct_insert".into(), 2);
    arities.insert("code_next".into(), 6);
    arities.insert("code_loop".into(), 9);
    arities.insert("code_join".into(), 4);
    arities.insert("vc_zero".into(), 0);
    arities.insert("vc_tick".into(), 3);
    arities.insert("tso_flush".into(), 2);
    arities.insert("ct_child".into(), 2);
    arities.insert("code_mem".into(), 2);
    arities.insert("code_ins".into(), 2);
    arities.insert("clock0".into(), 0);
    arities.insert("the".into(), 1);
    arities.insert("tso_step".into(), 3);
    arities.insert("tso_read".into(), 3);
    arities.insert("ct_seed".into(), 2);
    arities.insert("ct_open".into(), 1);
    arities.insert("tso_run".into(), 3);
    arities.insert("sees".into(), 3);
    arities.insert("run".into(), 3);
    arities.insert("map".into(), 2);
    arities.insert("butlast".into(), 1);
    arities.insert("filter".into(), 2);
    arities.insert("null".into(), 1);
    arities.insert("upt".into(), 2);
    arities.insert("nth".into(), 2);
    arities.insert("Let".into(), 2);
    arities
}

fn z_tso_ev_write(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 1;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "tso_ev_write".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_tso_ev_write(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Ctor("TsoVcEvent".into(), vec![Pat::Var("x1".into()), Pat::Var("x2".into()), Pat::Var("x3".into()), Pat::Var("x4".into()), Pat::Var("x5".into()), Pat::Var("x6".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return rt.lookup(&env, "x4");
        }
    }
    Err(format!("no equation for tso_ev_write{:?}", args))
}

fn z_tso_ev_local(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 1;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "tso_ev_local".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_tso_ev_local(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Ctor("TsoVcEvent".into(), vec![Pat::Var("x1".into()), Pat::Var("x2".into()), Pat::Var("x3".into()), Pat::Var("x4".into()), Pat::Var("x5".into()), Pat::Var("x6".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return rt.lookup(&env, "x2");
        }
    }
    Err(format!("no equation for tso_ev_local{:?}", args))
}

fn z_tso_ev_actor(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 1;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "tso_ev_actor".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_tso_ev_actor(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Ctor("TsoVcEvent".into(), vec![Pat::Var("x1".into()), Pat::Var("x2".into()), Pat::Var("x3".into()), Pat::Var("x4".into()), Pat::Var("x5".into()), Pat::Var("x6".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return rt.lookup(&env, "x1");
        }
    }
    Err(format!("no equation for tso_ev_actor{:?}", args))
}

fn z_tcs_write(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 1;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "tcs_write".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_tcs_write(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Ctor("TsoClockState".into(), vec![Pat::Var("x1".into()), Pat::Var("x2".into()), Pat::Var("x3".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return rt.lookup(&env, "x2");
        }
    }
    Err(format!("no equation for tcs_write{:?}", args))
}

fn z_tso_actor_resource(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 3;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "tso_actor_resource".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_tso_actor_resource(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("s".into()), Pat::Var("actor".into()), Pat::Var("aopt".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let value = rt.lookup(&env, "actor")?;
            if let Some(env) = bind_case(&env, &Pat::Ctor("AProc".into(), vec![Pat::Wild]), &value)? {
                {
            let value = rt.lookup(&env, "aopt")?;
            if let Some(env) = bind_case(&env, &Pat::None, &value)? {
                GResult::Ok(Val::None)
            } else if let Some(env) = bind_case(&env, &Pat::Ctor("some".into(), vec![Pat::Var("a".into())]), &value)? {
                {
            let mut values = Vec::new();
            values.push({
            let mut value = rt.lookup(&env, "tso_op_resource")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "a")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?);
            GResult::Ok(Val::ctor("some", values))
        }
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        }
            } else if let Some(env) = bind_case(&env, &Pat::Ctor("AFlush".into(), vec![Pat::Var("p".into())]), &value)? {
                {
            let mut value = rt.lookup(&env, "map_option")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = {
            let mut values = Vec::new();
            GResult::Ok(Val::ctor("RMem", values))
        }?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "flush_var")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        };
        }
    }
    Err(format!("no equation for tso_actor_resource{:?}", args))
}

fn z_tso_ev_time(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 1;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "tso_ev_time".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_tso_ev_time(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Ctor("TsoVcEvent".into(), vec![Pat::Var("x1".into()), Pat::Var("x2".into()), Pat::Var("x3".into()), Pat::Var("x4".into()), Pat::Var("x5".into()), Pat::Var("x6".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return rt.lookup(&env, "x5");
        }
    }
    Err(format!("no equation for tso_ev_time{:?}", args))
}

fn z_tcs_read(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 1;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "tcs_read".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_tcs_read(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Ctor("TsoClockState".into(), vec![Pat::Var("x1".into()), Pat::Var("x2".into()), Pat::Var("x3".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return rt.lookup(&env, "x3");
        }
    }
    Err(format!("no equation for tcs_read{:?}", args))
}

fn z_tcs_proc(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 1;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "tcs_proc".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_tcs_proc(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Ctor("TsoClockState".into(), vec![Pat::Var("x1".into()), Pat::Var("x2".into()), Pat::Var("x3".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return rt.lookup(&env, "x1");
        }
    }
    Err(format!("no equation for tcs_proc{:?}", args))
}

fn z_tso_ev_res(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 1;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "tso_ev_res".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_tso_ev_res(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Ctor("TsoVcEvent".into(), vec![Pat::Var("x1".into()), Pat::Var("x2".into()), Pat::Var("x3".into()), Pat::Var("x4".into()), Pat::Var("x5".into()), Pat::Var("x6".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return rt.lookup(&env, "x3");
        }
    }
    Err(format!("no equation for tso_ev_res{:?}", args))
}

fn z_tso_clock_notdep_indices(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 3;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "tso_clock_notdep_indices".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_tso_clock_notdep_indices(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("p".into()), Pat::Var("es".into()), Pat::Var("i".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut value = rt.lookup(&env, "filter")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["k".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                GResult::Ok(Val::Bool(as_bool(&{
            let left = rt.lookup(&env, "i")?;
            let right = rt.lookup(&env, "k")?;
            GResult::Ok(Val::Bool(as_int(&left)? < as_int(&right)?))
        }?)? && as_bool(&GResult::Ok(Val::Bool(!as_bool(&{
            let mut value = rt.lookup(&env, "tso_sees")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "es")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "k")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "i")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)?))?)?))
            }),
            env: std::rc::Rc::new(env.clone()),
        })?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "upt")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = GResult::Ok(Val::Int(BigInt::from(0)))?;
                value = rt.apply(value, arg)?;
                let arg = match rt.lookup(&env, "es")? {
            Val::Seq(items) => GResult::Ok(Val::Int(BigInt::from(items.len()))),
            other => Err(format!("# expects a sequence, got {other:?}")),
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        };
        }
    }
    Err(format!("no equation for tso_clock_notdep_indices{:?}", args))
}

fn z_tso_ev_vc(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 1;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "tso_ev_vc".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_tso_ev_vc(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Ctor("TsoVcEvent".into(), vec![Pat::Var("x1".into()), Pat::Var("x2".into()), Pat::Var("x3".into()), Pat::Var("x4".into()), Pat::Var("x5".into()), Pat::Var("x6".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return rt.lookup(&env, "x6");
        }
    }
    Err(format!("no equation for tso_ev_vc{:?}", args))
}

fn z_tso_op_resource(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 1;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "tso_op_resource".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_tso_op_resource(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Ctor("Read".into(), vec![Pat::Var("x".into()), Pat::Var("uu".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "x")?);
            GResult::Ok(Val::ctor("RMem", values))
        };
        }
    }
    {
        let pats = vec![Pat::Ctor("WriteConst".into(), vec![Pat::Var("uv".into()), Pat::Var("uw".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut values = Vec::new();
            GResult::Ok(Val::ctor("RLocal", values))
        };
        }
    }
    {
        let pats = vec![Pat::Ctor("WriteRegAdd".into(), vec![Pat::Var("ux".into()), Pat::Var("uy".into()), Pat::Var("uz".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut values = Vec::new();
            GResult::Ok(Val::ctor("RLocal", values))
        };
        }
    }
    {
        let pats = vec![Pat::Ctor("Cas".into(), vec![Pat::Var("x".into()), Pat::Var("va".into()), Pat::Var("vb".into()), Pat::Var("vc".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "x")?);
            GResult::Ok(Val::ctor("RMem", values))
        };
        }
    }
    {
        let pats = vec![Pat::Ctor("Lock".into(), vec![Pat::Var("m".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "m")?);
            GResult::Ok(Val::ctor("RMutex", values))
        };
        }
    }
    {
        let pats = vec![Pat::Ctor("Unlock".into(), vec![Pat::Var("m".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "m")?);
            GResult::Ok(Val::ctor("RMutex", values))
        };
        }
    }
    {
        let pats = vec![Pat::Ctor("JumpIfZero".into(), vec![Pat::Var("vd".into()), Pat::Var("ve".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut values = Vec::new();
            GResult::Ok(Val::ctor("RLocal", values))
        };
        }
    }
    {
        let pats = vec![Pat::Ctor("Fence".into(), vec![])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut values = Vec::new();
            GResult::Ok(Val::ctor("RLocal", values))
        };
        }
    }
    Err(format!("no equation for tso_op_resource{:?}", args))
}

fn z_tso_local_actor(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 3;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "tso_local_actor".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_tso_local_actor(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("s".into()), Pat::Var("actor".into()), Pat::Var("aopt".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let value = rt.lookup(&env, "actor")?;
            if let Some(env) = bind_case(&env, &Pat::Ctor("AProc".into(), vec![Pat::Var("p".into())]), &value)? {
                {
            let value = rt.lookup(&env, "aopt")?;
            if let Some(env) = bind_case(&env, &Pat::None, &value)? {
                GResult::Ok(Val::Bool(false))
            } else if let Some(env) = bind_case(&env, &Pat::Ctor("some".into(), vec![Pat::Var("a".into())]), &value)? {
                GResult::Ok(Val::Bool(as_bool(&{
            let mut value = rt.lookup(&env, "local_read")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "a")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)? || as_bool(&{
            let left = {
            let mut value = rt.lookup(&env, "tso_op_resource")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "a")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            let right = {
            let mut values = Vec::new();
            GResult::Ok(Val::ctor("RLocal", values))
        }?;
            GResult::Ok(Val::Bool(left == right))
        }?)?))
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        }
            } else if let Some(env) = bind_case(&env, &Pat::Ctor("AFlush".into(), vec![Pat::Wild]), &value)? {
                GResult::Ok(Val::Bool(false))
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        };
        }
    }
    Err(format!("no equation for tso_local_actor{:?}", args))
}

fn z_tso_independent(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 4;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "tso_independent".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_tso_independent(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("p".into()), Pat::Var("s".into()), Pat::Var("a".into()), Pat::Var("b".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return GResult::Ok(Val::Bool(as_bool(&GResult::Ok(Val::Bool(!as_bool(&{
            let left = rt.lookup(&env, "a")?;
            let right = rt.lookup(&env, "b")?;
            GResult::Ok(Val::Bool(left == right))
        }?)?))?)? && as_bool(&GResult::Ok(Val::Bool(!as_bool(&{
            let mut value = rt.lookup(&env, "tso_conflict")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "a")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "b")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)?))?)?));
        }
    }
    Err(format!("no equation for tso_independent{:?}", args))
}

fn z_tso_actor_write(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 2;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "tso_actor_write".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_tso_actor_write(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("actor".into()), Pat::Var("aopt".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let value = rt.lookup(&env, "actor")?;
            if let Some(env) = bind_case(&env, &Pat::Ctor("AProc".into(), vec![Pat::Wild]), &value)? {
                {
            let value = rt.lookup(&env, "aopt")?;
            if let Some(env) = bind_case(&env, &Pat::None, &value)? {
                GResult::Ok(Val::Bool(false))
            } else if let Some(env) = bind_case(&env, &Pat::Ctor("some".into(), vec![Pat::Var("a".into())]), &value)? {
                {
            let mut value = rt.lookup(&env, "tso_op_write")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "a")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        }
            } else if let Some(env) = bind_case(&env, &Pat::Ctor("AFlush".into(), vec![Pat::Wild]), &value)? {
                GResult::Ok(Val::Bool(true))
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        };
        }
    }
    Err(format!("no equation for tso_actor_write{:?}", args))
}

fn z_tso_actor_op_of(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 3;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "tso_actor_op_of".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_tso_actor_op_of(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("p".into()), Pat::Var("actor".into()), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let value = rt.lookup(&env, "actor")?;
            if let Some(env) = bind_case(&env, &Pat::Ctor("AProc".into(), vec![Pat::Var("pa".into())]), &value)? {
                {
            let mut value = rt.lookup(&env, "tso_next_op")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "pa")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }
            } else if let Some(env) = bind_case(&env, &Pat::Ctor("AFlush".into(), vec![Pat::Wild]), &value)? {
                GResult::Ok(Val::None)
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        };
        }
    }
    Err(format!("no equation for tso_actor_op_of{:?}", args))
}

fn z_update_owner_of(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 0;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "update_owner_of".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_update_owner_of(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["f".to_string(), "a".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                {
            let rhs = rt.lookup(&env, "a")?;
            let env = bind_let(&env, &Pat::Ctor("make_state".into(), vec![Pat::Var("f_x1".into()), Pat::Var("f_x2".into()), Pat::Var("f_x3".into()), Pat::Var("f_x4".into())]), &rhs)?;
            {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "f_x1")?);
            values.push(rt.lookup(&env, "f_x2")?);
            values.push(rt.lookup(&env, "f_x3")?);
            values.push({
            let fun = rt.lookup(&env, "f")?;
            let arg = rt.lookup(&env, "f_x4")?;
            rt.apply(fun, arg)
        }?);
            GResult::Ok(Val::ctor("make_state", values))
        }
        }
            }),
            env: std::rc::Rc::new(env.clone()),
        });
        }
    }
    Err(format!("no equation for update_owner_of{:?}", args))
}

fn z_tso_clock_reversal_seq(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 4;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "tso_clock_reversal_seq".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_tso_clock_reversal_seq(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("p".into()), Pat::Var("es".into()), Pat::Var("i".into()), Pat::Var("actor".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let Val::Seq(left) = {
            let mut value = rt.lookup(&env, "map")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["k".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                {
            let mut value = rt.lookup(&env, "tso_ev_actor")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = {
            let mut value = rt.lookup(&env, "nth")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "es")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "k")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }
            }),
            env: std::rc::Rc::new(env.clone()),
        })?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "tso_clock_notdep_indices")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "es")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "i")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }? else { return Err("concat expects sequences".into()); };
            let Val::Seq(right) = {
            let Val::Seq(left) = {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "actor")?);
            GResult::Ok(Val::seq(values))
        }? else { return Err("concat expects sequences".into()); };
            let Val::Seq(right) = {
            let mut values = Vec::new();
            GResult::Ok(Val::seq(values))
        }? else { return Err("concat expects sequences".into()); };
            let mut items = (*left).clone();
            items.extend(right.iter().cloned());
            GResult::Ok(Val::seq(items))
        }? else { return Err("concat expects sequences".into()); };
            let mut items = (*left).clone();
            items.extend(right.iter().cloned());
            GResult::Ok(Val::seq(items))
        };
        }
    }
    Err(format!("no equation for tso_clock_reversal_seq{:?}", args))
}

fn z_update_towner_of(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 0;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "update_towner_of".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_update_towner_of(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["f".to_string(), "a".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                {
            let rhs = rt.lookup(&env, "a")?;
            let env = bind_let(&env, &Pat::Ctor("make_tso_state".into(), vec![Pat::Var("f_x1".into()), Pat::Var("f_x2".into()), Pat::Var("f_x3".into()), Pat::Var("f_x4".into()), Pat::Var("f_a".into())]), &rhs)?;
            {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "f_x1")?);
            values.push(rt.lookup(&env, "f_x2")?);
            values.push(rt.lookup(&env, "f_x3")?);
            values.push({
            let fun = rt.lookup(&env, "f")?;
            let arg = rt.lookup(&env, "f_x4")?;
            rt.apply(fun, arg)
        }?);
            values.push(rt.lookup(&env, "f_a")?);
            GResult::Ok(Val::ctor("make_tso_state", values))
        }
        }
            }),
            env: std::rc::Rc::new(env.clone()),
        });
        }
    }
    Err(format!("no equation for update_towner_of{:?}", args))
}

fn z_independent_steps(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 4;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "independent_steps".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_independent_steps(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("p".into()), Pat::Var("a".into()), Pat::Var("q".into()), Pat::Var("b".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return GResult::Ok(Val::Bool(as_bool(&GResult::Ok(Val::Bool(!as_bool(&{
            let left = rt.lookup(&env, "p")?;
            let right = rt.lookup(&env, "q")?;
            GResult::Ok(Val::Bool(left == right))
        }?)?))?)? && as_bool(&{
            let mut value = rt.lookup(&env, "independent_ops")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "a")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "b")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)?));
        }
    }
    Err(format!("no equation for independent_steps{:?}", args))
}

fn z_update_reg_of(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 0;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "update_reg_of".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_update_reg_of(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["f".to_string(), "a".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                {
            let rhs = rt.lookup(&env, "a")?;
            let env = bind_let(&env, &Pat::Ctor("make_state".into(), vec![Pat::Var("f_x1".into()), Pat::Var("f_x2".into()), Pat::Var("f_x3".into()), Pat::Var("f_a".into())]), &rhs)?;
            {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "f_x1")?);
            values.push(rt.lookup(&env, "f_x2")?);
            values.push({
            let fun = rt.lookup(&env, "f")?;
            let arg = rt.lookup(&env, "f_x3")?;
            rt.apply(fun, arg)
        }?);
            values.push(rt.lookup(&env, "f_a")?);
            GResult::Ok(Val::ctor("make_state", values))
        }
        }
            }),
            env: std::rc::Rc::new(env.clone()),
        });
        }
    }
    Err(format!("no equation for update_reg_of{:?}", args))
}

fn z_update_mem_of(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 0;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "update_mem_of".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_update_mem_of(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["f".to_string(), "a".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                {
            let rhs = rt.lookup(&env, "a")?;
            let env = bind_let(&env, &Pat::Ctor("make_state".into(), vec![Pat::Var("f_x1".into()), Pat::Var("f_x2".into()), Pat::Var("f_a".into()), Pat::Var("f_b".into())]), &rhs)?;
            {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "f_x1")?);
            values.push({
            let fun = rt.lookup(&env, "f")?;
            let arg = rt.lookup(&env, "f_x2")?;
            rt.apply(fun, arg)
        }?);
            values.push(rt.lookup(&env, "f_a")?);
            values.push(rt.lookup(&env, "f_b")?);
            GResult::Ok(Val::ctor("make_state", values))
        }
        }
            }),
            env: std::rc::Rc::new(env.clone()),
        });
        }
    }
    Err(format!("no equation for update_mem_of{:?}", args))
}

fn z_tso_op_write(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 1;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "tso_op_write".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_tso_op_write(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Ctor("Read".into(), vec![Pat::Var("uu".into()), Pat::Var("uv".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return GResult::Ok(Val::Bool(false));
        }
    }
    {
        let pats = vec![Pat::Ctor("WriteConst".into(), vec![Pat::Var("uw".into()), Pat::Var("ux".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return GResult::Ok(Val::Bool(false));
        }
    }
    {
        let pats = vec![Pat::Ctor("WriteRegAdd".into(), vec![Pat::Var("uy".into()), Pat::Var("uz".into()), Pat::Var("va".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return GResult::Ok(Val::Bool(false));
        }
    }
    {
        let pats = vec![Pat::Ctor("Cas".into(), vec![Pat::Var("vb".into()), Pat::Var("vc".into()), Pat::Var("vd".into()), Pat::Var("ve".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return GResult::Ok(Val::Bool(true));
        }
    }
    {
        let pats = vec![Pat::Ctor("Lock".into(), vec![Pat::Var("vf".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return GResult::Ok(Val::Bool(true));
        }
    }
    {
        let pats = vec![Pat::Ctor("Unlock".into(), vec![Pat::Var("vg".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return GResult::Ok(Val::Bool(true));
        }
    }
    {
        let pats = vec![Pat::Ctor("JumpIfZero".into(), vec![Pat::Var("vh".into()), Pat::Var("vi".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return GResult::Ok(Val::Bool(false));
        }
    }
    {
        let pats = vec![Pat::Ctor("Fence".into(), vec![])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return GResult::Ok(Val::Bool(false));
        }
    }
    Err(format!("no equation for tso_op_write{:?}", args))
}

fn z_tso_conflict(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 4;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "tso_conflict".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_tso_conflict(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("p".into()), Pat::Var("s".into()), Pat::Var("a".into()), Pat::Var("b".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return GResult::Ok(Val::Bool(as_bool(&GResult::Ok(Val::Bool(!as_bool(&{
            let left = rt.lookup(&env, "a")?;
            let right = rt.lookup(&env, "b")?;
            GResult::Ok(Val::Bool(left == right))
        }?)?))?)? && as_bool(&GResult::Ok(Val::Bool(as_bool(&GResult::Ok(Val::Bool(!as_bool(&{
            let mut value = rt.lookup(&env, "tso_local_actor")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "a")?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "tso_actor_op_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "a")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)?))?)? && as_bool(&GResult::Ok(Val::Bool(as_bool(&GResult::Ok(Val::Bool(!as_bool(&{
            let mut value = rt.lookup(&env, "tso_local_actor")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "b")?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "tso_actor_op_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "b")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)?))?)? && as_bool(&GResult::Ok(Val::Bool(as_bool(&{
            let left = {
            let mut value = rt.lookup(&env, "tso_actor_resource")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "a")?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "tso_actor_op_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "a")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            let right = {
            let mut value = rt.lookup(&env, "tso_actor_resource")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "b")?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "tso_actor_op_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "b")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            GResult::Ok(Val::Bool(left == right))
        }?)? && as_bool(&GResult::Ok(Val::Bool(as_bool(&GResult::Ok(Val::Bool(!as_bool(&{
            let left = {
            let mut value = rt.lookup(&env, "tso_actor_resource")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "a")?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "tso_actor_op_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "a")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            let right = GResult::Ok(Val::None)?;
            GResult::Ok(Val::Bool(left == right))
        }?)?))?)? && as_bool(&GResult::Ok(Val::Bool(as_bool(&{
            let mut value = rt.lookup(&env, "tso_actor_write")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "a")?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "tso_actor_op_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "a")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)? || as_bool(&{
            let mut value = rt.lookup(&env, "tso_actor_write")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "b")?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "tso_actor_op_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "b")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)?))?)?))?)?))?)?))?)?))?)?));
        }
    }
    Err(format!("no equation for tso_conflict{:?}", args))
}

fn z_update_treg_of(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 0;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "update_treg_of".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_update_treg_of(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["f".to_string(), "a".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                {
            let rhs = rt.lookup(&env, "a")?;
            let env = bind_let(&env, &Pat::Ctor("make_tso_state".into(), vec![Pat::Var("f_x1".into()), Pat::Var("f_x2".into()), Pat::Var("f_x3".into()), Pat::Var("f_a".into()), Pat::Var("f_b".into())]), &rhs)?;
            {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "f_x1")?);
            values.push(rt.lookup(&env, "f_x2")?);
            values.push({
            let fun = rt.lookup(&env, "f")?;
            let arg = rt.lookup(&env, "f_x3")?;
            rt.apply(fun, arg)
        }?);
            values.push(rt.lookup(&env, "f_a")?);
            values.push(rt.lookup(&env, "f_b")?);
            GResult::Ok(Val::ctor("make_tso_state", values))
        }
        }
            }),
            env: std::rc::Rc::new(env.clone()),
        });
        }
    }
    Err(format!("no equation for update_treg_of{:?}", args))
}

fn z_update_tmem_of(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 0;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "update_tmem_of".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_update_tmem_of(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["f".to_string(), "a".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                {
            let rhs = rt.lookup(&env, "a")?;
            let env = bind_let(&env, &Pat::Ctor("make_tso_state".into(), vec![Pat::Var("f_x1".into()), Pat::Var("f_x2".into()), Pat::Var("f_a".into()), Pat::Var("f_b".into()), Pat::Var("f_c".into())]), &rhs)?;
            {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "f_x1")?);
            values.push({
            let fun = rt.lookup(&env, "f")?;
            let arg = rt.lookup(&env, "f_x2")?;
            rt.apply(fun, arg)
        }?);
            values.push(rt.lookup(&env, "f_a")?);
            values.push(rt.lookup(&env, "f_b")?);
            values.push(rt.lookup(&env, "f_c")?);
            GResult::Ok(Val::ctor("make_tso_state", values))
        }
        }
            }),
            env: std::rc::Rc::new(env.clone()),
        });
        }
    }
    Err(format!("no equation for update_tmem_of{:?}", args))
}

fn z_update_tbuf_of(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 0;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "update_tbuf_of".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_update_tbuf_of(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["f".to_string(), "a".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                {
            let rhs = rt.lookup(&env, "a")?;
            let env = bind_let(&env, &Pat::Ctor("make_tso_state".into(), vec![Pat::Var("f_x1".into()), Pat::Var("f_x2".into()), Pat::Var("f_x3".into()), Pat::Var("f_x4".into()), Pat::Var("f_x5".into())]), &rhs)?;
            {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "f_x1")?);
            values.push(rt.lookup(&env, "f_x2")?);
            values.push(rt.lookup(&env, "f_x3")?);
            values.push(rt.lookup(&env, "f_x4")?);
            values.push({
            let fun = rt.lookup(&env, "f")?;
            let arg = rt.lookup(&env, "f_x5")?;
            rt.apply(fun, arg)
        }?);
            GResult::Ok(Val::ctor("make_tso_state", values))
        }
        }
            }),
            env: std::rc::Rc::new(env.clone()),
        });
        }
    }
    Err(format!("no equation for update_tbuf_of{:?}", args))
}

fn z_update_pc_of(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 0;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "update_pc_of".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_update_pc_of(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["f".to_string(), "a".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                {
            let rhs = rt.lookup(&env, "a")?;
            let env = bind_let(&env, &Pat::Ctor("make_state".into(), vec![Pat::Var("f_x1".into()), Pat::Var("f_a".into()), Pat::Var("f_b".into()), Pat::Var("f_c".into())]), &rhs)?;
            {
            let mut values = Vec::new();
            values.push({
            let fun = rt.lookup(&env, "f")?;
            let arg = rt.lookup(&env, "f_x1")?;
            rt.apply(fun, arg)
        }?);
            values.push(rt.lookup(&env, "f_a")?);
            values.push(rt.lookup(&env, "f_b")?);
            values.push(rt.lookup(&env, "f_c")?);
            GResult::Ok(Val::ctor("make_state", values))
        }
        }
            }),
            env: std::rc::Rc::new(env.clone()),
        });
        }
    }
    Err(format!("no equation for update_pc_of{:?}", args))
}

fn z_independent_ops(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 2;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "independent_ops".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_independent_ops(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("a".into()), Pat::Var("b".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return GResult::Ok(Val::Bool(!as_bool(&{
            let mut value = rt.lookup(&env, "conflict")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "a")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "b")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)?));
        }
    }
    Err(format!("no equation for independent_ops{:?}", args))
}

fn z_tco_traces(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 1;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "tco_traces".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_tco_traces(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Ctor("TsoCodeOut".into(), vec![Pat::Var("x1".into()), Pat::Var("x2".into()), Pat::Var("x3".into()), Pat::Var("x4".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return rt.lookup(&env, "x1");
        }
    }
    Err(format!("no equation for tco_traces{:?}", args))
}

fn z_tco_pruned(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 1;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "tco_pruned".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_tco_pruned(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Ctor("TsoCodeOut".into(), vec![Pat::Var("x1".into()), Pat::Var("x2".into()), Pat::Var("x3".into()), Pat::Var("x4".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return rt.lookup(&env, "x3");
        }
    }
    Err(format!("no equation for tco_pruned{:?}", args))
}

fn z_tso_step_resource(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 3;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "tso_step_resource".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_tso_step_resource(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("p".into()), Pat::Var("s".into()), Pat::Var("actor".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let value = {
            let mut value = rt.lookup(&env, "tso_step_local")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "actor")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            if let Some(env) = bind_case(&env, &Pat::Bool(true), &value)? {
                GResult::Ok(Val::None)
            } else if let Some(env) = bind_case(&env, &Pat::Bool(false), &value)? {
                {
            let value = {
            let mut value = rt.lookup(&env, "tso_actor_resource")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "actor")?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "tso_actor_op_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "actor")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            if let Some(env) = bind_case(&env, &Pat::None, &value)? {
                GResult::Ok(Val::None)
            } else if let Some(env) = bind_case(&env, &Pat::Ctor("some".into(), vec![Pat::Var("RLocal".into())]), &value)? {
                GResult::Ok(Val::None)
            } else if let Some(env) = bind_case(&env, &Pat::Ctor("some".into(), vec![Pat::Ctor("RMem".into(), vec![Pat::Var("nat".into())])]), &value)? {
                {
            let mut values = Vec::new();
            values.push({
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "nat")?);
            GResult::Ok(Val::ctor("RMem", values))
        }?);
            GResult::Ok(Val::ctor("some", values))
        }
            } else if let Some(env) = bind_case(&env, &Pat::Ctor("some".into(), vec![Pat::Ctor("RMutex".into(), vec![Pat::Var("nat".into())])]), &value)? {
                {
            let mut values = Vec::new();
            values.push({
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "nat")?);
            GResult::Ok(Val::ctor("RMutex", values))
        }?);
            GResult::Ok(Val::ctor("some", values))
        }
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        }
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        };
        }
    }
    Err(format!("no equation for tso_step_resource{:?}", args))
}

fn z_update_tpc_of(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 0;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "update_tpc_of".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_update_tpc_of(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["f".to_string(), "a".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                {
            let rhs = rt.lookup(&env, "a")?;
            let env = bind_let(&env, &Pat::Ctor("make_tso_state".into(), vec![Pat::Var("f_x1".into()), Pat::Var("f_a".into()), Pat::Var("f_b".into()), Pat::Var("f_c".into()), Pat::Var("f_d".into())]), &rhs)?;
            {
            let mut values = Vec::new();
            values.push({
            let fun = rt.lookup(&env, "f")?;
            let arg = rt.lookup(&env, "f_x1")?;
            rt.apply(fun, arg)
        }?);
            values.push(rt.lookup(&env, "f_a")?);
            values.push(rt.lookup(&env, "f_b")?);
            values.push(rt.lookup(&env, "f_c")?);
            values.push(rt.lookup(&env, "f_d")?);
            GResult::Ok(Val::ctor("make_tso_state", values))
        }
        }
            }),
            env: std::rc::Rc::new(env.clone()),
        });
        }
    }
    Err(format!("no equation for update_tpc_of{:?}", args))
}

fn z_tco_races(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 1;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "tco_races".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_tco_races(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Ctor("TsoCodeOut".into(), vec![Pat::Var("x1".into()), Pat::Var("x2".into()), Pat::Var("x3".into()), Pat::Var("x4".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return rt.lookup(&env, "x4");
        }
    }
    Err(format!("no equation for tco_races{:?}", args))
}

fn z_cs_write(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 1;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "cs_write".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_cs_write(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Ctor("ClockState".into(), vec![Pat::Var("x1".into()), Pat::Var("x2".into()), Pat::Var("x3".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return rt.lookup(&env, "x2");
        }
    }
    Err(format!("no equation for cs_write{:?}", args))
}

fn z_n_mutexes(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 1;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "n_mutexes".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_n_mutexes(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Ctor("program_ext".into(), vec![Pat::Var("n_procs".into()), Pat::Var("n_vars".into()), Pat::Var("n_regs".into()), Pat::Var("n_mutexes".into()), Pat::Var("code".into()), Pat::Var("more".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return rt.lookup(&env, "n_mutexes");
        }
    }
    Err(format!("no equation for n_mutexes{:?}", args))
}

fn z_tso_code_race_indices(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 5;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "tso_code_race_indices".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_tso_code_race_indices(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("uu".into()), Pat::Var("uv".into()), Pat::Var("uw".into()), Pat::Var("ux".into()), Pat::Seq(vec![])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut values = Vec::new();
            GResult::Ok(Val::seq(values))
        };
        }
    }
    {
        let pats = vec![Pat::Var("p".into()), Pat::Var("es".into()), Pat::Var("s".into()), Pat::Var("actor".into()), Pat::Concat(Box::new(Pat::Seq(vec![Pat::Var("i".into())])), Box::new(Pat::Var("rest".into())))];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let value = {
            let mut value = rt.lookup(&env, "tso_code_next_race")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "es")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "i")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "actor")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            if let Some(env) = bind_case(&env, &Pat::Bool(true), &value)? {
                {
            let Val::Seq(left) = {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "i")?);
            GResult::Ok(Val::seq(values))
        }? else { return Err("concat expects sequences".into()); };
            let Val::Seq(right) = {
            let mut value = rt.lookup(&env, "tso_code_race_indices")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "es")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "actor")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "rest")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }? else { return Err("concat expects sequences".into()); };
            let mut items = (*left).clone();
            items.extend(right.iter().cloned());
            GResult::Ok(Val::seq(items))
        }
            } else if let Some(env) = bind_case(&env, &Pat::Bool(false), &value)? {
                {
            let mut value = rt.lookup(&env, "tso_code_race_indices")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "es")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "actor")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "rest")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        };
        }
    }
    Err(format!("no equation for tso_code_race_indices{:?}", args))
}

fn z_tco_dead(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 1;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "tco_dead".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_tco_dead(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Ctor("TsoCodeOut".into(), vec![Pat::Var("x1".into()), Pat::Var("x2".into()), Pat::Var("x3".into()), Pat::Var("x4".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return rt.lookup(&env, "x2");
        }
    }
    Err(format!("no equation for tco_dead{:?}", args))
}

fn z_tso_clock_closed_exec(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 3;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "tso_clock_closed_exec".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_tso_clock_closed_exec(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("p".into()), Pat::Var("es".into()), Pat::Var("i".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut value = rt.lookup(&env, "exists_upto")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = match rt.lookup(&env, "es")? {
            Val::Seq(items) => GResult::Ok(Val::Int(BigInt::from(items.len()))),
            other => Err(format!("# expects a sequence, got {other:?}")),
        }?;
                value = rt.apply(value, arg)?;
                let arg = GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["k".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                {
            let value = {
            let left = rt.lookup(&env, "i")?;
            let right = rt.lookup(&env, "k")?;
            GResult::Ok(Val::Bool(as_int(&left)? < as_int(&right)?))
        }?;
            if let Some(env) = bind_case(&env, &Pat::Bool(true), &value)? {
                GResult::Ok(Val::Bool(as_bool(&{
            let mut value = rt.lookup(&env, "tso_ev_conflict")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = {
            let mut value = rt.lookup(&env, "nth")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "es")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "i")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "nth")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "es")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "k")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)? && as_bool(&{
            let mut value = rt.lookup(&env, "tso_sees")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "es")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "k")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "i")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)?))
            } else if let Some(env) = bind_case(&env, &Pat::Bool(false), &value)? {
                GResult::Ok(Val::Bool(false))
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        }
            }),
            env: std::rc::Rc::new(env.clone()),
        })?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        };
        }
    }
    Err(format!("no equation for tso_clock_closed_exec{:?}", args))
}

fn z_cs_read(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 1;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "cs_read".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_cs_read(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Ctor("ClockState".into(), vec![Pat::Var("x1".into()), Pat::Var("x2".into()), Pat::Var("x3".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return rt.lookup(&env, "x3");
        }
    }
    Err(format!("no equation for cs_read{:?}", args))
}

fn z_cs_proc(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 1;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "cs_proc".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_cs_proc(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Ctor("ClockState".into(), vec![Pat::Var("x1".into()), Pat::Var("x2".into()), Pat::Var("x3".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return rt.lookup(&env, "x1");
        }
    }
    Err(format!("no equation for cs_proc{:?}", args))
}

fn z_tso_actor_order(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 1;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "tso_actor_order".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_tso_actor_order(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("p".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let Val::Seq(left) = {
            let mut value = rt.lookup(&env, "map")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = {
            let mut values = Vec::new();
            GResult::Ok(Val::ctor("AProc", values))
        }?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "upt")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = GResult::Ok(Val::Int(BigInt::from(0)))?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "n_procs")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }? else { return Err("concat expects sequences".into()); };
            let Val::Seq(right) = {
            let mut value = rt.lookup(&env, "map")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = {
            let mut values = Vec::new();
            GResult::Ok(Val::ctor("AFlush", values))
        }?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "upt")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = GResult::Ok(Val::Int(BigInt::from(0)))?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "n_procs")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }? else { return Err("concat expects sequences".into()); };
            let mut items = (*left).clone();
            items.extend(right.iter().cloned());
            GResult::Ok(Val::seq(items))
        };
        }
    }
    Err(format!("no equation for tso_actor_order{:?}", args))
}

fn z_flush_var(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 2;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "flush_var".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_flush_var(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("s".into()), Pat::Var("p".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let value = {
            let mut value = rt.lookup(&env, "tbuf_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            if let Some(env) = bind_case(&env, &Pat::Seq(vec![]), &value)? {
                GResult::Ok(Val::None)
            } else if let Some(env) = bind_case(&env, &Pat::Concat(Box::new(Pat::Seq(vec![Pat::Tuple(vec![Pat::Var("x".into()), Pat::Wild])])), Box::new(Pat::Wild)), &value)? {
                {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "x")?);
            GResult::Ok(Val::ctor("some", values))
        }
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        };
        }
    }
    Err(format!("no equation for flush_var{:?}", args))
}

fn z_tso_step_conflict(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 4;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "tso_step_conflict".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_tso_step_conflict(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("e".into()), Pat::Var("p".into()), Pat::Var("s".into()), Pat::Var("actor".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return GResult::Ok(Val::Bool(as_bool(&GResult::Ok(Val::Bool(!as_bool(&{
            let left = {
            let mut value = rt.lookup(&env, "tso_ev_actor")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "e")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            let right = rt.lookup(&env, "actor")?;
            GResult::Ok(Val::Bool(left == right))
        }?)?))?)? && as_bool(&GResult::Ok(Val::Bool(as_bool(&GResult::Ok(Val::Bool(!as_bool(&{
            let mut value = rt.lookup(&env, "tso_ev_local")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "e")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)?))?)? && as_bool(&GResult::Ok(Val::Bool(as_bool(&GResult::Ok(Val::Bool(!as_bool(&{
            let mut value = rt.lookup(&env, "tso_step_local")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "actor")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)?))?)? && as_bool(&GResult::Ok(Val::Bool(as_bool(&{
            let left = {
            let mut value = rt.lookup(&env, "tso_ev_res")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "e")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            let right = {
            let mut value = rt.lookup(&env, "tso_step_resource")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "actor")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            GResult::Ok(Val::Bool(left == right))
        }?)? && as_bool(&GResult::Ok(Val::Bool(as_bool(&GResult::Ok(Val::Bool(!as_bool(&{
            let left = {
            let mut value = rt.lookup(&env, "tso_ev_res")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "e")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            let right = GResult::Ok(Val::None)?;
            GResult::Ok(Val::Bool(left == right))
        }?)?))?)? && as_bool(&GResult::Ok(Val::Bool(as_bool(&{
            let mut value = rt.lookup(&env, "tso_ev_write")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "e")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)? || as_bool(&{
            let mut value = rt.lookup(&env, "tso_step_write")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "actor")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)?))?)?))?)?))?)?))?)?))?)?));
        }
    }
    Err(format!("no equation for tso_step_conflict{:?}", args))
}

fn z_tso_ev_conflict(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 2;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "tso_ev_conflict".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_tso_ev_conflict(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("e1".into()), Pat::Var("e2".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return GResult::Ok(Val::Bool(as_bool(&GResult::Ok(Val::Bool(!as_bool(&{
            let left = {
            let mut value = rt.lookup(&env, "tso_ev_actor")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "e1")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            let right = {
            let mut value = rt.lookup(&env, "tso_ev_actor")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "e2")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            GResult::Ok(Val::Bool(left == right))
        }?)?))?)? && as_bool(&GResult::Ok(Val::Bool(as_bool(&GResult::Ok(Val::Bool(!as_bool(&{
            let mut value = rt.lookup(&env, "tso_ev_local")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "e1")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)?))?)? && as_bool(&GResult::Ok(Val::Bool(as_bool(&GResult::Ok(Val::Bool(!as_bool(&{
            let mut value = rt.lookup(&env, "tso_ev_local")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "e2")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)?))?)? && as_bool(&GResult::Ok(Val::Bool(as_bool(&{
            let left = {
            let mut value = rt.lookup(&env, "tso_ev_res")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "e1")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            let right = {
            let mut value = rt.lookup(&env, "tso_ev_res")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "e2")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            GResult::Ok(Val::Bool(left == right))
        }?)? && as_bool(&GResult::Ok(Val::Bool(as_bool(&GResult::Ok(Val::Bool(!as_bool(&{
            let left = {
            let mut value = rt.lookup(&env, "tso_ev_res")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "e1")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            let right = GResult::Ok(Val::None)?;
            GResult::Ok(Val::Bool(left == right))
        }?)?))?)? && as_bool(&GResult::Ok(Val::Bool(as_bool(&{
            let mut value = rt.lookup(&env, "tso_ev_write")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "e1")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)? || as_bool(&{
            let mut value = rt.lookup(&env, "tso_ev_write")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "e2")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)?))?)?))?)?))?)?))?)?))?)?));
        }
    }
    Err(format!("no equation for tso_ev_conflict{:?}", args))
}

fn z_clock_notdep_indices(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 2;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "clock_notdep_indices".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_clock_notdep_indices(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("es".into()), Pat::Var("i".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut value = rt.lookup(&env, "filter")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["k".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                GResult::Ok(Val::Bool(as_bool(&{
            let left = rt.lookup(&env, "i")?;
            let right = rt.lookup(&env, "k")?;
            GResult::Ok(Val::Bool(as_int(&left)? < as_int(&right)?))
        }?)? && as_bool(&GResult::Ok(Val::Bool(!as_bool(&{
            let mut value = rt.lookup(&env, "sees")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "es")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "k")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "i")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)?))?)?))
            }),
            env: std::rc::Rc::new(env.clone()),
        })?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "upt")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = GResult::Ok(Val::Int(BigInt::from(0)))?;
                value = rt.apply(value, arg)?;
                let arg = match rt.lookup(&env, "es")? {
            Val::Seq(items) => GResult::Ok(Val::Int(BigInt::from(items.len()))),
            other => Err(format!("# expects a sequence, got {other:?}")),
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        };
        }
    }
    Err(format!("no equation for clock_notdep_indices{:?}", args))
}

fn z_tso_extend_event(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 5;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "tso_extend_event".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_tso_extend_event(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("p".into()), Pat::Var("s".into()), Pat::Var("actor".into()), Pat::Var("es".into()), Pat::Var("c".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let rhs = {
            let left = as_int(&match rt.lookup(&env, "es")? {
            Val::Seq(items) => GResult::Ok(Val::Int(BigInt::from(items.len()))),
            other => Err(format!("# expects a sequence, got {other:?}")),
        }?)?;
            let right = as_int(&GResult::Ok(Val::Int(BigInt::from(1)))?)?;
            GResult::Ok(Val::Int(left + right))
        }?;
            let env = bind_let(&env, &Pat::Var("f_t".into()), &rhs)?;
            {
            let rhs = {
            let mut value = rt.lookup(&env, "tso_clock_step")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "actor")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "f_t")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "c")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            let env = bind_let(&env, &Pat::Var("f_stp".into()), &rhs)?;
            {
            let mut values = Vec::new();
            values.push({
            let Val::Seq(left) = rt.lookup(&env, "es")? else { return Err("concat expects sequences".into()); };
            let Val::Seq(right) = {
            let Val::Seq(left) = {
            let mut values = Vec::new();
            values.push({
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "actor")?);
            values.push({
            let mut value = rt.lookup(&env, "tso_step_local")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "actor")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?);
            values.push({
            let mut value = rt.lookup(&env, "tso_step_resource")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "actor")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?);
            values.push({
            let mut value = rt.lookup(&env, "tso_step_write")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "actor")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?);
            values.push(rt.lookup(&env, "f_t")?);
            values.push({
            let mut value = rt.lookup(&env, "snd")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "f_stp")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?);
            GResult::Ok(Val::ctor("TsoVcEvent", values))
        }?);
            GResult::Ok(Val::seq(values))
        }? else { return Err("concat expects sequences".into()); };
            let Val::Seq(right) = {
            let mut values = Vec::new();
            GResult::Ok(Val::seq(values))
        }? else { return Err("concat expects sequences".into()); };
            let mut items = (*left).clone();
            items.extend(right.iter().cloned());
            GResult::Ok(Val::seq(items))
        }? else { return Err("concat expects sequences".into()); };
            let mut items = (*left).clone();
            items.extend(right.iter().cloned());
            GResult::Ok(Val::seq(items))
        }?);
            values.push({
            let mut value = rt.lookup(&env, "fst")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "f_stp")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?);
            GResult::Ok(Val::tuple(values))
        }
        }
        };
        }
    }
    Err(format!("no equation for tso_extend_event{:?}", args))
}

fn z_tso_step_write(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 3;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "tso_step_write".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_tso_step_write(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("p".into()), Pat::Var("s".into()), Pat::Var("actor".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return GResult::Ok(Val::Bool(as_bool(&GResult::Ok(Val::Bool(!as_bool(&{
            let left = {
            let mut value = rt.lookup(&env, "tso_step_resource")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "actor")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            let right = GResult::Ok(Val::None)?;
            GResult::Ok(Val::Bool(left == right))
        }?)?))?)? && as_bool(&{
            let mut value = rt.lookup(&env, "tso_actor_write")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "actor")?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "tso_actor_op_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "actor")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)?));
        }
    }
    Err(format!("no equation for tso_step_write{:?}", args))
}

fn z_tso_step_local(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 3;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "tso_step_local".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_tso_step_local(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("p".into()), Pat::Var("s".into()), Pat::Var("actor".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let value = rt.lookup(&env, "actor")?;
            if let Some(env) = bind_case(&env, &Pat::Ctor("AProc".into(), vec![Pat::Var("pa".into())]), &value)? {
                {
            let value = {
            let mut value = rt.lookup(&env, "tso_next_op")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "pa")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            if let Some(env) = bind_case(&env, &Pat::None, &value)? {
                GResult::Ok(Val::Bool(false))
            } else if let Some(env) = bind_case(&env, &Pat::Ctor("some".into(), vec![Pat::Var("a".into())]), &value)? {
                {
            let mut value = rt.lookup(&env, "local_read")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "pa")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "a")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        }
            } else if let Some(env) = bind_case(&env, &Pat::Ctor("AFlush".into(), vec![Pat::Wild]), &value)? {
                GResult::Ok(Val::Bool(false))
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        };
        }
    }
    Err(format!("no equation for tso_step_local{:?}", args))
}

fn z_tso_clock_step(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 5;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "tso_clock_step".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_tso_clock_step(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("p".into()), Pat::Var("s".into()), Pat::Var("actor".into()), Pat::Var("t".into()), Pat::Var("c".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let rhs = {
            let mut value = rt.lookup(&env, "tso_actor_rank")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "actor")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            let env = bind_let(&env, &Pat::Var("f_rank".into()), &rhs)?;
            {
            let rhs = {
            let mut value = rt.lookup(&env, "tcs_proc")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "c")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "f_rank")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            let env = bind_let(&env, &Pat::Var("f_vc0".into()), &rhs)?;
            {
            let rhs = {
            let value = rt.lookup(&env, "actor")?;
            if let Some(env) = bind_case(&env, &Pat::Ctor("AProc".into(), vec![Pat::Wild]), &value)? {
                rt.lookup(&env, "f_vc0")
            } else if let Some(env) = bind_case(&env, &Pat::Ctor("AFlush".into(), vec![Pat::Var("p".into())]), &value)? {
                {
            let mut value = rt.lookup(&env, "vc_merge")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "f_vc0")?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "tcs_proc")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "c")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        }?;
            let env = bind_let(&env, &Pat::Var("f_vc_own".into()), &rhs)?;
            {
            let rhs = {
            let mut value = rt.lookup(&env, "tso_step_resource")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "actor")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            let env = bind_let(&env, &Pat::Var("f_ropt".into()), &rhs)?;
            {
            let rhs = {
            let value = rt.lookup(&env, "f_ropt")?;
            if let Some(env) = bind_case(&env, &Pat::None, &value)? {
                rt.lookup(&env, "f_vc_own")
            } else if let Some(env) = bind_case(&env, &Pat::Ctor("some".into(), vec![Pat::Var("r".into())]), &value)? {
                {
            let mut value = rt.lookup(&env, "vc_merge")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "f_vc_own")?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "tcs_write")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "c")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "r")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        }?;
            let env = bind_let(&env, &Pat::Var("f_vc1".into()), &rhs)?;
            {
            let rhs = {
            let value = {
            let mut value = rt.lookup(&env, "tso_step_write")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "actor")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            if let Some(env) = bind_case(&env, &Pat::Bool(true), &value)? {
                {
            let mut value = rt.lookup(&env, "vc_merge")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "f_vc1")?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "tcs_read")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "c")?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "the")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "f_ropt")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }
            } else if let Some(env) = bind_case(&env, &Pat::Bool(false), &value)? {
                rt.lookup(&env, "f_vc1")
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        }?;
            let env = bind_let(&env, &Pat::Var("f_vc2".into()), &rhs)?;
            {
            let rhs = {
            let mut value = rt.lookup(&env, "vc_tick")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "f_rank")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "t")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "f_vc2")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            let env = bind_let(&env, &Pat::Var("f_vc".into()), &rhs)?;
            {
            let rhs = GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "tcs_proc")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "c")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new(rt.lookup(&env, "f_rank")?),
            value: Box::new(rt.lookup(&env, "f_vc")?),
        })))?;
            let env = bind_let(&env, &Pat::Var("f_proc".into()), &rhs)?;
            {
            let rhs = {
            let value = {
            let mut value = rt.lookup(&env, "tso_step_write")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "actor")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            if let Some(env) = bind_case(&env, &Pat::Bool(true), &value)? {
                GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "tcs_write")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "c")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new({
            let mut value = rt.lookup(&env, "the")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "f_ropt")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            value: Box::new(rt.lookup(&env, "f_vc")?),
        })))
            } else if let Some(env) = bind_case(&env, &Pat::Bool(false), &value)? {
                {
            let mut value = rt.lookup(&env, "tcs_write")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "c")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        }?;
            let env = bind_let(&env, &Pat::Var("f_write".into()), &rhs)?;
            {
            let rhs = {
            let value = rt.lookup(&env, "f_ropt")?;
            if let Some(env) = bind_case(&env, &Pat::None, &value)? {
                {
            let mut value = rt.lookup(&env, "tcs_read")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "c")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }
            } else if let Some(env) = bind_case(&env, &Pat::Ctor("some".into(), vec![Pat::Var("r".into())]), &value)? {
                {
            let value = {
            let mut value = rt.lookup(&env, "tso_step_write")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "actor")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            if let Some(env) = bind_case(&env, &Pat::Bool(true), &value)? {
                GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "tcs_read")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "c")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new(rt.lookup(&env, "r")?),
            value: Box::new(rt.lookup(&env, "vc_zero")?),
        })))
            } else if let Some(env) = bind_case(&env, &Pat::Bool(false), &value)? {
                GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "tcs_read")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "c")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new(rt.lookup(&env, "r")?),
            value: Box::new({
            let mut value = rt.lookup(&env, "vc_merge")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = {
            let mut value = rt.lookup(&env, "tcs_read")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "c")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "r")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "f_vc")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
        })))
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        }
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        }?;
            let env = bind_let(&env, &Pat::Var("f_read".into()), &rhs)?;
            {
            let mut values = Vec::new();
            values.push({
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "f_proc")?);
            values.push(rt.lookup(&env, "f_write")?);
            values.push(rt.lookup(&env, "f_read")?);
            GResult::Ok(Val::ctor("TsoClockState", values))
        }?);
            values.push(rt.lookup(&env, "f_vc")?);
            GResult::Ok(Val::tuple(values))
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        };
        }
    }
    Err(format!("no equation for tso_clock_step{:?}", args))
}

fn z_tso_actor_rank(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 2;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "tso_actor_rank".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_tso_actor_rank(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("p".into()), Pat::Var("actor".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let value = rt.lookup(&env, "actor")?;
            if let Some(env) = bind_case(&env, &Pat::Ctor("AProc".into(), vec![Pat::Var("p".into())]), &value)? {
                rt.lookup(&env, "p")
            } else if let Some(env) = bind_case(&env, &Pat::Ctor("AFlush".into(), vec![Pat::Var("a".into())]), &value)? {
                {
            let mut value = rt.lookup(&env, "plus_nat")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = {
            let mut value = rt.lookup(&env, "n_procs")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "a")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        };
        }
    }
    Err(format!("no equation for tso_actor_rank{:?}", args))
}

fn z_owner_of(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 1;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "owner_of".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_owner_of(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Ctor("make_state".into(), vec![Pat::Var("x1".into()), Pat::Var("x2".into()), Pat::Var("x3".into()), Pat::Var("x4".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return rt.lookup(&env, "x4");
        }
    }
    Err(format!("no equation for owner_of{:?}", args))
}

fn z_n_procs(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 1;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "n_procs".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_n_procs(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Ctor("program_ext".into(), vec![Pat::Var("n_procs".into()), Pat::Var("n_vars".into()), Pat::Var("n_regs".into()), Pat::Var("n_mutexes".into()), Pat::Var("code".into()), Pat::Var("more".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return rt.lookup(&env, "n_procs");
        }
    }
    Err(format!("no equation for n_procs{:?}", args))
}

fn z_tso_terminal_exec(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 2;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "tso_terminal_exec".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_tso_terminal_exec(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("p".into()), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return GResult::Ok(Val::Bool(as_bool(&{
            let mut value = rt.lookup(&env, "all_interval_nat")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["pa".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                GResult::Ok(Val::Bool(!as_bool(&{
            let mut value = rt.lookup(&env, "tso_enabled")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "pa")?);
            GResult::Ok(Val::ctor("AProc", values))
        }?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)?))
            }),
            env: std::rc::Rc::new(env.clone()),
        })?;
                value = rt.apply(value, arg)?;
                let arg = GResult::Ok(Val::Int(BigInt::from(0)))?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "n_procs")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)? && as_bool(&{
            let mut value = rt.lookup(&env, "all_interval_nat")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["p".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                {
            let mut value = rt.lookup(&env, "null")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = {
            let mut value = rt.lookup(&env, "tbuf_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }
            }),
            env: std::rc::Rc::new(env.clone()),
        })?;
                value = rt.apply(value, arg)?;
                let arg = GResult::Ok(Val::Int(BigInt::from(0)))?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "n_procs")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)?));
        }
    }
    Err(format!("no equation for tso_terminal_exec{:?}", args))
}

fn z_tso_finished_exec(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 2;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "tso_finished_exec".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_tso_finished_exec(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("p".into()), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return GResult::Ok(Val::Bool(as_bool(&{
            let mut value = rt.lookup(&env, "all_interval_nat")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["pa".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                {
            let left = {
            let mut value = rt.lookup(&env, "tpc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "pa")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            let right = match {
            let mut value = rt.lookup(&env, "code")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "pa")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }? {
            Val::Seq(items) => GResult::Ok(Val::Int(BigInt::from(items.len()))),
            other => Err(format!("# expects a sequence, got {other:?}")),
        }?;
            GResult::Ok(Val::Bool(left == right))
        }
            }),
            env: std::rc::Rc::new(env.clone()),
        })?;
                value = rt.apply(value, arg)?;
                let arg = GResult::Ok(Val::Int(BigInt::from(0)))?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "n_procs")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)? && as_bool(&{
            let mut value = rt.lookup(&env, "all_interval_nat")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["p".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                {
            let mut value = rt.lookup(&env, "null")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = {
            let mut value = rt.lookup(&env, "tbuf_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }
            }),
            env: std::rc::Rc::new(env.clone()),
        })?;
                value = rt.apply(value, arg)?;
                let arg = GResult::Ok(Val::Int(BigInt::from(0)))?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "n_procs")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)?));
        }
    }
    Err(format!("no equation for tso_finished_exec{:?}", args))
}

fn z_tso_code_race_pairs(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 4;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "tso_code_race_pairs".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_tso_code_race_pairs(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("uu".into()), Pat::Var("uv".into()), Pat::Var("uw".into()), Pat::Seq(vec![])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut values = Vec::new();
            GResult::Ok(Val::seq(values))
        };
        }
    }
    {
        let pats = vec![Pat::Var("p".into()), Pat::Var("es".into()), Pat::Var("actor".into()), Pat::Concat(Box::new(Pat::Seq(vec![Pat::Var("i".into())])), Box::new(Pat::Var("rest".into())))];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let Val::Seq(left) = {
            let mut values = Vec::new();
            values.push({
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "i")?);
            values.push({
            let mut value = rt.lookup(&env, "tso_clock_reversal_seq")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "es")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "i")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "actor")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?);
            GResult::Ok(Val::tuple(values))
        }?);
            GResult::Ok(Val::seq(values))
        }? else { return Err("concat expects sequences".into()); };
            let Val::Seq(right) = {
            let mut value = rt.lookup(&env, "tso_code_race_pairs")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "es")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "actor")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "rest")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }? else { return Err("concat expects sequences".into()); };
            let mut items = (*left).clone();
            items.extend(right.iter().cloned());
            GResult::Ok(Val::seq(items))
        };
        }
    }
    Err(format!("no equation for tso_code_race_pairs{:?}", args))
}

fn z_tso_code_race_items(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 4;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "tso_code_race_items".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_tso_code_race_items(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("p".into()), Pat::Var("es".into()), Pat::Var("s".into()), Pat::Var("actor".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut value = rt.lookup(&env, "tso_code_race_pairs")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "es")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "actor")?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "tso_code_race_indices")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "es")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "actor")?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "code_range")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = match rt.lookup(&env, "es")? {
            Val::Seq(items) => GResult::Ok(Val::Int(BigInt::from(items.len()))),
            other => Err(format!("# expects a sequence, got {other:?}")),
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        };
        }
    }
    Err(format!("no equation for tso_code_race_items{:?}", args))
}

fn z_tso_has_action(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 3;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "tso_has_action".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_tso_has_action(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("p".into()), Pat::Var("actor".into()), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let value = rt.lookup(&env, "actor")?;
            if let Some(env) = bind_case(&env, &Pat::Ctor("AProc".into(), vec![Pat::Var("pa".into())]), &value)? {
                GResult::Ok(Val::Bool(!as_bool(&{
            let left = {
            let mut value = rt.lookup(&env, "tso_next_op")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "pa")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            let right = GResult::Ok(Val::None)?;
            GResult::Ok(Val::Bool(left == right))
        }?)?))
            } else if let Some(env) = bind_case(&env, &Pat::Ctor("AFlush".into(), vec![Pat::Var("pa".into())]), &value)? {
                GResult::Ok(Val::Bool(as_bool(&{
            let left = rt.lookup(&env, "pa")?;
            let right = {
            let mut value = rt.lookup(&env, "n_procs")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            GResult::Ok(Val::Bool(as_int(&left)? < as_int(&right)?))
        }?)? && as_bool(&GResult::Ok(Val::Bool(!as_bool(&{
            let mut value = rt.lookup(&env, "null")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = {
            let mut value = rt.lookup(&env, "tbuf_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "pa")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)?))?)?))
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        };
        }
    }
    Err(format!("no equation for tso_has_action{:?}", args))
}

fn z_towner_of(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 1;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "towner_of".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_towner_of(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Ctor("make_tso_state".into(), vec![Pat::Var("x1".into()), Pat::Var("x2".into()), Pat::Var("x3".into()), Pat::Var("x4".into()), Pat::Var("x5".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return rt.lookup(&env, "x4");
        }
    }
    Err(format!("no equation for towner_of{:?}", args))
}

fn z_initial_state(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 0;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "initial_state".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_initial_state(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut values = Vec::new();
            values.push(GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["_".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                GResult::Ok(Val::Int(BigInt::from(0)))
            }),
            env: std::rc::Rc::new(env.clone()),
        })?);
            values.push(GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["_".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                GResult::Ok(Val::Int(BigInt::from(0)))
            }),
            env: std::rc::Rc::new(env.clone()),
        })?);
            values.push(GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["_".to_string(), "_".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                GResult::Ok(Val::Int(BigInt::from(0)))
            }),
            env: std::rc::Rc::new(env.clone()),
        })?);
            values.push(GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["_".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                GResult::Ok(Val::None)
            }),
            env: std::rc::Rc::new(env.clone()),
        })?);
            GResult::Ok(Val::ctor("make_state", values))
        };
        }
    }
    Err(format!("no equation for initial_state{:?}", args))
}

fn z_n_vars(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 1;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "n_vars".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_n_vars(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Ctor("program_ext".into(), vec![Pat::Var("n_procs".into()), Pat::Var("n_vars".into()), Pat::Var("n_regs".into()), Pat::Var("n_mutexes".into()), Pat::Var("code".into()), Pat::Var("more".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return rt.lookup(&env, "n_vars");
        }
    }
    Err(format!("no equation for n_vars{:?}", args))
}

fn z_n_regs(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 1;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "n_regs".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_n_regs(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Ctor("program_ext".into(), vec![Pat::Var("n_procs".into()), Pat::Var("n_vars".into()), Pat::Var("n_regs".into()), Pat::Var("n_mutexes".into()), Pat::Var("code".into()), Pat::Var("more".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return rt.lookup(&env, "n_regs");
        }
    }
    Err(format!("no equation for n_regs{:?}", args))
}

fn z_extend_event(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 4;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "extend_event".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_extend_event(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("p".into()), Pat::Var("a".into()), Pat::Var("es".into()), Pat::Var("c".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let rhs = {
            let left = as_int(&match rt.lookup(&env, "es")? {
            Val::Seq(items) => GResult::Ok(Val::Int(BigInt::from(items.len()))),
            other => Err(format!("# expects a sequence, got {other:?}")),
        }?)?;
            let right = as_int(&GResult::Ok(Val::Int(BigInt::from(1)))?)?;
            GResult::Ok(Val::Int(left + right))
        }?;
            let env = bind_let(&env, &Pat::Var("f_t".into()), &rhs)?;
            {
            let rhs = {
            let mut value = rt.lookup(&env, "clock_step")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "a")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "f_t")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "c")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            let env = bind_let(&env, &Pat::Var("f_stp".into()), &rhs)?;
            {
            let mut values = Vec::new();
            values.push({
            let Val::Seq(left) = rt.lookup(&env, "es")? else { return Err("concat expects sequences".into()); };
            let Val::Seq(right) = {
            let Val::Seq(left) = {
            let mut values = Vec::new();
            values.push({
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "p")?);
            values.push(rt.lookup(&env, "a")?);
            values.push(rt.lookup(&env, "f_t")?);
            values.push({
            let mut value = rt.lookup(&env, "snd")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "f_stp")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?);
            GResult::Ok(Val::ctor("VcEvent", values))
        }?);
            GResult::Ok(Val::seq(values))
        }? else { return Err("concat expects sequences".into()); };
            let Val::Seq(right) = {
            let mut values = Vec::new();
            GResult::Ok(Val::seq(values))
        }? else { return Err("concat expects sequences".into()); };
            let mut items = (*left).clone();
            items.extend(right.iter().cloned());
            GResult::Ok(Val::seq(items))
        }? else { return Err("concat expects sequences".into()); };
            let mut items = (*left).clone();
            items.extend(right.iter().cloned());
            GResult::Ok(Val::seq(items))
        }?);
            values.push({
            let mut value = rt.lookup(&env, "fst")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "f_stp")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?);
            GResult::Ok(Val::tuple(values))
        }
        }
        };
        }
    }
    Err(format!("no equation for extend_event{:?}", args))
}

fn z_clock_reversal_seq(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 3;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "clock_reversal_seq".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_clock_reversal_seq(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("es".into()), Pat::Var("i".into()), Pat::Var("q".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let Val::Seq(left) = {
            let mut value = rt.lookup(&env, "map")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["k".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                {
            let mut value = rt.lookup(&env, "ev_pid")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = {
            let mut value = rt.lookup(&env, "nth")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "es")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "k")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }
            }),
            env: std::rc::Rc::new(env.clone()),
        })?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "clock_notdep_indices")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "es")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "i")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }? else { return Err("concat expects sequences".into()); };
            let Val::Seq(right) = {
            let Val::Seq(left) = {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "q")?);
            GResult::Ok(Val::seq(values))
        }? else { return Err("concat expects sequences".into()); };
            let Val::Seq(right) = {
            let mut values = Vec::new();
            GResult::Ok(Val::seq(values))
        }? else { return Err("concat expects sequences".into()); };
            let mut items = (*left).clone();
            items.extend(right.iter().cloned());
            GResult::Ok(Val::seq(items))
        }? else { return Err("concat expects sequences".into()); };
            let mut items = (*left).clone();
            items.extend(right.iter().cloned());
            GResult::Ok(Val::seq(items))
        };
        }
    }
    Err(format!("no equation for clock_reversal_seq{:?}", args))
}

fn z_tso_code_next_race(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 5;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "tso_code_next_race".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_tso_code_next_race(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("p".into()), Pat::Var("es".into()), Pat::Var("s".into()), Pat::Var("i".into()), Pat::Var("actor".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return GResult::Ok(Val::Bool(as_bool(&{
            let left = rt.lookup(&env, "i")?;
            let right = match rt.lookup(&env, "es")? {
            Val::Seq(items) => GResult::Ok(Val::Int(BigInt::from(items.len()))),
            other => Err(format!("# expects a sequence, got {other:?}")),
        }?;
            GResult::Ok(Val::Bool(as_int(&left)? < as_int(&right)?))
        }?)? && as_bool(&GResult::Ok(Val::Bool(as_bool(&{
            let mut value = rt.lookup(&env, "tso_step_conflict")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = {
            let mut value = rt.lookup(&env, "nth")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "es")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "i")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "actor")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)? && as_bool(&GResult::Ok(Val::Bool(as_bool(&GResult::Ok(Val::Bool(!as_bool(&{
            let mut value = rt.lookup(&env, "tso_clock_closed_exec")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "es")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "i")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)?))?)? && as_bool(&GResult::Ok(Val::Bool(!as_bool(&{
            let mut value = rt.lookup(&env, "exists_upto")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = match rt.lookup(&env, "es")? {
            Val::Seq(items) => GResult::Ok(Val::Int(BigInt::from(items.len()))),
            other => Err(format!("# expects a sequence, got {other:?}")),
        }?;
                value = rt.apply(value, arg)?;
                let arg = GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["m".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                {
            let value = {
            let left = rt.lookup(&env, "i")?;
            let right = rt.lookup(&env, "m")?;
            GResult::Ok(Val::Bool(as_int(&left)? < as_int(&right)?))
        }?;
            if let Some(env) = bind_case(&env, &Pat::Bool(true), &value)? {
                GResult::Ok(Val::Bool(as_bool(&{
            let left = {
            let mut value = rt.lookup(&env, "tso_ev_actor")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = {
            let mut value = rt.lookup(&env, "nth")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "es")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "m")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            let right = rt.lookup(&env, "actor")?;
            GResult::Ok(Val::Bool(left == right))
        }?)? && as_bool(&{
            let mut value = rt.lookup(&env, "tso_sees")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "es")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "m")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "i")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)?))
            } else if let Some(env) = bind_case(&env, &Pat::Bool(false), &value)? {
                GResult::Ok(Val::Bool(false))
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        }
            }),
            env: std::rc::Rc::new(env.clone()),
        })?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)?))?)?))?)?))?)?));
        }
    }
    Err(format!("no equation for tso_code_next_race{:?}", args))
}

fn z_co_traces(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 1;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "co_traces".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_co_traces(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Ctor("CodeOut".into(), vec![Pat::Var("x1".into()), Pat::Var("x2".into()), Pat::Var("x3".into()), Pat::Var("x4".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return rt.lookup(&env, "x1");
        }
    }
    Err(format!("no equation for co_traces{:?}", args))
}

fn z_co_pruned(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 1;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "co_pruned".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_co_pruned(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Ctor("CodeOut".into(), vec![Pat::Var("x1".into()), Pat::Var("x2".into()), Pat::Var("x3".into()), Pat::Var("x4".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return rt.lookup(&env, "x3");
        }
    }
    Err(format!("no equation for co_pruned{:?}", args))
}

fn z_ev_time(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 1;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "ev_time".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_ev_time(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Ctor("VcEvent".into(), vec![Pat::Var("x1".into()), Pat::Var("x2".into()), Pat::Var("x3".into()), Pat::Var("x4".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return rt.lookup(&env, "x3");
        }
    }
    Err(format!("no equation for ev_time{:?}", args))
}

fn z_times_nat(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 2;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "times_nat".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_times_nat(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Int(BigInt::from(0)), Pat::Var("n".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return GResult::Ok(Val::Int(BigInt::from(0)));
        }
    }
    {
        let pats = vec![Pat::Ctor("Suc".into(), vec![Pat::Var("m".into())]), Pat::Var("n".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut value = rt.lookup(&env, "plus_nat")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "n")?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "times_nat")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "m")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "n")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        };
        }
    }
    Err(format!("no equation for times_nat{:?}", args))
}

fn z_tso_n_actors(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 1;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "tso_n_actors".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_tso_n_actors(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("p".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut value = rt.lookup(&env, "times_nat")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = GResult::Ok(Val::Int(BigInt::from(2)))?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "n_procs")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        };
        }
    }
    Err(format!("no equation for tso_n_actors{:?}", args))
}

fn z_reg_of(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 1;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "reg_of".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_reg_of(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Ctor("make_state".into(), vec![Pat::Var("x1".into()), Pat::Var("x2".into()), Pat::Var("x3".into()), Pat::Var("x4".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return rt.lookup(&env, "x3");
        }
    }
    Err(format!("no equation for reg_of{:?}", args))
}

fn z_mem_of(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 1;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "mem_of".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_mem_of(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Ctor("make_state".into(), vec![Pat::Var("x1".into()), Pat::Var("x2".into()), Pat::Var("x3".into()), Pat::Var("x4".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return rt.lookup(&env, "x2");
        }
    }
    Err(format!("no equation for mem_of{:?}", args))
}

fn z_capture_undo(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 3;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "capture_undo".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_capture_undo(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("p".into()), Pat::Ctor("Read".into(), vec![Pat::Var("uu".into()), Pat::Var("r".into())]), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "p")?);
            values.push({
            let mut value = rt.lookup(&env, "pc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?);
            values.push(rt.lookup(&env, "r")?);
            values.push({
            let mut value = rt.lookup(&env, "reg_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "r")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?);
            GResult::Ok(Val::ctor("UReg", values))
        };
        }
    }
    {
        let pats = vec![Pat::Var("p".into()), Pat::Ctor("WriteConst".into(), vec![Pat::Var("x".into()), Pat::Var("uv".into())]), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "p")?);
            values.push({
            let mut value = rt.lookup(&env, "pc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?);
            values.push(rt.lookup(&env, "x")?);
            values.push({
            let mut value = rt.lookup(&env, "mem_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "x")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?);
            GResult::Ok(Val::ctor("UMem", values))
        };
        }
    }
    {
        let pats = vec![Pat::Var("p".into()), Pat::Ctor("WriteRegAdd".into(), vec![Pat::Var("x".into()), Pat::Var("uw".into()), Pat::Var("ux".into())]), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "p")?);
            values.push({
            let mut value = rt.lookup(&env, "pc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?);
            values.push(rt.lookup(&env, "x")?);
            values.push({
            let mut value = rt.lookup(&env, "mem_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "x")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?);
            GResult::Ok(Val::ctor("UMem", values))
        };
        }
    }
    {
        let pats = vec![Pat::Var("p".into()), Pat::Ctor("Cas".into(), vec![Pat::Var("x".into()), Pat::Var("uy".into()), Pat::Var("uz".into()), Pat::Var("r".into())]), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "p")?);
            values.push({
            let mut value = rt.lookup(&env, "pc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?);
            values.push(rt.lookup(&env, "x")?);
            values.push({
            let mut value = rt.lookup(&env, "mem_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "x")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?);
            values.push(rt.lookup(&env, "r")?);
            values.push({
            let mut value = rt.lookup(&env, "reg_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "r")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?);
            GResult::Ok(Val::ctor("UCas", values))
        };
        }
    }
    {
        let pats = vec![Pat::Var("p".into()), Pat::Ctor("Lock".into(), vec![Pat::Var("m".into())]), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "p")?);
            values.push({
            let mut value = rt.lookup(&env, "pc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?);
            values.push(rt.lookup(&env, "m")?);
            values.push({
            let mut value = rt.lookup(&env, "owner_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "m")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?);
            GResult::Ok(Val::ctor("UMutex", values))
        };
        }
    }
    {
        let pats = vec![Pat::Var("p".into()), Pat::Ctor("Unlock".into(), vec![Pat::Var("m".into())]), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "p")?);
            values.push({
            let mut value = rt.lookup(&env, "pc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?);
            values.push(rt.lookup(&env, "m")?);
            values.push({
            let mut value = rt.lookup(&env, "owner_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "m")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?);
            GResult::Ok(Val::ctor("UMutex", values))
        };
        }
    }
    {
        let pats = vec![Pat::Var("p".into()), Pat::Ctor("JumpIfZero".into(), vec![Pat::Var("va".into()), Pat::Var("vb".into())]), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "p")?);
            values.push({
            let mut value = rt.lookup(&env, "pc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?);
            GResult::Ok(Val::ctor("UPc", values))
        };
        }
    }
    {
        let pats = vec![Pat::Var("p".into()), Pat::Ctor("Fence".into(), vec![]), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "p")?);
            values.push({
            let mut value = rt.lookup(&env, "pc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?);
            GResult::Ok(Val::ctor("UPc", values))
        };
        }
    }
    Err(format!("no equation for capture_undo{:?}", args))
}

fn z_code_race_indices(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 4;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "code_race_indices".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_code_race_indices(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("uu".into()), Pat::Var("uv".into()), Pat::Var("uw".into()), Pat::Seq(vec![])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut values = Vec::new();
            GResult::Ok(Val::seq(values))
        };
        }
    }
    {
        let pats = vec![Pat::Var("es".into()), Pat::Var("q".into()), Pat::Var("a".into()), Pat::Concat(Box::new(Pat::Seq(vec![Pat::Var("i".into())])), Box::new(Pat::Var("rest".into())))];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let value = {
            let mut value = rt.lookup(&env, "code_next_race")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "es")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "i")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "q")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "a")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            if let Some(env) = bind_case(&env, &Pat::Bool(true), &value)? {
                {
            let Val::Seq(left) = {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "i")?);
            GResult::Ok(Val::seq(values))
        }? else { return Err("concat expects sequences".into()); };
            let Val::Seq(right) = {
            let mut value = rt.lookup(&env, "code_race_indices")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "es")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "q")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "a")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "rest")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }? else { return Err("concat expects sequences".into()); };
            let mut items = (*left).clone();
            items.extend(right.iter().cloned());
            GResult::Ok(Val::seq(items))
        }
            } else if let Some(env) = bind_case(&env, &Pat::Bool(false), &value)? {
                {
            let mut value = rt.lookup(&env, "code_race_indices")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "es")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "q")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "a")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "rest")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        };
        }
    }
    Err(format!("no equation for code_race_indices{:?}", args))
}

fn z_co_races(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 1;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "co_races".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_co_races(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Ctor("CodeOut".into(), vec![Pat::Var("x1".into()), Pat::Var("x2".into()), Pat::Var("x3".into()), Pat::Var("x4".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return rt.lookup(&env, "x4");
        }
    }
    Err(format!("no equation for co_races{:?}", args))
}

fn z_code_insert_races(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 3;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "code_insert_races".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_code_insert_races(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("uu".into()), Pat::Seq(vec![]), Pat::Var("w".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return rt.lookup(&env, "w");
        }
    }
    {
        let pats = vec![Pat::Var("d".into()), Pat::Concat(Box::new(Pat::Seq(vec![Pat::Var("r".into())])), Box::new(Pat::Var("rs".into()))), Pat::Var("w".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut value = rt.lookup(&env, "code_insert_races")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "d")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "rs")?;
                value = rt.apply(value, arg)?;
                let arg = {
            let value = {
            let left = {
            let mut value = rt.lookup(&env, "fst")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "r")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            let right = rt.lookup(&env, "d")?;
            GResult::Ok(Val::Bool(left == right))
        }?;
            if let Some(env) = bind_case(&env, &Pat::Bool(true), &value)? {
                {
            let mut value = rt.lookup(&env, "ct_insert")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = {
            let mut value = rt.lookup(&env, "snd")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "r")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "w")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }
            } else if let Some(env) = bind_case(&env, &Pat::Bool(false), &value)? {
                rt.lookup(&env, "w")
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        };
        }
    }
    Err(format!("no equation for code_insert_races{:?}", args))
}

fn z_clock_closed_exec(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 2;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "clock_closed_exec".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_clock_closed_exec(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("es".into()), Pat::Var("i".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut value = rt.lookup(&env, "exists_upto")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = match rt.lookup(&env, "es")? {
            Val::Seq(items) => GResult::Ok(Val::Int(BigInt::from(items.len()))),
            other => Err(format!("# expects a sequence, got {other:?}")),
        }?;
                value = rt.apply(value, arg)?;
                let arg = GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["k".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                {
            let value = {
            let left = rt.lookup(&env, "i")?;
            let right = rt.lookup(&env, "k")?;
            GResult::Ok(Val::Bool(as_int(&left)? < as_int(&right)?))
        }?;
            if let Some(env) = bind_case(&env, &Pat::Bool(true), &value)? {
                GResult::Ok(Val::Bool(as_bool(&{
            let mut value = rt.lookup(&env, "conflict")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = {
            let mut value = rt.lookup(&env, "ev_op")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = {
            let mut value = rt.lookup(&env, "nth")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "es")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "i")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "ev_op")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = {
            let mut value = rt.lookup(&env, "nth")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "es")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "k")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)? && as_bool(&{
            let mut value = rt.lookup(&env, "sees")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "es")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "k")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "i")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)?))
            } else if let Some(env) = bind_case(&env, &Pat::Bool(false), &value)? {
                GResult::Ok(Val::Bool(false))
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        }
            }),
            env: std::rc::Rc::new(env.clone()),
        })?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        };
        }
    }
    Err(format!("no equation for clock_closed_exec{:?}", args))
}

fn z_ev_pid(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 1;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "ev_pid".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_ev_pid(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Ctor("VcEvent".into(), vec![Pat::Var("x1".into()), Pat::Var("x2".into()), Pat::Var("x3".into()), Pat::Var("x4".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return rt.lookup(&env, "x1");
        }
    }
    Err(format!("no equation for ev_pid{:?}", args))
}

fn z_treg_of(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 1;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "treg_of".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_treg_of(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Ctor("make_tso_state".into(), vec![Pat::Var("x1".into()), Pat::Var("x2".into()), Pat::Var("x3".into()), Pat::Var("x4".into()), Pat::Var("x5".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return rt.lookup(&env, "x3");
        }
    }
    Err(format!("no equation for treg_of{:?}", args))
}

fn z_tmem_of(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 1;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "tmem_of".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_tmem_of(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Ctor("make_tso_state".into(), vec![Pat::Var("x1".into()), Pat::Var("x2".into()), Pat::Var("x3".into()), Pat::Var("x4".into()), Pat::Var("x5".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return rt.lookup(&env, "x2");
        }
    }
    Err(format!("no equation for tmem_of{:?}", args))
}

fn z_tbuf_of(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 1;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "tbuf_of".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_tbuf_of(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Ctor("make_tso_state".into(), vec![Pat::Var("x1".into()), Pat::Var("x2".into()), Pat::Var("x3".into()), Pat::Var("x4".into()), Pat::Var("x5".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return rt.lookup(&env, "x5");
        }
    }
    Err(format!("no equation for tbuf_of{:?}", args))
}

fn z_initial_tso_state(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 0;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "initial_tso_state".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_initial_tso_state(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut values = Vec::new();
            values.push(GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["_".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                GResult::Ok(Val::Int(BigInt::from(0)))
            }),
            env: std::rc::Rc::new(env.clone()),
        })?);
            values.push(GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["_".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                GResult::Ok(Val::Int(BigInt::from(0)))
            }),
            env: std::rc::Rc::new(env.clone()),
        })?);
            values.push(GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["_".to_string(), "_".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                GResult::Ok(Val::Int(BigInt::from(0)))
            }),
            env: std::rc::Rc::new(env.clone()),
        })?);
            values.push(GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["_".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                GResult::Ok(Val::None)
            }),
            env: std::rc::Rc::new(env.clone()),
        })?);
            values.push(GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["_".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                {
            let mut values = Vec::new();
            GResult::Ok(Val::seq(values))
        }
            }),
            env: std::rc::Rc::new(env.clone()),
        })?);
            GResult::Ok(Val::ctor("make_tso_state", values))
        };
        }
    }
    Err(format!("no equation for initial_tso_state{:?}", args))
}

fn z_pc_of(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 1;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "pc_of".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_pc_of(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Ctor("make_state".into(), vec![Pat::Var("x1".into()), Pat::Var("x2".into()), Pat::Var("x3".into()), Pat::Var("x4".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return rt.lookup(&env, "x1");
        }
    }
    Err(format!("no equation for pc_of{:?}", args))
}

fn z_code(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 1;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "code".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_code(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Ctor("program_ext".into(), vec![Pat::Var("n_procs".into()), Pat::Var("n_vars".into()), Pat::Var("n_regs".into()), Pat::Var("n_mutexes".into()), Pat::Var("code".into()), Pat::Var("more".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return rt.lookup(&env, "code");
        }
    }
    Err(format!("no equation for code{:?}", args))
}

fn z_conflict(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 2;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "conflict".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_conflict(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("a".into()), Pat::Var("b".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return GResult::Ok(Val::Bool(as_bool(&GResult::Ok(Val::Bool(!as_bool(&{
            let left = {
            let mut value = rt.lookup(&env, "resource_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "a")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            let right = {
            let mut values = Vec::new();
            GResult::Ok(Val::ctor("RLocal", values))
        }?;
            GResult::Ok(Val::Bool(left == right))
        }?)?))?)? && as_bool(&GResult::Ok(Val::Bool(as_bool(&GResult::Ok(Val::Bool(!as_bool(&{
            let left = {
            let mut value = rt.lookup(&env, "resource_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "b")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            let right = {
            let mut values = Vec::new();
            GResult::Ok(Val::ctor("RLocal", values))
        }?;
            GResult::Ok(Val::Bool(left == right))
        }?)?))?)? && as_bool(&GResult::Ok(Val::Bool(as_bool(&{
            let left = {
            let mut value = rt.lookup(&env, "resource_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "a")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            let right = {
            let mut value = rt.lookup(&env, "resource_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "b")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            GResult::Ok(Val::Bool(left == right))
        }?)? && as_bool(&GResult::Ok(Val::Bool(as_bool(&{
            let mut value = rt.lookup(&env, "is_write")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "a")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)? || as_bool(&{
            let mut value = rt.lookup(&env, "is_write")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "b")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)?))?)?))?)?))?)?));
        }
    }
    Err(format!("no equation for conflict{:?}", args))
}

fn z_tso_code_explore(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 7;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "tso_code_explore".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_tso_code_explore(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Int(BigInt::from(0)), Pat::Var("p".into()), Pat::Var("s".into()), Pat::Var("sleep".into()), Pat::Var("w".into()), Pat::Var("es".into()), Pat::Var("c".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let value = GResult::Ok(Val::Bool(!as_bool(&{
            let mut value = rt.lookup(&env, "tso_terminal_exec")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)?))?;
            if let Some(env) = bind_case(&env, &Pat::Bool(true), &value)? {
                {
            let mut values = Vec::new();
            values.push({
            let mut values = Vec::new();
            GResult::Ok(Val::seq(values))
        }?);
            values.push(GResult::Ok(Val::Int(BigInt::from(0)))?);
            values.push(rt.lookup(&env, "one_nat")?);
            values.push({
            let mut values = Vec::new();
            GResult::Ok(Val::seq(values))
        }?);
            GResult::Ok(Val::ctor("TsoCodeOut", values))
        }
            } else if let Some(env) = bind_case(&env, &Pat::Bool(false), &value)? {
                {
            let value = {
            let mut value = rt.lookup(&env, "tso_finished_exec")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            if let Some(env) = bind_case(&env, &Pat::Bool(true), &value)? {
                {
            let mut values = Vec::new();
            values.push({
            let Val::Seq(left) = {
            let mut values = Vec::new();
            values.push({
            let mut values = Vec::new();
            GResult::Ok(Val::seq(values))
        }?);
            GResult::Ok(Val::seq(values))
        }? else { return Err("concat expects sequences".into()); };
            let Val::Seq(right) = {
            let mut values = Vec::new();
            GResult::Ok(Val::seq(values))
        }? else { return Err("concat expects sequences".into()); };
            let mut items = (*left).clone();
            items.extend(right.iter().cloned());
            GResult::Ok(Val::seq(items))
        }?);
            values.push(GResult::Ok(Val::Int(BigInt::from(0)))?);
            values.push(GResult::Ok(Val::Int(BigInt::from(0)))?);
            values.push({
            let mut values = Vec::new();
            GResult::Ok(Val::seq(values))
        }?);
            GResult::Ok(Val::ctor("TsoCodeOut", values))
        }
            } else if let Some(env) = bind_case(&env, &Pat::Bool(false), &value)? {
                {
            let mut values = Vec::new();
            values.push({
            let mut values = Vec::new();
            GResult::Ok(Val::seq(values))
        }?);
            values.push(rt.lookup(&env, "one_nat")?);
            values.push(GResult::Ok(Val::Int(BigInt::from(0)))?);
            values.push({
            let mut values = Vec::new();
            GResult::Ok(Val::seq(values))
        }?);
            GResult::Ok(Val::ctor("TsoCodeOut", values))
        }
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        }
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        };
        }
    }
    {
        let pats = vec![Pat::Ctor("Suc".into(), vec![Pat::Var("fuel".into())]), Pat::Var("p".into()), Pat::Var("s".into()), Pat::Var("sleep".into()), Pat::Var("w".into()), Pat::Var("es".into()), Pat::Var("c".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let value = {
            let mut value = rt.lookup(&env, "tso_terminal_exec")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            if let Some(env) = bind_case(&env, &Pat::Bool(true), &value)? {
                {
            let value = {
            let mut value = rt.lookup(&env, "tso_finished_exec")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            if let Some(env) = bind_case(&env, &Pat::Bool(true), &value)? {
                {
            let mut values = Vec::new();
            values.push({
            let Val::Seq(left) = {
            let mut values = Vec::new();
            values.push({
            let mut values = Vec::new();
            GResult::Ok(Val::seq(values))
        }?);
            GResult::Ok(Val::seq(values))
        }? else { return Err("concat expects sequences".into()); };
            let Val::Seq(right) = {
            let mut values = Vec::new();
            GResult::Ok(Val::seq(values))
        }? else { return Err("concat expects sequences".into()); };
            let mut items = (*left).clone();
            items.extend(right.iter().cloned());
            GResult::Ok(Val::seq(items))
        }?);
            values.push(GResult::Ok(Val::Int(BigInt::from(0)))?);
            values.push(GResult::Ok(Val::Int(BigInt::from(0)))?);
            values.push({
            let mut values = Vec::new();
            GResult::Ok(Val::seq(values))
        }?);
            GResult::Ok(Val::ctor("TsoCodeOut", values))
        }
            } else if let Some(env) = bind_case(&env, &Pat::Bool(false), &value)? {
                {
            let mut values = Vec::new();
            values.push({
            let mut values = Vec::new();
            GResult::Ok(Val::seq(values))
        }?);
            values.push(rt.lookup(&env, "one_nat")?);
            values.push(GResult::Ok(Val::Int(BigInt::from(0)))?);
            values.push({
            let mut values = Vec::new();
            GResult::Ok(Val::seq(values))
        }?);
            GResult::Ok(Val::ctor("TsoCodeOut", values))
        }
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        }
            } else if let Some(env) = bind_case(&env, &Pat::Bool(false), &value)? {
                {
            let mut value = rt.lookup(&env, "tso_code_loop")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = {
            let mut value = rt.lookup(&env, "tso_n_actors")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "fuel")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "sleep")?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "tso_code_ready")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "sleep")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "w")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "es")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "c")?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut values = Vec::new();
            GResult::Ok(Val::seq(values))
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        };
        }
    }
    Err(format!("no equation for tso_code_explore{:?}", args))
}

fn z_co_dead(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 1;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "co_dead".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_co_dead(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Ctor("CodeOut".into(), vec![Pat::Var("x1".into()), Pat::Var("x2".into()), Pat::Var("x3".into()), Pat::Var("x4".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return rt.lookup(&env, "x2");
        }
    }
    Err(format!("no equation for co_dead{:?}", args))
}

fn z_ev_vc(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 1;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "ev_vc".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_ev_vc(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Ctor("VcEvent".into(), vec![Pat::Var("x1".into()), Pat::Var("x2".into()), Pat::Var("x3".into()), Pat::Var("x4".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return rt.lookup(&env, "x4");
        }
    }
    Err(format!("no equation for ev_vc{:?}", args))
}

fn z_ev_op(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 1;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "ev_op".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_ev_op(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Ctor("VcEvent".into(), vec![Pat::Var("x1".into()), Pat::Var("x2".into()), Pat::Var("x3".into()), Pat::Var("x4".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return rt.lookup(&env, "x2");
        }
    }
    Err(format!("no equation for ev_op{:?}", args))
}

fn z_plus_nat(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 2;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "plus_nat".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_plus_nat(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Ctor("Suc".into(), vec![Pat::Var("m".into())]), Pat::Var("n".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut value = rt.lookup(&env, "plus_nat")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "m")?;
                value = rt.apply(value, arg)?;
                let arg = {
            let left = as_int(&rt.lookup(&env, "n")?)?;
            let right = as_int(&GResult::Ok(Val::Int(BigInt::from(1)))?)?;
            GResult::Ok(Val::Int(left + right))
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        };
        }
    }
    {
        let pats = vec![Pat::Int(BigInt::from(0)), Pat::Var("n".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return rt.lookup(&env, "n");
        }
    }
    Err(format!("no equation for plus_nat{:?}", args))
}

fn z_tso_clock0(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 0;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "tso_clock0".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_tso_clock0(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut values = Vec::new();
            values.push(GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["_".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                rt.lookup(&env, "vc_zero")
            }),
            env: std::rc::Rc::new(env.clone()),
        })?);
            values.push(GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["_".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                rt.lookup(&env, "vc_zero")
            }),
            env: std::rc::Rc::new(env.clone()),
        })?);
            values.push(GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["_".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                rt.lookup(&env, "vc_zero")
            }),
            env: std::rc::Rc::new(env.clone()),
        })?);
            GResult::Ok(Val::ctor("TsoClockState", values))
        };
        }
    }
    Err(format!("no equation for tso_clock0{:?}", args))
}

fn z_tpc_of(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 1;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "tpc_of".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_tpc_of(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Ctor("make_tso_state".into(), vec![Pat::Var("x1".into()), Pat::Var("x2".into()), Pat::Var("x3".into()), Pat::Var("x4".into()), Pat::Var("x5".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return rt.lookup(&env, "x1");
        }
    }
    Err(format!("no equation for tpc_of{:?}", args))
}

fn z_enabled_op(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 4;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "enabled_op".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_enabled_op(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("pa".into()), Pat::Var("p".into()), Pat::Ctor("Lock".into(), vec![Pat::Var("m".into())]), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return GResult::Ok(Val::Bool(as_bool(&{
            let mut value = rt.lookup(&env, "op_wf")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "pa")?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "m")?);
            GResult::Ok(Val::ctor("Lock", values))
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)? && as_bool(&{
            let left = {
            let mut value = rt.lookup(&env, "owner_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "m")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            let right = GResult::Ok(Val::None)?;
            GResult::Ok(Val::Bool(left == right))
        }?)?));
        }
    }
    {
        let pats = vec![Pat::Var("pa".into()), Pat::Var("p".into()), Pat::Ctor("Unlock".into(), vec![Pat::Var("m".into())]), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return GResult::Ok(Val::Bool(as_bool(&{
            let mut value = rt.lookup(&env, "op_wf")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "pa")?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "m")?);
            GResult::Ok(Val::ctor("Unlock", values))
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)? && as_bool(&{
            let left = {
            let mut value = rt.lookup(&env, "owner_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "m")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            let right = {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "p")?);
            GResult::Ok(Val::ctor("some", values))
        }?;
            GResult::Ok(Val::Bool(left == right))
        }?)?));
        }
    }
    {
        let pats = vec![Pat::Var("pa".into()), Pat::Var("p".into()), Pat::Ctor("Read".into(), vec![Pat::Var("v".into()), Pat::Var("va".into())]), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut value = rt.lookup(&env, "op_wf")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "pa")?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "v")?);
            values.push(rt.lookup(&env, "va")?);
            GResult::Ok(Val::ctor("Read", values))
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        };
        }
    }
    {
        let pats = vec![Pat::Var("pa".into()), Pat::Var("p".into()), Pat::Ctor("WriteConst".into(), vec![Pat::Var("v".into()), Pat::Var("va".into())]), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut value = rt.lookup(&env, "op_wf")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "pa")?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "v")?);
            values.push(rt.lookup(&env, "va")?);
            GResult::Ok(Val::ctor("WriteConst", values))
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        };
        }
    }
    {
        let pats = vec![Pat::Var("pa".into()), Pat::Var("p".into()), Pat::Ctor("WriteRegAdd".into(), vec![Pat::Var("v".into()), Pat::Var("va".into()), Pat::Var("vb".into())]), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut value = rt.lookup(&env, "op_wf")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "pa")?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "v")?);
            values.push(rt.lookup(&env, "va")?);
            values.push(rt.lookup(&env, "vb")?);
            GResult::Ok(Val::ctor("WriteRegAdd", values))
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        };
        }
    }
    {
        let pats = vec![Pat::Var("pa".into()), Pat::Var("p".into()), Pat::Ctor("Cas".into(), vec![Pat::Var("v".into()), Pat::Var("va".into()), Pat::Var("vb".into()), Pat::Var("vc".into())]), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut value = rt.lookup(&env, "op_wf")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "pa")?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "v")?);
            values.push(rt.lookup(&env, "va")?);
            values.push(rt.lookup(&env, "vb")?);
            values.push(rt.lookup(&env, "vc")?);
            GResult::Ok(Val::ctor("Cas", values))
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        };
        }
    }
    {
        let pats = vec![Pat::Var("pa".into()), Pat::Var("p".into()), Pat::Ctor("JumpIfZero".into(), vec![Pat::Var("v".into()), Pat::Var("va".into())]), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut value = rt.lookup(&env, "op_wf")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "pa")?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "v")?);
            values.push(rt.lookup(&env, "va")?);
            GResult::Ok(Val::ctor("JumpIfZero", values))
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        };
        }
    }
    {
        let pats = vec![Pat::Var("pa".into()), Pat::Var("p".into()), Pat::Ctor("Fence".into(), vec![]), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut value = rt.lookup(&env, "op_wf")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "pa")?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut values = Vec::new();
            GResult::Ok(Val::ctor("Fence", values))
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        };
        }
    }
    Err(format!("no equation for enabled_op{:?}", args))
}

fn z_resource_of(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 1;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "resource_of".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_resource_of(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Ctor("Read".into(), vec![Pat::Var("x".into()), Pat::Var("uu".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "x")?);
            GResult::Ok(Val::ctor("RMem", values))
        };
        }
    }
    {
        let pats = vec![Pat::Ctor("WriteConst".into(), vec![Pat::Var("x".into()), Pat::Var("uv".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "x")?);
            GResult::Ok(Val::ctor("RMem", values))
        };
        }
    }
    {
        let pats = vec![Pat::Ctor("WriteRegAdd".into(), vec![Pat::Var("x".into()), Pat::Var("uw".into()), Pat::Var("ux".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "x")?);
            GResult::Ok(Val::ctor("RMem", values))
        };
        }
    }
    {
        let pats = vec![Pat::Ctor("Cas".into(), vec![Pat::Var("x".into()), Pat::Var("uy".into()), Pat::Var("uz".into()), Pat::Var("va".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "x")?);
            GResult::Ok(Val::ctor("RMem", values))
        };
        }
    }
    {
        let pats = vec![Pat::Ctor("Lock".into(), vec![Pat::Var("m".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "m")?);
            GResult::Ok(Val::ctor("RMutex", values))
        };
        }
    }
    {
        let pats = vec![Pat::Ctor("Unlock".into(), vec![Pat::Var("m".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "m")?);
            GResult::Ok(Val::ctor("RMutex", values))
        };
        }
    }
    {
        let pats = vec![Pat::Ctor("JumpIfZero".into(), vec![Pat::Var("vb".into()), Pat::Var("vc".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut values = Vec::new();
            GResult::Ok(Val::ctor("RLocal", values))
        };
        }
    }
    {
        let pats = vec![Pat::Ctor("Fence".into(), vec![])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut values = Vec::new();
            GResult::Ok(Val::ctor("RLocal", values))
        };
        }
    }
    Err(format!("no equation for resource_of{:?}", args))
}

fn z_terminal_exec(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 2;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "terminal_exec".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_terminal_exec(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("p".into()), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut value = rt.lookup(&env, "all_interval_nat")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["pa".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                GResult::Ok(Val::Bool(!as_bool(&{
            let mut value = rt.lookup(&env, "enabled")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "pa")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)?))
            }),
            env: std::rc::Rc::new(env.clone()),
        })?;
                value = rt.apply(value, arg)?;
                let arg = GResult::Ok(Val::Int(BigInt::from(0)))?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "n_procs")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        };
        }
    }
    Err(format!("no equation for terminal_exec{:?}", args))
}

fn z_finished_exec(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 2;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "finished_exec".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_finished_exec(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("p".into()), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut value = rt.lookup(&env, "all_interval_nat")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["pa".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                {
            let left = {
            let mut value = rt.lookup(&env, "pc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "pa")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            let right = match {
            let mut value = rt.lookup(&env, "code")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "pa")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }? {
            Val::Seq(items) => GResult::Ok(Val::Int(BigInt::from(items.len()))),
            other => Err(format!("# expects a sequence, got {other:?}")),
        }?;
            GResult::Ok(Val::Bool(left == right))
        }
            }),
            env: std::rc::Rc::new(env.clone()),
        })?;
                value = rt.apply(value, arg)?;
                let arg = GResult::Ok(Val::Int(BigInt::from(0)))?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "n_procs")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        };
        }
    }
    Err(format!("no equation for finished_exec{:?}", args))
}

fn z_tso_code_search(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 3;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "tso_code_search".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_tso_code_search(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("fuel".into()), Pat::Var("p".into()), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut value = rt.lookup(&env, "tso_code_explore")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "fuel")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut values = Vec::new();
            GResult::Ok(Val::seq(values))
        }?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut values = Vec::new();
            values.push({
            let mut values = Vec::new();
            GResult::Ok(Val::seq(values))
        }?);
            GResult::Ok(Val::ctor("CNode", values))
        }?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut values = Vec::new();
            GResult::Ok(Val::seq(values))
        }?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "tso_clock0")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        };
        }
    }
    Err(format!("no equation for tso_code_search{:?}", args))
}

fn z_code_race_pairs(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 4;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "code_race_pairs".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_code_race_pairs(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("uu".into()), Pat::Var("uv".into()), Pat::Var("uw".into()), Pat::Seq(vec![])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut values = Vec::new();
            GResult::Ok(Val::seq(values))
        };
        }
    }
    {
        let pats = vec![Pat::Var("es".into()), Pat::Var("q".into()), Pat::Var("a".into()), Pat::Concat(Box::new(Pat::Seq(vec![Pat::Var("i".into())])), Box::new(Pat::Var("rest".into())))];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let Val::Seq(left) = {
            let mut values = Vec::new();
            values.push({
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "i")?);
            values.push({
            let mut value = rt.lookup(&env, "clock_reversal_seq")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "es")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "i")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "q")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?);
            GResult::Ok(Val::tuple(values))
        }?);
            GResult::Ok(Val::seq(values))
        }? else { return Err("concat expects sequences".into()); };
            let Val::Seq(right) = {
            let mut value = rt.lookup(&env, "code_race_pairs")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "es")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "q")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "a")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "rest")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }? else { return Err("concat expects sequences".into()); };
            let mut items = (*left).clone();
            items.extend(right.iter().cloned());
            GResult::Ok(Val::seq(items))
        };
        }
    }
    Err(format!("no equation for code_race_pairs{:?}", args))
}

fn z_code_race_items(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 3;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "code_race_items".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_code_race_items(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("es".into()), Pat::Var("q".into()), Pat::Var("a".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut value = rt.lookup(&env, "code_race_pairs")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "es")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "q")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "a")?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "code_race_indices")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "es")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "q")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "a")?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "code_range")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = match rt.lookup(&env, "es")? {
            Val::Seq(items) => GResult::Ok(Val::Int(BigInt::from(items.len()))),
            other => Err(format!("# expects a sequence, got {other:?}")),
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        };
        }
    }
    Err(format!("no equation for code_race_items{:?}", args))
}

fn z_map_option(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 2;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "map_option".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_map_option(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("f".into()), Pat::None];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return GResult::Ok(Val::None);
        }
    }
    {
        let pats = vec![Pat::Var("f".into()), Pat::Ctor("some".into(), vec![Pat::Var("x2".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut values = Vec::new();
            values.push({
            let fun = rt.lookup(&env, "f")?;
            let arg = rt.lookup(&env, "x2")?;
            rt.apply(fun, arg)
        }?);
            GResult::Ok(Val::ctor("some", values))
        };
        }
    }
    Err(format!("no equation for map_option{:?}", args))
}

fn z_tso_code_sleep(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 4;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "tso_code_sleep".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_tso_code_sleep(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("uu".into()), Pat::Var("uv".into()), Pat::Var("uw".into()), Pat::Seq(vec![])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut values = Vec::new();
            GResult::Ok(Val::seq(values))
        };
        }
    }
    {
        let pats = vec![Pat::Var("p".into()), Pat::Var("s".into()), Pat::Var("actor".into()), Pat::Concat(Box::new(Pat::Seq(vec![Pat::Var("q".into())])), Box::new(Pat::Var("qs".into())))];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let value = GResult::Ok(Val::Bool(!as_bool(&{
            let mut value = rt.lookup(&env, "tso_has_action")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "q")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)?))?;
            if let Some(env) = bind_case(&env, &Pat::Bool(true), &value)? {
                {
            let Val::Seq(left) = {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "q")?);
            GResult::Ok(Val::seq(values))
        }? else { return Err("concat expects sequences".into()); };
            let Val::Seq(right) = {
            let mut value = rt.lookup(&env, "tso_code_sleep")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "actor")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "qs")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }? else { return Err("concat expects sequences".into()); };
            let mut items = (*left).clone();
            items.extend(right.iter().cloned());
            GResult::Ok(Val::seq(items))
        }
            } else if let Some(env) = bind_case(&env, &Pat::Bool(false), &value)? {
                {
            let value = {
            let left = rt.lookup(&env, "q")?;
            let right = rt.lookup(&env, "actor")?;
            GResult::Ok(Val::Bool(left == right))
        }?;
            if let Some(env) = bind_case(&env, &Pat::Bool(true), &value)? {
                {
            let mut value = rt.lookup(&env, "tso_code_sleep")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "actor")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "qs")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }
            } else if let Some(env) = bind_case(&env, &Pat::Bool(false), &value)? {
                {
            let value = {
            let mut value = rt.lookup(&env, "tso_independent")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "q")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "actor")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            if let Some(env) = bind_case(&env, &Pat::Bool(true), &value)? {
                {
            let Val::Seq(left) = {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "q")?);
            GResult::Ok(Val::seq(values))
        }? else { return Err("concat expects sequences".into()); };
            let Val::Seq(right) = {
            let mut value = rt.lookup(&env, "tso_code_sleep")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "actor")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "qs")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }? else { return Err("concat expects sequences".into()); };
            let mut items = (*left).clone();
            items.extend(right.iter().cloned());
            GResult::Ok(Val::seq(items))
        }
            } else if let Some(env) = bind_case(&env, &Pat::Bool(false), &value)? {
                {
            let mut value = rt.lookup(&env, "tso_code_sleep")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "actor")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "qs")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        }
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        }
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        };
        }
    }
    Err(format!("no equation for tso_code_sleep{:?}", args))
}

fn z_tso_code_ready(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 4;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "tso_code_ready".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_tso_code_ready(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("p".into()), Pat::Var("s".into()), Pat::Var("sleep".into()), Pat::Var("w".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let rhs = {
            let mut value = rt.lookup(&env, "ct_remove")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "sleep")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "w")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            let env = bind_let(&env, &Pat::Var("f_w".into()), &rhs)?;
            {
            let value = {
            let mut value = rt.lookup(&env, "ct_open")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "f_w")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            if let Some(env) = bind_case(&env, &Pat::Bool(true), &value)? {
                {
            let mut value = rt.lookup(&env, "ct_seed")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = {
            let mut value = rt.lookup(&env, "tso_code_awake")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "sleep")?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "tso_actor_order")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "f_w")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }
            } else if let Some(env) = bind_case(&env, &Pat::Bool(false), &value)? {
                rt.lookup(&env, "f_w")
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        }
        };
        }
    }
    Err(format!("no equation for tso_code_ready{:?}", args))
}

fn z_tso_code_empty(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 0;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "tso_code_empty".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_tso_code_empty(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut values = Vec::new();
            values.push({
            let mut values = Vec::new();
            GResult::Ok(Val::seq(values))
        }?);
            values.push(GResult::Ok(Val::Int(BigInt::from(0)))?);
            values.push(GResult::Ok(Val::Int(BigInt::from(0)))?);
            values.push({
            let mut values = Vec::new();
            GResult::Ok(Val::seq(values))
        }?);
            GResult::Ok(Val::ctor("TsoCodeOut", values))
        };
        }
    }
    Err(format!("no equation for tso_code_empty{:?}", args))
}

fn z_tso_code_awake(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 4;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "tso_code_awake".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_tso_code_awake(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("uu".into()), Pat::Var("uv".into()), Pat::Var("uw".into()), Pat::Seq(vec![])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut values = Vec::new();
            GResult::Ok(Val::seq(values))
        };
        }
    }
    {
        let pats = vec![Pat::Var("p".into()), Pat::Var("s".into()), Pat::Var("sleep".into()), Pat::Concat(Box::new(Pat::Seq(vec![Pat::Var("actor".into())])), Box::new(Pat::Var("actors".into())))];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let value = GResult::Ok(Val::Bool(as_bool(&{
            let mut value = rt.lookup(&env, "tso_enabled")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "actor")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)? && as_bool(&GResult::Ok(Val::Bool(!as_bool(&{
            let mut value = rt.lookup(&env, "code_mem")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "actor")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "sleep")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)?))?)?))?;
            if let Some(env) = bind_case(&env, &Pat::Bool(true), &value)? {
                {
            let Val::Seq(left) = {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "actor")?);
            GResult::Ok(Val::seq(values))
        }? else { return Err("concat expects sequences".into()); };
            let Val::Seq(right) = {
            let mut value = rt.lookup(&env, "tso_code_awake")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "sleep")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "actors")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }? else { return Err("concat expects sequences".into()); };
            let mut items = (*left).clone();
            items.extend(right.iter().cloned());
            GResult::Ok(Val::seq(items))
        }
            } else if let Some(env) = bind_case(&env, &Pat::Bool(false), &value)? {
                {
            let mut value = rt.lookup(&env, "tso_code_awake")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "sleep")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "actors")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        };
        }
    }
    Err(format!("no equation for tso_code_awake{:?}", args))
}

fn z_code_next_race(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 4;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "code_next_race".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_code_next_race(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("es".into()), Pat::Var("i".into()), Pat::Var("q".into()), Pat::Var("a".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return GResult::Ok(Val::Bool(as_bool(&{
            let left = rt.lookup(&env, "i")?;
            let right = match rt.lookup(&env, "es")? {
            Val::Seq(items) => GResult::Ok(Val::Int(BigInt::from(items.len()))),
            other => Err(format!("# expects a sequence, got {other:?}")),
        }?;
            GResult::Ok(Val::Bool(as_int(&left)? < as_int(&right)?))
        }?)? && as_bool(&GResult::Ok(Val::Bool(as_bool(&GResult::Ok(Val::Bool(!as_bool(&{
            let left = {
            let mut value = rt.lookup(&env, "ev_pid")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = {
            let mut value = rt.lookup(&env, "nth")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "es")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "i")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            let right = rt.lookup(&env, "q")?;
            GResult::Ok(Val::Bool(left == right))
        }?)?))?)? && as_bool(&GResult::Ok(Val::Bool(as_bool(&{
            let mut value = rt.lookup(&env, "conflict")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = {
            let mut value = rt.lookup(&env, "ev_op")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = {
            let mut value = rt.lookup(&env, "nth")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "es")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "i")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "a")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)? && as_bool(&GResult::Ok(Val::Bool(as_bool(&GResult::Ok(Val::Bool(!as_bool(&{
            let mut value = rt.lookup(&env, "clock_closed_exec")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "es")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "i")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)?))?)? && as_bool(&GResult::Ok(Val::Bool(!as_bool(&{
            let mut value = rt.lookup(&env, "exists_upto")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = match rt.lookup(&env, "es")? {
            Val::Seq(items) => GResult::Ok(Val::Int(BigInt::from(items.len()))),
            other => Err(format!("# expects a sequence, got {other:?}")),
        }?;
                value = rt.apply(value, arg)?;
                let arg = GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["m".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                {
            let value = {
            let left = rt.lookup(&env, "i")?;
            let right = rt.lookup(&env, "m")?;
            GResult::Ok(Val::Bool(as_int(&left)? < as_int(&right)?))
        }?;
            if let Some(env) = bind_case(&env, &Pat::Bool(true), &value)? {
                GResult::Ok(Val::Bool(as_bool(&{
            let left = {
            let mut value = rt.lookup(&env, "ev_pid")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = {
            let mut value = rt.lookup(&env, "nth")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "es")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "m")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            let right = rt.lookup(&env, "q")?;
            GResult::Ok(Val::Bool(left == right))
        }?)? && as_bool(&{
            let mut value = rt.lookup(&env, "sees")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "es")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "m")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "i")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)?))
            } else if let Some(env) = bind_case(&env, &Pat::Bool(false), &value)? {
                GResult::Ok(Val::Bool(false))
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        }
            }),
            env: std::rc::Rc::new(env.clone()),
        })?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)?))?)?))?)?))?)?))?)?));
        }
    }
    Err(format!("no equation for code_next_race{:?}", args))
}

fn z_one_nat(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 0;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "one_nat".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_one_nat(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return GResult::Ok(Val::Int(BigInt::from(1)));
        }
    }
    Err(format!("no equation for one_nat{:?}", args))
}

fn z_max(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 2;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "max".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_max(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("a".into()), Pat::Var("b".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let value = {
            let mut value = rt.lookup(&env, "less_eq")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "a")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "b")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            if let Some(env) = bind_case(&env, &Pat::Bool(true), &value)? {
                rt.lookup(&env, "b")
            } else if let Some(env) = bind_case(&env, &Pat::Bool(false), &value)? {
                rt.lookup(&env, "a")
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        };
        }
    }
    Err(format!("no equation for max{:?}", args))
}

fn z_tso_sees(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 4;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "tso_sees".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_tso_sees(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("p".into()), Pat::Var("es".into()), Pat::Var("j".into()), Pat::Var("i".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return GResult::Ok(Val::Bool(as_bool(&{
            let left = rt.lookup(&env, "i")?;
            let right = rt.lookup(&env, "j")?;
            GResult::Ok(Val::Bool(as_int(&left)? < as_int(&right)?))
        }?)? && as_bool(&GResult::Ok(Val::Bool(as_bool(&{
            let left = rt.lookup(&env, "j")?;
            let right = match rt.lookup(&env, "es")? {
            Val::Seq(items) => GResult::Ok(Val::Int(BigInt::from(items.len()))),
            other => Err(format!("# expects a sequence, got {other:?}")),
        }?;
            GResult::Ok(Val::Bool(as_int(&left)? < as_int(&right)?))
        }?)? && as_bool(&{
            let left = {
            let mut value = rt.lookup(&env, "tso_ev_time")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = {
            let mut value = rt.lookup(&env, "nth")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "es")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "i")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            let right = {
            let mut value = rt.lookup(&env, "tso_ev_vc")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = {
            let mut value = rt.lookup(&env, "nth")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "es")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "j")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "tso_actor_rank")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "tso_ev_actor")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = {
            let mut value = rt.lookup(&env, "nth")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "es")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "i")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            GResult::Ok(Val::Bool(as_int(&left)? <= as_int(&right)?))
        }?)?))?)?));
        }
    }
    Err(format!("no equation for tso_sees{:?}", args))
}

fn z_tso_enabled_op(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 4;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "tso_enabled_op".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_tso_enabled_op(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("pa".into()), Pat::Var("p".into()), Pat::Ctor("Lock".into(), vec![Pat::Var("m".into())]), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return GResult::Ok(Val::Bool(as_bool(&{
            let mut value = rt.lookup(&env, "op_wf")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "pa")?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "m")?);
            GResult::Ok(Val::ctor("Lock", values))
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)? && as_bool(&GResult::Ok(Val::Bool(as_bool(&{
            let left = {
            let mut value = rt.lookup(&env, "towner_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "m")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            let right = GResult::Ok(Val::None)?;
            GResult::Ok(Val::Bool(left == right))
        }?)? && as_bool(&{
            let mut value = rt.lookup(&env, "null")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = {
            let mut value = rt.lookup(&env, "tbuf_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)?))?)?));
        }
    }
    {
        let pats = vec![Pat::Var("pa".into()), Pat::Var("p".into()), Pat::Ctor("Unlock".into(), vec![Pat::Var("m".into())]), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return GResult::Ok(Val::Bool(as_bool(&{
            let mut value = rt.lookup(&env, "op_wf")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "pa")?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "m")?);
            GResult::Ok(Val::ctor("Unlock", values))
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)? && as_bool(&{
            let left = {
            let mut value = rt.lookup(&env, "towner_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "m")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            let right = {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "p")?);
            GResult::Ok(Val::ctor("some", values))
        }?;
            GResult::Ok(Val::Bool(left == right))
        }?)?));
        }
    }
    {
        let pats = vec![Pat::Var("pa".into()), Pat::Var("p".into()), Pat::Ctor("Cas".into(), vec![Pat::Var("x".into()), Pat::Var("e".into()), Pat::Var("n".into()), Pat::Var("r".into())]), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return GResult::Ok(Val::Bool(as_bool(&{
            let mut value = rt.lookup(&env, "op_wf")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "pa")?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "x")?);
            values.push(rt.lookup(&env, "e")?);
            values.push(rt.lookup(&env, "n")?);
            values.push(rt.lookup(&env, "r")?);
            GResult::Ok(Val::ctor("Cas", values))
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)? && as_bool(&{
            let mut value = rt.lookup(&env, "null")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = {
            let mut value = rt.lookup(&env, "tbuf_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)?));
        }
    }
    {
        let pats = vec![Pat::Var("pa".into()), Pat::Var("p".into()), Pat::Ctor("Fence".into(), vec![]), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut value = rt.lookup(&env, "null")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = {
            let mut value = rt.lookup(&env, "tbuf_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        };
        }
    }
    {
        let pats = vec![Pat::Var("pa".into()), Pat::Var("p".into()), Pat::Ctor("Read".into(), vec![Pat::Var("v".into()), Pat::Var("va".into())]), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut value = rt.lookup(&env, "op_wf")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "pa")?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "v")?);
            values.push(rt.lookup(&env, "va")?);
            GResult::Ok(Val::ctor("Read", values))
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        };
        }
    }
    {
        let pats = vec![Pat::Var("pa".into()), Pat::Var("p".into()), Pat::Ctor("WriteConst".into(), vec![Pat::Var("v".into()), Pat::Var("va".into())]), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut value = rt.lookup(&env, "op_wf")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "pa")?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "v")?);
            values.push(rt.lookup(&env, "va")?);
            GResult::Ok(Val::ctor("WriteConst", values))
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        };
        }
    }
    {
        let pats = vec![Pat::Var("pa".into()), Pat::Var("p".into()), Pat::Ctor("WriteRegAdd".into(), vec![Pat::Var("v".into()), Pat::Var("va".into()), Pat::Var("vb".into())]), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut value = rt.lookup(&env, "op_wf")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "pa")?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "v")?);
            values.push(rt.lookup(&env, "va")?);
            values.push(rt.lookup(&env, "vb")?);
            GResult::Ok(Val::ctor("WriteRegAdd", values))
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        };
        }
    }
    {
        let pats = vec![Pat::Var("pa".into()), Pat::Var("p".into()), Pat::Ctor("JumpIfZero".into(), vec![Pat::Var("v".into()), Pat::Var("va".into())]), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut value = rt.lookup(&env, "op_wf")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "pa")?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "v")?);
            values.push(rt.lookup(&env, "va")?);
            GResult::Ok(Val::ctor("JumpIfZero", values))
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        };
        }
    }
    Err(format!("no equation for tso_enabled_op{:?}", args))
}

fn z_tso_code_next(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 6;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "tso_code_next".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_tso_code_next(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("uu".into()), Pat::Var("uv".into()), Pat::Var("uw".into()), Pat::Var("ux".into()), Pat::Var("uy".into()), Pat::Seq(vec![])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return GResult::Ok(Val::None);
        }
    }
    {
        let pats = vec![Pat::Var("p".into()), Pat::Var("s".into()), Pat::Var("sleep".into()), Pat::Var("w".into()), Pat::Var("done".into()), Pat::Concat(Box::new(Pat::Seq(vec![Pat::Var("actor".into())])), Box::new(Pat::Var("actors".into())))];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let value = GResult::Ok(Val::Bool(as_bool(&GResult::Ok(Val::Bool(!as_bool(&{
            let mut value = rt.lookup(&env, "code_mem")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "actor")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "done")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)?))?)? && as_bool(&GResult::Ok(Val::Bool(as_bool(&{
            let mut value = rt.lookup(&env, "tso_enabled")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "actor")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)? && as_bool(&GResult::Ok(Val::Bool(as_bool(&GResult::Ok(Val::Bool(!as_bool(&{
            let mut value = rt.lookup(&env, "code_mem")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "actor")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "sleep")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)?))?)? && as_bool(&{
            let mut value = rt.lookup(&env, "ct_is_root")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "w")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "actor")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)?))?)?))?)?))?;
            if let Some(env) = bind_case(&env, &Pat::Bool(true), &value)? {
                {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "actor")?);
            GResult::Ok(Val::ctor("some", values))
        }
            } else if let Some(env) = bind_case(&env, &Pat::Bool(false), &value)? {
                {
            let mut value = rt.lookup(&env, "tso_code_next")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "sleep")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "w")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "done")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "actors")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        };
        }
    }
    Err(format!("no equation for tso_code_next{:?}", args))
}

fn z_tso_code_loop(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 9;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "tso_code_loop".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_tso_code_loop(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Int(BigInt::from(0)), Pat::Var("fuel".into()), Pat::Var("p".into()), Pat::Var("s".into()), Pat::Var("sleep".into()), Pat::Var("w".into()), Pat::Var("es".into()), Pat::Var("c".into()), Pat::Var("done".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return rt.lookup(&env, "tso_code_empty");
        }
    }
    {
        let pats = vec![Pat::Ctor("Suc".into(), vec![Pat::Var("n".into())]), Pat::Var("fuel".into()), Pat::Var("p".into()), Pat::Var("s".into()), Pat::Var("sleep".into()), Pat::Var("w".into()), Pat::Var("es".into()), Pat::Var("c".into()), Pat::Var("done".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let value = {
            let mut value = rt.lookup(&env, "tso_code_next")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "sleep")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "w")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "done")?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "tso_actor_order")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            if let Some(env) = bind_case(&env, &Pat::None, &value)? {
                rt.lookup(&env, "tso_code_empty")
            } else if let Some(env) = bind_case(&env, &Pat::Ctor("some".into(), vec![Pat::Var("actor".into())]), &value)? {
                {
            let rhs = {
            let mut value = rt.lookup(&env, "tso_code_race_items")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "es")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "actor")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            let env = bind_let(&env, &Pat::Var("f_found".into()), &rhs)?;
            {
            let rhs = {
            let mut value = rt.lookup(&env, "code_insert_races")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = match rt.lookup(&env, "es")? {
            Val::Seq(items) => GResult::Ok(Val::Int(BigInt::from(items.len()))),
            other => Err(format!("# expects a sequence, got {other:?}")),
        }?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "f_found")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "w")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            let env = bind_let(&env, &Pat::Var("f_w1".into()), &rhs)?;
            {
            let rhs = {
            let mut value = rt.lookup(&env, "tso_extend_event")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "actor")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "es")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "c")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            let env = bind_let(&env, &Pat::Var("f_child".into()), &rhs)?;
            {
            let rhs = {
            let mut value = rt.lookup(&env, "tso_capture")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "actor")?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "tso_actor_op")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "actor")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            let env = bind_let(&env, &Pat::Var("f_undo".into()), &rhs)?;
            {
            let rhs = {
            let mut value = rt.lookup(&env, "tso_exec")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "actor")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            let env = bind_let(&env, &Pat::Var("f_s1".into()), &rhs)?;
            {
            let rhs = {
            let mut value = rt.lookup(&env, "tso_code_explore")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "fuel")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "f_s1")?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "tso_code_sleep")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "actor")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "sleep")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "ct_child")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "f_w1")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "actor")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "fst")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "f_child")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "snd")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "f_child")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            let env = bind_let(&env, &Pat::Var("f_rec".into()), &rhs)?;
            {
            let rhs = {
            let mut value = rt.lookup(&env, "tso_undo_op")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "f_undo")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "f_s1")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            let env = bind_let(&env, &Pat::Var("f_s_back".into()), &rhs)?;
            {
            let rhs = {
            let mut value = rt.lookup(&env, "code_insert_races")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = match rt.lookup(&env, "es")? {
            Val::Seq(items) => GResult::Ok(Val::Int(BigInt::from(items.len()))),
            other => Err(format!("# expects a sequence, got {other:?}")),
        }?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "tco_races")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "f_rec")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "f_w1")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            let env = bind_let(&env, &Pat::Var("f_w2".into()), &rhs)?;
            {
            let rhs = {
            let mut value = rt.lookup(&env, "tso_code_loop")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "n")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "fuel")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "f_s_back")?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "code_ins")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "actor")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "sleep")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "f_w2")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "es")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "c")?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "code_ins")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "actor")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "done")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            let env = bind_let(&env, &Pat::Var("f_rest".into()), &rhs)?;
            {
            let rhs = {
            let Val::Seq(left) = rt.lookup(&env, "f_found")? else { return Err("concat expects sequences".into()); };
            let Val::Seq(right) = {
            let Val::Seq(left) = {
            let mut value = rt.lookup(&env, "code_ancestor")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = match rt.lookup(&env, "es")? {
            Val::Seq(items) => GResult::Ok(Val::Int(BigInt::from(items.len()))),
            other => Err(format!("# expects a sequence, got {other:?}")),
        }?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "tco_races")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "f_rec")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }? else { return Err("concat expects sequences".into()); };
            let Val::Seq(right) = {
            let mut value = rt.lookup(&env, "tco_races")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "f_rest")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }? else { return Err("concat expects sequences".into()); };
            let mut items = (*left).clone();
            items.extend(right.iter().cloned());
            GResult::Ok(Val::seq(items))
        }? else { return Err("concat expects sequences".into()); };
            let mut items = (*left).clone();
            items.extend(right.iter().cloned());
            GResult::Ok(Val::seq(items))
        }?;
            let env = bind_let(&env, &Pat::Var("f_a".into()), &rhs)?;
            {
            let mut value = rt.lookup(&env, "tso_code_join")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "actor")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "f_rec")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "f_rest")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "f_a")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        };
        }
    }
    Err(format!("no equation for tso_code_loop{:?}", args))
}

fn z_tso_code_join(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 4;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "tso_code_join".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_tso_code_join(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("actor".into()), Pat::Var("rec".into()), Pat::Var("rest".into()), Pat::Var("found_races".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut values = Vec::new();
            values.push({
            let Val::Seq(left) = {
            let mut value = rt.lookup(&env, "map")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "actor")?);
            GResult::Ok(Val::ctor("Cons", values))
        }?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "tco_traces")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "rec")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }? else { return Err("concat expects sequences".into()); };
            let Val::Seq(right) = {
            let mut value = rt.lookup(&env, "tco_traces")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "rest")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }? else { return Err("concat expects sequences".into()); };
            let mut items = (*left).clone();
            items.extend(right.iter().cloned());
            GResult::Ok(Val::seq(items))
        }?);
            values.push({
            let mut value = rt.lookup(&env, "plus_nat")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = {
            let mut value = rt.lookup(&env, "tco_dead")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "rec")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "tco_dead")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "rest")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?);
            values.push({
            let mut value = rt.lookup(&env, "plus_nat")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = {
            let mut value = rt.lookup(&env, "tco_pruned")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "rec")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "tco_pruned")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "rest")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?);
            values.push(rt.lookup(&env, "found_races")?);
            GResult::Ok(Val::ctor("TsoCodeOut", values))
        };
        }
    }
    Err(format!("no equation for tso_code_join{:?}", args))
}

fn z_code_ancestor(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 2;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "code_ancestor".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_code_ancestor(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("uu".into()), Pat::Seq(vec![])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut values = Vec::new();
            GResult::Ok(Val::seq(values))
        };
        }
    }
    {
        let pats = vec![Pat::Var("d".into()), Pat::Concat(Box::new(Pat::Seq(vec![Pat::Var("r".into())])), Box::new(Pat::Var("rs".into())))];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let value = {
            let left = {
            let mut value = rt.lookup(&env, "fst")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "r")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            let right = rt.lookup(&env, "d")?;
            GResult::Ok(Val::Bool(left == right))
        }?;
            if let Some(env) = bind_case(&env, &Pat::Bool(true), &value)? {
                {
            let mut value = rt.lookup(&env, "code_ancestor")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "d")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "rs")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }
            } else if let Some(env) = bind_case(&env, &Pat::Bool(false), &value)? {
                {
            let Val::Seq(left) = {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "r")?);
            GResult::Ok(Val::seq(values))
        }? else { return Err("concat expects sequences".into()); };
            let Val::Seq(right) = {
            let mut value = rt.lookup(&env, "code_ancestor")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "d")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "rs")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }? else { return Err("concat expects sequences".into()); };
            let mut items = (*left).clone();
            items.extend(right.iter().cloned());
            GResult::Ok(Val::seq(items))
        }
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        };
        }
    }
    Err(format!("no equation for code_ancestor{:?}", args))
}

fn z_tso_exec(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 3;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "tso_exec".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_tso_exec(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("p".into()), Pat::Var("actor".into()), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let value = rt.lookup(&env, "actor")?;
            if let Some(env) = bind_case(&env, &Pat::Ctor("AProc".into(), vec![Pat::Var("pa".into())]), &value)? {
                {
            let mut value = rt.lookup(&env, "tso_exec_op")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "pa")?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "the")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = {
            let mut value = rt.lookup(&env, "tso_next_op")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "pa")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }
            } else if let Some(env) = bind_case(&env, &Pat::Ctor("AFlush".into(), vec![Pat::Var("p".into())]), &value)? {
                {
            let mut value = rt.lookup(&env, "tso_flush")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        };
        }
    }
    Err(format!("no equation for tso_exec{:?}", args))
}

fn z_undo_op(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 2;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "undo_op".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_undo_op(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Ctor("UPc".into(), vec![Pat::Var("p".into()), Pat::Var("k".into())]), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut value = rt.lookup(&env, "update_pc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["_".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "pc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new(rt.lookup(&env, "p")?),
            value: Box::new(rt.lookup(&env, "k")?),
        })))
            }),
            env: std::rc::Rc::new(env.clone()),
        })?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        };
        }
    }
    {
        let pats = vec![Pat::Ctor("UReg".into(), vec![Pat::Var("p".into()), Pat::Var("k".into()), Pat::Var("r".into()), Pat::Var("v".into())]), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut value = rt.lookup(&env, "update_reg_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["_".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "reg_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new(rt.lookup(&env, "p")?),
            value: Box::new(GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "reg_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new(rt.lookup(&env, "r")?),
            value: Box::new(rt.lookup(&env, "v")?),
        })))?),
        })))
            }),
            env: std::rc::Rc::new(env.clone()),
        })?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "update_pc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["_".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "pc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new(rt.lookup(&env, "p")?),
            value: Box::new(rt.lookup(&env, "k")?),
        })))
            }),
            env: std::rc::Rc::new(env.clone()),
        })?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        };
        }
    }
    {
        let pats = vec![Pat::Ctor("UMem".into(), vec![Pat::Var("p".into()), Pat::Var("k".into()), Pat::Var("x".into()), Pat::Var("v".into())]), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut value = rt.lookup(&env, "update_mem_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["_".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "mem_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new(rt.lookup(&env, "x")?),
            value: Box::new(rt.lookup(&env, "v")?),
        })))
            }),
            env: std::rc::Rc::new(env.clone()),
        })?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "update_pc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["_".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "pc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new(rt.lookup(&env, "p")?),
            value: Box::new(rt.lookup(&env, "k")?),
        })))
            }),
            env: std::rc::Rc::new(env.clone()),
        })?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        };
        }
    }
    {
        let pats = vec![Pat::Ctor("UCas".into(), vec![Pat::Var("p".into()), Pat::Var("k".into()), Pat::Var("x".into()), Pat::Var("v".into()), Pat::Var("r".into()), Pat::Var("w".into())]), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut value = rt.lookup(&env, "update_reg_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["_".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "reg_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new(rt.lookup(&env, "p")?),
            value: Box::new(GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "reg_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new(rt.lookup(&env, "r")?),
            value: Box::new(rt.lookup(&env, "w")?),
        })))?),
        })))
            }),
            env: std::rc::Rc::new(env.clone()),
        })?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "update_mem_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["_".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "mem_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new(rt.lookup(&env, "x")?),
            value: Box::new(rt.lookup(&env, "v")?),
        })))
            }),
            env: std::rc::Rc::new(env.clone()),
        })?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "update_pc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["_".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "pc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new(rt.lookup(&env, "p")?),
            value: Box::new(rt.lookup(&env, "k")?),
        })))
            }),
            env: std::rc::Rc::new(env.clone()),
        })?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        };
        }
    }
    {
        let pats = vec![Pat::Ctor("UMutex".into(), vec![Pat::Var("p".into()), Pat::Var("k".into()), Pat::Var("m".into()), Pat::Var("own".into())]), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut value = rt.lookup(&env, "update_owner_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["_".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "owner_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new(rt.lookup(&env, "m")?),
            value: Box::new(rt.lookup(&env, "own")?),
        })))
            }),
            env: std::rc::Rc::new(env.clone()),
        })?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "update_pc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["_".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "pc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new(rt.lookup(&env, "p")?),
            value: Box::new(rt.lookup(&env, "k")?),
        })))
            }),
            env: std::rc::Rc::new(env.clone()),
        })?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        };
        }
    }
    Err(format!("no equation for undo_op{:?}", args))
}

fn z_next_op(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 3;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "next_op".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_next_op(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("pa".into()), Pat::Var("p".into()), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let value = GResult::Ok(Val::Bool(as_bool(&{
            let left = rt.lookup(&env, "p")?;
            let right = {
            let mut value = rt.lookup(&env, "n_procs")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "pa")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            GResult::Ok(Val::Bool(as_int(&left)? < as_int(&right)?))
        }?)? && as_bool(&{
            let left = {
            let mut value = rt.lookup(&env, "pc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            let right = match {
            let mut value = rt.lookup(&env, "code")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "pa")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }? {
            Val::Seq(items) => GResult::Ok(Val::Int(BigInt::from(items.len()))),
            other => Err(format!("# expects a sequence, got {other:?}")),
        }?;
            GResult::Ok(Val::Bool(as_int(&left)? < as_int(&right)?))
        }?)?))?;
            if let Some(env) = bind_case(&env, &Pat::Bool(true), &value)? {
                {
            let mut values = Vec::new();
            values.push({
            let mut value = rt.lookup(&env, "nth")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = {
            let mut value = rt.lookup(&env, "code")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "pa")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "pc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?);
            GResult::Ok(Val::ctor("some", values))
        }
            } else if let Some(env) = bind_case(&env, &Pat::Bool(false), &value)? {
                GResult::Ok(Val::None)
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        };
        }
    }
    Err(format!("no equation for next_op{:?}", args))
}

fn z_exec_op(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 3;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "exec_op".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_exec_op(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("p".into()), Pat::Ctor("Read".into(), vec![Pat::Var("x".into()), Pat::Var("r".into())]), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut value = rt.lookup(&env, "update_reg_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["_".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "reg_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new(rt.lookup(&env, "p")?),
            value: Box::new(GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "reg_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new(rt.lookup(&env, "r")?),
            value: Box::new({
            let mut value = rt.lookup(&env, "mem_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "x")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
        })))?),
        })))
            }),
            env: std::rc::Rc::new(env.clone()),
        })?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "update_pc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["_".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "pc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new(rt.lookup(&env, "p")?),
            value: Box::new({
            let left = as_int(&{
            let mut value = rt.lookup(&env, "pc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)?;
            let right = as_int(&GResult::Ok(Val::Int(BigInt::from(1)))?)?;
            GResult::Ok(Val::Int(left + right))
        }?),
        })))
            }),
            env: std::rc::Rc::new(env.clone()),
        })?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        };
        }
    }
    {
        let pats = vec![Pat::Var("p".into()), Pat::Ctor("WriteConst".into(), vec![Pat::Var("x".into()), Pat::Var("v".into())]), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut value = rt.lookup(&env, "update_mem_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["_".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "mem_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new(rt.lookup(&env, "x")?),
            value: Box::new(rt.lookup(&env, "v")?),
        })))
            }),
            env: std::rc::Rc::new(env.clone()),
        })?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "update_pc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["_".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "pc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new(rt.lookup(&env, "p")?),
            value: Box::new({
            let left = as_int(&{
            let mut value = rt.lookup(&env, "pc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)?;
            let right = as_int(&GResult::Ok(Val::Int(BigInt::from(1)))?)?;
            GResult::Ok(Val::Int(left + right))
        }?),
        })))
            }),
            env: std::rc::Rc::new(env.clone()),
        })?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        };
        }
    }
    {
        let pats = vec![Pat::Var("p".into()), Pat::Ctor("WriteRegAdd".into(), vec![Pat::Var("x".into()), Pat::Var("r".into()), Pat::Var("d".into())]), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut value = rt.lookup(&env, "update_mem_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["_".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "mem_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new(rt.lookup(&env, "x")?),
            value: Box::new({
            let left = as_int(&{
            let mut value = rt.lookup(&env, "reg_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "r")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)?;
            let right = as_int(&rt.lookup(&env, "d")?)?;
            GResult::Ok(Val::Int(left + right))
        }?),
        })))
            }),
            env: std::rc::Rc::new(env.clone()),
        })?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "update_pc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["_".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "pc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new(rt.lookup(&env, "p")?),
            value: Box::new({
            let left = as_int(&{
            let mut value = rt.lookup(&env, "pc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)?;
            let right = as_int(&GResult::Ok(Val::Int(BigInt::from(1)))?)?;
            GResult::Ok(Val::Int(left + right))
        }?),
        })))
            }),
            env: std::rc::Rc::new(env.clone()),
        })?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        };
        }
    }
    {
        let pats = vec![Pat::Var("p".into()), Pat::Ctor("Cas".into(), vec![Pat::Var("x".into()), Pat::Var("e".into()), Pat::Var("n".into()), Pat::Var("r".into())]), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let value = {
            let left = {
            let mut value = rt.lookup(&env, "mem_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "x")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            let right = rt.lookup(&env, "e")?;
            GResult::Ok(Val::Bool(left == right))
        }?;
            if let Some(env) = bind_case(&env, &Pat::Bool(true), &value)? {
                {
            let mut value = rt.lookup(&env, "update_reg_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["_".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "reg_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new(rt.lookup(&env, "p")?),
            value: Box::new(GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "reg_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new(rt.lookup(&env, "r")?),
            value: Box::new(GResult::Ok(Val::Int(BigInt::from(1)))?),
        })))?),
        })))
            }),
            env: std::rc::Rc::new(env.clone()),
        })?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "update_mem_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["_".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "mem_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new(rt.lookup(&env, "x")?),
            value: Box::new(rt.lookup(&env, "n")?),
        })))
            }),
            env: std::rc::Rc::new(env.clone()),
        })?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "update_pc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["_".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "pc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new(rt.lookup(&env, "p")?),
            value: Box::new({
            let left = as_int(&{
            let mut value = rt.lookup(&env, "pc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)?;
            let right = as_int(&GResult::Ok(Val::Int(BigInt::from(1)))?)?;
            GResult::Ok(Val::Int(left + right))
        }?),
        })))
            }),
            env: std::rc::Rc::new(env.clone()),
        })?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }
            } else if let Some(env) = bind_case(&env, &Pat::Bool(false), &value)? {
                {
            let mut value = rt.lookup(&env, "update_reg_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["_".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "reg_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new(rt.lookup(&env, "p")?),
            value: Box::new(GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "reg_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new(rt.lookup(&env, "r")?),
            value: Box::new(GResult::Ok(Val::Int(BigInt::from(0)))?),
        })))?),
        })))
            }),
            env: std::rc::Rc::new(env.clone()),
        })?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "update_pc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["_".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "pc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new(rt.lookup(&env, "p")?),
            value: Box::new({
            let left = as_int(&{
            let mut value = rt.lookup(&env, "pc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)?;
            let right = as_int(&GResult::Ok(Val::Int(BigInt::from(1)))?)?;
            GResult::Ok(Val::Int(left + right))
        }?),
        })))
            }),
            env: std::rc::Rc::new(env.clone()),
        })?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        };
        }
    }
    {
        let pats = vec![Pat::Var("p".into()), Pat::Ctor("Lock".into(), vec![Pat::Var("m".into())]), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut value = rt.lookup(&env, "update_owner_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["_".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "owner_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new(rt.lookup(&env, "m")?),
            value: Box::new({
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "p")?);
            GResult::Ok(Val::ctor("some", values))
        }?),
        })))
            }),
            env: std::rc::Rc::new(env.clone()),
        })?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "update_pc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["_".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "pc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new(rt.lookup(&env, "p")?),
            value: Box::new({
            let left = as_int(&{
            let mut value = rt.lookup(&env, "pc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)?;
            let right = as_int(&GResult::Ok(Val::Int(BigInt::from(1)))?)?;
            GResult::Ok(Val::Int(left + right))
        }?),
        })))
            }),
            env: std::rc::Rc::new(env.clone()),
        })?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        };
        }
    }
    {
        let pats = vec![Pat::Var("p".into()), Pat::Ctor("Unlock".into(), vec![Pat::Var("m".into())]), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut value = rt.lookup(&env, "update_owner_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["_".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "owner_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new(rt.lookup(&env, "m")?),
            value: Box::new(GResult::Ok(Val::None)?),
        })))
            }),
            env: std::rc::Rc::new(env.clone()),
        })?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "update_pc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["_".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "pc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new(rt.lookup(&env, "p")?),
            value: Box::new({
            let left = as_int(&{
            let mut value = rt.lookup(&env, "pc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)?;
            let right = as_int(&GResult::Ok(Val::Int(BigInt::from(1)))?)?;
            GResult::Ok(Val::Int(left + right))
        }?),
        })))
            }),
            env: std::rc::Rc::new(env.clone()),
        })?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        };
        }
    }
    {
        let pats = vec![Pat::Var("p".into()), Pat::Ctor("JumpIfZero".into(), vec![Pat::Var("r".into()), Pat::Var("t".into())]), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut value = rt.lookup(&env, "update_pc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["_".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "pc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new(rt.lookup(&env, "p")?),
            value: Box::new({
            let value = {
            let left = {
            let mut value = rt.lookup(&env, "reg_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "r")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            let right = GResult::Ok(Val::Int(BigInt::from(0)))?;
            GResult::Ok(Val::Bool(left == right))
        }?;
            if let Some(env) = bind_case(&env, &Pat::Bool(true), &value)? {
                rt.lookup(&env, "t")
            } else if let Some(env) = bind_case(&env, &Pat::Bool(false), &value)? {
                {
            let left = as_int(&{
            let mut value = rt.lookup(&env, "pc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)?;
            let right = as_int(&GResult::Ok(Val::Int(BigInt::from(1)))?)?;
            GResult::Ok(Val::Int(left + right))
        }
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        }?),
        })))
            }),
            env: std::rc::Rc::new(env.clone()),
        })?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        };
        }
    }
    {
        let pats = vec![Pat::Var("p".into()), Pat::Ctor("Fence".into(), vec![]), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut value = rt.lookup(&env, "update_pc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["_".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "pc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new(rt.lookup(&env, "p")?),
            value: Box::new({
            let left = as_int(&{
            let mut value = rt.lookup(&env, "pc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)?;
            let right = as_int(&GResult::Ok(Val::Int(BigInt::from(1)))?)?;
            GResult::Ok(Val::Int(left + right))
        }?),
        })))
            }),
            env: std::rc::Rc::new(env.clone()),
        })?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        };
        }
    }
    Err(format!("no equation for exec_op{:?}", args))
}

fn z_enabled(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 3;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "enabled".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_enabled(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("pa".into()), Pat::Var("p".into()), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let value = {
            let mut value = rt.lookup(&env, "next_op")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "pa")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            if let Some(env) = bind_case(&env, &Pat::None, &value)? {
                GResult::Ok(Val::Bool(false))
            } else if let Some(env) = bind_case(&env, &Pat::Ctor("some".into(), vec![Pat::Var("a".into())]), &value)? {
                {
            let mut value = rt.lookup(&env, "enabled_op")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "pa")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "a")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        };
        }
    }
    Err(format!("no equation for enabled{:?}", args))
}

fn z_proc_order(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 1;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "proc_order".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_proc_order(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("p".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut value = rt.lookup(&env, "upt")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = GResult::Ok(Val::Int(BigInt::from(0)))?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "n_procs")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        };
        }
    }
    Err(format!("no equation for proc_order{:?}", args))
}

fn z_is_write(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 1;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "is_write".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_is_write(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Ctor("Read".into(), vec![Pat::Var("uu".into()), Pat::Var("uv".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return GResult::Ok(Val::Bool(false));
        }
    }
    {
        let pats = vec![Pat::Ctor("WriteConst".into(), vec![Pat::Var("uw".into()), Pat::Var("ux".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return GResult::Ok(Val::Bool(true));
        }
    }
    {
        let pats = vec![Pat::Ctor("WriteRegAdd".into(), vec![Pat::Var("uy".into()), Pat::Var("uz".into()), Pat::Var("va".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return GResult::Ok(Val::Bool(true));
        }
    }
    {
        let pats = vec![Pat::Ctor("Cas".into(), vec![Pat::Var("vb".into()), Pat::Var("vc".into()), Pat::Var("vd".into()), Pat::Var("ve".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return GResult::Ok(Val::Bool(true));
        }
    }
    {
        let pats = vec![Pat::Ctor("Lock".into(), vec![Pat::Var("vf".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return GResult::Ok(Val::Bool(true));
        }
    }
    {
        let pats = vec![Pat::Ctor("Unlock".into(), vec![Pat::Var("vg".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return GResult::Ok(Val::Bool(true));
        }
    }
    {
        let pats = vec![Pat::Ctor("JumpIfZero".into(), vec![Pat::Var("vh".into()), Pat::Var("vi".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return GResult::Ok(Val::Bool(false));
        }
    }
    {
        let pats = vec![Pat::Ctor("Fence".into(), vec![])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return GResult::Ok(Val::Bool(false));
        }
    }
    Err(format!("no equation for is_write{:?}", args))
}

fn z_code_explore(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 7;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "code_explore".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_code_explore(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Int(BigInt::from(0)), Pat::Var("p".into()), Pat::Var("s".into()), Pat::Var("sleep".into()), Pat::Var("w".into()), Pat::Var("es".into()), Pat::Var("c".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let value = GResult::Ok(Val::Bool(!as_bool(&{
            let mut value = rt.lookup(&env, "terminal_exec")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)?))?;
            if let Some(env) = bind_case(&env, &Pat::Bool(true), &value)? {
                {
            let mut values = Vec::new();
            values.push({
            let mut values = Vec::new();
            GResult::Ok(Val::seq(values))
        }?);
            values.push(GResult::Ok(Val::Int(BigInt::from(0)))?);
            values.push(rt.lookup(&env, "one_nat")?);
            values.push({
            let mut values = Vec::new();
            GResult::Ok(Val::seq(values))
        }?);
            GResult::Ok(Val::ctor("CodeOut", values))
        }
            } else if let Some(env) = bind_case(&env, &Pat::Bool(false), &value)? {
                {
            let value = {
            let mut value = rt.lookup(&env, "finished_exec")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            if let Some(env) = bind_case(&env, &Pat::Bool(true), &value)? {
                {
            let mut values = Vec::new();
            values.push({
            let Val::Seq(left) = {
            let mut values = Vec::new();
            values.push({
            let mut values = Vec::new();
            GResult::Ok(Val::seq(values))
        }?);
            GResult::Ok(Val::seq(values))
        }? else { return Err("concat expects sequences".into()); };
            let Val::Seq(right) = {
            let mut values = Vec::new();
            GResult::Ok(Val::seq(values))
        }? else { return Err("concat expects sequences".into()); };
            let mut items = (*left).clone();
            items.extend(right.iter().cloned());
            GResult::Ok(Val::seq(items))
        }?);
            values.push(GResult::Ok(Val::Int(BigInt::from(0)))?);
            values.push(GResult::Ok(Val::Int(BigInt::from(0)))?);
            values.push({
            let mut values = Vec::new();
            GResult::Ok(Val::seq(values))
        }?);
            GResult::Ok(Val::ctor("CodeOut", values))
        }
            } else if let Some(env) = bind_case(&env, &Pat::Bool(false), &value)? {
                {
            let mut values = Vec::new();
            values.push({
            let mut values = Vec::new();
            GResult::Ok(Val::seq(values))
        }?);
            values.push(rt.lookup(&env, "one_nat")?);
            values.push(GResult::Ok(Val::Int(BigInt::from(0)))?);
            values.push({
            let mut values = Vec::new();
            GResult::Ok(Val::seq(values))
        }?);
            GResult::Ok(Val::ctor("CodeOut", values))
        }
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        }
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        };
        }
    }
    {
        let pats = vec![Pat::Ctor("Suc".into(), vec![Pat::Var("fuel".into())]), Pat::Var("p".into()), Pat::Var("s".into()), Pat::Var("sleep".into()), Pat::Var("w".into()), Pat::Var("es".into()), Pat::Var("c".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let value = {
            let mut value = rt.lookup(&env, "terminal_exec")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            if let Some(env) = bind_case(&env, &Pat::Bool(true), &value)? {
                {
            let value = {
            let mut value = rt.lookup(&env, "finished_exec")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            if let Some(env) = bind_case(&env, &Pat::Bool(true), &value)? {
                {
            let mut values = Vec::new();
            values.push({
            let Val::Seq(left) = {
            let mut values = Vec::new();
            values.push({
            let mut values = Vec::new();
            GResult::Ok(Val::seq(values))
        }?);
            GResult::Ok(Val::seq(values))
        }? else { return Err("concat expects sequences".into()); };
            let Val::Seq(right) = {
            let mut values = Vec::new();
            GResult::Ok(Val::seq(values))
        }? else { return Err("concat expects sequences".into()); };
            let mut items = (*left).clone();
            items.extend(right.iter().cloned());
            GResult::Ok(Val::seq(items))
        }?);
            values.push(GResult::Ok(Val::Int(BigInt::from(0)))?);
            values.push(GResult::Ok(Val::Int(BigInt::from(0)))?);
            values.push({
            let mut values = Vec::new();
            GResult::Ok(Val::seq(values))
        }?);
            GResult::Ok(Val::ctor("CodeOut", values))
        }
            } else if let Some(env) = bind_case(&env, &Pat::Bool(false), &value)? {
                {
            let mut values = Vec::new();
            values.push({
            let mut values = Vec::new();
            GResult::Ok(Val::seq(values))
        }?);
            values.push(rt.lookup(&env, "one_nat")?);
            values.push(GResult::Ok(Val::Int(BigInt::from(0)))?);
            values.push({
            let mut values = Vec::new();
            GResult::Ok(Val::seq(values))
        }?);
            GResult::Ok(Val::ctor("CodeOut", values))
        }
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        }
            } else if let Some(env) = bind_case(&env, &Pat::Bool(false), &value)? {
                {
            let mut value = rt.lookup(&env, "code_loop")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = {
            let mut value = rt.lookup(&env, "n_procs")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "fuel")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "sleep")?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "code_ready")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "sleep")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "w")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "es")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "c")?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut values = Vec::new();
            GResult::Ok(Val::seq(values))
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        };
        }
    }
    Err(format!("no equation for code_explore{:?}", args))
}

fn z_clock_step(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 4;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "clock_step".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_clock_step(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("p".into()), Pat::Var("a".into()), Pat::Var("t".into()), Pat::Var("c".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let rhs = {
            let mut value = rt.lookup(&env, "cs_proc")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "c")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            let env = bind_let(&env, &Pat::Var("f_vc0".into()), &rhs)?;
            {
            let rhs = {
            let mut value = rt.lookup(&env, "resource_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "a")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            let env = bind_let(&env, &Pat::Var("f_r".into()), &rhs)?;
            {
            let rhs = {
            let value = {
            let left = rt.lookup(&env, "f_r")?;
            let right = {
            let mut values = Vec::new();
            GResult::Ok(Val::ctor("RLocal", values))
        }?;
            GResult::Ok(Val::Bool(left == right))
        }?;
            if let Some(env) = bind_case(&env, &Pat::Bool(true), &value)? {
                rt.lookup(&env, "f_vc0")
            } else if let Some(env) = bind_case(&env, &Pat::Bool(false), &value)? {
                {
            let mut value = rt.lookup(&env, "vc_merge")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "f_vc0")?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "cs_write")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "c")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "f_r")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        }?;
            let env = bind_let(&env, &Pat::Var("f_vc1".into()), &rhs)?;
            {
            let rhs = {
            let value = GResult::Ok(Val::Bool(as_bool(&GResult::Ok(Val::Bool(!as_bool(&{
            let left = rt.lookup(&env, "f_r")?;
            let right = {
            let mut values = Vec::new();
            GResult::Ok(Val::ctor("RLocal", values))
        }?;
            GResult::Ok(Val::Bool(left == right))
        }?)?))?)? && as_bool(&{
            let mut value = rt.lookup(&env, "is_write")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "a")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)?))?;
            if let Some(env) = bind_case(&env, &Pat::Bool(true), &value)? {
                {
            let mut value = rt.lookup(&env, "vc_merge")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "f_vc1")?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "cs_read")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "c")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "f_r")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }
            } else if let Some(env) = bind_case(&env, &Pat::Bool(false), &value)? {
                rt.lookup(&env, "f_vc1")
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        }?;
            let env = bind_let(&env, &Pat::Var("f_vc2".into()), &rhs)?;
            {
            let rhs = {
            let mut value = rt.lookup(&env, "vc_tick")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "t")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "f_vc2")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            let env = bind_let(&env, &Pat::Var("f_vc".into()), &rhs)?;
            {
            let rhs = GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "cs_proc")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "c")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new(rt.lookup(&env, "p")?),
            value: Box::new(rt.lookup(&env, "f_vc")?),
        })))?;
            let env = bind_let(&env, &Pat::Var("f_proc".into()), &rhs)?;
            {
            let rhs = {
            let value = GResult::Ok(Val::Bool(as_bool(&GResult::Ok(Val::Bool(!as_bool(&{
            let left = rt.lookup(&env, "f_r")?;
            let right = {
            let mut values = Vec::new();
            GResult::Ok(Val::ctor("RLocal", values))
        }?;
            GResult::Ok(Val::Bool(left == right))
        }?)?))?)? && as_bool(&{
            let mut value = rt.lookup(&env, "is_write")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "a")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)?))?;
            if let Some(env) = bind_case(&env, &Pat::Bool(true), &value)? {
                GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "cs_write")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "c")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new(rt.lookup(&env, "f_r")?),
            value: Box::new(rt.lookup(&env, "f_vc")?),
        })))
            } else if let Some(env) = bind_case(&env, &Pat::Bool(false), &value)? {
                {
            let mut value = rt.lookup(&env, "cs_write")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "c")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        }?;
            let env = bind_let(&env, &Pat::Var("f_write".into()), &rhs)?;
            {
            let rhs = {
            let value = {
            let left = rt.lookup(&env, "f_r")?;
            let right = {
            let mut values = Vec::new();
            GResult::Ok(Val::ctor("RLocal", values))
        }?;
            GResult::Ok(Val::Bool(left == right))
        }?;
            if let Some(env) = bind_case(&env, &Pat::Bool(true), &value)? {
                {
            let mut value = rt.lookup(&env, "cs_read")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "c")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }
            } else if let Some(env) = bind_case(&env, &Pat::Bool(false), &value)? {
                {
            let value = {
            let mut value = rt.lookup(&env, "is_write")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "a")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            if let Some(env) = bind_case(&env, &Pat::Bool(true), &value)? {
                GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "cs_read")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "c")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new(rt.lookup(&env, "f_r")?),
            value: Box::new(rt.lookup(&env, "vc_zero")?),
        })))
            } else if let Some(env) = bind_case(&env, &Pat::Bool(false), &value)? {
                GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "cs_read")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "c")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new(rt.lookup(&env, "f_r")?),
            value: Box::new({
            let mut value = rt.lookup(&env, "vc_merge")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = {
            let mut value = rt.lookup(&env, "cs_read")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "c")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "f_r")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "f_vc")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
        })))
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        }
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        }?;
            let env = bind_let(&env, &Pat::Var("f_read".into()), &rhs)?;
            {
            let mut values = Vec::new();
            values.push({
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "f_proc")?);
            values.push(rt.lookup(&env, "f_write")?);
            values.push(rt.lookup(&env, "f_read")?);
            GResult::Ok(Val::ctor("ClockState", values))
        }?);
            values.push(rt.lookup(&env, "f_vc")?);
            GResult::Ok(Val::tuple(values))
        }
        }
        }
        }
        }
        }
        }
        }
        };
        }
    }
    Err(format!("no equation for clock_step{:?}", args))
}

fn z_snd(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 1;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "snd".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_snd(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Tuple(vec![Pat::Var("x1".into()), Pat::Var("x2".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return rt.lookup(&env, "x2");
        }
    }
    Err(format!("no equation for snd{:?}", args))
}

fn z_fst(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 1;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "fst".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_fst(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Tuple(vec![Pat::Var("x1".into()), Pat::Var("x2".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return rt.lookup(&env, "x1");
        }
    }
    Err(format!("no equation for fst{:?}", args))
}

fn z_tso_actor_op(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 3;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "tso_actor_op".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_tso_actor_op(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("p".into()), Pat::Var("actor".into()), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let value = rt.lookup(&env, "actor")?;
            if let Some(env) = bind_case(&env, &Pat::Ctor("AProc".into(), vec![Pat::Var("pa".into())]), &value)? {
                {
            let mut value = rt.lookup(&env, "tso_next_op")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "pa")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }
            } else if let Some(env) = bind_case(&env, &Pat::Ctor("AFlush".into(), vec![Pat::Wild]), &value)? {
                GResult::Ok(Val::None)
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        };
        }
    }
    Err(format!("no equation for tso_actor_op{:?}", args))
}

fn z_exists_upto(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 2;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "exists_upto".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_exists_upto(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Int(BigInt::from(0)), Pat::Var("uu".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return GResult::Ok(Val::Bool(false));
        }
    }
    {
        let pats = vec![Pat::Ctor("Suc".into(), vec![Pat::Var("n".into())]), Pat::Var("p".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return GResult::Ok(Val::Bool(as_bool(&{
            let fun = rt.lookup(&env, "p")?;
            let arg = rt.lookup(&env, "n")?;
            rt.apply(fun, arg)
        }?)? || as_bool(&{
            let mut value = rt.lookup(&env, "exists_upto")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "n")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)?));
        }
    }
    Err(format!("no equation for exists_upto{:?}", args))
}

fn z_code_search(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 3;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "code_search".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_code_search(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("fuel".into()), Pat::Var("p".into()), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut value = rt.lookup(&env, "code_explore")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "fuel")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut values = Vec::new();
            GResult::Ok(Val::seq(values))
        }?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut values = Vec::new();
            values.push({
            let mut values = Vec::new();
            GResult::Ok(Val::seq(values))
        }?);
            GResult::Ok(Val::ctor("CNode", values))
        }?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut values = Vec::new();
            GResult::Ok(Val::seq(values))
        }?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "clock0")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        };
        }
    }
    Err(format!("no equation for code_search{:?}", args))
}

fn z_all_interval_nat(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 3;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "all_interval_nat".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_all_interval_nat(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("p".into()), Pat::Var("i".into()), Pat::Var("j".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return GResult::Ok(Val::Bool(as_bool(&{
            let left = rt.lookup(&env, "j")?;
            let right = rt.lookup(&env, "i")?;
            GResult::Ok(Val::Bool(as_int(&left)? <= as_int(&right)?))
        }?)? || as_bool(&GResult::Ok(Val::Bool(as_bool(&{
            let fun = rt.lookup(&env, "p")?;
            let arg = rt.lookup(&env, "i")?;
            rt.apply(fun, arg)
        }?)? && as_bool(&{
            let mut value = rt.lookup(&env, "all_interval_nat")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = {
            let left = as_int(&rt.lookup(&env, "i")?)?;
            let right = as_int(&GResult::Ok(Val::Int(BigInt::from(1)))?)?;
            GResult::Ok(Val::Int(left + right))
        }?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "j")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)?))?)?));
        }
    }
    Err(format!("no equation for all_interval_nat{:?}", args))
}

fn z_tso_undo_op(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 2;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "tso_undo_op".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_tso_undo_op(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Ctor("TUPc".into(), vec![Pat::Var("p".into()), Pat::Var("k".into())]), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut value = rt.lookup(&env, "update_tpc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["_".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "tpc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new(rt.lookup(&env, "p")?),
            value: Box::new(rt.lookup(&env, "k")?),
        })))
            }),
            env: std::rc::Rc::new(env.clone()),
        })?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        };
        }
    }
    {
        let pats = vec![Pat::Ctor("TUReg".into(), vec![Pat::Var("p".into()), Pat::Var("k".into()), Pat::Var("r".into()), Pat::Var("v".into())]), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut value = rt.lookup(&env, "update_treg_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["_".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "treg_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new(rt.lookup(&env, "p")?),
            value: Box::new(GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "treg_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new(rt.lookup(&env, "r")?),
            value: Box::new(rt.lookup(&env, "v")?),
        })))?),
        })))
            }),
            env: std::rc::Rc::new(env.clone()),
        })?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "update_tpc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["_".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "tpc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new(rt.lookup(&env, "p")?),
            value: Box::new(rt.lookup(&env, "k")?),
        })))
            }),
            env: std::rc::Rc::new(env.clone()),
        })?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        };
        }
    }
    {
        let pats = vec![Pat::Ctor("TUBuf".into(), vec![Pat::Var("p".into()), Pat::Var("k".into())]), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut value = rt.lookup(&env, "update_tbuf_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["_".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "tbuf_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new(rt.lookup(&env, "p")?),
            value: Box::new({
            let mut value = rt.lookup(&env, "butlast")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = {
            let mut value = rt.lookup(&env, "tbuf_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
        })))
            }),
            env: std::rc::Rc::new(env.clone()),
        })?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "update_tpc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["_".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "tpc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new(rt.lookup(&env, "p")?),
            value: Box::new(rt.lookup(&env, "k")?),
        })))
            }),
            env: std::rc::Rc::new(env.clone()),
        })?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        };
        }
    }
    {
        let pats = vec![Pat::Ctor("TUFlush".into(), vec![Pat::Var("p".into()), Pat::Var("x".into()), Pat::Var("old".into()), Pat::Var("bs".into())]), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut value = rt.lookup(&env, "update_tbuf_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["_".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "tbuf_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new(rt.lookup(&env, "p")?),
            value: Box::new(rt.lookup(&env, "bs")?),
        })))
            }),
            env: std::rc::Rc::new(env.clone()),
        })?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "update_tmem_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["_".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "tmem_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new(rt.lookup(&env, "x")?),
            value: Box::new(rt.lookup(&env, "old")?),
        })))
            }),
            env: std::rc::Rc::new(env.clone()),
        })?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        };
        }
    }
    {
        let pats = vec![Pat::Ctor("TUCas".into(), vec![Pat::Var("p".into()), Pat::Var("k".into()), Pat::Var("x".into()), Pat::Var("v".into()), Pat::Var("r".into()), Pat::Var("w".into())]), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut value = rt.lookup(&env, "update_treg_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["_".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "treg_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new(rt.lookup(&env, "p")?),
            value: Box::new(GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "treg_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new(rt.lookup(&env, "r")?),
            value: Box::new(rt.lookup(&env, "w")?),
        })))?),
        })))
            }),
            env: std::rc::Rc::new(env.clone()),
        })?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "update_tmem_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["_".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "tmem_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new(rt.lookup(&env, "x")?),
            value: Box::new(rt.lookup(&env, "v")?),
        })))
            }),
            env: std::rc::Rc::new(env.clone()),
        })?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "update_tpc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["_".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "tpc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new(rt.lookup(&env, "p")?),
            value: Box::new(rt.lookup(&env, "k")?),
        })))
            }),
            env: std::rc::Rc::new(env.clone()),
        })?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        };
        }
    }
    {
        let pats = vec![Pat::Ctor("TUMutex".into(), vec![Pat::Var("p".into()), Pat::Var("k".into()), Pat::Var("m".into()), Pat::Var("own".into())]), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut value = rt.lookup(&env, "update_towner_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["_".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "towner_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new(rt.lookup(&env, "m")?),
            value: Box::new(rt.lookup(&env, "own")?),
        })))
            }),
            env: std::rc::Rc::new(env.clone()),
        })?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "update_tpc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["_".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "tpc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new(rt.lookup(&env, "p")?),
            value: Box::new(rt.lookup(&env, "k")?),
        })))
            }),
            env: std::rc::Rc::new(env.clone()),
        })?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        };
        }
    }
    Err(format!("no equation for tso_undo_op{:?}", args))
}

fn z_tso_next_op(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 3;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "tso_next_op".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_tso_next_op(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("pa".into()), Pat::Var("p".into()), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let value = GResult::Ok(Val::Bool(as_bool(&{
            let left = rt.lookup(&env, "p")?;
            let right = {
            let mut value = rt.lookup(&env, "n_procs")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "pa")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            GResult::Ok(Val::Bool(as_int(&left)? < as_int(&right)?))
        }?)? && as_bool(&{
            let left = {
            let mut value = rt.lookup(&env, "tpc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            let right = match {
            let mut value = rt.lookup(&env, "code")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "pa")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }? {
            Val::Seq(items) => GResult::Ok(Val::Int(BigInt::from(items.len()))),
            other => Err(format!("# expects a sequence, got {other:?}")),
        }?;
            GResult::Ok(Val::Bool(as_int(&left)? < as_int(&right)?))
        }?)?))?;
            if let Some(env) = bind_case(&env, &Pat::Bool(true), &value)? {
                {
            let mut values = Vec::new();
            values.push({
            let mut value = rt.lookup(&env, "nth")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = {
            let mut value = rt.lookup(&env, "code")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "pa")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "tpc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?);
            GResult::Ok(Val::ctor("some", values))
        }
            } else if let Some(env) = bind_case(&env, &Pat::Bool(false), &value)? {
                GResult::Ok(Val::None)
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        };
        }
    }
    Err(format!("no equation for tso_next_op{:?}", args))
}

fn z_tso_exec_op(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 3;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "tso_exec_op".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_tso_exec_op(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("p".into()), Pat::Ctor("Read".into(), vec![Pat::Var("x".into()), Pat::Var("r".into())]), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut value = rt.lookup(&env, "update_treg_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["_".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "treg_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new(rt.lookup(&env, "p")?),
            value: Box::new(GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "treg_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new(rt.lookup(&env, "r")?),
            value: Box::new({
            let mut value = rt.lookup(&env, "tso_read")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "x")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
        })))?),
        })))
            }),
            env: std::rc::Rc::new(env.clone()),
        })?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "update_tpc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["_".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "tpc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new(rt.lookup(&env, "p")?),
            value: Box::new({
            let left = as_int(&{
            let mut value = rt.lookup(&env, "tpc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)?;
            let right = as_int(&GResult::Ok(Val::Int(BigInt::from(1)))?)?;
            GResult::Ok(Val::Int(left + right))
        }?),
        })))
            }),
            env: std::rc::Rc::new(env.clone()),
        })?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        };
        }
    }
    {
        let pats = vec![Pat::Var("p".into()), Pat::Ctor("WriteConst".into(), vec![Pat::Var("x".into()), Pat::Var("v".into())]), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut value = rt.lookup(&env, "update_tbuf_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["_".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "tbuf_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new(rt.lookup(&env, "p")?),
            value: Box::new({
            let Val::Seq(left) = {
            let mut value = rt.lookup(&env, "tbuf_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }? else { return Err("concat expects sequences".into()); };
            let Val::Seq(right) = {
            let Val::Seq(left) = {
            let mut values = Vec::new();
            values.push({
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "x")?);
            values.push(rt.lookup(&env, "v")?);
            GResult::Ok(Val::tuple(values))
        }?);
            GResult::Ok(Val::seq(values))
        }? else { return Err("concat expects sequences".into()); };
            let Val::Seq(right) = {
            let mut values = Vec::new();
            GResult::Ok(Val::seq(values))
        }? else { return Err("concat expects sequences".into()); };
            let mut items = (*left).clone();
            items.extend(right.iter().cloned());
            GResult::Ok(Val::seq(items))
        }? else { return Err("concat expects sequences".into()); };
            let mut items = (*left).clone();
            items.extend(right.iter().cloned());
            GResult::Ok(Val::seq(items))
        }?),
        })))
            }),
            env: std::rc::Rc::new(env.clone()),
        })?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "update_tpc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["_".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "tpc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new(rt.lookup(&env, "p")?),
            value: Box::new({
            let left = as_int(&{
            let mut value = rt.lookup(&env, "tpc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)?;
            let right = as_int(&GResult::Ok(Val::Int(BigInt::from(1)))?)?;
            GResult::Ok(Val::Int(left + right))
        }?),
        })))
            }),
            env: std::rc::Rc::new(env.clone()),
        })?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        };
        }
    }
    {
        let pats = vec![Pat::Var("p".into()), Pat::Ctor("WriteRegAdd".into(), vec![Pat::Var("x".into()), Pat::Var("r".into()), Pat::Var("d".into())]), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut value = rt.lookup(&env, "update_tbuf_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["_".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "tbuf_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new(rt.lookup(&env, "p")?),
            value: Box::new({
            let Val::Seq(left) = {
            let mut value = rt.lookup(&env, "tbuf_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }? else { return Err("concat expects sequences".into()); };
            let Val::Seq(right) = {
            let Val::Seq(left) = {
            let mut values = Vec::new();
            values.push({
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "x")?);
            values.push({
            let left = as_int(&{
            let mut value = rt.lookup(&env, "treg_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "r")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)?;
            let right = as_int(&rt.lookup(&env, "d")?)?;
            GResult::Ok(Val::Int(left + right))
        }?);
            GResult::Ok(Val::tuple(values))
        }?);
            GResult::Ok(Val::seq(values))
        }? else { return Err("concat expects sequences".into()); };
            let Val::Seq(right) = {
            let mut values = Vec::new();
            GResult::Ok(Val::seq(values))
        }? else { return Err("concat expects sequences".into()); };
            let mut items = (*left).clone();
            items.extend(right.iter().cloned());
            GResult::Ok(Val::seq(items))
        }? else { return Err("concat expects sequences".into()); };
            let mut items = (*left).clone();
            items.extend(right.iter().cloned());
            GResult::Ok(Val::seq(items))
        }?),
        })))
            }),
            env: std::rc::Rc::new(env.clone()),
        })?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "update_tpc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["_".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "tpc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new(rt.lookup(&env, "p")?),
            value: Box::new({
            let left = as_int(&{
            let mut value = rt.lookup(&env, "tpc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)?;
            let right = as_int(&GResult::Ok(Val::Int(BigInt::from(1)))?)?;
            GResult::Ok(Val::Int(left + right))
        }?),
        })))
            }),
            env: std::rc::Rc::new(env.clone()),
        })?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        };
        }
    }
    {
        let pats = vec![Pat::Var("p".into()), Pat::Ctor("Cas".into(), vec![Pat::Var("x".into()), Pat::Var("e".into()), Pat::Var("n".into()), Pat::Var("r".into())]), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let value = {
            let left = {
            let mut value = rt.lookup(&env, "tmem_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "x")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            let right = rt.lookup(&env, "e")?;
            GResult::Ok(Val::Bool(left == right))
        }?;
            if let Some(env) = bind_case(&env, &Pat::Bool(true), &value)? {
                {
            let mut value = rt.lookup(&env, "update_treg_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["_".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "treg_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new(rt.lookup(&env, "p")?),
            value: Box::new(GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "treg_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new(rt.lookup(&env, "r")?),
            value: Box::new(GResult::Ok(Val::Int(BigInt::from(1)))?),
        })))?),
        })))
            }),
            env: std::rc::Rc::new(env.clone()),
        })?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "update_tmem_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["_".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "tmem_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new(rt.lookup(&env, "x")?),
            value: Box::new(rt.lookup(&env, "n")?),
        })))
            }),
            env: std::rc::Rc::new(env.clone()),
        })?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "update_tpc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["_".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "tpc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new(rt.lookup(&env, "p")?),
            value: Box::new({
            let left = as_int(&{
            let mut value = rt.lookup(&env, "tpc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)?;
            let right = as_int(&GResult::Ok(Val::Int(BigInt::from(1)))?)?;
            GResult::Ok(Val::Int(left + right))
        }?),
        })))
            }),
            env: std::rc::Rc::new(env.clone()),
        })?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }
            } else if let Some(env) = bind_case(&env, &Pat::Bool(false), &value)? {
                {
            let mut value = rt.lookup(&env, "update_treg_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["_".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "treg_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new(rt.lookup(&env, "p")?),
            value: Box::new(GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "treg_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new(rt.lookup(&env, "r")?),
            value: Box::new(GResult::Ok(Val::Int(BigInt::from(0)))?),
        })))?),
        })))
            }),
            env: std::rc::Rc::new(env.clone()),
        })?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "update_tpc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["_".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "tpc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new(rt.lookup(&env, "p")?),
            value: Box::new({
            let left = as_int(&{
            let mut value = rt.lookup(&env, "tpc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)?;
            let right = as_int(&GResult::Ok(Val::Int(BigInt::from(1)))?)?;
            GResult::Ok(Val::Int(left + right))
        }?),
        })))
            }),
            env: std::rc::Rc::new(env.clone()),
        })?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        };
        }
    }
    {
        let pats = vec![Pat::Var("p".into()), Pat::Ctor("Lock".into(), vec![Pat::Var("m".into())]), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut value = rt.lookup(&env, "update_towner_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["_".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "towner_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new(rt.lookup(&env, "m")?),
            value: Box::new({
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "p")?);
            GResult::Ok(Val::ctor("some", values))
        }?),
        })))
            }),
            env: std::rc::Rc::new(env.clone()),
        })?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "update_tpc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["_".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "tpc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new(rt.lookup(&env, "p")?),
            value: Box::new({
            let left = as_int(&{
            let mut value = rt.lookup(&env, "tpc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)?;
            let right = as_int(&GResult::Ok(Val::Int(BigInt::from(1)))?)?;
            GResult::Ok(Val::Int(left + right))
        }?),
        })))
            }),
            env: std::rc::Rc::new(env.clone()),
        })?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        };
        }
    }
    {
        let pats = vec![Pat::Var("p".into()), Pat::Ctor("Unlock".into(), vec![Pat::Var("m".into())]), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut value = rt.lookup(&env, "update_towner_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["_".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "towner_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new(rt.lookup(&env, "m")?),
            value: Box::new(GResult::Ok(Val::None)?),
        })))
            }),
            env: std::rc::Rc::new(env.clone()),
        })?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "update_tpc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["_".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "tpc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new(rt.lookup(&env, "p")?),
            value: Box::new({
            let left = as_int(&{
            let mut value = rt.lookup(&env, "tpc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)?;
            let right = as_int(&GResult::Ok(Val::Int(BigInt::from(1)))?)?;
            GResult::Ok(Val::Int(left + right))
        }?),
        })))
            }),
            env: std::rc::Rc::new(env.clone()),
        })?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        };
        }
    }
    {
        let pats = vec![Pat::Var("p".into()), Pat::Ctor("JumpIfZero".into(), vec![Pat::Var("r".into()), Pat::Var("t".into())]), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut value = rt.lookup(&env, "update_tpc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["_".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "tpc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new(rt.lookup(&env, "p")?),
            value: Box::new({
            let value = {
            let left = {
            let mut value = rt.lookup(&env, "treg_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "r")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            let right = GResult::Ok(Val::Int(BigInt::from(0)))?;
            GResult::Ok(Val::Bool(left == right))
        }?;
            if let Some(env) = bind_case(&env, &Pat::Bool(true), &value)? {
                rt.lookup(&env, "t")
            } else if let Some(env) = bind_case(&env, &Pat::Bool(false), &value)? {
                {
            let left = as_int(&{
            let mut value = rt.lookup(&env, "tpc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)?;
            let right = as_int(&GResult::Ok(Val::Int(BigInt::from(1)))?)?;
            GResult::Ok(Val::Int(left + right))
        }
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        }?),
        })))
            }),
            env: std::rc::Rc::new(env.clone()),
        })?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        };
        }
    }
    {
        let pats = vec![Pat::Var("p".into()), Pat::Ctor("Fence".into(), vec![]), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut value = rt.lookup(&env, "update_tpc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["_".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "tpc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new(rt.lookup(&env, "p")?),
            value: Box::new({
            let left = as_int(&{
            let mut value = rt.lookup(&env, "tpc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)?;
            let right = as_int(&GResult::Ok(Val::Int(BigInt::from(1)))?)?;
            GResult::Ok(Val::Int(left + right))
        }?),
        })))
            }),
            env: std::rc::Rc::new(env.clone()),
        })?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        };
        }
    }
    Err(format!("no equation for tso_exec_op{:?}", args))
}

fn z_tso_enabled(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 3;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "tso_enabled".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_tso_enabled(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("p".into()), Pat::Var("actor".into()), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let value = rt.lookup(&env, "actor")?;
            if let Some(env) = bind_case(&env, &Pat::Ctor("AProc".into(), vec![Pat::Var("pa".into())]), &value)? {
                {
            let value = {
            let mut value = rt.lookup(&env, "tso_next_op")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "pa")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            if let Some(env) = bind_case(&env, &Pat::None, &value)? {
                GResult::Ok(Val::Bool(false))
            } else if let Some(env) = bind_case(&env, &Pat::Ctor("some".into(), vec![Pat::Var("a".into())]), &value)? {
                {
            let mut value = rt.lookup(&env, "tso_enabled_op")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "pa")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "a")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        }
            } else if let Some(env) = bind_case(&env, &Pat::Ctor("AFlush".into(), vec![Pat::Var("pa".into())]), &value)? {
                GResult::Ok(Val::Bool(as_bool(&{
            let left = rt.lookup(&env, "pa")?;
            let right = {
            let mut value = rt.lookup(&env, "n_procs")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            GResult::Ok(Val::Bool(as_int(&left)? < as_int(&right)?))
        }?)? && as_bool(&GResult::Ok(Val::Bool(!as_bool(&{
            let mut value = rt.lookup(&env, "null")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = {
            let mut value = rt.lookup(&env, "tbuf_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "pa")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)?))?)?))
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        };
        }
    }
    Err(format!("no equation for tso_enabled{:?}", args))
}

fn z_tso_capture(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 3;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "tso_capture".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_tso_capture(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Ctor("AFlush".into(), vec![Pat::Var("p".into())]), Pat::Var("uu".into()), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let value = {
            let mut value = rt.lookup(&env, "tbuf_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            if let Some(env) = bind_case(&env, &Pat::Seq(vec![]), &value)? {
                {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "p")?);
            values.push(GResult::Ok(Val::Int(BigInt::from(0)))?);
            values.push({
            let mut value = rt.lookup(&env, "tmem_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = GResult::Ok(Val::Int(BigInt::from(0)))?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?);
            values.push({
            let mut values = Vec::new();
            GResult::Ok(Val::seq(values))
        }?);
            GResult::Ok(Val::ctor("TUFlush", values))
        }
            } else if let Some(env) = bind_case(&env, &Pat::Concat(Box::new(Pat::Seq(vec![Pat::Tuple(vec![Pat::Var("x".into()), Pat::Wild])])), Box::new(Pat::Wild)), &value)? {
                {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "p")?);
            values.push(rt.lookup(&env, "x")?);
            values.push({
            let mut value = rt.lookup(&env, "tmem_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "x")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?);
            values.push({
            let mut value = rt.lookup(&env, "tbuf_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?);
            GResult::Ok(Val::ctor("TUFlush", values))
        }
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        };
        }
    }
    {
        let pats = vec![Pat::Ctor("AProc".into(), vec![Pat::Var("p".into())]), Pat::None, Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "p")?);
            values.push({
            let mut value = rt.lookup(&env, "tpc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?);
            GResult::Ok(Val::ctor("TUPc", values))
        };
        }
    }
    {
        let pats = vec![Pat::Ctor("AProc".into(), vec![Pat::Var("p".into())]), Pat::Ctor("some".into(), vec![Pat::Ctor("Read".into(), vec![Pat::Var("uv".into()), Pat::Var("r".into())])]), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "p")?);
            values.push({
            let mut value = rt.lookup(&env, "tpc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?);
            values.push(rt.lookup(&env, "r")?);
            values.push({
            let mut value = rt.lookup(&env, "treg_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "r")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?);
            GResult::Ok(Val::ctor("TUReg", values))
        };
        }
    }
    {
        let pats = vec![Pat::Ctor("AProc".into(), vec![Pat::Var("p".into())]), Pat::Ctor("some".into(), vec![Pat::Ctor("WriteConst".into(), vec![Pat::Var("uw".into()), Pat::Var("ux".into())])]), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "p")?);
            values.push({
            let mut value = rt.lookup(&env, "tpc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?);
            GResult::Ok(Val::ctor("TUBuf", values))
        };
        }
    }
    {
        let pats = vec![Pat::Ctor("AProc".into(), vec![Pat::Var("p".into())]), Pat::Ctor("some".into(), vec![Pat::Ctor("WriteRegAdd".into(), vec![Pat::Var("uy".into()), Pat::Var("uz".into()), Pat::Var("va".into())])]), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "p")?);
            values.push({
            let mut value = rt.lookup(&env, "tpc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?);
            GResult::Ok(Val::ctor("TUBuf", values))
        };
        }
    }
    {
        let pats = vec![Pat::Ctor("AProc".into(), vec![Pat::Var("p".into())]), Pat::Ctor("some".into(), vec![Pat::Ctor("Cas".into(), vec![Pat::Var("x".into()), Pat::Var("vb".into()), Pat::Var("vc".into()), Pat::Var("r".into())])]), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "p")?);
            values.push({
            let mut value = rt.lookup(&env, "tpc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?);
            values.push(rt.lookup(&env, "x")?);
            values.push({
            let mut value = rt.lookup(&env, "tmem_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "x")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?);
            values.push(rt.lookup(&env, "r")?);
            values.push({
            let mut value = rt.lookup(&env, "treg_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "r")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?);
            GResult::Ok(Val::ctor("TUCas", values))
        };
        }
    }
    {
        let pats = vec![Pat::Ctor("AProc".into(), vec![Pat::Var("p".into())]), Pat::Ctor("some".into(), vec![Pat::Ctor("Lock".into(), vec![Pat::Var("m".into())])]), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "p")?);
            values.push({
            let mut value = rt.lookup(&env, "tpc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?);
            values.push(rt.lookup(&env, "m")?);
            values.push({
            let mut value = rt.lookup(&env, "towner_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "m")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?);
            GResult::Ok(Val::ctor("TUMutex", values))
        };
        }
    }
    {
        let pats = vec![Pat::Ctor("AProc".into(), vec![Pat::Var("p".into())]), Pat::Ctor("some".into(), vec![Pat::Ctor("Unlock".into(), vec![Pat::Var("m".into())])]), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "p")?);
            values.push({
            let mut value = rt.lookup(&env, "tpc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?);
            values.push(rt.lookup(&env, "m")?);
            values.push({
            let mut value = rt.lookup(&env, "towner_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "m")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?);
            GResult::Ok(Val::ctor("TUMutex", values))
        };
        }
    }
    {
        let pats = vec![Pat::Ctor("AProc".into(), vec![Pat::Var("p".into())]), Pat::Ctor("some".into(), vec![Pat::Ctor("JumpIfZero".into(), vec![Pat::Var("vd".into()), Pat::Var("ve".into())])]), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "p")?);
            values.push({
            let mut value = rt.lookup(&env, "tpc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?);
            GResult::Ok(Val::ctor("TUPc", values))
        };
        }
    }
    {
        let pats = vec![Pat::Ctor("AProc".into(), vec![Pat::Var("p".into())]), Pat::Ctor("some".into(), vec![Pat::Ctor("Fence".into(), vec![])]), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "p")?);
            values.push({
            let mut value = rt.lookup(&env, "tpc_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?);
            GResult::Ok(Val::ctor("TUPc", values))
        };
        }
    }
    Err(format!("no equation for tso_capture{:?}", args))
}

fn z_ct_is_root(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 2;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "ct_is_root".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_ct_is_root(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Ctor("CLeaf".into(), vec![]), Pat::Var("uu".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return GResult::Ok(Val::Bool(true));
        }
    }
    {
        let pats = vec![Pat::Ctor("CNode".into(), vec![Pat::Var("ch".into())]), Pat::Var("p".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return GResult::Ok(Val::Bool(!as_bool(&{
            let left = {
            let mut value = rt.lookup(&env, "ct_lookup")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "ch")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            let right = GResult::Ok(Val::None)?;
            GResult::Ok(Val::Bool(left == right))
        }?)?));
        }
    }
    Err(format!("no equation for ct_is_root{:?}", args))
}

fn z_code_sleep(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 4;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "code_sleep".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_code_sleep(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("uu".into()), Pat::Var("uv".into()), Pat::Var("uw".into()), Pat::Seq(vec![])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut values = Vec::new();
            GResult::Ok(Val::seq(values))
        };
        }
    }
    {
        let pats = vec![Pat::Var("p".into()), Pat::Var("s".into()), Pat::Var("a".into()), Pat::Concat(Box::new(Pat::Seq(vec![Pat::Var("q".into())])), Box::new(Pat::Var("qs".into())))];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let value = {
            let mut value = rt.lookup(&env, "next_op")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "q")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            if let Some(env) = bind_case(&env, &Pat::None, &value)? {
                {
            let Val::Seq(left) = {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "q")?);
            GResult::Ok(Val::seq(values))
        }? else { return Err("concat expects sequences".into()); };
            let Val::Seq(right) = {
            let mut value = rt.lookup(&env, "code_sleep")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "a")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "qs")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }? else { return Err("concat expects sequences".into()); };
            let mut items = (*left).clone();
            items.extend(right.iter().cloned());
            GResult::Ok(Val::seq(items))
        }
            } else if let Some(env) = bind_case(&env, &Pat::Ctor("some".into(), vec![Pat::Var("b".into())]), &value)? {
                {
            let value = {
            let mut value = rt.lookup(&env, "independent_ops")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "b")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "a")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            if let Some(env) = bind_case(&env, &Pat::Bool(true), &value)? {
                {
            let Val::Seq(left) = {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "q")?);
            GResult::Ok(Val::seq(values))
        }? else { return Err("concat expects sequences".into()); };
            let Val::Seq(right) = {
            let mut value = rt.lookup(&env, "code_sleep")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "a")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "qs")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }? else { return Err("concat expects sequences".into()); };
            let mut items = (*left).clone();
            items.extend(right.iter().cloned());
            GResult::Ok(Val::seq(items))
        }
            } else if let Some(env) = bind_case(&env, &Pat::Bool(false), &value)? {
                {
            let mut value = rt.lookup(&env, "code_sleep")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "a")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "qs")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        }
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        };
        }
    }
    Err(format!("no equation for code_sleep{:?}", args))
}

fn z_code_ready(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 4;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "code_ready".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_code_ready(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("p".into()), Pat::Var("s".into()), Pat::Var("sleep".into()), Pat::Var("w".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let rhs = {
            let mut value = rt.lookup(&env, "ct_remove")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "sleep")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "w")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            let env = bind_let(&env, &Pat::Var("f_w".into()), &rhs)?;
            {
            let value = {
            let mut value = rt.lookup(&env, "ct_open")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "f_w")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            if let Some(env) = bind_case(&env, &Pat::Bool(true), &value)? {
                {
            let mut value = rt.lookup(&env, "ct_seed")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = {
            let mut value = rt.lookup(&env, "code_awake")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "sleep")?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "proc_order")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "f_w")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }
            } else if let Some(env) = bind_case(&env, &Pat::Bool(false), &value)? {
                rt.lookup(&env, "f_w")
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        }
        };
        }
    }
    Err(format!("no equation for code_ready{:?}", args))
}

fn z_code_range(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 1;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "code_range".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_code_range(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Int(BigInt::from(0))];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut values = Vec::new();
            GResult::Ok(Val::seq(values))
        };
        }
    }
    {
        let pats = vec![Pat::Ctor("Suc".into(), vec![Pat::Var("n".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let Val::Seq(left) = {
            let mut value = rt.lookup(&env, "code_range")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "n")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }? else { return Err("concat expects sequences".into()); };
            let Val::Seq(right) = {
            let Val::Seq(left) = {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "n")?);
            GResult::Ok(Val::seq(values))
        }? else { return Err("concat expects sequences".into()); };
            let Val::Seq(right) = {
            let mut values = Vec::new();
            GResult::Ok(Val::seq(values))
        }? else { return Err("concat expects sequences".into()); };
            let mut items = (*left).clone();
            items.extend(right.iter().cloned());
            GResult::Ok(Val::seq(items))
        }? else { return Err("concat expects sequences".into()); };
            let mut items = (*left).clone();
            items.extend(right.iter().cloned());
            GResult::Ok(Val::seq(items))
        };
        }
    }
    Err(format!("no equation for code_range{:?}", args))
}

fn z_code_empty(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 0;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "code_empty".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_code_empty(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut values = Vec::new();
            values.push({
            let mut values = Vec::new();
            GResult::Ok(Val::seq(values))
        }?);
            values.push(GResult::Ok(Val::Int(BigInt::from(0)))?);
            values.push(GResult::Ok(Val::Int(BigInt::from(0)))?);
            values.push({
            let mut values = Vec::new();
            GResult::Ok(Val::seq(values))
        }?);
            GResult::Ok(Val::ctor("CodeOut", values))
        };
        }
    }
    Err(format!("no equation for code_empty{:?}", args))
}

fn z_code_awake(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 4;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "code_awake".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_code_awake(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("uu".into()), Pat::Var("uv".into()), Pat::Var("uw".into()), Pat::Seq(vec![])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut values = Vec::new();
            GResult::Ok(Val::seq(values))
        };
        }
    }
    {
        let pats = vec![Pat::Var("pa".into()), Pat::Var("s".into()), Pat::Var("sleep".into()), Pat::Concat(Box::new(Pat::Seq(vec![Pat::Var("p".into())])), Box::new(Pat::Var("ps".into())))];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let value = GResult::Ok(Val::Bool(as_bool(&{
            let mut value = rt.lookup(&env, "enabled")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "pa")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)? && as_bool(&GResult::Ok(Val::Bool(!as_bool(&{
            let mut value = rt.lookup(&env, "code_mem")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "sleep")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)?))?)?))?;
            if let Some(env) = bind_case(&env, &Pat::Bool(true), &value)? {
                {
            let Val::Seq(left) = {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "p")?);
            GResult::Ok(Val::seq(values))
        }? else { return Err("concat expects sequences".into()); };
            let Val::Seq(right) = {
            let mut value = rt.lookup(&env, "code_awake")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "pa")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "sleep")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "ps")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }? else { return Err("concat expects sequences".into()); };
            let mut items = (*left).clone();
            items.extend(right.iter().cloned());
            GResult::Ok(Val::seq(items))
        }
            } else if let Some(env) = bind_case(&env, &Pat::Bool(false), &value)? {
                {
            let mut value = rt.lookup(&env, "code_awake")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "pa")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "sleep")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "ps")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        };
        }
    }
    Err(format!("no equation for code_awake{:?}", args))
}

fn z_vc_merge(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 2;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "vc_merge".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_vc_merge(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("u".into()), Pat::Var("v".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["p".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                {
            let mut value = rt.lookup(&env, "max")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = {
            let fun = rt.lookup(&env, "u")?;
            let arg = rt.lookup(&env, "p")?;
            rt.apply(fun, arg)
        }?;
                value = rt.apply(value, arg)?;
                let arg = {
            let fun = rt.lookup(&env, "v")?;
            let arg = rt.lookup(&env, "p")?;
            rt.apply(fun, arg)
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }
            }),
            env: std::rc::Rc::new(env.clone()),
        });
        }
    }
    Err(format!("no equation for vc_merge{:?}", args))
}

fn z_local_read(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 3;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "local_read".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_local_read(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("s".into()), Pat::Var("p".into()), Pat::Var("a".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let value = rt.lookup(&env, "a")?;
            if let Some(env) = bind_case(&env, &Pat::Ctor("Read".into(), vec![Pat::Var("x".into()), Pat::Wild]), &value)? {
                GResult::Ok(Val::Bool(!as_bool(&{
            let left = {
            let mut value = rt.lookup(&env, "latest_buf")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = {
            let mut value = rt.lookup(&env, "tbuf_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "x")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            let right = GResult::Ok(Val::None)?;
            GResult::Ok(Val::Bool(left == right))
        }?)?))
            } else if let Some(env) = bind_case(&env, &Pat::Ctor("WriteConst".into(), vec![Pat::Wild, Pat::Wild]), &value)? {
                GResult::Ok(Val::Bool(false))
            } else if let Some(env) = bind_case(&env, &Pat::Ctor("WriteRegAdd".into(), vec![Pat::Wild, Pat::Wild, Pat::Wild]), &value)? {
                GResult::Ok(Val::Bool(false))
            } else if let Some(env) = bind_case(&env, &Pat::Ctor("Cas".into(), vec![Pat::Wild, Pat::Wild, Pat::Wild, Pat::Wild]), &value)? {
                GResult::Ok(Val::Bool(false))
            } else if let Some(env) = bind_case(&env, &Pat::Ctor("Lock".into(), vec![Pat::Wild]), &value)? {
                GResult::Ok(Val::Bool(false))
            } else if let Some(env) = bind_case(&env, &Pat::Ctor("Unlock".into(), vec![Pat::Wild]), &value)? {
                GResult::Ok(Val::Bool(false))
            } else if let Some(env) = bind_case(&env, &Pat::Ctor("JumpIfZero".into(), vec![Pat::Wild, Pat::Wild]), &value)? {
                GResult::Ok(Val::Bool(false))
            } else if let Some(env) = bind_case(&env, &Pat::Var("Fence".into()), &value)? {
                GResult::Ok(Val::Bool(false))
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        };
        }
    }
    Err(format!("no equation for local_read{:?}", args))
}

fn z_latest_buf(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 2;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "latest_buf".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_latest_buf(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Seq(vec![]), Pat::Var("uu".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return GResult::Ok(Val::None);
        }
    }
    {
        let pats = vec![Pat::Concat(Box::new(Pat::Seq(vec![Pat::Tuple(vec![Pat::Var("y".into()), Pat::Var("v".into())])])), Box::new(Pat::Var("bs".into()))), Pat::Var("x".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let value = {
            let mut value = rt.lookup(&env, "latest_buf")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "bs")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "x")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            if let Some(env) = bind_case(&env, &Pat::None, &value)? {
                {
            let value = {
            let left = rt.lookup(&env, "y")?;
            let right = rt.lookup(&env, "x")?;
            GResult::Ok(Val::Bool(left == right))
        }?;
            if let Some(env) = bind_case(&env, &Pat::Bool(true), &value)? {
                {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "v")?);
            GResult::Ok(Val::ctor("some", values))
        }
            } else if let Some(env) = bind_case(&env, &Pat::Bool(false), &value)? {
                GResult::Ok(Val::None)
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        }
            } else if let Some(env) = bind_case(&env, &Pat::Ctor("some".into(), vec![Pat::Var("a".into())]), &value)? {
                {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "a")?);
            GResult::Ok(Val::ctor("some", values))
        }
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        };
        }
    }
    Err(format!("no equation for latest_buf{:?}", args))
}

fn z_step(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 3;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "step".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_step(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("pa".into()), Pat::Var("p".into()), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let value = {
            let mut value = rt.lookup(&env, "next_op")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "pa")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            if let Some(env) = bind_case(&env, &Pat::None, &value)? {
                GResult::Ok(Val::None)
            } else if let Some(env) = bind_case(&env, &Pat::Ctor("some".into(), vec![Pat::Var("a".into())]), &value)? {
                {
            let value = {
            let mut value = rt.lookup(&env, "enabled_op")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "pa")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "a")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            if let Some(env) = bind_case(&env, &Pat::Bool(true), &value)? {
                {
            let mut values = Vec::new();
            values.push({
            let mut value = rt.lookup(&env, "exec_op")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "a")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?);
            GResult::Ok(Val::ctor("some", values))
        }
            } else if let Some(env) = bind_case(&env, &Pat::Bool(false), &value)? {
                GResult::Ok(Val::None)
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        }
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        };
        }
    }
    Err(format!("no equation for step{:?}", args))
}

fn z_op_wf(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 2;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "op_wf".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_op_wf(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("p".into()), Pat::Var("a".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let value = rt.lookup(&env, "a")?;
            if let Some(env) = bind_case(&env, &Pat::Ctor("Read".into(), vec![Pat::Var("x".into()), Pat::Var("r".into())]), &value)? {
                GResult::Ok(Val::Bool(as_bool(&{
            let left = rt.lookup(&env, "x")?;
            let right = {
            let mut value = rt.lookup(&env, "n_vars")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            GResult::Ok(Val::Bool(as_int(&left)? < as_int(&right)?))
        }?)? && as_bool(&{
            let left = rt.lookup(&env, "r")?;
            let right = {
            let mut value = rt.lookup(&env, "n_regs")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            GResult::Ok(Val::Bool(as_int(&left)? < as_int(&right)?))
        }?)?))
            } else if let Some(env) = bind_case(&env, &Pat::Ctor("WriteConst".into(), vec![Pat::Var("x".into()), Pat::Wild]), &value)? {
                {
            let left = rt.lookup(&env, "x")?;
            let right = {
            let mut value = rt.lookup(&env, "n_vars")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            GResult::Ok(Val::Bool(as_int(&left)? < as_int(&right)?))
        }
            } else if let Some(env) = bind_case(&env, &Pat::Ctor("WriteRegAdd".into(), vec![Pat::Var("x".into()), Pat::Var("r".into()), Pat::Wild]), &value)? {
                GResult::Ok(Val::Bool(as_bool(&{
            let left = rt.lookup(&env, "x")?;
            let right = {
            let mut value = rt.lookup(&env, "n_vars")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            GResult::Ok(Val::Bool(as_int(&left)? < as_int(&right)?))
        }?)? && as_bool(&{
            let left = rt.lookup(&env, "r")?;
            let right = {
            let mut value = rt.lookup(&env, "n_regs")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            GResult::Ok(Val::Bool(as_int(&left)? < as_int(&right)?))
        }?)?))
            } else if let Some(env) = bind_case(&env, &Pat::Ctor("Cas".into(), vec![Pat::Var("x".into()), Pat::Wild, Pat::Wild, Pat::Var("r".into())]), &value)? {
                GResult::Ok(Val::Bool(as_bool(&{
            let left = rt.lookup(&env, "x")?;
            let right = {
            let mut value = rt.lookup(&env, "n_vars")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            GResult::Ok(Val::Bool(as_int(&left)? < as_int(&right)?))
        }?)? && as_bool(&{
            let left = rt.lookup(&env, "r")?;
            let right = {
            let mut value = rt.lookup(&env, "n_regs")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            GResult::Ok(Val::Bool(as_int(&left)? < as_int(&right)?))
        }?)?))
            } else if let Some(env) = bind_case(&env, &Pat::Ctor("Lock".into(), vec![Pat::Var("m".into())]), &value)? {
                {
            let left = rt.lookup(&env, "m")?;
            let right = {
            let mut value = rt.lookup(&env, "n_mutexes")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            GResult::Ok(Val::Bool(as_int(&left)? < as_int(&right)?))
        }
            } else if let Some(env) = bind_case(&env, &Pat::Ctor("Unlock".into(), vec![Pat::Var("m".into())]), &value)? {
                {
            let left = rt.lookup(&env, "m")?;
            let right = {
            let mut value = rt.lookup(&env, "n_mutexes")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            GResult::Ok(Val::Bool(as_int(&left)? < as_int(&right)?))
        }
            } else if let Some(env) = bind_case(&env, &Pat::Ctor("JumpIfZero".into(), vec![Pat::Var("r".into()), Pat::Wild]), &value)? {
                {
            let left = rt.lookup(&env, "r")?;
            let right = {
            let mut value = rt.lookup(&env, "n_regs")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            GResult::Ok(Val::Bool(as_int(&left)? < as_int(&right)?))
        }
            } else if let Some(env) = bind_case(&env, &Pat::Var("Fence".into()), &value)? {
                GResult::Ok(Val::Bool(true))
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        };
        }
    }
    Err(format!("no equation for op_wf{:?}", args))
}

fn z_ct_update(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 3;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "ct_update".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_ct_update(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("p".into()), Pat::Var("t".into()), Pat::Seq(vec![])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let Val::Seq(left) = {
            let mut values = Vec::new();
            values.push({
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "p")?);
            values.push(rt.lookup(&env, "t")?);
            GResult::Ok(Val::tuple(values))
        }?);
            GResult::Ok(Val::seq(values))
        }? else { return Err("concat expects sequences".into()); };
            let Val::Seq(right) = {
            let mut values = Vec::new();
            GResult::Ok(Val::seq(values))
        }? else { return Err("concat expects sequences".into()); };
            let mut items = (*left).clone();
            items.extend(right.iter().cloned());
            GResult::Ok(Val::seq(items))
        };
        }
    }
    {
        let pats = vec![Pat::Var("p".into()), Pat::Var("t".into()), Pat::Concat(Box::new(Pat::Seq(vec![Pat::Tuple(vec![Pat::Var("k".into()), Pat::Var("u".into())])])), Box::new(Pat::Var("rest".into())))];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let value = {
            let left = rt.lookup(&env, "k")?;
            let right = rt.lookup(&env, "p")?;
            GResult::Ok(Val::Bool(left == right))
        }?;
            if let Some(env) = bind_case(&env, &Pat::Bool(true), &value)? {
                {
            let Val::Seq(left) = {
            let mut values = Vec::new();
            values.push({
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "p")?);
            values.push(rt.lookup(&env, "t")?);
            GResult::Ok(Val::tuple(values))
        }?);
            GResult::Ok(Val::seq(values))
        }? else { return Err("concat expects sequences".into()); };
            let Val::Seq(right) = rt.lookup(&env, "rest")? else { return Err("concat expects sequences".into()); };
            let mut items = (*left).clone();
            items.extend(right.iter().cloned());
            GResult::Ok(Val::seq(items))
        }
            } else if let Some(env) = bind_case(&env, &Pat::Bool(false), &value)? {
                {
            let Val::Seq(left) = {
            let mut values = Vec::new();
            values.push({
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "k")?);
            values.push(rt.lookup(&env, "u")?);
            GResult::Ok(Val::tuple(values))
        }?);
            GResult::Ok(Val::seq(values))
        }? else { return Err("concat expects sequences".into()); };
            let Val::Seq(right) = {
            let mut value = rt.lookup(&env, "ct_update")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "t")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "rest")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }? else { return Err("concat expects sequences".into()); };
            let mut items = (*left).clone();
            items.extend(right.iter().cloned());
            GResult::Ok(Val::seq(items))
        }
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        };
        }
    }
    Err(format!("no equation for ct_update{:?}", args))
}

fn z_ct_remove(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 2;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "ct_remove".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_ct_remove(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("uu".into()), Pat::Ctor("CLeaf".into(), vec![])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut values = Vec::new();
            GResult::Ok(Val::ctor("CLeaf", values))
        };
        }
    }
    {
        let pats = vec![Pat::Var("sleep".into()), Pat::Ctor("CNode".into(), vec![Pat::Var("ch".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut values = Vec::new();
            values.push({
            let mut value = rt.lookup(&env, "filter")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["a".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                {
            let rhs = rt.lookup(&env, "a")?;
            let env = bind_let(&env, &Pat::Tuple(vec![Pat::Var("f_k".into()), Pat::Wild]), &rhs)?;
            GResult::Ok(Val::Bool(!as_bool(&{
            let mut value = rt.lookup(&env, "code_mem")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "f_k")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "sleep")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)?))
        }
            }),
            env: std::rc::Rc::new(env.clone()),
        })?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "ch")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?);
            GResult::Ok(Val::ctor("CNode", values))
        };
        }
    }
    Err(format!("no equation for ct_remove{:?}", args))
}

fn z_ct_lookup(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 2;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "ct_lookup".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_ct_lookup(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Seq(vec![]), Pat::Var("uu".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return GResult::Ok(Val::None);
        }
    }
    {
        let pats = vec![Pat::Concat(Box::new(Pat::Seq(vec![Pat::Tuple(vec![Pat::Var("k".into()), Pat::Var("t".into())])])), Box::new(Pat::Var("rest".into()))), Pat::Var("p".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let value = {
            let left = rt.lookup(&env, "k")?;
            let right = rt.lookup(&env, "p")?;
            GResult::Ok(Val::Bool(left == right))
        }?;
            if let Some(env) = bind_case(&env, &Pat::Bool(true), &value)? {
                {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "t")?);
            GResult::Ok(Val::ctor("some", values))
        }
            } else if let Some(env) = bind_case(&env, &Pat::Bool(false), &value)? {
                {
            let mut value = rt.lookup(&env, "ct_lookup")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "rest")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        };
        }
    }
    Err(format!("no equation for ct_lookup{:?}", args))
}

fn z_ct_insert(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 2;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "ct_insert".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_ct_insert(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("uu".into()), Pat::Ctor("CLeaf".into(), vec![])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut values = Vec::new();
            GResult::Ok(Val::ctor("CLeaf", values))
        };
        }
    }
    {
        let pats = vec![Pat::Seq(vec![]), Pat::Ctor("CNode".into(), vec![Pat::Var("uv".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut values = Vec::new();
            GResult::Ok(Val::ctor("CLeaf", values))
        };
        }
    }
    {
        let pats = vec![Pat::Concat(Box::new(Pat::Seq(vec![Pat::Var("p".into())])), Box::new(Pat::Var("ps".into()))), Pat::Ctor("CNode".into(), vec![Pat::Var("ch".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut values = Vec::new();
            values.push({
            let mut value = rt.lookup(&env, "ct_update")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "ct_insert")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "ps")?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "ct_child")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "ch")?);
            GResult::Ok(Val::ctor("CNode", values))
        }?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "ch")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?);
            GResult::Ok(Val::ctor("CNode", values))
        };
        }
    }
    Err(format!("no equation for ct_insert{:?}", args))
}

fn z_code_next(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 6;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "code_next".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_code_next(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("uu".into()), Pat::Var("uv".into()), Pat::Var("uw".into()), Pat::Var("ux".into()), Pat::Var("uy".into()), Pat::Seq(vec![])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return GResult::Ok(Val::None);
        }
    }
    {
        let pats = vec![Pat::Var("pa".into()), Pat::Var("s".into()), Pat::Var("sleep".into()), Pat::Var("w".into()), Pat::Var("done".into()), Pat::Concat(Box::new(Pat::Seq(vec![Pat::Var("p".into())])), Box::new(Pat::Var("ps".into())))];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let value = GResult::Ok(Val::Bool(as_bool(&GResult::Ok(Val::Bool(!as_bool(&{
            let mut value = rt.lookup(&env, "code_mem")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "done")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)?))?)? && as_bool(&GResult::Ok(Val::Bool(as_bool(&{
            let mut value = rt.lookup(&env, "enabled")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "pa")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)? && as_bool(&GResult::Ok(Val::Bool(as_bool(&GResult::Ok(Val::Bool(!as_bool(&{
            let mut value = rt.lookup(&env, "code_mem")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "sleep")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)?))?)? && as_bool(&{
            let mut value = rt.lookup(&env, "ct_is_root")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "w")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)?))?)?))?)?))?;
            if let Some(env) = bind_case(&env, &Pat::Bool(true), &value)? {
                {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "p")?);
            GResult::Ok(Val::ctor("some", values))
        }
            } else if let Some(env) = bind_case(&env, &Pat::Bool(false), &value)? {
                {
            let mut value = rt.lookup(&env, "code_next")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "pa")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "sleep")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "w")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "done")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "ps")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        };
        }
    }
    Err(format!("no equation for code_next{:?}", args))
}

fn z_code_loop(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 9;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "code_loop".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_code_loop(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Int(BigInt::from(0)), Pat::Var("fuel".into()), Pat::Var("p".into()), Pat::Var("s".into()), Pat::Var("sleep".into()), Pat::Var("w".into()), Pat::Var("es".into()), Pat::Var("c".into()), Pat::Var("done".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return rt.lookup(&env, "code_empty");
        }
    }
    {
        let pats = vec![Pat::Ctor("Suc".into(), vec![Pat::Var("n".into())]), Pat::Var("fuel".into()), Pat::Var("p".into()), Pat::Var("s".into()), Pat::Var("sleep".into()), Pat::Var("w".into()), Pat::Var("es".into()), Pat::Var("c".into()), Pat::Var("done".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let value = {
            let mut value = rt.lookup(&env, "code_next")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "sleep")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "w")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "done")?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "proc_order")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            if let Some(env) = bind_case(&env, &Pat::None, &value)? {
                rt.lookup(&env, "code_empty")
            } else if let Some(env) = bind_case(&env, &Pat::Ctor("some".into(), vec![Pat::Var("pa".into())]), &value)? {
                {
            let rhs = {
            let mut value = rt.lookup(&env, "the")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = {
            let mut value = rt.lookup(&env, "next_op")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "pa")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            let env = bind_let(&env, &Pat::Var("f_a".into()), &rhs)?;
            {
            let rhs = {
            let mut value = rt.lookup(&env, "code_race_items")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "es")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "pa")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "f_a")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            let env = bind_let(&env, &Pat::Var("f_found".into()), &rhs)?;
            {
            let rhs = {
            let mut value = rt.lookup(&env, "code_insert_races")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = match rt.lookup(&env, "es")? {
            Val::Seq(items) => GResult::Ok(Val::Int(BigInt::from(items.len()))),
            other => Err(format!("# expects a sequence, got {other:?}")),
        }?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "f_found")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "w")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            let env = bind_let(&env, &Pat::Var("f_w1".into()), &rhs)?;
            {
            let rhs = {
            let mut value = rt.lookup(&env, "extend_event")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "pa")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "f_a")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "es")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "c")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            let env = bind_let(&env, &Pat::Var("f_child".into()), &rhs)?;
            {
            let rhs = {
            let mut value = rt.lookup(&env, "capture_undo")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "pa")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "f_a")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            let env = bind_let(&env, &Pat::Var("f_undo".into()), &rhs)?;
            {
            let rhs = {
            let mut value = rt.lookup(&env, "exec_op")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "pa")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "f_a")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            let env = bind_let(&env, &Pat::Var("f_s1".into()), &rhs)?;
            {
            let rhs = {
            let mut value = rt.lookup(&env, "code_explore")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "fuel")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "f_s1")?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "code_sleep")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "f_a")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "sleep")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "ct_child")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "f_w1")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "pa")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "fst")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "f_child")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "snd")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "f_child")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            let env = bind_let(&env, &Pat::Var("f_rec".into()), &rhs)?;
            {
            let rhs = {
            let mut value = rt.lookup(&env, "undo_op")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "f_undo")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "f_s1")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            let env = bind_let(&env, &Pat::Var("f_s_back".into()), &rhs)?;
            {
            let rhs = {
            let mut value = rt.lookup(&env, "code_insert_races")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = match rt.lookup(&env, "es")? {
            Val::Seq(items) => GResult::Ok(Val::Int(BigInt::from(items.len()))),
            other => Err(format!("# expects a sequence, got {other:?}")),
        }?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "co_races")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "f_rec")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "f_w1")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            let env = bind_let(&env, &Pat::Var("f_w2".into()), &rhs)?;
            {
            let rhs = {
            let mut value = rt.lookup(&env, "code_loop")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "n")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "fuel")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "f_s_back")?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "code_ins")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "pa")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "sleep")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "f_w2")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "es")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "c")?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "code_ins")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "pa")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "done")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            let env = bind_let(&env, &Pat::Var("f_rest".into()), &rhs)?;
            {
            let rhs = {
            let Val::Seq(left) = rt.lookup(&env, "f_found")? else { return Err("concat expects sequences".into()); };
            let Val::Seq(right) = {
            let Val::Seq(left) = {
            let mut value = rt.lookup(&env, "code_ancestor")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = match rt.lookup(&env, "es")? {
            Val::Seq(items) => GResult::Ok(Val::Int(BigInt::from(items.len()))),
            other => Err(format!("# expects a sequence, got {other:?}")),
        }?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "co_races")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "f_rec")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }? else { return Err("concat expects sequences".into()); };
            let Val::Seq(right) = {
            let mut value = rt.lookup(&env, "co_races")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "f_rest")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }? else { return Err("concat expects sequences".into()); };
            let mut items = (*left).clone();
            items.extend(right.iter().cloned());
            GResult::Ok(Val::seq(items))
        }? else { return Err("concat expects sequences".into()); };
            let mut items = (*left).clone();
            items.extend(right.iter().cloned());
            GResult::Ok(Val::seq(items))
        }?;
            let env = bind_let(&env, &Pat::Var("f_f_a".into()), &rhs)?;
            {
            let mut value = rt.lookup(&env, "code_join")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "pa")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "f_rec")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "f_rest")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "f_f_a")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        };
        }
    }
    Err(format!("no equation for code_loop{:?}", args))
}

fn z_code_join(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 4;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "code_join".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_code_join(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("p".into()), Pat::Var("rec".into()), Pat::Var("rest".into()), Pat::Var("found_races".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut values = Vec::new();
            values.push({
            let Val::Seq(left) = {
            let mut value = rt.lookup(&env, "map")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "p")?);
            GResult::Ok(Val::ctor("Cons", values))
        }?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "co_traces")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "rec")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }? else { return Err("concat expects sequences".into()); };
            let Val::Seq(right) = {
            let mut value = rt.lookup(&env, "co_traces")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "rest")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }? else { return Err("concat expects sequences".into()); };
            let mut items = (*left).clone();
            items.extend(right.iter().cloned());
            GResult::Ok(Val::seq(items))
        }?);
            values.push({
            let mut value = rt.lookup(&env, "plus_nat")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = {
            let mut value = rt.lookup(&env, "co_dead")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "rec")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "co_dead")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "rest")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?);
            values.push({
            let mut value = rt.lookup(&env, "plus_nat")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = {
            let mut value = rt.lookup(&env, "co_pruned")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "rec")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "co_pruned")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "rest")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?);
            values.push(rt.lookup(&env, "found_races")?);
            GResult::Ok(Val::ctor("CodeOut", values))
        };
        }
    }
    Err(format!("no equation for code_join{:?}", args))
}

fn z_vc_zero(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 0;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "vc_zero".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_vc_zero(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["_".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                GResult::Ok(Val::Int(BigInt::from(0)))
            }),
            env: std::rc::Rc::new(env.clone()),
        });
        }
    }
    Err(format!("no equation for vc_zero{:?}", args))
}

fn z_vc_tick(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 3;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "vc_tick".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_vc_tick(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("p".into()), Pat::Var("t".into()), Pat::Var("vc".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new(rt.lookup(&env, "vc")?),
            key: Box::new(rt.lookup(&env, "p")?),
            value: Box::new(rt.lookup(&env, "t")?),
        })));
        }
    }
    Err(format!("no equation for vc_tick{:?}", args))
}

fn z_tso_flush(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 2;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "tso_flush".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_tso_flush(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("p".into()), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let value = {
            let mut value = rt.lookup(&env, "tbuf_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            if let Some(env) = bind_case(&env, &Pat::Seq(vec![]), &value)? {
                rt.lookup(&env, "s")
            } else if let Some(env) = bind_case(&env, &Pat::Concat(Box::new(Pat::Seq(vec![Pat::Tuple(vec![Pat::Var("x".into()), Pat::Var("v".into())])])), Box::new(Pat::Var("bs".into()))), &value)? {
                {
            let mut value = rt.lookup(&env, "update_tbuf_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["_".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "tbuf_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new(rt.lookup(&env, "p")?),
            value: Box::new(rt.lookup(&env, "bs")?),
        })))
            }),
            env: std::rc::Rc::new(env.clone()),
        })?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "update_tmem_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["_".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {
            fun: Box::new({
            let mut value = rt.lookup(&env, "tmem_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?),
            key: Box::new(rt.lookup(&env, "x")?),
            value: Box::new(rt.lookup(&env, "v")?),
        })))
            }),
            env: std::rc::Rc::new(env.clone()),
        })?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        };
        }
    }
    Err(format!("no equation for tso_flush{:?}", args))
}

fn z_ct_child(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 2;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "ct_child".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_ct_child(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Ctor("CLeaf".into(), vec![]), Pat::Var("uu".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut values = Vec::new();
            GResult::Ok(Val::ctor("CLeaf", values))
        };
        }
    }
    {
        let pats = vec![Pat::Ctor("CNode".into(), vec![Pat::Var("ch".into())]), Pat::Var("p".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let value = {
            let mut value = rt.lookup(&env, "ct_lookup")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "ch")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            if let Some(env) = bind_case(&env, &Pat::None, &value)? {
                {
            let mut values = Vec::new();
            values.push({
            let mut values = Vec::new();
            GResult::Ok(Val::seq(values))
        }?);
            GResult::Ok(Val::ctor("CNode", values))
        }
            } else if let Some(env) = bind_case(&env, &Pat::Ctor("some".into(), vec![Pat::Var("t".into())]), &value)? {
                rt.lookup(&env, "t")
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        };
        }
    }
    Err(format!("no equation for ct_child{:?}", args))
}

fn z_code_mem(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 2;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "code_mem".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_code_mem(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("uu".into()), Pat::Seq(vec![])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return GResult::Ok(Val::Bool(false));
        }
    }
    {
        let pats = vec![Pat::Var("x".into()), Pat::Concat(Box::new(Pat::Seq(vec![Pat::Var("y".into())])), Box::new(Pat::Var("ys".into())))];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return GResult::Ok(Val::Bool(as_bool(&{
            let left = rt.lookup(&env, "x")?;
            let right = rt.lookup(&env, "y")?;
            GResult::Ok(Val::Bool(left == right))
        }?)? || as_bool(&{
            let mut value = rt.lookup(&env, "code_mem")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "x")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "ys")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)?));
        }
    }
    Err(format!("no equation for code_mem{:?}", args))
}

fn z_code_ins(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 2;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "code_ins".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_code_ins(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("x".into()), Pat::Var("xs".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let value = {
            let mut value = rt.lookup(&env, "code_mem")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "x")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "xs")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            if let Some(env) = bind_case(&env, &Pat::Bool(true), &value)? {
                rt.lookup(&env, "xs")
            } else if let Some(env) = bind_case(&env, &Pat::Bool(false), &value)? {
                {
            let Val::Seq(left) = {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "x")?);
            GResult::Ok(Val::seq(values))
        }? else { return Err("concat expects sequences".into()); };
            let Val::Seq(right) = rt.lookup(&env, "xs")? else { return Err("concat expects sequences".into()); };
            let mut items = (*left).clone();
            items.extend(right.iter().cloned());
            GResult::Ok(Val::seq(items))
        }
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        };
        }
    }
    Err(format!("no equation for code_ins{:?}", args))
}

fn z_clock0(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 0;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "clock0".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_clock0(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut values = Vec::new();
            values.push(GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["_".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                rt.lookup(&env, "vc_zero")
            }),
            env: std::rc::Rc::new(env.clone()),
        })?);
            values.push(GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["_".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                rt.lookup(&env, "vc_zero")
            }),
            env: std::rc::Rc::new(env.clone()),
        })?);
            values.push(GResult::Ok(Val::Closure {
            binders: std::rc::Rc::new(vec!["_".to_string()]),
            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {
                rt.lookup(&env, "vc_zero")
            }),
            env: std::rc::Rc::new(env.clone()),
        })?);
            GResult::Ok(Val::ctor("ClockState", values))
        };
        }
    }
    Err(format!("no equation for clock0{:?}", args))
}

fn z_the(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 1;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "the".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_the(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Ctor("some".into(), vec![Pat::Var("x2".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return rt.lookup(&env, "x2");
        }
    }
    Err(format!("no equation for the{:?}", args))
}

fn z_tso_step(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 3;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "tso_step".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_tso_step(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("p".into()), Pat::Var("actor".into()), Pat::Var("s".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let value = rt.lookup(&env, "actor")?;
            if let Some(env) = bind_case(&env, &Pat::Ctor("AProc".into(), vec![Pat::Var("pa".into())]), &value)? {
                {
            let value = {
            let mut value = rt.lookup(&env, "tso_next_op")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "pa")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            if let Some(env) = bind_case(&env, &Pat::None, &value)? {
                GResult::Ok(Val::None)
            } else if let Some(env) = bind_case(&env, &Pat::Ctor("some".into(), vec![Pat::Var("a".into())]), &value)? {
                {
            let value = {
            let mut value = rt.lookup(&env, "tso_enabled_op")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "pa")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "a")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            if let Some(env) = bind_case(&env, &Pat::Bool(true), &value)? {
                {
            let mut values = Vec::new();
            values.push({
            let mut value = rt.lookup(&env, "tso_exec_op")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "pa")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "a")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?);
            GResult::Ok(Val::ctor("some", values))
        }
            } else if let Some(env) = bind_case(&env, &Pat::Bool(false), &value)? {
                GResult::Ok(Val::None)
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        }
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        }
            } else if let Some(env) = bind_case(&env, &Pat::Ctor("AFlush".into(), vec![Pat::Var("pa".into())]), &value)? {
                {
            let value = GResult::Ok(Val::Bool(as_bool(&{
            let left = rt.lookup(&env, "pa")?;
            let right = {
            let mut value = rt.lookup(&env, "n_procs")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            GResult::Ok(Val::Bool(as_int(&left)? < as_int(&right)?))
        }?)? && as_bool(&GResult::Ok(Val::Bool(!as_bool(&{
            let mut value = rt.lookup(&env, "null")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = {
            let mut value = rt.lookup(&env, "tbuf_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "pa")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?)?))?)?))?;
            if let Some(env) = bind_case(&env, &Pat::Bool(true), &value)? {
                {
            let mut values = Vec::new();
            values.push({
            let mut value = rt.lookup(&env, "tso_flush")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "pa")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?);
            GResult::Ok(Val::ctor("some", values))
        }
            } else if let Some(env) = bind_case(&env, &Pat::Bool(false), &value)? {
                GResult::Ok(Val::None)
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        }
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        };
        }
    }
    Err(format!("no equation for tso_step{:?}", args))
}

fn z_tso_read(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 3;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "tso_read".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_tso_read(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("s".into()), Pat::Var("p".into()), Pat::Var("x".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let value = {
            let mut value = rt.lookup(&env, "latest_buf")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = {
            let mut value = rt.lookup(&env, "tbuf_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "x")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            if let Some(env) = bind_case(&env, &Pat::None, &value)? {
                {
            let mut value = rt.lookup(&env, "tmem_of")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "x")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }
            } else if let Some(env) = bind_case(&env, &Pat::Ctor("some".into(), vec![Pat::Var("v".into())]), &value)? {
                rt.lookup(&env, "v")
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        };
        }
    }
    Err(format!("no equation for tso_read{:?}", args))
}

fn z_ct_seed(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 2;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "ct_seed".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_ct_seed(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Seq(vec![]), Pat::Var("t".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return rt.lookup(&env, "t");
        }
    }
    {
        let pats = vec![Pat::Concat(Box::new(Pat::Seq(vec![Pat::Var("p".into())])), Box::new(Pat::Var("ps".into()))), Pat::Var("t".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut value = rt.lookup(&env, "ct_seed")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "ps")?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "ct_insert")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = {
            let Val::Seq(left) = {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "p")?);
            GResult::Ok(Val::seq(values))
        }? else { return Err("concat expects sequences".into()); };
            let Val::Seq(right) = {
            let mut values = Vec::new();
            GResult::Ok(Val::seq(values))
        }? else { return Err("concat expects sequences".into()); };
            let mut items = (*left).clone();
            items.extend(right.iter().cloned());
            GResult::Ok(Val::seq(items))
        }?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "t")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        };
        }
    }
    Err(format!("no equation for ct_seed{:?}", args))
}

fn z_ct_open(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 1;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "ct_open".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_ct_open(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Ctor("CLeaf".into(), vec![])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return GResult::Ok(Val::Bool(true));
        }
    }
    {
        let pats = vec![Pat::Ctor("CNode".into(), vec![Pat::Var("ch".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut value = rt.lookup(&env, "null")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "ch")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        };
        }
    }
    Err(format!("no equation for ct_open{:?}", args))
}

fn z_tso_run(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 3;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "tso_run".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_tso_run(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("p".into()), Pat::Var("s".into()), Pat::Seq(vec![])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "s")?);
            GResult::Ok(Val::ctor("some", values))
        };
        }
    }
    {
        let pats = vec![Pat::Var("p".into()), Pat::Var("s".into()), Pat::Concat(Box::new(Pat::Seq(vec![Pat::Var("actor".into())])), Box::new(Pat::Var("w".into())))];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let value = {
            let mut value = rt.lookup(&env, "tso_step")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "actor")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            if let Some(env) = bind_case(&env, &Pat::None, &value)? {
                GResult::Ok(Val::None)
            } else if let Some(env) = bind_case(&env, &Pat::Ctor("some".into(), vec![Pat::Var("s".into())]), &value)? {
                {
            let mut value = rt.lookup(&env, "tso_run")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "w")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        };
        }
    }
    Err(format!("no equation for tso_run{:?}", args))
}

fn z_sees(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 3;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "sees".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_sees(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("es".into()), Pat::Var("j".into()), Pat::Var("i".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return GResult::Ok(Val::Bool(as_bool(&{
            let left = rt.lookup(&env, "i")?;
            let right = rt.lookup(&env, "j")?;
            GResult::Ok(Val::Bool(as_int(&left)? < as_int(&right)?))
        }?)? && as_bool(&GResult::Ok(Val::Bool(as_bool(&{
            let left = rt.lookup(&env, "j")?;
            let right = match rt.lookup(&env, "es")? {
            Val::Seq(items) => GResult::Ok(Val::Int(BigInt::from(items.len()))),
            other => Err(format!("# expects a sequence, got {other:?}")),
        }?;
            GResult::Ok(Val::Bool(as_int(&left)? < as_int(&right)?))
        }?)? && as_bool(&{
            let left = {
            let mut value = rt.lookup(&env, "ev_time")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = {
            let mut value = rt.lookup(&env, "nth")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "es")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "i")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            let right = {
            let mut value = rt.lookup(&env, "ev_vc")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = {
            let mut value = rt.lookup(&env, "nth")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "es")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "j")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                let arg = {
            let mut value = rt.lookup(&env, "ev_pid")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = {
            let mut value = rt.lookup(&env, "nth")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "es")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "i")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            GResult::Ok(Val::Bool(as_int(&left)? <= as_int(&right)?))
        }?)?))?)?));
        }
    }
    Err(format!("no equation for sees{:?}", args))
}

fn z_run(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 3;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "run".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_run(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("p".into()), Pat::Var("s".into()), Pat::Seq(vec![])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "s")?);
            GResult::Ok(Val::ctor("some", values))
        };
        }
    }
    {
        let pats = vec![Pat::Var("pa".into()), Pat::Var("s".into()), Pat::Concat(Box::new(Pat::Seq(vec![Pat::Var("p".into())])), Box::new(Pat::Var("ps".into())))];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let value = {
            let mut value = rt.lookup(&env, "step")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "pa")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            if let Some(env) = bind_case(&env, &Pat::None, &value)? {
                GResult::Ok(Val::None)
            } else if let Some(env) = bind_case(&env, &Pat::Ctor("some".into(), vec![Pat::Var("s".into())]), &value)? {
                {
            let mut value = rt.lookup(&env, "run")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "pa")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "s")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "ps")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        };
        }
    }
    Err(format!("no equation for run{:?}", args))
}

fn z_map(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 2;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "map".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_map(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("f".into()), Pat::Seq(vec![])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut values = Vec::new();
            GResult::Ok(Val::seq(values))
        };
        }
    }
    {
        let pats = vec![Pat::Var("f".into()), Pat::Concat(Box::new(Pat::Seq(vec![Pat::Var("x21".into())])), Box::new(Pat::Var("x22".into())))];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let Val::Seq(left) = {
            let mut values = Vec::new();
            values.push({
            let fun = rt.lookup(&env, "f")?;
            let arg = rt.lookup(&env, "x21")?;
            rt.apply(fun, arg)
        }?);
            GResult::Ok(Val::seq(values))
        }? else { return Err("concat expects sequences".into()); };
            let Val::Seq(right) = {
            let mut value = rt.lookup(&env, "map")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "f")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "x22")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }? else { return Err("concat expects sequences".into()); };
            let mut items = (*left).clone();
            items.extend(right.iter().cloned());
            GResult::Ok(Val::seq(items))
        };
        }
    }
    Err(format!("no equation for map{:?}", args))
}

fn z_butlast(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 1;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "butlast".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_butlast(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Seq(vec![])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut values = Vec::new();
            GResult::Ok(Val::seq(values))
        };
        }
    }
    {
        let pats = vec![Pat::Concat(Box::new(Pat::Seq(vec![Pat::Var("x".into())])), Box::new(Pat::Var("xs".into())))];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let value = {
            let mut value = rt.lookup(&env, "null")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "xs")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }?;
            if let Some(env) = bind_case(&env, &Pat::Bool(true), &value)? {
                {
            let mut values = Vec::new();
            GResult::Ok(Val::seq(values))
        }
            } else if let Some(env) = bind_case(&env, &Pat::Bool(false), &value)? {
                {
            let Val::Seq(left) = {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "x")?);
            GResult::Ok(Val::seq(values))
        }? else { return Err("concat expects sequences".into()); };
            let Val::Seq(right) = {
            let mut value = rt.lookup(&env, "butlast")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "xs")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }? else { return Err("concat expects sequences".into()); };
            let mut items = (*left).clone();
            items.extend(right.iter().cloned());
            GResult::Ok(Val::seq(items))
        }
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        };
        }
    }
    Err(format!("no equation for butlast{:?}", args))
}

fn z_filter(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 2;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "filter".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_filter(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("p".into()), Pat::Seq(vec![])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut values = Vec::new();
            GResult::Ok(Val::seq(values))
        };
        }
    }
    {
        let pats = vec![Pat::Var("p".into()), Pat::Concat(Box::new(Pat::Seq(vec![Pat::Var("x".into())])), Box::new(Pat::Var("xs".into())))];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let value = {
            let fun = rt.lookup(&env, "p")?;
            let arg = rt.lookup(&env, "x")?;
            rt.apply(fun, arg)
        }?;
            if let Some(env) = bind_case(&env, &Pat::Bool(true), &value)? {
                {
            let Val::Seq(left) = {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "x")?);
            GResult::Ok(Val::seq(values))
        }? else { return Err("concat expects sequences".into()); };
            let Val::Seq(right) = {
            let mut value = rt.lookup(&env, "filter")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "xs")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }? else { return Err("concat expects sequences".into()); };
            let mut items = (*left).clone();
            items.extend(right.iter().cloned());
            GResult::Ok(Val::seq(items))
        }
            } else if let Some(env) = bind_case(&env, &Pat::Bool(false), &value)? {
                {
            let mut value = rt.lookup(&env, "filter")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "p")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "xs")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        };
        }
    }
    Err(format!("no equation for filter{:?}", args))
}

fn z_null(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 1;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "null".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_null(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Seq(vec![])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return GResult::Ok(Val::Bool(true));
        }
    }
    {
        let pats = vec![Pat::Concat(Box::new(Pat::Seq(vec![Pat::Var("x".into())])), Box::new(Pat::Var("xs".into())))];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return GResult::Ok(Val::Bool(false));
        }
    }
    Err(format!("no equation for null{:?}", args))
}

fn z_upt(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 2;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "upt".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_upt(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("i".into()), Pat::Var("j".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let value = {
            let left = rt.lookup(&env, "i")?;
            let right = rt.lookup(&env, "j")?;
            GResult::Ok(Val::Bool(as_int(&left)? < as_int(&right)?))
        }?;
            if let Some(env) = bind_case(&env, &Pat::Bool(true), &value)? {
                {
            let Val::Seq(left) = {
            let mut values = Vec::new();
            values.push(rt.lookup(&env, "i")?);
            GResult::Ok(Val::seq(values))
        }? else { return Err("concat expects sequences".into()); };
            let Val::Seq(right) = {
            let mut value = rt.lookup(&env, "upt")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = {
            let left = as_int(&rt.lookup(&env, "i")?)?;
            let right = as_int(&GResult::Ok(Val::Int(BigInt::from(1)))?)?;
            GResult::Ok(Val::Int(left + right))
        }?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "j")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        }? else { return Err("concat expects sequences".into()); };
            let mut items = (*left).clone();
            items.extend(right.iter().cloned());
            GResult::Ok(Val::seq(items))
        }
            } else if let Some(env) = bind_case(&env, &Pat::Bool(false), &value)? {
                {
            let mut values = Vec::new();
            GResult::Ok(Val::seq(values))
        }
            } else {
                Err(format!("case mismatch for {:?}", value))
            }
        };
        }
    }
    Err(format!("no equation for upt{:?}", args))
}

fn z_nth(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 2;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "nth".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_nth(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Concat(Box::new(Pat::Seq(vec![Pat::Var("x".into())])), Box::new(Pat::Var("xs".into()))), Pat::Ctor("Suc".into(), vec![Pat::Var("n".into())])];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let mut value = rt.lookup(&env, "nth")?;
            if false {
                GResult::Ok(value)
            } else {
                let arg = rt.lookup(&env, "xs")?;
                value = rt.apply(value, arg)?;
                let arg = rt.lookup(&env, "n")?;
                value = rt.apply(value, arg)?;
                GResult::Ok(value)
            }
        };
        }
    }
    {
        let pats = vec![Pat::Concat(Box::new(Pat::Seq(vec![Pat::Var("x".into())])), Box::new(Pat::Var("xs".into()))), Pat::Int(BigInt::from(0))];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return rt.lookup(&env, "x");
        }
    }
    Err(format!("no equation for nth{:?}", args))
}

fn z_Let(rt: &mut Rt, args: &[Val]) -> GResult {
    let arity = 2;
    if args.len() < arity {
        return GResult::Ok(Val::Partial { name: "Let".into(), args: std::rc::Rc::new(args.to_vec()) });
    }
    if args.len() > arity {
        let mut value = z_Let(rt, &args[..arity])?;
        for extra in &args[arity..] {
            value = rt.apply(value, extra.clone())?;
        }
        return GResult::Ok(value);
    }
    {
        let pats = vec![Pat::Var("s".into()), Pat::Var("f".into())];
        if let Some(env) = try_eq(rt, &pats, args)? {
            return {
            let fun = rt.lookup(&env, "f")?;
            let arg = rt.lookup(&env, "s")?;
            rt.apply(fun, arg)
        };
        }
    }
    Err(format!("no equation for Let{:?}", args))
}

