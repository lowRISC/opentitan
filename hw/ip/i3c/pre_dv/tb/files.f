// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// External packages
${PRIM}/prim_alert_pkg.sv
${PRIM}/prim_count_pkg.sv
${PRIM}/prim_mubi_pkg.sv
${PRIM}/prim_secded_pkg.sv
${PRIM}/prim_subreg_pkg.sv
${PRIM}/prim_util_pkg.sv

${PRIMGEN}/prim_ram_1p_pkg.sv

// External dependencies
${PRIM}/prim_alert_sender.sv
${PRIM}/prim_arbiter_fixed.sv
${PRIM}/prim_cdc_rand_delay.sv
${PRIM}/prim_diff_decode.sv
${PRIM}/prim_edge_detector.sv
${PRIM}/prim_fifo_async.sv
${PRIM}/prim_fifo_sync.sv
${PRIM}/prim_fifo_sync_cnt.sv
${PRIM}/prim_intr_hw.sv
${PRIM}/prim_onehot_check.sv
${PRIM}/prim_pulse_sync.sv
${PRIM}/prim_ram_1p_adv.sv
${PRIM}/prim_reg_cdc.sv
${PRIM}/prim_reg_cdc_arb.sv
${PRIM}/prim_reg_we_check.sv
${PRIM}/prim_sec_anchor_buf.sv
${PRIM}/prim_sec_anchor_flop.sv
${PRIM}/prim_secded_inv_39_32_dec.sv
${PRIM}/prim_secded_inv_39_32_enc.sv
${PRIM}/prim_secded_inv_64_57_dec.sv
${PRIM}/prim_secded_inv_64_57_enc.sv
${PRIM}/prim_subreg.sv
${PRIM}/prim_subreg_arb.sv
${PRIM}/prim_subreg_ext.sv
${PRIM}/prim_sync_reqack.sv

${PRIMGEN}/prim_buf.sv
${PRIMGEN}/prim_clock_buf.sv
${PRIMGEN}/prim_clock_inv.sv
${PRIMGEN}/prim_clock_mux2.sv
${PRIMGEN}/prim_flop.sv
${PRIMGEN}/prim_flop_2sync.sv
${PRIMGEN}/prim_ram_1p.sv

${TOP}/top_pkg.sv
${TLUL}/tlul_pkg.sv

${RACL}/top_racl_pkg.sv

${TLUL}/tlul_adapter_reg.sv
${TLUL}/tlul_adapter_sram.sv
${TLUL}/tlul_cmd_intg_chk.sv
${TLUL}/tlul_cmd_intg_gen.sv
${TLUL}/tlul_data_integ_dec.sv
${TLUL}/tlul_data_integ_enc.sv
${TLUL}/tlul_err.sv
${TLUL}/tlul_err_resp.sv
${TLUL}/tlul_fifo_async.sv
${TLUL}/tlul_fifo_sync.sv
${TLUL}/tlul_rsp_intg_gen.sv
${TLUL}/tlul_socket_1n.sv
${TLUL}/tlul_sram_byte.sv

// Local packages
${RTL}/i3c_consts_pkg.sv
${RTL}/i3c_reg_pkg.sv
${RTL}/i3c_pkg.sv
${RTL}/i3c_fifo_pkg.sv
${IO_PKG}

${RTL}/i3c_timing_pkg.sv
${RTL}/i3c_hci_pkg.sv
${RTL}/i3c_controller_pkg.sv

${RTL}/i3c_tti_pkg.sv
${RTL}/i3c_target_pkg.sv
${RTL}/i3c_targ_ccc_pkg.sv
${RTL}/i3c_targ_ext_pkg.sv
${RTL}/i3c_async_event_pkg.sv

// Local RTL source files
${RTL}/i3c_buffer.sv
${RTL}/i3c_buf_en.sv
${RTL}/i3c_clock_inv_en.sv
${RTL}/i3c_clock_buf_en.sv
${RTL}/i3c_cmd_decode.sv
// TODO: --- These have been dropped in the more recent Controller work. ---
${RTL}/i3c_ctrl_ccc_pkg.sv
${RTL}/i3c_controller_ccc.sv
// TODO: --- Drop the above files. ---
${RTL}/i3c_controller.sv
${RTL}/i3c_controller_fsm.sv
${RTL}/i3c_controller_ibi.sv
${RTL}/i3c_controller_state.sv
${RTL}/i3c_controller_trx.sv
${RTL}/i3c_core.sv
${RTL}/i3c_counters.sv
${RTL}/i3c_ctrl_req_gen.sv
${RTL}/i3c_dat.sv
${RTL}/i3c_dat_cache.sv
${RTL}/i3c_data_sink.sv
${RTL}/i3c_dct.sv
${RTL}/i3c_dword_collector.sv
${RTL}/i3c_dword_splitter.sv
${RTL}/i3c_dxt.sv
${RTL}/i3c_hci_ibi.sv
${RTL}/i3c_input_buffers.sv
${RTL}/i3c_intr.sv
${RTL}/i3c_part_primary.sv
${RTL}/i3c_patt_detector.sv
${RTL}/i3c_phy.sv
${RTL}/i3c_queues.sv
${RTL}/i3c_reg_top.sv
${RTL}/i3c_reset_detector.sv
${RTL}/i3c_stby_cr_regs.sv
${RTL}/i3c_sync_data.sv
${RTL}/i3c_targ_async_events.sv
${RTL}/i3c_targ_start_req.sv
${RTL}/i3c_target.sv
${RTL}/i3c_target_ext.sv
${RTL}/i3c_target_fsm.sv
// ${RTL}/i3c_target_state.sv
${RTL}/i3c_target_ccc.sv
${RTL}/i3c_target_trx.sv
${RTL}/i3c_target_rst.sv
${RTL}/i3c_timers.sv


// Test bench
${TB}/i3c_ot_drv.sv
${TB}/tb.sv
