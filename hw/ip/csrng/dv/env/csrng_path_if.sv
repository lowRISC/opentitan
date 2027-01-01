// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// Passive command observations and force paths for CSRNG tests.

interface csrng_path_if
(
  input clk_i,
  input [csrng_reg_pkg::NumApps-1:0][31:0] reseed_counter_i,
  input [csrng_reg_pkg::NumApps-1:0] halted_i,
  input sw_ack_i,
  input csrng_pkg::csrng_cmd_sts_e sw_status_i,
  input seed_consumed_i,
  input seed_cleared_i
);

  import uvm_pkg::*;

  // Sample progress on the same edge as the agent's valid/ready handshakes.
  clocking mon_cb @(posedge clk_i);
    input reseed_counter_i, halted_i, sw_ack_i, sw_status_i;
  endclocking

  string core_path = "tb.dut.u_csrng_core";

  function automatic string fifo_err_path(int app, string fifo_name, string which_path);
    if (fifo_name inside {"sfifo_cmd", "sfifo_genbits"}) begin
      return $sformatf("%0s.gen_cmd_stage[%0d].u_csrng_cmd_stage.%0s_%0s",
                       core_path, app, fifo_name, which_path);
    end
    `uvm_fatal("csrng_path_if", $sformatf("%s: Invalid fifo name!", fifo_name))
  endfunction // fifo_err_path

  function automatic string sm_err_path(string which_sm, int app);
    case (which_sm)
      "cmd_stage_sm": return {core_path, $sformatf(".gen_cmd_stage[%0d]", app),
                                  ".u_csrng_cmd_stage.state_q"};
      "main_sm": return {core_path, ".u_csrng_main_sm.state_q"};
      "ctr_drbg_sm": return {core_path, ".u_csrng_ctr_drbg.state_q"};
      default: `uvm_fatal("csrng_path_if", "Invalid sm name!")
    endcase // case (which_sm)
  endfunction // sm_err_path

  function automatic string aes_cipher_fsm_err_path(int which_sp2v, string which_path);
    return {core_path, ".u_csrng_block_encrypt.u_aes_cipher_core.u_aes_cipher_control",
            $sformatf(".gen_fsm[%0d].gen_fsm_%s", which_sp2v, which_path),
            ".u_aes_cipher_control_fsm_i.u_aes_cipher_control_fsm",
            ".aes_cipher_ctrl_cs"};
  endfunction // aes_cipher_fsm_err_path

  function automatic string aes_cipher_rnd_ctr_err_path(int which_sp2v, string which_path);
    return {core_path, ".u_csrng_block_encrypt.u_aes_cipher_core.u_aes_cipher_control",
            $sformatf(".gen_fsm[%0d].gen_fsm_%s", which_sp2v, which_path),
            ".u_aes_cipher_control_fsm_i.u_aes_cipher_control_fsm",
            ".rnd_ctr_q"};
  endfunction // aes_cipher_rnd_ctr_err_path

  function automatic string aes_cipher_ctrl_err_path(int which_sp2v, string which_path);
    return {core_path, ".u_csrng_block_encrypt.u_aes_cipher_core.u_aes_cipher_control",
            $sformatf(".gen_fsm[%0d].gen_fsm_%s", which_sp2v, which_path),
            ".u_aes_cipher_control_fsm_i.u_aes_cipher_control_fsm",
            ".add_rk_sel_o"};
  endfunction // aes_cipher_ctrl_err_path

  function automatic string ctr_drbg_ctr_err_path();
    return {core_path, ".u_csrng_ctr_drbg.u_prim_count_ctr_drbg.cnt_q[1]"};
  endfunction // ctr_drbg_ctr_err_path

  function automatic string state_db_reg_ptr_err_path();
    return {core_path, ".u_csrng_state_db.u_prim_count_reg_ptr.cnt_q[1]"};
  endfunction // state_db_reg_ptr_err_path

  function automatic string csrng_core_path(string path_ext);
    return {core_path, ".", path_ext};
  endfunction // core_path
endinterface // csrng_path_if
