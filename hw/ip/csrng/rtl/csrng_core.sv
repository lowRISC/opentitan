// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
//
// Description: csrng core module
//

`include "prim_assert.sv"

module csrng_core import csrng_pkg::*; #(
  parameter aes_pkg::sbox_impl_e SBoxImpl = aes_pkg::SBoxImplLut,
  parameter int NumHwApps = 2,
  parameter cs_keymgr_div_t RndCnstCsKeymgrDivNonProduction = CsKeymgrDivWidth'(0),
  parameter cs_keymgr_div_t RndCnstCsKeymgrDivProduction = CsKeymgrDivWidth'(0)
) (
  input logic                                     clk_i,
  input logic                                     rst_ni,

  input  csrng_reg_pkg::csrng_reg2hw_t            reg2hw,
  output csrng_reg_pkg::csrng_hw2reg_t            hw2reg,

  // Lifecycle broadcast inputs
  input  lc_ctrl_pkg::lc_tx_t                     lc_hw_debug_en_i,

  // Entropy Interface
  output entropy_src_pkg::entropy_src_hw_if_req_t entropy_src_hw_if_o,
  input  entropy_src_pkg::entropy_src_hw_if_rsp_t entropy_src_hw_if_i,

  // Application Interfaces
  input  csrng_req_t [NumHwApps-1:0]              csrng_cmd_i,
  output csrng_rsp_t [NumHwApps-1:0]              csrng_cmd_o,

  // Alerts
  output logic                                    recov_alert_test_o,
  output logic                                    fatal_alert_test_o,
  output logic                                    recov_alert_o,
  output logic                                    fatal_alert_o,

  // Interrupts
  output logic                                    intr_cs_cmd_req_done_o,
  output logic                                    intr_cs_entropy_req_o,
  output logic                                    intr_cs_hw_inst_exc_o,
  output logic                                    intr_cs_fatal_err_o
);

  import csrng_reg_pkg::*;

  import prim_mubi_pkg::mubi4_t;
  import prim_mubi_pkg::mubi4_test_true_strict;
  import prim_mubi_pkg::mubi4_test_invalid;

  localparam int unsigned ADataDepthClog = $clog2(CmdMaxClen) + 1;
  localparam int unsigned CsEnableCopies = 51;
  localparam int unsigned LcHwDebugCopies = 1;
  localparam int unsigned Flag0Copies = 3;

  // signals
  // interrupt signals
  logic                        event_cs_fatal_err;
  logic [CsEnableCopies-1:1]   cs_enable_fo;
  logic [Flag0Copies-1:0]      flag0_fo;
  logic                        acmd_flag0_pfa;
  logic                        cs_enable_pfa;
  logic                        sw_app_enable;
  logic                        sw_app_enable_pfe;
  logic                        sw_app_enable_pfa;
  logic                        read_int_state;
  logic                        read_int_state_pfe;
  logic                        read_int_state_pfa;
  logic                        write_int_state;
  logic                        write_int_state_pfe;
  logic                        write_int_state_pfa;
  logic                        fips_force_enable;
  logic                        fips_force_enable_pfe;
  logic                        fips_force_enable_pfa;
  logic                        int_state_halt;
  logic                        int_state_halt_pfe;
  logic                        int_state_halt_pfa;
  logic                        recov_alert_event;
  logic                        acmd_avail;
  logic                        acmd_sop;
  logic                        acmd_mop;
  logic                        acmd_eop;

  logic                        state_db_wr_vld;
  csrng_state_t                state_db_rd_data;

  logic [CmdBusWidth-1:0]      acmd_bus;
  acmd_e                       acmd_hold;

  logic [SeedLen-1:0]          packer_adata;
  logic [SeedLen-1:0]          packer_adata_shifted;
  logic [ADataDepthClog-1:0]   packer_adata_depth;
  logic                        packer_adata_pop;
  logic                        packer_adata_clr;
  logic [SeedLen-1:0]          seed_diversification;

  logic                        seed_consumed;
  logic                        seed_clear;
  logic                        es_handshake;
  logic                        entropy_starved;
  logic                        entropy_starved_posedge;

  logic                        ctr_drbg_cmd_req;
  csrng_core_data_t            ctr_drbg_cmd_req_data;

  logic                        ctr_drbg_cmd_ack;
  csrng_core_data_t            ctr_drbg_cmd_ack_data;
  csrng_cmd_sts_e              ctr_drbg_cmd_ack_sts;

  logic                        ctr_drbg_bits_vld;
  logic [BlkLen-1:0]           ctr_drbg_bits_data;
  logic                        ctr_drbg_bits_fips;

  logic                        acmd_accept;
  logic                        main_sm_cmd_req;
  logic                        clr_adata_packer;

  logic                        fifo_write_err_sum;
  logic                        fifo_read_err_sum;
  logic                        fifo_status_err_sum;
  logic                        ctr_err_sum;

  logic                        cmd_stage_sm_err_sum;
  logic                        main_sm_err_sum;
  logic                        cs_main_sm_err;
  logic [MainSmStateWidth-1:0] cs_main_sm_state;
  logic                        ctr_drbg_sm_err_sum;
  logic                        ctr_drbg_sm_err;
  logic                        ctr_drbg_v_ctr_err;
  logic                        state_db_reg_ptr_err;
  logic                        block_encrypt_sm_err_sum;
  logic                        block_encrypt_sm_err;

  // Signals to and from block cipher
  logic                        block_encrypt_req_vld;
  logic                        block_encrypt_req_rdy;
  csrng_key_v_t                block_encrypt_req_data;

  logic                        block_encrypt_rsp_vld;
  logic                        block_encrypt_rsp_rdy;
  logic           [BlkLen-1:0] block_encrypt_rsp_data;


  logic [2:0]                  cmd_stage_sfifo_cmd_err[NumApps];
  logic [NumApps-1:0]          cmd_stage_sfifo_cmd_err_sum;
  logic [NumApps-1:0]          cmd_stage_sfifo_cmd_err_wr;
  logic [NumApps-1:0]          cmd_stage_sfifo_cmd_err_rd;
  logic [NumApps-1:0]          cmd_stage_sfifo_cmd_err_st;
  logic [NumApps-1:0]          cmd_stage_word_dropped;
  logic [2:0]                  cmd_stage_sfifo_genbits_err[NumApps];
  logic [NumApps-1:0]          cmd_stage_sfifo_genbits_err_sum;
  logic [NumApps-1:0]          cmd_stage_sfifo_genbits_err_wr;
  logic [NumApps-1:0]          cmd_stage_sfifo_genbits_err_rd;
  logic [NumApps-1:0]          cmd_stage_sfifo_genbits_err_st;
  logic [NumApps-1:0]          cmd_stage_sm_err;

  logic [NumApps-1:0]          cmd_stage_vld;
  logic [InstIdWidth-1:0]      cmd_stage_shid[NumApps];
  logic [CmdBusWidth-1:0]      cmd_stage_bus[NumApps];
  logic [NumApps-1:0]          cmd_stage_rdy;
  logic [NumApps-1:0]          cmd_arb_req;
  logic [NumApps-1:0]          cmd_arb_gnt;
  logic [$clog2(NumApps)-1:0]  cmd_arb_idx;
  logic [NumApps-1:0]          cmd_arb_sop;
  logic [NumApps-1:0]          cmd_arb_mop;
  logic [NumApps-1:0]          cmd_arb_eop;
  logic [NumApps-1:0]          entropy_arb_req;
  logic [NumApps-1:0]          entropy_arb_gnt;
  logic [CmdBusWidth-1:0]      cmd_arb_bus[NumApps];
  logic [NumApps-1:0]          cmd_core_ack;
  csrng_cmd_sts_e [NumApps-1:0]cmd_core_ack_sts;
  logic [NumApps-1:0]          cmd_stage_ack;
  csrng_cmd_sts_e [NumApps-1:0]cmd_stage_ack_sts;
  logic [NumApps-1:0]          genbits_core_vld;
  logic [BlkLen-1:0]           genbits_core_bus[NumApps];
  logic [NumApps-1:0]          genbits_core_fips;
  logic [NumApps-1:0]          genbits_stage_vld;
  logic [NumApps-1:0]          genbits_stage_fips;
  logic [BlkLen-1:0]           genbits_stage_bus[NumApps];
  logic [NumApps-1:0]          genbits_stage_rdy;
  logic                        genbits_stage_vld_sw;
  logic                        genbits_stage_bus_rd_sw;
  logic [31:0]                 genbits_stage_bus_sw;

  logic [NumHwApps-1:0]        hw_exception_sts;
  logic [LcHwDebugCopies-1:0]  lc_hw_debug_on_fo;
  logic                        int_state_rd_allowed;
  logic                        int_state_wr_allowed;

  logic [30:0]                 err_code_test_bit;

  logic                        cs_rdata_capt_vld;
  logic                        cs_bus_cmp_alert;
  logic [NumApps-1:0]          invalid_cmd_seq_alert;
  logic [NumApps-1:0]          invalid_acmd_alert;
  logic [NumApps-1:0]          invalid_gen_cmd_alert;
  logic [NumApps-1:0]          reseed_cnt_alert;
  logic [NumApps-1:0]          gen_abort_req;
  logic [NumApps-1:0]          gen_abort_invalid_alert;
  logic [NumApps-1:0]          gen_abort_field_alert;
  logic                        sw_gen_abort_ack;

  logic [NumApps-1:0][31:0]                state_db_reseed_counter;
  logic [NumApps-1:0]                      state_db_inst_state;
  logic [NumApps-1:0][GenBitsCtrWidth-1:0] state_db_gen_cnt;
  logic [NumApps-1:0]                      state_db_gen_flag;
  logic [NumApps-1:0]                      cmd_stage_gen_flag;

  prim_mubi_pkg::mubi4_t [CsEnableCopies-1:0] mubi_cs_enable_fanout;
  prim_mubi_pkg::mubi4_t    [Flag0Copies-1:0] mubi_flag0_fanout;

  // Internal-state halt and save/restore signals
  logic                              int_state_overwrite_alert;
  logic                              int_state_num_invalid_alert;
  logic                              int_state_num_wr;
  logic [NumApps-1:0]                int_state_halted_pulse;
  logic [NumApps-1:0]                cmd_stage_halt;
  logic [NumApps-1:0]                cmd_stage_halted;
  logic [NumApps-1:0]                genbits_pending;
  logic [NumApps-1:0]                cmd_stage_restore;
  logic [CmdBusWidth-1:0]            int_state_val_rd_data;
  logic                              int_state_val_rd_en;
  logic                              int_state_val_wr_en;

  // flops
  acmd_e                      acmd_q, acmd_d;
  logic [NumAppsLg-1:0]       inst_id_q, inst_id_d;
  logic                       gen_last_q, gen_last_d;
  logic                       gen_first_q, gen_first_d;
  logic [GenBitsCtrWidth-1:0] gen_len_q, gen_len_d;
  logic [3:0]                 clen_q, clen_d;
  mubi4_t                     flag0_q, flag0_d;
  logic [NumAppsLg-1:0]       cmd_arb_idx_q, cmd_arb_idx_d;
  logic                       genbits_stage_fips_sw_q, genbits_stage_fips_sw_d;
  acmd_e                      ctr_drbg_cmd_q, ctr_drbg_cmd_d;
  logic [SeedLen-1:0]         entropy_src_seed_q, entropy_src_seed_d;
  logic                       entropy_src_fips_q, entropy_src_fips_d;
  logic                       seed_vld_q, seed_vld_d;
  logic                       es_req_pending_q, es_req_pending_d;
  logic                       entropy_arb_ready_q, entropy_arb_ready_d;
  logic [63:0]                cs_rdata_capt_q, cs_rdata_capt_d;
  logic                       cs_rdata_capt_vld_q, cs_rdata_capt_vld_d;
  logic                       sw_rdy_sts_q, sw_rdy_sts_d;
  logic                       sw_sts_ack_q, sw_sts_ack_d;
  logic [NumAppsLg-1:0]       int_state_num_q, int_state_num_d;
  logic [NumApps-1:0]         reseed_cnt_reached;

  always_ff @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni) begin
      acmd_q                  <= INV;
      inst_id_q               <= '0;
      gen_last_q              <= '0;
      gen_first_q             <= '0;
      gen_len_q               <= '0;
      clen_q                  <= '0;
      flag0_q                 <= prim_mubi_pkg::MuBi4False;
      cmd_arb_idx_q           <= '0;
      genbits_stage_fips_sw_q <= '0;
      ctr_drbg_cmd_q          <= INV;
      entropy_src_seed_q      <= '0;
      entropy_src_fips_q      <= '0;
      seed_vld_q              <= '0;
      es_req_pending_q        <= '0;
      entropy_arb_ready_q     <= '0;
      cs_rdata_capt_q         <= '0;
      cs_rdata_capt_vld_q     <= '0;
      sw_rdy_sts_q            <= '0;
      sw_sts_ack_q            <= '0;
      int_state_num_q         <= '0;
    end else begin
      acmd_q                  <= acmd_d;
      inst_id_q               <= inst_id_d;
      gen_last_q              <= gen_last_d;
      gen_first_q             <= gen_first_d;
      gen_len_q               <= gen_len_d;
      clen_q                  <= clen_d;
      flag0_q                 <= flag0_d;
      cmd_arb_idx_q           <= cmd_arb_idx_d;
      genbits_stage_fips_sw_q <= genbits_stage_fips_sw_d;
      ctr_drbg_cmd_q          <= ctr_drbg_cmd_d;
      entropy_src_seed_q      <= entropy_src_seed_d;
      entropy_src_fips_q      <= entropy_src_fips_d;
      seed_vld_q              <= seed_vld_d;
      es_req_pending_q        <= es_req_pending_d;
      entropy_arb_ready_q     <= entropy_arb_ready_d;
      cs_rdata_capt_q         <= cs_rdata_capt_d;
      cs_rdata_capt_vld_q     <= cs_rdata_capt_vld_d;
      sw_rdy_sts_q            <= sw_rdy_sts_d;
      sw_sts_ack_q            <= sw_sts_ack_d;
      int_state_num_q         <= int_state_num_d;
    end
  end

  //--------------------------------------------
  // instantiate interrupt hardware primitives
  //--------------------------------------------
  // All TLUL interrupts are collect in the section.

  prim_intr_hw #(
    .Width(1)
  ) u_intr_hw_cs_cmd_req_done (
    .clk_i                 (clk_i),
    .rst_ni                (rst_ni),
    .event_intr_i          (cmd_stage_ack[NumApps-1] || |int_state_halted_pulse),
    .reg2hw_intr_enable_q_i(reg2hw.intr_enable.cs_cmd_req_done.q),
    .reg2hw_intr_test_q_i  (reg2hw.intr_test.cs_cmd_req_done.q),
    .reg2hw_intr_test_qe_i (reg2hw.intr_test.cs_cmd_req_done.qe),
    .reg2hw_intr_state_q_i (reg2hw.intr_state.cs_cmd_req_done.q),
    .hw2reg_intr_state_de_o(hw2reg.intr_state.cs_cmd_req_done.de),
    .hw2reg_intr_state_d_o (hw2reg.intr_state.cs_cmd_req_done.d),
    .intr_o                (intr_cs_cmd_req_done_o)
  );

  // A command stage is blocked if it requests the seed while the request to ENTROPY_SRC has been
  // outstanding for more than one cycle.
  assign entropy_starved = |entropy_arb_req && es_req_pending_q && es_req_pending_d;

  // Only signal the start of each period during which a command stage is blocked.
  prim_edge_detector #(
    .Width(1),
    .ResetValue(1'b0),
    .EnSync(1'b0)
  ) u_prim_edge_detector_entropy_starved (
    .clk_i,
    .rst_ni,
    .d_i              (entropy_starved),
    .q_sync_o         (),
    .q_posedge_pulse_o(entropy_starved_posedge),
    .q_negedge_pulse_o()
  );

  prim_intr_hw #(
    .Width(1)
  ) u_intr_hw_cs_entropy_req (
    .clk_i                 (clk_i),
    .rst_ni                (rst_ni),
    .event_intr_i          (entropy_starved_posedge),
    .reg2hw_intr_enable_q_i(reg2hw.intr_enable.cs_entropy_req.q),
    .reg2hw_intr_test_q_i  (reg2hw.intr_test.cs_entropy_req.q),
    .reg2hw_intr_test_qe_i (reg2hw.intr_test.cs_entropy_req.qe),
    .reg2hw_intr_state_q_i (reg2hw.intr_state.cs_entropy_req.q),
    .hw2reg_intr_state_de_o(hw2reg.intr_state.cs_entropy_req.de),
    .hw2reg_intr_state_d_o (hw2reg.intr_state.cs_entropy_req.d),
    .intr_o                (intr_cs_entropy_req_o)
  );

  prim_intr_hw #(
    .Width(1)
  ) u_intr_hw_cs_hw_inst_exc (
    .clk_i                 (clk_i),
    .rst_ni                (rst_ni),
    .event_intr_i          (|hw_exception_sts),
    .reg2hw_intr_enable_q_i(reg2hw.intr_enable.cs_hw_inst_exc.q),
    .reg2hw_intr_test_q_i  (reg2hw.intr_test.cs_hw_inst_exc.q),
    .reg2hw_intr_test_qe_i (reg2hw.intr_test.cs_hw_inst_exc.qe),
    .reg2hw_intr_state_q_i (reg2hw.intr_state.cs_hw_inst_exc.q),
    .hw2reg_intr_state_de_o(hw2reg.intr_state.cs_hw_inst_exc.de),
    .hw2reg_intr_state_d_o (hw2reg.intr_state.cs_hw_inst_exc.d),
    .intr_o                (intr_cs_hw_inst_exc_o)
  );

  prim_intr_hw #(
    .Width(1)
  ) u_intr_hw_cs_fatal_err (
    .clk_i                 (clk_i),
    .rst_ni                (rst_ni),
    .event_intr_i          (event_cs_fatal_err),
    .reg2hw_intr_enable_q_i(reg2hw.intr_enable.cs_fatal_err.q),
    .reg2hw_intr_test_q_i  (reg2hw.intr_test.cs_fatal_err.q),
    .reg2hw_intr_test_qe_i (reg2hw.intr_test.cs_fatal_err.qe),
    .reg2hw_intr_state_q_i (reg2hw.intr_state.cs_fatal_err.q),
    .hw2reg_intr_state_de_o(hw2reg.intr_state.cs_fatal_err.de),
    .hw2reg_intr_state_d_o (hw2reg.intr_state.cs_fatal_err.d),
    .intr_o                (intr_cs_fatal_err_o)
  );

  prim_edge_detector #(
    .Width(NumApps),
    .ResetValue('0),
    .EnSync(0)
  ) u_prim_edge_detector_int_state_halted (
    .clk_i,
    .rst_ni,
    .d_i(cmd_stage_halted),
    .q_sync_o(),
    .q_posedge_pulse_o(int_state_halted_pulse),
    .q_negedge_pulse_o()
  );

  // Counter and FSM errors are structural errors and are always active regardless of the
  // functional state. main_sm_err_sum is not included here to prevent some tools from
  // inferring combo loops. However, to include the state machine error for testing,
  // we use the error code test bit (index 21) directly.
  logic fatal_loc_events;
  assign fatal_loc_events = block_encrypt_sm_err_sum || cmd_stage_sm_err_sum || ctr_drbg_sm_err_sum
                            || ctr_err_sum || err_code_test_bit[21];

  // set the interrupt sources
  assign event_cs_fatal_err = fatal_loc_events || main_sm_err_sum || (cs_enable_fo[1] &&
                              ((|cmd_stage_sfifo_cmd_err_sum) || (|cmd_stage_sfifo_genbits_err_sum)
                              || fifo_write_err_sum || fifo_read_err_sum || fifo_status_err_sum));


  // Individual error signals/sources
  assign cmd_stage_sm_err_sum     = (|cmd_stage_sm_err)  || err_code_test_bit[20];
  assign main_sm_err_sum          = cs_main_sm_err       || err_code_test_bit[21];
  assign ctr_drbg_sm_err_sum      = ctr_drbg_sm_err      || err_code_test_bit[22];
  assign block_encrypt_sm_err_sum = block_encrypt_sm_err || err_code_test_bit[25];

  // Collective error signals for each type of error
  assign ctr_err_sum         = ctr_drbg_v_ctr_err || state_db_reg_ptr_err || err_code_test_bit[26];
  assign fifo_write_err_sum  = (|cmd_stage_sfifo_genbits_err_wr) || (|cmd_stage_sfifo_cmd_err_wr) ||
                               err_code_test_bit[28];
  assign fifo_read_err_sum   = (|cmd_stage_sfifo_genbits_err_rd) || (|cmd_stage_sfifo_cmd_err_rd) ||
                               err_code_test_bit[29];
  assign fifo_status_err_sum = (|cmd_stage_sfifo_genbits_err_st) || (|cmd_stage_sfifo_cmd_err_st) ||
                               err_code_test_bit[30];

  // set the err code source bits
  assign hw2reg.err_code.sfifo_cmd_err.d = 1'b1;
  assign hw2reg.err_code.sfifo_cmd_err.de = cs_enable_fo[2] && (|cmd_stage_sfifo_cmd_err_sum);

  assign hw2reg.err_code.sfifo_genbits_err.d = 1'b1;
  assign hw2reg.err_code.sfifo_genbits_err.de = cs_enable_fo[3] &&
         (|cmd_stage_sfifo_genbits_err_sum);

  assign hw2reg.err_code.cmd_stage_sm_err.d = 1'b1;
  assign hw2reg.err_code.cmd_stage_sm_err.de = cs_enable_fo[19] && cmd_stage_sm_err_sum;

  assign hw2reg.err_code.main_sm_err.d = 1'b1;
  assign hw2reg.err_code.main_sm_err.de = cs_enable_fo[20] && main_sm_err_sum;

  assign hw2reg.err_code.ctr_drbg_sm_err.d = 1'b1;
  assign hw2reg.err_code.ctr_drbg_sm_err.de = cs_enable_fo[21] && ctr_drbg_sm_err_sum;

  assign hw2reg.err_code.aes_cipher_sm_err.d = 1'b1;
  assign hw2reg.err_code.aes_cipher_sm_err.de = cs_enable_fo[22] && block_encrypt_sm_err_sum;

  // set the err code type bits
  assign hw2reg.err_code.ctr_err.d = 1'b1;
  assign hw2reg.err_code.ctr_err.de = cs_enable_fo[23] && ctr_err_sum;

  assign hw2reg.err_code.fifo_write_err.d = 1'b1;
  assign hw2reg.err_code.fifo_write_err.de = cs_enable_fo[24] && fifo_write_err_sum;

  assign hw2reg.err_code.fifo_read_err.d = 1'b1;
  assign hw2reg.err_code.fifo_read_err.de = cs_enable_fo[25] && fifo_read_err_sum;

  assign hw2reg.err_code.fifo_state_err.d = 1'b1;
  assign hw2reg.err_code.fifo_state_err.de = cs_enable_fo[26] && fifo_status_err_sum;

  // Error testing decoding
  for (genvar i = 0; i < 31; i++) begin : gen_err_code_test_bit
    assign err_code_test_bit[i] = (reg2hw.err_code_test.q == i) && reg2hw.err_code_test.qe;
  end : gen_err_code_test_bit

  // alert - send all interrupt sources to the alert for the fatal case
  assign fatal_alert_o = event_cs_fatal_err;

  // alert test
  assign recov_alert_test_o = {
    reg2hw.alert_test.recov_alert.q &&
    reg2hw.alert_test.recov_alert.qe
  };
  assign fatal_alert_test_o = {
    reg2hw.alert_test.fatal_alert.q &&
    reg2hw.alert_test.fatal_alert.qe
  };


  assign recov_alert_event = cs_enable_pfa ||
         sw_app_enable_pfa ||
         read_int_state_pfa ||
         write_int_state_pfa ||
         acmd_flag0_pfa ||
         |reseed_cnt_alert ||
         |invalid_cmd_seq_alert ||
         |invalid_acmd_alert ||
         |invalid_gen_cmd_alert ||
         |gen_abort_invalid_alert ||
         |gen_abort_field_alert ||
         int_state_overwrite_alert ||
         int_state_num_invalid_alert ||
         int_state_halt_pfa ||
         cs_bus_cmp_alert;


  prim_edge_detector #(
    .Width(1),
    .ResetValue(0),
    .EnSync(0)
  ) u_prim_edge_detector_recov_alert (
    .clk_i,
    .rst_ni,
    .d_i(recov_alert_event),
    .q_sync_o(),
    .q_posedge_pulse_o(recov_alert_o),
    .q_negedge_pulse_o()
  );


  // check for illegal enable field states, and set alert if detected

  // SEC_CM: CONFIG.MUBI
  mubi4_t mubi_cs_enable;
  assign mubi_cs_enable = mubi4_t'(reg2hw.ctrl.enable.q);
  assign cs_enable_pfa = mubi4_test_invalid(mubi_cs_enable_fanout[0]);
  assign hw2reg.recov_alert_sts.enable_field_alert.de = cs_enable_pfa;
  assign hw2reg.recov_alert_sts.enable_field_alert.d  = cs_enable_pfa;

  for (genvar i = 1; i < CsEnableCopies; i = i+1) begin : gen_mubi_en_copies
    assign cs_enable_fo[i] = mubi4_test_true_strict(mubi_cs_enable_fanout[i]);
  end : gen_mubi_en_copies

  prim_mubi4_sync #(
    .NumCopies(CsEnableCopies),
    .AsyncOn(0)
  ) u_prim_mubi4_sync_cs_enable (
    .clk_i,
    .rst_ni,
    .mubi_i(mubi_cs_enable),
    .mubi_o(mubi_cs_enable_fanout)
  );

  // SEC_CM: CONFIG.MUBI
  mubi4_t mubi_sw_app_enable;
  mubi4_t [1:0] mubi_sw_app_enable_fanout;
  assign mubi_sw_app_enable = mubi4_t'(reg2hw.ctrl.sw_app_enable.q);
  assign sw_app_enable_pfe = mubi4_test_true_strict(mubi_sw_app_enable_fanout[0]);
  assign sw_app_enable_pfa = mubi4_test_invalid(mubi_sw_app_enable_fanout[1]);
  assign hw2reg.recov_alert_sts.sw_app_enable_field_alert.de = sw_app_enable_pfa;
  assign hw2reg.recov_alert_sts.sw_app_enable_field_alert.d  = sw_app_enable_pfa;

  prim_mubi4_sync #(
    .NumCopies(2),
    .AsyncOn(0)
  ) u_prim_mubi4_sync_sw_app_enable (
    .clk_i,
    .rst_ni,
    .mubi_i(mubi_sw_app_enable),
    .mubi_o(mubi_sw_app_enable_fanout)
  );

  // SEC_CM: CONFIG.MUBI
  mubi4_t mubi_read_int_state;
  mubi4_t [1:0] mubi_read_int_state_fanout;
  assign mubi_read_int_state = mubi4_t'(reg2hw.ctrl.read_int_state.q);
  assign read_int_state_pfe = mubi4_test_true_strict(mubi_read_int_state_fanout[0]);
  assign read_int_state_pfa = mubi4_test_invalid(mubi_read_int_state_fanout[1]);
  assign hw2reg.recov_alert_sts.read_int_state_field_alert.de = read_int_state_pfa;
  assign hw2reg.recov_alert_sts.read_int_state_field_alert.d  = read_int_state_pfa;

  prim_mubi4_sync #(
    .NumCopies(2),
    .AsyncOn(0)
  ) u_prim_mubi4_sync_read_int_state (
    .clk_i,
    .rst_ni,
    .mubi_i(mubi_read_int_state),
    .mubi_o(mubi_read_int_state_fanout)
  );

  // SEC_CM: CONFIG.MUBI
  mubi4_t mubi_write_int_state;
  mubi4_t [1:0] mubi_write_int_state_fanout;
  assign mubi_write_int_state = mubi4_t'(reg2hw.ctrl.write_int_state.q);
  assign write_int_state_pfe = mubi4_test_true_strict(mubi_write_int_state_fanout[0]);
  assign write_int_state_pfa = mubi4_test_invalid(mubi_write_int_state_fanout[1]);
  assign hw2reg.recov_alert_sts.write_int_state_field_alert.de = write_int_state_pfa;
  assign hw2reg.recov_alert_sts.write_int_state_field_alert.d  = write_int_state_pfa;

  prim_mubi4_sync #(
    .NumCopies(2),
    .AsyncOn(0)
  ) u_prim_mubi4_sync_write_int_state (
    .clk_i,
    .rst_ni,
    .mubi_i(mubi_write_int_state),
    .mubi_o(mubi_write_int_state_fanout)
  );

  // SEC_CM: CONFIG.MUBI
  mubi4_t mubi_fips_force_enable;
  mubi4_t [1:0] mubi_fips_force_enable_fanout;
  assign mubi_fips_force_enable = mubi4_t'(reg2hw.ctrl.fips_force_enable.q);
  assign fips_force_enable_pfe = mubi4_test_true_strict(mubi_fips_force_enable_fanout[0]);
  assign fips_force_enable_pfa = mubi4_test_invalid(mubi_fips_force_enable_fanout[1]);
  assign hw2reg.recov_alert_sts.fips_force_enable_field_alert.de = fips_force_enable_pfa;
  assign hw2reg.recov_alert_sts.fips_force_enable_field_alert.d  = fips_force_enable_pfa;

  prim_mubi4_sync #(
    .NumCopies(2),
    .AsyncOn(0)
  ) u_prim_mubi4_sync_fips_force_enable (
    .clk_i,
    .rst_ni,
    .mubi_i(mubi_fips_force_enable),
    .mubi_o(mubi_fips_force_enable_fanout)
  );

  // SEC_CM: CONFIG.MUBI
  mubi4_t mubi_int_state_halt;
  mubi4_t [1:0] mubi_int_state_halt_fanout;
  assign mubi_int_state_halt = mubi4_t'(reg2hw.int_state_halt.q);
  assign int_state_halt_pfe = mubi4_test_true_strict(mubi_int_state_halt_fanout[0]);
  assign int_state_halt_pfa = mubi4_test_invalid(mubi_int_state_halt_fanout[1]);
  assign hw2reg.recov_alert_sts.int_state_halt_field_alert.de = int_state_halt_pfa;
  assign hw2reg.recov_alert_sts.int_state_halt_field_alert.d  = int_state_halt_pfa;

  prim_mubi4_sync #(
    .NumCopies(2),
    .AsyncOn(0)
  ) u_prim_mubi4_sync_int_state_halt (
    .clk_i,
    .rst_ni,
    .mubi_i(mubi_int_state_halt),
    .mubi_o(mubi_int_state_halt_fanout)
  );

  // master module enable
  assign sw_app_enable = sw_app_enable_pfe;
  assign read_int_state = read_int_state_pfe;
  assign write_int_state = write_int_state_pfe;
  assign fips_force_enable = fips_force_enable_pfe;
  assign int_state_halt = int_state_halt_pfe;

  //------------------------------------------
  // Internal-state save/restore control
  //------------------------------------------
  // This section of the RTL halts the selected instance and gates access to its internal state.

  // Only writes selecting a valid instance are accepted, others are ignored and raise an alert.
  // The selected instance cannot be changed while INT_STATE_HALT is set.
  assign int_state_num_wr = reg2hw.int_state_num.qe && (32'(reg2hw.int_state_num.q) < NumApps);
  assign int_state_num_invalid_alert = (reg2hw.int_state_num.qe && !int_state_num_wr) ||
                                       (32'(int_state_num_q) >= NumApps);
  assign int_state_num_d = int_state_num_wr ? reg2hw.int_state_num.q[NumAppsLg-1:0] :
                                              int_state_num_q;
  assign hw2reg.int_state_num.d = 4'(int_state_num_q);
  assign hw2reg.int_state_num_regwen.d = !int_state_halt;

  // Permission gates for reading and writing the internal state of the selected instance.
  // Writing is only allowed while the selected instance is halted.
  assign int_state_rd_allowed = cs_enable_fo[46] && read_int_state &&
                                (32'(int_state_num_q) < NumApps) &&
                                reg2hw.int_state_read_enable.q[int_state_num_q];
  assign int_state_wr_allowed = cs_enable_fo[47] && write_int_state &&
                                (32'(int_state_num_q) < NumApps) &&
                                reg2hw.int_state_write_enable.q[int_state_num_q] &&
                                cmd_stage_halted[int_state_num_q];

  // The selected instance is halted for as long as INT_STATE_HALT is set, provided that halting is
  // enabled for it.
  for (genvar ai = 0; ai < NumApps; ai = ai+1) begin : gen_cmd_stage_halt
    assign cmd_stage_halt[ai] = cs_enable_fo[5] && int_state_halt &&
                                (int_state_num_q == ai) &&
                                reg2hw.int_state_halt_enable.q[ai];
  end : gen_cmd_stage_halt

  // Generated bits of the SW instance may also wait in the SW genbits FIFO.
  for (genvar ai = 0; ai < NumApps; ai = ai+1) begin : gen_genbits_pending
    if (ai == NumApps-1) begin : gen_sw
      assign genbits_pending[ai] = genbits_stage_vld[ai] || genbits_stage_vld_sw;
    end else begin : gen_hw
      assign genbits_pending[ai] = genbits_stage_vld[ai];
    end
  end : gen_genbits_pending

  // Report the halted status of the selected instance.
  assign hw2reg.int_state_sts.halted.de = 1'b1;
  assign hw2reg.int_state_sts.halted.d  = cmd_stage_halted[int_state_num_q];
  assign hw2reg.int_state_sts.genbits_vld.de = 1'b1;
  assign hw2reg.int_state_sts.genbits_vld.d  = genbits_pending[int_state_num_q];
  assign hw2reg.int_state_sts.gen_in_progress.de = 1'b1;
  assign hw2reg.int_state_sts.gen_in_progress.d  = state_db_gen_flag[int_state_num_q];

  //------------------------------------------
  // application interface
  //------------------------------------------
  // Each application port has its own
  // csrng_cmd_stage block to receive the
  // command, track the state of its completion,
  // and return any genbits if the command
  // is a generate command.

  // SEC_CM: CONFIG.MUBI
  mubi4_t [NumApps-1:0]      mubi_gen_abort;
  mubi4_t [NumApps-1:0][1:0] mubi_gen_abort_fanout;

  for (genvar ai = 0; ai < NumApps; ai = ai+1) begin : gen_cmd_stage

    assign mubi_gen_abort[ai] = mubi4_t'(reg2hw.gen_abort[ai].q);
    assign gen_abort_req[ai] = mubi4_test_true_strict(mubi_gen_abort_fanout[ai][0]);
    assign gen_abort_field_alert[ai] = mubi4_test_invalid(mubi_gen_abort_fanout[ai][1]);

    prim_mubi4_sync #(
      .NumCopies(2),
      .AsyncOn(0)
    ) u_prim_mubi4_sync_gen_abort (
      .clk_i,
      .rst_ni,
      .mubi_i(mubi_gen_abort[ai]),
      .mubi_o(mubi_gen_abort_fanout[ai])
    );

    // GEN_ABORT always self-clears the cycle after being written.
    // The request is handled by cmd_stage.
    assign hw2reg.gen_abort[ai].de = 1'b1;
    assign hw2reg.gen_abort[ai].d  = prim_mubi_pkg::MuBi4False;

    csrng_cmd_stage u_csrng_cmd_stage (
      .clk_i                        (clk_i),
      .rst_ni                       (rst_ni),
      .cs_enable_i                  (cs_enable_fo[27]),
      .cmd_stage_vld_i              (cmd_stage_vld[ai]),
      .cmd_stage_shid_i             (cmd_stage_shid[ai]),
      .cmd_stage_bus_i              (cmd_stage_bus[ai]),
      .cmd_stage_rdy_o              (cmd_stage_rdy[ai]),
      .reseed_cnt_reached_i         (reseed_cnt_reached[ai]),
      .instantiated_i               (state_db_inst_state[ai]),
      .cmd_gen_cnt_i                (state_db_gen_cnt[ai]),
      .cmd_gen_flag_i               (state_db_gen_flag[ai]),
      .cmd_gen_flag_o               (cmd_stage_gen_flag[ai]),
      .restore_i                    (cmd_stage_restore[ai]),
      .reseed_cnt_alert_o           (reseed_cnt_alert[ai]),
      .invalid_cmd_seq_alert_o      (invalid_cmd_seq_alert[ai]),
      .invalid_acmd_alert_o         (invalid_acmd_alert[ai]),
      .invalid_gen_cmd_alert_o      (invalid_gen_cmd_alert[ai]),
      .gen_abort_req_i              (gen_abort_req[ai]),
      .gen_abort_invalid_o          (gen_abort_invalid_alert[ai]),
      .halt_i                       (cmd_stage_halt[ai]),
      .halted_o                     (cmd_stage_halted[ai]),
      .cmd_arb_req_o                (cmd_arb_req[ai]),
      .cmd_arb_sop_o                (cmd_arb_sop[ai]),
      .cmd_arb_mop_o                (cmd_arb_mop[ai]),
      .cmd_arb_eop_o                (cmd_arb_eop[ai]),
      .entropy_arb_req_o            (entropy_arb_req[ai]),
      .entropy_arb_gnt_i            (entropy_arb_gnt[ai]),
      .cmd_arb_gnt_i                (cmd_arb_gnt[ai]),
      .cmd_arb_bus_o                (cmd_arb_bus[ai]),
      .cmd_ack_i                    (cmd_core_ack[ai]),
      .cmd_ack_sts_i                (cmd_core_ack_sts[ai]),
      .cmd_stage_ack_o              (cmd_stage_ack[ai]),
      .cmd_stage_ack_sts_o          (cmd_stage_ack_sts[ai]),
      .genbits_vld_i                (genbits_core_vld[ai]),
      .genbits_bus_i                (genbits_core_bus[ai]),
      .genbits_fips_i               (genbits_core_fips[ai]),
      .genbits_vld_o                (genbits_stage_vld[ai]),
      .genbits_rdy_i                (genbits_stage_rdy[ai]),
      .genbits_bus_o                (genbits_stage_bus[ai]),
      .genbits_fips_o               (genbits_stage_fips[ai]),
      .cmd_stage_sfifo_cmd_err_o    (cmd_stage_sfifo_cmd_err[ai]),
      .cmd_stage_sfifo_genbits_err_o(cmd_stage_sfifo_genbits_err[ai]),
      .cmd_stage_sm_err_o           (cmd_stage_sm_err[ai])
    );

    // Set reseed_cnt_reached to true if the max number of generate requests between reseeds
    // has been reached for the respective counter.
    assign reseed_cnt_reached[ai] = (state_db_reseed_counter[ai] >= reg2hw.reseed_interval.q);

    // GEN_ABORT status polling interface.
    assign hw2reg.gen_abort_status[ai].de = cmd_stage_ack[ai] &&
                                            (cmd_stage_ack_sts[ai] == CMD_STS_GEN_ABORTED);
    assign hw2reg.gen_abort_status[ai].d  = 1'b1;

  end : gen_cmd_stage

  // SW interface connection (only 1, and must be present)
  // cmd req
  assign cmd_stage_vld[NumApps-1]  = reg2hw.cmd_req.qe;
  assign cmd_stage_bus[NumApps-1]  = reg2hw.cmd_req.q;
  assign cmd_stage_shid[NumApps-1] = InstIdWidth'(NumApps-1);

  // The SW interface doesn't wait for a handshake, a word written while not ready is dropped.
  assign cmd_stage_word_dropped[NumApps-1] = cmd_stage_vld[NumApps-1] && !cmd_stage_rdy[NumApps-1];

  assign hw2reg.sw_cmd_sts.cmd_rdy.de = 1'b1;
  assign hw2reg.sw_cmd_sts.cmd_rdy.d  = !cmd_stage_vld[NumApps-1] && sw_rdy_sts_q;

  assign sw_rdy_sts_d =
         !cs_enable_fo[28] ? 1'b0 :
         cmd_stage_vld[NumApps-1] ? 1'b0 :
         cmd_stage_rdy[NumApps-1];

  // cmd sts ack
  assign hw2reg.sw_cmd_sts.cmd_ack.de = 1'b1;
  assign hw2reg.sw_cmd_sts.cmd_ack.d = sw_sts_ack_d;
  assign sw_sts_ack_d =
         !cs_enable_fo[42] ? 1'b0 :
         cmd_stage_vld[NumApps-1] ? 1'b0 :
         cmd_stage_ack[NumApps-1] ? 1'b1 :
         sw_sts_ack_q;
  // cmd ack sts
  assign hw2reg.sw_cmd_sts.cmd_sts.de = cmd_stage_ack[NumApps-1];
  assign hw2reg.sw_cmd_sts.cmd_sts.d = cmd_stage_ack_sts[NumApps-1];
  // genbits
  assign hw2reg.genbits_vld.genbits_vld.d = genbits_stage_vld_sw;
  assign hw2reg.genbits_vld.genbits_fips.d = genbits_stage_fips_sw_q;
  assign hw2reg.genbits.d = sw_app_enable ? genbits_stage_bus_sw : '0;
  assign genbits_stage_bus_rd_sw = sw_app_enable & reg2hw.genbits.re;

  // Signal to clear SW genbits fifo on GEN abort.
  assign sw_gen_abort_ack = cmd_stage_ack[NumApps-1] &&
                            (cmd_stage_ack_sts[NumApps-1] == CMD_STS_GEN_ABORTED);

  // pack the gen bits into a 32 bit register sized word
  prim_packer_fifo #(
    .InW(BlkLen),
    .OutW(32),
    .ClearOnRead(1'b0)
  ) u_prim_packer_fifo_sw_genbits (
    .clk_i   (clk_i),
    .rst_ni  (rst_ni),
    .clr_i   (!cs_enable_fo[29] || sw_gen_abort_ack || cmd_stage_restore[NumApps-1]),
    .wvalid_i(genbits_stage_vld[NumApps-1]),
    .wdata_i (genbits_stage_bus[NumApps-1]),
    .wready_o(genbits_stage_rdy[NumApps-1]),
    .rvalid_o(genbits_stage_vld_sw),
    .rdata_o (genbits_stage_bus_sw),
    .rready_i(genbits_stage_bus_rd_sw),
    .depth_o ()
  );

  // flops for SW fips status
  assign genbits_stage_fips_sw_d =
         (!cs_enable_fo[30]) ? 1'b0 :
         (genbits_stage_rdy[NumApps-1] && genbits_stage_vld[NumApps-1]) ?
                                          genbits_stage_fips[NumApps-1] :
                                          genbits_stage_fips_sw_q;

  //--------------------------------------------
  // data path integrity check
  // - a countermeasure to detect entropy bus tampering attempts
  // - checks to make sure repeated data sets off an alert for sw to handle
  //--------------------------------------------

  // SEC_CM: SW_GENBITS.BUS.CONSISTENCY

  // capture a copy of the genbits data
  assign cs_rdata_capt_vld = (genbits_stage_vld[NumApps-1] && genbits_stage_rdy[NumApps-1]);

  assign cs_rdata_capt_d = cs_rdata_capt_vld ? genbits_stage_bus[NumApps-1][63:0] : cs_rdata_capt_q;

  assign cs_rdata_capt_vld_d =
         !cs_enable_fo[31] ? 1'b0 :
         cs_rdata_capt_vld ? 1'b1 :
         cs_rdata_capt_vld_q;

  // continuous compare of the entropy data for sw port
  assign cs_bus_cmp_alert = cs_rdata_capt_vld && cs_rdata_capt_vld_q &&
         (cs_rdata_capt_q == genbits_stage_bus[NumApps-1][63:0]); // only look at 64 bits

  assign hw2reg.recov_alert_sts.cs_bus_cmp_alert.de = cs_bus_cmp_alert;
  assign hw2reg.recov_alert_sts.cs_bus_cmp_alert.d  = cs_bus_cmp_alert;

  assign hw2reg.recov_alert_sts.cmd_stage_invalid_acmd_alert.de = |invalid_acmd_alert;
  assign hw2reg.recov_alert_sts.cmd_stage_invalid_acmd_alert.d  = |invalid_acmd_alert;

  assign hw2reg.recov_alert_sts.cmd_stage_invalid_gen_cmd_alert.de = |invalid_gen_cmd_alert;
  assign hw2reg.recov_alert_sts.cmd_stage_invalid_gen_cmd_alert.d  = |invalid_gen_cmd_alert;

  assign hw2reg.recov_alert_sts.cmd_stage_invalid_cmd_seq_alert.de = |invalid_cmd_seq_alert;
  assign hw2reg.recov_alert_sts.cmd_stage_invalid_cmd_seq_alert.d  = |invalid_cmd_seq_alert;

  assign hw2reg.recov_alert_sts.cmd_stage_reseed_cnt_alert.de = |reseed_cnt_alert;
  assign hw2reg.recov_alert_sts.cmd_stage_reseed_cnt_alert.d  = |reseed_cnt_alert;

  assign hw2reg.recov_alert_sts.gen_abort_invalid_alert.de = |gen_abort_invalid_alert;
  assign hw2reg.recov_alert_sts.gen_abort_invalid_alert.d  = |gen_abort_invalid_alert;

  assign hw2reg.recov_alert_sts.gen_abort_field_alert.de = |gen_abort_field_alert;
  assign hw2reg.recov_alert_sts.gen_abort_field_alert.d  = |gen_abort_field_alert;

  assign hw2reg.recov_alert_sts.int_state_overwrite_alert.de = int_state_overwrite_alert;
  assign hw2reg.recov_alert_sts.int_state_overwrite_alert.d  = int_state_overwrite_alert;

  assign hw2reg.recov_alert_sts.int_state_num_invalid_alert.de = int_state_num_invalid_alert;
  assign hw2reg.recov_alert_sts.int_state_num_invalid_alert.d  = int_state_num_invalid_alert;


  // HW interface connections (up to 16, numbered 0-14)
  for (genvar hai = 0; hai < (NumApps-1); hai = hai+1) begin : gen_app_if
    // cmd req
    assign cmd_stage_vld[hai]  = csrng_cmd_i[hai].csrng_req_valid;
    assign cmd_stage_word_dropped[hai] = 1'b0;
    assign cmd_stage_shid[hai] = hai;
    assign cmd_stage_bus[hai]  = csrng_cmd_i[hai].csrng_req_bus;
    assign csrng_cmd_o[hai].csrng_req_ready = cmd_stage_rdy[hai];
    // cmd ack
    assign csrng_cmd_o[hai].csrng_rsp_ack = cmd_stage_ack[hai];
    assign csrng_cmd_o[hai].csrng_rsp_sts = cmd_stage_ack_sts[hai];
    // genbits
    assign csrng_cmd_o[hai].genbits_valid = genbits_stage_vld[hai];
    assign csrng_cmd_o[hai].genbits_fips  = genbits_stage_fips[hai];
    assign csrng_cmd_o[hai].genbits_bus   = genbits_stage_bus[hai];
    assign genbits_stage_rdy[hai] = csrng_cmd_i[hai].genbits_ready;
    // exception status
    assign hw_exception_sts[hai] = cmd_stage_ack[hai] &&
                                   (cmd_stage_ack_sts[hai] != CMD_STS_SUCCESS);
  end : gen_app_if

  // set fifo err status bits
  for (genvar i = 0; i < NumApps; i = i+1) begin : gen_fifo_sts
    assign cmd_stage_sfifo_cmd_err_sum[i] = (|cmd_stage_sfifo_cmd_err[i] ||
                                             cmd_stage_word_dropped[i] ||
                                             err_code_test_bit[0]);
    assign cmd_stage_sfifo_cmd_err_wr[i] = cmd_stage_sfifo_cmd_err[i][2] ||
                                           cmd_stage_word_dropped[i];
    assign cmd_stage_sfifo_cmd_err_rd[i] = cmd_stage_sfifo_cmd_err[i][1];
    assign cmd_stage_sfifo_cmd_err_st[i] = cmd_stage_sfifo_cmd_err[i][0];
    assign cmd_stage_sfifo_genbits_err_sum[i] = (|cmd_stage_sfifo_genbits_err[i] ||
                                                 err_code_test_bit[1]);
    assign cmd_stage_sfifo_genbits_err_wr[i] = cmd_stage_sfifo_genbits_err[i][2];
    assign cmd_stage_sfifo_genbits_err_rd[i] = cmd_stage_sfifo_genbits_err[i][1];
    assign cmd_stage_sfifo_genbits_err_st[i] = cmd_stage_sfifo_genbits_err[i][0];
  end : gen_fifo_sts

  //----------------------------------------------------
  // app entropy and command arbiters and state machine
  //----------------------------------------------------
  // Instantiate and reseed commands that
  // require entropy first arbitrate for the
  // seed. All commands that arrive from the
  // application ports are then arbitrated for
  // and processed by the main state machine
  // logic block.

  assign cmd_arb_idx_d = (acmd_avail && acmd_accept) ? cmd_arb_idx : cmd_arb_idx_q;

  assign acmd_sop = cmd_arb_sop[cmd_arb_idx_q]; // Start-of-Packet
  assign acmd_mop = cmd_arb_mop[cmd_arb_idx_q]; // Mid-of-Packet
  assign acmd_eop = cmd_arb_eop[cmd_arb_idx_q]; // End-of-Packet
  assign acmd_bus = cmd_arb_bus[cmd_arb_idx_q]; // Actual bus data; content changes with s/m/eop

  // Some tools reject assignment patterns in port connections.
  logic cmd_arb_data [NumApps];
  assign cmd_arb_data = '{default: 1'b0};

  // Arbitrates the seed between the command stages with an instantiate or reseed command that
  // requires entropy.
  prim_arbiter_ppc #(
    .EnDataPort(0),
    .N(NumApps),
    .DW(1)
  ) u_prim_arbiter_ppc_entropy (
    .clk_i    (clk_i),
    .rst_ni   (rst_ni),
    .req_chk_i(cs_enable_fo[8]),
    .req_i    (entropy_arb_req),
    .data_i   (cmd_arb_data),
    .gnt_o    (entropy_arb_gnt),
    .idx_o    (),
    .valid_o  (),
    .data_o   (),
    .ready_i  (entropy_arb_ready_q)
  );

  prim_arbiter_ppc #(
    .EnDataPort(0),    // Ignore data port
    .N(NumApps),  // Number of request ports
    .DW(1) // Data width
  ) u_prim_arbiter_ppc_acmd (
    .clk_i    (clk_i),
    .rst_ni   (rst_ni),
    .req_chk_i(cs_enable_fo[4]),
    .req_i    (cmd_arb_req),
    .data_i   (cmd_arb_data),
    .gnt_o    (cmd_arb_gnt),
    .idx_o    (cmd_arb_idx),
    .valid_o  (acmd_avail), // 1 req
    .data_o   (), //NC
    .ready_i  (acmd_accept) // 1 fsm rdy
  );

  assign acmd_flag0_pfa = mubi4_test_invalid(flag0_q);
  assign hw2reg.recov_alert_sts.acmd_flag0_field_alert.de = acmd_flag0_pfa;
  assign hw2reg.recov_alert_sts.acmd_flag0_field_alert.d  = acmd_flag0_pfa;

  // parse the command bus
  assign acmd_hold = acmd_sop ? acmd_e'(acmd_bus[CmdWidth-1:0]) : acmd_q;

  always_comb begin
    acmd_d      = acmd_q;
    inst_id_d   = inst_id_q;
    gen_first_d = gen_first_q;
    gen_len_d   = gen_len_q;
    gen_last_d  = gen_last_q;
    clen_d      = clen_q;
    flag0_d     = flag0_q;

    if (acmd_sop) begin
      acmd_d      = acmd_e'(acmd_bus[CmdWidth-1:0]);
      inst_id_d   = acmd_bus[12 +: NumAppsLg];
      gen_first_d = acmd_bus[29];
      gen_len_d   = acmd_bus[17 +: GenBitsCtrWidth];
      gen_last_d  = acmd_bus[16];
      clen_d      = acmd_bus[7:4];
      if ((acmd_bus[2:0] == INS) || (acmd_bus[2:0] == RES)) begin
        flag0_d = mubi4_t'(acmd_bus[11:8]);
      end
    end

    if (!cs_enable_fo[32]) begin
      acmd_d      = INV;
      inst_id_d   = '0;
      gen_first_d = '0;
      gen_len_d   = '0;
      gen_last_d  = '0;
      clen_d      = '0;
      flag0_d     = prim_mubi_pkg::MuBi4False;
    end
  end

  // SEC_CM: CTRL.MUBI
  mubi4_t mubi_flag0;
  assign mubi_flag0 = flag0_q;

  for (genvar i = 0; i < Flag0Copies; i = i+1) begin : gen_mubi_flag0_copies
    assign flag0_fo[i] = mubi4_test_true_strict(mubi_flag0_fanout[i]);
  end : gen_mubi_flag0_copies

  prim_mubi4_sync #(
    .NumCopies(Flag0Copies),
    .AsyncOn(0)
  ) u_prim_mubi4_sync_flag0 (
    .clk_i,
    .rst_ni,
    .mubi_i(mubi_flag0),
    .mubi_o(mubi_flag0_fanout)
  );

  // sm to process all instantiation requests
  // SEC_CM: MAIN_SM.CTR.LOCAL_ESC
  csrng_main_sm u_csrng_main_sm (
    .clk_i                 (clk_i),
    .rst_ni                (rst_ni),
    .enable_i              (cs_enable_fo[36]),
    .acmd_avail_i          (acmd_avail),
    .acmd_accept_o         (acmd_accept),
    .acmd_i                (acmd_hold),
    .acmd_eop_i            (acmd_eop),
    .cmd_req_o             (main_sm_cmd_req),
    .cmd_ack_i             (ctr_drbg_cmd_ack),
    .clr_adata_packer_o    (clr_adata_packer),
    .local_escalate_i      (fatal_loc_events),
    .main_sm_state_o       (cs_main_sm_state),
    .main_sm_err_o         (cs_main_sm_err)
  );

  for (genvar csi = 0; csi < NumApps; csi = csi+1) begin : gen_cmd_ack
    assign cmd_core_ack[csi] = ctr_drbg_cmd_ack && (ctr_drbg_cmd_ack_data.inst_id == csi);
    assign cmd_core_ack_sts[csi] = ctr_drbg_cmd_ack_sts;
    assign genbits_core_vld[csi] = ctr_drbg_bits_vld && (ctr_drbg_cmd_ack_data.inst_id == csi);
    assign genbits_core_bus[csi] = ctr_drbg_bits_data;
    assign genbits_core_fips[csi] = ctr_drbg_bits_fips;
  end : gen_cmd_ack


  prim_packer_fifo #(
    .InW(32),
    .OutW(SeedLen),
    .ClearOnRead(1'b1)
  ) u_prim_packer_fifo_adata (
    .clk_i   (clk_i),
    .rst_ni  (rst_ni),
    .clr_i   (!cs_enable_fo[37] || packer_adata_clr),
    .wvalid_i(acmd_mop),
    .wdata_i (acmd_bus),
    .wready_o(),
    .rvalid_o(),
    .rdata_o (packer_adata),
    .rready_i(packer_adata_pop),
    .depth_o (packer_adata_depth)
  );

  assign packer_adata_pop = cs_enable_fo[38] &&
         clr_adata_packer && (packer_adata_depth == ADataDepthClog'(CmdMaxClen));

  assign packer_adata_clr = cs_enable_fo[39] &&
         clr_adata_packer && (packer_adata_depth < ADataDepthClog'(CmdMaxClen));

  // Right-extend partial adata with zeros.
  assign packer_adata_shifted = packer_adata << (32 * (CmdMaxClen - packer_adata_depth));

  //-------------------------------------
  // csrng_state_db instantiation
  //-------------------------------------
  // Holds the internal state of each csrng instance. Gets updated after every command.

  assign int_state_val_rd_en = int_state_rd_allowed && reg2hw.int_state_val.re;
  assign int_state_val_wr_en = int_state_wr_allowed && reg2hw.int_state_val.qe;

  csrng_state_db u_csrng_state_db (
    .clk_i   (clk_i),
    .rst_ni  (rst_ni),
    .enable_i(cs_enable_fo[41]),

    .rd_inst_id_i(inst_id_q),
    .rd_state_o  (state_db_rd_data),

    .wr_vld_i   (state_db_wr_vld),
    .wr_data_i  (ctr_drbg_cmd_ack_data),

    .reg_inst_id_i        (int_state_num_q),
    .reg_ptr_clr_i        (int_state_num_wr),
    .reg_rd_en_i          (int_state_val_rd_en),
    .reg_rd_data_o        (int_state_val_rd_data),
    .reg_wr_en_i          (int_state_val_wr_en),
    .reg_wr_data_i        (reg2hw.int_state_val.q),
    .reg_overwrite_alert_o(int_state_overwrite_alert),
    .reg_restored_o       (cmd_stage_restore),

    .reseed_counter_o(state_db_reseed_counter),
    .inst_state_o    (state_db_inst_state),
    .gen_cnt_o       (state_db_gen_cnt),
    .gen_flag_i      (cmd_stage_gen_flag),
    .gen_flag_o      (state_db_gen_flag),

    .reg_ptr_err_o(state_db_reg_ptr_err)
  );

  // Internal state reads return zero unless reading is enabled for the selected instance.
  assign hw2reg.int_state_val.d = int_state_rd_allowed ? int_state_val_rd_data : '0;

  // Forward the reseed counter values to the register interface.
  always_comb begin : reseed_counter_assign
    for (int i = 0; i < NumApps; i++) begin
      hw2reg.reseed_counter[i].d = state_db_reseed_counter[i];
    end
  end

  //--------------------------------------------
  // entropy interface
  //--------------------------------------------
  // Basic interface logic with the entropy_src block

  // Request a new seed whenever the last one has been consumed. Once asserted, the request is kept
  // until it has been acknowledged, even if CSRNG gets disabled in the meantime.
  assign entropy_src_hw_if_o.es_req = (cs_enable_fo[43] && !seed_vld_q) || es_req_pending_q;
  assign es_req_pending_d = entropy_src_hw_if_o.es_req && !entropy_src_hw_if_i.es_ack;
  assign es_handshake = entropy_src_hw_if_o.es_req && entropy_src_hw_if_i.es_ack;


  // SEC_CM: CONSTANTS.LC_GATED
  assign seed_diversification = lc_hw_debug_on_fo[0] ? RndCnstCsKeymgrDivNonProduction :
                                                       RndCnstCsKeymgrDivProduction;

  // Capture entropy from entropy_src
  assign entropy_src_seed_d =
         es_handshake ? (entropy_src_hw_if_i.es_bits ^ seed_diversification) : entropy_src_seed_q;
  assign entropy_src_fips_d =
         es_handshake ? entropy_src_hw_if_i.es_fips : entropy_src_fips_q;

  // The seed is consumed once an instantiate or reseed command using it has completed.
  assign seed_consumed = ctr_drbg_cmd_req && ctr_drbg_cmd_ack &&
                         (acmd_q inside {INS, RES}) && !flag0_fo[0];

  // SW can only clear a held seed that hasn't been granted yet, as the granted command uses it.
  assign seed_clear = reg2hw.seed_clear.q && entropy_arb_ready_q && !(|entropy_arb_gnt);

  // SEED_CLEAR always self-clears the cycle after being written.
  assign hw2reg.seed_clear.de = 1'b1;
  assign hw2reg.seed_clear.d  = 1'b0;

  // A seed is valid from its arrival until it has been consumed or cleared.
  assign seed_vld_d = !cs_enable_fo[6]            ? 1'b0 :
                      es_handshake                ? 1'b1 :
                      seed_consumed || seed_clear ? 1'b0 :
                      seed_vld_q;

  // The seed can be granted once, from its arrival until the entropy arbiter grants it or it is
  // cleared.
  assign entropy_arb_ready_d = !cs_enable_fo[7]                 ? 1'b0 :
                               es_handshake                     ? 1'b1 :
                               (|entropy_arb_gnt) || seed_clear ? 1'b0 :
                               entropy_arb_ready_q;

  //-------------------------------------
  // CTR DRBG instantiation
  //-------------------------------------

  assign ctr_drbg_cmd_req = !cs_enable_fo[45] ? 1'b0 : main_sm_cmd_req;
  assign ctr_drbg_cmd_d   = !cs_enable_fo[44] ?  INV : acmd_hold;

  assign ctr_drbg_cmd_req_data = '{
    inst_id:       inst_id_q,
    cmd:           ctr_drbg_cmd_q,
    key_v:         state_db_rd_data.key_v,
    pdata:         packer_adata_shifted,
    rs_ctr:        state_db_rd_data.rs_ctr,
    fips:          state_db_rd_data.fips,
    gen_ctr:       state_db_rd_data.gen_ctr,
    gen_adata:     state_db_rd_data.gen_adata,
    gen_adata_vld: state_db_rd_data.gen_adata_vld
  };

  csrng_ctr_drbg u_csrng_ctr_drbg (
    .clk_i   (clk_i),
    .rst_ni  (rst_ni),
    .enable_i(cs_enable_fo[49]),

    .cmd_req_i             (ctr_drbg_cmd_req),
    .cmd_req_data_i        (ctr_drbg_cmd_req_data),
    .cmd_req_entropy_i     (flag0_fo[1] ? '0 : entropy_src_seed_q),
    .cmd_req_entropy_fips_i(fips_force_enable && reg2hw.fips_force.q[inst_id_q] ? 1'b1 :
                            flag0_fo[2] ? 1'b0 : entropy_src_fips_q),
    .cmd_req_glast_i       (gen_last_q),
    .cmd_req_gen_first_i   (gen_first_q),
    .cmd_req_glen_i        (gen_len_q),
    .cmd_req_clen_i        (clen_q),

    .cmd_ack_o     (ctr_drbg_cmd_ack),
    .cmd_ack_data_o(ctr_drbg_cmd_ack_data),
    .cmd_ack_sts_o (ctr_drbg_cmd_ack_sts),

    .bits_vld_o (ctr_drbg_bits_vld),
    .bits_data_o(ctr_drbg_bits_data),
    .bits_fips_o(ctr_drbg_bits_fips),

    .state_db_wr_o(state_db_wr_vld),

    .block_encrypt_req_vld_o (block_encrypt_req_vld),
    .block_encrypt_req_rdy_i (block_encrypt_req_rdy),
    .block_encrypt_req_data_o(block_encrypt_req_data),

    .block_encrypt_rsp_vld_i (block_encrypt_rsp_vld),
    .block_encrypt_rsp_rdy_o (block_encrypt_rsp_rdy),
    .block_encrypt_rsp_data_i(block_encrypt_rsp_data),

    .ctr_err_o(ctr_drbg_v_ctr_err),
    .sm_err_o (ctr_drbg_sm_err)
  );

  //-------------------------------------
  // csrng_block_encrypt instantiation
  //-------------------------------------

  csrng_block_encrypt #(
    .SBoxImpl(SBoxImpl)
  ) u_csrng_block_encrypt (
    .clk_i   (clk_i),
    .rst_ni  (rst_ni),
    .enable_i(cs_enable_fo[48]),

    .req_vld_i (block_encrypt_req_vld),
    .req_rdy_o (block_encrypt_req_rdy),
    .req_data_i(block_encrypt_req_data),

    .rsp_vld_o (block_encrypt_rsp_vld),
    .rsp_rdy_i (block_encrypt_rsp_rdy),
    .rsp_data_o(block_encrypt_rsp_data),

    .cipher_sm_err_o(block_encrypt_sm_err)
  );

  //-------------------------------------
  // life cycle logic
  //-------------------------------------
  // The chip level life cycle control
  // provide control logic to determine
  // how certain debug features are controlled.

  lc_ctrl_pkg::lc_tx_t [LcHwDebugCopies-1:0] lc_hw_debug_en_out;

  prim_lc_sync #(
    .NumCopies(LcHwDebugCopies)
  ) u_prim_lc_sync (
    .clk_i,
    .rst_ni,
    .lc_en_i(lc_hw_debug_en_i),
    .lc_en_o({lc_hw_debug_en_out})
  );

  for (genvar i = 0; i < LcHwDebugCopies; i = i+1) begin : gen_lc_dbg_copies
    assign lc_hw_debug_on_fo[i] = lc_ctrl_pkg::lc_tx_test_true_strict(lc_hw_debug_en_out[i]);
  end : gen_lc_dbg_copies

  //--------------------------------------------
  // observe state machine
  //--------------------------------------------

  assign hw2reg.main_sm_state.de = 1'b1;
  assign hw2reg.main_sm_state.d  = cs_main_sm_state;

  //--------------------------------------------
  // report csrng request summary
  //--------------------------------------------
  // Misc status

  assign hw2reg.hw_exc_sts.de = cs_enable_fo[50] && (|hw_exception_sts);
  assign hw2reg.hw_exc_sts.d  = reg2hw.hw_exc_sts.q | MaxNumInstances'(hw_exception_sts);

  // unused signals
  logic               unused_err_code_test_bit;
  logic               unused_enable_fo;
  logic               unused_reg2hw_genbits;
  logic               unused_reseed_interval;
  logic [SeedLen-1:0] unused_gen_rsp_pdata;
  logic               unused_state_db_inst_state;
  logic               unused_state_db_gen_flag;

  assign unused_err_code_test_bit = err_code_test_bit[27] || (|err_code_test_bit[24:23]) ||
                                    (|err_code_test_bit[19:2]);
  assign unused_enable_fo = |cs_enable_fo[18:9] || (|cs_enable_fo[35:33]) ||
                            cs_enable_fo[40];
  assign unused_reg2hw_genbits = (|reg2hw.genbits.q);
  assign unused_reseed_interval = reg2hw.reseed_interval.qe;
  assign unused_gen_rsp_pdata = ctr_drbg_cmd_ack_data.pdata;
  assign unused_state_db_inst_state = state_db_rd_data.inst_state;
  assign unused_state_db_gen_flag = state_db_rd_data.gen_flag;

  //--------------------------------------------
  // Assertions
  //--------------------------------------------
`ifdef INC_ASSERT
  logic state_db_zeroize;
  assign state_db_zeroize = state_db_wr_vld && (ctr_drbg_cmd_ack_data.cmd == UNI);
  `ASSERT(CsrngUniZeroizeFips_A, state_db_zeroize -> (ctr_drbg_cmd_ack_data.fips      == '0))
  `ASSERT(CsrngUniZeroizeKey_A,  state_db_zeroize -> (ctr_drbg_cmd_ack_data.key_v.key == '0))
  `ASSERT(CsrngUniZeroizeV_A,    state_db_zeroize -> (ctr_drbg_cmd_ack_data.key_v.v   == '0))
  `ASSERT(CsrngUniZeroizeRc_A,   state_db_zeroize -> (ctr_drbg_cmd_ack_data.rs_ctr    == '0))
  `ASSERT(CsrngUniZeroizeSts_A,  state_db_zeroize -> (ctr_drbg_cmd_ack_sts == CMD_STS_SUCCESS))
`endif

endmodule // csrng_core
