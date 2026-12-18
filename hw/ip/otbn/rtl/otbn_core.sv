// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

`include "prim_assert.sv"

/**
 * OpenTitan Big Number Accelerator (OTBN) Core
 *
 * This module is the top-level of the OTBN processing core.
 */
// Below countermeasure (no data dependent control flow in OTBN ISA) is inherent to the design and
// has no directly associated RTL
// SEC_CM: CTRL_FLOW.SCA
module otbn_core
  import otbn_pkg::*;
#(
  // Register file implementation selection, see otbn_pkg.sv.
  parameter regfile_e RegFile = RegFileFF,

  // Size of the instruction memory, in bytes
  parameter int ImemSizeByte = 4096,
  // Size of the data memory, in bytes
  parameter int DmemSizeByte = 4096,

  // Default seed for URND PRNG
  parameter urnd_prng_seed_t RndCnstUrndPrngSeed = RndCnstUrndPrngSeedDefault,
  // Compile-time permutation applied to the primary URND output in otbn_rnd
  parameter urnd_perm_t RndCnstUrndPerm = RndCnstUrndPermDefault,

  parameter bit SecSkipUrndReseedAtStart = 1'b0,
  // Masking accelerator interface will not randomize operand start indexes.
  parameter bit SecFixMaiOpSeq = 1'b0,
  // MAC bignum instruction will not randomize operand start indexes.
  parameter bit SecFixMacOpSeq = 1'b0,

  // Masking accelerator is not present. Useful for resource-bound targets only.
  parameter bit FeatStubMai = 1'b0,

  // Compile-time permutation for URND permutation in BN MAC
  parameter bn_mac_urnd_perm_t RndCnstBnMacUrndPerm = RndCnstBnMacUrndPermDefault,

  // Compile-time permutation for URND permutation in MAI
  parameter mai_urnd_perm_t RndCnstMaiUrndPerm = RndCnstMaiUrndPermDefault,

  localparam int ImemAddrWidth = prim_util_pkg::vbits(ImemSizeByte),
  localparam int DmemAddrWidth = prim_util_pkg::vbits(DmemSizeByte)
) (
  input logic clk_i,
  input logic rst_ni,

  input  logic start_i,               // start the operation
  output logic secure_wipe_running_o, // the core is securely wiping its internal state
  output logic secure_wipe_done_o,    // pulse in the last cycle of a secure wipe

  output core_err_bits_t err_bits_o,  // valid when secure_wipe_done_o is asserted
  output logic           recoverable_err_o,
  output logic           fatal_err_o, // the core has seen a fatal error and is locking

  // Instruction memory (IMEM)
  output logic                     imem_req_o,
  output logic [ImemAddrWidth-1:0] imem_addr_o,
  input  logic [38:0]              imem_rdata_i,
  input  logic                     imem_rvalid_i,

  // Data memory (DMEM)
  output logic                        dmem_req_o,
  output logic                        dmem_write_o,
  output logic [DmemAddrWidth-1:0]    dmem_addr_o,
  output logic [ExtWLEN-1:0]          dmem_wdata_o,
  output logic [ExtWLEN-1:0]          dmem_wmask_o,
  output logic [BaseWordsPerWLEN-1:0] dmem_rmask_o,
  input  logic [ExtWLEN-1:0]          dmem_rdata_i,
  input  logic                        dmem_rvalid_i,
  input  logic                        dmem_rerror_i,

  // Entropy distribution network (EDN) connections
  // One for RND, the other for URND
  output logic                    edn_rnd_req_o,
  input  logic                    edn_rnd_ack_i,
  input  logic [EdnDataWidth-1:0] edn_rnd_data_i,
  input  logic                    edn_rnd_fips_i,
  input  logic                    edn_rnd_err_i,

  output edn_pkg::edn_req_t       edn_urnd_o,
  input  edn_pkg::edn_rsp_t       edn_urnd_i,

  // Wait for Interrupt
  input  logic wfi_enabled_i,
  output logic wfi_pending_o,
  input  logic wfi_resume_i,

  // URND control enable from CTRL register
  input  logic urnd_ctrl_enabled_i,

  output logic [31:0] insn_cnt_o,
  input  logic        insn_cnt_clear_i,

  input  logic         req_sec_wipe_urnd_keys_i, // Request URND bits for temporary scramble keys.
                                                 // Keys below are valid cycle after request.
  output logic [127:0] dmem_sec_wipe_urnd_key_o, // URND bits to give temporary dmem scramble key
  output logic [127:0] imem_sec_wipe_urnd_key_o, // URND bits to give temporary imem scramble key

  // Indicates an incoming escalation from some fatal error at the level above. The core needs to
  // halt and then enter a locked state.
  input prim_mubi_pkg::mubi4_t escalate_en_i,

  // Lock command from the operation control.
  // The core halts and enters a locked state. Unless it is idle, it first does a single round of
  // secure wipe.
  input  prim_mubi_pkg::mubi4_t lock_i,

  // Indicates an incoming RMA request. The core needs to halt, trigger a secure wipe immediately
  // (unless it is idle) and then enter a locked state.
  input  prim_mubi_pkg::mubi4_t rma_req_i,
  output prim_mubi_pkg::mubi4_t rma_ack_o,

  // When set software errors become fatal errors.
  input logic software_errs_fatal_i,

  input logic [1:0]                       sideload_key_shares_valid_i,
  input logic [1:0][SideloadKeyWidth-1:0] sideload_key_shares_i,

  // KMAC application interface
  output kmac_pkg::app_req_t kmac_app_req_o,
  input  kmac_pkg::app_rsp_t kmac_app_rsp_i,

  // Keymgr application interface
  input  kmac_pkg::app_req_t keymgr_app_i,
  output kmac_pkg::app_rsp_t keymgr_app_o
);
  import prim_mubi_pkg::*;

  // Fetch request (the next instruction)
  logic [ImemAddrWidth-1:0] insn_fetch_req_addr;
  logic                     insn_fetch_req_valid;
  logic                     insn_fetch_req_valid_raw;

  // Fetch response (the current instruction before it is decoded)
  logic                     insn_fetch_resp_valid;
  logic [ImemAddrWidth-1:0] insn_fetch_resp_addr;
  logic [31:0]              insn_fetch_resp_data;
  logic                     insn_fetch_resp_clear;
  logic                     insn_fetch_err;
  logic                     insn_addr_err_d, insn_addr_err;

  rf_bignum_predec_t        rf_bignum_predec;
  alu_bignum_predec_t       alu_bignum_predec;
  ctrl_flow_predec_t        ctrl_flow_predec;
  logic [ImemAddrWidth-1:0] ctrl_flow_target_predec;
  ispr_bignum_predec_t      ispr_bignum_predec;
  mac_bignum_predec_t       mac_bignum_predec;
  logic                     lsu_addr_en_predec;

  logic [NWdr-1:0] rf_bignum_rd_a_indirect_onehot;
  logic [NWdr-1:0] rf_bignum_rd_b_indirect_onehot;
  logic [NWdr-1:0] rf_bignum_wr_indirect_onehot;
  logic            rf_bignum_indirect_en;

  // The currently executed instruction.
  logic                     insn_valid;
  logic                     insn_illegal;
  logic [ImemAddrWidth-1:0] insn_addr;
  insn_dec_base_t           insn_dec_base;
  insn_dec_bignum_t         insn_dec_bignum;
  insn_dec_shared_t         insn_dec_shared;

  logic [4:0]               rf_base_wr_addr;
  logic [4:0]               rf_base_wr_addr_ctrl;
  logic                     rf_base_wr_en;
  logic                     rf_base_wr_en_ctrl;
  logic                     rf_base_wr_commit;
  logic                     rf_base_wr_commit_ctrl;
  logic [31:0]              rf_base_wr_data_no_intg;
  logic [31:0]              rf_base_wr_data_no_intg_ctrl;
  logic [BaseIntgWidth-1:0] rf_base_wr_data_intg;
  logic                     rf_base_wr_data_intg_sel, rf_base_wr_data_intg_sel_ctrl;
  logic                     rf_base_wr_sec_wipe_err;
  logic [4:0]               rf_base_rd_addr_a;
  logic                     rf_base_rd_en_a;
  logic [BaseIntgWidth-1:0] rf_base_rd_data_a_intg;
  logic [4:0]               rf_base_rd_addr_b;
  logic                     rf_base_rd_en_b;
  logic [BaseIntgWidth-1:0] rf_base_rd_data_b_intg;
  logic                     rf_base_rd_commit;
  logic                     rf_base_call_stack_sw_err;
  logic                     rf_base_call_stack_hw_err;
  logic                     rf_base_intg_err_d, rf_base_intg_err;
  logic                     rf_base_spurious_we_err;
  logic                     rf_base_sec_wipe_err;

  alu_base_operation_t  alu_base_operation;
  alu_base_comparison_t alu_base_comparison;
  logic [31:0]          alu_base_operation_result;
  logic                 alu_base_comparison_result;

  logic                     lsu_load_req;
  logic                     lsu_store_req;
  insn_subset_e             lsu_req_subset;
  logic [DmemAddrWidth-1:0] lsu_addr;

  logic [BaseIntgWidth-1:0] lsu_base_wdata;
  logic [ExtWLEN-1:0]       lsu_bignum_wdata;

  logic [BaseIntgWidth-1:0] lsu_base_rdata;
  logic [ExtWLEN-1:0]       lsu_bignum_rdata;
  logic                     lsu_rdata_err_d, lsu_rdata_err_raw, lsu_rdata_err;

  logic [WdrAw-1:0]   rf_bignum_wr_addr;
  logic [WdrAw-1:0]   rf_bignum_wr_addr_ctrl;
  logic [1:0]         rf_bignum_wr_en;
  logic [1:0]         rf_bignum_wr_en_ctrl;
  logic               rf_bignum_wr_commit;
  logic               rf_bignum_wr_commit_ctrl;
  logic [WLEN-1:0]    rf_bignum_wr_data_no_intg;
  logic [WLEN-1:0]    rf_bignum_wr_data_no_intg_ctrl;
  logic [ExtWLEN-1:0] rf_bignum_wr_data_intg;
  logic               rf_bignum_wr_data_intg_sel, rf_bignum_wr_data_intg_sel_ctrl;
  logic               rf_bignum_wr_sec_wipe_err;
  logic [WdrAw-1:0]   rf_bignum_rd_addr_a;
  logic               rf_bignum_rd_en_a;
  logic [ExtWLEN-1:0] rf_bignum_rd_data_a_intg;
  logic [WdrAw-1:0]   rf_bignum_rd_addr_b;
  logic               rf_bignum_rd_en_b;
  logic [ExtWLEN-1:0] rf_bignum_rd_data_b_intg;
  logic               rf_bignum_intg_err;
  logic               rf_bignum_spurious_we_err;

  alu_bignum_operation_t alu_bignum_operation;
  logic                  alu_bignum_operation_valid;
  logic                  alu_bignum_operation_commit;
  logic [WLEN-1:0]       alu_bignum_operation_result;
  logic                  alu_bignum_selection_flag;
  logic                  alu_bignum_reg_intg_violation_err;
  logic                  alu_bignum_sec_wipe_err;

  mac_bignum_operation_t mac_bignum_operation;
  logic [WLEN-1:0]       mac_bignum_operation_result;
  logic                  mac_bignum_operation_valid;
  flags_t                mac_bignum_operation_flags;
  flags_t                mac_bignum_operation_flags_en;
  logic                  mac_bignum_en;
  logic                  mac_bignum_commit;
  logic                  mac_bignum_reg_intg_violation_err;
  logic                  mac_bignum_sec_wipe_err;
  logic [1:0]            mac_bignum_shuffle_offset;

  ispr_e                       ispr_addr;
  logic [BaseIntgWidth-1:0]    ispr_base_wdata_intg;
  logic [BaseWordsPerWLEN-1:0] ispr_base_wr_en;
  logic [ExtWLEN-1:0]          ispr_bignum_wdata_intg;
  logic                        ispr_bignum_wr_en;
  logic [NFlagGroups-1:0]      ispr_flags_wr;
  logic                        ispr_wr_commit;
  logic [ExtWLEN-1:0]          ispr_rdata_intg;
  logic                        ispr_rd_en;
  logic [ExtWLEN-1:0]          ispr_acc_intg;
  logic [ExtWLEN-1:0]          ispr_acc_wr_data_intg;
  logic                        ispr_acc_wr_en;
  logic [ExtWLEN-1:0]          ispr_mod_intg;
  logic                        ispr_init;

  logic               ispr_mai_ctrl_wr;
  logic [31:0]        ispr_mai_ctrl_wdata;
  logic [31:0]        ispr_mai_ctrl_rdata;
  logic [31:0]        ispr_mai_status_rdata;
  logic               ispr_mai_in0_s0_wr;
  logic [ExtWLEN-1:0] ispr_mai_in0_s0_wdata;
  logic               ispr_mai_in0_s1_wr;
  logic [ExtWLEN-1:0] ispr_mai_in0_s1_wdata;
  logic               ispr_mai_in1_s0_wr;
  logic [ExtWLEN-1:0] ispr_mai_in1_s0_wdata;
  logic               ispr_mai_in1_s1_wr;
  logic [ExtWLEN-1:0] ispr_mai_in1_s1_wdata;
  logic               ispr_mai_res_s0_wr;
  logic [ExtWLEN-1:0] ispr_mai_res_s0_wdata;
  logic               ispr_mai_res_s1_wr;
  logic [ExtWLEN-1:0] ispr_mai_res_s1_wdata;
  logic [ExtWLEN-1:0] ispr_mai_in0_s0_rdata;
  logic [ExtWLEN-1:0] ispr_mai_in0_s1_rdata;
  logic [ExtWLEN-1:0] ispr_mai_in1_s0_rdata;
  logic [ExtWLEN-1:0] ispr_mai_in1_s1_rdata;
  logic [ExtWLEN-1:0] ispr_mai_res_s0_rdata;
  logic [ExtWLEN-1:0] ispr_mai_res_s1_rdata;

  logic               ispr_kmac_status_wr;
  logic [31:0]        ispr_kmac_status_wdata;
  logic [31:0]        ispr_kmac_status_rdata;
  logic               ispr_kmac_ctrl_wr;
  logic [31:0]        ispr_kmac_ctrl_wdata;
  logic               ispr_kmac_cfg_wr;
  logic [31:0]        ispr_kmac_cfg_wdata;
  logic [31:0]        ispr_kmac_cfg_rdata;
  logic               ispr_kmac_strb_wr;
  logic [31:0]        ispr_kmac_strb_wdata;
  logic [31:0]        ispr_kmac_strb_rdata;
  logic               ispr_kmac_data_s0_wr;
  logic [ExtWLEN-1:0] ispr_kmac_data_s0_wdata;
  logic               ispr_kmac_data_s1_wr;
  logic [ExtWLEN-1:0] ispr_kmac_data_s1_wdata;
  logic [ExtWLEN-1:0] ispr_kmac_data_s0_rdata;
  logic               ispr_kmac_data_s0_rd;
  logic [ExtWLEN-1:0] ispr_kmac_data_s1_rdata;
  logic               ispr_kmac_data_s1_rd;

  logic               ispr_keymgr_ctrl_wr;
  logic [31:0]        ispr_keymgr_ctrl_wdata;
  logic [31:0]        ispr_keymgr_status_rdata;
  logic               ispr_keymgr_msg_s0_l_wr;
  logic [ExtWLEN-1:0] ispr_keymgr_msg_s0_l_wdata;
  logic               ispr_keymgr_msg_s0_h_wr;
  logic [ExtWLEN-1:0] ispr_keymgr_msg_s0_h_wdata;
  logic               ispr_keymgr_msg_s1_l_wr;
  logic [ExtWLEN-1:0] ispr_keymgr_msg_s1_l_wdata;
  logic               ispr_keymgr_msg_s1_h_wr;
  logic [ExtWLEN-1:0] ispr_keymgr_msg_s1_h_wdata;
  logic               ispr_keymgr_msg_s0_l_rd;
  logic [ExtWLEN-1:0] ispr_keymgr_msg_s0_l_rdata;
  logic [ExtWLEN-1:0] ispr_keymgr_msg_s0_h_rdata;
  logic [ExtWLEN-1:0] ispr_keymgr_msg_s1_l_rdata;
  logic [ExtWLEN-1:0] ispr_keymgr_msg_s1_h_rdata;

  logic                            ispr_urnd_ctrl_wr;
  logic [31:0]                     ispr_urnd_ctrl_wdata;
  logic [31:0]                     ispr_urnd_status_rdata;
  logic                            ispr_urnd_state_wr;
  logic [UrndPartialSeedWidth-1:0] ispr_urnd_state_wdata;
  logic [WLEN-1:0]                 ispr_urnd_state_rdata;

  logic            rnd_req;
  logic            rnd_prefetch_req;
  logic            rnd_valid;
  logic [WLEN-1:0] rnd_data;
  logic            rnd_rep_err;
  logic            rnd_fips_err;

  logic               urnd_reseed_req;
  logic               urnd_reseed_ack;
  logic               urnd_advance;
  logic               urnd_must_advance;
  logic               urnd_advance_start_stop_control;
  logic               urnd_must_advance_start_stop_control;
  logic               urnd_will_be_consumed;
  logic [UrndLen-1:0] urnd_data;
  logic               urnd_all_zero_d, urnd_all_zero;

  logic        controller_start;

  logic        state_reset;
  logic        insn_cnt_clear_int;
  logic [31:0] insn_cnt;

  logic secure_wipe_req, secure_wipe_ack;

  logic sec_wipe_wdr_d, sec_wipe_wdr_q;
  logic sec_wipe_wdr_urnd_d, sec_wipe_wdr_urnd_q;
  logic sec_wipe_base;
  logic sec_wipe_base_urnd;
  logic [4:0] sec_wipe_addr, sec_wipe_wdr_addr_q;

  logic sec_wipe_mac_urnd;
  logic sec_wipe_mod_urnd;
  logic sec_wipe_zero;
  logic sec_wipe_err;

  logic sec_wipe_mai_in0_s0_urnd;
  logic sec_wipe_mai_in0_s1_urnd;
  logic sec_wipe_mai_in1_s0_urnd;
  logic sec_wipe_mai_in1_s1_urnd;
  logic sec_wipe_mai_res_s0_urnd;
  logic sec_wipe_mai_res_s1_urnd;

  logic sec_wipe_kmac_data_s0_urnd;
  logic sec_wipe_kmac_data_s1_urnd;

  logic sec_wipe_keymgr_msg_s0_l_urnd;
  logic sec_wipe_keymgr_msg_s0_h_urnd;
  logic sec_wipe_keymgr_msg_s1_l_urnd;
  logic sec_wipe_keymgr_msg_s1_h_urnd;

  logic zero_flags;

  logic                     prefetch_en;
  logic                     prefetch_loop_active;
  logic [31:0]              prefetch_loop_iterations;
  logic [ImemAddrWidth:0]   prefetch_loop_end_addr;
  logic [ImemAddrWidth-1:0] prefetch_loop_jump_addr;

  mubi4_t               controller_fatal_escalate_en, controller_recov_escalate_en;
  mubi4_t               start_stop_escalate_en;
  controller_err_bits_t controller_err_bits;
  logic                 prefetch_ignore_errs;

  core_err_bits_t err_bits_q, err_bits_d;
  logic           mubi_err;

  logic start_stop_fatal_error;
  logic rf_bignum_predec_error, alu_bignum_predec_error, ispr_predec_error, mac_bignum_predec_error;
  logic controller_predec_error;
  logic rd_predec_error, predec_error_d, predec_error;
  logic mac_bignum_state_error_d, mac_bignum_state_error;

  logic mai_will_use_urnd;
  logic mai_software_error;
  logic mai_reg_intg_violation_err;
  logic mai_state_err, mai_state_err_d;

  logic kmac_sec_wipe_err;
  logic kmac_reg_intg_violation_err;
  logic kmac_state_err_d, kmac_state_err;

  logic keymgr_sec_wipe_err;
  logic keymgr_reg_intg_violation_err;
  logic keymgr_state_err_d, keymgr_state_err;

  logic req_sec_wipe_urnd_keys_q;

  // Start stop control start OTBN execution when requested and deals with any pre start or post
  // stop actions.
  otbn_start_stop_control #(
    .SecSkipUrndReseedAtStart(SecSkipUrndReseedAtStart)
  ) u_otbn_start_stop_control (
    .clk_i,
    .rst_ni,

    .start_i,
    .escalate_en_i(start_stop_escalate_en),
    .rma_req_i,
    .rma_ack_o,

    .controller_start_o(controller_start),

    .urnd_reseed_req_o  (urnd_reseed_req),
    .urnd_reseed_ack_i  (urnd_reseed_ack),
    .urnd_advance_o     (urnd_advance_start_stop_control),
    .urnd_must_advance_o(urnd_must_advance_start_stop_control),

    .secure_wipe_req_i (secure_wipe_req),
    .secure_wipe_ack_o (secure_wipe_ack),
    .secure_wipe_running_o,

    .sec_wipe_wdr_o      (sec_wipe_wdr_d),
    .sec_wipe_wdr_urnd_o (sec_wipe_wdr_urnd_d),
    .sec_wipe_base_o     (sec_wipe_base),
    .sec_wipe_base_urnd_o(sec_wipe_base_urnd),
    .sec_wipe_addr_o     (sec_wipe_addr),

    .sec_wipe_mac_urnd_o(sec_wipe_mac_urnd),
    .sec_wipe_mod_urnd_o(sec_wipe_mod_urnd),
    .sec_wipe_zero_o    (sec_wipe_zero),

    .sec_wipe_mai_in0_s0_urnd_o(sec_wipe_mai_in0_s0_urnd),
    .sec_wipe_mai_in0_s1_urnd_o(sec_wipe_mai_in0_s1_urnd),
    .sec_wipe_mai_in1_s0_urnd_o(sec_wipe_mai_in1_s0_urnd),
    .sec_wipe_mai_in1_s1_urnd_o(sec_wipe_mai_in1_s1_urnd),
    .sec_wipe_mai_res_s0_urnd_o(sec_wipe_mai_res_s0_urnd),
    .sec_wipe_mai_res_s1_urnd_o(sec_wipe_mai_res_s1_urnd),

    .sec_wipe_kmac_data_s0_urnd_o(sec_wipe_kmac_data_s0_urnd),
    .sec_wipe_kmac_data_s1_urnd_o(sec_wipe_kmac_data_s1_urnd),

    .sec_wipe_keymgr_msg_s0_l_urnd_o(sec_wipe_keymgr_msg_s0_l_urnd),
    .sec_wipe_keymgr_msg_s0_h_urnd_o(sec_wipe_keymgr_msg_s0_h_urnd),
    .sec_wipe_keymgr_msg_s1_l_urnd_o(sec_wipe_keymgr_msg_s1_l_urnd),
    .sec_wipe_keymgr_msg_s1_h_urnd_o(sec_wipe_keymgr_msg_s1_h_urnd),

    .ispr_init_o         (ispr_init),
    .state_reset_o       (state_reset),
    .insn_cnt_clear_int_o(insn_cnt_clear_int),
    .fatal_error_o       (start_stop_fatal_error)
  );

  assign secure_wipe_done_o = secure_wipe_ack;

  // Depending on its usage, the instruction address (program counter) is qualified by two valid
  // signals: insn_fetch_resp_valid (together with the undecoded instruction data), and insn_valid
  // for valid decoded (i.e. legal) instructions. Duplicate the signal in the source code for
  // consistent grouping of signals with their valid signal.
  assign insn_addr = insn_fetch_resp_addr;

  // For secure wipe and ISPR initialization, flags need to be cleared to 0. This is achieved
  // through the blanking mechanism controlled by the instruction fetch/predecoder stage.
  assign zero_flags = sec_wipe_zero | ispr_init;

  // Instruction fetch unit
  otbn_instruction_fetch #(
    .ImemSizeByte(ImemSizeByte),
    .SecFixMacOpSeq(SecFixMacOpSeq)
  ) u_otbn_instruction_fetch (
    .clk_i,
    .rst_ni,

    // Instruction memory interface
    .imem_req_o,
    .imem_addr_o,
    .imem_rdata_i,
    .imem_rvalid_i,

    // Instruction to fetch
    .insn_fetch_req_addr_i     (insn_fetch_req_addr),
    .insn_fetch_req_valid_i    (insn_fetch_req_valid),
    .insn_fetch_req_valid_raw_i(insn_fetch_req_valid_raw),

    // Fetched instruction
    .insn_fetch_resp_addr_o (insn_fetch_resp_addr),
    .insn_fetch_resp_valid_o(insn_fetch_resp_valid),
    .insn_fetch_resp_data_o (insn_fetch_resp_data),
    .insn_fetch_resp_clear_i(insn_fetch_resp_clear),
    .insn_fetch_err_o       (insn_fetch_err),
    .insn_addr_err_o        (insn_addr_err_d),

    .rf_bignum_predec_o        (rf_bignum_predec),
    .alu_bignum_predec_o       (alu_bignum_predec),
    .ctrl_flow_predec_o        (ctrl_flow_predec),
    .ctrl_flow_target_predec_o (ctrl_flow_target_predec),
    .ispr_bignum_predec_o      (ispr_bignum_predec),
    .mac_bignum_predec_o       (mac_bignum_predec),
    .lsu_addr_en_predec_o      (lsu_addr_en_predec),

    .urnd_will_be_consumed_o(urnd_will_be_consumed),

    .rf_bignum_rd_a_indirect_onehot_i(rf_bignum_rd_a_indirect_onehot),
    .rf_bignum_rd_b_indirect_onehot_i(rf_bignum_rd_b_indirect_onehot),
    .rf_bignum_wr_indirect_onehot_i  (rf_bignum_wr_indirect_onehot),
    .rf_bignum_indirect_en_i         (rf_bignum_indirect_en),

    .prefetch_en_i             (prefetch_en),
    .prefetch_loop_active_i    (prefetch_loop_active),
    .prefetch_loop_iterations_i(prefetch_loop_iterations),
    .prefetch_loop_end_addr_i  (prefetch_loop_end_addr),
    .prefetch_loop_jump_addr_i (prefetch_loop_jump_addr),
    .prefetch_ignore_errs_i    (prefetch_ignore_errs),

    .sec_wipe_wdr_en_i  (sec_wipe_wdr_d),
    .sec_wipe_wdr_addr_i(sec_wipe_addr),
    .sec_wipe_mac_urnd_i(sec_wipe_mac_urnd),

    .zero_flags_i(zero_flags),

    .mac_bignum_shuffle_offset_i(mac_bignum_shuffle_offset)
  );

  // Instruction decoder
  otbn_decoder u_otbn_decoder (
    // The decoder is combinatorial; clk and rst are only used for assertions.
    .clk_i,
    .rst_ni,

    // Instruction to decode
    .insn_fetch_resp_data_i (insn_fetch_resp_data),
    .insn_fetch_resp_valid_i(insn_fetch_resp_valid),

    .wfi_enabled_i,

    // Decoded instruction
    .insn_valid_o     (insn_valid),
    .insn_illegal_o   (insn_illegal),
    .insn_dec_base_o  (insn_dec_base),
    .insn_dec_bignum_o(insn_dec_bignum),
    .insn_dec_shared_o(insn_dec_shared)
  );

  // SEC_CM: CTRL.REDUN
  // ALU and MAC predecode is only relevant when there is a valid instruction, as without one it is
  // guaranteed there are no register reads (hence no sensitive data bits being fed into the blanked
  // data paths). RF and ISPR predecode must always be checked to ensure read and write data paths
  // are always correctly blanked.
  assign rd_predec_error = |{rf_bignum_predec.rf_ren_a,
                             rf_bignum_predec.rf_ren_b,
                             ispr_bignum_predec.ispr_rd_en} & ~insn_valid;

  assign predec_error_d =
    ((alu_bignum_predec_error | mac_bignum_predec_error | controller_predec_error) & insn_valid) |
     rf_bignum_predec_error                                                                      |
     ispr_predec_error                                                                           |
     rd_predec_error;

  assign sec_wipe_err = |{rf_base_wr_sec_wipe_err,
                          rf_base_sec_wipe_err,
                          rf_bignum_wr_sec_wipe_err,
                          alu_bignum_sec_wipe_err,
                          mac_bignum_sec_wipe_err,
                          kmac_sec_wipe_err,
                          keymgr_sec_wipe_err};

  // Controller: coordinate between functional units, prepare their inputs (e.g. by muxing between
  // operand sources), and post-process their outputs as needed.
  otbn_controller #(
    .ImemSizeByte(ImemSizeByte),
    .DmemSizeByte(DmemSizeByte)
  ) u_otbn_controller (
    .clk_i,
    .rst_ni,

    .start_i         (controller_start),
    .err_bit_clear_i (start_i),

    .fatal_escalate_en_i(controller_fatal_escalate_en),
    .recov_escalate_en_i(controller_recov_escalate_en),
    .rma_req_i,
    .err_bits_o         (controller_err_bits),
    .recoverable_err_o,
    .fatal_err_o,

    // Next instruction selection (to instruction fetch)
    .insn_fetch_req_addr_o     (insn_fetch_req_addr),
    .insn_fetch_req_valid_o    (insn_fetch_req_valid),
    .insn_fetch_req_valid_raw_o(insn_fetch_req_valid_raw),
    .insn_fetch_resp_clear_o   (insn_fetch_resp_clear),

    // The current instruction
    .insn_valid_i  (insn_valid),
    .insn_illegal_i(insn_illegal),
    .insn_addr_i   (insn_addr),

    // Decoded instruction from decoder
    .insn_dec_base_i  (insn_dec_base),
    .insn_dec_bignum_i(insn_dec_bignum),
    .insn_dec_shared_i(insn_dec_shared),

    // To/from base register file
    .rf_base_wr_addr_o          (rf_base_wr_addr_ctrl),
    .rf_base_wr_en_o            (rf_base_wr_en_ctrl),
    .rf_base_wr_commit_o        (rf_base_wr_commit_ctrl),
    .rf_base_wr_data_no_intg_o  (rf_base_wr_data_no_intg_ctrl),
    .rf_base_wr_data_intg_o     (rf_base_wr_data_intg),
    .rf_base_wr_data_intg_sel_o (rf_base_wr_data_intg_sel_ctrl),
    .rf_base_rd_addr_a_o        (rf_base_rd_addr_a),
    .rf_base_rd_en_a_o          (rf_base_rd_en_a),
    .rf_base_rd_data_a_intg_i   (rf_base_rd_data_a_intg),
    .rf_base_rd_addr_b_o        (rf_base_rd_addr_b),
    .rf_base_rd_en_b_o          (rf_base_rd_en_b),
    .rf_base_rd_data_b_intg_i   (rf_base_rd_data_b_intg),
    .rf_base_rd_commit_o        (rf_base_rd_commit),
    .rf_base_call_stack_sw_err_i(rf_base_call_stack_sw_err),
    .rf_base_call_stack_hw_err_i(rf_base_call_stack_hw_err),

    // To/from bignum register file
    .rf_bignum_wr_addr_o         (rf_bignum_wr_addr_ctrl),
    .rf_bignum_wr_en_o           (rf_bignum_wr_en_ctrl),
    .rf_bignum_wr_commit_o       (rf_bignum_wr_commit_ctrl),
    .rf_bignum_wr_data_no_intg_o (rf_bignum_wr_data_no_intg_ctrl),
    .rf_bignum_wr_data_intg_o    (rf_bignum_wr_data_intg),
    .rf_bignum_wr_data_intg_sel_o(rf_bignum_wr_data_intg_sel_ctrl),
    .rf_bignum_rd_addr_a_o       (rf_bignum_rd_addr_a),
    .rf_bignum_rd_en_a_o         (rf_bignum_rd_en_a),
    .rf_bignum_rd_data_a_intg_i  (rf_bignum_rd_data_a_intg),
    .rf_bignum_rd_addr_b_o       (rf_bignum_rd_addr_b),
    .rf_bignum_rd_en_b_o         (rf_bignum_rd_en_b),
    .rf_bignum_rd_data_b_intg_i  (rf_bignum_rd_data_b_intg),
    .rf_bignum_intg_err_i        (rf_bignum_intg_err),
    .rf_bignum_spurious_we_err_i (rf_bignum_spurious_we_err),

    .rf_bignum_rd_a_indirect_onehot_o(rf_bignum_rd_a_indirect_onehot),
    .rf_bignum_rd_b_indirect_onehot_o(rf_bignum_rd_b_indirect_onehot),
    .rf_bignum_wr_indirect_onehot_o  (rf_bignum_wr_indirect_onehot),
    .rf_bignum_indirect_en_o         (rf_bignum_indirect_en),

    // To/from base ALU
    .alu_base_operation_o        (alu_base_operation),
    .alu_base_comparison_o       (alu_base_comparison),
    .alu_base_operation_result_i (alu_base_operation_result),
    .alu_base_comparison_result_i(alu_base_comparison_result),

    // To/from bignum ALU
    .alu_bignum_operation_o       (alu_bignum_operation),
    .alu_bignum_operation_valid_o (alu_bignum_operation_valid),
    .alu_bignum_operation_commit_o(alu_bignum_operation_commit),
    .alu_bignum_operation_result_i(alu_bignum_operation_result),
    .alu_bignum_selection_flag_i  (alu_bignum_selection_flag),

    // To/from bignum MAC
    .mac_bignum_operation_o       (mac_bignum_operation),
    .mac_bignum_operation_result_i(mac_bignum_operation_result),
    .mac_bignum_operation_valid_i (mac_bignum_operation_valid),
    .mac_bignum_en_o              (mac_bignum_en),
    .mac_bignum_commit_o          (mac_bignum_commit),

    // To/from LSU (base and bignum)
    .lsu_load_req_o          (lsu_load_req),
    .lsu_store_req_o         (lsu_store_req),
    .lsu_req_subset_o        (lsu_req_subset),
    .lsu_addr_o              (lsu_addr),
    .lsu_addr_en_predec_i    (lsu_addr_en_predec),

    .lsu_base_wdata_o  (lsu_base_wdata),
    .lsu_bignum_wdata_o(lsu_bignum_wdata),

    .lsu_base_rdata_i  (lsu_base_rdata),
    .lsu_bignum_rdata_i(lsu_bignum_rdata),

    // Isprs read/write (base and bignum)
    .ispr_addr_o             (ispr_addr),
    .ispr_base_wdata_intg_o  (ispr_base_wdata_intg),
    .ispr_base_wr_en_o       (ispr_base_wr_en),
    .ispr_bignum_wdata_intg_o(ispr_bignum_wdata_intg),
    .ispr_bignum_wr_en_o     (ispr_bignum_wr_en),
    .ispr_flags_wr_o         (ispr_flags_wr),
    .ispr_wr_commit_o        (ispr_wr_commit),
    .ispr_rdata_intg_i       (ispr_rdata_intg),
    .ispr_rd_en_o            (ispr_rd_en),

    // MAI
    .mai_software_error_i(mai_software_error),

    // RND interface
    .rnd_req_o         (rnd_req),
    .rnd_prefetch_req_o(rnd_prefetch_req),
    .rnd_valid_i       (rnd_valid),

    // Wait for Interrupt
    .wfi_pending_o,
    .wfi_resume_i,

    // Secure wipe
    .secure_wipe_req_o     (secure_wipe_req),
    .secure_wipe_ack_i     (secure_wipe_ack),
    .sec_wipe_zero_i       (sec_wipe_zero),
    .secure_wipe_running_i (secure_wipe_running_o),
    .sec_wipe_err_i        (sec_wipe_err),

    .state_reset_i       (state_reset),
    .insn_cnt_o          (insn_cnt),
    .insn_cnt_clear_int_i(insn_cnt_clear_int),
    .insn_cnt_clear_ext_i(insn_cnt_clear_i),

    .software_errs_fatal_i,

    .sideload_key_shares_valid_i,

    .prefetch_en_o             (prefetch_en),
    .prefetch_loop_active_o    (prefetch_loop_active),
    .prefetch_loop_iterations_o(prefetch_loop_iterations),
    .prefetch_loop_end_addr_o  (prefetch_loop_end_addr),
    .prefetch_loop_jump_addr_o (prefetch_loop_jump_addr),
    .prefetch_ignore_errs_o    (prefetch_ignore_errs),

    .ctrl_flow_predec_i       (ctrl_flow_predec),
    .ctrl_flow_target_predec_i(ctrl_flow_target_predec),
    .predec_error_o           (controller_predec_error)
  );

  `ASSERT(InsnDataStableInStall, u_otbn_controller.state_q == OtbnStateStall |->
                                 insn_fetch_resp_data == $past(insn_fetch_resp_data))

  // Spot the fatal error bits from the controller
  logic controller_fatal_err;
  assign controller_fatal_err = |{controller_err_bits.fatal_software,
                                  controller_err_bits.bad_internal_state,
                                  controller_err_bits.reg_intg_violation};

  logic non_controller_reg_intg_violation_d, non_controller_reg_intg_violation;
  assign non_controller_reg_intg_violation_d =
      |{alu_bignum_reg_intg_violation_err, mac_bignum_reg_intg_violation_err, rf_base_intg_err_d,
        mai_reg_intg_violation_err, kmac_reg_intg_violation_err, keymgr_reg_intg_violation_err};

  ////////////////////////////////////////////////////////////////
  // Register local escalation signals for timinig optimization //
  ////////////////////////////////////////////////////////////////
  // Signals contributing to the local controller escalation signal directly factor into the
  // insn_executing signal inside the otbn_controller.sv. This then drives various commit signals
  // as well as the DMEM request signal (lsu_load_req_o). By registering these escalation signals,
  // these paths are shortened which results in better timing/area results. Signals contributing to
  // the start/stop escalation are also flopped to synchronize the escalation such that
  // transitioning into LOCKED and the start of wiping activities happen at the same time.
  //
  // Security considerations:
  // With the registering, the reaction to escalation sources is delayed by one cycle. Any faulty
  // instruction therefore still commits and updates registers or the memory. This does not affect
  // security because:
  // - While executing a program, the IMEM and DMEM are locked and cannot be read by Ibex.
  // - They become readable once the execution finishes without a fatal error. In addition, only a
  //   part of the DMEM is readable by Ibex.

  // Do not propagate lsu rdata error if there has been a error which results in a delayed
  // escalation in the previous cycle. Reason is that a faulty LSU instruction still starts but the
  // memory interface can return an undefined error signal (x). We ignore the error as it is not
  // relevant and to avoid spreading the undefined value into the error bits.
  assign lsu_rdata_err_d = (|{urnd_all_zero, predec_error, rf_base_intg_err, lsu_rdata_err,
                             non_controller_reg_intg_violation, insn_addr_err})
                             ? '0 : lsu_rdata_err_raw;

  // We drop the _q suffix for the registered signals such that DV and tracing can stay the same
  // whether the escalation is delayed or not.
  always_ff @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni) begin
      urnd_all_zero                     <= '0;
      predec_error                      <= '0;
      rf_base_intg_err                  <= '0;
      lsu_rdata_err                     <= '0;
      non_controller_reg_intg_violation <= '0;
      insn_addr_err                     <= '0;
      mac_bignum_state_error            <= '0;
      mai_state_err                     <= '0;
      kmac_state_err                    <= '0;
      keymgr_state_err                  <= '0;
    end else begin
      urnd_all_zero                     <= urnd_all_zero_d;
      predec_error                      <= predec_error_d;
      rf_base_intg_err                  <= rf_base_intg_err_d;
      lsu_rdata_err                     <= lsu_rdata_err_d;
      non_controller_reg_intg_violation <= non_controller_reg_intg_violation_d;
      insn_addr_err                     <= insn_addr_err_d;
      mac_bignum_state_error            <= mac_bignum_state_error_d;
      mai_state_err                     <= mai_state_err_d;
      kmac_state_err                    <= kmac_state_err_d;
      keymgr_state_err                  <= keymgr_state_err_d;
    end
  end

  // Generate an err_bits output by combining errors from all the blocks in otbn_core
  assign err_bits_d = '{
    fatal_software:      controller_err_bits.fatal_software,
    bad_internal_state:  |{controller_err_bits.bad_internal_state,
                           start_stop_fatal_error,
                           urnd_all_zero,
                           predec_error,
                           insn_addr_err,
                           rf_base_spurious_we_err,
                           mac_bignum_state_error,
                           mubi_err,
                           mai_state_err,
                           kmac_state_err,
                           keymgr_state_err},
    reg_intg_violation:  |{controller_err_bits.reg_intg_violation,
                           non_controller_reg_intg_violation},
    dmem_intg_violation: lsu_rdata_err,
    imem_intg_violation: insn_fetch_err,
    rnd_fips_chk_fail:   rnd_fips_err,
    rnd_rep_chk_fail:    rnd_rep_err,
    key_invalid:         controller_err_bits.key_invalid,
    loop:                controller_err_bits.loop,
    illegal_insn:        controller_err_bits.illegal_insn,
    call_stack:          controller_err_bits.call_stack,
    bad_insn_addr:       controller_err_bits.bad_insn_addr,
    bad_data_addr:       controller_err_bits.bad_data_addr,
    mai_error:           controller_err_bits.mai_error
  };

  always_ff @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni) begin
      err_bits_q <= '0;
    end else begin
      if (start_i && !fatal_err_o) begin
        err_bits_q <= '0;
      end else begin
        err_bits_q <= err_bits_q | err_bits_d;
      end
    end
  end
  assign err_bits_o = err_bits_q | err_bits_d;

  // Escalations and lock commands from above are handled the same way.
  mubi4_t escalate_or_lock;
  assign escalate_or_lock = mubi4_or_hi(escalate_en_i, lock_i);

  // Pass an "escalation" signal down to the controller by ORing in error signals from the other
  // modules in otbn_core. Note that each error signal except escalate_or_lock that appears here
  // also appears somewhere in err_bits_o above (checked in ErrBitsIfControllerEscalate_A).
  // The error rf_base_intg_err is already factored into non_controller_reg_intg_violation.
  assign controller_fatal_escalate_en =
      mubi4_or_hi(escalate_or_lock,
                  mubi4_bool_to_mubi(|{start_stop_fatal_error, urnd_all_zero, predec_error,
                                       rf_base_spurious_we_err, lsu_rdata_err,
                                       insn_fetch_err, non_controller_reg_intg_violation,
                                       insn_addr_err, mac_bignum_state_error, mai_state_err,
                                       kmac_state_err, keymgr_state_err}));

  assign controller_recov_escalate_en =
      mubi4_bool_to_mubi(|{rnd_rep_err, rnd_fips_err});

  // Similarly for the start/stop controller
  assign start_stop_escalate_en =
      mubi4_or_hi(escalate_or_lock,
                  mubi4_bool_to_mubi(|{urnd_all_zero, rf_base_intg_err, rf_base_spurious_we_err,
                                       predec_error, lsu_rdata_err, insn_fetch_err,
                                       mac_bignum_state_error, non_controller_reg_intg_violation,
                                       controller_fatal_err, insn_addr_err, mai_state_err,
                                       kmac_state_err, keymgr_state_err}));

  // Signal error if MuBi input signals take on invalid values as this means something bad is
  // happening. The explicit error detection is required as the mubi4_or_hi operations above
  // might mask invalid values depending on other input operands.
  assign mubi_err = mubi4_test_invalid(escalate_en_i) | mubi4_test_invalid(lock_i);

  assign insn_cnt_o = insn_cnt;

  // Load store unit: read and write data from data memory
  otbn_lsu #(
    .DmemSizeByte(DmemSizeByte)
  ) u_otbn_lsu (
    .clk_i,
    .rst_ni,

    // Data memory interface
    .dmem_req_o,
    .dmem_write_o,
    .dmem_addr_o,
    .dmem_wdata_o,
    .dmem_wmask_o,
    .dmem_rmask_o,
    .dmem_rdata_i,
    .dmem_rvalid_i,
    .dmem_rerror_i,

    .lsu_load_req_i  (lsu_load_req),
    .lsu_store_req_i (lsu_store_req),
    .lsu_req_subset_i(lsu_req_subset),
    .lsu_addr_i      (lsu_addr),

    .lsu_base_wdata_i  (lsu_base_wdata),
    .lsu_bignum_wdata_i(lsu_bignum_wdata),

    .lsu_base_rdata_o  (lsu_base_rdata),
    .lsu_bignum_rdata_o(lsu_bignum_rdata),
    .lsu_rdata_err_o   (lsu_rdata_err_raw)
  );

  // Base Instruction Subset =======================================================================

  otbn_rf_base #(
    .RegFile(RegFile)
  ) u_otbn_rf_base (
    .clk_i,
    .rst_ni,

    .state_reset_i         (state_reset),
    .sec_wipe_stack_reset_i(sec_wipe_zero),
    .sec_wipe_running_i    (secure_wipe_running_o),

    .wr_addr_i         (rf_base_wr_addr),
    .wr_en_i           (rf_base_wr_en),
    .wr_data_no_intg_i (rf_base_wr_data_no_intg),
    .wr_data_intg_i    (rf_base_wr_data_intg),
    .wr_data_intg_sel_i(rf_base_wr_data_intg_sel),
    .wr_commit_i       (rf_base_wr_commit),

    .rd_addr_a_i     (rf_base_rd_addr_a),
    .rd_en_a_i       (rf_base_rd_en_a),
    .rd_data_a_intg_o(rf_base_rd_data_a_intg),
    .rd_addr_b_i     (rf_base_rd_addr_b),
    .rd_en_b_i       (rf_base_rd_en_b),
    .rd_data_b_intg_o(rf_base_rd_data_b_intg),
    .rd_commit_i     (rf_base_rd_commit),

    .call_stack_sw_err_o(rf_base_call_stack_sw_err),
    .call_stack_hw_err_o(rf_base_call_stack_hw_err),
    .intg_err_o         (rf_base_intg_err_d),
    .spurious_we_err_o  (rf_base_spurious_we_err),
    .sec_wipe_err_o     (rf_base_sec_wipe_err)
  );

  assign rf_base_wr_addr         = sec_wipe_base ? sec_wipe_addr : rf_base_wr_addr_ctrl;
  assign rf_base_wr_en           = sec_wipe_base ? 1'b1          : rf_base_wr_en_ctrl;
  assign rf_base_wr_commit       = sec_wipe_base ? 1'b1          : rf_base_wr_commit_ctrl;

  // Write data to Base RF
  always_comb begin
    if (sec_wipe_base) begin
      // Wipe the Base RF with either random numbers or zeroes.
      if (sec_wipe_base_urnd) begin
        rf_base_wr_data_no_intg = urnd_data[31:0];
      end else begin
        rf_base_wr_data_no_intg = 32'b0;
      end
      rf_base_wr_data_intg_sel = 0;
    end else begin
      rf_base_wr_data_no_intg = rf_base_wr_data_no_intg_ctrl;
      rf_base_wr_data_intg_sel = rf_base_wr_data_intg_sel_ctrl;
    end
  end

  assign rf_base_wr_sec_wipe_err = sec_wipe_base & ~secure_wipe_running_o;

  otbn_alu_base u_otbn_alu_base (
    .clk_i,
    .rst_ni,

    .operation_i        (alu_base_operation),
    .comparison_i       (alu_base_comparison),
    .operation_result_o (alu_base_operation_result),
    .comparison_result_o(alu_base_comparison_result)
  );

  otbn_rf_bignum #(
    .RegFile(RegFile)
  ) u_otbn_rf_bignum (
    .clk_i,
    .rst_ni,

    .wr_addr_i         (rf_bignum_wr_addr),
    .wr_en_i           (rf_bignum_wr_en),
    .wr_commit_i       (rf_bignum_wr_commit),
    .wr_data_no_intg_i (rf_bignum_wr_data_no_intg),
    .wr_data_intg_i    (rf_bignum_wr_data_intg),
    .wr_data_intg_sel_i(rf_bignum_wr_data_intg_sel),

    .rd_addr_a_i     (rf_bignum_rd_addr_a),
    .rd_en_a_i       (rf_bignum_rd_en_a),
    .rd_data_a_intg_o(rf_bignum_rd_data_a_intg),
    .rd_addr_b_i     (rf_bignum_rd_addr_b),
    .rd_en_b_i       (rf_bignum_rd_en_b),
    .rd_data_b_intg_o(rf_bignum_rd_data_b_intg),

    .intg_err_o(rf_bignum_intg_err),

    .rf_bignum_predec_i(rf_bignum_predec),
    .predec_error_o    (rf_bignum_predec_error),

    .spurious_we_err_o(rf_bignum_spurious_we_err)
  );

  always_ff @(posedge clk_i or negedge rst_ni) begin
    if(!rst_ni) begin
      sec_wipe_wdr_q <= 1'b0;
    end else begin
      sec_wipe_wdr_q <= sec_wipe_wdr_d;
    end
  end

  always_ff @(posedge clk_i) begin
    if (sec_wipe_wdr_d) begin
      sec_wipe_wdr_addr_q <= sec_wipe_addr;
      sec_wipe_wdr_urnd_q <= sec_wipe_wdr_urnd_d;
    end
  end

  assign rf_bignum_wr_addr   = sec_wipe_wdr_q ? sec_wipe_wdr_addr_q : rf_bignum_wr_addr_ctrl;
  assign rf_bignum_wr_en     = sec_wipe_wdr_q ? 2'b11               : rf_bignum_wr_en_ctrl;
  assign rf_bignum_wr_commit = sec_wipe_wdr_q ? 1'b1                : rf_bignum_wr_commit_ctrl;

  // Write data to WDR
  always_comb begin
    if (sec_wipe_wdr_q) begin
      // Wipe the WDR with either random numbers or zeroes.
      if (sec_wipe_wdr_urnd_q) begin
        rf_bignum_wr_data_no_intg = urnd_data[WLEN-1:0];
      end else begin
        rf_bignum_wr_data_no_intg = 256'b0;
      end
      rf_bignum_wr_data_intg_sel = 0;
    end else begin
      rf_bignum_wr_data_no_intg = rf_bignum_wr_data_no_intg_ctrl;
      rf_bignum_wr_data_intg_sel = rf_bignum_wr_data_intg_sel_ctrl;
    end
  end

  assign rf_bignum_wr_sec_wipe_err = sec_wipe_wdr_q & ~secure_wipe_running_o;

  otbn_alu_bignum u_otbn_alu_bignum (
    .clk_i,
    .rst_ni,

    .operation_i       (alu_bignum_operation),
    .operation_valid_i (alu_bignum_operation_valid),
    .operation_commit_i(alu_bignum_operation_commit),
    .operation_result_o(alu_bignum_operation_result),
    .selection_flag_o  (alu_bignum_selection_flag),

    .alu_bignum_predec_i (alu_bignum_predec),
    .ispr_bignum_predec_i(ispr_bignum_predec),

    .ispr_addr_i             (ispr_addr),
    .ispr_base_wdata_intg_i  (ispr_base_wdata_intg),
    .ispr_base_wr_en_i       (ispr_base_wr_en),
    .ispr_bignum_wdata_intg_i(ispr_bignum_wdata_intg),
    .ispr_bignum_wr_en_i     (ispr_bignum_wr_en),
    .ispr_flags_wr_i         (ispr_flags_wr),
    .ispr_wr_commit_i        (ispr_wr_commit),
    .ispr_init_i             (ispr_init),
    .ispr_rdata_intg_o       (ispr_rdata_intg),
    .ispr_rd_en_i            (ispr_rd_en),

    .ispr_acc_intg_i        (ispr_acc_intg),
    .ispr_acc_wr_data_intg_o(ispr_acc_wr_data_intg),
    .ispr_acc_wr_en_o       (ispr_acc_wr_en),

    .ispr_mod_intg_o(ispr_mod_intg),

    .ispr_mai_ctrl_wr_o     (ispr_mai_ctrl_wr),
    .ispr_mai_ctrl_wdata_o  (ispr_mai_ctrl_wdata),
    .ispr_mai_ctrl_rdata_i  (ispr_mai_ctrl_rdata),
    .ispr_mai_status_rdata_i(ispr_mai_status_rdata),
    .ispr_mai_in0_s0_wr_o   (ispr_mai_in0_s0_wr),
    .ispr_mai_in0_s0_wdata_o(ispr_mai_in0_s0_wdata),
    .ispr_mai_in0_s1_wr_o   (ispr_mai_in0_s1_wr),
    .ispr_mai_in0_s1_wdata_o(ispr_mai_in0_s1_wdata),
    .ispr_mai_in1_s0_wr_o   (ispr_mai_in1_s0_wr),
    .ispr_mai_in1_s0_wdata_o(ispr_mai_in1_s0_wdata),
    .ispr_mai_in1_s1_wr_o   (ispr_mai_in1_s1_wr),
    .ispr_mai_in1_s1_wdata_o(ispr_mai_in1_s1_wdata),
    .ispr_mai_res_s0_wr_o   (ispr_mai_res_s0_wr),
    .ispr_mai_res_s0_wdata_o(ispr_mai_res_s0_wdata),
    .ispr_mai_res_s1_wr_o   (ispr_mai_res_s1_wr),
    .ispr_mai_res_s1_wdata_o(ispr_mai_res_s1_wdata),
    .ispr_mai_in0_s0_rdata_i(ispr_mai_in0_s0_rdata),
    .ispr_mai_in0_s1_rdata_i(ispr_mai_in0_s1_rdata),
    .ispr_mai_in1_s0_rdata_i(ispr_mai_in1_s0_rdata),
    .ispr_mai_in1_s1_rdata_i(ispr_mai_in1_s1_rdata),
    .ispr_mai_res_s0_rdata_i(ispr_mai_res_s0_rdata),
    .ispr_mai_res_s1_rdata_i(ispr_mai_res_s1_rdata),

    .ispr_kmac_status_wr_o    (ispr_kmac_status_wr),
    .ispr_kmac_status_wdata_o (ispr_kmac_status_wdata),
    .ispr_kmac_ctrl_wr_o      (ispr_kmac_ctrl_wr),
    .ispr_kmac_ctrl_wdata_o   (ispr_kmac_ctrl_wdata),
    .ispr_kmac_cfg_wr_o       (ispr_kmac_cfg_wr),
    .ispr_kmac_cfg_wdata_o    (ispr_kmac_cfg_wdata),
    .ispr_kmac_strb_wr_o      (ispr_kmac_strb_wr),
    .ispr_kmac_strb_wdata_o   (ispr_kmac_strb_wdata),
    .ispr_kmac_data_s0_wr_o   (ispr_kmac_data_s0_wr),
    .ispr_kmac_data_s0_wdata_o(ispr_kmac_data_s0_wdata),
    .ispr_kmac_data_s1_wr_o   (ispr_kmac_data_s1_wr),
    .ispr_kmac_data_s1_wdata_o(ispr_kmac_data_s1_wdata),
    .ispr_kmac_status_rdata_i (ispr_kmac_status_rdata),
    .ispr_kmac_cfg_rdata_i    (ispr_kmac_cfg_rdata),
    .ispr_kmac_strb_rdata_i   (ispr_kmac_strb_rdata),
    .ispr_kmac_data_s0_rdata_i(ispr_kmac_data_s0_rdata),
    .ispr_kmac_data_s1_rdata_i(ispr_kmac_data_s1_rdata),
    .ispr_kmac_data_s0_rd_o   (ispr_kmac_data_s0_rd),
    .ispr_kmac_data_s1_rd_o   (ispr_kmac_data_s1_rd),

    .ispr_keymgr_ctrl_wr_o       (ispr_keymgr_ctrl_wr),
    .ispr_keymgr_ctrl_wdata_o    (ispr_keymgr_ctrl_wdata),
    .ispr_keymgr_status_rdata_i  (ispr_keymgr_status_rdata),
    .ispr_keymgr_msg_s0_l_wr_o   (ispr_keymgr_msg_s0_l_wr),
    .ispr_keymgr_msg_s0_l_wdata_o(ispr_keymgr_msg_s0_l_wdata),
    .ispr_keymgr_msg_s0_h_wr_o   (ispr_keymgr_msg_s0_h_wr),
    .ispr_keymgr_msg_s0_h_wdata_o(ispr_keymgr_msg_s0_h_wdata),
    .ispr_keymgr_msg_s1_l_wr_o   (ispr_keymgr_msg_s1_l_wr),
    .ispr_keymgr_msg_s1_l_wdata_o(ispr_keymgr_msg_s1_l_wdata),
    .ispr_keymgr_msg_s1_h_wr_o   (ispr_keymgr_msg_s1_h_wr),
    .ispr_keymgr_msg_s1_h_wdata_o(ispr_keymgr_msg_s1_h_wdata),
    .ispr_keymgr_msg_s0_l_rd_o   (ispr_keymgr_msg_s0_l_rd),
    .ispr_keymgr_msg_s0_l_rdata_i(ispr_keymgr_msg_s0_l_rdata),
    .ispr_keymgr_msg_s0_h_rdata_i(ispr_keymgr_msg_s0_h_rdata),
    .ispr_keymgr_msg_s1_l_rdata_i(ispr_keymgr_msg_s1_l_rdata),
    .ispr_keymgr_msg_s1_h_rdata_i(ispr_keymgr_msg_s1_h_rdata),

    .ispr_urnd_ctrl_wr_o     (ispr_urnd_ctrl_wr),
    .ispr_urnd_ctrl_wdata_o  (ispr_urnd_ctrl_wdata),
    .ispr_urnd_status_rdata_i(ispr_urnd_status_rdata),
    .ispr_urnd_state_wr_o    (ispr_urnd_state_wr),
    .ispr_urnd_state_wdata_o (ispr_urnd_state_wdata),
    .ispr_urnd_state_rdata_i (ispr_urnd_state_rdata),

    .reg_intg_violation_err_o(alu_bignum_reg_intg_violation_err),

    .sec_wipe_mod_urnd_i(sec_wipe_mod_urnd),
    .sec_wipe_running_i (secure_wipe_running_o),
    .sec_wipe_err_o     (alu_bignum_sec_wipe_err),

    .mac_operation_flags_i   (mac_bignum_operation_flags),
    .mac_operation_flags_en_i(mac_bignum_operation_flags_en),

    .rnd_data_i (rnd_data),
    .urnd_data_i(urnd_data[WLEN-1:0]),
    .insn_cnt_i (insn_cnt),

    .sideload_key_shares_i,

    .alu_predec_error_o(alu_bignum_predec_error),
    .ispr_predec_error_o(ispr_predec_error)
  );

  otbn_mac_bignum #(
    .RndCnstBnMacUrndPerm(RndCnstBnMacUrndPerm),
    .SecFixMacOpSeq(SecFixMacOpSeq)
  ) u_otbn_mac_bignum (
    .clk_i,
    .rst_ni,

    .operation_i                    (mac_bignum_operation),
    .operation_result_o             (mac_bignum_operation_result),
    .operation_valid_o              (mac_bignum_operation_valid),
    .operation_flags_o              (mac_bignum_operation_flags),
    .operation_flags_en_o           (mac_bignum_operation_flags_en),
    .operation_intg_violation_err_o (mac_bignum_reg_intg_violation_err),

    .predec_i      (mac_bignum_predec),
    .predec_error_o(mac_bignum_predec_error),

    .urnd_data_i       (urnd_data[WLEN-1:0]),
    .sec_wipe_urnd_i   (sec_wipe_mac_urnd),
    .sec_wipe_running_i(secure_wipe_running_o),
    .sec_wipe_err_o    (mac_bignum_sec_wipe_err),
    .shuffle_offset_o  (mac_bignum_shuffle_offset),

    .mac_en_i    (mac_bignum_en),
    .mac_commit_i(mac_bignum_commit),

    .ispr_acc_intg_o        (ispr_acc_intg),
    .ispr_acc_wr_data_intg_i(ispr_acc_wr_data_intg),
    .ispr_acc_wr_en_i       (ispr_acc_wr_en),

    .ispr_mod_intg_i(ispr_mod_intg),

    .state_err_o(mac_bignum_state_error_d)
  );

  if (FeatStubMai) begin : gen_no_mai

    // Tie-off unused signals
    logic unused_mai;
    assign unused_mai = ^{ispr_mai_ctrl_wdata,
                          sec_wipe_mai_in0_s0_urnd, ispr_mai_in0_s0_wdata,
                          sec_wipe_mai_in0_s1_urnd, ispr_mai_in0_s1_wdata,
                          sec_wipe_mai_in1_s0_urnd, ispr_mai_in1_s0_wdata,
                          sec_wipe_mai_in1_s1_urnd, ispr_mai_in1_s1_wdata,
                          sec_wipe_mai_res_s0_urnd, ispr_mai_res_s0_wdata,
                          sec_wipe_mai_res_s1_urnd, ispr_mai_res_s1_wdata};

    // Return MAI software error on ISPR access
    assign mai_software_error = ispr_mai_in0_s0_wr || ispr_mai_in0_s1_wr ||
                                ispr_mai_in1_s0_wr || ispr_mai_in1_s1_wr ||
                                ispr_mai_res_s0_wr || ispr_mai_res_s1_wr ||
                                ispr_mai_ctrl_wr;

    // Tie-off MAI outputs
    assign ispr_mai_status_rdata      = '0;
    assign ispr_mai_ctrl_rdata        = '0;
    assign ispr_mai_in0_s0_rdata      = '0;
    assign ispr_mai_in0_s1_rdata      = '0;
    assign ispr_mai_in1_s0_rdata      = '0;
    assign ispr_mai_in1_s1_rdata      = '0;
    assign ispr_mai_res_s0_rdata      = '0;
    assign ispr_mai_res_s1_rdata      = '0;
    assign mai_reg_intg_violation_err = '0;
    assign mai_state_err              = '0;

  end else begin : gen_mai
    otbn_mai #(
      .SecFixMaiOpSeq(SecFixMaiOpSeq),
      .RndCnstMaiUrndPerm(RndCnstMaiUrndPerm)
    ) u_otbn_mai (
      .clk_i,
      .rst_ni,
      .sec_wipe_running_i          (secure_wipe_running_o),
      .sec_wipe_mai_i              (sec_wipe_zero),
      .ispr_mai_ctrl_wr_i          (ispr_mai_ctrl_wr),
      .ispr_mai_ctrl_wdata_i       (ispr_mai_ctrl_wdata),
      .ispr_mai_ctrl_rdata_o       (ispr_mai_ctrl_rdata),
      .ispr_mai_status_rdata_o     (ispr_mai_status_rdata),
      .ispr_mai_in0_s0_wr_i        (ispr_mai_in0_s0_wr),
      .sec_wipe_ispr_mai_in0_s0_i  (sec_wipe_mai_in0_s0_urnd),
      .ispr_mai_in0_s0_wdata_i     (ispr_mai_in0_s0_wdata),
      .ispr_mai_in0_s1_wr_i        (ispr_mai_in0_s1_wr),
      .sec_wipe_ispr_mai_in0_s1_i  (sec_wipe_mai_in0_s1_urnd),
      .ispr_mai_in0_s1_wdata_i     (ispr_mai_in0_s1_wdata),
      .ispr_mai_in1_s0_wr_i        (ispr_mai_in1_s0_wr),
      .sec_wipe_ispr_mai_in1_s0_i  (sec_wipe_mai_in1_s0_urnd),
      .ispr_mai_in1_s0_wdata_i     (ispr_mai_in1_s0_wdata),
      .ispr_mai_in1_s1_wr_i        (ispr_mai_in1_s1_wr),
      .sec_wipe_ispr_mai_in1_s1_i  (sec_wipe_mai_in1_s1_urnd),
      .ispr_mai_in1_s1_wdata_i     (ispr_mai_in1_s1_wdata),
      .ispr_mai_res_s0_wr_i        (ispr_mai_res_s0_wr),
      .sec_wipe_ispr_mai_res_s0_i  (sec_wipe_mai_res_s0_urnd),
      .ispr_mai_res_s0_wdata_i     (ispr_mai_res_s0_wdata),
      .ispr_mai_res_s1_wr_i        (ispr_mai_res_s1_wr),
      .sec_wipe_ispr_mai_res_s1_i  (sec_wipe_mai_res_s1_urnd),
      .ispr_mai_res_s1_wdata_i     (ispr_mai_res_s1_wdata),
      .ispr_mai_in0_s0_rdata_o     (ispr_mai_in0_s0_rdata),
      .ispr_mai_in0_s1_rdata_o     (ispr_mai_in0_s1_rdata),
      .ispr_mai_in1_s0_rdata_o     (ispr_mai_in1_s0_rdata),
      .ispr_mai_in1_s1_rdata_o     (ispr_mai_in1_s1_rdata),
      .ispr_mai_res_s0_rdata_o     (ispr_mai_res_s0_rdata),
      .ispr_mai_res_s1_rdata_o     (ispr_mai_res_s1_rdata),
      .ispr_mod_intg_i             (ispr_mod_intg),
      .will_use_urnd_o             (mai_will_use_urnd),
      .mai_software_error_o        (mai_software_error),
      .mai_reg_intg_violation_err_o(mai_reg_intg_violation_err),
      .mai_state_err_o             (mai_state_err_d),
      .urnd_data_i                 (urnd_data)
    );
  end

  otbn_kmac_if u_otbn_kmac_if (
    .clk_i,
    .rst_ni,

    .app_req_o(kmac_app_req_o),
    .app_rsp_i(kmac_app_rsp_i),

    .ispr_kmac_status_wr_i   (ispr_kmac_status_wr),
    .ispr_kmac_status_wdata_i(ispr_kmac_status_wdata),
    .ispr_kmac_ctrl_wr_i     (ispr_kmac_ctrl_wr),
    .ispr_kmac_ctrl_wdata_i  (ispr_kmac_ctrl_wdata),
    .ispr_kmac_cfg_wr_i      (ispr_kmac_cfg_wr),
    .ispr_kmac_cfg_wdata_i   (ispr_kmac_cfg_wdata),
    .ispr_kmac_strb_wr_i     (ispr_kmac_strb_wr),
    .ispr_kmac_strb_wdata_i  (ispr_kmac_strb_wdata),

    .ispr_kmac_status_rdata_o(ispr_kmac_status_rdata),
    .ispr_kmac_cfg_rdata_o   (ispr_kmac_cfg_rdata),
    .ispr_kmac_strb_rdata_o  (ispr_kmac_strb_rdata),

    .ispr_kmac_data_s0_wr_i   (ispr_kmac_data_s0_wr),
    .ispr_kmac_data_s0_wdata_i(ispr_kmac_data_s0_wdata),
    .ispr_kmac_data_s1_wr_i   (ispr_kmac_data_s1_wr),
    .ispr_kmac_data_s1_wdata_i(ispr_kmac_data_s1_wdata),

    .ispr_kmac_data_s0_rd_i   (ispr_kmac_data_s0_rd),
    .ispr_kmac_data_s0_rdata_o(ispr_kmac_data_s0_rdata),
    .ispr_kmac_data_s1_rd_i   (ispr_kmac_data_s1_rd),
    .ispr_kmac_data_s1_rdata_o(ispr_kmac_data_s1_rdata),

    .sec_wipe_running_i          (secure_wipe_running_o),
    .sec_wipe_ispr_kmac_data_s0_i(sec_wipe_kmac_data_s0_urnd),
    .sec_wipe_ispr_kmac_data_s1_i(sec_wipe_kmac_data_s1_urnd),
    .urnd_data_i                 (urnd_data),

    .sec_wipe_err_o          (kmac_sec_wipe_err),
    .reg_intg_violation_err_o(kmac_reg_intg_violation_err),
    .state_err_o             (kmac_state_err_d)
  );

  otbn_keymgr_if u_otbn_keymgr_if (
    .clk_i,
    .rst_ni,

    .keymgr_app_i,
    .keymgr_app_o,

    .ispr_keymgr_ctrl_wr_i   (ispr_keymgr_ctrl_wr),
    .ispr_keymgr_ctrl_wdata_i(ispr_keymgr_ctrl_wdata),

    .ispr_keymgr_status_rdata_o(ispr_keymgr_status_rdata),

    .ispr_keymgr_msg_s0_l_wr_i   (ispr_keymgr_msg_s0_l_wr),
    .ispr_keymgr_msg_s0_l_wdata_i(ispr_keymgr_msg_s0_l_wdata),
    .ispr_keymgr_msg_s0_h_wr_i   (ispr_keymgr_msg_s0_h_wr),
    .ispr_keymgr_msg_s0_h_wdata_i(ispr_keymgr_msg_s0_h_wdata),
    .ispr_keymgr_msg_s1_l_wr_i   (ispr_keymgr_msg_s1_l_wr),
    .ispr_keymgr_msg_s1_l_wdata_i(ispr_keymgr_msg_s1_l_wdata),
    .ispr_keymgr_msg_s1_h_wr_i   (ispr_keymgr_msg_s1_h_wr),
    .ispr_keymgr_msg_s1_h_wdata_i(ispr_keymgr_msg_s1_h_wdata),

    .ispr_keymgr_msg_s0_l_rd_i   (ispr_keymgr_msg_s0_l_rd),
    .ispr_keymgr_msg_s0_l_rdata_o(ispr_keymgr_msg_s0_l_rdata),
    .ispr_keymgr_msg_s0_h_rdata_o(ispr_keymgr_msg_s0_h_rdata),
    .ispr_keymgr_msg_s1_l_rdata_o(ispr_keymgr_msg_s1_l_rdata),
    .ispr_keymgr_msg_s1_h_rdata_o(ispr_keymgr_msg_s1_h_rdata),

    .sec_wipe_running_i             (secure_wipe_running_o),
    .sec_wipe_ispr_keymgr_msg_s0_l_i(sec_wipe_keymgr_msg_s0_l_urnd),
    .sec_wipe_ispr_keymgr_msg_s0_h_i(sec_wipe_keymgr_msg_s0_h_urnd),
    .sec_wipe_ispr_keymgr_msg_s1_l_i(sec_wipe_keymgr_msg_s1_l_urnd),
    .sec_wipe_ispr_keymgr_msg_s1_h_i(sec_wipe_keymgr_msg_s1_h_urnd),
    .urnd_data_i                    (urnd_data),

    .sec_wipe_err_o          (keymgr_sec_wipe_err),
    .reg_intg_violation_err_o(keymgr_reg_intg_violation_err),
    .state_err_o             (keymgr_state_err_d)
  );

  otbn_rnd #(
    .RndCnstUrndPrngSeed(RndCnstUrndPrngSeed),
    .RndCnstUrndPerm(RndCnstUrndPerm)
  ) u_otbn_rnd (
    .clk_i,
    .rst_ni,

    .opn_start_i (controller_start),
    .opn_end_i   (secure_wipe_req),

    .rnd_req_i         (rnd_req),
    .rnd_prefetch_req_i(rnd_prefetch_req),
    .rnd_valid_o       (rnd_valid),
    .rnd_data_o        (rnd_data),
    .rnd_rep_err_o     (rnd_rep_err),
    .rnd_fips_err_o    (rnd_fips_err),

    .urnd_reseed_req_i  (urnd_reseed_req),
    .urnd_reseed_ack_o  (urnd_reseed_ack),
    .urnd_ctrl_enabled_i,
    .urnd_advance_i     (urnd_advance),
    .urnd_must_advance_i(urnd_must_advance),

    .ispr_urnd_ctrl_wr_i     (ispr_urnd_ctrl_wr),
    .ispr_urnd_ctrl_wdata_i  (ispr_urnd_ctrl_wdata),
    .ispr_urnd_status_rdata_o(ispr_urnd_status_rdata),
    .ispr_urnd_state_rdata_o (ispr_urnd_state_rdata),
    .ispr_urnd_state_wr_i    (ispr_urnd_state_wr),
    .ispr_urnd_state_wdata_i (ispr_urnd_state_wdata),

    .urnd_data_o    (urnd_data),
    .urnd_all_zero_o(urnd_all_zero_d),

    .edn_rnd_req_o,
    .edn_rnd_ack_i,
    .edn_rnd_data_i,
    .edn_rnd_fips_i,
    .edn_rnd_err_i,

    .edn_urnd_o,
    .edn_urnd_i
  );

  // Advance URND when the start_stop_control commands it. This can be over-steered depending on
  // the URND control settings. However, in certain cases we must ignore the control settings. For
  // this we generate a 'must advance' signal below.
  assign urnd_advance = urnd_advance_start_stop_control;

  // Enforce URND to advance due to security reasons when:
  // - Temporary scrambling keys for secure wipe are requested
  // - The start stop controller enforces an URND advance during a secure wipe.
  // - The MAI is busy executing and uses URND for masking purposes. This ensures any MAI operation
  //   is always properly masked.
  // - The URND is stopped by the URND control interface but SW actively uses URND. This is the case
  //   when (1) SW reads URND or (2) BN MAC clears some internal state during a multi-cycle
  //   multiplication instruction.
  //   - This is detected by the predecoder so a fresh URND value is provided when the instruction
  //     executes.
  assign urnd_must_advance = req_sec_wipe_urnd_keys_q             ||
                             urnd_must_advance_start_stop_control ||
                             mai_will_use_urnd                    ||
                             urnd_will_be_consumed;

  always_ff @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni) begin
      req_sec_wipe_urnd_keys_q <= 1'b0;
    end else begin
      req_sec_wipe_urnd_keys_q <= req_sec_wipe_urnd_keys_i;
    end
  end

  assign dmem_sec_wipe_urnd_key_o = urnd_data[127:0];
  assign imem_sec_wipe_urnd_key_o = urnd_data[255:128];

  // Asserts =======================================================================================

  // All outputs should be known.
  `ASSERT_KNOWN(SecureWipeDoneOKnown_A, secure_wipe_done_o)
  `ASSERT_KNOWN(ImemReqOKnown_A, imem_req_o)
  `ASSERT_KNOWN_IF(ImemAddrOKnown_A, imem_addr_o, imem_req_o)
  `ASSERT_KNOWN(DmemReqOKnown_A, dmem_req_o)
  `ASSERT_KNOWN_IF(DmemWriteOKnown_A, dmem_write_o, dmem_req_o)
  `ASSERT_KNOWN_IF(DmemAddrOKnown_A, dmem_addr_o, dmem_req_o)
  `ASSERT_KNOWN_IF(DmemWdataOKnown_A, dmem_wdata_o, dmem_req_o & dmem_write_o)
  `ASSERT_KNOWN_IF(DmemWmaskOKnown_A, dmem_wmask_o, dmem_req_o & dmem_write_o)
  `ASSERT_KNOWN_IF(DmemRmaskOKnown_A, dmem_rmask_o, dmem_req_o)
  `ASSERT_KNOWN(EdnRndReqOKnown_A, edn_rnd_req_o)
  `ASSERT_KNOWN(EdnUrndReqOKnown_A, edn_urnd_o.edn_req)
  `ASSERT_KNOWN(InsnCntOKnown_A, insn_cnt_o)
  `ASSERT_KNOWN(ErrBitsKnown_A, err_bits_o)

  // Keep the EDN requests active until they are acknowledged.
  `ASSERT(EdnRndReqStable_A, edn_rnd_req_o & ~edn_rnd_ack_i |=> edn_rnd_req_o)
  `ASSERT(EdnUrndReqStable_A, edn_urnd_o.edn_req & ~edn_urnd_i.edn_ack |=> edn_urnd_o.edn_req)

  `ASSERT(OnlyWriteLoadDataBignumWhenDMemValid_A,
          rf_bignum_wr_en_ctrl & insn_dec_bignum.rf_wdata_sel == RfWdSelLsu |-> dmem_rvalid_i)
  `ASSERT(OnlyWriteLoadDataBaseWhenDMemValid_A,
          rf_base_wr_en_ctrl & insn_dec_base.rf_wdata_sel == RfWdSelLsu |-> dmem_rvalid_i)

  // Error handling: if we pass an error signal down to the controller then we should also be
  // setting an error flag, unless the signal came from above.
  `ASSERT(ErrBitsIfControllerEscalate_A,
          (mubi4_test_true_loose(controller_fatal_escalate_en) ||
           mubi4_test_true_loose(controller_recov_escalate_en)) &&
          mubi4_test_false_strict(escalate_or_lock)
          |=> err_bits_q)

  // Similarly, if we pass an escalation signal down to the start/stop controller then we should
  // also be setting an error flag, unless the signal came from above.
  `ASSERT(ErrBitsIfStartStopEscalate_A,
          mubi4_test_true_loose(start_stop_escalate_en) &&
          mubi4_test_false_strict(escalate_or_lock)
          |=> err_bits_q)

  // The following assertions allow up to 4000 cycles from escalation until the start/stop FSM
  // locks. This is to allow the core to do a secure wipe (which involves waiting for data from the
  // EDN) before it changes status. The long wait here won't mask problems because the logic of "ask
  // for URND data" and "do the secure wipe once it arrives" is duplicated in the Python model,
  // against which the RTL is checked.

  `ASSERT(OtbnStartStopGlobalEscCntrMeasure_A, err_bits_q && mubi4_test_true_loose(escalate_en_i)
          && mubi4_test_true_loose(start_stop_escalate_en)|=> ##[1:4000]
          u_otbn_start_stop_control.state_q == otbn_pkg::OtbnStartStopStateLocked)

  `ASSERT(OtbnStartStopLocalEscCntrMeasure_A, err_bits_q && mubi4_test_false_strict(escalate_en_i)
          && mubi4_test_true_loose(start_stop_escalate_en) |=>  ##[1:4000]
          u_otbn_start_stop_control.state_q == otbn_pkg::OtbnStartStopStateLocked)

  // In contrast to the start/stop FSM, the controller FSM should lock quickly after an escalation,
  // independent of the secure wipe.

  `ASSERT(OtbnControllerGlobalEscCntrMeasure_A, err_bits_q && mubi4_test_true_loose(escalate_en_i)
          && mubi4_test_true_loose(controller_fatal_escalate_en)|=> ##[1:100]
          u_otbn_controller.state_q == otbn_pkg::OtbnStateLocked)

  `ASSERT(OtbnControllerLocalEscCntrMeasure_A, err_bits_q && mubi4_test_false_strict(escalate_en_i)
          && mubi4_test_true_loose(controller_fatal_escalate_en) |=>  ##[1:100]
          u_otbn_controller.state_q == otbn_pkg::OtbnStateLocked)

endmodule
