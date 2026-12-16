// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
//
// Key manager dpe top level
//

`include "prim_assert.sv"

module keymgr_dpe
  import keymgr_dpe_pkg::*;
  import keymgr_dpe_reg_pkg::*;
  import prim_mubi_pkg::*;
#(
  parameter logic [NumAlerts-1:0] AlertAsyncOn = {NumAlerts{1'b1}},
  // Number of cycles a differential skew is tolerated on the alert signal
  parameter int unsigned AlertSkewCycles       = 1,
  parameter bit KmacEnMasking                  = 1'b1,
  parameter lfsr_seed_t RndCnstLfsrSeed        = RndCnstLfsrSeedDefault,
  parameter lfsr_perm_t RndCnstLfsrPerm        = RndCnstLfsrPermDefault,
  parameter rand_perm_t RndCnstRandPerm        = RndCnstRandPermDefault,
  parameter key_perm_t  RndCnstKeyPerm         = RndCnstKeyPermDefault,
  parameter seed_t RndCnstRevisionSeed         = RndCnstRevisionSeedDefault,
  parameter seed_t RndCnstSoftOutputSeed       = RndCnstSoftOutputSeedDefault,
  parameter seed_t RndCnstHardOutputSeed       = RndCnstHardOutputSeedDefault,
  parameter seed_t RndCnstNoneSeed             = RndCnstNoneSeedDefault,
  parameter seed_t RndCnstAesSeed              = RndCnstAesSeedDefault,
  parameter seed_t RndCnstOtbnSeed             = RndCnstOtbnSeedDefault,
  parameter seed_t RndCnstHmacSeed             = RndCnstHmacSeedDefault,
  parameter seed_t RndCnstKmacSeed             = RndCnstKmacSeedDefault,
  parameter seed_t RndCnstFieldEntropySeed     = RndCnstFieldEntropySeedDefault,
  // Number of instantiated HW slots
  parameter int unsigned NumInstHwSlot         = 4,
  // Number of available boot stages
  parameter int unsigned NumBootStages         = 4,
  // Number of ROM digest inputs
  parameter int unsigned NumRomDigestInputs    = 1,
  // Define which kdf engine is supported
  parameter kdf_engine_sel_e KdfEngineSel      = KdfEngineKmac
) (
  input clk_i,
  input rst_ni,
  input rst_shadowed_ni,
  input clk_edn_i,
  input rst_edn_ni,

  // Bus Interface
  input  tlul_pkg::tl_h2d_t tl_i,
  output tlul_pkg::tl_d2h_t tl_o,

  // key interface to crypto modules
  output hw_key_req_t        aes_key_o,
  output hw_key_req_t        kmac_key_o,
  output wide_hw_key_req_t   hmac_key_o,
  output wide_hw_key_req_t   otbn_key_o,

  // Application interface when KMAC is used as hashing engine
  output kmac_pkg::app_req_t kmac_app_o,
  input  kmac_pkg::app_rsp_t kmac_app_i,
  output mubi4_t             kmac_sensitive_key_o,

  // Application interface when OTBN is used as hashing engine
  output kmac_pkg::app_req_t otbn_app_o,
  input  kmac_pkg::app_rsp_t otbn_app_i,
  output mubi4_t             otbn_sensitive_key_o,

  // whether kmac is masked
  // Note this input is not driving ANY logic directly.  Instead it is only used
  // as part of assertions.  This is done because if boundary optimization were
  // ever disabled, it would provide a VERY obvious location for attacks.
  input kmac_en_masking_i,

  // the following signals should eventually be wrapped into structs from other modules
  // SEC_CM: LC_CTRL.INTERSIG.MUBI
  input lc_ctrl_pkg::lc_tx_t lc_keymgr_en_i,
  input lc_ctrl_pkg::lc_keymgr_div_t lc_keymgr_div_i,
  input keymgr_dpe_creator_root_key_t creator_root_key_i,
  input keymgr_dpe_creator_root_key_t secondary_root_key_i,
  input keymgr_dpe_creator_seed_t creator_seed_i,
  input keymgr_dpe_owner_seed_t owner_seed_i,
  input keymgr_dpe_device_id_t device_id_i,
  input keymgr_dpe_field_entropy_t field_entropy_i,

  // connection to edn
  output edn_pkg::edn_req_t edn_o,
  input edn_pkg::edn_rsp_t edn_i,

  // connection to rom_ctrl
  input rom_ctrl_pkg::keymgr_data_t [NumRomDigestInputs-1:0] rom_digest_i,

  // interrupts and alerts
  output logic intr_op_done_o,
  input  prim_alert_pkg::alert_rx_t [keymgr_dpe_reg_pkg::NumAlerts-1:0] alert_rx_i,
  output prim_alert_pkg::alert_tx_t [keymgr_dpe_reg_pkg::NumAlerts-1:0] alert_tx_o
);

  // Advance width calculation
  // When deriving from the UDS the following data are consumed (Not ordered):
  //   - Software binding
  //   - Revision seed
  //   - OTP device ID
  //   - LC keymgr diversification value
  //   - ROM digests
  //   - Creator seed (only if NumBootStages == 2)
  localparam int DpeAdvDataWidth = SwBindingWidth + SeedWidth + DeviceIdWidth +
      lc_ctrl_pkg::LcKeymgrDivWidth + SeedWidth * NumRomDigestInputs +
      SeedWidth * (NumBootStages == 2);

  // Determine the width of the data consumed by the KMAC IF during the inital
  // derivation of the CreatorRootKey.
  `ASSERT_INIT(DpeAdvDataWidth_A, DpeAdvDataWidth <= KDFMaxWidth)
  `ASSERT_INIT(GenDataWidth_A, GenDataWidth <= KDFMaxWidth)
  `ASSERT_INIT(OutputKeyDiff_A, RndCnstHardOutputSeed != RndCnstSoftOutputSeed)

  // Determine the actual signal width to address all the hw slots
  localparam int NumInstHwSlotWidth = prim_util_pkg::vbits(NumInstHwSlot);
  typedef logic [NumInstHwSlotWidth-1:0] keymgr_dpe_slot_idx_e;

  import lc_ctrl_pkg::lc_tx_test_true_strict;
  import lc_ctrl_pkg::lc_tx_test_false_loose;
  import lc_ctrl_pkg::lc_tx_t;

  /////////////////////////////////////
  // Anchor incoming seeds and constants
  /////////////////////////////////////
  localparam int TotalSeedWidth = SeedWidth * 9;
  seed_t revision_seed;
  seed_t soft_output_seed;
  seed_t hard_output_seed;
  seed_t aes_seed;
  seed_t otbn_seed;
  seed_t kmac_seed;
  seed_t hmac_seed;
  seed_t field_entropy_seed;
  seed_t none_seed;

  localparam logic [TotalSeedWidth-1:0] RndConstSeed = {RndCnstRevisionSeed,
                                                        RndCnstSoftOutputSeed,
                                                        RndCnstHardOutputSeed,
                                                        RndCnstAesSeed,
                                                        RndCnstOtbnSeed,
                                                        RndCnstKmacSeed,
                                                        RndCnstHmacSeed,
                                                        RndCnstFieldEntropySeed,
                                                        RndCnstNoneSeed};

  prim_sec_anchor_const #(
    .Width(TotalSeedWidth),
    .ConstVal(RndConstSeed)
  ) u_seed_anchor_const (
    .out_o({revision_seed,
            soft_output_seed,
            hard_output_seed,
            aes_seed,
            otbn_seed,
            kmac_seed,
            hmac_seed,
            field_entropy_seed,
            none_seed})
  );

  // Register module
  keymgr_dpe_reg2hw_t reg2hw;
  keymgr_dpe_hw2reg_t hw2reg;

  logic regfile_intg_err;
  logic shadowed_storage_err;
  logic shadowed_update_err;
  // SEC_CM: BUS.INTEGRITY
  // SEC_CM: CONFIG.SHADOW
  // SEC_CM: OP.CONFIG.REGWEN, RESEED.CONFIG.REGWEN, SW_BINDING.CONFIG.REGWEN
  // SEC_CM: KDF_ENGINE.CONFIG.REGWEN, MAX_KEY_VER.CONFIG.REGWEN, SLOT_POLICY.CONFIG.REGWEN
  keymgr_dpe_reg_top u_reg (
    .clk_i,
    .rst_ni,
    .rst_shadowed_ni,
    .tl_i,
    .tl_o,
    .reg2hw,
    .hw2reg,
    .shadowed_storage_err_o (shadowed_storage_err),
    .shadowed_update_err_o  (shadowed_update_err),
    .intg_err_o             (regfile_intg_err)
  );

  /////////////////////////////////////
  //  Synchronize lc_ctrl control inputs
  //  Data inputs are not synchronized and assumed quasi-static
  /////////////////////////////////////
  lc_tx_t [KeymgrDpeEnLast-1:0] lc_keymgr_en;

  prim_lc_sync #(
    .NumCopies(int'(KeymgrDpeEnLast))
  ) u_lc_keymgr_en_sync (
    .clk_i,
    .rst_ni,
    .lc_en_i(lc_keymgr_en_i),
    .lc_en_o(lc_keymgr_en)
  );


  /////////////////////////////////////
  //  LFSR
  /////////////////////////////////////

  // A fairly large lfsr is used here as entropy in multiple places.
  // - populate the default working state
  // - generate random inputs when a bad input is selected
  //
  // The first case is sensitive, and thus the working state is constructed
  // through multiple rounds of the Lfsr
  // The second case is less sensitive and is applied directly.  If the inputs
  // have more bits than the lfsr output, the lfsr value is simply replicated

  logic lfsr_en;
  logic seed_en;
  logic [LfsrWidth-1:0] seed;
  logic reseed_req;
  logic reseed_ack;
  logic reseed_done;
  logic reseed_cnt_err;

  keymgr_dpe_reseed_ctrl u_reseed_ctrl (
    .clk_i,
    .rst_ni,
    .clk_edn_i,
    .rst_edn_ni,
    .reseed_req_i(reseed_req),
    .reseed_ack_o(reseed_ack),
    .reseed_done_o(reseed_done),
    .reseed_interval_i(reg2hw.reseed_interval_shadowed.q),
    .edn_o,
    .edn_i,
    .lfsr_en_i(lfsr_en),
    .seed_en_o(seed_en),
    .seed_o(seed),
    .cnt_err_o(reseed_cnt_err)
  );

  logic [63:0] lfsr;
  logic ctrl_lfsr_en, data_lfsr_en, sideload_lfsr_en;
  assign lfsr_en = ctrl_lfsr_en | data_lfsr_en | sideload_lfsr_en;

  prim_lfsr #(
    .LfsrDw(LfsrWidth),
    .StateOutDw(LfsrWidth),
    .DefaultSeed(RndCnstLfsrSeed),
    .StatePermEn(1'b1),
    .StatePerm(RndCnstLfsrPerm),
    .NonLinearOut(1'b1)
  ) u_lfsr (
    .clk_i,
    .rst_ni,
    .lfsr_en_i(lfsr_en),
    .seed_en_i(seed_en),
    .seed_i(seed),
    .entropy_i('0),
    .state_o(lfsr)
  );
  `ASSERT_INIT(LfsrWidth_A, LfsrWidth == 64)


  logic [Shares-1:0][RandWidth-1:0] ctrl_rand;
  logic [Shares-1:0][RandWidth-1:0] data_rand;

  assign ctrl_rand[0] = lfsr[63:32];
  assign ctrl_rand[1] = perm_data(lfsr[31:0], RndCnstRandPerm);

  assign data_rand[0] = lfsr[31:0];
  assign data_rand[1] = perm_data(lfsr[63:32], RndCnstRandPerm);

  /////////////////////////////////////
  //  Key Manager Control
  /////////////////////////////////////

  mubi4_t hw_key_sel;
  logic adv_en, id_en, gen_en;
  logic wipe_key;
  internal_key_t kmac_key;
  logic op_done;
  logic init;
  logic data_valid;
  logic data_hw_en;
  logic data_sw_en;
  logic kmac_done;
  logic kmac_input_invalid;
  logic kmac_cmd_err;
  logic kmac_fsm_err;
  logic kmac_op_err;
  logic kmac_done_err;
  logic kmac_digest_valid;
  logic kmac_digest_consumed;
  logic [Shares-1:0][kmac_pkg::AppDigestW-1:0] kmac_data;
  logic [Shares-1:0][InternalKeyWidth-1:0] kmac_data_truncated;
  logic [ErrLastPos-1:0] err_code;
  logic [FaultLastPos-1:0] fault_code;
  logic unlock_after_advance;
  logic sideload_fsm_err;
  logic sideload_sel_err;
  logic key_version_vld;
  logic dest_sel_oob;
  logic slot_src_sel_oob;
  logic slot_dst_sel_oob;
  logic kdf_engine_mubi_err;

  keymgr_dpe_metadata_slot_t [NumInstHwSlot-1:0] metadata;

  // SEC_CM: METADATA.CONFIG.REGREN
  for (genvar i = 0; i < NumMaxHwSlot; i++) begin : gen_metadata_read_data
    if (i < NumInstHwSlot) begin : gen_inst_slot
      keymgr_dpe_metadata_slot_t metadata_rd;
      assign metadata_rd =
          mubi4_test_false_strict(mubi4_t'(reg2hw.metadata_read_lock.q)) ? metadata[i] : '0;

      assign hw2reg.metadata_high[i].valid.d                = metadata_rd.valid;
      assign hw2reg.metadata_high[i].exportable_policy.d    = metadata_rd.key_policy.exportable;
      assign hw2reg.metadata_high[i].retain_parent_policy.d = metadata_rd.key_policy.retain_parent;
      assign hw2reg.metadata_high[i].allow_child_policy.d   = metadata_rd.key_policy.allow_child;
      assign hw2reg.metadata_high[i].allow_keygen_policy.d  = metadata_rd.key_policy.allow_keygen;
      assign hw2reg.metadata_high[i].boot_stage.d           = metadata_rd.boot_stage;
      assign hw2reg.metadata_low[i].d                       = metadata_rd.max_key_version;
    end else begin : gen_tieoff_slot
      assign hw2reg.metadata_high[i].valid.d                = '0;
      assign hw2reg.metadata_high[i].exportable_policy.d    = '0;
      assign hw2reg.metadata_high[i].retain_parent_policy.d = '0;
      assign hw2reg.metadata_high[i].allow_child_policy.d   = '0;
      assign hw2reg.metadata_high[i].allow_keygen_policy.d  = '0;
      assign hw2reg.metadata_high[i].boot_stage.d           = '0;
      assign hw2reg.metadata_low[i].d                       = '0;
    end
  end

  for (genvar i = 0; i < Shares; i++) begin : gen_truncate_data
    assign kmac_data_truncated[i] = kmac_data[i][InternalKeyWidth-1:0];
  end

  internal_key_t root_key;
  assign root_key.key = '{creator_root_key_i.share1,
                          creator_root_key_i.share0};

  keymgr_dpe_field_entropy_t field_entropy;
  assign field_entropy.secret = field_entropy_i.secret;

  internal_key_t secondary_root_key;
  assign secondary_root_key.key = '{secondary_root_key_i.share1,
                                    secondary_root_key_i.share0};

  prim_flop_2sync # (
    .Width(1)
  ) u_key_valid_sync (
    .clk_i,
    .rst_ni,
    .d_i(creator_root_key_i.share0_valid &
         creator_root_key_i.share1_valid),
    .q_o(root_key.valid)
  );

  prim_flop_2sync # (
    .Width(1)
  ) u_secondary_key_valid_sync (
    .clk_i,
    .rst_ni,
    .d_i(secondary_root_key_i.share0_valid &
         secondary_root_key_i.share1_valid),
    .q_o(secondary_root_key.valid)
  );

  prim_flop_2sync # (
    .Width(1)
  ) u_field_entropy_valid_sync (
    .clk_i,
    .rst_ni,
    .d_i(field_entropy_i.secret_valid),
    .q_o(field_entropy.secret_valid)
  );

  keymgr_dpe_metadata_slot_t metadata_active_slot;
  logic op_start;
  assign op_start = reg2hw.start.q;
  logic invalid_advance;
  mubi4_t enforce_sw_binding_err;

  // Indicate Out-of-Bound for source / destination selection if the request matches
  // a non-instantiated slot.
  if (NumInstHwSlot < NumMaxHwSlot) begin : gen_oob_slot_selection
    assign slot_src_sel_oob = (reg2hw.control_shadowed.slot_src_sel.q >= NumInstHwSlot);
    assign slot_dst_sel_oob = (reg2hw.control_shadowed.slot_dst_sel.q >= NumInstHwSlot);
  end else begin : gen_no_oob_slot_selection
    assign slot_src_sel_oob = 1'b0;
    assign slot_dst_sel_oob = 1'b0;
  end
  keymgr_dpe_slot_idx_e slot_src_sel_trunc, slot_dst_sel_trunc;
  assign slot_src_sel_trunc =
      keymgr_dpe_slot_idx_e'(reg2hw.control_shadowed.slot_src_sel.q);
  assign slot_dst_sel_trunc =
      keymgr_dpe_slot_idx_e'(reg2hw.control_shadowed.slot_dst_sel.q);

  // SEC_CM: INTERNAL.KEY.SW_NOACCESS
  keymgr_dpe_ctrl # (
    .RndCnstKeyPerm(RndCnstKeyPerm),
    .NumInstHwSlot(NumInstHwSlot),
    .NumInstHwSlotWidth(NumInstHwSlotWidth),
    .NumBootStages(NumBootStages)
  ) u_ctrl (
    .clk_i,
    .rst_ni,
    .en_i(lc_tx_test_true_strict(lc_keymgr_en[KeymgrDpeEnCtrl])),
    .regfile_intg_err_i(regfile_intg_err),
    .shadowed_update_err_i(shadowed_update_err),
    .shadowed_storage_err_i(shadowed_storage_err),
    .reseed_cnt_err_i(reseed_cnt_err),
    .sideload_sel_err_i(sideload_sel_err),
    .sideload_fsm_err_i(sideload_fsm_err),
    .kdf_engine_mubi_err_i(kdf_engine_mubi_err),
    .prng_reseed_req_o(reseed_req),
    .prng_reseed_ack_i(reseed_ack),
    .prng_reseed_done_i(reseed_done),
    .prng_en_o(ctrl_lfsr_en),
    .entropy_i(ctrl_rand),
    .op_i(keymgr_dpe_ops_e'(reg2hw.control_shadowed.operation.q)),
    .load_root_key_lock_i(mubi4_t'(reg2hw.load_root_key_lock.q)),
    .load_secondary_root_key_lock_i(mubi4_t'(reg2hw.load_secondary_root_key_lock.q)),
    .slot_src_sel_i(slot_src_sel_trunc),
    .slot_dst_sel_i(slot_dst_sel_trunc),
    .slot_policy_i(keymgr_dpe_policy_t'(reg2hw.slot_policy)),
    .enforce_sw_binding_err_i(enforce_sw_binding_err),
    .max_key_version_i(reg2hw.max_key_ver_shadowed),
    .key_version_i(reg2hw.key_version),
    .key_version_vld_o(key_version_vld),
    .metadata_o(metadata),
    .op_start_i(op_start),
    .op_done_o(op_done),
    .init_o(init),
    .unlock_after_advance_o(unlock_after_advance),
    .status_o(hw2reg.op_status.d),
    .fault_o(fault_code),
    .error_o(err_code),
    .data_hw_en_o(data_hw_en),
    .data_sw_en_o(data_sw_en),
    .data_valid_o(data_valid),
    .working_state_o(hw2reg.working_state.d),
    .root_key_i(root_key),
    .secondary_root_key_i(secondary_root_key),
    .hw_sel_o(hw_key_sel),
    .wipe_key_o(wipe_key),
    .adv_en_o(adv_en),
    .gen_en_o(gen_en),
    .key_o(kmac_key),
    .metadata_active_slot_o(metadata_active_slot),
    .invalid_advance_o(invalid_advance),
    .kmac_done_i(kmac_done),
    .kmac_input_invalid_i(kmac_input_invalid),
    .kmac_fsm_err_i(kmac_fsm_err),
    .kmac_op_err_i(kmac_op_err),
    .kmac_done_err_i(kmac_done_err),
    .kmac_cmd_err_i(kmac_cmd_err),
    .kmac_data_i(kmac_data_truncated),
    .kmac_digest_valid_i(kmac_digest_valid),
    .kmac_digest_consumed_o(kmac_digest_consumed),
    .dest_sel_oob_i(dest_sel_oob),
    .slot_src_sel_oob_i(slot_src_sel_oob),
    .slot_dst_sel_oob_i(slot_dst_sel_oob)
  );

  assign hw2reg.start.d  = '0;
  assign hw2reg.start.de = op_done;
  // as long as operation is ongoing, capture status
  assign hw2reg.op_status.de = op_start;

  // working state is always visible
  assign hw2reg.working_state.de = 1'b1;

  logic cfg_regwen;

  // key manager registers cannot be changed once an operation starts
  keymgr_dpe_cfg_en u_cfgen (
    .clk_i,
    .rst_ni,
    .init_i(1'b1), // cfg_regwen does not care about init
    .en_i(lc_tx_test_true_strict(lc_keymgr_en[KeymgrDpeEnCfg])),
    .set_i(op_start & op_done),
    .clr_i(op_start),
    .out_o(cfg_regwen)
  );

  assign hw2reg.cfg_regwen.d = cfg_regwen;


  logic sw_binding_clr;
  logic sw_binding_regwen;
  logic slot_policy_clr;
  logic slot_policy_regwen;
  logic max_key_ver_clr;
  logic max_key_ver_regwen;

  // this is w0c
  assign sw_binding_clr = reg2hw.sw_binding_regwen.qe & ~reg2hw.sw_binding_regwen.q;
  assign slot_policy_clr = reg2hw.slot_policy_regwen.qe & ~reg2hw.slot_policy_regwen.q;
  assign max_key_ver_clr = reg2hw.max_key_ver_regwen.qe & ~reg2hw.max_key_ver_regwen.q;

  // software clears the enable
  // hardware restores it upon successful advance
  keymgr_dpe_cfg_en #(
    .NonInitClr(1'b1)  // clear has an effect regardless of init state
  ) u_sw_binding_regwen (
    .clk_i,
    .rst_ni,
    // `init` is raised only for 1 clock cycle, when FSM is loading OTP root key (UDS)
    .init_i(init),
    .en_i(lc_tx_test_true_strict(lc_keymgr_en[KeymgrDpeEnBinding])),
    .set_i(unlock_after_advance),
    .clr_i(sw_binding_clr),
    .out_o(sw_binding_regwen)
  );

  // software clears the enable
  // hardware restores it upon successful advance
  keymgr_dpe_cfg_en #(
    .NonInitClr(1'b1)  // clear has an effect regardless of init state
  ) u_slot_policy_regwen (
    .clk_i,
    .rst_ni,
    // `init` is raised only for 1 clock cycle, when FSM is loading OTP root key (UDS)
    .init_i(init),
    .en_i(lc_tx_test_true_strict(lc_keymgr_en[KeymgrDpeEnBinding])),
    .set_i(unlock_after_advance),
    .clr_i(slot_policy_clr),
    .out_o(slot_policy_regwen)
  );

  // software clears the enable
  // hardware restores it upon successful advance
  keymgr_dpe_cfg_en #(
    .NonInitClr(1'b1)  // clear has an effect regardless of init state
  ) u_max_key_ver_regwen (
    .clk_i,
    .rst_ni,
    // `init` is raised only for 1 clock cycle, when FSM is loading OTP root key (UDS)
    .init_i(init),
    .en_i(lc_tx_test_true_strict(lc_keymgr_en[KeymgrDpeEnBinding])),
    .set_i(unlock_after_advance),
    .clr_i(max_key_ver_clr),
    .out_o(max_key_ver_regwen)
  );

  assign hw2reg.sw_binding_regwen.d = sw_binding_regwen & cfg_regwen;
  assign hw2reg.slot_policy_regwen.d = slot_policy_regwen & cfg_regwen;
  assign hw2reg.max_key_ver_regwen.d = max_key_ver_regwen & cfg_regwen;
  /////////////////////////////////////
  //  Key Manager Input Construction
  /////////////////////////////////////

  // The various arrays of inputs for each operation
  logic rom_digest_vld;
  logic [2 ** DpeBootStagesWidth-1:0][DpeAdvDataWidth-1:0] adv_matrix;
  logic [2 ** DpeBootStagesWidth-1:0] adv_dvalid;
  logic [GenDataWidth-1:0] gen_in;

  // Number of times the lfsr output fits into the inputs
  localparam int GenLfsrCopies = GenDataWidth / 32;

  // input checking
  logic creator_seed_chk_vld, creator_seed_vld;
  logic owner_seed_chk_vld, owner_seed_vld;
  logic field_entropy_chk_vld;
  logic devid_vld;
  logic health_state_vld;

  // software binding
  logic [SwBindingWidth-1:0] sw_binding;
  assign sw_binding = reg2hw.sw_binding;

  // ROM_CTRL digests.
  logic [SeedWidth*NumRomDigestInputs-1:0] rom_digests;
  always_comb begin
    rom_digests = '0;
    for (int k = 0; k < NumRomDigestInputs; k++) begin
      rom_digests[SeedWidth*k +: SeedWidth] = rom_digest_i[k].data;
    end
  end

  // Consumed during the CreatorIntKey derivation
  // If the field entropy is provisioned then the secret is selected automatically.
  // Otherwise use the netlist constant `field_entropy_seed`.
  logic [SeedWidth-1:0] field_entropy_binding;
  assign field_entropy_binding = (field_entropy.secret_valid) ?
      field_entropy.secret : field_entropy_seed;

  // Consumed during the OwnerIntKey derivation
  // The values coming from the seed provider (otp_ctrl / rram_ctrl) / lc_ctrl are treated as
  // quasi-static for CDC purposes
  logic [SeedWidth-1:0] creator_seed;
  assign creator_seed = creator_seed_i.seed;

  // Consumed during the OwnerKey derivation
  logic [SeedWidth-1:0] owner_seed;
  assign owner_seed = owner_seed_i.seed;

  // A seed is only valid if its provider marks it as valid and it passes the input checks.
  assign creator_seed_vld = creator_seed_i.seed_valid & creator_seed_chk_vld;
  assign owner_seed_vld   = owner_seed_i.seed_valid & owner_seed_chk_vld;

  // If the system support only two boot stages then the creator seed is
  // consumed in BootStageCreator.
  logic [DpeAdvDataWidth-1:0] adv_data_creator;
  logic adv_data_creator_valid;
  logic [DpeAdvDataWidth-1:0] adv_data_creator_int;
  logic adv_data_creator_int_valid;
  logic [DpeAdvDataWidth-1:0] adv_data_owner_int;
  logic adv_data_owner_int_valid;
  if (NumBootStages == 2) begin : gen_adv_matrix_for_two_boot_stages
    assign adv_data_creator = DpeAdvDataWidth'({sw_binding,
                                                revision_seed,
                                                device_id_i,
                                                lc_keymgr_div_i,
                                                rom_digests,
                                                creator_seed});
    assign adv_data_creator_valid = devid_vld &
                                    health_state_vld &
                                    rom_digest_vld &
                                    creator_seed_vld;
    assign adv_data_owner_int = '0;
    assign adv_data_owner_int_valid = '0;
    assign adv_data_creator_int = '0;
    assign adv_data_creator_int_valid = '0;
  end else begin : gen_adv_matrix_for_four_boot_stages
    assign adv_data_creator = DpeAdvDataWidth'({sw_binding,
                                                device_id_i,
                                                lc_keymgr_div_i,
                                                rom_digests,
                                                revision_seed});
    assign adv_data_creator_valid = devid_vld &
                                    health_state_vld &
                                    rom_digest_vld;
    assign adv_data_creator_int = DpeAdvDataWidth'({sw_binding,
                                                    field_entropy_binding});
    assign adv_data_creator_int_valid = field_entropy_chk_vld;
    assign adv_data_owner_int = DpeAdvDataWidth'({sw_binding,
                                                  creator_seed});
    assign adv_data_owner_int_valid = creator_seed_vld;
  end

  always_comb begin : gen_adv_matrix_all
    // One default only use SW binding
    adv_matrix = {(2 ** DpeBootStagesWidth){DpeAdvDataWidth'(sw_binding)}};
    adv_dvalid = {(2 ** DpeBootStagesWidth){1'b1}};

    if ((reg2hw.control_shadowed.sw_binding_only.q == 1'b0) &&
        mubi4_test_false_strict(mubi4_t'(reg2hw.enforce_sw_binding.q))) begin
      // Assign additional hw binding value for the following bootstages:
      // - 0 = Creator
      // - 1 = CreatorInt (NumBootStages == 4 only)
      // - 2 = OwnerInt (NumBootStages == 4 only)
      // - 3 = Owner
      adv_matrix[BootStageCreator] = adv_data_creator;
      adv_dvalid[BootStageCreator] = adv_data_creator_valid;
      adv_matrix[BootStageCreatorInt] = adv_data_creator_int;
      adv_dvalid[BootStageCreatorInt] = adv_data_creator_int_valid;
      adv_matrix[BootStageOwnerInt] = adv_data_owner_int;
      adv_dvalid[BootStageOwnerInt] = adv_data_owner_int_valid;
      adv_matrix[BootStageOwner] = DpeAdvDataWidth'({sw_binding, owner_seed});
      adv_dvalid[BootStageOwner] = owner_seed_vld;
    end
  end

  // Indicates if the advance operation will consume HW binding value
  mubi4_t adv_consumes_hw_binding;
  assign adv_consumes_hw_binding = mubi4_bool_to_mubi(
      !reg2hw.control_shadowed.sw_binding_only.q &
      (metadata_active_slot.boot_stage < BootStageRuntime));

  // Raise a `invalid_op` error if `enforce_sw_binding` is active but the option
  // is not set in the control register. Only boot stages that consume HW binding
  // values are checked, as later stages use the SW binding only anyway.

  // Truth table of `enforce_sw_binding_err` (Invalid = any encoding other than True / False):
  //
  // | # | enforce_sw_... | adv_consumes_... | enforce_sw_binding_err     | mubi4_test_true_loose |
  // |---|----------------|------------------|----------------------------|-----------------------|
  // | 1 | True           | True             | True                       | 1                     |
  // | 2 | True           | False            | False                      | 0                     |
  // | 3 | True           | Invalid          | Invalid (= consumes value) | 1                     |
  // | 4 | False          | True             | False                      | 0                     |
  // | 5 | False          | False            | False                      | 0                     |
  // | 6 | False          | Invalid          | False                      | 0                     |
  // | 7 | Invalid        | True             | Invalid (= enforce value)  | 1                     |
  // | 8 | Invalid        | False            | False                      | 0                     |

  // SEC_CM: ENFORCE_SW_BINDING.CTRL.LOCK_MUBI
  assign enforce_sw_binding_err = mubi4_and_hi(
      mubi4_t'(reg2hw.enforce_sw_binding.q), adv_consumes_hw_binding);

  // Generate output operation input construction
  logic [SeedWidth-1:0] output_key;
  keymgr_dpe_key_dest_e dest_sel;
  logic [SeedWidth-1:0] dest_seed;

  assign dest_sel = keymgr_dpe_key_dest_e'(reg2hw.control_shadowed.dest_sel.q);

  always_comb begin : gen_seed_selection
    dest_seed = none_seed;
    unique case (dest_sel)
      Aes:      dest_seed = aes_seed;
      Kmac:     dest_seed = kmac_seed;
      Otbn:     dest_seed = otbn_seed;
      Hmac:     dest_seed = hmac_seed;
      default : dest_seed = none_seed;
    endcase
  end

  assign output_key = mubi4_test_true_strict(hw_key_sel) ? hard_output_seed :
                      soft_output_seed;
  assign gen_in = metadata_active_slot.valid ? {reg2hw.key_version,
                                                reg2hw.salt,
                                                dest_seed,
                                                output_key} : {GenLfsrCopies{lfsr[31:0]}};
  // Indicate if destination selection is out-of-bounds
  assign dest_sel_oob = !(dest_sel inside {None,
                                           Aes,
                                           Kmac,
                                           Otbn,
                                           Hmac});

  // General module for checking inputs
  logic key_vld;
  // SEC_CM: CONSTANTS.CONSISTENCY
  // SEC_CM: INTERSIG.CONSISTENCY
  keymgr_dpe_input_checks #(
    .KmacEnMasking(KmacEnMasking),
    .NumRomDigestInputs(NumRomDigestInputs)
  ) u_checks (
    .clk_i,
    .rst_ni,
    .rom_digest_i,
    // In keymgr_dpe, key version comparison is handled by the ctrl logic.
    .cur_max_key_version_i('0),
    .key_version_i('0),
    .creator_seed_i(creator_seed),
    .owner_seed_i(owner_seed),
    .field_entropy_i(field_entropy_binding),
    .key_i(kmac_key),
    .devid_i(device_id_i),
    .health_state_i(lc_keymgr_div_i),
    .creator_seed_vld_o(creator_seed_chk_vld),
    .owner_seed_vld_o(owner_seed_chk_vld),
    .field_entropy_vld_o(field_entropy_chk_vld),
    .devid_vld_o(devid_vld),
    .health_state_vld_o(health_state_vld),
    // In keymgr_dpe, key version comparison is handled by the ctrl logic.
    .key_version_vld_o(),
    .key_vld_o(key_vld),
    .rom_digest_vld_o(rom_digest_vld)
  );

  assign hw2reg.debug.invalid_creator_seed.d       = ~creator_seed_vld;
  assign hw2reg.debug.invalid_owner_seed.d         = ~owner_seed_vld;
  assign hw2reg.debug.invalid_dev_id.d             = ~devid_vld;
  assign hw2reg.debug.invalid_health_state.d       = ~health_state_vld;
  assign hw2reg.debug.invalid_key_version.d        = ~key_version_vld;
  assign hw2reg.debug.invalid_key.d                = ~key_vld;
  assign hw2reg.debug.invalid_digest.d             = ~rom_digest_vld;
  assign hw2reg.debug.invalid_root_key.d           = ~root_key.valid;
  assign hw2reg.debug.invalid_field_entropy.d      = ~field_entropy_chk_vld;
  assign hw2reg.debug.invalid_secondary_root_key.d = ~secondary_root_key.valid;
  assign hw2reg.debug.inactive_lc_en.d             = lc_tx_test_false_loose(
                                                       lc_keymgr_en[KeymgrDpeEnDebug]);

  // Only latch required signals to advance the bootstage during consumption.
  logic is_creator_boot_stage, is_owner_boot_stage;
  assign is_creator_boot_stage   = metadata_active_slot.boot_stage == BootStageCreator;
  assign is_owner_boot_stage     = metadata_active_slot.boot_stage == BootStageOwner;

  // dev_id, health_state and rom digest is used when boot_stage is incremented
  // from 0 (= Creator) to either 1 (= CreatorInt) in the four-stage configuration
  // or 3 (= Owner) in the two-stage configuration.
  assign hw2reg.debug.invalid_dev_id.de       = adv_en & is_creator_boot_stage;
  assign hw2reg.debug.invalid_health_state.de = adv_en & is_creator_boot_stage;
  assign hw2reg.debug.invalid_digest.de       = adv_en & is_creator_boot_stage;

  // creator_seed is consumed when boot_stage is incremented from 2 (= OwnerInt)
  // to 3 (= Owner) in the four-stage configuration, or from 0 (= Creator) to
  // 3 (= Owner) in the two-stage configuration (where CreatorInt / OwnerInt is
  // omitted).
  // field_entropy is consumed when boot_stage is incremented from 1 (= CreatorInt)
  // to 2 (= OwnerInt) in the four-stage configuration only.
  if (NumBootStages == 2) begin : gen_invalid_seed_de_for_2_boot_stages
    assign hw2reg.debug.invalid_creator_seed.de =
        adv_en & is_creator_boot_stage;
    assign hw2reg.debug.invalid_field_entropy.de = 1'b0;
  end else begin : gen_invalid_seed_de_for_4_boot_stages
    assign hw2reg.debug.invalid_creator_seed.de =
        adv_en & (metadata_active_slot.boot_stage == BootStageOwnerInt);
    assign hw2reg.debug.invalid_field_entropy.de =
        adv_en & (metadata_active_slot.boot_stage == BootStageCreatorInt);
  end

  // owner_seed is used when boot_stage is incremented from 3 (= Owner) to 4 (= Runtime).
  assign hw2reg.debug.invalid_owner_seed.de    = adv_en & is_owner_boot_stage;

  // key validity and versions are checked regardless of the boot stage, when there is an ongoing
  // operation.
  assign hw2reg.debug.invalid_key_version.de   = gen_en;
  // Only update while the KDF key interface is valid, i.e. with the real or the decoy key.
  assign hw2reg.debug.invalid_key.de           = (adv_en | gen_en) & kmac_key.valid;
  assign hw2reg.debug.inactive_lc_en.de        = 1'b1;

  // The root key is consumed by the first derivation and by an explicit SW-issued load operation.
  assign hw2reg.debug.invalid_root_key.de =
      init | (op_start & (keymgr_dpe_ops_e'(reg2hw.control_shadowed.operation.q) ==
                          OpDpeLoadRootKey));

  // The secondary root key is only consumed by an explicit SW-issued load operation.
  assign hw2reg.debug.invalid_secondary_root_key.de =
      op_start & (keymgr_dpe_ops_e'(reg2hw.control_shadowed.operation.q) ==
                  OpDpeLoadSecondaryRootKey);

  /////////////////////////////////////
  //  KMAC Control
  /////////////////////////////////////

  // Intermediate signal to multiplex either otbn or kmac as KDF
  kmac_pkg::app_req_t kmac_app_req;
  kmac_pkg::app_rsp_t kmac_app_rsp;

  // `invalid_data` only checks key and message data that goes into KMAC interface is valid.
  // It does not check the validity of the requested operation, with respect to other inputs
  // such as policy violation etc.
  // This vector is indexed by keymgr_dpe_ops_e. The OpDpeErase entry is unused, since erase
  // does not use the KMAC interface.
  // TODO(#31420): give the KMAC interface its own 3-entry index instead of reusing the legacy
  // keymgr operation encoding, and drop the dead identity-generation path.
  logic [3:0] invalid_data;
  assign invalid_data[OpDpeAdvance] = ~key_vld | invalid_advance |
                                      ~adv_dvalid[metadata_active_slot.boot_stage];
  // OpDpeErase does not use KMAC, so this is a don't-care; assign it to 0 for lint.
  assign invalid_data[OpDpeErase] = 1'b0;
  assign invalid_data[OpDpeGenSwOut] = ~key_vld | ~key_version_vld;
  assign invalid_data[OpDpeGenHwOut] = ~key_vld | ~key_version_vld;

  // Keymgr DPE does not have id generation, so assign '0 to `id_en`
  assign id_en = 1'b0;
  keymgr_dpe_kmac_if #(
    .RndCnstRandPerm(RndCnstRandPerm),
    .MaxAdvDataWidth(DpeAdvDataWidth)
  ) u_kmac_if (
    .clk_i,
    .rst_ni,
    .prng_en_o(data_lfsr_en),
    .adv_data_i(adv_matrix[metadata_active_slot.boot_stage]),
    // Keymgr DPE does not have id generation, so assign '0 to `id_data_i`
    // TODO(#384): instead of '0, assign some random netlist constant here.
    .id_data_i('0),
    .gen_data_i(gen_in),
    .inputs_invalid_i(invalid_data),
    .inputs_invalid_o(kmac_input_invalid),
    .adv_en_i(adv_en),
    .id_en_i(id_en),
    .gen_en_i(gen_en),
    .done_o(kmac_done),
    .data_o(kmac_data),
    .kmac_digest_valid_o(kmac_digest_valid),
    .kmac_digest_consumed_i(kmac_digest_consumed),
    .kmac_data_o(kmac_app_req),
    .kmac_data_i(kmac_app_rsp),
    .entropy_i(data_rand),
    .fsm_error_o(kmac_fsm_err),
    .kmac_error_o(kmac_op_err),
    .kmac_done_error_o(kmac_done_err),
    .cmd_error_o(kmac_cmd_err)
  );

  /////////////////////////////////////
  //  KDF SELECTION
  /////////////////////////////////////

  // This signal is used to prevent a reconfiguration of the kdf_engine while an operation
  // is ongoing. It latches the `reg2hw.kdf_engine_shadowed` only when no operation is
  // ongoing (cfg_regwen == 1'b1). In the trivial case of a single kdf_engine it is either
  // tied to `MuBi4False` (kmac) or `MuBi4True` (otbn) permanently.
  mubi4_t locked_kdf_selection_q;
  if (KdfEngineSel == KdfEngineBoth) begin : gen_kdf_engine_selection
    mubi4_t locked_kdf_selection_d;
    assign locked_kdf_selection_d = cfg_regwen ?
        mubi4_t'(reg2hw.kdf_engine_shadowed.q) : locked_kdf_selection_q;

    logic [MuBi4Width-1:0] locked_kdf_selection_q_raw;
    prim_flop #(
      .Width(MuBi4Width),
      .ResetValue(MuBi4Width'(MuBi4False))
    ) u_flop_kdf_selection (
      .clk_i,
      .rst_ni,
      .d_i(MuBi4Width'(locked_kdf_selection_d)),
      .q_o(locked_kdf_selection_q_raw)
    );
    assign locked_kdf_selection_q = mubi4_t'(locked_kdf_selection_q_raw);
  end else begin : gen_single_kdf_engine
    // Hardcode either `OTBN` or `KMAC` as kdf engine
    assign locked_kdf_selection_q = (KdfEngineSel == KdfEngineKmac) ? MuBi4False : MuBi4True;
    logic unused_kdf_selection_register;
    assign unused_kdf_selection_register = ^reg2hw.kdf_engine_shadowed.q;
  end

  // If the OTBN can be used as KDF (indicated by `KdfEngineSel`) then the KMAC
  // interface is muxed between the KMAC and the OTBN.
  assign kmac_app_rsp = mubi4_test_true_strict(locked_kdf_selection_q) ? otbn_app_i : kmac_app_i;
  assign kmac_app_o   = mubi4_test_true_strict(locked_kdf_selection_q) ?
      kmac_pkg::APP_REQ_DEFAULT : kmac_app_req;
  assign otbn_app_o   = mubi4_test_true_strict(locked_kdf_selection_q) ?
      kmac_app_req : kmac_pkg::APP_REQ_DEFAULT;

  // The `otbn_sensitive_key_o` is true if:
  // - `locked_kdf_selection_q` indicates OTBN as KDF
  // - The sideload interface provides an internal key to the KDF (kmac_key.valid)
  // SEC_CM: INTERNAL.KEY.SW_NOACCESS
  assign otbn_sensitive_key_o = KdfEngineSel inside {KdfEngineOtbn, KdfEngineBoth} ?
      mubi4_and_hi(locked_kdf_selection_q, mubi4_bool_to_mubi(kmac_key.valid)) : MuBi4False;

  // The `kmac_sensitive_key_o` is true if:
  // - `locked_kdf_selection_q` indicates KMAC as KDF
  // - The sideload interface provides an internal key to the KDF (kmac_key.valid)
  // SEC_CM: INTERNAL.KEY.SW_NOACCESS
  mubi4_t locked_kdf_selection_nq;
  assign locked_kdf_selection_nq = mubi4_t'(~locked_kdf_selection_q);
  assign kmac_sensitive_key_o = KdfEngineSel inside {KdfEngineKmac, KdfEngineBoth} ?
      mubi4_and_hi(locked_kdf_selection_nq, mubi4_bool_to_mubi(kmac_key.valid)) : MuBi4False;

  // Verify mubi signal is correctly encoded
  // SEC_CM: KDF_ENGINE.CTRL.MUBI
  assign kdf_engine_mubi_err = mubi4_test_invalid(locked_kdf_selection_q);

  /////////////////////////////////////
  //  Side load key storage
  /////////////////////////////////////
  // SEC_CM: HW.KEY.SW_NOACCESS
  keymgr_dpe_sideload_key_ctrl u_sideload_ctrl (
    .clk_i,
    .rst_ni,
    .init_i(init),
    .entropy_i(data_rand),
    .clr_key_i(keymgr_dpe_sideload_clr_e'(reg2hw.sideload_clear.q)),
    .wipe_key_i(wipe_key),
    .dest_sel_i(dest_sel),
    .hw_key_sel_i(hw_key_sel),
    .otbn_as_kdf_engine_i(locked_kdf_selection_q),
    // SEC_CM: OUTPUT_KEYS.CTRL.REDUN
    .data_en_i(data_hw_en),
    .data_valid_i(data_valid),
    .key_i(kmac_key),
    .data_i(kmac_data),
    .prng_en_o(sideload_lfsr_en),
    .aes_key_o,
    .otbn_key_o,
    .hmac_key_o,
    .kmac_key_o,
    .sideload_sel_err_o(sideload_sel_err),
    .fsm_err_o(sideload_fsm_err)
  );

  for (genvar i = 0; i < NumOutReg; i++) begin : gen_sw_assigns

    mubi4_t [1:0] hw_key_sel_buf;
    prim_mubi4_sync #(
      .NumCopies(2),
      .AsyncOn(0)
    ) u_mubi_buf (
      .clk_i,
      .rst_ni,
      .mubi_i(hw_key_sel),
      .mubi_o(hw_key_sel_buf)
    );

    // SEC_CM: OUTPUT_KEYS.CTRL.REDUN
    prim_sec_anchor_buf #(
     .Width(top_pkg::TL_DW)
    ) u_prim_buf_share0_d (
      .in_i(~data_sw_en | wipe_key ? data_rand[0] :
                                     kmac_data[0][i*top_pkg::TL_DW +: top_pkg::TL_DW]),
      .out_o(hw2reg.sw_share0_output[i].d)
    );

    prim_sec_anchor_buf #(
     .Width(top_pkg::TL_DW)
    ) u_prim_buf_share1_d (
      .in_i(~data_sw_en | wipe_key ? data_rand[1] :
                                     kmac_data[1][i*top_pkg::TL_DW +: top_pkg::TL_DW]),
      .out_o(hw2reg.sw_share1_output[i].d)
    );

    prim_sec_anchor_buf #(
     .Width(1)
    ) u_prim_buf_share0_de (
      .in_i(wipe_key | data_valid & mubi4_test_false_strict(hw_key_sel_buf[0])),
      .out_o(hw2reg.sw_share0_output[i].de)
    );

    prim_sec_anchor_buf #(
     .Width(1)
    ) u_prim_buf_share1_de (
      .in_i(wipe_key | data_valid & mubi4_test_false_strict(hw_key_sel_buf[1])),
      .out_o(hw2reg.sw_share1_output[i].de)
    );
  end

  /////////////////////////////////////
  //  Alerts and Interrupts
  /////////////////////////////////////

  prim_intr_hw #(.Width(1)) u_intr_op_done (
    .clk_i,
    .rst_ni,
    .event_intr_i           (op_done),
    .reg2hw_intr_enable_q_i (reg2hw.intr_enable.q),
    .reg2hw_intr_test_q_i   (reg2hw.intr_test.q),
    .reg2hw_intr_test_qe_i  (reg2hw.intr_test.qe),
    .reg2hw_intr_state_q_i  (reg2hw.intr_state.q),
    .hw2reg_intr_state_de_o (hw2reg.intr_state.de),
    .hw2reg_intr_state_d_o  (hw2reg.intr_state.d),
    .intr_o                 (intr_op_done_o)
  );

  assign hw2reg.err_code.invalid_op.d             = 1'b1;
  assign hw2reg.err_code.invalid_kmac_input.d     = 1'b1;
  assign hw2reg.err_code.invalid_shadow_update.d  = 1'b1;
  assign hw2reg.err_code.invalid_op.de            = err_code[ErrInvalidOp];
  assign hw2reg.err_code.invalid_kmac_input.de    = err_code[ErrInvalidIn];
  assign hw2reg.err_code.invalid_shadow_update.de = err_code[ErrShadowUpdate];

  assign hw2reg.fault_status.cmd.de           = fault_code[FaultKmacCmd];
  assign hw2reg.fault_status.kmac_fsm.de      = fault_code[FaultKmacFsm];
  assign hw2reg.fault_status.kmac_op.de       = fault_code[FaultKmacOp];
  assign hw2reg.fault_status.kmac_done.de     = fault_code[FaultKmacDone];
  assign hw2reg.fault_status.kmac_out.de      = fault_code[FaultKmacOut];
  assign hw2reg.fault_status.regfile_intg.de  = fault_code[FaultRegIntg];
  assign hw2reg.fault_status.shadow.de        = fault_code[FaultShadow];
  assign hw2reg.fault_status.ctrl_fsm_intg.de = fault_code[FaultCtrlFsm];
  assign hw2reg.fault_status.ctrl_fsm_chk.de  = fault_code[FaultCtrlFsmChk];
  assign hw2reg.fault_status.ctrl_fsm_cnt.de  = fault_code[FaultCtrlCnt];
  assign hw2reg.fault_status.reseed_cnt.de    = fault_code[FaultReseedCnt];
  assign hw2reg.fault_status.side_ctrl_fsm.de = fault_code[FaultSideFsm];
  assign hw2reg.fault_status.side_ctrl_sel.de = fault_code[FaultSideSel];
  assign hw2reg.fault_status.slot_ecc.de      = fault_code[FaultSlotEcc];
  assign hw2reg.fault_status.slot_update.de   = fault_code[FaultSlotUpdate];
  assign hw2reg.fault_status.cmd.d            = 1'b1;
  assign hw2reg.fault_status.kmac_fsm.d       = 1'b1;
  assign hw2reg.fault_status.kmac_done.d      = 1'b1;
  assign hw2reg.fault_status.kmac_op.d        = 1'b1;
  assign hw2reg.fault_status.kmac_out.d       = 1'b1;
  assign hw2reg.fault_status.regfile_intg.d   = 1'b1;
  assign hw2reg.fault_status.shadow.d         = 1'b1;
  assign hw2reg.fault_status.ctrl_fsm_intg.d  = 1'b1;
  assign hw2reg.fault_status.ctrl_fsm_chk.d   = 1'b1;
  assign hw2reg.fault_status.ctrl_fsm_cnt.d   = 1'b1;
  assign hw2reg.fault_status.reseed_cnt.d     = 1'b1;
  assign hw2reg.fault_status.side_ctrl_fsm.d  = 1'b1;
  assign hw2reg.fault_status.side_ctrl_sel.d  = 1'b1;
  assign hw2reg.fault_status.slot_ecc.d       = 1'b1;
  assign hw2reg.fault_status.slot_update.d    = 1'b1;

  // There are two types of alerts
  // - alerts for hardware errors, these could not have been generated by software.
  // - alerts for errors that may have been generated by software.

  logic fault_errs, fault_err_req_q, fault_err_req_d, fault_err_ack;
  logic op_errs, op_err_req_q, op_err_req_d, op_err_ack;

  // Fault status can happen independently of any operation
  assign fault_errs = |reg2hw.fault_status;

  assign fault_err_req_d = fault_errs    ? 1'b1 :
                           fault_err_ack ? 1'b0 : fault_err_req_q;

  assign op_errs = |err_code;
  assign op_err_req_d = op_errs    ? 1'b1 :
                        op_err_ack ? 1'b0 : op_err_req_q;

  always_ff @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni) begin
      fault_err_req_q <= '0;
      op_err_req_q <= '0;
    end else begin
      fault_err_req_q <= fault_err_req_d;
      op_err_req_q <= op_err_req_d;
    end
  end

  logic fault_alert_test;
  assign fault_alert_test = reg2hw.alert_test.fatal_fault_err.q &
                            reg2hw.alert_test.fatal_fault_err.qe;
  prim_alert_sender #(
    .AsyncOn(AlertAsyncOn[1]),
    .SkewCycles(AlertSkewCycles),
    .IsFatal(1)
  ) u_fault_alert (
    .clk_i,
    .rst_ni,
    .alert_test_i(fault_alert_test),
    .alert_req_i(fault_err_req_q),
    .alert_ack_o(fault_err_ack),
    .alert_state_o(),
    .alert_rx_i(alert_rx_i[1]),
    .alert_tx_o(alert_tx_o[1])
  );

  logic op_err_alert_test;
  assign op_err_alert_test = reg2hw.alert_test.recov_operation_err.q &
                             reg2hw.alert_test.recov_operation_err.qe;
  prim_alert_sender #(
    .AsyncOn(AlertAsyncOn[0]),
    .SkewCycles(AlertSkewCycles),
    .IsFatal(0)
  ) u_op_err_alert (
    .clk_i,
    .rst_ni,
    .alert_test_i(op_err_alert_test),
    .alert_req_i(op_err_req_q),
    .alert_ack_o(op_err_ack),
    .alert_state_o(),
    .alert_rx_i(alert_rx_i[0]),
    .alert_tx_o(alert_tx_o[0])
  );

  // known asserts
  `ASSERT_KNOWN(TlDValidKnownO_A, tl_o.d_valid)
  `ASSERT_KNOWN(TlAReadyKnownO_A, tl_o.a_ready)
  `ASSERT_KNOWN(IntrKnownO_A, intr_op_done_o)
  `ASSERT_KNOWN(EdnReqKnownO_A, edn_o)
  `ASSERT_KNOWN(AlertKnownO_A, alert_tx_o)

  `ASSERT_KNOWN(AesKeyKnownO_A,  aes_key_o)
  `ASSERT_KNOWN(KmacKeyKnownO_A, kmac_key_o)
  `ASSERT_KNOWN(HmacKeyKnownO_A, hmac_key_o)
  `ASSERT_KNOWN(OtbnKeyKnownO_A, otbn_key_o)
  `ASSERT_KNOWN(KmacAppKnownO_A, kmac_app_o)
  `ASSERT_KNOWN(OtbnAppKnownO_A, otbn_app_o)
  `ASSERT_KNOWN(OtbnSensitiveKeyKnownO_A, otbn_sensitive_key_o)
  `ASSERT_KNOWN(KmacSensitiveKeyKnownO_A, kmac_sensitive_key_o)

  // Verify the sensitive key indicator for both KMAC and OTBN
  `ASSERT(KmacSensitiveKeyWhenInternalKey_A,
          kmac_key.valid && mubi4_test_false_strict(locked_kdf_selection_q) |->
          kmac_sensitive_key_o == MuBi4True)
  `ASSERT(KmacSensitiveKeyFalseWhenNoInternalKey_A,
          !kmac_key.valid || mubi4_test_true_loose(locked_kdf_selection_q) |->
          kmac_sensitive_key_o == MuBi4False)
  `ASSERT(OtbnSensitiveKeyWhenInternalKey_A,
          kmac_key.valid && mubi4_test_true_strict(locked_kdf_selection_q) |->
          otbn_sensitive_key_o == MuBi4True)
  `ASSERT(OtbnSensitiveKeyFalseWhenNoInternalKey_A,
          !kmac_key.valid || mubi4_test_false_loose(locked_kdf_selection_q) |->
          otbn_sensitive_key_o == MuBi4False)

  // kmac parameter consistency
  // Both modules must be consistent with regards to masking assumptions
  logic unused_kmac_en_masking;
  assign unused_kmac_en_masking = kmac_en_masking_i;

  // We are passing all metadata from ctrl to main module in its original struct for simplicity
  // so `key_policy` and `max_key_version` fields are not really used.
  keymgr_dpe_policy_t unused_active_policy;
  logic [KeyVersionWidth-1:0] unused_active_key_version;
  assign unused_active_policy = metadata_active_slot.key_policy;
  assign unused_active_key_version = metadata_active_slot.max_key_version;

  // Verify the kdf engine selection parameter
  `ASSERT_INIT(InvalidKdfEngineSelection_A,
      KdfEngineSel inside {KdfEngineKmac, KdfEngineOtbn, KdfEngineBoth})

  // Verify supported number of boot stage
  `ASSERT_INIT(InvalidNumOfBootStage_A, NumBootStages inside {2, 4})

  // Verify the metadata do not exceed the width of the sw registers
  `ASSERT_INIT(MetadataExceedSwReg_A, $bits(keymgr_dpe_metadata_slot_t) <= 2*top_pkg::TL_DW)

  // Verify the SW output registers do not exceed the width of the KDF digest
  `ASSERT_INIT(SwOutFitsInDigest_A, NumOutReg * top_pkg::TL_DW <= kmac_pkg::AppDigestW)

  // Verify the number of instanciated HW slots
  `ASSERT_INIT(InvalidNumHwSlot_A, NumInstHwSlot <= NumMaxHwSlot)
  // Only a power-of-two for the NumInstHwSlot is supported
  `ASSERT_INIT(NumInstHwSlotPowerOfTwo_A, (NumInstHwSlot & (NumInstHwSlot - 1)) == 0)

  `ASSERT_INIT_NET(KmacMaskCheck_A, KmacEnMasking == kmac_en_masking_i)

  // Ensure all parameters are consistent
  `ASSERT_INIT(FaultCntMatch_A, FaultLastPos == AsyncFaultLastIdx + SyncFaultLastIdx)
  `ASSERT_INIT(ErrCntMatch_A, ErrLastPos == AsyncErrLastIdx + SyncErrLastIdx)

  // the code below is not meant to be synthesized,
  // but it is intended to be used in simulation and FPV
`ifndef SYNTHESIS
  // Check that the supplied permutations are valid.
  logic [RandWidth-1:0] rand_perm_test, unused_rand_perm_test;
  initial begin : p_rand_perm_check
    rand_perm_test = '0;
    for (int k = 0; k < RandWidth; k++) begin
      rand_perm_test[RndCnstRandPerm[k]] = 1'b1;
    end
    unused_rand_perm_test = rand_perm_test;
    // All bit positions must be marked with 1.
    `ASSERT_I(RandPermutationCheck_A, &rand_perm_test)
  end

  logic [MinSharedDigestWidth-1:0] key_perm_test, unused_key_perm_test;
  initial begin : p_key_perm_check
    key_perm_test = '0;
    for (int k = 0; k < MinSharedDigestWidth; k++) begin
      key_perm_test[RndCnstKeyPerm[k]] = 1'b1;
    end
    unused_key_perm_test = key_perm_test;
    // All bit positions must be marked with 1.
    `ASSERT_I(KeyPermutationCheck_A, &key_perm_test)
  end
`endif

  `ASSERT_PRIM_COUNT_ERROR_TRIGGER_ALERT(CtrlCntSlotAlertCheck_A, u_ctrl.u_slot_cnt,
                                         alert_tx_o[1])
  `ASSERT_PRIM_COUNT_ERROR_TRIGGER_ALERT(CtrlCntFieldAlertCheck_A, u_ctrl.u_field_cnt,
                                         alert_tx_o[1])
  `ASSERT_PRIM_COUNT_ERROR_TRIGGER_ALERT(KmacIfCntAlertCheck_A, u_kmac_if.u_cnt, alert_tx_o[1])
  `ASSERT_PRIM_COUNT_ERROR_TRIGGER_ALERT(ReseedCtrlCntAlertCheck_A, u_reseed_ctrl.u_reseed_cnt,
                                         alert_tx_o[1])
  `ASSERT_PRIM_FSM_ERROR_TRIGGER_ALERT(CtrlMainFsmCheck_A, u_ctrl.u_state_regs, alert_tx_o[1])
  `ASSERT_PRIM_FSM_ERROR_TRIGGER_ALERT(CtrlDataFsmCheck_A,
      u_ctrl.u_data_en.u_state_regs, alert_tx_o[1])
  `ASSERT_PRIM_FSM_ERROR_TRIGGER_ALERT(CtrlOpFsmCheck_A,
      u_ctrl.u_op_state.u_state_regs, alert_tx_o[1])
  `ASSERT_PRIM_FSM_ERROR_TRIGGER_ALERT(KmacIfFsmCheck_A, u_kmac_if.u_state_regs, alert_tx_o[1])
  `ASSERT_PRIM_FSM_ERROR_TRIGGER_ALERT(SideloadCtrlFsmCheck_A,
      u_sideload_ctrl.u_state_regs, alert_tx_o[1])

  // Alert assertions for reg_we onehot check
  `ASSERT_PRIM_REG_WE_ONEHOT_ERROR_TRIGGER_ALERT(RegWeOnehotCheck_A, u_reg, alert_tx_o[1])
endmodule // keymgr_dpe
