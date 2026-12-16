// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
//
// Key manager top level
//

`include "prim_assert.sv"

module keymgr_dpe_ctrl
  import keymgr_dpe_pkg::*;
  import keymgr_dpe_reg_pkg::*;
  import prim_mubi_pkg::mubi4_test_true_loose, prim_mubi_pkg::mubi4_t;
// TODO(#384): Bring back KmacEnMasking parameter
#(
  // Permutation selecting the bits of key share 0 that are verified after a slot write
  parameter key_perm_t RndCnstKeyPerm = RndCnstKeyPermDefault,
  // Number of instantiated HW slots
  parameter int unsigned NumInstHwSlot = 4,
  parameter int unsigned NumInstHwSlotWidth = 2,
  // Number of available boot stages
  parameter int unsigned NumBootStages = 4
) (
  input clk_i,
  input rst_ni,

  // lifecycle enforcement
  // SEC_CM: CTRL.FSM.GLOBAL_ESC
  input en_i,

  // faults that can occur outside of operations
  input regfile_intg_err_i,
  input shadowed_update_err_i,
  input shadowed_storage_err_i,
  input reseed_cnt_err_i,
  input sideload_sel_err_i,
  input sideload_fsm_err_i,
  input kdf_engine_mubi_err_i,

  // Software interface
  input op_start_i,
  input keymgr_dpe_ops_e op_i,
  input mubi4_t load_root_key_lock_i,
  input mubi4_t load_secondary_root_key_lock_i,
  input [NumInstHwSlotWidth-1:0] slot_src_sel_i,
  input [NumInstHwSlotWidth-1:0] slot_dst_sel_i,
  input keymgr_dpe_policy_t slot_policy_i,
  input mubi4_t enforce_sw_binding_err_i,
   // `max_key_version_i` is stored during advance to be compared with `key_version_i` during
   // generate calls
  input [KeyVersionWidth-1:0] max_key_version_i,
  input [KeyVersionWidth-1:0] key_version_i,
  output key_version_vld_o,
  output keymgr_dpe_metadata_slot_t [NumInstHwSlot-1:0] metadata_o,

  output logic op_done_o,
  output keymgr_dpe_op_status_e status_o,
  output logic [ErrLastPos-1:0] error_o,
  output logic [FaultLastPos-1:0] fault_o,
  output logic data_hw_en_o,
  output logic data_sw_en_o,
  // `data_valid_o` gates:
  // (1) write requests to SW_OUTPUT key registers
  // (2) write requests to sideload ports
  output logic data_valid_o,
  output logic wipe_key_o,
  output keymgr_dpe_exposed_working_state_e working_state_o,
  output logic unlock_after_advance_o,
  output logic init_o,

  // Data input
  input internal_key_t root_key_i,
  input internal_key_t secondary_root_key_i,
  // `hw_sel_o == 1` indicates whether the generated key output
  // goes to sideload port. The safe default here is software CSR key.
  output mubi4_t hw_sel_o,

  // KMAC ctrl interface
  output logic adv_en_o,
  output logic gen_en_o,
  output internal_key_t key_o,
  output keymgr_dpe_metadata_slot_t metadata_active_slot_o,
  output logic invalid_advance_o,

  input logic kmac_done_i,
  input logic kmac_input_invalid_i, // asserted when selected data fails criteria check
  input logic kmac_fsm_err_i,       // asserted when kmac fsm reaches unexpected state
  input logic kmac_op_err_i,        // asserted when kmac itself reports an error
  input logic kmac_done_err_i,      // asserted when kmac unexpectedly toggles done
  input logic kmac_cmd_err_i,       // asserted when more than one command given to kmac

  // Digest provided by the kmac
  input logic [Shares-1:0][InternalKeyWidth-1:0] kmac_data_i,
  input logic kmac_digest_valid_i,
  output logic kmac_digest_consumed_o,

  // prng control interface
  input [Shares-1:0][RandWidth-1:0] entropy_i,
  input prng_reseed_done_i,
  input prng_reseed_ack_i,
  output logic prng_reseed_req_o,
  output logic prng_en_o,

  // Out-of-bound checks
  input logic dest_sel_oob_i,
  input logic slot_src_sel_oob_i,
  input logic slot_dst_sel_oob_i
);

  localparam int EntropyWidth = LfsrWidth / 2;
  localparam int EntropyRounds = InternalKeyWidth / EntropyWidth;
  localparam int EntropyRndWidth = prim_util_pkg::vbits(EntropyRounds);

  keymgr_dpe_working_state_e state_q, state_d;
  // TODO(#384): Revisit SW-visible state mapping
  always_comb begin
    unique case (state_q)
      StCtrlDpeReset,
      StCtrlDpeEntropyReseed,
      StCtrlDpeRandom,
      StCtrlDpeRootKey:   working_state_o = StWorkDpeReset;

      StCtrlDpeAvailable: working_state_o = StWorkDpeAvailable;

      StCtrlDpeWipe,
      StCtrlDpeDisabling,
      StCtrlDpeDisabled:  working_state_o = StWorkDpeDisabled;

      default:            working_state_o = StWorkDpeInvalid;
    endcase
  end

  logic [EntropyRndWidth-1:0] cnt_field_sel;
  logic [NumInstHwSlotWidth-1:0] cnt_slot_sel;

  keymgr_dpe_slot_t [NumInstHwSlot-1:0] key_slots_q;
  keymgr_dpe_slot_t [NumInstHwSlot-1:0] key_slots_d;
  keymgr_dpe_slot_t active_key_slot;
  keymgr_dpe_metadata_slot_t active_metadata_stable_d, active_metadata_stable_q;

  // error conditions
  logic invalid_kmac_out;
  logic invalid_op;
  logic [1:0] cnt_err;
  // states fall out of sparsely encoded range
  logic state_intg_err_q, state_intg_err_d;

  // Shorthand variable to consider both HW key gen and SW key gen
  logic gen_key_op;
  assign gen_key_op = (op_i == OpDpeGenSwOut) | (op_i == OpDpeGenHwOut);

  ///////////////////////////
  //  interaction between software and main fsm
  ///////////////////////////
  logic advance_cmd;
  logic disable_cmd;
  logic gen_hw_key_cmd;

  assign advance_cmd    = op_start_i & (op_i == OpDpeAdvance)  & en_i;
  assign gen_hw_key_cmd = op_start_i & (op_i == OpDpeGenHwOut) & en_i;
  assign disable_cmd    = op_start_i & (op_i == OpDpeDisable)  & en_i;

  // Forward all metadata to the sw register
  for (genvar i = 0; i < NumInstHwSlot; i++) begin : gen_metadata_output
    assign metadata_o[i] = extract_metadata_from_slot(key_slots_q[i]);
  end

  ///////////////////////////
  //  interaction between main control fsm and operation fsm
  ///////////////////////////

  // req/ack interface with op handling fsm
  logic op_req;
  logic op_ack;
  logic op_update;
  logic op_busy;
  logic fsm_at_disabled;
  logic fsm_at_invalid;

  logic adv_req, gen_req, erase_req, dis_req, load_req, load_secondary_req;
  assign adv_req            = op_req & (op_i == OpDpeAdvance);
  assign gen_req            = op_req & gen_key_op;
  assign erase_req          = op_req & (op_i == OpDpeErase);
  assign dis_req            = op_req & (op_i == OpDpeDisable);
  assign load_req           = op_req & (op_i == OpDpeLoadRootKey);
  assign load_secondary_req = op_req & (op_i == OpDpeLoadSecondaryRootKey);

  ///////////////////////////
  //  interaction between operation fsm and software
  ///////////////////////////
  // categories of keymgr errors
  logic [SyncErrLastIdx-1:0] sync_err;
  logic [SyncFaultLastIdx-1:0] sync_fault;
  logic [AsyncFaultLastIdx-1:0] async_fault;
  logic [Shares-1:0] digest_check_q;

  logic op_err;
  logic op_fault_err;

  // Unlock `SW_BINDING`, `SLOT_POLICY` and `MAX_KEY_VERSION` registers after successful advance
  assign unlock_after_advance_o = adv_req & op_ack & ~(op_err | op_fault_err);

  // error definition
  // check incoming kmac data validity but delay the validation by one cycle to avoid leaking the
  // digest through combinational leakage.
  for (genvar i = 0; i < Shares; i++) begin : gen_check_kdf_digest
    always_ff @(posedge clk_i or negedge rst_ni) begin
      if (!rst_ni) begin
        digest_check_q[i] <= '0;
      end else begin
        digest_check_q[i] <= ~valid_key_chk(kmac_data_i[i]);
      end
    end
  end

  // Only check during the periods when there is actual kmac output.
  assign invalid_kmac_out = (op_update | op_ack) & kmac_digest_valid_i & (|digest_check_q);

  // async errors have nothing to do with the operation and thus should not
  // impact operation results.
  assign op_err = |sync_err;

  assign op_fault_err = |{sync_fault, async_fault};

  // Follow the register interface until a advance operation starts
  // SEC_CM: DST_ADDRESS.CTRL.REDUN
  logic [NumInstHwSlotWidth-1:0] slot_dst_sel_verify_q, slot_dst_sel_verify_d;
  assign slot_dst_sel_verify_d = adv_req ? slot_dst_sel_verify_q : slot_dst_sel_i;

  always_ff @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni) begin
      slot_dst_sel_verify_q <= '0;
    end else begin
      slot_dst_sel_verify_q <= slot_dst_sel_verify_d;
    end
  end

  ///////////////////////////
  //  key update controls
  ///////////////////////////

  // update select can come from both main and operation fsm's
  keymgr_dpe_key_update_e update_sel, op_update_sel;

  // req from main control fsm to key update controls
  logic wipe_req;
  logic random_req;
  logic random_ack;
  logic erase_ongoing;
  logic write_kmac_digest;
  logic verify_slot;
  logic wait_for_kmac_digest;
  logic stall_kmac_digest;

  // wipe and initialize take precedence
  assign update_sel = wipe_req                         ? SlotWipeAll        :
                      (state_q == StCtrlDpeRandom)     ? SlotRandomizeAll   :
                      init_o & en_i & root_key_i.valid ? SlotLoadRoot       : op_update_sel;

  // operations fsm update precedence
  // when in invalid state, always update.
  // when in disabled state, always update unless a fault is encountered.
  // op_update marks the clock cycles in which the op FSM updates a slot, e.g. the erase of the
  // parent and the store of the child during an advance.
  assign op_update_sel = op_update & op_fault_err                ? SlotWipeAll           :
                         op_update & dis_req                     ? SlotWipeInternalOnly  :
                         op_update & (op_err | fsm_at_disabled)  ? SlotUpdateIdle        :
                         op_update & adv_req & write_kmac_digest ? SlotLoadFromKmac      :
                         op_update & load_req                    ? SlotLoadRoot          :
                         op_update & load_secondary_req          ? SlotLoadSecondaryRoot :
                         op_update & erase_ongoing               ? SlotErase             :
                         SlotUpdateIdle;

  ///////////////////////////
  //  interaction between main fsm and prng
  ///////////////////////////

  // Upon entering StCtrlDisabled or StCtrlInvalid, the PRNG is kept advancing until it has been
  // reseeded twice (through the reseeding mechanism inside keymgr_dpe_reseed_ctrl.sv).
  logic [1:0] prng_en_dis_inv_d, prng_en_dis_inv_q;
  logic prng_en_dis_inv_set;

  assign prng_en_dis_inv_d =
      prng_en_dis_inv_set ? 2'b11 :
      prng_reseed_done_i  ? {1'b0, prng_en_dis_inv_q[1]} : prng_en_dis_inv_q;

  always_ff @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni) begin
      prng_en_dis_inv_q <= '0;
    end else begin
      prng_en_dis_inv_q <= prng_en_dis_inv_d;
    end
  end

  assign prng_en_o = random_req | wipe_req | erase_ongoing | prng_en_dis_inv_q[0];

  //////////////////////////
  // ECC Encoding
  //////////////////////////

  // The ECC includes the slot metadata and the slot index (address infection),
  // which can detect reading a slot through the wrong index.
  localparam int unsigned SecDecMetaDataWidth = 57;
  localparam int unsigned SecDecMetaEccWidth = 7;
  typedef logic [SecDecMetaEccWidth-1:0] ecc_t;

  logic [SecDecMetaDataWidth-1:0] metadata_sel_slot;
  ecc_t                           ecc_selected_slot;
  ecc_t [NumInstHwSlot-1:0]       ecc_metadata_q, ecc_metadata_d;

  // Assign the slot index and the metadata of the destination slot for the ECC calculation.
  assign metadata_sel_slot = SecDecMetaDataWidth'(
      {slot_dst_sel_i, extract_metadata_from_slot(key_slots_d[slot_dst_sel_i])});

  // Encode the metadata from the selected slot
  // The data part of the encoder output is stripped, only the ECC bits remain.
  logic [SecDecMetaDataWidth-1:0] unused_meta_data;
  prim_secded_inv_64_57_enc u_ecc_enc (
    .data_i(metadata_sel_slot),
    .data_o({ecc_selected_slot, unused_meta_data})
  );

  // Calculate the ECC if the slot is updated
  always_comb begin
    ecc_metadata_d = ecc_metadata_q;

    unique case (update_sel)

      // Only used at boot before any slot is valid. Invalid slots are not ECC-checked, so
      // all entries are simply cleared.
      SlotRandomizeAll: begin
        ecc_metadata_d = '0;
      end

      // The only updates that write valid content into the selected slot.
      // ECC is written in the same cycle and embeds `slot_dst_sel_i` (address infection).
      SlotLoadRoot,
      SlotLoadSecondaryRoot,
      SlotLoadFromKmac: begin
        ecc_metadata_d[slot_dst_sel_verify_q] = ecc_selected_slot;
      end

      // Erased slot is invalid and thus not ECC-checked. A later load writes a fresh ECC.
      SlotErase: begin
        ecc_metadata_d[slot_dst_sel_verify_q] = '0;
      end

      // All slots are invalidated and the FSM ends in Disabled/Invalid, so no slot is ever
      // ECC-checked again.
      SlotWipeAll,
      SlotWipeInternalOnly: begin
        ecc_metadata_d = '0;
      end

      default:;
    endcase // unique case (update_sel)
  end

  // SEC_CM: CTRL.KEY.INTEGRITY
  always_ff @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni) begin
      ecc_metadata_q <= '0;
    end else begin
      ecc_metadata_q <= ecc_metadata_d;
    end
  end

  //////////////////////////
  // ECC Decoding
  //////////////////////////

  logic [1:0]                     ecc_error_decode;
  logic                           ecc_error;
  logic [SecDecMetaDataWidth-1:0] ecc_eval_meta_data;

  // Assign the metadata from the selected source slot
  assign ecc_eval_meta_data = SecDecMetaDataWidth'(
      {slot_src_sel_i, active_metadata_stable_d});

  // Decode the metadata ecc
  prim_secded_inv_64_57_dec u_ecc_dec (
    .data_i({ecc_metadata_q[slot_src_sel_i], ecc_eval_meta_data}),
    .data_o(),
    .syndrome_o(),
    .err_o(ecc_error_decode)
  );

  // Only raise the ECC error if the slot is valid and the key is applied to
  // the kdf engine
  assign ecc_error = (|ecc_error_decode) && active_key_slot.valid && key_o.valid;

  //////////////////////////
  // Main Control FSM
  //////////////////////////

  always_ff @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni) begin
      state_intg_err_q <= '0;
    end else begin
      state_intg_err_q <= state_intg_err_d;
    end
  end

  // The key released from this ctrl interface is MUXed in sideload_ctrl. The
  // following bit decides whether the slot secret or sideload key is used to
  // drive KMAC key interface.
  assign key_o.valid = (adv_req || gen_req) && wait_for_kmac_digest;

  // If requested operation is invalid or does not need the key, then pass
  // random data to sideload ctrl interface. The real key is only released
  // until the digest from the kdf engine arrives.
  logic release_real_key;
  assign release_real_key = active_key_slot.valid && !invalid_op &&
                            (adv_req || gen_req) && wait_for_kmac_digest;
  for (genvar i = 0; i < Shares; i++) begin : gen_key_out_assign
    assign key_o.key[i] = release_real_key ?
                          active_key_slot.key[i] :
                          {EntropyRounds{entropy_i[i]}};
  end

  always_ff @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni) begin
      // TODO(#384): Check writing '0 to policy bits is OK
      key_slots_q <= '0;
    end else begin
      key_slots_q <= key_slots_d;
    end
  end

  keymgr_dpe_policy_t active_slot_policy;
  assign active_key_slot        = key_slots_q[slot_src_sel_i];
  assign active_slot_policy     = active_metadata_stable_d.key_policy;

  // Never write a KDF digest that failed the share check
  assign data_valid_o = op_ack & gen_key_op & ~invalid_op & ~(|digest_check_q);
  assign wipe_key_o = update_sel == SlotWipeAll;

  // Determine the boot stage for the next DPE context derivation.
  // If there are only two boot stages, BootStageCreatorInt and BootStageOwnerInt will be omitted
  keymgr_dpe_boot_stage_e next_boot_stage;
  if (NumBootStages == 2) begin : gen_two_boot_stage
    assign next_boot_stage =
        (active_metadata_stable_d.boot_stage == BootStageCreator) ? BootStageOwner :
        BootStageRuntime;
  end else begin : gen_four_boot_stage
    assign next_boot_stage =
        (active_metadata_stable_d.boot_stage == BootStageCreator) ? BootStageCreatorInt :
        (active_metadata_stable_d.boot_stage == BootStageCreatorInt) ? BootStageOwnerInt :
        (active_metadata_stable_d.boot_stage == BootStageOwnerInt) ? BootStageOwner :
        BootStageRuntime;
  end

  /////////////////////////
  // Keymgr slots MUX
  /////////////////////////

  logic last_field_sel, last_slot_sel;

  keymgr_dpe_slot_t wr_context_from_kmac;
  assign wr_context_from_kmac = '{
    valid: 1'b1,
    key: kmac_data_i,
    max_key_version: max_key_version_i,
    boot_stage: next_boot_stage,
    key_policy: slot_policy_i
  };

  always_comb begin
    key_slots_d = key_slots_q;

    unique case (update_sel)

      // `SlotRandomizeAll` exists as a SCA counter-measure. It loads initial random bits into all
      // keymgr slots, so that the sensitive secret values that loaded later are protected against
      // simple Hamming weight leakages.
      SlotRandomizeAll: begin
        for (int j = 0; j < Shares; j++) begin
          key_slots_d[cnt_slot_sel].key[j][cnt_field_sel*EntropyWidth +: EntropyWidth] =
              entropy_i[0];
        end
      end

      // `SlotLoadRoot` is used when the state transitions from `Reset` to `Available` or when
      // explicitly invoked by the `Load root key` operation. This allows the keymgr_dpe to store
      // the root_key (provided by the otp) into the selected destination slot.
      SlotLoadRoot: begin
        key_slots_d[slot_dst_sel_i].valid = 1;
        key_slots_d[slot_dst_sel_i].boot_stage = BootStageCreator;
        key_slots_d[slot_dst_sel_i].key[0] ^= root_key_i.key[0];
        key_slots_d[slot_dst_sel_i].key[1] ^= root_key_i.key[1];
        key_slots_d[slot_dst_sel_i].max_key_version = DEFAULT_UDS_MAX_KEY_VERSION;
        key_slots_d[slot_dst_sel_i].key_policy = DEFAULT_UDS_POLICY;
      end

      // `SlotLoadSecondaryRoot` is only used by the SW-invoked `Load secondary root key` operation.
      // It stores the secondary root key into the selected destination slot, allowing the
      // keymgr_dpe to derive a second, independent DICE hierarchy.
      SlotLoadSecondaryRoot: begin
        key_slots_d[slot_dst_sel_i].valid = 1;
        key_slots_d[slot_dst_sel_i].boot_stage = BootStageCreator;
        key_slots_d[slot_dst_sel_i].key[0] ^= secondary_root_key_i.key[0];
        key_slots_d[slot_dst_sel_i].key[1] ^= secondary_root_key_i.key[1];
        key_slots_d[slot_dst_sel_i].max_key_version = DEFAULT_UDS_MAX_KEY_VERSION;
        key_slots_d[slot_dst_sel_i].key_policy = DEFAULT_UDS_POLICY;
      end

      // `SlotLoadFromKmac` is used at the end of a successful advance operation, so that the
      // digest computed by KMAC is stored in the specified keymgr slot as the key value of DPE.
      // The slot must be empty, otherwise the write is blocked.
      SlotLoadFromKmac: begin
        if (!key_slots_d[slot_dst_sel_i].valid) begin
          key_slots_d[slot_dst_sel_i] = wr_context_from_kmac;
        end
      end

      // `SlotErase` is used for erasing the slot selected by destination slot CSR.
      // Erasing is either:
      //  1) a regular SW invoked operation in keymgr_DPE to remove DPE context that should not be
      //     accessible in the later program flow
      //  2) a HW requirement before a new key is written into an occupied slot
      // This is different than `SlotWipeAll`, which removes all secrets inside keymgr_DPE when
      // a fault is observed.
      SlotErase: begin
        for (int j = 0; j < Shares; j++) begin
          // Clear all shares with equal randomness for SCA resistance
          key_slots_d[slot_dst_sel_i].key[j][cnt_field_sel*EntropyWidth +: EntropyWidth] =
              entropy_i[0];
        end
        // Wipe the metadata only after the full key is overwritten.
        if (last_field_sel) begin
          key_slots_d[slot_dst_sel_i].valid = '0;
          key_slots_d[slot_dst_sel_i].max_key_version = '0;
          key_slots_d[slot_dst_sel_i].boot_stage = BootStageCreator;
          key_slots_d[slot_dst_sel_i].key_policy = '0;
        end
      end

      // `SlotWipeAll` and `SlotWipeInternalOnly` overwrite all internal key slots with random bits
      // from the entropy interface. The former is used in a panic/terminal state; the latter is
      // used during SW-initiated disablement. (`SlotWipeAll` additionally wipes keys in the
      // sideload interfaces, but that is outside the scope of this mux.)
      SlotWipeAll,
      SlotWipeInternalOnly: begin
        for (int i = 0; i < NumInstHwSlot; i++) begin
          // Note that '0 for `key_policy` is a safe default, as it is the most restrictive policy
          key_slots_d[i] = '0;
          for (int j = 0; j < Shares; j++) begin
            key_slots_d[i].key[j] = {EntropyRounds{entropy_i[j]}};
          end
        end
      end

      default:;
    endcase // unique case (update_sel)
  end

  // Keep the metadata stable until the advance operation is fully finished.
  // After receiving the digest from the kmac, the ctrl logic erases the parent slot if
  // `retain_parent` is cleared. However, all checks of the validity of the operation are done
  // over the full duration of the operation, thus this local copy is required.
  logic freeze_metadata;
  logic destination_slot_valid_stable_d, destination_slot_valid_stable_q;
  always_comb begin
    destination_slot_valid_stable_d = destination_slot_valid_stable_q;
    active_metadata_stable_d = active_metadata_stable_q;
    // Follow the live slots unless an ongoing advance freezes the metadata.
    if (!adv_req || !freeze_metadata) begin
      active_metadata_stable_d = extract_metadata_from_slot(active_key_slot);
      destination_slot_valid_stable_d = key_slots_q[slot_dst_sel_i].valid;
    end
  end

  always_ff @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni) begin
      active_metadata_stable_q <= '0;
      destination_slot_valid_stable_q <= '0;
    end else begin
      active_metadata_stable_q <= active_metadata_stable_d;
      destination_slot_valid_stable_q <= destination_slot_valid_stable_d;
    end
  end

  assign metadata_active_slot_o = active_metadata_stable_d;


  // Track the write of the child in `AdvStore`, so `AdvVerifySlot` only checks
  // a written slot.
  // Additionally flag a write into an occupied slot.
  logic slot_written, slot_written_q;
  logic err_write_in_occ_slot, err_write_in_occ_slot_q;

  assign slot_written = (update_sel == SlotLoadFromKmac);
  assign err_write_in_occ_slot = (update_sel == SlotLoadFromKmac) &&
                                 key_slots_q[slot_dst_sel_i].valid;

  // The "write in occupied slot" error is registered to avoid a combinatorial loop
  // as it depends on `update_sel`, which in turn depends on the faults.
  // Remember if a slot was written in the last cycle.
  always_ff @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni) begin
      err_write_in_occ_slot_q <= 1'b0;
      slot_written_q <= 1'b0;
    end else begin
      err_write_in_occ_slot_q <= err_write_in_occ_slot;
      slot_written_q <= slot_written;
    end
  end

  // The child digest is held from the end of `AdvWaitOnKdf` until `AdvVerifySlot`, while
  // during an in-place advance the parent key stays in the slot until `AdvEraseSlot`
  // has finished. Blank the slot operand such that the comparator never combines the
  // parent key with the child digest (SCA).
  //
  // Only `VerifyKeyWidth` bits of key share 0 are verified, together with the full
  // metadata. This reduces the area significantly while only leaving a 2^-64 chance
  // that a wrong digest passes the check.

  localparam int VerifyKeyWidth = 64;
  typedef struct packed {
    keymgr_dpe_metadata_slot_t  metadata;
    logic [VerifyKeyWidth-1:0]  key_subset;
  } slot_verify_t;

  // This function extracts the metadata and the lower `VerifyKeyWidth` bits of the permuted key
  // share 0. The permutation only covers the lower `MinSharedDigestWidth` bits of the share.
  function automatic slot_verify_t prepare_slot_verify(keymgr_dpe_slot_t slot,
                                                       key_perm_t perm_sel);
    min_shared_digest_t perm_key;
    logic [(Shares*MinSharedDigestWidth-VerifyKeyWidth)-1:0] unused_perm_key;

    // Truncate the key shares to the width covered by the permutation and permute them
    perm_key = perm_shared_digest(trunc_internal_key(slot.key), perm_sel);

    // Only the lower `VerifyKeyWidth` bits of the permuted share 0 are verified
    unused_perm_key = {perm_key.key[Shares-1:1],
                       perm_key.key[0][MinSharedDigestWidth-1:VerifyKeyWidth]};

    return '{extract_metadata_from_slot(slot), perm_key.key[0][VerifyKeyWidth-1:0]};
  endfunction

  slot_verify_t blank_dst_slot;
  prim_blanker #(
    .Width($bits(slot_verify_t))
  ) u_dst_slot_blanker (
    .in_i (prepare_slot_verify(key_slots_q[slot_dst_sel_verify_q], RndCnstKeyPerm)),
    .en_i (slot_written_q),
    .out_o(blank_dst_slot)
  );

  // Verify the written data only if the slot was written in the previous cycle. An invalid op or
  // an invalid KMAC input blocks the write.
  // SEC_CM: SLOT.KEY.SCA
  logic err_verify_slot_failed;
  assign err_verify_slot_failed = verify_slot & slot_written_q &
                                  (prepare_slot_verify(wr_context_from_kmac, RndCnstKeyPerm) !=
                                   blank_dst_slot);

  // SEC_CM: SLOT_UPDATE.CTRL.CONSISTENCY
  logic slot_update_err;
  assign slot_update_err = err_verify_slot_failed | err_write_in_occ_slot_q;

  // Always accept a pending kmac digest, unless an ongoing advance still needs it.
  assign kmac_digest_consumed_o = kmac_digest_valid_i && !stall_kmac_digest;

  assign last_field_sel = (unsigned'(cnt_field_sel) == EntropyRounds - 1);
  assign last_slot_sel = (unsigned'(cnt_slot_sel) == NumInstHwSlot - 1);

  // SEC_CM: CTRL.CTR.REDUN
  prim_count #(
    .Width(EntropyRndWidth)
  ) u_field_cnt (
    .clk_i,
    .rst_ni,
    .clr_i(random_ack | last_field_sel),
    .set_i('0),
    .set_cnt_i('0),
    .incr_en_i(random_req | erase_ongoing),
    .decr_en_i(1'b0),
    .step_i(EntropyRndWidth'(1'b1)),
    .commit_i(1'b1),
    .cnt_o(cnt_field_sel),
    .cnt_after_commit_o(),
    .err_o(cnt_err[0])
  );

  // SEC_CM: CTRL.CTR.REDUN
  prim_count #(
    .Width(NumInstHwSlotWidth)
  ) u_slot_cnt (
    .clk_i,
    .rst_ni,
    .clr_i(random_ack),
    .set_i('0),
    .set_cnt_i('0),
    .incr_en_i(random_req & last_field_sel),
    .decr_en_i(1'b0),
    .step_i(NumInstHwSlotWidth'(1'b1)),
    .commit_i(1'b1),
    .cnt_o(cnt_slot_sel),
    .cnt_after_commit_o(),
    .err_o(cnt_err[1])
  );


  prim_mubi4_sender u_hw_sel (
    .clk_i,
    .rst_ni,
    .mubi_i (prim_mubi_pkg::mubi4_bool_to_mubi(gen_hw_key_cmd)),
    .mubi_o (hw_sel_o)
  );

  // op_req: up when both: 1) FSM is in a state to handle SW commands 2) the SW command comes
  // op_ack: comes back from the inner FSM (op_state) to confirm that the current operation is acked
  assign op_done_o = op_req ? op_ack : (init_o | invalid_op);

  // Check if the op is known to the keymgr_dpe
  logic op_known;
  assign op_known = op_i inside {OpDpeAdvance, OpDpeErase, OpDpeGenSwOut,
                                 OpDpeGenHwOut, OpDpeDisable, OpDpeLoadRootKey,
                                 OpDpeLoadSecondaryRootKey};

  // SEC_CM: CTRL.FSM.LOCAL_ESC
  // begin invalidation when faults are observed.
  // sync faults only invalidate on transaction boundaries
  // async faults begin invalidating immediately

  logic invalid_advance;
  logic invalid_erase;
  logic invalid_gen;
  logic invalid_load;
  logic invalid_secondary_load;
  logic invalid_kdf_engine;
  // TODO(#384): Make sure that:
  // 1) inv_state is correctly computed
  // 2) inv_state is correctly consumed by FSM
  logic inv_state;
  assign inv_state = |fault_o;

  // SEC_CM: CTRL.FSM.SPARSE
  `PRIM_FLOP_SPARSE_FSM(u_state_regs, state_d, state_q, keymgr_dpe_working_state_e, StCtrlDpeReset)

  // TODO(#384): This FSM currently lacks `invalid_op` signal that indicates that SW requested
  // operation is invalid (i.e. not permitted in given state). Hence, this needs to be defined and
  // FSM transitions need to be revisited.
  always_comb begin
    // persistent data
    state_d = state_q;

    // `op_req` is used to gate incoming SW requests from the actual computation logic (i.e. KMAC
    // invocation, slot updates etc). Hence, when `op_req = 0`, SW requests are only used for FSM
    // transitions. In other words, `op_req = 1` only when 1) FSM reaches to the state to process
    // incoming requests, 2) incoming requests are valid and hence they are granted access to this
    // KMAC invocation/slot-update logic.
    op_req = 1'b0;

    // lfsr interaction
    random_req = 1'b0;
    random_ack = 1'b0;

    // request to key updates
    wipe_req = 1'b0;

    // invalid operation issued
    invalid_op = 1'b0;

    // Don't request final PRNG updating and reseeding.
    prng_en_dis_inv_set = 1'b0;

    // Request PRNG reseeding.
    prng_reseed_req_o = 1'b0;

    // signal the cycle that loads UDS
    init_o = 1'b0;

    // if state is ever faulted, hold on to this indication
    // until reset.
    state_intg_err_d = state_intg_err_q;

    unique case (state_q)
      // Only advance can be called from reset state
      StCtrlDpeReset: begin
        // The only accepted operation in this state is the initial advance which latches the
        // creator root key into the slot selected by `SLOT_DST_SEL`. A request is invalid if
        // keymgr_dpe is disabled or if `SLOT_DST_SEL` selects a slot at or above `NumInstHwSlot`.
        invalid_op = op_start_i & (~en_i | en_i & ((op_i != OpDpeAdvance) | slot_dst_sel_oob_i));

        // if there was a structural fault before anything then move to invalid directly
        if (inv_state) begin
          state_d = StCtrlDpeInvalid;
          prng_en_dis_inv_set = 1'b1;
        end else if (advance_cmd && !slot_dst_sel_oob_i) begin
          state_d = StCtrlDpeEntropyReseed;
        end
      end

      // reseed entropy
      StCtrlDpeEntropyReseed: begin
        prng_reseed_req_o = 1'b1;

        // If keymgr is disabled, drop the ongoing advance request and move to disabled.
        // Also mark the operation as invalid, so that done_o can be asserted.
        invalid_op = ~en_i;
        if (!en_i) begin
          state_d = StCtrlDpeInvalid;
          prng_en_dis_inv_set = 1'b1;
        end else if (prng_reseed_ack_i) begin
          state_d = StCtrlDpeRandom;
        end
      end

      // `StCtrlDpeRandom` uses already seeded LFSRs to generate sufficient number of bits to fill
      // keymgr slots as SCA counter-measure (see `SlotRandomizeAll` in slot MUX). When keymgr
      // slots are randomized, FSM moves the next state. Therefore, this state does not accept any
      // commands.
      StCtrlDpeRandom: begin
        random_req = 1'b1;

        // If keymgr is disabled, drop the ongoing advance and move to disabled.
        // also mark the operation as invalid, so that done_o can be asserted.
        invalid_op = ~en_i;
        if (!en_i) begin
          state_d = StCtrlDpeInvalid;
          prng_en_dis_inv_set = 1'b1;
        end else if (last_field_sel && last_slot_sel) begin
          random_ack = 1'b1;
          state_d = StCtrlDpeRootKey;
        end
      end

      // load the root key.
      StCtrlDpeRootKey: begin
        // If en_i goes low at this cycle, then mark the ongoing advance operation as invalid
        invalid_op = ~en_i;

        // Latching the root key requires both: 1) en_i is up, 2) root_key is valid
        // otherwise do not latch the key
        init_o = 1'b1;
        // Since we did not store the root key, we do not have to wipe it.
        if (!en_i | inv_state | ~root_key_i.valid) begin
          state_d = StCtrlDpeInvalid;
          prng_en_dis_inv_set = 1'b1;
        end else begin
          state_d = StCtrlDpeAvailable;
        end
      end

      // In Available state, advance/generate/erase/disable operations are accepted.
      // Except for disable command or unexpected faults, FSM should linger on this state.
      StCtrlDpeAvailable: begin
        op_req = op_start_i & op_known;

        // This is the operational state, most operations are valid (modulo policy violations).
        invalid_op = invalid_advance          |
                     invalid_erase            |
                     invalid_gen              |
                     invalid_load             |
                     invalid_secondary_load   |
                     (op_start_i & ~op_known) |
                     (~en_i & op_start_i);

        // Given that the root key was latched by an earlier FSM state, we need to take care of
        // clearing the sensitive root key.
        if (!en_i | inv_state) begin
          state_d = StCtrlDpeWipe;
        end else if (disable_cmd) begin
          state_d = StCtrlDpeDisabling;
        end
      end

      // TODO(#384): Revisit wiping behavior in the middle of ongoing transaction
      // In previous keymgr (not to be confused with this keymgr_dpe), the wipe state immediately
      // clears out the key state, but waits for any ongoing transaction to finish before going to
      // disabled state. For compatibility, we might want to do the same here, and let transaction
      // gracefully complete, even though its result will be void.
      StCtrlDpeWipe: begin
        wipe_req = 1'b1;
        // If LC is disabled during transaction, better let the operation complete
        // (see #7902 in OT-discrete)
        op_req = op_busy;
        // During wipe, any incoming operation is rejected.
        invalid_op = op_start_i;

        state_d = StCtrlDpeInvalid;
        prng_en_dis_inv_set = 1'b1;
      end

      StCtrlDpeDisabling: begin
        op_req = op_start_i;
        state_d = StCtrlDpeDisabled;
        prng_en_dis_inv_set = 1'b1;
      end

      // TODO(#384): Revisit allowing transactions during Disabled and Invalid.
      // In previous keymgr, in Disabled or Invalid states, SW can still request advance/generation
      // operations (even though technically that should not happen). This causes keymgr to issue
      // further KMAC transactions. Need to decide if we want to keep this behavior.
      StCtrlDpeDisabled: begin
        // During disabled, any incoming operation is rejected.
        invalid_op = op_start_i;

        if (!en_i) begin
          state_d = StCtrlDpeWipe;
        end
      end

      // Terminal state.
      StCtrlDpeInvalid: begin
        // During invalid, any incoming operation is rejected.
        invalid_op = op_start_i;
      end

      // latch the fault indication and start to wipe the key manager
      default: begin
        state_intg_err_d = 1'b1;
        state_d = StCtrlDpeWipe;
      end

    endcase // unique case (state_q)
  end // always_comb

  assign fsm_at_disabled = state_q == StCtrlDpeDisabled;
  assign fsm_at_invalid  = state_q == StCtrlDpeInvalid;

  /////////////////////////
  // Last requested operation status
  /////////////////////////
  always_comb begin
    status_o = OpIdle;
    if (op_done_o) begin
      // It is possible for an operation to finish the same cycle en_i goes low.
      // The main fsm handling is one cycle behind, but still report operation
      // fail.
      status_o = |{error_o, fault_o} ? OpDoneFail : OpDoneSuccess;
    end else if (op_start_i) begin
      status_o = OpWip;
    end
  end

  /////////////////////////
  // Operation state, handle advance and generate
  /////////////////////////

  logic op_fsm_err;
  keymgr_dpe_op_state_ctrl u_op_state (
    .clk_i,
    .rst_ni,
    .adv_req_i(adv_req),
    .gen_req_i(gen_req),
    .erase_req_i(erase_req),
    .dis_req_i(dis_req),
    .load_req_i(load_req),
    .load_secondary_req_i(load_secondary_req),
    .op_ack_o(op_ack),
    .op_busy_o(op_busy),
    .op_update_o(op_update),
    .adv_erase_req_i(!active_slot_policy.retain_parent),
    .kmac_digest_valid_i,
    .kmac_done_i,
    .erase_done_i(last_field_sel),
    .adv_en_o,
    .gen_en_o,
    .erase_en_o(erase_ongoing),
    .wait_for_digest_o(wait_for_kmac_digest),
    .write_digest_o(write_kmac_digest),
    .verify_slot_o(verify_slot),
    .stall_digest_o(stall_kmac_digest),
    .freeze_metadata_o(freeze_metadata),
    .op_fsm_err_o(op_fsm_err)
  );

  ///////////////////////////////
  // Suppress kmac return data
  ///////////////////////////////

  logic data_fsm_err;
  keymgr_dpe_data_en_state u_data_en (
    .clk_i,
    .rst_ni,
    .hw_sel_i(hw_sel_o),
    .adv_en_i(adv_en_o),
    // Hardwire `id_en_i` to '0, because keymgr DPE does not identity generation
    .id_en_i(1'b0),
    .gen_en_i(gen_en_o),
    .op_done_i(op_done_o),
    .op_start_i,
    .data_hw_en_o,
    .data_sw_en_o,
    .fsm_err_o(data_fsm_err)
  );

  /////////////////////////
  // Cross-checks, errors and faults
  /////////////////////////

  // Evaluate the mubi input of `enforce_sw_binding_err_i`
  logic enforce_sw_binding_err;
  assign enforce_sw_binding_err = mubi4_test_true_loose(enforce_sw_binding_err_i);

  // key version must be smaller than or equal to max version
  assign key_version_vld_o = key_version_i <= active_metadata_stable_d.max_key_version;

  // All `err_*` signals below are gated with `adv_req` before they are used, since they are deemed
  // errors only during advance calls.
  logic invalid_allow_child;
  assign invalid_allow_child = ~active_slot_policy.allow_child;

  // Check source validity
  logic invalid_src_slot;
  assign invalid_src_slot = ~active_metadata_stable_d.valid;

  // If `retain_parent` is set, it means we intend to keep the parent context around. Therefore,
  // the destination must be:
  //  1) a different slot than src
  //  2) not occupied as long as we didn't write the key yet
  // If `retain_parent` is unset, then we need to erase the parent context. This is done by
  // an erase cycle before the new key is loaded. Therefore, src and dst must be the same.
  logic invalid_retain_parent;
  assign invalid_retain_parent = active_slot_policy.retain_parent ?
                           (slot_src_sel_i == slot_dst_sel_i | destination_slot_valid_stable_d) :
                           (slot_src_sel_i != slot_dst_sel_i);

  assign invalid_advance = adv_req & (invalid_allow_child    |
                                      invalid_src_slot       |
                                      invalid_retain_parent  |
                                      invalid_kdf_engine     |
                                      enforce_sw_binding_err |
                                      slot_src_sel_oob_i     |
                                      ecc_error              |
                                      slot_dst_sel_oob_i);

  assign invalid_erase = erase_req & (~destination_slot_valid_stable_d |
                                      slot_dst_sel_oob_i);

  assign invalid_gen = gen_req & (invalid_src_slot                 |
                                  invalid_kdf_engine               |
                                  ~active_slot_policy.allow_keygen |
                                  ~key_version_vld_o               |
                                  dest_sel_oob_i                   |
                                  ecc_error                        |
                                  slot_src_sel_oob_i);

  // SEC_CM: LOAD_ROOT_KEY_LOCK.CTRL.LOCK_MUBI
  assign invalid_load = load_req & (~root_key_i.valid                           |
                                    destination_slot_valid_stable_d             |
                                    mubi4_test_true_loose(load_root_key_lock_i) |
                                    slot_dst_sel_oob_i);

  // SEC_CM: LOAD_SECONDARY_ROOT_KEY_LOCK.CTRL.LOCK_MUBI
  assign invalid_secondary_load = load_secondary_req & (
      ~secondary_root_key_i.valid                           |
      destination_slot_valid_stable_d                       |
      mubi4_test_true_loose(load_secondary_root_key_lock_i) |
      slot_dst_sel_oob_i
  );

  // Reject advance and generate if SW committed an invalid mubi value to KDF_ENGINE_SHADOWED.
  assign invalid_kdf_engine = (adv_req | gen_req) & kdf_engine_mubi_err_i;

  // This is similar to `invalid_advance` except that it does not depend on a incoming request.
  // The outer module uses `invalid_advance_o` to invalidate KMAC msg payload, when the advance
  // operation is not valid. It is better be loose here and ask to invalidate even when there is no
  // advance request.
  assign invalid_advance_o = invalid_allow_child    |
                             invalid_src_slot       |
                             invalid_retain_parent  |
                             invalid_kdf_engine     |
                             enforce_sw_binding_err |
                             slot_src_sel_oob_i     |
                             slot_dst_sel_oob_i;

  // Exportable DPE is not yet implemented, so mark it unused for lint.
  logic unused_exportable_bit;
  assign unused_exportable_bit = active_slot_policy.exportable;

  keymgr_dpe_err u_err (
    .clk_i,
    .rst_ni,
    .invalid_op_i(invalid_op),
    // In comparison to `keymgr`, `initialized & ~en_i` predicate is dropped here,
    // because this case is handled through `invalid_op` variable.
    .disabled_i(fsm_at_disabled),
    .invalid_i(fsm_at_invalid),
    .kmac_input_invalid_i,
    .shadowed_update_err_i,
    .kmac_op_err_i,
    .invalid_kmac_out_i(invalid_kmac_out),
    .sideload_sel_err_i,
    .kmac_cmd_err_i,
    .kmac_fsm_err_i,
    .kmac_done_err_i,
    .regfile_intg_err_i,
    .shadowed_storage_err_i,
    .ctrl_fsm_err_i(state_intg_err_q | state_intg_err_d),
    .data_fsm_err_i(data_fsm_err),
    .op_fsm_err_i(op_fsm_err),
    .ecc_err_i(ecc_error),
    // TODO(#384): Implement redundant check for state change
    .state_change_err_i(1'b0),
    // TODO(#384): Implement redundant check for (state, operation) pair
    .op_state_cmd_err_i(1'b0),
    .cnt_err_i(|cnt_err),
    .reseed_cnt_err_i,
    .sideload_fsm_err_i,
    .slot_update_err_i(slot_update_err),

    .op_update_i(op_update),
    .op_done_i(op_done_o),
    .op_ack_i(op_ack),

    .sync_err_o(sync_err),
    .async_err_o(),
    .sync_fault_o(sync_fault),
    .async_fault_o(async_fault),
    .error_o,
    .fault_o
  );

  /////////////////////////////////
  // Assertions
  /////////////////////////////////

  // Ensure no slot update (either read or write) occurs when the corresponding out-of-bound
  // signal is asserted.
  `ASSERT(DstOobNoSlotWrite_A,
      update_sel inside {SlotLoadRoot, SlotLoadSecondaryRoot, SlotLoadFromKmac, SlotErase}
      |-> !slot_dst_sel_oob_i)
  `ASSERT(SrcOobNoKeyRelease_A, release_real_key || data_valid_o |-> !slot_src_sel_oob_i)

  // TODO(#384): Revisit assertions.
  // 1) Can these assertions be rewritten for keymgr_dpe context?
  // 2) Which of these should be removed because they are obsolete.
  // 3) Which new assertions should be added for keymgr_dpe?

  // This assertion will not work if fault_status ever takes on metafields such as
  // qe / re etc.
  `ASSERT_INIT(SameErrCnt_A, $bits(keymgr_dpe_reg2hw_fault_status_reg_t) ==
                             (SyncFaultLastIdx + AsyncFaultLastIdx))

  // verify supported number of boot stage
  `ASSERT_INIT(InvalidNumOfBootStage_A, NumBootStages inside {2, 4})

  // Verify no invalid values on the boot_stage counter
  for (genvar i = 0; i < NumInstHwSlot; i++) begin : gen_boot_stage_asserts
    `ASSERT(ValidBootStage_A, key_slots_q[i].boot_stage <= BootStageRuntime)
    // BootStageCreatorInt and BootStageOwnerInt are omitted in the two-stage configuration
    if (NumBootStages == 2) begin : gen_two_boot_stage_asserts
      `ASSERT(ValidBootStageTwoStage_A,
              !(key_slots_q[i].boot_stage inside {BootStageCreatorInt, BootStageOwnerInt}))
    end
  end

  // // stage select should always be Disable whenever it is not enabled
  // `ASSERT(StageDisableSel_A, !en_i |-> stage_sel_o == Disable)

  // // Unless it is a legal command, only select disable
  // `ASSERT(
  //     InitLegalCommands_A,
  //     op_start_i & en_i & state_q inside {StCtrlInit} & !(op_i inside {OpDpeAdvance})
  //     |-> stage_sel_o == Disable)

  // // All commands are legal, so select disable only if operation is disable
  // `ASSERT(
  //     GeneralLegalCommands_A,
  //     op_start_i & en_i & state_q inside {StCtrlCreatorRootKey, StCtrlOwnerIntKey}
  //     & (op_i inside {OpDpeDisable})
  //     |-> stage_sel_o == Disable)

  // `ASSERT(
  //     OwnerLegalCommands_A,
  //     op_start_i & en_i & state_q inside {StCtrlOwnerKey} &
  //                                   (op_i inside {OpDpeAdvance, OpDpeDisable})
  //     |-> stage_sel_o == Disable)

  // load_key should not be high if there is no ongoing operation
  `ASSERT(LoadKey_A, key_o.valid |-> op_start_i)

  // The count values should always be 0 when a transaction start
  `ASSERT(CntFieldZero_A, $rose(op_start_i) |-> cnt_field_sel == '0)
  `ASSERT(CntSlotZero_A, $rose(op_start_i) |-> cnt_slot_sel == '0)

  // The internal key must be an integer multiple of the entropy width
  `ASSERT_INIT(InternalKeyWidthMultipleOfEntropyWidth_A, InternalKeyWidth % EntropyWidth == 0)

  // VerifyKeyWidth can only check the bits covered by the permutation
  `ASSERT_INIT(VerifyKeyWidthFitsKey_A, VerifyKeyWidth <= MinSharedDigestWidth)

  // The ECC data must encompass the overall size of the metadata and the width of the slot
  // address.
  `ASSERT_INIT(SecDecMetaNotCovered_A,
      (NumInstHwSlotWidth + $bits(keymgr_dpe_metadata_slot_t)) <= SecDecMetaDataWidth)

  // The counters must never exceed the number of chunks and the number of slots.
  `ASSERT(CntFieldInRange_A, int'(cnt_field_sel) < EntropyRounds)
  `ASSERT(CntSlotInRange_A, int'(cnt_slot_sel) < NumInstHwSlot)

  // The randomization must start at the first chunk of the first slot. Together with `random_ack`
  // only being raised at the last chunk of the last slot, this ensures every chunk is randomized.
  `ASSERT(CntZeroAtRandomStart_A,
      $rose(state_q == StCtrlDpeRandom) |-> cnt_field_sel == '0 && cnt_slot_sel == '0)

  // Whenever a transaction completes, data_en must return to 0 on the next cycle
  `ASSERT(DataEnDis_A, op_start_i & op_done_o |=> ~data_hw_en_o && ~data_sw_en_o)

  // Whenever data enable asserts, it must be the case that there was a generate or
  // id operation
  `ASSERT(DataEn_A, data_hw_en_o | data_sw_en_o |-> gen_en_o & ~adv_en_o)

  // The kmac digest is only consumed where it is planned:
  // - At the end of an advance operation
  // - By a generate operation
  // - When the operation is aborted (the ctrl FSM no longer processes operations)
  // - When the op FSM is in its error state
  `ASSERT(KmacDigestConsumedPlanned_A,
      kmac_digest_consumed_o |-> verify_slot        ||
                                 gen_req            ||
                                 !op_req            ||
                                 op_fsm_err)

  `ASSERT(DstSlotBlanked_A, !slot_written_q |-> blank_dst_slot == '0)

  // The preview permutation should cover the minimum common key width
  `ASSERT_INIT(MinSharedDigestWidth_A,
               MinSharedDigestWidth <= InternalKeyWidth &&
               MinSharedDigestWidth <= HwKeyWidth       &&
               MinSharedDigestWidth <= WideHwKeyWidth   &&
               MinSharedDigestWidth inside {InternalKeyWidth, HwKeyWidth, WideHwKeyWidth})

  // Check that the FSM is linear and does not contain any loops
  `ASSERT_FPV_LINEAR_FSM(SecCmCFILinear_A, state_q, keymgr_dpe_working_state_e)

endmodule
