// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/silicon_creator/lib/drivers/keymgr_dpe.h"

#include <assert.h>

#include "hw/top/dt/keymgr_dpe.h"
#include "sw/device/lib/base/abs_mmio.h"
#include "sw/device/lib/base/hardened_memory.h"
#include "sw/device/lib/base/macros.h"
#include "sw/device/lib/base/multibits.h"
#include "sw/device/lib/runtime/hart.h"
#include "sw/device/silicon_creator/lib/base/sec_mmio.h"
#include "sw/device/silicon_creator/lib/drivers/kmac.h"

#include "hw/top/keymgr_dpe_regs.h"  // Generated.

#define KEYMGR_DPE_ASSERT(a, b) static_assert(a == b, "Bad value for " #a)
KEYMGR_DPE_ASSERT(kScKeymgrDPEStateReset,
                  KEYMGR_DPE_WORKING_STATE_STATE_VALUE_RESET);
KEYMGR_DPE_ASSERT(kScKeymgrDPEStateAvailable,
                  KEYMGR_DPE_WORKING_STATE_STATE_VALUE_AVAILABLE);
KEYMGR_DPE_ASSERT(kScKeymgrDPEStateDisabled,
                  KEYMGR_DPE_WORKING_STATE_STATE_VALUE_DISABLED);
KEYMGR_DPE_ASSERT(kScKeymgrDPEStateInvalid,
                  KEYMGR_DPE_WORKING_STATE_STATE_VALUE_INVALID);
KEYMGR_DPE_ASSERT(KEYMGR_DPE_METADATA_LOW_MULTIREG_COUNT,
                  KEYMGR_DPE_PARAM_NUM_MAX_HW_SLOT);
KEYMGR_DPE_ASSERT(KEYMGR_DPE_METADATA_HIGH_MULTIREG_COUNT,
                  KEYMGR_DPE_PARAM_NUM_MAX_HW_SLOT);
KEYMGR_DPE_ASSERT(kScKeymgrDPEKeyNumWords,
                  KEYMGR_DPE_SW_SHARE0_OUTPUT_MULTIREG_COUNT);
KEYMGR_DPE_ASSERT(kScKeymgrDPEKeyNumWords,
                  KEYMGR_DPE_SW_SHARE1_OUTPUT_MULTIREG_COUNT);

/**
 * Internal keymgr dpe operation definition
 */
typedef enum sc_keymgr_dpe_operation {
  kScKeymgrDPEOpsAdvance = 0,
  kScKeymgrDPEOpsEraseSlot = 1,
  kScKeymgrDPEOpsGenSwKey = 2,
  kScKeymgrDPEOpsGenHwKey = 3,
  kScKeymgrDPEOpsDisable = 4,
  kScKeymgrDPEOpsLoadRootKey = 5,
} sc_keymgr_dpe_operation_t;

/**
 * Last `KEYMGR_DPE_ERR_CODE` value observed before W1C-clearing.
 */
static uint32_t last_err_code_;

/**
 * Base address of the keymgr dpe registers.
 */
static inline uint32_t sc_keymgr_dpe_base(void) {
  return dt_keymgr_dpe_reg_block(kDtKeymgrDpe, kDtKeymgrDpeRegBlockCore);
}

/**
 * Configures KMAC for keymgr_dpe operations when KMAC is the active KDF engine.
 */
OT_WARN_UNUSED_RESULT
static rom_error_t ensure_kmac_configured(void) {
  uint32_t kdf_engine = bitfield_field32_read(
      abs_mmio_read32(sc_keymgr_dpe_base() +
                      KEYMGR_DPE_KDF_ENGINE_SHADOWED_REG_OFFSET),
      KEYMGR_DPE_KDF_ENGINE_SHADOWED_SEL_FIELD);
  if (launder32(kdf_engine) == kScKeymgrDPEKdfEngineKmac) {
    HARDENED_CHECK_EQ(kdf_engine, kScKeymgrDPEKdfEngineKmac);
    return kmac_keymgr_configure();
  }
  if (launder32(kdf_engine) == kScKeymgrDPEKdfEngineOtbn) {
    HARDENED_CHECK_EQ(kdf_engine, kScKeymgrDPEKdfEngineOtbn);
    return kErrorOk;
  }
  return kErrorKeymgrInternal;
}

/**
 * Sets the context of the control register for the next command.
 *
 * @param exl_sw_binding Should additional hw bindings be used during the
 * next advance call. Only impact DPE context generation if either the
 * creator root key / creator int key / owner int key / owner key is being
 * generated.
 * @param ops The type of operation to execute next.
 * @param sel_src_slot Source slot when either advancing a DPE context inside
 * the slot or if an HW / SW key is being generated.
 * @param sel_dst_slot Destination slot in which the next advance call will
 * load the newly generated DPE context.
 * @param key_dest Determine the sideload port when deriving a HW key.
 */
void sc_keymgr_dpe_control_reg_set(
    const sc_keymgr_dpe_sw_binding_t exl_sw_binding, const uint32_t ops,
    const sc_keymgr_dpe_dest_t key_dest, uint32_t sel_src_slot,
    uint32_t sel_dst_slot) {
  // Build the control register
  uint32_t ctrl = 0;
  ctrl = bitfield_field32_write(
      ctrl, KEYMGR_DPE_CONTROL_SHADOWED_OPERATION_FIELD, ops);
  ctrl = bitfield_field32_write(
      ctrl, KEYMGR_DPE_CONTROL_SHADOWED_DEST_SEL_FIELD, key_dest);
  ctrl = bitfield_field32_write(
      ctrl, KEYMGR_DPE_CONTROL_SHADOWED_SLOT_SRC_SEL_FIELD, sel_src_slot);
  ctrl = bitfield_field32_write(
      ctrl, KEYMGR_DPE_CONTROL_SHADOWED_SLOT_DST_SEL_FIELD, sel_dst_slot);
  ctrl = bitfield_bit32_write(
      ctrl, KEYMGR_DPE_CONTROL_SHADOWED_SW_BINDING_ONLY_BIT, exl_sw_binding);

  // Write the control register.
  abs_mmio_write32_shadowed(
      sc_keymgr_dpe_base() + KEYMGR_DPE_CONTROL_SHADOWED_REG_OFFSET, ctrl);
}

/**
 * Start the command.
 */
void sc_keymgr_dpe_start_operation(void) {
  // Issue the start command.
  abs_mmio_write32(sc_keymgr_dpe_base() + KEYMGR_DPE_START_REG_OFFSET,
                   1 << KEYMGR_DPE_START_EN_BIT);
}

/**
 * Wait for the key manager dpe to finish an operation.
 *
 * Polls the key manager dpe until it is no longer busy. If the operation
 * completed successfully, returns `kErrorOk`. If there was an error during the
 * operation, reads and clears the error code and returns
 * `kErrorKeymgrInternal`.
 *
 * @return `kErrorOk` if the status is either "idle" or the operation
 * finished with "done_successfully", `kErrorKeymgrInternal` otherwise.
 */
rom_error_t sc_keymgr_dpe_wait_until_done(void) {
  // Poll the OP_STATUS register until it is different than "WIP".
  uint32_t reg = 0;
  uint32_t status = 0;
  do {
    // Poll OP_STATUS without W1C-clearing while WIP so a concurrent HW
    // transition to DONE_ERROR (2'b11) cannot be masked into DONE_SUCCESS.
    reg =
        abs_mmio_read32(sc_keymgr_dpe_base() + KEYMGR_DPE_OP_STATUS_REG_OFFSET);
    status = bitfield_field32_read(reg, KEYMGR_DPE_OP_STATUS_STATUS_FIELD);
  } while (status == KEYMGR_DPE_OP_STATUS_STATUS_VALUE_WIP);
  abs_mmio_write32(sc_keymgr_dpe_base() + KEYMGR_DPE_OP_STATUS_REG_OFFSET, reg);

  // Check if the keymgr_dpe reported errors. If it completed an operation
  // successfully, return an OK status. A `WIP` status should not be possible
  // because of the check above.
  // The `IDLE` status is left unhandled because the keymgr_dpe should never
  // be idle after an operation has been started by the caller.
  switch (launder32(status)) {
    case KEYMGR_DPE_OP_STATUS_STATUS_VALUE_DONE_SUCCESS:
      HARDENED_CHECK_EQ(status, KEYMGR_DPE_OP_STATUS_STATUS_VALUE_DONE_SUCCESS);
      last_err_code_ = 0;
      return kErrorOk;
    case KEYMGR_DPE_OP_STATUS_STATUS_VALUE_DONE_ERROR: {
      // Latch and clear the ERR_CODE register before returning.
      uint32_t err_code = abs_mmio_read32(sc_keymgr_dpe_base() +
                                          KEYMGR_DPE_ERR_CODE_REG_OFFSET);
      last_err_code_ = err_code;
      abs_mmio_write32(sc_keymgr_dpe_base() + KEYMGR_DPE_ERR_CODE_REG_OFFSET,
                       err_code);
      return kErrorKeymgrInternal;
    }
    default:
      // Should be unreachable.
      HARDENED_TRAP();
      return kErrorKeymgrInternal;
  }
}

/**
 * Checks the key manager dpe `expected_state`.
 *
 * This function reads and clears the status and error code registers.
 *
 * @return `kErrorOk` if the key manager dpe is at the `expected_state` and the
 * status is idle or success.
 */
OT_WARN_UNUSED_RESULT
static rom_error_t expected_state_check(uint32_t expected_state) {
  // Read and clear the status register by writing back the read value,
  // polling until the status is non-WIP.
  uint32_t op_status = 0;
  uint32_t op_status_field = 0;
  do {
    op_status =
        abs_mmio_read32(sc_keymgr_dpe_base() + KEYMGR_DPE_OP_STATUS_REG_OFFSET);
    op_status_field =
        bitfield_field32_read(op_status, KEYMGR_DPE_OP_STATUS_STATUS_FIELD);
    if (op_status_field != KEYMGR_DPE_OP_STATUS_STATUS_VALUE_WIP) {
      abs_mmio_write32(sc_keymgr_dpe_base() + KEYMGR_DPE_OP_STATUS_REG_OFFSET,
                       op_status);
    }
  } while (op_status_field == KEYMGR_DPE_OP_STATUS_STATUS_VALUE_WIP ||
           op_status_field == KEYMGR_DPE_OP_STATUS_STATUS_VALUE_DONE_SUCCESS);

  // Read, latch (when non-zero), and clear the error register by writing back
  // the read value.
  uint32_t error_code =
      abs_mmio_read32(sc_keymgr_dpe_base() + KEYMGR_DPE_ERR_CODE_REG_OFFSET);
  if (error_code != 0u) {
    last_err_code_ = error_code;
  }
  abs_mmio_write32(sc_keymgr_dpe_base() + KEYMGR_DPE_ERR_CODE_REG_OFFSET,
                   error_code);

  // Read the working state with sec_mmio so that we can check the expected
  // value periodically.
  // TODO(#30665): changed this towards abs_mmio_read32(...) instead of
  // sec_mmio_read32(...) as otherwise several test fail.
  // The test currently investigating is: 0.rom_e2e_asm_init_test_unlocked0!
  // When fixing this issue the keymgr_dpe_unittest.cc must reflect the
  // changes too!
  uint32_t got_state = abs_mmio_read32(sc_keymgr_dpe_base() +
                                       KEYMGR_DPE_WORKING_STATE_REG_OFFSET);

  if (launder32(op_status_field) != KEYMGR_DPE_OP_STATUS_STATUS_VALUE_IDLE ||
      launder32(error_code) != 0u || launder32(got_state) != expected_state) {
    return kErrorKeymgrInternal;
  }
  HARDENED_CHECK_EQ(op_status_field, KEYMGR_DPE_OP_STATUS_STATUS_VALUE_IDLE);
  HARDENED_CHECK_EQ(error_code, 0u);
  HARDENED_CHECK_EQ(got_state, expected_state);
  last_err_code_ = 0;
  return kErrorOk;
}

/**
 * Fails if the keymgr_dpe is not idle.
 *
 * @return OK if the key manager is idle, `kErrorKeymgrInternal` otherwise.
 */
OT_WARN_UNUSED_RESULT
static rom_error_t keymgr_dpe_is_idle(void) {
  uint32_t reg =
      abs_mmio_read32(sc_keymgr_dpe_base() + KEYMGR_DPE_OP_STATUS_REG_OFFSET);
  uint32_t status =
      bitfield_field32_read(reg, KEYMGR_DPE_OP_STATUS_STATUS_FIELD);
  if (launder32(status) != KEYMGR_DPE_OP_STATUS_STATUS_VALUE_IDLE) {
    return kErrorKeymgrInternal;
  }
  HARDENED_CHECK_EQ(status, KEYMGR_DPE_OP_STATUS_STATUS_VALUE_IDLE);
  return kErrorOk;
}

/**
 * Advances a DPE context from `sel_src_slot` into `sel_dst_slot`.
 *
 * Configures KMAC for keymgr mode when KMAC is the active KDF engine, sets the
 * max key version, software binding, and policy for the new context, then
 * starts the advance operation. Used by every advance call except the initial
 * UDS advance out of reset, whose starting state and register setup differ.
 *
 * @param exl_sw_binding whether the software binding should be used
 * exclusively, or combined with the hardware binding.
 * @param adv_data source / destination slots and sw binding values /
 * policy / version data for the advance call.
 * @return `kErrorOk` if the advance started, or a KMAC configuration error.
 */
OT_WARN_UNUSED_RESULT
static rom_error_t sc_keymgr_dpe_advance(
    const sc_keymgr_dpe_sw_binding_t exl_sw_binding,
    sc_keymgr_dpe_advance_data_t adv_data) {
  HARDENED_RETURN_IF_ERROR(ensure_kmac_configured());

  // Set the current key version
  sc_keymgr_dpe_max_ver_set(adv_data.version);

  // Set the sw binding
  sc_keymgr_dpe_sw_binding_set(adv_data.binding_value);

  // Set the policy for the DPE context
  sc_keymgr_dpe_policy_set(adv_data.policy);

  // Set the control register entries
  sc_keymgr_dpe_control_reg_set(
      exl_sw_binding, KEYMGR_DPE_CONTROL_SHADOWED_OPERATION_VALUE_ADVANCE,
      KEYMGR_DPE_CONTROL_SHADOWED_DEST_SEL_VALUE_NONE, adv_data.sel_src_slot,
      adv_data.sel_dst_slot);

  // Start the advance operation
  sc_keymgr_dpe_start_operation();
  return kErrorOk;
}

/**
 * Validates `(sel_src_slot, sel_dst_slot)` for an attestation advance against
 * the source slot's stored `retain_parent` policy.
 */
OT_WARN_UNUSED_RESULT
static rom_error_t validate_advance_slots(uint32_t sel_src_slot,
                                          uint32_t sel_dst_slot) {
  sc_keymgr_dpe_metadata_t src_meta;
  HARDENED_RETURN_IF_ERROR(sc_keymgr_dpe_get_metadata(sel_src_slot, &src_meta));
  if (launder32(src_meta.valid) != kHardenedBoolTrue) {
    return kErrorKeymgrInternal;
  }
  HARDENED_CHECK_EQ(src_meta.valid, kHardenedBoolTrue);

  if (launder32(src_meta.slot_policy.parent) ==
      kScKeymgrDPESlotPolRetainParent) {
    HARDENED_CHECK_EQ(src_meta.slot_policy.parent,
                      kScKeymgrDPESlotPolRetainParent);
    if (launder32(sel_src_slot) == sel_dst_slot) {
      return kErrorKeymgrInternal;
    }
    HARDENED_CHECK_NE(sel_src_slot, sel_dst_slot);
    sc_keymgr_dpe_metadata_t dst_meta;
    HARDENED_RETURN_IF_ERROR(
        sc_keymgr_dpe_get_metadata(sel_dst_slot, &dst_meta));
    if (launder32(dst_meta.valid) != kHardenedBoolFalse) {
      return kErrorKeymgrInternal;
    }
    HARDENED_CHECK_EQ(dst_meta.valid, kHardenedBoolFalse);
  } else {
    HARDENED_CHECK_EQ(src_meta.slot_policy.parent,
                      kScKeymgrDPESlotPolEraseParent);
    if (launder32(sel_src_slot) != sel_dst_slot) {
      return kErrorKeymgrInternal;
    }
    HARDENED_CHECK_EQ(sel_src_slot, sel_dst_slot);
  }
  return kErrorOk;
}

/**
 * Policy the hardware assigns to a loaded UDS DPE context.
 *
 * Must match `DEFAULT_UDS_POLICY` in keymgr_dpe_pkg.sv.
 */
static const sc_keymgr_dpe_policies_t kUdsPolicy = {
    .parent = kScKeymgrDPESlotPolEraseParent,
    .child = kScKeymgrDPESlotPolAllowChild,
    .expo = kScKeymgrDPESlotPolNoExport,
    .keygen = kScKeymgrDPESlotPolNoKeygen,
};

/**
 * Max key version the hardware assigns to a loaded UDS DPE context.
 *
 * Must match `DEFAULT_UDS_MAX_KEY_VERSION` in keymgr_dpe_pkg.sv.
 */
static const uint32_t kUdsMaxKeyVersion = 0;

/**
 * Sets the entropy reseed interval of the key manager dpe.
 */
void sc_keymgr_dpe_entropy_reseed_interval_set(uint16_t reseed_interval) {
  SEC_MMIO_ASSERT_WRITE_INCREMENT(kScKeymgrDPESecMmioReseedIntervalSet, 1);
  uint32_t reg = bitfield_field32_write(
      0, KEYMGR_DPE_RESEED_INTERVAL_SHADOWED_VAL_FIELD, reseed_interval);
  sec_mmio_write32_shadowed(
      sc_keymgr_dpe_base() + KEYMGR_DPE_RESEED_INTERVAL_SHADOWED_REG_OFFSET,
      reg);
}

/**
 * Selects the engine used by the key manager dpe for key derivation.
 */
void sc_keymgr_dpe_kdf_engine_set(sc_keymgr_dpe_kdf_engine_t engine) {
  SEC_MMIO_ASSERT_WRITE_INCREMENT(kScKeymgrDPESecMmioKdfEngineSet, 1);
  uint32_t reg = bitfield_field32_write(
      0, KEYMGR_DPE_KDF_ENGINE_SHADOWED_SEL_FIELD, engine);
  sec_mmio_write32_shadowed(
      sc_keymgr_dpe_base() + KEYMGR_DPE_KDF_ENGINE_SHADOWED_REG_OFFSET, reg);
}

/**
 * Verifies the KDF engine selection of the key manager dpe.
 */
rom_error_t sc_keymgr_dpe_kdf_engine_check(
    sc_keymgr_dpe_kdf_engine_t expected_engine) {
  uint32_t engine = bitfield_field32_read(
      abs_mmio_read32(sc_keymgr_dpe_base() +
                      KEYMGR_DPE_KDF_ENGINE_SHADOWED_REG_OFFSET),
      KEYMGR_DPE_KDF_ENGINE_SHADOWED_SEL_FIELD);
  if (launder32(engine) != expected_engine) {
    return kErrorKeymgrInternal;
  }
  HARDENED_CHECK_EQ(engine, expected_engine);
  return kErrorOk;
}

/**
 * Locks the KDF engine selection until the next reset.
 */
void sc_keymgr_dpe_kdf_engine_lock(void) {
  SEC_MMIO_ASSERT_WRITE_INCREMENT(kScKeymgrDPESecMmioKdfEngineLock, 1);
  sec_mmio_write32(
      sc_keymgr_dpe_base() + KEYMGR_DPE_KDF_ENGINE_REGWEN_REG_OFFSET, 0);
}

/**
 * Sets the key manager dpe software binding input.
 */
void sc_keymgr_dpe_sw_binding_set(
    const keymgr_dpe_binding_value_t *binding_value) {
  SEC_MMIO_ASSERT_WRITE_INCREMENT(kScKeymgrDPESecMmioSwBindingSet, 8);
  for (size_t i = 0; i < ARRAYSIZE(binding_value->data); ++i) {
    sec_mmio_write32(sc_keymgr_dpe_base() + KEYMGR_DPE_SW_BINDING_0_REG_OFFSET +
                         i * sizeof(uint32_t),
                     binding_value->data[i]);
  }
  // Write and lock (rw0c) the software binding value. This register is
  // unlocked by hardware upon a successful state transition.
  // TODO(#30665): sec_mmio_writes currently does not work properly with
  // auto reset register. The reason is if we start an advance operation
  // then the HW will set this register afterwards. However, the
  // sec_mmio_check_value() function still expects the written value of 0!
  // When fixing this issue the keymgr_dpe_unittest.cc must reflect the changes
  // too!
  abs_mmio_write32(
      sc_keymgr_dpe_base() + KEYMGR_DPE_SW_BINDING_REGWEN_REG_OFFSET, 0);
}

/**
 * Blocks until the software binding registers are unlocked.
 */
void sc_keymgr_dpe_sw_binding_unlock_wait(void) {
  // wait until the sw binding register is unlocked
  while (!abs_mmio_read32(sc_keymgr_dpe_base() +
                          KEYMGR_DPE_SW_BINDING_REGWEN_REG_OFFSET)) {
  }
  // Ignore the return value since this read is performed to check and update
  // the expected value.
  OT_DISCARD(sec_mmio_read32(sc_keymgr_dpe_base() +
                             KEYMGR_DPE_SW_BINDING_REGWEN_REG_OFFSET));
}

/**
 * Sets the current max key version used to advance a DPE context.
 */
void sc_keymgr_dpe_max_ver_set(uint32_t max_key_ver) {
  SEC_MMIO_ASSERT_WRITE_INCREMENT(kScKeymgrDPESecMmioMaxVerSet, 1);
  // Write and lock (rw0c) the max key version.
  sec_mmio_write32_shadowed(
      sc_keymgr_dpe_base() + KEYMGR_DPE_MAX_KEY_VER_SHADOWED_REG_OFFSET,
      max_key_ver);
  // TODO(#30665): sec_mmio_writes currently does not work > The reason is if
  // we start an advance operation then the HW will set this register
  // afterwards. However the sec_mmio_check_value() function still expects the
  // written 0 value! When fixing this issue the keymgr_dpe_unittest.cc must
  // reflect the changes too!
  abs_mmio_write32(
      sc_keymgr_dpe_base() + KEYMGR_DPE_MAX_KEY_VER_REGWEN_REG_OFFSET, 0);
}

/**
 * Sets the key version used to generate a key.
 */
void sc_keymgr_dpe_key_ver_set(uint32_t key_ver) {
  abs_mmio_write32(sc_keymgr_dpe_base() + KEYMGR_DPE_KEY_VERSION_REG_OFFSET,
                   key_ver);
}

/**
 * Sets all the slot policies for the next advance call.
 */
void sc_keymgr_dpe_policy_set(sc_keymgr_dpe_policies_t policy) {
  SEC_MMIO_ASSERT_WRITE_INCREMENT(kScKeymgrDPESecMmioSlotPolicy, 1);
  // Build, write and lock (rw0c) the policy field.
  uint32_t reg = 0;
  reg = bitfield_bit32_write(reg, KEYMGR_DPE_SLOT_POLICY_ALLOW_CHILD_BIT,
                             policy.child);
  reg = bitfield_bit32_write(reg, KEYMGR_DPE_SLOT_POLICY_EXPORTABLE_BIT,
                             policy.expo);
  reg = bitfield_bit32_write(reg, KEYMGR_DPE_SLOT_POLICY_RETAIN_PARENT_BIT,
                             policy.parent);
  reg = bitfield_bit32_write(reg, KEYMGR_DPE_SLOT_POLICY_ALLOW_KEYGEN_BIT,
                             policy.keygen);
  sec_mmio_write32(sc_keymgr_dpe_base() + KEYMGR_DPE_SLOT_POLICY_REG_OFFSET,
                   reg);
  // TODO(#30665): sec_mmio_writes currently does not work > The reason is if
  // we start an advance operation then the HW will set this register
  // afterwards. However the sec_mmio_check_value() function still expects the
  // written 0 value! When fixing this issue the keymgr_dpe_unittest.cc must
  // reflect the changes too!
  abs_mmio_write32(
      sc_keymgr_dpe_base() + KEYMGR_DPE_SLOT_POLICY_REGWEN_REG_OFFSET, 0);
}

sc_keymgr_dpe_state_t sc_keymgr_dpe_state_get(void) {
  uint32_t reg_state = abs_mmio_read32(sc_keymgr_dpe_base() +
                                       KEYMGR_DPE_WORKING_STATE_REG_OFFSET);
  return (sc_keymgr_dpe_state_t)bitfield_field32_read(
      reg_state, KEYMGR_DPE_WORKING_STATE_STATE_FIELD);
}

uint32_t sc_keymgr_dpe_err_code_get(void) { return last_err_code_; }

/**
 * Checks the state of the key manager and compares against the provided
 * value.
 */
rom_error_t sc_keymgr_dpe_state_check(sc_keymgr_dpe_state_t expected_state) {
  return expected_state_check(expected_state);
}

/**
 * Generate a key manager dpe key and sideload to the requested block.
 */
rom_error_t sc_keymgr_dpe_generate_key(
    const sc_keymgr_dpe_dest_t destination,
    sc_keymgr_dpe_diversification_t diversification) {
  if (launder32(diversification.sel_src_slot) >=
      KEYMGR_DPE_PARAM_NUM_MAX_HW_SLOT) {
    return kErrorKeymgrInternal;
  }
  HARDENED_CHECK_LT(diversification.sel_src_slot,
                    KEYMGR_DPE_PARAM_NUM_MAX_HW_SLOT);

  // Wait until the keymgr dpe has finished any previous operation
  // Keys can only be generated in the Available state
  HARDENED_RETURN_IF_ERROR(expected_state_check(kScKeymgrDPEStateAvailable));
  HARDENED_RETURN_IF_ERROR(ensure_kmac_configured());

  // Determine if destination enforce either the HW or SW key
  const uint32_t ops =
      (destination == kScKeymgrDPEDestNone)
          ? KEYMGR_DPE_CONTROL_SHADOWED_OPERATION_VALUE_GENERATE_SW_OUTPUT
          : KEYMGR_DPE_CONTROL_SHADOWED_OPERATION_VALUE_GENERATE_HW_OUTPUT;

  // Set the current key version
  sc_keymgr_dpe_key_ver_set(diversification.version);

  // Set the salt value for the key generation
  for (size_t i = 0; i < kScKeymgrDPESaltNumWords; ++i) {
    abs_mmio_write32(sc_keymgr_dpe_base() + KEYMGR_DPE_SALT_0_REG_OFFSET +
                         i * sizeof(uint32_t),
                     diversification.salt[i]);
  }

  // Set the control register entries
  sc_keymgr_dpe_control_reg_set(kScKeymgrDPEUseAdditionalHwBinding, ops,
                                destination, diversification.sel_src_slot, 0);

  // Start the advance operation
  sc_keymgr_dpe_start_operation();

  // Blocks until the key is generated
  return sc_keymgr_dpe_wait_until_done();
}

/**
 * Read the generated sw key.
 */
rom_error_t sc_keymgr_dpe_read_key(uint32_t *share0, uint32_t *share1) {
  // Return a error if the keymgr_dpe is not idle
  HARDENED_RETURN_IF_ERROR(keymgr_dpe_is_idle());
  // To avoid side-channel leakage, first randomize the destination buffers
  // using memshred and then read the key.
  hardened_memshred(share0, kScKeymgrDPEKeyNumWords);
  hardened_memcpy(share0,
                  (uint32_t *)(sc_keymgr_dpe_base() +
                               KEYMGR_DPE_SW_SHARE0_OUTPUT_0_REG_OFFSET),
                  kScKeymgrDPEKeyNumWords);
  hardened_memshred(share1, kScKeymgrDPEKeyNumWords);
  hardened_memcpy(share1,
                  (uint32_t *)(sc_keymgr_dpe_base() +
                               KEYMGR_DPE_SW_SHARE1_OUTPUT_0_REG_OFFSET),
                  kScKeymgrDPEKeyNumWords);
  return kErrorOk;
}

/**
 * Clear the requested sideloaded key slot.
 */
rom_error_t sc_keymgr_dpe_clear_key(sc_keymgr_dpe_dest_t destination) {
  uint32_t reg = 0;
  // Return an error if the keymgr_dpe is not idle
  HARDENED_RETURN_IF_ERROR(keymgr_dpe_is_idle());

  // Set SIDELOAD_CLEAR to begin continuously clearing the requested slot.
  reg = bitfield_field32_write(reg, KEYMGR_DPE_SIDELOAD_CLEAR_VAL_FIELD,
                               destination);
  abs_mmio_write32(sc_keymgr_dpe_base() + KEYMGR_DPE_SIDELOAD_CLEAR_REG_OFFSET,
                   reg);

  // Read back the value (hardening measure).
  uint32_t sideload_clear = abs_mmio_read32(
      sc_keymgr_dpe_base() + KEYMGR_DPE_SIDELOAD_CLEAR_REG_OFFSET);
  if (bitfield_field32_read(
          sideload_clear, KEYMGR_DPE_SIDELOAD_CLEAR_VAL_FIELD) != destination) {
    return kErrorKeymgrInternal;
  }

  // Stop continuous clearing.
  reg = 0;
  reg = bitfield_field32_write(reg, KEYMGR_DPE_SIDELOAD_CLEAR_VAL_FIELD,
                               KEYMGR_DPE_SIDELOAD_CLEAR_VAL_VALUE_NONE);
  abs_mmio_write32(sc_keymgr_dpe_base() + KEYMGR_DPE_SIDELOAD_CLEAR_REG_OFFSET,
                   reg);

  return kErrorOk;
}

/**
 * Enforces that only sw bindings are used for the advancement.
 */
rom_error_t sc_keymgr_dpe_advance_dpe_context(
    sc_keymgr_dpe_advance_data_t adv_data) {
  HARDENED_RETURN_IF_ERROR(expected_state_check(kScKeymgrDPEStateAvailable));
  return sc_keymgr_dpe_advance(kScKeymgrDPEUseExclusiveSwBinding, adv_data);
}

/**
 * Write into the lock register for the UDS.
 */
void sc_keymgr_dpe_lock_uds(void) {
  SEC_MMIO_ASSERT_WRITE_INCREMENT(kScKeymgrDPESecMmioLockUds, 1);
  sec_mmio_write32(
      sc_keymgr_dpe_base() + KEYMGR_DPE_LOAD_ROOT_KEY_LOCK_REG_OFFSET,
      kMultiBitBool4True << KEYMGR_DPE_LOAD_ROOT_KEY_LOCK_LOCK_OFFSET);
}

/**
 * Set `ENFORCE_SW_BINDING` to enforce sw-binding-only DPE context derivation.
 */
rom_error_t sc_keymgr_dpe_enforce_sw_binding(void) {
  abs_mmio_write32(
      sc_keymgr_dpe_base() + KEYMGR_DPE_ENFORCE_SW_BINDING_REG_OFFSET,
      kMultiBitBool4True << KEYMGR_DPE_ENFORCE_SW_BINDING_ENFORCE_OFFSET);

  // Writing `kMultiBitBool4True` must always read back as `kMultiBitBool4True`,
  // anything else is a fault.
  uint32_t enforce = bitfield_field32_read(
      abs_mmio_read32(sc_keymgr_dpe_base() +
                      KEYMGR_DPE_ENFORCE_SW_BINDING_REG_OFFSET),
      KEYMGR_DPE_ENFORCE_SW_BINDING_ENFORCE_FIELD);
  if (launder32(enforce) != kMultiBitBool4True) {
    return kErrorKeymgrInternal;
  }
  HARDENED_CHECK_EQ(enforce, kMultiBitBool4True);
  return kErrorOk;
}

/**
 * Load the UDS into the provided destination slot.
 */
rom_error_t sc_keymgr_dpe_load_uds(uint32_t sel_dst_slot) {
  // Verify the destination slot is empty.
  sc_keymgr_dpe_metadata_t metadata;
  HARDENED_RETURN_IF_ERROR(sc_keymgr_dpe_get_metadata(sel_dst_slot, &metadata));
  if (launder32(metadata.valid) != kHardenedBoolFalse) {
    return kErrorKeymgrInternal;
  }
  HARDENED_CHECK_EQ(metadata.valid, kHardenedBoolFalse);

  // Set the control register entries
  sc_keymgr_dpe_control_reg_set(
      kScKeymgrDPEUseAdditionalHwBinding,
      KEYMGR_DPE_CONTROL_SHADOWED_OPERATION_VALUE_LOAD_ROOT_KEY,
      KEYMGR_DPE_CONTROL_SHADOWED_DEST_SEL_VALUE_NONE, 0, sel_dst_slot);

  // Start the load operation
  sc_keymgr_dpe_start_operation();
  HARDENED_RETURN_IF_ERROR(sc_keymgr_dpe_wait_until_done());

  // Verify the slot holds the UDS with the default max key version and policy.
  return sc_keymgr_dpe_check_metadata(sel_dst_slot, kUdsMaxKeyVersion,
                                      kScKeymgrDPEBootStageCreator,
                                      &kUdsPolicy);
}

/**
 * Executes the first advance call to load the UDS in the selected slot and
 * sets the keymgr_dpe FSM to available.
 */
rom_error_t sc_keymgr_dpe_advance_initial(const uint32_t sel_dst_slot_uds) {
  // Verify the reset state
  HARDENED_RETURN_IF_ERROR(expected_state_check(kScKeymgrDPEStateReset));

  // Set the control register entries
  sc_keymgr_dpe_control_reg_set(
      kScKeymgrDPEUseAdditionalHwBinding,
      KEYMGR_DPE_CONTROL_SHADOWED_OPERATION_VALUE_ADVANCE,
      KEYMGR_DPE_CONTROL_SHADOWED_DEST_SEL_VALUE_NONE, 0, sel_dst_slot_uds);

  // Start the advance operation
  sc_keymgr_dpe_start_operation();

  // Wait until UDS is loaded
  HARDENED_RETURN_IF_ERROR(sc_keymgr_dpe_wait_until_done());

  // Verify the available state
  HARDENED_RETURN_IF_ERROR(expected_state_check(kScKeymgrDPEStateAvailable));

  // Verify the UDS slot holds the default metadata and boot stage Creator (0).
  return sc_keymgr_dpe_check_metadata(sel_dst_slot_uds, kUdsMaxKeyVersion,
                                      kScKeymgrDPEBootStageCreator,
                                      &kUdsPolicy);
}

/**
 * Sets the binding registers / key version registers and advances the
 * UDS into the creator keys (sealing and attestation).
 */
rom_error_t sc_keymgr_dpe_advance_creator(
    sc_keymgr_dpe_advance_data_t adv_data_sealing,
    sc_keymgr_dpe_advance_data_t adv_data_attestation) {
  // Sanity checks: sealing must erase parent; attestation may erase or retain.
  if ((launder32(adv_data_sealing.policy.parent) !=
       kScKeymgrDPESlotPolEraseParent) ||
      ((adv_data_attestation.policy.parent != kScKeymgrDPESlotPolEraseParent) &&
       (adv_data_attestation.policy.parent !=
        kScKeymgrDPESlotPolRetainParent))) {
    return kErrorKeymgrInternal;
  }
  HARDENED_CHECK_EQ(adv_data_sealing.policy.parent,
                    kScKeymgrDPESlotPolEraseParent);

  // Verify the keymgr_dpe is in the correct FSM state
  HARDENED_RETURN_IF_ERROR(expected_state_check(kScKeymgrDPEStateAvailable));

  // Advance the sealing key chain
  HARDENED_RETURN_IF_ERROR(sc_keymgr_dpe_advance(
      kScKeymgrDPEUseAdditionalHwBinding, adv_data_sealing));
  HARDENED_RETURN_IF_ERROR(sc_keymgr_dpe_wait_until_done());

  // Load the UDS into the attestation source slot
  HARDENED_RETURN_IF_ERROR(
      sc_keymgr_dpe_load_uds(adv_data_attestation.sel_src_slot));

  // Advance the attestation key chain
  HARDENED_RETURN_IF_ERROR(sc_keymgr_dpe_advance(
      kScKeymgrDPEUseAdditionalHwBinding, adv_data_attestation));
  HARDENED_RETURN_IF_ERROR(sc_keymgr_dpe_wait_until_done());

  // Verify both keys hold the expected metadata and boot stage CreatorInt (1).
  // Note: The expected boot stages assume a keymgr_dpe with four boot stages
  // (`NumBootStages == 4`).
  HARDENED_RETURN_IF_ERROR(sc_keymgr_dpe_check_metadata(
      adv_data_sealing.sel_dst_slot, adv_data_sealing.version,
      kScKeymgrDPEBootStageCreatorInt, &adv_data_sealing.policy));
  return sc_keymgr_dpe_check_metadata(
      adv_data_attestation.sel_dst_slot, adv_data_attestation.version,
      kScKeymgrDPEBootStageCreatorInt, &adv_data_attestation.policy);
}

/**
 * Sets the binding registers / key version registers and advances the
 * sealing and attestation keys into the next intermediate keys.
 *
 * Shared by `sc_keymgr_dpe_advance_creator_int()` and
 * `sc_keymgr_dpe_advance_owner_int()`, which only differ in the boot stage
 * the advanced keys have to report.
 *
 * @param adv_data_sealing All required data for the sealing key.
 * @param adv_data_attestation All required data for the attestation key.
 * @param expected_boot_stage Boot stage both slots must hold after the advance.
 * @return The result of the advance call.
 */
static rom_error_t sc_keymgr_dpe_advance_int_keys(
    sc_keymgr_dpe_advance_data_t adv_data_sealing,
    sc_keymgr_dpe_advance_data_t adv_data_attestation,
    sc_keymgr_dpe_boot_stage_t expected_boot_stage) {
  // Sanity checks: sealing always advances in-place with EraseParent on a
  // valid slot disjoint from attestation; attestation (src, dst) slots are
  // validated against the parent slot's stored policy below.
  if ((launder32(adv_data_sealing.sel_src_slot) !=
       adv_data_sealing.sel_dst_slot) ||
      (launder32(adv_data_sealing.sel_src_slot) >=
       KEYMGR_DPE_PARAM_NUM_MAX_HW_SLOT) ||
      (launder32(adv_data_sealing.sel_src_slot) ==
       adv_data_attestation.sel_src_slot) ||
      (launder32(adv_data_sealing.sel_src_slot) ==
       adv_data_attestation.sel_dst_slot) ||
      (launder32(adv_data_sealing.policy.parent) !=
       kScKeymgrDPESlotPolEraseParent) ||
      ((adv_data_attestation.policy.parent != kScKeymgrDPESlotPolEraseParent) &&
       (adv_data_attestation.policy.parent !=
        kScKeymgrDPESlotPolRetainParent))) {
    return kErrorKeymgrInternal;
  }
  HARDENED_CHECK_EQ(adv_data_sealing.sel_src_slot,
                    adv_data_sealing.sel_dst_slot);
  HARDENED_CHECK_LT(adv_data_sealing.sel_src_slot,
                    KEYMGR_DPE_PARAM_NUM_MAX_HW_SLOT);
  HARDENED_CHECK_NE(adv_data_sealing.sel_src_slot,
                    adv_data_attestation.sel_src_slot);
  HARDENED_CHECK_NE(adv_data_sealing.sel_src_slot,
                    adv_data_attestation.sel_dst_slot);
  HARDENED_CHECK_EQ(adv_data_sealing.policy.parent,
                    kScKeymgrDPESlotPolEraseParent);
  HARDENED_RETURN_IF_ERROR(expected_state_check(kScKeymgrDPEStateAvailable));
  HARDENED_RETURN_IF_ERROR(validate_advance_slots(
      adv_data_attestation.sel_src_slot, adv_data_attestation.sel_dst_slot));

  // Advance the sealing key
  HARDENED_RETURN_IF_ERROR(sc_keymgr_dpe_advance(
      kScKeymgrDPEUseAdditionalHwBinding, adv_data_sealing));
  HARDENED_RETURN_IF_ERROR(sc_keymgr_dpe_wait_until_done());

  // Advance the attestation key
  HARDENED_RETURN_IF_ERROR(sc_keymgr_dpe_advance(
      kScKeymgrDPEUseAdditionalHwBinding, adv_data_attestation));
  HARDENED_RETURN_IF_ERROR(sc_keymgr_dpe_wait_until_done());

  // Verify keys hold the expected metadata and boot stage.
  HARDENED_RETURN_IF_ERROR(sc_keymgr_dpe_check_metadata(
      adv_data_sealing.sel_dst_slot, adv_data_sealing.version,
      expected_boot_stage, &adv_data_sealing.policy));
  return sc_keymgr_dpe_check_metadata(
      adv_data_attestation.sel_dst_slot, adv_data_attestation.version,
      expected_boot_stage, &adv_data_attestation.policy);
}

/**
 * Sets the binding registers / key version registers and advances the
 * creator keys into the creator int keys (sealing and attestation).
 */
rom_error_t sc_keymgr_dpe_advance_creator_int(
    sc_keymgr_dpe_advance_data_t adv_data_sealing,
    sc_keymgr_dpe_advance_data_t adv_data_attestation) {
  // The creator int keys report boot stage OwnerInt (2).
  return sc_keymgr_dpe_advance_int_keys(adv_data_sealing, adv_data_attestation,
                                        kScKeymgrDPEBootStageOwnerInt);
}

/**
 * Sets the binding registers / key version registers and advances the
 * creator int keys into the owner int keys (sealing and attestation).
 */
rom_error_t sc_keymgr_dpe_advance_owner_int(
    sc_keymgr_dpe_advance_data_t adv_data_sealing,
    sc_keymgr_dpe_advance_data_t adv_data_attestation) {
  // The owner int keys report boot stage Owner (3).
  return sc_keymgr_dpe_advance_int_keys(adv_data_sealing, adv_data_attestation,
                                        kScKeymgrDPEBootStageOwner);
}

/**
 * Sets the binding registers / key version registers and advances the
 * owner int keys into the owner keys (sealing and attestation).
 */
rom_error_t sc_keymgr_dpe_advance_owner(
    sc_keymgr_dpe_advance_data_t adv_data_sealing,
    sc_keymgr_dpe_advance_data_t adv_data_attestation) {
  // Sanity checks: sealing advances in-place on a valid slot disjoint from
  // attestation; attestation (src, dst) slots are validated against the parent
  // slot's stored policy below.
  if ((launder32(adv_data_sealing.sel_src_slot) !=
       adv_data_sealing.sel_dst_slot) ||
      (launder32(adv_data_sealing.sel_src_slot) >=
       KEYMGR_DPE_PARAM_NUM_MAX_HW_SLOT) ||
      (launder32(adv_data_sealing.sel_src_slot) ==
       adv_data_attestation.sel_src_slot) ||
      (launder32(adv_data_sealing.sel_src_slot) ==
       adv_data_attestation.sel_dst_slot)) {
    return kErrorKeymgrInternal;
  }
  HARDENED_CHECK_EQ(adv_data_sealing.sel_src_slot,
                    adv_data_sealing.sel_dst_slot);
  HARDENED_CHECK_LT(adv_data_sealing.sel_src_slot,
                    KEYMGR_DPE_PARAM_NUM_MAX_HW_SLOT);
  HARDENED_CHECK_NE(adv_data_sealing.sel_src_slot,
                    adv_data_attestation.sel_src_slot);
  HARDENED_CHECK_NE(adv_data_sealing.sel_src_slot,
                    adv_data_attestation.sel_dst_slot);
  HARDENED_RETURN_IF_ERROR(expected_state_check(kScKeymgrDPEStateAvailable));
  HARDENED_RETURN_IF_ERROR(validate_advance_slots(
      adv_data_attestation.sel_src_slot, adv_data_attestation.sel_dst_slot));

  // Advance the sealing key
  HARDENED_RETURN_IF_ERROR(sc_keymgr_dpe_advance(
      kScKeymgrDPEUseAdditionalHwBinding, adv_data_sealing));
  HARDENED_RETURN_IF_ERROR(sc_keymgr_dpe_wait_until_done());

  // Advance the attestation key
  HARDENED_RETURN_IF_ERROR(sc_keymgr_dpe_advance(
      kScKeymgrDPEUseAdditionalHwBinding, adv_data_attestation));
  HARDENED_RETURN_IF_ERROR(sc_keymgr_dpe_wait_until_done());

  // Verify both keys hold the expected metadata and boot stage Runtime (4).
  HARDENED_RETURN_IF_ERROR(sc_keymgr_dpe_check_metadata(
      adv_data_sealing.sel_dst_slot, adv_data_sealing.version,
      kScKeymgrDPEBootStageRuntime, &adv_data_sealing.policy));
  return sc_keymgr_dpe_check_metadata(
      adv_data_attestation.sel_dst_slot, adv_data_attestation.version,
      kScKeymgrDPEBootStageRuntime, &adv_data_attestation.policy);
}

/**
 * Erase the DPE context of any slot.
 */
rom_error_t sc_keymgr_dpe_erase_slot(uint32_t sel_dst_slot) {
  // Set the control register entries
  sc_keymgr_dpe_control_reg_set(
      kScKeymgrDPEUseAdditionalHwBinding,
      KEYMGR_DPE_CONTROL_SHADOWED_OPERATION_VALUE_ERASE_SLOT,
      KEYMGR_DPE_CONTROL_SHADOWED_DEST_SEL_VALUE_NONE, 0, sel_dst_slot);

  // Start the advance operation
  sc_keymgr_dpe_start_operation();

  // Wait until the erase operation has finished
  HARDENED_RETURN_IF_ERROR(sc_keymgr_dpe_wait_until_done());

  // Verify the slot no longer holds a valid DPE context.
  sc_keymgr_dpe_metadata_t metadata;
  HARDENED_RETURN_IF_ERROR(sc_keymgr_dpe_get_metadata(sel_dst_slot, &metadata));
  if (launder32(metadata.valid) != kHardenedBoolFalse) {
    return kErrorKeymgrInternal;
  }
  HARDENED_CHECK_EQ(metadata.valid, kHardenedBoolFalse);
  return kErrorOk;
}

/**
 * Reads back the metadata of a keymgr_dpe HW slot.
 */
rom_error_t sc_keymgr_dpe_get_metadata(uint32_t slot,
                                       sc_keymgr_dpe_metadata_t *metadata) {
  if (launder32(slot) >= KEYMGR_DPE_PARAM_NUM_MAX_HW_SLOT) {
    return kErrorKeymgrInternal;
  }
  HARDENED_CHECK_LT(slot, KEYMGR_DPE_PARAM_NUM_MAX_HW_SLOT);

  metadata->max_key_version = abs_mmio_read32(
      sc_keymgr_dpe_base() + KEYMGR_DPE_METADATA_LOW_0_REG_OFFSET +
      slot * sizeof(uint32_t));

  uint32_t reg_high = abs_mmio_read32(sc_keymgr_dpe_base() +
                                      KEYMGR_DPE_METADATA_HIGH_0_REG_OFFSET +
                                      slot * sizeof(uint32_t));
  metadata->valid =
      bitfield_bit32_read(reg_high, KEYMGR_DPE_METADATA_HIGH_0_VALID_0_BIT)
          ? kHardenedBoolTrue
          : kHardenedBoolFalse;
  metadata->boot_stage = (sc_keymgr_dpe_boot_stage_t)bitfield_field32_read(
      reg_high, KEYMGR_DPE_METADATA_HIGH_0_BOOT_STAGE_0_FIELD);

  metadata->slot_policy.child = bitfield_bit32_read(
      reg_high, KEYMGR_DPE_METADATA_HIGH_0_ALLOW_CHILD_POLICY_0_BIT);
  metadata->slot_policy.expo = bitfield_bit32_read(
      reg_high, KEYMGR_DPE_METADATA_HIGH_0_EXPORTABLE_POLICY_0_BIT);
  metadata->slot_policy.parent = bitfield_bit32_read(
      reg_high, KEYMGR_DPE_METADATA_HIGH_0_RETAIN_PARENT_POLICY_0_BIT);
  metadata->slot_policy.keygen = bitfield_bit32_read(
      reg_high, KEYMGR_DPE_METADATA_HIGH_0_ALLOW_KEYGEN_POLICY_0_BIT);

  return kErrorOk;
}

/**
 * Checks that a keymgr_dpe HW slot holds a valid DPE context with the expected
 * maximum key version, boot stage and slot policy.
 */
rom_error_t sc_keymgr_dpe_check_metadata(
    uint32_t slot, uint32_t expected_max_key_version,
    sc_keymgr_dpe_boot_stage_t expected_boot_stage,
    const sc_keymgr_dpe_policies_t *expected_policy) {
  sc_keymgr_dpe_metadata_t metadata;
  HARDENED_RETURN_IF_ERROR(sc_keymgr_dpe_get_metadata(slot, &metadata));
  if (launder32(metadata.valid) != kHardenedBoolTrue ||
      launder32(metadata.max_key_version) != expected_max_key_version ||
      launder32(metadata.boot_stage) != expected_boot_stage ||
      launder32(metadata.slot_policy.child) != expected_policy->child ||
      launder32(metadata.slot_policy.expo) != expected_policy->expo ||
      launder32(metadata.slot_policy.parent) != expected_policy->parent ||
      launder32(metadata.slot_policy.keygen) != expected_policy->keygen) {
    return kErrorKeymgrInternal;
  }
  HARDENED_CHECK_EQ(metadata.valid, kHardenedBoolTrue);
  HARDENED_CHECK_EQ(metadata.max_key_version, expected_max_key_version);
  HARDENED_CHECK_EQ(metadata.boot_stage, expected_boot_stage);
  HARDENED_CHECK_EQ(metadata.slot_policy.child, expected_policy->child);
  HARDENED_CHECK_EQ(metadata.slot_policy.expo, expected_policy->expo);
  HARDENED_CHECK_EQ(metadata.slot_policy.parent, expected_policy->parent);
  HARDENED_CHECK_EQ(metadata.slot_policy.keygen, expected_policy->keygen);
  return kErrorOk;
}

rom_error_t sc_keymgr_dpe_find_active_slot(sc_keymgr_dpe_boot_stage_t stage,
                                           uint32_t *slot) {
  if (slot == NULL) {
    return kErrorDiceKeymgrSlotInvalid;
  }
  sc_keymgr_dpe_state_t state = sc_keymgr_dpe_state_get();
  if (launder32(state) != kScKeymgrDPEStateAvailable) {
    return kErrorDiceKeymgrSlotInvalid;
  }
  HARDENED_CHECK_EQ(state, kScKeymgrDPEStateAvailable);

  uint32_t found_slot = 0;
  size_t match_count = 0;
  uint32_t i = 1;
  // Scan all non-zero slots (Slot 0 is reserved for sealing). Uninstantiated
  // slots are tied to `valid = 0` in RTL (`keymgr_dpe.sv`), so scanning up to
  // `KEYMGR_DPE_PARAM_NUM_MAX_HW_SLOT` is multi-top safe.
  for (; launder32(i) < KEYMGR_DPE_PARAM_NUM_MAX_HW_SLOT; ++i) {
    uint32_t reg_high = abs_mmio_read32(sc_keymgr_dpe_base() +
                                        KEYMGR_DPE_METADATA_HIGH_0_REG_OFFSET +
                                        i * sizeof(uint32_t));
    hardened_bool_t valid =
        bitfield_bit32_read(reg_high, KEYMGR_DPE_METADATA_HIGH_0_VALID_0_BIT)
            ? kHardenedBoolTrue
            : kHardenedBoolFalse;
    sc_keymgr_dpe_boot_stage_t slot_stage =
        (sc_keymgr_dpe_boot_stage_t)bitfield_field32_read(
            reg_high, KEYMGR_DPE_METADATA_HIGH_0_BOOT_STAGE_0_FIELD);
    if (launder32(valid) == kHardenedBoolTrue &&
        launder32(slot_stage) == stage) {
      HARDENED_CHECK_EQ(valid, kHardenedBoolTrue);
      HARDENED_CHECK_EQ(slot_stage, stage);
      found_slot = i;
      ++match_count;
    }
  }
  HARDENED_CHECK_EQ(i, KEYMGR_DPE_PARAM_NUM_MAX_HW_SLOT);
  if (launder32(match_count) != 1) {
    return kErrorDiceKeymgrSlotInvalid;
  }
  HARDENED_CHECK_EQ(match_count, 1);
  HARDENED_CHECK_GT(found_slot, 0);
  HARDENED_CHECK_LT(found_slot, KEYMGR_DPE_PARAM_NUM_MAX_HW_SLOT);
  *slot = found_slot;
  return kErrorOk;
}

/**
 * Advances the keymgr dpe into the disable state. All keys store in the
 * sideloaded interface are continuously scrambled.
 */
rom_error_t sc_keymgr_dpe_disable(void) {
  // Check if we are in the available state (Stalls until all ops are done)
  HARDENED_RETURN_IF_ERROR(expected_state_check(kScKeymgrDPEStateAvailable));

  // According to the documentation for the SIDELOAD_CLEAR register, an invalid
  // destination will enable continuous clearing of all destinations.
  abs_mmio_write32(sc_keymgr_dpe_base() + KEYMGR_DPE_SIDELOAD_CLEAR_REG_OFFSET,
                   UINT32_MAX);

  // Set the control register entries
  sc_keymgr_dpe_control_reg_set(
      kScKeymgrDPEUseExclusiveSwBinding,
      KEYMGR_DPE_CONTROL_SHADOWED_OPERATION_VALUE_DISABLE,
      KEYMGR_DPE_CONTROL_SHADOWED_DEST_SEL_VALUE_NONE, 0, 0);

  // Start the advance operation
  sc_keymgr_dpe_start_operation();
  // Wait until keymgr_dpe is finished and verify if state if disabled
  return expected_state_check(kScKeymgrDPEStateDisabled);
}

/**
 * Generate a key manager key and sideload to the OTBN block.
 */
rom_error_t sc_keymgr_dpe_generate_key_otbn(
    sc_keymgr_dpe_diversification_t diversification) {
  return sc_keymgr_dpe_generate_key(kScKeymgrDPEDestOtbn, diversification);
}

/**
 * Clear OTBN's sideloaded key slot.
 */
rom_error_t sc_keymgr_dpe_clear_sideload_key_otbn(void) {
  return sc_keymgr_dpe_clear_key(kScKeymgrDPEDestOtbn);
}
