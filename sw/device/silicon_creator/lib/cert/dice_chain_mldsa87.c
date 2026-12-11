// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include <stdalign.h>
#include <stddef.h>
#include <stdint.h>

#include "hw/top/dt/otp_ctrl.h"  // Generated.
#include "sw/device/lib/base/abs_mmio.h"
#include "sw/device/lib/base/hardened.h"
#include "sw/device/lib/base/hardened_memory.h"
#include "sw/device/lib/base/macros.h"
#include "sw/device/lib/base/memory.h"
#include "sw/device/lib/crypto/drivers/entropy.h"
#include "sw/device/silicon_creator/lib/base/imm_cdi0_handoff.h"
#include "sw/device/silicon_creator/lib/base/sec_mmio.h"
#include "sw/device/silicon_creator/lib/cert/cert.h"
#include "sw/device/silicon_creator/lib/cert/dice_chain.h"
#include "sw/device/silicon_creator/lib/cert/dice_keys.h"
#include "sw/device/silicon_creator/lib/cert/dice_mldsa87_x509.h"
#include "sw/device/silicon_creator/lib/cert/dice_storage_rram.h"
#include "sw/device/silicon_creator/lib/cert/otbn_mldsa_attest.h"
#include "sw/device/silicon_creator/lib/dbg_print.h"
#include "sw/device/silicon_creator/lib/drivers/hmac.h"
#include "sw/device/silicon_creator/lib/drivers/keymgr_dpe.h"
#include "sw/device/silicon_creator/lib/drivers/kmac.h"
#include "sw/device/silicon_creator/lib/drivers/lifecycle.h"
#include "sw/device/silicon_creator/lib/drivers/otbn.h"
#include "sw/device/silicon_creator/lib/drivers/watchdog.h"
#include "sw/device/silicon_creator/lib/error.h"
#include "sw/device/silicon_creator/lib/keymgr_dpe_binding_value.h"
#include "sw/device/silicon_creator/lib/manifest.h"
#include "sw/device/silicon_creator/lib/ownership/datatypes.h"

#include "hw/top/keymgr_dpe_regs.h"  // Generated.
#include "hw/top/otp_ctrl_regs.h"    // Generated.

enum {
  /** Keymgr DPE fixed slot for sealing context. */
  kKeymgrDPESealSlot = 0,
  /**
   * Matches `kShutdownErrorRedactNone` in `shutdown.h` (duplicated locally so
   * `dice_mldsa87_x509` avoids linking `shutdown.c` into `IMM_ROM_EXT`).
   */
  kDiceErrorRedactNone = 0xe2290aa5,
  /** Keymgr DPE primary slot for attestation context (`UDS`, `CDI_1`). */
  kKeymgrDPEAttestSlot = 1,
  /** Keymgr DPE alternate slot for attestation context (`CreatorInt`, `CDI_0`).
   */
  kKeymgrDPEAttestAltSlot = 2,
};

static const sc_keymgr_dpe_policies_t kKeymgrDPEDefaultPolicy = {
    .child = kScKeymgrDPESlotPolAllowChild,
    .expo = kScKeymgrDPESlotPolNoExport,
    .parent = kScKeymgrDPESlotPolEraseParent,
    .keygen = kScKeymgrDPESlotPolAllowKeygen,
};

// TODO(#31823): Verify these static sw binding values for the CreatorIntKey.
// Must match `sw/device/silicon_creator/lib/cert/dice_chain.c` and
// `sw/device/silicon_creator/lib/drivers/keymgr_dpe_functest.c`.
const keymgr_dpe_binding_value_t kDiceChainCreatorIntSealBindingValue = {
    .data = {0x84794d9a, 0x8f8dbc8f, 0x983c982c, 0x9a1c6781, 0xcb547343,
             0x92b7cd91, 0xcb2cfb9d, 0xd1224a62}};
const keymgr_dpe_binding_value_t kDiceChainCreatorIntAttestBindingValue = {
    .data = {0x09a1dd87, 0x67acaa58, 0x33f0d0df, 0xddb8e842, 0xa18ac2e0,
             0x004207d0, 0x40f41d3c, 0x5b4a9a20}};

/**
 * Off-stack `.bss` state for pure ML-DSA-87 X.509 DICE attestation.
 *
 * Reuses `imm_cdi0_handoff.cert[8192]` as the 8 KiB certificate/scratch buffer
 * across both `IMM_ROM_EXT` and mutable `ROM_EXT` (after flushing/shredding any
 * pending `CDI_0` handoff). Shredded via `hardened_memshred()` on stage exit.
 */
typedef struct dice_mldsa87_state {
  dice_mldsa87_workspace_t workspace;
  hardened_bool_t dice_active;
  hardened_bool_t cached_valid;
  alignas(4) cert_key_id_t cached_key_id;
  hardened_bool_t cdi1_dirty;
  size_t cdi1_cert_len;
  cert_key_id_t cdi1_key_id;
} dice_mldsa87_state_t;

static_assert(sizeof(dice_mldsa87_state_t) % sizeof(uint32_t) == 0,
              "dice_mldsa87_state_t must be word-sized for shredding");
static_assert(sizeof(cert_key_id_t) % sizeof(uint32_t) == 0,
              "cert_key_id_t must be word-sized for hardened comparison");
static_assert(offsetof(dice_mldsa87_state_t, cached_key_id) %
                      sizeof(uint32_t) ==
                  0,
              "cached_key_id must be word-aligned for hardened comparison");

static dice_mldsa87_state_t dice_state;

typedef struct dice_diag_snapshot {
  hardened_bool_t allowed;
  uint32_t otbn_err;
  uint32_t otbn_insn;
  uint32_t dpe_err;
} dice_diag_snapshot_t;

/**
 * Fills `dst` with the bitwise inverse of `peer` using volatile writes so
 * dead-store elimination cannot remove poisoning before computing a key ID.
 */
static void poison_inverted_words(uint32_t *dst, const uint32_t *peer,
                                  size_t num_words) {
  volatile uint32_t *vdst = dst;
  size_t i = 0;
  for (; launderw(i) < num_words; ++i) {
    vdst[i] = launder32(~peer[i]);
  }
  HARDENED_CHECK_EQ(i, num_words);
}

/**
 * Returns `kHardenedBoolTrue` only when detailed DICE diagnostics are allowed:
 * `TEST_UNLOCKED*`, `RMA`, or `DEV` with unredacted
 * `OWNER_SW_CFG_ROM_ERROR_REPORTING`. Fails closed in `PROD` and `PROD_END`.
 */
OT_WARN_UNUSED_RESULT
static hardened_bool_t dice_diag_allowed(void) {
  lifecycle_state_t lc_state = lifecycle_state_get();
  switch (launder32(lc_state)) {
    case kLcStateTest:
      HARDENED_CHECK_EQ(lc_state, kLcStateTest);
      return kHardenedBoolTrue;
    case kLcStateRma:
      HARDENED_CHECK_EQ(lc_state, kLcStateRma);
      return kHardenedBoolTrue;
    case kLcStateDev: {
      HARDENED_CHECK_EQ(lc_state, kLcStateDev);
      uint32_t policy = abs_mmio_read32(
          dt_otp_ctrl_primary_reg_block(kDtOtpCtrl) +
          OTP_CTRL_SW_CFG_WINDOW_REG_OFFSET +
          OTP_CTRL_PARAM_OWNER_SW_CFG_ROM_ERROR_REPORTING_OFFSET);
      if (launder32(policy) == kDiceErrorRedactNone) {
        HARDENED_CHECK_EQ(policy, kDiceErrorRedactNone);
        return kHardenedBoolTrue;
      }
      return kHardenedBoolFalse;
    }
    default:
      return kHardenedBoolFalse;
  }
}

/**
 * Captures OTBN and `keymgr_dpe` diagnostic CSRs prior to scrubbing when
 * permitted by `dice_diag_allowed()`.
 */
static dice_diag_snapshot_t dice_diag_capture(void) {
  dice_diag_snapshot_t snap = {.allowed = kHardenedBoolFalse};
  hardened_bool_t allowed = dice_diag_allowed();
  if (launder32(allowed) == kHardenedBoolTrue) {
    HARDENED_CHECK_EQ(allowed, kHardenedBoolTrue);
    snap.allowed = kHardenedBoolTrue;
    snap.otbn_err = sc_otbn_err_bits_get();
    snap.otbn_insn = sc_otbn_instruction_count_get();
    snap.dpe_err = sc_keymgr_dpe_err_code_get();
  }
  return snap;
}

/**
 * Prints a previously captured diagnostic snapshot after all scrubbing and
 * OTBN cleanup have completed.
 */
static void dice_diag_emit(const char *stage, rom_error_t err,
                           const dice_diag_snapshot_t *snap) {
  if (launder32(snap->allowed) == kHardenedBoolTrue) {
    HARDENED_CHECK_EQ(snap->allowed, kHardenedBoolTrue);
    dbg_printf("dice %s err=%x otbn_err=%x otbn_insn=%x dpe_err=%x\r\n", stage,
               err, snap->otbn_err, snap->otbn_insn, snap->dpe_err);
  }
}

/**
 * Returns whether the SECRET2 OTP partition has been locked.
 */
OT_WARN_UNUSED_RESULT
static hardened_bool_t dice_secret2_locked(void) {
  uint32_t base = dt_otp_ctrl_primary_reg_block(kDtOtpCtrl);
  uint32_t digest_lo =
      sec_mmio_read32(base + OTP_CTRL_SECRET2_DIGEST_0_REG_OFFSET);
  uint32_t digest_hi =
      sec_mmio_read32(base + OTP_CTRL_SECRET2_DIGEST_1_REG_OFFSET);
  if (launder32(digest_lo) == 0 && launder32(digest_hi) == 0) {
    HARDENED_CHECK_EQ(digest_lo | digest_hi, 0);
    return kHardenedBoolFalse;
  }
  HARDENED_CHECK_NE(digest_lo | digest_hi, 0);
  return kHardenedBoolTrue;
}

/**
 * Clears OTBN sideload keys unconditionally and wipes OTBN IMEM/DMEM whenever
 * OTBN is not locked.
 */
static void otbn_cleanup_best_effort(void) {
  OT_DISCARD(sc_keymgr_dpe_clear_sideload_key_otbn());
  if (sc_otbn_busy_wait_for_done() == kErrorOk &&
      sc_otbn_dmem_sec_wipe() == kErrorOk) {
    OT_DISCARD(sc_otbn_imem_sec_wipe());
  }
}

/**
 * Shreds the `.bss` workspace buffer (leaving control flags intact when called
 * mid-stage, or shredding the full state on final exit).
 */
static void shred_workspace(void) {
  hardened_memshred((uint32_t *)&dice_state.workspace,
                    sizeof(dice_state.workspace) / sizeof(uint32_t));
}

/**
 * Verifies that `active_slot` is the only valid non-zero DPE attestation slot
 * and matches `expected_boot_stage`.
 */
OT_WARN_UNUSED_RESULT
static rom_error_t check_only_active_attest_slot(
    uint32_t active_slot, sc_keymgr_dpe_boot_stage_t expected_boot_stage) {
  sc_keymgr_dpe_metadata_t metadata;
  hardened_bool_t active_verified = kHardenedBoolFalse;
  uint32_t i = 1;
  for (; launder32(i) < KEYMGR_DPE_PARAM_NUM_MAX_HW_SLOT; ++i) {
    HARDENED_RETURN_IF_ERROR(sc_keymgr_dpe_get_metadata(i, &metadata));
    if (launder32(i) == active_slot) {
      HARDENED_CHECK_EQ(i, active_slot);
      if (launder32(metadata.valid) != kHardenedBoolTrue) {
        return kErrorDiceKeymgrSlotInvalid;
      }
      HARDENED_CHECK_EQ(metadata.valid, kHardenedBoolTrue);
      if (launder32(metadata.boot_stage) != expected_boot_stage) {
        return kErrorDiceKeymgrSlotInvalid;
      }
      HARDENED_CHECK_EQ(metadata.boot_stage, expected_boot_stage);
      active_verified = kHardenedBoolTrue;
    } else {
      HARDENED_CHECK_NE(i, active_slot);
      if (launder32(metadata.valid) != kHardenedBoolFalse) {
        return kErrorDiceKeymgrSlotInvalid;
      }
      HARDENED_CHECK_EQ(metadata.valid, kHardenedBoolFalse);
    }
  }
  HARDENED_CHECK_EQ(i, KEYMGR_DPE_PARAM_NUM_MAX_HW_SLOT);
  if (launder32(active_verified) != kHardenedBoolTrue) {
    return kErrorDiceKeymgrSlotInvalid;
  }
  HARDENED_CHECK_EQ(active_verified, kHardenedBoolTrue);
  return kErrorOk;
}

rom_error_t dice_chain_entropy_complex_init(void) {
  return (rom_error_t)entropy_complex_init(kHardenedBoolFalse).value;
}

rom_error_t dice_chain_init(void) {
  memset(&dice_state, 0, sizeof(dice_state));
  dice_state.dice_active = kHardenedBoolFalse;
  dice_state.cached_valid = kHardenedBoolFalse;
  dice_state.cdi1_dirty = kHardenedBoolFalse;

  // On SECRET2-unlocked boots (e.g., unpersonalized DEV/RMA bringup), Mask ROM
  // leaves keymgr_dpe in Reset; require both unlocked SECRET2 and verified
  // Reset state before marking DICE inactive so a single fault cannot skip DICE
  // advances.
  hardened_bool_t secret2_locked = dice_secret2_locked();
  if (launder32(secret2_locked) == kHardenedBoolFalse) {
    HARDENED_CHECK_EQ(secret2_locked, kHardenedBoolFalse);
    HARDENED_CHECK_EQ(dice_secret2_locked(), kHardenedBoolFalse);
    HARDENED_RETURN_IF_ERROR(sc_keymgr_dpe_state_check(kScKeymgrDPEStateReset));
    return kErrorOk;
  }
  HARDENED_CHECK_EQ(secret2_locked, kHardenedBoolTrue);

  if (launder32(sc_keymgr_dpe_state_get()) != kScKeymgrDPEStateAvailable) {
    return kErrorDiceKeymgrSlotInvalid;
  }
  HARDENED_CHECK_EQ(sc_keymgr_dpe_state_get(), kScKeymgrDPEStateAvailable);
  dice_state.dice_active = kHardenedBoolTrue;
  return kErrorOk;
}

rom_error_t dice_chain_attestation_silicon(void) {
  HARDENED_RETURN_IF_ERROR(dice_chain_entropy_complex_init());
  HARDENED_RETURN_IF_ERROR(kmac_keymgr_configure());

  sc_keymgr_dpe_entropy_reseed_interval_set(UINT16_MAX);
  SEC_MMIO_WRITE_INCREMENT(kScKeymgrDPESecMmioReseedIntervalSet);

  return sc_keymgr_dpe_advance_initial(kKeymgrDPESealSlot);
}

rom_error_t dice_chain_attestation_creator(
    const keymgr_dpe_binding_value_t *rom_measurement,
    const manifest_t *rom_manifest) {
  keymgr_dpe_binding_value_t seal_binding_value;
  memcpy(&seal_binding_value, &rom_manifest->binding_value,
         sizeof(keymgr_dpe_binding_value_t));

  const sc_keymgr_dpe_advance_data_t adv_sealing_data = {
      .sel_src_slot = kKeymgrDPESealSlot,
      .sel_dst_slot = kKeymgrDPESealSlot,
      .policy = kKeymgrDPEDefaultPolicy,
      .binding_value = &seal_binding_value,
      .version = rom_manifest->max_key_version,
  };

  sc_keymgr_dpe_policies_t attest_policy = kKeymgrDPEDefaultPolicy;
  attest_policy.parent = kScKeymgrDPESlotPolRetainParent;
  const sc_keymgr_dpe_advance_data_t adv_attestation_data = {
      .sel_src_slot = kKeymgrDPEAttestSlot,
      .sel_dst_slot = kKeymgrDPEAttestSlot,
      .policy = attest_policy,
      .binding_value = rom_measurement,
      .version = rom_manifest->max_key_version,
  };

  SEC_MMIO_WRITE_INCREMENT(2 * (kScKeymgrDPESecMmioSwBindingSet +
                                kScKeymgrDPESecMmioMaxVerSet +
                                kScKeymgrDPESecMmioSlotPolicy));
  return sc_keymgr_dpe_advance_creator(adv_sealing_data, adv_attestation_data);
}

rom_error_t dice_chain_attestation_creator_keygen(void) {
  // Pure ML-DSA-87 derives `UDS.pk` atomically inside `otbn_mldsa_attest_sign`
  // only when `CDI_0` needs regeneration, avoiding an unnecessary OTBN keygen
  // on warm boots.
  return kErrorOk;
}

/**
 * Verifies that DICE may be inactive (only permitted when SECRET2 is unlocked
 * and hardware `keymgr_dpe` remains in `Reset`).
 */
OT_WARN_UNUSED_RESULT
static rom_error_t check_dice_inactive_allowed(void) {
  HARDENED_CHECK_EQ(dice_secret2_locked(), kHardenedBoolFalse);
  return sc_keymgr_dpe_state_check(kScKeymgrDPEStateReset);
}

rom_error_t dice_chain_immutable_section_check(void) {
  if (launder32(dice_state.dice_active) != kHardenedBoolTrue) {
    return check_dice_inactive_allowed();
  }
  HARDENED_CHECK_EQ(dice_state.dice_active, kHardenedBoolTrue);

  // Read-only EmulRegionA integrity check for CDI_0 (Page 4 + Pages 8..23).
  // Reuses `imm_cdi0_handoff.cert` as the 8 KiB scratch buffer; header stays
  // zeroed until `dice_chain_attestation_owner_int()` mints on cache miss.
  return dice_storage_rram_check(kDiceStorageStageCdi0, imm_cdi0_handoff.cert,
                                 sizeof(imm_cdi0_handoff.cert),
                                 &dice_state.cached_key_id,
                                 &dice_state.cached_valid);
}

rom_error_t dice_chain_attestation_creator_int(
    const manifest_t *rom_ext_manifest) {
  if (launder32(dice_state.dice_active) != kHardenedBoolTrue) {
    return check_dice_inactive_allowed();
  }
  HARDENED_CHECK_EQ(dice_state.dice_active, kHardenedBoolTrue);

  const sc_keymgr_dpe_advance_data_t adv_sealing_data = {
      .sel_src_slot = kKeymgrDPESealSlot,
      .sel_dst_slot = kKeymgrDPESealSlot,
      .policy = kKeymgrDPEDefaultPolicy,
      .binding_value = &kDiceChainCreatorIntSealBindingValue,
      .version = rom_ext_manifest->max_key_version,
  };

  // Slot 1 (UDS) has RetainParent=1, so advance into empty Slot 2 with
  // EraseParent=0 while keeping UDS alive in Slot 1 until CDI_0 is endorsed.
  const sc_keymgr_dpe_advance_data_t adv_attestation_data = {
      .sel_src_slot = kKeymgrDPEAttestSlot,
      .sel_dst_slot = kKeymgrDPEAttestAltSlot,
      .policy = kKeymgrDPEDefaultPolicy,
      .binding_value = &kDiceChainCreatorIntAttestBindingValue,
      .version = rom_ext_manifest->max_key_version,
  };

  SEC_MMIO_WRITE_INCREMENT(2 * (kScKeymgrDPESecMmioSwBindingSet +
                                kScKeymgrDPESecMmioMaxVerSet +
                                kScKeymgrDPESecMmioSlotPolicy));
  rom_error_t err =
      sc_keymgr_dpe_advance_creator_int(adv_sealing_data, adv_attestation_data);
  if (launder32(err) != kErrorOk) {
    dice_diag_snapshot_t diag = dice_diag_capture();
    dice_diag_emit("creator_int", err, &diag);
    return err;
  }
  HARDENED_CHECK_EQ(err, kErrorOk);
  return kErrorOk;
}

rom_error_t dice_chain_attestation_owner_int(
    const keymgr_dpe_binding_value_t *rom_ext_measurement,
    const manifest_t *rom_ext_manifest) {
  if (launder32(dice_state.dice_active) != kHardenedBoolTrue) {
    return check_dice_inactive_allowed();
  }
  HARDENED_CHECK_EQ(dice_state.dice_active, kHardenedBoolTrue);

  keymgr_dpe_binding_value_t seal_binding_value = {
      .data = {rom_ext_manifest->identifier, 0}};
  const sc_keymgr_dpe_advance_data_t adv_sealing_data = {
      .sel_src_slot = kKeymgrDPESealSlot,
      .sel_dst_slot = kKeymgrDPESealSlot,
      .policy = kKeymgrDPEDefaultPolicy,
      .binding_value = &seal_binding_value,
      .version = rom_ext_manifest->max_key_version,
  };

  // Derive CDI_0 in-place in Slot 2 with RetainParent=1 so mutable ROM_EXT can
  // advance CDI_0 -> CDI_1 into Slot 1 while retaining CDI_0 for endorsement.
  sc_keymgr_dpe_policies_t cdi0_policy = kKeymgrDPEDefaultPolicy;
  cdi0_policy.parent = kScKeymgrDPESlotPolRetainParent;
  const sc_keymgr_dpe_advance_data_t adv_attestation_data = {
      .sel_src_slot = kKeymgrDPEAttestAltSlot,
      .sel_dst_slot = kKeymgrDPEAttestAltSlot,
      .policy = cdi0_policy,
      .binding_value = rom_ext_measurement,
      .version = rom_ext_manifest->max_key_version,
  };

  SEC_MMIO_WRITE_INCREMENT(2 * (kScKeymgrDPESecMmioSwBindingSet +
                                kScKeymgrDPESecMmioMaxVerSet +
                                kScKeymgrDPESecMmioSlotPolicy));
  rom_error_t err =
      sc_keymgr_dpe_advance_owner_int(adv_sealing_data, adv_attestation_data);
  if (launder32(err) != kErrorOk) {
    dice_diag_snapshot_t diag = dice_diag_capture();
    shred_workspace();
    dice_diag_emit("owner_int_adv", err, &diag);
    return err;
  }
  HARDENED_CHECK_EQ(err, kErrorOk);

  watchdog_pet();

  // Derive CDI_0.pk from Slot 2 via hardware sideloading.
  err = otbn_mldsa_attest_keygen(
      kKeymgrDPEAttestAltSlot, &kMldsa87Cdi0KeymgrDiversifier,
      kDiceKeyCdi0SeedIdx, &dice_state.workspace.pk_or_sig.subject_pubkey,
      /*tr=*/NULL);
  if (launder32(err) != kErrorOk) {
    dice_diag_snapshot_t diag = dice_diag_capture();
    shred_workspace();
    otbn_cleanup_best_effort();
    dice_diag_emit("cdi0_keygen", err, &diag);
    return err;
  }
  HARDENED_CHECK_EQ(err, kErrorOk);

  alignas(4) cert_key_id_t cdi0_key_id;
  poison_inverted_words((uint32_t *)cdi0_key_id,
                        (const uint32_t *)dice_state.cached_key_id,
                        sizeof(cert_key_id_t) / sizeof(uint32_t));
  dice_mldsa87_compute_key_id(&dice_state.workspace.pk_or_sig.subject_pubkey,
                              &cdi0_key_id);

  // Compare derived CDI_0 Key ID against cached Page 4 metadata.
  hardened_bool_t cache_hit = kHardenedBoolFalse;
  if (launder32(dice_state.cached_valid) == kHardenedBoolTrue) {
    HARDENED_CHECK_EQ(dice_state.cached_valid, kHardenedBoolTrue);
    cache_hit = hardened_memeq((const uint32_t *)cdi0_key_id,
                               (const uint32_t *)dice_state.cached_key_id,
                               sizeof(cert_key_id_t) / sizeof(uint32_t));
  }

  if (launder32(cache_hit) != kHardenedBoolTrue) {
    watchdog_pet();
    size_t cert_len = sizeof(imm_cdi0_handoff.cert);
    err = dice_mldsa87_cdi_0_cert_build(
        (const hmac_digest_t *)rom_ext_measurement->data,
        rom_ext_manifest->security_version, &cdi0_key_id, kKeymgrDPEAttestSlot,
        &dice_state.workspace, imm_cdi0_handoff.cert, &cert_len);
    if (launder32(err) != kErrorOk) {
      dice_diag_snapshot_t diag = dice_diag_capture();
      hardened_memshred((uint32_t *)cdi0_key_id,
                        sizeof(cdi0_key_id) / sizeof(uint32_t));
      hardened_memshred((uint32_t *)&imm_cdi0_handoff,
                        sizeof(imm_cdi0_handoff) / sizeof(uint32_t));
      shred_workspace();
      otbn_cleanup_best_effort();
      dice_diag_emit("cdi0_sign", err, &diag);
      return err;
    }
    HARDENED_CHECK_EQ(err, kErrorOk);
    imm_cdi0_handoff.cert_len = (uint32_t)cert_len;
    imm_cdi0_handoff.reserved = 0;
    memcpy(imm_cdi0_handoff.key_id, cdi0_key_id, sizeof(cdi0_key_id));
    memset(imm_cdi0_handoff.pad, 0, sizeof(imm_cdi0_handoff.pad));
    imm_cdi0_handoff.flags = kImmCdi0HandoffFlagDirty;
    imm_cdi0_handoff.magic = kImmCdi0HandoffMagic;
  } else {
    HARDENED_CHECK_EQ(cache_hit, kHardenedBoolTrue);
  }
  hardened_memshred((uint32_t *)cdi0_key_id,
                    sizeof(cdi0_key_id) / sizeof(uint32_t));

  // Erase retained UDS parent slot (Slot 1), audit unused slots, shred local
  // `.bss` state (preserving `.imm_cdi0_handoff`), and wipe OTBN before exiting
  // IMM_ROM_EXT.
  hardened_memshred((uint32_t *)&dice_state,
                    sizeof(dice_state) / sizeof(uint32_t));
  otbn_cleanup_best_effort();
  err = sc_keymgr_dpe_erase_slot(kKeymgrDPEAttestSlot);
  if (launder32(err) != kErrorOk) {
    dice_diag_snapshot_t diag = dice_diag_capture();
    hardened_memshred((uint32_t *)&imm_cdi0_handoff,
                      sizeof(imm_cdi0_handoff) / sizeof(uint32_t));
    dice_diag_emit("uds_erase", err, &diag);
    return err;
  }
  HARDENED_CHECK_EQ(err, kErrorOk);
  err = check_only_active_attest_slot(kKeymgrDPEAttestAltSlot,
                                      kScKeymgrDPEBootStageOwner);
  if (launder32(err) != kErrorOk) {
    hardened_memshred((uint32_t *)&imm_cdi0_handoff,
                      sizeof(imm_cdi0_handoff) / sizeof(uint32_t));
    return err;
  }
  HARDENED_CHECK_EQ(err, kErrorOk);
  return kErrorOk;
}

rom_error_t dice_chain_rom_ext_check(void) {
  // Flush any newly minted CDI_0 certificate handed off from IMM_ROM_EXT and
  // unconditionally shred `.imm_cdi0_handoff` so mutable ROM_EXT can reuse
  // `imm_cdi0_handoff.cert[8192]` as its 8 KiB scratch/output buffer.
  rom_error_t flush_err = kErrorOk;
  if (launder32(imm_cdi0_handoff.magic) == kImmCdi0HandoffMagic) {
    HARDENED_CHECK_EQ(imm_cdi0_handoff.magic, kImmCdi0HandoffMagic);
    if (launder32(dice_state.dice_active) == kHardenedBoolTrue) {
      HARDENED_CHECK_EQ(dice_state.dice_active, kHardenedBoolTrue);
      uint8_t pad_or = 0;
      size_t i = 0;
      for (; launderw(i) < sizeof(imm_cdi0_handoff.pad); ++i) {
        pad_or |= imm_cdi0_handoff.pad[i];
      }
      HARDENED_CHECK_EQ(i, sizeof(imm_cdi0_handoff.pad));
      if (launder32(imm_cdi0_handoff.flags) == kImmCdi0HandoffFlagDirty &&
          launder32(imm_cdi0_handoff.reserved) == 0 && launder32(pad_or) == 0 &&
          launder32(imm_cdi0_handoff.cert_len) >= 4 &&
          launder32(imm_cdi0_handoff.cert_len) <= kImmCdi0HandoffMaxCertBytes) {
        dbg_puts("warning: CDI_0 certificate not valid; updating\r\n");
        cert_key_id_t handoff_key_id;
        memcpy(&handoff_key_id, imm_cdi0_handoff.key_id,
               sizeof(handoff_key_id));
        flush_err = dice_storage_rram_write(
            kDiceStorageStageCdi0, &handoff_key_id, imm_cdi0_handoff.cert,
            sizeof(imm_cdi0_handoff.cert), imm_cdi0_handoff.cert_len);
      } else {
        flush_err = kErrorDiceCertSlotCorrupted;
      }
    }
  } else {
    HARDENED_CHECK_NE(imm_cdi0_handoff.magic, kImmCdi0HandoffMagic);
  }
  hardened_memshred((uint32_t *)&imm_cdi0_handoff,
                    sizeof(imm_cdi0_handoff) / sizeof(uint32_t));
  HARDENED_RETURN_IF_ERROR(flush_err);

  if (launder32(dice_state.dice_active) != kHardenedBoolTrue) {
    return check_dice_inactive_allowed();
  }
  HARDENED_CHECK_EQ(dice_state.dice_active, kHardenedBoolTrue);

  // Read-only EmulRegionA integrity check for CDI_1 (Page 5 + Pages 24..39).
  return dice_storage_rram_check(kDiceStorageStageCdi1, imm_cdi0_handoff.cert,
                                 sizeof(imm_cdi0_handoff.cert),
                                 &dice_state.cached_key_id,
                                 &dice_state.cached_valid);
}

rom_error_t dice_chain_attestation_owner(
    const manifest_t *owner_manifest,
    keymgr_dpe_binding_value_t *bl0_measurement,
    hmac_digest_t *owner_measurement, hmac_digest_t *owner_history_hash,
    keymgr_dpe_binding_value_t *sealing_binding,
    owner_app_domain_t key_domain) {
  // On SECRET2-unlocked boots, verify both OTP digest and keymgr_dpe Reset
  // state before skipping CDI_1 derivation.
  if (launder32(dice_state.dice_active) != kHardenedBoolTrue) {
    return check_dice_inactive_allowed();
  }
  HARDENED_CHECK_EQ(dice_state.dice_active, kHardenedBoolTrue);

  // Discover the active CDI_0 attestation slot via hardware metadata and
  // advance into the alternate empty non-zero slot (2 -> 1 today, or 1 -> 2
  // under future UDS_1).
  uint32_t cdi0_slot = 0;
  HARDENED_RETURN_IF_ERROR(
      sc_keymgr_dpe_find_active_slot(kScKeymgrDPEBootStageOwner, &cdi0_slot));
  uint32_t cdi1_slot = (cdi0_slot == kKeymgrDPEAttestSlot)
                           ? kKeymgrDPEAttestAltSlot
                           : kKeymgrDPEAttestSlot;

  static_assert(
      sizeof(hmac_digest_t) == sizeof(keymgr_dpe_binding_value_t),
      "Expect the keymgr binding value to be the same size as a sha256 digest");

  hmac_digest_t attest_measurement;
  hmac_sha256_configure(false);
  hmac_sha256_start();
  hmac_sha256_update(bl0_measurement, sizeof(*bl0_measurement));
  hmac_sha256_update(owner_measurement, sizeof(*owner_measurement));
  hmac_sha256_process();
  hmac_sha256_final(&attest_measurement);

  const sc_keymgr_dpe_advance_data_t adv_sealing_data = {
      .sel_src_slot = kKeymgrDPESealSlot,
      .sel_dst_slot = kKeymgrDPESealSlot,
      .policy = kKeymgrDPEDefaultPolicy,
      .binding_value = sealing_binding,
      .version = owner_manifest->max_key_version,
  };

  sc_keymgr_dpe_advance_data_t adv_attestation_data = {
      .sel_src_slot = cdi0_slot,
      .sel_dst_slot = cdi1_slot,
      .policy = kKeymgrDPEDefaultPolicy,
      .binding_value = (keymgr_dpe_binding_value_t *)&attest_measurement,
      .version = owner_manifest->max_key_version,
  };

  SEC_MMIO_WRITE_INCREMENT(2 * (kScKeymgrDPESecMmioSwBindingSet +
                                kScKeymgrDPESecMmioMaxVerSet +
                                kScKeymgrDPESecMmioSlotPolicy));
  rom_error_t err =
      sc_keymgr_dpe_advance_owner(adv_sealing_data, adv_attestation_data);
  if (launder32(err) != kErrorOk) {
    dice_diag_snapshot_t diag = dice_diag_capture();
    shred_workspace();
    dice_diag_emit("owner_adv", err, &diag);
    return err;
  }
  HARDENED_CHECK_EQ(err, kErrorOk);

  watchdog_pet();

  // Derive CDI_1.pk from `cdi1_slot` via hardware sideloading.
  err = otbn_mldsa_attest_keygen(
      cdi1_slot, &kMldsa87Cdi1KeymgrDiversifier, kDiceKeyCdi1SeedIdx,
      &dice_state.workspace.pk_or_sig.subject_pubkey, /*tr=*/NULL);
  if (launder32(err) != kErrorOk) {
    dice_diag_snapshot_t diag = dice_diag_capture();
    shred_workspace();
    otbn_cleanup_best_effort();
    dice_diag_emit("cdi1_keygen", err, &diag);
    return err;
  }
  HARDENED_CHECK_EQ(err, kErrorOk);

  alignas(4) cert_key_id_t cdi1_key_id;
  poison_inverted_words((uint32_t *)cdi1_key_id,
                        (const uint32_t *)dice_state.cached_key_id,
                        sizeof(cert_key_id_t) / sizeof(uint32_t));
  dice_mldsa87_compute_key_id(&dice_state.workspace.pk_or_sig.subject_pubkey,
                              &cdi1_key_id);

  hardened_bool_t cache_hit = kHardenedBoolFalse;
  if (launder32(dice_state.cached_valid) == kHardenedBoolTrue) {
    HARDENED_CHECK_EQ(dice_state.cached_valid, kHardenedBoolTrue);
    cache_hit = hardened_memeq((const uint32_t *)cdi1_key_id,
                               (const uint32_t *)dice_state.cached_key_id,
                               sizeof(cert_key_id_t) / sizeof(uint32_t));
  }

  if (launder32(cache_hit) != kHardenedBoolTrue) {
    dbg_puts("warning: CDI_1 certificate not valid; updating\r\n");
    watchdog_pet();
    size_t cert_len = sizeof(imm_cdi0_handoff.cert);
    err = dice_mldsa87_cdi_1_cert_build(
        (const hmac_digest_t *)bl0_measurement, owner_measurement,
        owner_history_hash, owner_manifest->security_version, key_domain,
        &cdi1_key_id, cdi0_slot, &dice_state.workspace, imm_cdi0_handoff.cert,
        &cert_len);
    if (launder32(err) != kErrorOk) {
      dice_diag_snapshot_t diag = dice_diag_capture();
      hardened_memshred((uint32_t *)cdi1_key_id,
                        sizeof(cdi1_key_id) / sizeof(uint32_t));
      shred_workspace();
      hardened_memshred((uint32_t *)&imm_cdi0_handoff,
                        sizeof(imm_cdi0_handoff) / sizeof(uint32_t));
      otbn_cleanup_best_effort();
      dice_diag_emit("cdi1_sign", err, &diag);
      return err;
    }
    HARDENED_CHECK_EQ(err, kErrorOk);
    dice_state.cdi1_cert_len = cert_len;
    memcpy(&dice_state.cdi1_key_id, &cdi1_key_id, sizeof(cdi1_key_id));
    dice_state.cdi1_dirty = kHardenedBoolTrue;
  } else {
    HARDENED_CHECK_EQ(cache_hit, kHardenedBoolTrue);
  }
  hardened_memshred((uint32_t *)cdi1_key_id,
                    sizeof(cdi1_key_id) / sizeof(uint32_t));

  // Erase retained CDI_0 parent slot, audit unused slots, shred local
  // workspace, and wipe OTBN before handing off to BL0.
  shred_workspace();
  otbn_cleanup_best_effort();
  err = sc_keymgr_dpe_erase_slot(cdi0_slot);
  if (launder32(err) != kErrorOk) {
    dice_diag_snapshot_t diag = dice_diag_capture();
    hardened_memshred((uint32_t *)&imm_cdi0_handoff,
                      sizeof(imm_cdi0_handoff) / sizeof(uint32_t));
    dice_diag_emit("cdi0_erase", err, &diag);
    return err;
  }
  HARDENED_CHECK_EQ(err, kErrorOk);
  err = check_only_active_attest_slot(cdi1_slot, kScKeymgrDPEBootStageRuntime);
  if (launder32(err) != kErrorOk) {
    hardened_memshred((uint32_t *)&imm_cdi0_handoff,
                      sizeof(imm_cdi0_handoff) / sizeof(uint32_t));
    return err;
  }
  HARDENED_CHECK_EQ(err, kErrorOk);
  return kErrorOk;
}

rom_error_t dice_chain_flush_nvm(void) {
  rom_error_t flush_err = kErrorOk;
  if (launder32(dice_state.cdi1_dirty) == kHardenedBoolTrue) {
    HARDENED_CHECK_EQ(dice_state.cdi1_dirty, kHardenedBoolTrue);
    flush_err = dice_storage_rram_write(
        kDiceStorageStageCdi1, &dice_state.cdi1_key_id, imm_cdi0_handoff.cert,
        sizeof(imm_cdi0_handoff.cert), dice_state.cdi1_cert_len);
    dice_state.cdi1_dirty = kHardenedBoolFalse;
  } else {
    HARDENED_CHECK_EQ(dice_state.cdi1_dirty, kHardenedBoolFalse);
  }

  // Always shred `.bss` state, `.imm_cdi0_handoff`, and OTBN before BL0 boot.
  hardened_memshred((uint32_t *)&dice_state,
                    sizeof(dice_state) / sizeof(uint32_t));
  hardened_memshred((uint32_t *)&imm_cdi0_handoff,
                    sizeof(imm_cdi0_handoff) / sizeof(uint32_t));
  otbn_cleanup_best_effort();
  return flush_err;
}
