// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/silicon_creator/rom/lib/rom_attestation.h"

#include <assert.h>
#include <stdint.h>

#include "hw/top/dt/otp_ctrl.h"  // Generated.
#include "sw/device/lib/base/hardened.h"
#include "sw/device/lib/base/macros.h"
#include "sw/device/lib/base/memory.h"
#include "sw/device/silicon_creator/lib/base/sec_mmio.h"
#include "sw/device/silicon_creator/lib/drivers/hmac.h"
#include "sw/device/silicon_creator/lib/drivers/keymgr_dpe.h"
#include "sw/device/silicon_creator/lib/drivers/kmac.h"
#include "sw/device/silicon_creator/lib/drivers/otp.h"
#include "sw/device/silicon_creator/lib/drivers/rnd.h"
#include "sw/device/silicon_creator/lib/error.h"

#include "hw/top/otp_ctrl_regs.h"  // Generated.
#include "hw/top_earlgrey/sw/autogen/top_earlgrey.h"

/**
 * Keymgr dpe constant
 */
// TODO(#30777): Replace the hard-coded slot number
// Slot Number must match with the ones defined in dice_chain.c!
// Pre-defined slot id for the attestation / sealing key chain
enum {
  /**
   * Keymgr DPE default slot for sealing context
   */
  kKeymgrDPESealSlot = 0,
  /**
   * Keymgr DPE default slot for attestation context
   */
  kKeymgrDPEAttestSlot = 1,
};
// Default policy for newly derived DPE context
static const sc_keymgr_dpe_policies_t kKeymgrDPEDefaultPolicy = {
    .child = kScKeymgrDPESlotPolAllowChild,
    .expo = kScKeymgrDPESlotPolNoExport,
    .parent = kScKeymgrDPESlotPolEraseParent,
    .keygen = kScKeymgrDPESlotPolAllowKeygen,
};

/**
 * Measures the combination of software configuration OTP digests and the digest
 * of the secure boot keys.
 *
 * @param measurement Pointer to the measurement of the partitions.
 * @return rom_error_t Result of the operation.
 */
static rom_error_t rom_measure_otp_partitions(
    rom_ctx_t *ctx, keymgr_dpe_binding_value_t *measurement) {
  memset(measurement, (int)rnd_uint32(), sizeof(keymgr_dpe_binding_value_t));
  // These is no need to harden these data copies as any poisoning of the OTP
  // measurements will result in the derivation of a different UDS identity
  // which will not be endorsed. Hence we save the cycles of using sec_mmio.
  hmac_sha256_init();
  static_assert(
      (OTP_CTRL_CREATOR_SW_CFG_DIGEST_CREATOR_SW_CFG_DIGEST_FIELD_WIDTH *
       OTP_CTRL_CREATOR_SW_CFG_DIGEST_MULTIREG_COUNT / 8) == sizeof(uint64_t),
      "CreatorSwCfg OTP partition digest no longer 64 bits.");
  static_assert(
      (OTP_CTRL_OWNER_SW_CFG_DIGEST_OWNER_SW_CFG_DIGEST_FIELD_WIDTH *
       OTP_CTRL_OWNER_SW_CFG_DIGEST_MULTIREG_COUNT / 8) == sizeof(uint64_t),
      "OwnerSwCfg OTP partition digest no longer 64 bits.");
  hmac_sha256_update(
      (unsigned char *)(TOP_EARLGREY_OTP_CTRL_CORE_BASE_ADDR +
                        OTP_CTRL_SW_CFG_WINDOW_REG_OFFSET +
                        OTP_CTRL_PARAM_CREATOR_SW_CFG_DIGEST_OFFSET),
      sizeof(uint64_t));
  hmac_sha256_update(
      (unsigned char *)(TOP_EARLGREY_OTP_CTRL_CORE_BASE_ADDR +
                        OTP_CTRL_SW_CFG_WINDOW_REG_OFFSET +
                        OTP_CTRL_PARAM_OWNER_SW_CFG_DIGEST_OFFSET),
      sizeof(uint64_t));
  hmac_sha256_update(ctx->sigverify_ctx.keys.integrity_measurement.digest,
                     kHmacDigestNumBytes);
  hmac_sha256_process();
  hmac_digest_t otp_measurement;
  hmac_sha256_final(&otp_measurement);
  memcpy(measurement->data, otp_measurement.digest, kHmacDigestNumBytes);
  return kErrorOk;
}

/**
 * Checks if the keymgr_dpe is enabled by the OTP
 *
 * TODO(#30811): Read DISABLE_KEYMGR_DPE field to jump the CreatorRootKey
 * generation in the ROM section.
 *
 * @return kHardenedBoolTrue if the keymgr_dpe is enabled, kHardenedBoolFalse
 * otherwise.
 */
OT_WARN_UNUSED_RESULT
static hardened_bool_t rom_keymgr_dpe_enabled(void) {
  // TODO(#30811): Read DISABLE_KEYMGR_DPE field to jump the CreatorRootKey
  // generation in the ROM section.
  return kHardenedBoolTrue;
}

/**
 * Reads the keymgr_dpe KDF engine selection from the OTP.
 *
 * `OWNER_SW_CFG_ROM_KEYMGR_KDF_ENGINE_SELECTION` selects OTBN if set to
 * `kHardenedBoolTrue`, all other values select KMAC.
 *
 * @return The selected KDF engine.
 */
OT_WARN_UNUSED_RESULT
static sc_keymgr_dpe_kdf_engine_t rom_keymgr_dpe_fetch_kdf_engine(void) {
  uint32_t keymgr_dpe_kdf_engine_selection = otp_read32(
      OTP_CTRL_PARAM_OWNER_SW_CFG_ROM_KEYMGR_KDF_ENGINE_SELECTION_OFFSET);
  if (launder32(keymgr_dpe_kdf_engine_selection) == kHardenedBoolTrue) {
    HARDENED_CHECK_EQ(keymgr_dpe_kdf_engine_selection, kHardenedBoolTrue);
    return kScKeymgrDPEKdfEngineOtbn;
  }
  HARDENED_CHECK_NE(keymgr_dpe_kdf_engine_selection, kHardenedBoolTrue);
  return kScKeymgrDPEKdfEngineKmac;
}

/**
 * Returns whether the SECRET2 OTP partition has been locked.
 */
OT_WARN_UNUSED_RESULT
static hardened_bool_t rom_secret2_locked(void) {
  uint32_t base = dt_otp_ctrl_primary_reg_block(kDtOtpCtrl);
  uint32_t digest_lo =
      sec_mmio_read32(base + OTP_CTRL_SECRET2_DIGEST_0_REG_OFFSET);
  uint32_t digest_hi =
      sec_mmio_read32(base + OTP_CTRL_SECRET2_DIGEST_1_REG_OFFSET);
  if (launder32(digest_lo) == 0 && launder32(digest_hi) == 0) {
    return kHardenedBoolFalse;
  }
  HARDENED_CHECK_NE(digest_lo | digest_hi, 0);
  return kHardenedBoolTrue;
}

rom_error_t rom_attestation_init(rom_ctx_t *ctx, const manifest_t *manifest) {
  // The attestation measurement is either the OTP measurement or the binding
  // value from the manifest, depending on the OTP_MEAS_EN OTP switch.
  keymgr_dpe_binding_value_t attestation_measurement;
  uint32_t use_otp_measurement =
      otp_read32(OTP_CTRL_PARAM_OWNER_SW_CFG_ROM_KEYMGR_OTP_MEAS_EN_OFFSET);
  if (launder32(use_otp_measurement) == kHardenedBoolTrue) {
    HARDENED_CHECK_EQ(use_otp_measurement, kHardenedBoolTrue);
    HARDENED_RETURN_IF_ERROR(
        rom_measure_otp_partitions(ctx, &attestation_measurement));
  } else {
    HARDENED_CHECK_NE(use_otp_measurement, kHardenedBoolTrue);
    memcpy(&attestation_measurement, &manifest->binding_value,
           sizeof(attestation_measurement));
  }

  // Keymgr_dpe must be in the reset state
  HARDENED_RETURN_IF_ERROR(sc_keymgr_dpe_state_check(kScKeymgrDPEStateReset));

  // Load the KDF engine selection from the OTP OWNER_SW_CFG and write to the
  // corresponding register.
  SEC_MMIO_WRITE_INCREMENT(kScKeymgrDPESecMmioKdfEngineSet);
  sc_keymgr_dpe_kdf_engine_set(rom_keymgr_dpe_fetch_kdf_engine());

  // TODO(#30811): Read DISABLE_KEYMGR_DPE field to jump the CreatorRootKey
  // generation in the ROM section.
  hardened_bool_t keymgr_dpe_enabled = rom_keymgr_dpe_enabled();
  hardened_bool_t secret2_locked = rom_secret2_locked();
  if (launder32(keymgr_dpe_enabled) == kHardenedBoolTrue) {
    HARDENED_CHECK_EQ(keymgr_dpe_enabled, kHardenedBoolTrue);

    // Without a locked SECRET2 partition the hardware does not release the
    // creator root key, which results in a fatal error if the keymgr dpe
    // invokes any derivation operation. Thus leave the keymgr_dpe in reset and
    // let the next stage run.
    if (launder32(secret2_locked) == kHardenedBoolTrue) {
      HARDENED_CHECK_EQ(secret2_locked, kHardenedBoolTrue);

      // Lock the KDF engine selection unless
      // OWNER_SW_CFG_ROM_KEYMGR_KDF_ENGINE_SELECTION_REGWEN is
      // kHardenedBoolFalse.
      uint32_t keymgr_dpe_kdf_engine_selection_regwen = otp_read32(
          OTP_CTRL_PARAM_OWNER_SW_CFG_ROM_KEYMGR_KDF_ENGINE_SELECTION_REGWEN_OFFSET);
      if (launder32(keymgr_dpe_kdf_engine_selection_regwen) !=
          kHardenedBoolFalse) {
        HARDENED_CHECK_NE(keymgr_dpe_kdf_engine_selection_regwen,
                          kHardenedBoolFalse);
        SEC_MMIO_WRITE_INCREMENT(kScKeymgrDPESecMmioKdfEngineLock);
        sc_keymgr_dpe_kdf_engine_lock();
      } else {
        HARDENED_CHECK_EQ(keymgr_dpe_kdf_engine_selection_regwen,
                          kHardenedBoolFalse);
      }

      // Verify that the correct KDF engine is selected.
      HARDENED_RETURN_IF_ERROR(
          sc_keymgr_dpe_kdf_engine_check(rom_keymgr_dpe_fetch_kdf_engine()));

      // `rom_start.S` brings up EDN0 which provides randomness to the
      // keymgr_dpe. Configure here the kmac for keymgr operation.
      HARDENED_RETURN_IF_ERROR(kmac_keymgr_configure());

      // Set keymgr reseed interval. Start with the maximum value to avoid
      // entropy complex contention during the boot process.
      sc_keymgr_dpe_entropy_reseed_interval_set(UINT16_MAX);
      SEC_MMIO_WRITE_INCREMENT(kScKeymgrDPESecMmioReseedIntervalSet);

      // Advance the keymgr dpe into the Available state and load the UDS in
      // the selected DPE slot. The driver verifies the kKeymgrDPESealSlot holds
      // the UDS with boot stage set to BootStageCreator (0), the default
      // MaxKeyVersion and the default UDS policy.
      HARDENED_RETURN_IF_ERROR(
          sc_keymgr_dpe_advance_initial(kKeymgrDPESealSlot));
    } else {
      HARDENED_CHECK_EQ(secret2_locked, kHardenedBoolFalse);
      // TODO(#30830): Gracefully handle if secret2 is not locked. This option
      // should not brick the ROM code.
    }
  } else {
    HARDENED_CHECK_EQ(keymgr_dpe_enabled, kHardenedBoolFalse);
    // TODO(#30811): Verify all REGWEN register remain locked until the first
    // derivation in the Available state.
    // Bypass the CREATOR_ROOT_KEY generation in ROM according to issue #564
    // Store the SW binding value for the attestation key
    sc_keymgr_dpe_sw_binding_set(&attestation_measurement);
    SEC_MMIO_WRITE_INCREMENT(kScKeymgrDPESecMmioSwBindingSet);
    // Set the max key version
    sc_keymgr_dpe_max_ver_set(manifest->max_key_version);
    SEC_MMIO_WRITE_INCREMENT(kScKeymgrDPESecMmioMaxVerSet);
  }

  // Verify the values written by the sec_mmio... framework
  sec_mmio_check_values(rnd_uint32());
  sec_mmio_check_counters(/*expected_check_count=*/3);

  // TODO(#30811): Read DISABLE_KEYMGR_DPE field to jump the CreatorRootKey
  // generation in the ROM section.
  // Derive the CreatorRootKeys from the UDS
  if (launder32(keymgr_dpe_enabled) == kHardenedBoolTrue) {
    HARDENED_CHECK_EQ(keymgr_dpe_enabled, kHardenedBoolTrue);

    // Without a locked SECRET2 partition the hardware does not release the
    // creator root key, which results in a fatal error if the keymgr dpe
    // invokes any derivation operation. Thus leave the keymgr_dpe in reset and
    // let the next stage run.
    if (launder32(secret2_locked) == kHardenedBoolTrue) {
      HARDENED_CHECK_EQ(secret2_locked, kHardenedBoolTrue);

      // Verify the available state
      HARDENED_RETURN_IF_ERROR(
          sc_keymgr_dpe_state_check(kScKeymgrDPEStateAvailable));

      // Prepare the data to derive the sealing CreatorRootKey.
      keymgr_dpe_binding_value_t seal_binding_value = manifest->binding_value;
      const sc_keymgr_dpe_advance_data_t adv_sealing_data = {
          .sel_src_slot = kKeymgrDPESealSlot,
          .sel_dst_slot = kKeymgrDPESealSlot,
          .policy = kKeymgrDPEDefaultPolicy,
          .binding_value = &seal_binding_value,
          .version = manifest->max_key_version,
      };

      // Prepare the data to derive the attestation CreatorRootKey.
      // Before deriving the CreatorRootKey the driver loads the UDS
      // into the attestation slot. Therefore, the source register
      // points to an empty HW slot.
      const sc_keymgr_dpe_advance_data_t adv_attestation_data = {
          .sel_src_slot = kKeymgrDPEAttestSlot,
          .sel_dst_slot = kKeymgrDPEAttestSlot,
          .policy = kKeymgrDPEDefaultPolicy,
          .binding_value = &attestation_measurement,
          .version = manifest->max_key_version,
      };

      // Derive the attestation / sealing CreatorRootKey
      SEC_MMIO_WRITE_INCREMENT(2 * (kScKeymgrDPESecMmioSwBindingSet +
                                    kScKeymgrDPESecMmioMaxVerSet +
                                    kScKeymgrDPESecMmioSlotPolicy));

      // TODO(#32503): Support HKDF on the OTBN as a KDF

      // The driver verifies the kKeymgrDPESealSlot / kKeymgrDPEAttestSlot hold
      // keys with boot stage set to BootStageCreatorInt (1).
      HARDENED_RETURN_IF_ERROR(sc_keymgr_dpe_advance_creator(
          adv_sealing_data, adv_attestation_data));

      // Lock the keymgr_dpe load root key (UDS) operation
      uint32_t keymgr_dpe_load_root_key_lock_en = otp_read32(
          OTP_CTRL_PARAM_OWNER_SW_CFG_ROM_KEYMGR_LOAD_ROOT_KEY_LOCK_EN_OFFSET);
      if (launder32(keymgr_dpe_load_root_key_lock_en) != kHardenedBoolFalse) {
        HARDENED_CHECK_NE(keymgr_dpe_load_root_key_lock_en, kHardenedBoolFalse);
        SEC_MMIO_WRITE_INCREMENT(kScKeymgrDPESecMmioLockUds);
        sc_keymgr_dpe_lock_uds();
      } else {
        HARDENED_CHECK_EQ(keymgr_dpe_load_root_key_lock_en, kHardenedBoolFalse);
      }

    } else {
      HARDENED_CHECK_EQ(secret2_locked, kHardenedBoolFalse);
      // TODO(#30830): Gracefully handle if secret2 is not locked. This option
      // should not brick the ROM code.
    }
  }

  // Verify the values written by the sec_mmio... framework
  sec_mmio_check_values(rnd_uint32());
  sec_mmio_check_counters(/*expected_check_count=*/5);

  return kErrorOk;
}
