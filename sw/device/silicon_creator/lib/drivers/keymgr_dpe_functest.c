// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include <stdbool.h>
#include <stdint.h>

#include "sw/device/lib/arch/device.h"
#include "sw/device/lib/base/abs_mmio.h"
#include "sw/device/lib/base/macros.h"
#include "sw/device/lib/dif/dif_otp_ctrl.h"
#include "sw/device/lib/dif/dif_rstmgr.h"
#include "sw/device/lib/runtime/hart.h"
#include "sw/device/lib/runtime/log.h"
#include "sw/device/lib/runtime/print.h"
#include "sw/device/lib/testing/keymgr_dpe_testutils.h"
#include "sw/device/lib/testing/nvm_testutils.h"
#include "sw/device/lib/testing/otp_ctrl_testutils.h"
#include "sw/device/lib/testing/pwrmgr_testutils.h"
#include "sw/device/lib/testing/rstmgr_testutils.h"
#include "sw/device/lib/testing/test_framework/check.h"
#include "sw/device/lib/testing/test_framework/ottf_main.h"
#include "sw/device/silicon_creator/lib/base/chip.h"
#include "sw/device/silicon_creator/lib/base/sec_mmio.h"
#include "sw/device/silicon_creator/lib/drivers/keymgr_dpe.h"
#include "sw/device/silicon_creator/lib/drivers/kmac.h"
#include "sw/device/silicon_creator/lib/drivers/lifecycle.h"
#include "sw/device/silicon_creator/lib/drivers/retention_sram.h"
#include "sw/device/silicon_creator/lib/error.h"
#include "sw/device/silicon_creator/lib/keymgr_dpe_binding_value.h"
#include "sw/device/silicon_creator/lib/manifest.h"
#include "sw/device/silicon_creator/lib/manifest_def.h"

#include "hw/top/keymgr_dpe_regs.h"
#include "hw/top/kmac_regs.h"
#include "hw/top_earlgrey/sw/autogen/top_earlgrey.h"

/**
 * Software binding value associated with the ROM. Programmed by the ROM.
 */
static const keymgr_dpe_binding_value_t kBindingValueRom = {
    .data = {0x7c9b2405, 0x1841a738, 0xdb24005d, 0x4dbd6a17, 0x362f1673,
             0x1d8ede70, 0x0104d346, 0x1a0806c2},
};

/**
 * Software binding value associated with the ROM_EXT. Programmed by ROM.
 */
static const keymgr_dpe_binding_value_t kBindingValueRomExt = {
    .data = {0xdc96c23d, 0xaf36e268, 0xcb68ff71, 0xe92f76e2, 0xb8a8379d,
             0x426dc745, 0x19f5cff7, 0x4ec9c6d6},
};

/**
 * Software binding values associated with the CreatorIntKey. Programmed by the
 * immutable ROM_EXT section.
 *
 * Must match `kDiceChainCreatorIntSealBindingValue` and
 * `kDiceChainCreatorIntAttestBindingValue` in
 * `sw/device/silicon_creator/lib/cert/dice_chain.c`.
 */
static const keymgr_dpe_binding_value_t kBindingValueCreatorIntSealing = {
    .data = {0x84794d9a, 0x8f8dbc8f, 0x983c982c, 0x9a1c6781, 0xcb547343,
             0x92b7cd91, 0xcb2cfb9d, 0xd1224a62},
};
static const keymgr_dpe_binding_value_t kBindingValueCreatorIntAttestation = {
    .data = {0x09a1dd87, 0x67acaa58, 0x33f0d0df, 0xddb8e842, 0xa18ac2e0,
             0x004207d0, 0x40f41d3c, 0x5b4a9a20},
};

/**
 * Software binding value associated with BL0. Programmed by ROM_EXT.
 */
static const keymgr_dpe_binding_value_t kBindingValueBl0Attestation = {
    .data = {0xe4987b39, 0x3f83d390, 0xc2f3bbaf, 0x3195dbfa, 0x23fb480c,
             0xb012ae5e, 0xf1394d28, 0x1940ceeb},
};
static const keymgr_dpe_binding_value_t kBindingValueBl0Sealing = {
    .data = {0x195ef742, 0xab3063c1, 0x98411a23, 0x1fa03b22, 0xc0931e65,
             0xd3068ee2, 0x2950bf31, 0x749e21a3},
};

/**
 * Default DPE context policy (EraseParent).
 */
static const sc_keymgr_dpe_policies_t kDefaultPolicy = {
    .child = kScKeymgrDPESlotPolAllowChild,
    .parent = kScKeymgrDPESlotPolEraseParent,
    .expo = kScKeymgrDPESlotPolNoExport,
    .keygen = kScKeymgrDPESlotPolAllowKeygen,
};

/**
 * RetainParent DPE context policy used for UDS and CDI_0 attestation slots.
 */
static const sc_keymgr_dpe_policies_t kRetainParentPolicy = {
    .child = kScKeymgrDPESlotPolAllowChild,
    .parent = kScKeymgrDPESlotPolRetainParent,
    .expo = kScKeymgrDPESlotPolNoExport,
    .keygen = kScKeymgrDPESlotPolAllowKeygen,
};

enum {
  /** ROM key manager maximum version. */
  kMaxVerRom = 1,

  /** ROM_EXT key manager maximum version. */
  kMaxVerRomExt = 2,

  /** BL0 key manager maximum version. */
  kMaxVerBl0 = 3,

  /** Pre defined slots for each secret. */
  kSealingSlot = 0,
  kAttestationSlot = 1,
  kAttestationAltSlot = 2,
};

OTTF_DEFINE_TEST_CONFIG();

static void check_lock_otp_partition(const dif_otp_ctrl_t *otp) {
  bool is_computed;
  CHECK_DIF_OK(dif_otp_ctrl_is_digest_computed(otp, kDifOtpCtrlPartitionSecret2,
                                               &is_computed));
  if (is_computed) {
    uint64_t digest;
    CHECK_DIF_OK(
        dif_otp_ctrl_get_digest(otp, kDifOtpCtrlPartitionSecret2, &digest));
    LOG_INFO("OTP partition locked. Digest: %x-%x", ((uint32_t *)&digest)[0],
             ((uint32_t *)&digest)[1]);
    return;
  }
  CHECK_STATUS_OK(
      otp_ctrl_testutils_lock_partition(otp, kDifOtpCtrlPartitionSecret2, 0));
}

/**
 * Key manager configuration steps performed in ROM and the immutable ROM_EXT
 * section.
 */
rom_error_t keymgr_dpe_rom_test(void) {
  sc_keymgr_dpe_advance_data_t attestation_key = {
      .binding_value = &kBindingValueRom,
      .policy = kRetainParentPolicy,
      .sel_src_slot = kAttestationSlot,
      .sel_dst_slot = kAttestationSlot,
      .version = kMaxVerRom};
  sc_keymgr_dpe_advance_data_t sealing_key = {
      .binding_value = &kBindingValueRom,
      .policy = kDefaultPolicy,
      .sel_src_slot = kSealingSlot,
      .sel_dst_slot = kSealingSlot,
      .version = kMaxVerRom};

  // When the CreatorRootKey is derived by the rom code, it uses the maximum key
  // version from the manifest of this image.
  uint32_t creator_max_key_version = manifest_def_get()->max_key_version;

  // Bypass the CreatorRootKey when not in TEST_ROM as the key should already be
  // derived by the rom code.
  if (retention_sram_get()
          ->creator
          .reserved[ARRAYSIZE((retention_sram_t){0}.creator.reserved) - 1] ==
      TEST_ROM_IDENTIFIER) {
    // Bring the keymgr dpe out of the reset state and load the UDS.
    // After this operation the keymgr dpe is in the Available state.
    RETURN_IF_ERROR(sc_keymgr_dpe_advance_initial(kSealingSlot));
    LOG_INFO("Keymgr DPE: UDS loaded");

    // Set the reseeding interval
    const uint16_t kEntropyReseedInterval = 0x1234;
    sc_keymgr_dpe_entropy_reseed_interval_set(kEntropyReseedInterval);
    SEC_MMIO_WRITE_INCREMENT(kScKeymgrDPESecMmioReseedIntervalSet);
    sec_mmio_check_values(/*rnd_offset=*/0);

    // ------ CreatorRootKey Stage ------------------------
    // Derive both the attestation and sealing CreatorRootKey

    SEC_MMIO_WRITE_INCREMENT(
        2 * (kScKeymgrDPESecMmioSwBindingSet + kScKeymgrDPESecMmioMaxVerSet));
    SEC_MMIO_WRITE_INCREMENT(2 * (kScKeymgrDPESecMmioSlotPolicy));

    RETURN_IF_ERROR(
        sc_keymgr_dpe_advance_creator(sealing_key, attestation_key));
    LOG_INFO("Keymgr DPE: CreatorRootKey derived");
    sec_mmio_check_values(/*rnd_offset=*/0);
    creator_max_key_version = kMaxVerRom;
  } else {
    // Two dummy `sec_mmio_check_values` to keep both path in sync.
    sec_mmio_check_values(/*rnd_offset=*/0);
    sec_mmio_check_values(/*rnd_offset=*/0);
  }

  CHECK(sc_keymgr_dpe_state_get() == kScKeymgrDPEStateAvailable);
  CHECK(sc_keymgr_dpe_check_metadata(kSealingSlot, creator_max_key_version,
                                     kScKeymgrDPEBootStageCreatorInt,
                                     &kDefaultPolicy) == kErrorOk);
  sc_keymgr_dpe_metadata_t slot1_meta;
  RETURN_IF_ERROR(sc_keymgr_dpe_get_metadata(kAttestationSlot, &slot1_meta));
  bool retain_uds =
      slot1_meta.slot_policy.parent == kScKeymgrDPESlotPolRetainParent;
  const sc_keymgr_dpe_policies_t *uds_policy =
      retain_uds ? &kRetainParentPolicy : &kDefaultPolicy;
  uint32_t cdi0_slot = retain_uds ? kAttestationAltSlot : kAttestationSlot;
  CHECK(sc_keymgr_dpe_check_metadata(kAttestationSlot, creator_max_key_version,
                                     kScKeymgrDPEBootStageCreatorInt,
                                     uds_policy) == kErrorOk);
  uint32_t active_slot = 0;
  CHECK(sc_keymgr_dpe_find_active_slot(kScKeymgrDPEBootStageCreatorInt,
                                       &active_slot) == kErrorOk);
  CHECK(active_slot == kAttestationSlot);

  // ------ CreatorIntKey Stage ------------------------
  // Derive sealing in-place (0 -> 0) and attestation into `cdi0_slot` (1 -> 2
  // when UDS has RetainParent, or 1 -> 1 under legacy Mask ROM).
  attestation_key.binding_value = &kBindingValueCreatorIntAttestation;
  attestation_key.policy = kDefaultPolicy;
  attestation_key.sel_src_slot = kAttestationSlot;
  attestation_key.sel_dst_slot = cdi0_slot;
  attestation_key.version = kMaxVerRomExt;
  sealing_key.binding_value = &kBindingValueCreatorIntSealing;
  sealing_key.version = kMaxVerRomExt;

  SEC_MMIO_WRITE_INCREMENT(
      2 * (kScKeymgrDPESecMmioSwBindingSet + kScKeymgrDPESecMmioMaxVerSet));
  SEC_MMIO_WRITE_INCREMENT(2 * (kScKeymgrDPESecMmioSlotPolicy));

  RETURN_IF_ERROR(
      sc_keymgr_dpe_advance_creator_int(sealing_key, attestation_key));
  LOG_INFO("Keymgr DPE: CreatorIntKey derived");
  sec_mmio_check_values(/*rnd_offset=*/0);

  CHECK(sc_keymgr_dpe_check_metadata(kSealingSlot, kMaxVerRomExt,
                                     kScKeymgrDPEBootStageOwnerInt,
                                     &kDefaultPolicy) == kErrorOk);
  if (retain_uds) {
    CHECK(sc_keymgr_dpe_check_metadata(kAttestationSlot,
                                       creator_max_key_version,
                                       kScKeymgrDPEBootStageCreatorInt,
                                       &kRetainParentPolicy) == kErrorOk);
    CHECK(sc_keymgr_dpe_find_active_slot(kScKeymgrDPEBootStageCreatorInt,
                                         &active_slot) == kErrorOk);
    CHECK(active_slot == kAttestationSlot);
  }
  CHECK(sc_keymgr_dpe_check_metadata(cdi0_slot, kMaxVerRomExt,
                                     kScKeymgrDPEBootStageOwnerInt,
                                     &kDefaultPolicy) == kErrorOk);
  CHECK(sc_keymgr_dpe_find_active_slot(kScKeymgrDPEBootStageOwnerInt,
                                       &active_slot) == kErrorOk);
  CHECK(active_slot == cdi0_slot);

  // ------ OwnerIntKey Stage ------------------------
  // Derive sealing in-place (0 -> 0) and attestation CDI_0 in-place with
  // RetainParent=1, then erase the retained UDS parent in Slot 1 when present.
  attestation_key.binding_value = &kBindingValueRomExt;
  attestation_key.policy = kRetainParentPolicy;
  attestation_key.sel_src_slot = cdi0_slot;
  attestation_key.sel_dst_slot = cdi0_slot;
  attestation_key.version = kMaxVerRomExt;
  sealing_key.binding_value = &kBindingValueRomExt;
  sealing_key.version = kMaxVerRomExt;

  SEC_MMIO_WRITE_INCREMENT(
      2 * (kScKeymgrDPESecMmioSwBindingSet + kScKeymgrDPESecMmioMaxVerSet));
  SEC_MMIO_WRITE_INCREMENT(2 * (kScKeymgrDPESecMmioSlotPolicy));

  RETURN_IF_ERROR(
      sc_keymgr_dpe_advance_owner_int(sealing_key, attestation_key));
  LOG_INFO("Keymgr DPE: OwnerIntKey derived");
  sec_mmio_check_values(/*rnd_offset=*/0);

  sec_mmio_check_counters(/*expected_check_count=*/4);

  CHECK(sc_keymgr_dpe_check_metadata(kSealingSlot, kMaxVerRomExt,
                                     kScKeymgrDPEBootStageOwner,
                                     &kDefaultPolicy) == kErrorOk);
  CHECK(sc_keymgr_dpe_check_metadata(cdi0_slot, kMaxVerRomExt,
                                     kScKeymgrDPEBootStageOwner,
                                     &kRetainParentPolicy) == kErrorOk);
  if (retain_uds) {
    RETURN_IF_ERROR(sc_keymgr_dpe_erase_slot(kAttestationSlot));
  }
  CHECK(sc_keymgr_dpe_find_active_slot(kScKeymgrDPEBootStageCreatorInt,
                                       &active_slot) ==
        kErrorDiceKeymgrSlotInvalid);
  CHECK(sc_keymgr_dpe_find_active_slot(kScKeymgrDPEBootStageOwner,
                                       &active_slot) == kErrorOk);
  CHECK(active_slot == cdi0_slot);
  CHECK(sc_keymgr_dpe_err_code_get() == 0u);
  return kErrorOk;
}

/** Key manager configuration steps performed in ROM_EXT. */
rom_error_t keymgr_dpe_rom_ext_test(void) {
  // Switch KMAC away from keymgr mode to verify consumer-side KMAC restore in
  // `sc_keymgr_dpe_advance_owner()`.
  RETURN_IF_ERROR(kmac_shake256_configure());

  // Discover the active CDI_0 attestation slot and advance into the alternate
  // non-zero slot (2 -> 1 when UDS had RetainParent, or 1 -> 2 otherwise).
  uint32_t cdi0_slot = 0;
  RETURN_IF_ERROR(
      sc_keymgr_dpe_find_active_slot(kScKeymgrDPEBootStageOwner, &cdi0_slot));
  CHECK(cdi0_slot == kAttestationSlot || cdi0_slot == kAttestationAltSlot);
  uint32_t cdi1_slot =
      (cdi0_slot == kAttestationSlot) ? kAttestationAltSlot : kAttestationSlot;

  // ------ OwnerKey Stage ------------------------
  // Derive both the attestation and sealing OwnerKey
  sc_keymgr_dpe_advance_data_t attestation_key = {
      .binding_value = &kBindingValueBl0Attestation,
      .policy = kDefaultPolicy,
      .sel_src_slot = cdi0_slot,
      .sel_dst_slot = cdi1_slot,
      .version = kMaxVerBl0};
  sc_keymgr_dpe_advance_data_t sealing_key = {
      .binding_value = &kBindingValueBl0Sealing,
      .policy = kDefaultPolicy,
      .sel_src_slot = kSealingSlot,
      .sel_dst_slot = kSealingSlot,
      .version = kMaxVerBl0};

  SEC_MMIO_WRITE_INCREMENT(
      2 * (kScKeymgrDPESecMmioSwBindingSet + kScKeymgrDPESecMmioMaxVerSet));
  SEC_MMIO_WRITE_INCREMENT(2 * (kScKeymgrDPESecMmioSlotPolicy));

  RETURN_IF_ERROR(sc_keymgr_dpe_advance_owner(sealing_key, attestation_key));
  LOG_INFO("Keymgr DPE: OwnerKey derived");
  sec_mmio_check_values(/*rnd_offset=*/0);

  sec_mmio_check_counters(/*expected_check_count=*/6);

  CHECK(sc_keymgr_dpe_check_metadata(kSealingSlot, kMaxVerBl0,
                                     kScKeymgrDPEBootStageRuntime,
                                     &kDefaultPolicy) == kErrorOk);
  CHECK(sc_keymgr_dpe_check_metadata(cdi1_slot, kMaxVerBl0,
                                     kScKeymgrDPEBootStageRuntime,
                                     &kDefaultPolicy) == kErrorOk);
  // CDI_0 parent slot remains valid until explicitly erased.
  CHECK(sc_keymgr_dpe_check_metadata(cdi0_slot, kMaxVerRomExt,
                                     kScKeymgrDPEBootStageOwner,
                                     &kRetainParentPolicy) == kErrorOk);
  RETURN_IF_ERROR(sc_keymgr_dpe_erase_slot(cdi0_slot));
  uint32_t active_slot = 0;
  CHECK(sc_keymgr_dpe_find_active_slot(kScKeymgrDPEBootStageOwner,
                                       &active_slot) ==
        kErrorDiceKeymgrSlotInvalid);
  CHECK(sc_keymgr_dpe_find_active_slot(kScKeymgrDPEBootStageRuntime,
                                       &active_slot) == kErrorOk);
  CHECK(active_slot == cdi1_slot);
  CHECK(sc_keymgr_dpe_err_code_get() == 0u);
  return kErrorOk;
}

rom_error_t keymgr_dpe_generate_sw_keys(void) {
  // Switch KMAC away from keymgr mode to verify consumer-side KMAC restore in
  // `sc_keymgr_dpe_generate_key()`.
  RETURN_IF_ERROR(kmac_shake256_configure());

  uint32_t attest_slot = 0;
  RETURN_IF_ERROR(sc_keymgr_dpe_find_active_slot(kScKeymgrDPEBootStageRuntime,
                                                 &attest_slot));

  // Generate a key from each the sealing and attestation DPE context
  // Compare the keys, the must be different as different binding values
  // are used.
  sc_keymgr_dpe_diversification_t key_data = {
      .salt = {0x0, 0x1, 0x2, 0x3, 0x80, 0x81, 0x82, 0x83},
      .sel_src_slot = kSealingSlot,
      .version = 0,
  };

  uint32_t attestation_derived_key[2][kScKeymgrDPEKeyNumWords] = {0};
  uint32_t sealing_derived_key[2][kScKeymgrDPEKeyNumWords] = {0};

  // Generate the key from the sealing context
  RETURN_IF_ERROR(sc_keymgr_dpe_generate_key(kScKeymgrDPEDestNone, key_data));
  RETURN_IF_ERROR(
      sc_keymgr_dpe_read_key(sealing_derived_key[0], sealing_derived_key[1]));

  // Generate the key from the attestation context
  key_data.sel_src_slot = attest_slot;
  RETURN_IF_ERROR(sc_keymgr_dpe_generate_key(kScKeymgrDPEDestNone, key_data));
  RETURN_IF_ERROR(sc_keymgr_dpe_read_key(attestation_derived_key[0],
                                         attestation_derived_key[1]));

  // Combine shares and check if the two keys are not equal
  bool matching_key = true;
  for (int idx = 0; idx < kScKeymgrDPEKeyNumWords; idx++) {
    if ((attestation_derived_key[0][idx] ^ attestation_derived_key[1][idx]) !=
        (sealing_derived_key[0][idx] ^ sealing_derived_key[1][idx])) {
      matching_key = false;
      break;
    }
  }
  CHECK(!matching_key,
        "KeymgrDpe generated two matching key for the attestation and sealing "
        "DPE context");
  CHECK(sc_keymgr_dpe_err_code_get() == 0u);

  return kErrorOk;
}

rom_error_t keymgr_dpe_disable_test(void) {
  RETURN_IF_ERROR(sc_keymgr_dpe_disable());
  CHECK(sc_keymgr_dpe_state_get() == kScKeymgrDPEStateDisabled);
  CHECK(sc_keymgr_dpe_state_check(kScKeymgrDPEStateDisabled) == kErrorOk,
        "Keymgr should be in the disabled state.");
  uint32_t slot = 0;
  CHECK(sc_keymgr_dpe_find_active_slot(kScKeymgrDPEBootStageRuntime, &slot) ==
        kErrorDiceKeymgrSlotInvalid);
  return kErrorOk;
}

bool test_main(void) {
  status_t result = OK_STATUS();
  dif_rstmgr_t rstmgr;
  dif_rstmgr_reset_info_bitfield_t info;

  lifecycle_state_t lc_state = lifecycle_state_get();
  CHECK(lc_state == kLcStateRma || lc_state == kLcStateDev ||
            lc_state == kLcStateProd || lc_state == kLcStateProdEnd,
        "The test is configured to run in RMA mode.");

  CHECK_DIF_OK(dif_rstmgr_init(
      mmio_region_from_addr(TOP_EARLGREY_RSTMGR_BASE_ADDR), &rstmgr));
  info = rstmgr_testutils_reason_get();

  dif_otp_ctrl_t otp;
  CHECK_DIF_OK(dif_otp_ctrl_init(
      mmio_region_from_addr(TOP_EARLGREY_OTP_CTRL_CORE_BASE_ADDR), &otp));

  if (info & kDifRstmgrResetInfoPor) {
    LOG_INFO("Powered up for the first time, program NVM");
    CHECK_STATUS_OK(
        keymgr_dpe_testutils_nvm_init(&kCreatorSecret, &kOwnerSecret));

    // This is done after `keymgr_dpe_testutils_nvm_init()` because in DEV and
    // PROD stages the info nvm secret partition becomes unavailable.
    check_lock_otp_partition(&otp);

    // Issue and wait for reset.
    rstmgr_testutils_reason_clear();
    CHECK_DIF_OK(dif_rstmgr_software_device_reset(&rstmgr));
    wait_for_interrupt();
  } else if (info == kDifRstmgrResetInfoSw) {
    LOG_INFO("Powered up for the second time, actuate keymgr");

    check_lock_otp_partition(&otp);
    sec_mmio_init();
    // Leave KMAC in SHAKE256 mode so `keymgr_dpe` must configure KMAC itself.
    CHECK(kmac_shake256_configure() == kErrorOk);

    EXECUTE_TEST(result, keymgr_dpe_rom_test);
    EXECUTE_TEST(result, keymgr_dpe_rom_ext_test);
    EXECUTE_TEST(result, keymgr_dpe_generate_sw_keys);
    EXECUTE_TEST(result, keymgr_dpe_disable_test);
    return status_ok(result);
  }

  LOG_FATAL("Unexpected reset reason unexpected: %08x", info);
  return false;
}
