// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include <stdalign.h>

#include "sw/device/lib/arch/device.h"
#include "sw/device/lib/base/macros.h"
#include "sw/device/lib/base/multibits.h"
#include "sw/device/lib/crypto/drivers/entropy.h"
#include "sw/device/lib/dif/dif_gpio.h"
#include "sw/device/lib/dif/dif_lc_ctrl.h"
#include "sw/device/lib/dif/dif_otp_ctrl.h"
#include "sw/device/lib/dif/dif_pinmux.h"
#include "sw/device/lib/dif/dif_rstmgr.h"
#include "sw/device/lib/runtime/log.h"
#include "sw/device/lib/runtime/print.h"
#include "sw/device/lib/testing/json/provisioning_data.h"
#include "sw/device/lib/testing/lc_ctrl_testutils.h"
#include "sw/device/lib/testing/otp_ctrl_testutils.h"
#include "sw/device/lib/testing/pinmux_testutils.h"
#include "sw/device/lib/testing/rstmgr_testutils.h"
#include "sw/device/lib/testing/test_framework/check.h"
#include "sw/device/lib/testing/test_framework/ottf_main.h"
#include "sw/device/lib/testing/test_framework/ottf_test_config.h"
#include "sw/device/lib/testing/test_framework/status.h"
#include "sw/device/lib/testing/test_framework/ujson_ottf.h"
#include "sw/device/silicon_creator/lib/attestation.h"
#include "sw/device/silicon_creator/lib/base/boot_measurements.h"
#include "sw/device/silicon_creator/lib/base/chip.h"
#include "sw/device/silicon_creator/lib/base/util.h"
#include "sw/device/silicon_creator/lib/boot_data.h"
#include "sw/device/silicon_creator/lib/cert/cdi_0.h"  // Generated.
#include "sw/device/silicon_creator/lib/cert/cdi_1.h"  // Generated.
#include "sw/device/silicon_creator/lib/cert/cert.h"
#include "sw/device/silicon_creator/lib/cert/dice.h"
#include "sw/device/silicon_creator/lib/cert/dice_chain.h"
#include "sw/device/silicon_creator/lib/cert/dice_keys.h"
#include "sw/device/silicon_creator/lib/cert/uds.h"  // Generated.
#include "sw/device/silicon_creator/lib/drivers/hmac.h"
#include "sw/device/silicon_creator/lib/drivers/keymgr_dpe.h"
#include "sw/device/silicon_creator/lib/drivers/kmac.h"
#include "sw/device/silicon_creator/lib/drivers/lifecycle.h"
#include "sw/device/silicon_creator/lib/drivers/otp.h"
#include "sw/device/silicon_creator/lib/drivers/rstmgr.h"
#include "sw/device/silicon_creator/lib/drivers/watchdog.h"
#include "sw/device/silicon_creator/lib/error.h"
#include "sw/device/silicon_creator/lib/manifest.h"
#include "sw/device/silicon_creator/lib/nvm_ctrl.h"
#include "sw/device/silicon_creator/lib/otbn_boot_services.h"
#include "sw/device/silicon_creator/lib/ownership/datatypes.h"
#include "sw/device/silicon_creator/lib/ownership/owner_block.h"
#include "sw/device/silicon_creator/lib/ownership/ownership_key.h"
#include "sw/device/silicon_creator/manuf/base/perso_tlv_data.h"
#include "sw/device/silicon_creator/manuf/base/personalize_ext.h"
#include "sw/device/silicon_creator/manuf/lib/individualize_sw_cfg.h"
#include "sw/device/silicon_creator/manuf/lib/nvm_info_field.h"
#include "sw/device/silicon_creator/manuf/lib/otp_fields.h"
#include "sw/device/silicon_creator/manuf/lib/personalize.h"

#include "hw/top/otp_ctrl_regs.h"  // Generated.
#include "hw/top_earlgrey/sw/autogen/top_earlgrey.h"

enum {
  /**
   * Size of the largest OTP partition to be measured.
   */
  kDiceMeasuredOtpPartitionMaxSizeIn32bitWords =
      (OTP_CTRL_PARAM_OWNER_SW_CFG_SIZE -
       OTP_CTRL_PARAM_OWNER_SW_CFG_DIGEST_SIZE) /
      sizeof(uint32_t),
};

static uint32_t otp_state[kDiceMeasuredOtpPartitionMaxSizeIn32bitWords] = {0};

// clang-format off
static_assert(
    OTP_CTRL_PARAM_OWNER_SW_CFG_SIZE > OTP_CTRL_PARAM_CREATOR_SW_CFG_SIZE &&
    OTP_CTRL_PARAM_OWNER_SW_CFG_SIZE > OTP_CTRL_PARAM_ROT_CREATOR_AUTH_CODESIGN_SIZE &&
    OTP_CTRL_PARAM_OWNER_SW_CFG_SIZE > OTP_CTRL_PARAM_ROT_CREATOR_AUTH_STATE_SIZE,
    "The largest DICE measured OTP partition is no longer the "
    "OwnerSwCfg partition. Update the "
    "kDiceMeasuredOtpPartitionMaxSizeIn32bitWords constant.");
// clang-format on

static_assert(OTP_CTRL_PARAM_CREATOR_SW_CFG_AST_CFG_OFFSET ==
                  OTP_CTRL_PARAM_CREATOR_SW_CFG_OFFSET,
              "The CREATOR_SW_CFG_AST_CFG item must be at the beginning of the "
              "CREATOR_SW_CFG partition");

/**
 * Peripheral handles.
 */
static dif_gpio_t gpio;
static dif_lc_ctrl_t lc_ctrl;
static dif_otp_ctrl_t otp_ctrl;
static dif_pinmux_t pinmux;
static dif_rstmgr_t rstmgr;

// ATE Indicator GPIOs. Pin number of GPIO1.
static const dif_gpio_pin_t kGpioPinTestStart = 22;          // gpio1, IOR7
static const dif_gpio_pin_t kGpioPinTestDone = 28;           // gpio1, IOR13
static const dif_gpio_pin_t kGpioPinTestError = 27;          // gpio1, IOR12
static const dif_gpio_pin_t kGpioPinSpiConsoleTxReady = 25;  // gpio1, IOR10
static const dif_gpio_pin_t kGpioPinSpiConsoleRxReady = 26;  // gpio1, IOR11

OTTF_DEFINE_TEST_CONFIG(
        .console.type = kOttfConsoleSpiDevice,
        .console.base_addr = TOP_EARLGREY_SPI_DEVICE_BASE_ADDR,
        .console.test_may_clobber = false, .console.putbuf_buffered = true,
        .silence_console_prints = true, .console_tx_indicator.enable = true,
        .console_tx_indicator.spi_console_tx_ready_mio = kDtPadIor10,
        // The GPIO id is global, so skip the 32 gpio0 pins to reach gpio1.
        .console_tx_indicator.spi_console_tx_ready_gpio =
            kDifGpioNumPins + kGpioPinSpiConsoleTxReady);

/**
 * Keymgr dpe binding values.
 */
static keymgr_dpe_binding_value_t attestation_binding_value = {.data = {0}};
static keymgr_dpe_binding_value_t sealing_binding_value = {.data = {0}};

/**
 * Keymgr dpe slot assignment and slot policy.
 *
 * These must match the values used by the ROM and by `dice_chain.c`, and the
 * `sel_src_slot` fields in `dice_keys.c`, otherwise the DICE keys are derived
 * from the wrong DPE context.
 */
// TODO(#30777): Replace the hard-coded slot numbers.
enum {
  /**
   * Keymgr DPE default slot for sealing context
   */
  kKeymgrDPESealSlot = 0,
  /**
   * Keymgr DPE default slot for attestation context
   */
  kKeymgrDPEAttestSlot = 1,
  /**
   * Keymgr DPE alternate slot for attestation context (2-slot ping-pong).
   */
  kKeymgrDPEAttestAltSlot = 2,
};
// Default policy for newly derived DPE context
static const sc_keymgr_dpe_policies_t kKeymgrDPEDefaultPolicy = {
    .child = kScKeymgrDPESlotPolAllowChild,
    .expo = kScKeymgrDPESlotPolNoExport,
    .parent = kScKeymgrDPESlotPolEraseParent,
    .keygen = kScKeymgrDPESlotPolAllowKeygen,
};

/**
 * Certificate data.
 */
static hmac_digest_t kZeroDigest = {.digest = {0, 0, 0, 0, 0, 0, 0, 0}};
static hmac_digest_t otp_creator_sw_cfg_measurement;
static hmac_digest_t otp_owner_sw_cfg_measurement;
static hmac_digest_t otp_rot_creator_auth_codesign_measurement;
static hmac_digest_t otp_rot_creator_auth_state_measurement;
static manuf_certgen_inputs_t certgen_inputs;
static hmac_digest_t uds_endorsement_key_id;
static hmac_digest_t uds_pubkey_id;
static hmac_digest_t cdi_0_pubkey_id;
static hmac_digest_t cdi_1_pubkey_id;
static cert_key_id_pair_t uds_key_ids = {
    .endorsement = &uds_endorsement_key_id,
    .cert = &uds_pubkey_id,
};
static cert_key_id_pair_t cdi_0_key_ids = {
    .endorsement = &uds_pubkey_id,
    .cert = &cdi_0_pubkey_id,
};
static cert_key_id_pair_t cdi_1_key_ids = {
    .endorsement = &cdi_0_pubkey_id,
    .cert = &cdi_1_pubkey_id,
};
static ecdsa_p256_public_key_t curr_pubkey = {.x = {0}, .y = {0}};
static ecdsa_p256_public_key_t uds_pubkey = {.x = {0}, .y = {0}};
static ecdsa_p256_public_key_t cdi_0_pubkey = {.x = {0}, .y = {0}};
static perso_blob_t perso_blob_to_host;    // Perso data device => host.
static perso_blob_t perso_blob_from_host;  // Perso data host => device.

/**
 * Certificates NVM info page layout.
 */
static uint8_t all_certs[8192];
// 1K should be enough for the largest certificate perso LTV object.
enum { kBufferSize = 1024 };
static alignas(uint32_t) uint8_t cert_buffer[kBufferSize];
static alignas(uint32_t) dice_page_t dice_page;
static size_t uds_offset;
static size_t cdi_0_offset;
static size_t cdi_1_offset;
static cert_nvm_info_layout_t cert_nvm_layout[] = {
    {
        // The DICE UDS cert is placed on this page since it must remain stable
        // post manufacturing. This page should never be erased by ROM_EXT, nor
        // owner firmware.
        .used = true,
        .need_digest = true,
        .group_name = "FACTORY",
        .info_page = kNvmInfoPageFactoryCerts,
        .num_certs = 1,
    },
    {
        .used = true,
        .need_digest = true,
        .group_name = "DICE",
        .info_page = kNvmInfoPageDiceCerts,
        .num_certs = 2,
    },
    // These NVM info pages can be used by provisioning extensions to store
    // additional certificates SKU owners may desire to provision.
    {
        .used = false,
        .need_digest = false,
        .group_name = "Ext0",
        .info_page = kNvmInfoPageOwnerReserved6,
        .num_certs = 0,
    },
    {
        .used = false,
        .need_digest = false,
        .group_name = "Ext1",
        .info_page = kNvmInfoPageOwnerReserved7,
        .num_certs = 0,
    },
};

/**
 * Ownership initialization function.
 */
OT_WEAK rom_error_t sku_creator_owner_init(boot_data_t *bootdata) {
  OT_DISCARD(bootdata);
  LOG_ERROR("No ownership initialization");
  return kErrorOk;
}

/**
 * Pushes the hash of the personalization firmware to the perso blob.
 */
static status_t log_self_hash(perso_blob_t *perso_blob_to_host) {
  TRY(perso_tlv_push_object_to_perso_blob(
      kPersoObjectTypePersoSha256Hash, boot_measurements.rom_ext.data,
      sizeof(keymgr_dpe_binding_value_t), kPersoBlobVersionV0,
      perso_blob_to_host));
  return OK_STATUS();
}

/*
 * Return a pointer to the ROM_EXT manifest located in the slot a.
 */
static const manifest_t *rom_ext_manifest_a_get(void) {
  return (const manifest_t *)NVM_DATA_BASE_ADDR;
}

/*
 * Return a pointer to the ROM_EXT manifest located in the slot b.
 */
static const manifest_t *rom_ext_manifest_b_get(void) {
  return (const manifest_t *)(NVM_DATA_BASE_ADDR + (NVM_DATA_SIZE_BYTES / 2));
}

extern const uint32_t kCreatorSwCfgManufStateValue;

/*
 * Check if the `identifier` field in slot_b is a ROM_EXT.
 */
static status_t check_next_slot_bootable(void) {
  TRY_CHECK(rom_ext_manifest_b_get()->identifier == CHIP_ROM_EXT_IDENTIFIER);
  return OK_STATUS();
}

/**
 * Initializes all DIF handles used in this program.
 */
static status_t peripheral_handles_init(void) {
  TRY(dif_gpio_init(mmio_region_from_addr(TOP_EARLGREY_GPIO1_BASE_ADDR),
                    &gpio));
  TRY(dif_lc_ctrl_init(
      mmio_region_from_addr(TOP_EARLGREY_LC_CTRL_REGS_BASE_ADDR), &lc_ctrl));
  TRY(dif_otp_ctrl_init(
      mmio_region_from_addr(TOP_EARLGREY_OTP_CTRL_CORE_BASE_ADDR), &otp_ctrl));
  TRY(dif_pinmux_init(mmio_region_from_addr(TOP_EARLGREY_PINMUX_BASE_ADDR),
                      &pinmux));
  TRY(dif_rstmgr_init(mmio_region_from_addr(TOP_EARLGREY_RSTMGR_BASE_ADDR),
                      &rstmgr));
  return OK_STATUS();
}

/**
 * Issue a software reset.
 */
static void sw_reset(void) {
  rstmgr_testutils_reason_clear();
  CHECK_DIF_OK(dif_rstmgr_software_device_reset(&rstmgr));
  wait_for_interrupt();
}

/**
 * Configures NVM info pages to store device certificates.
 */
static status_t config_and_erase_certificate_nvm_pages(void) {
  nvm_ctrl_cert_info_page_creator_cfg(kNvmInfoPageAttestationKeySeeds);
  nvm_ctrl_cert_info_page_creator_cfg(kNvmInfoPageFactoryCerts);
  nvm_ctrl_cert_info_page_creator_cfg(kNvmInfoPageDiceCerts);
  // No need to erase the kFlashCtrlInfoPageAttestationKeySeeds page as it is
  // erased on the first call to `manuf_personalize_nvm_asymm_key_seed()`.
  TRY(nvm_ctrl_info_erase(kNvmInfoPageFactoryCerts));
  TRY(nvm_ctrl_info_erase(kNvmInfoPageDiceCerts));
  return OK_STATUS();
}

/**
 * Erase all of the owner's INFO pages so that they're in a known state.
 */
static status_t erase_owner_info_pages(owner_config_t *config) {
  nvm_info_page_t pages[] = {
      kNvmInfoPageOwnerReserved0, kNvmInfoPageOwnerReserved1,
      kNvmInfoPageOwnerReserved2, kNvmInfoPageOwnerReserved3,
      kNvmInfoPageOwnerReserved4, kNvmInfoPageOwnerReserved5,
      kNvmInfoPageOwnerReserved6, kNvmInfoPageOwnerReserved7,
  };

  // First, initialize all of the owner INFO pages with ECC & Scrambling.
  for (size_t i = 0; i < ARRAYSIZE(pages); ++i) {
    nvm_ctrl_info_cfg_set(pages[i], kNvmPageCfgScrambled);
  }

  // Next, overwrite the INFO page configuration for those pages defined
  // in the owner block.
  TRY(owner_block_info_apply(config->info));

  // Finally, erase each page.
  for (size_t i = 0; i < ARRAYSIZE(pages); ++i) {
    nvm_ctrl_info_perms_set(pages[i], kNvmPagePermsReadWrite);
    TRY(nvm_ctrl_info_erase(pages[i]));
  }

  return OK_STATUS();
}

/**
 * Helper function to compute measurements of various OTP partitions that are to
 * be included in attestation certificates.
 */
static status_t measure_otp_partition(otp_partition_t partition,
                                      hmac_digest_t *measurement,
                                      bool use_expected_values) {
  // Compute the digest.
  otp_dai_read(partition, /*relative_address=*/0, otp_state,
               otp_readable_partition_info(partition).size / sizeof(uint32_t));

  if (use_expected_values) {
    // Sets the expected values for fields in the OTP that are not provisioned
    // until the final stages of personalization.
    if (partition == kOtpPartitionOwnerSwCfg) {
      manuf_individualize_device_partition_expected_read(
          kDifOtpCtrlPartitionOwnerSwCfg, (uint8_t *)otp_state);
    } else if (partition == kOtpPartitionCreatorSwCfg) {
      manuf_individualize_device_partition_expected_read(
          kDifOtpCtrlPartitionCreatorSwCfg, (uint8_t *)otp_state);
    }
  }

  uint32_t *otp_state_ptr = otp_state;
  size_t otp_state_size = otp_readable_partition_info(partition).size;
  if (partition == kOtpPartitionCreatorSwCfg) {
    // Note: we purposely exclude the AST configuration data field of this
    // partition from the digest calculation. See
    // sw/device/silicon_creator/manuf/lib/util.c for why.
    otp_state_ptr = &otp_state[OTP_CTRL_PARAM_CREATOR_SW_CFG_AST_CFG_SIZE /
                               sizeof(uint32_t)];
    otp_state_size -= OTP_CTRL_PARAM_CREATOR_SW_CFG_AST_CFG_SIZE;
  }
  hmac_sha256(otp_state_ptr, otp_state_size, measurement);

  return OK_STATUS();
}

/**
 * Provision OTP SECRET{1,2} partitions, keymgr dpe NVM info pages, enable NVM
 * scrambling, and reboot.
 */
static status_t personalize_otp_and_nvm_secrets(ujson_t *uj) {
  // Provision OTP Secret1 partition, and complete provisioning of OTP
  // CreatorSwCfg partition.
  if (!status_ok(manuf_personalize_device_secret1_check(&otp_ctrl))) {
    TRY(manuf_personalize_device_secret1(&lc_ctrl, &otp_ctrl));
  }
  if (!status_ok(
          manuf_individualize_device_nvm_data_default_cfg_check(&otp_ctrl))) {
    TRY(manuf_individualize_device_field_cfg(
        &otp_ctrl, OTP_CTRL_PARAM_CREATOR_SW_CFG_NVM_DATA_DEFAULT_CFG_OFFSET));
    base_printf("Bootstrap requested.\n");
    wait_for_interrupt();
  }

  // Provision OTP Secret2 partition and NVM info pages 1, 2, and 4
  // (keymgr dpe and DICE keygen seeds).
  if (!status_ok(manuf_personalize_device_secrets_check(&otp_ctrl))) {
    lc_token_hash_t token_hash;
    // Wait for the host to send the RMA unlock token hash over the console.
    base_printf("Waiting For RMA Unlock Token Hash ...\n");
    TRY(dif_gpio_write(&gpio, kGpioPinSpiConsoleRxReady, true));
    TRY(UJSON_WITH_CRC(ujson_deserialize_lc_token_hash_t, uj, &token_hash));
    TRY(dif_gpio_write(&gpio, kGpioPinSpiConsoleRxReady, false));

    TRY(manuf_personalize_device_secrets(&lc_ctrl, &otp_ctrl, &token_hash));
    TRY(manuf_personalize_nvm_asymm_key_seed(kNvmInfoFieldUdsAttestationKeySeed,
                                             kAttestationSeedWords));
    TRY(manuf_personalize_nvm_asymm_key_seed(
        kNvmInfoFieldCdi0AttestationKeySeed, kAttestationSeedWords));
    TRY(manuf_personalize_nvm_asymm_key_seed(
        kNvmInfoFieldCdi1AttestationKeySeed, kAttestationSeedWords));
    // Provision the attestation key generation version field (at the end of the
    // attestation seed info page).
    uint32_t kKeyGenVersion = kAttestationKeyGenVersion0;
    nvm_ctrl_info_perms_set(kNvmInfoFieldAttestationKeyGenVersion.page,
                            kNvmPagePermsReadWrite);
    nvm_ctrl_info_cfg_set(kNvmInfoFieldAttestationKeyGenVersion.page,
                          kNvmPageCfgScrambled);
    TRY(manuf_nvm_info_field_write(kNvmInfoFieldAttestationKeyGenVersion,
                                   /*data_in=*/&kKeyGenVersion, /*num_words=*/1,
                                   /*erase_page_before_write=*/false,
                                   /*readback=*/true));
    sw_reset();
  }

  return OK_STATUS();
}

/**
 * Sets the attestation and sealing binding to the static CreatorInt binding
 * values used by the immutable ROM_EXT section (see `dice_chain.c`).
 */
static void compute_keymgr_dpe_creator_int_binding(void) {
  memcpy(attestation_binding_value.data,
         kDiceChainCreatorIntAttestBindingValue.data,
         kDiceMeasurementSizeInBytes);
  memcpy(sealing_binding_value.data, kDiceChainCreatorIntSealBindingValue.data,
         kDiceMeasurementSizeInBytes);
}

/**
 * Sets the attestation and sealing binding to all zeros.
 *
 * The attestation binding (and subsequently CDI_0) will be updated later when
 * the ROM_EXT boots for the first time.
 */
static void compute_keymgr_dpe_owner_int_binding(void) {
  memset(attestation_binding_value.data, 0, kDiceMeasurementSizeInBytes);
  // In the silicon_creator stage, we set the sealing binding to the
  // manifest->identifier of the ROM_EXT stage.
  memset(sealing_binding_value.data, 0, kDiceMeasurementSizeInBytes);
  sealing_binding_value.data[0] = CHIP_ROM_EXT_IDENTIFIER;
}

/**
 * Sets the attestation binding to all zeros as it (and subsequently CDI_1) will
 * be updated later when the ROM_EXT boots for the first time.
 *
 * The sealing binding value is set to the PROD application key domain.
 */
static void compute_keymgr_dpe_owner_binding(void) {
  memset(attestation_binding_value.data, 0, kDiceMeasurementSizeInBytes);
  // We expect the owner to use a Application Key binding  of
  // {`prod`, 0, ... }.
  memset(sealing_binding_value.data, 0, kDiceMeasurementSizeInBytes);
  sealing_binding_value.data[0] = kOwnerAppDomainProd;
}

/**
 * Builds the sealing / attestation advance data from the binding values set by
 * the `compute_keymgr_dpe_*_binding()` helpers.
 *
 * The sealing key chain stays in-place in `kKeymgrDPESealSlot`, while the
 * attestation key chain follows the 2-slot ping-pong schedule used by
 * `dice_chain.c` (`1 -> 2 -> 2 -> 1`).
 */
static void keymgr_dpe_advance_data_get(
    sc_keymgr_dpe_advance_data_t *sealing,
    sc_keymgr_dpe_advance_data_t *attestation, uint32_t attest_src_slot,
    uint32_t attest_dst_slot,
    sc_keymgr_dpe_policy_parent_t attest_parent_policy) {
  *sealing = (sc_keymgr_dpe_advance_data_t){
      .binding_value = &sealing_binding_value,
      .policy = kKeymgrDPEDefaultPolicy,
      .sel_src_slot = kKeymgrDPESealSlot,
      .sel_dst_slot = kKeymgrDPESealSlot,
      .version = 0,
  };
  sc_keymgr_dpe_policies_t attest_policy = kKeymgrDPEDefaultPolicy;
  attest_policy.parent = attest_parent_policy;
  *attestation = (sc_keymgr_dpe_advance_data_t){
      .binding_value = &attestation_binding_value,
      .policy = attest_policy,
      .sel_src_slot = attest_src_slot,
      .sel_dst_slot = attest_dst_slot,
      .version = 0,
  };
}

/**
 * Read a certificate from the passed in location in a NVM INFO page and hash
 * its contents on the existing sha256 hashing stream. Determine the actual
 * certificate size from its ASN1 header.
 *
 * If the caller passed a pointer, save there the certificate size.
 */

static status_t hash_certificate(nvm_info_page_t page, size_t offset,
                                 perso_blob_version_t version, size_t *size) {
  memset(cert_buffer, 0, sizeof(cert_buffer));

  // Read first word of the certificate perso LTV object (contains the size).
  TRY(nvm_ctrl_info_read(page, offset, 1, cert_buffer));
  uint32_t obj_size = perso_tlv_object_size(cert_buffer, version);

  // Validate the perso LTV object size.
  if (obj_size == 0) {
    LOG_ERROR(
        "Inconsistent certificate perso LTV object header %02x %02x at "
        "page:offset %d:%u",
        cert_buffer[0], cert_buffer[1], (int)page, (unsigned)offset);
    return DATA_LOSS();
  }
  if (obj_size > sizeof(cert_buffer)) {
    LOG_ERROR("Bad certificate perso LTV object size %d at page:offset %d:%u",
              obj_size, (int)page, (unsigned)offset);
    return DATA_LOSS();
  }
  if ((obj_size + offset) > kNvmInfoPageDiceCertsSize) {
    LOG_ERROR("Cert size overflow (%d + %u) page %d", obj_size,
              (unsigned)offset, (int)page);
    return DATA_LOSS();
  }

  // Read the entire perso LTV object from NVM and parse it.
  perso_tlv_cert_obj_t cert_obj;
  TRY(nvm_ctrl_info_read(page, offset, util_size_to_words(obj_size),
                         cert_buffer));
  TRY(perso_tlv_get_cert_obj(cert_buffer, kBufferSize, version, &cert_obj));
  hmac_sha256_update(cert_obj.cert_body_p, cert_obj.cert_body_size);

  if (size) {
    *size = obj_size;
  }

  return OK_STATUS();
}

static status_t hash_all_certs(void) {
  uint32_t cert_obj_size;
  hmac_sha256_init();

  // Push all certificates into the hash.
  for (size_t i = 0; i < ARRAYSIZE(cert_nvm_layout); i++) {
    const cert_nvm_info_layout_t curr_layout = cert_nvm_layout[i];
    // Skip the page if it is not in use.
    if (!curr_layout.used) {
      continue;
    }

    uint32_t page_offset = 0;
    perso_blob_version_t page_version = kPersoBlobVersionV0;

    // Read the first 16 bytes of the page to check for version block.
    alignas(uint32_t) uint8_t head[16];
    TRY(nvm_ctrl_info_read(curr_layout.info_page, 0,
                           util_size_to_words(sizeof(head)), head));

    size_t version_offset = 0;
    TRY(perso_tlv_get_blob_version(head, sizeof(head), &page_version,
                                   &version_offset));

    page_offset = util_round_up_to(version_offset, 3);

    for (size_t j = 0; j < curr_layout.num_certs; j++) {
      TRY(hash_certificate(curr_layout.info_page, page_offset, page_version,
                           &cert_obj_size));
      page_offset += util_size_to_words(cert_obj_size) * sizeof(uint32_t);
      page_offset = util_round_up_to(page_offset, 3);
    }
  }

  return OK_STATUS();
}

/**
 * Crank the keymgr dpe to produce the DICE attestation keys and certificates.
 */
static status_t personalize_gen_dice_certificates(ujson_t *uj) {
  /*****************************************************************************
   * Initialization.
   ****************************************************************************/
  // Load OTBN attestation keygen program.
  // TODO(#21550): this should already be loaded by the ROM.
  TRY(otbn_boot_app_load());

  // Configure certificate NVM info page permissions.
  TRY(config_and_erase_certificate_nvm_pages());

  // Retrieve certificate provisioning data.
  // DO NOT CHANGE THE BELOW STRING without modifying the host code in
  // sw/host/provisioning/ft_lib/src/lib.rs
  base_printf("Waiting for certificate inputs ...\n");
  TRY(dif_gpio_write(&gpio, kGpioPinSpiConsoleRxReady, true));
  TRY(ujson_deserialize_manuf_certgen_inputs_t(uj, &certgen_inputs));
  TRY(dif_gpio_write(&gpio, kGpioPinSpiConsoleRxReady, false));

  perso_blob_version_t blob_version =
      (perso_blob_version_t)certgen_inputs.blob_version;
  switch (blob_version) {
    case kPersoBlobVersionV1:
      TRY(perso_tlv_init_v1_blob(&perso_blob_to_host));
      break;
    case kPersoBlobVersionV0:
      break;
    default:
      return INVALID_ARGUMENT();
  }
  // We copy over the UDS endorsement key ID to an SHA256 digest type, since
  // this is the format of key IDs generated on-dice.
  memcpy(uds_endorsement_key_id.digest, certgen_inputs.dice_auth_key_key_id,
         kCertKeyIdSizeInBytes);

  // Initialize entropy complex / KMAC for key manager operations.
  TRY(entropy_complex_init(kHardenedBoolFalse));
  TRY(kmac_keymgr_configure());

  // The ROM has already loaded the UDS into `kKeymgrDPESealSlot` and advanced
  // both key chains to the CreatorRootKey stage.
  TRY(sc_keymgr_dpe_state_check(kScKeymgrDPEStateAvailable));

  // Measure OTP partitions.
  //
  // Note:
  // - We do not measure HwCfg0 as this is the Device ID, which is already
  //   mixed into the keyladder directly via hardware channels.
  // - We pre-calculate the OTP measurement of CreatorSwCfg and OwnerSwCfg
  //   partitions using expected values for fields not yet provisioned. This
  //   ensures consistent measurements throughout personalization.
  TRY(measure_otp_partition(kOtpPartitionCreatorSwCfg,
                            &otp_creator_sw_cfg_measurement,
                            /*use_expected_values=*/true));
  TRY(measure_otp_partition(kOtpPartitionOwnerSwCfg,
                            &otp_owner_sw_cfg_measurement,
                            /*use_expected_values=*/true));
  TRY(measure_otp_partition(kOtpPartitionRotCreatorAuthCodesign,
                            &otp_rot_creator_auth_codesign_measurement,
                            /*use_expected_values=*/false));
  TRY(measure_otp_partition(kOtpPartitionRotCreatorAuthState,
                            &otp_rot_creator_auth_state_measurement,
                            /*use_expected_values=*/false));

  /*****************************************************************************
   * DICE certificates.
   ****************************************************************************/
  size_t curr_cert_size = 0;

  // Generate UDS keys and (TBS) cert.
  curr_cert_size = kUdsMaxTbsSizeBytes;
  TRY(otbn_boot_cert_ecc_p256_keygen(kDiceKeyUds, &uds_pubkey_id,
                                     &curr_pubkey));
  memcpy(&uds_pubkey, &curr_pubkey, sizeof(ecdsa_p256_public_key_t));
  TRY(otbn_boot_attestation_key_save(kDiceKeyUds.keygen_seed_idx,
                                     *kDiceKeyUds.keymgr_dpe_diversifier));

  // Build the certificate in a temp buffer, use all_certs for that.
  TRY(dice_uds_tbs_cert_build(
      &otp_creator_sw_cfg_measurement, &otp_owner_sw_cfg_measurement,
      &otp_rot_creator_auth_codesign_measurement,
      &otp_rot_creator_auth_state_measurement, &uds_key_ids, &curr_pubkey,
      all_certs, &curr_cert_size));
  // DO NOT CHANGE THE "UDS" STRING BELOW with modifying the `dice_cert_names`
  // collection in sw/host/provisioning/ft_lib/src/lib.rs.
  uds_offset = perso_blob_to_host.next_free;
  TRY(perso_tlv_push_cert_to_perso_blob(
      "UDS",
      /*needs_endorsement=*/kDiceCertFormat == kDiceCertFormatX509TcbInfo,
      kDiceCertFormat, all_certs, curr_cert_size, blob_version,
      &perso_blob_to_host));

  // After we have cranked the keymgr to the CreatorRootKey (UDS) stage, we now
  // can initialize and seal the ownership block.
  ownership_seal_init();

  // Mirror the immutable ROM_EXT section: derive the CreatorIntKeys with the
  // same static binding values before deriving the OwnerIntKeys. Slot 1 (UDS)
  // has RetainParent=1 from Mask ROM, so advance 1 -> 2.
  sc_keymgr_dpe_advance_data_t adv_sealing_data;
  sc_keymgr_dpe_advance_data_t adv_attestation_data;
  compute_keymgr_dpe_creator_int_binding();
  keymgr_dpe_advance_data_get(&adv_sealing_data, &adv_attestation_data,
                              kKeymgrDPEAttestSlot, kKeymgrDPEAttestAltSlot,
                              kScKeymgrDPESlotPolEraseParent);
  TRY(sc_keymgr_dpe_advance_creator_int(adv_sealing_data,
                                        adv_attestation_data));

  // Generate CDI_0 keys and cert in Slot 2 with RetainParent=1, then erase the
  // retained UDS context in Slot 1.
  curr_cert_size = kCdi0MaxCertSizeBytes;
  compute_keymgr_dpe_owner_int_binding();
  keymgr_dpe_advance_data_get(&adv_sealing_data, &adv_attestation_data,
                              kKeymgrDPEAttestAltSlot, kKeymgrDPEAttestAltSlot,
                              kScKeymgrDPESlotPolRetainParent);
  TRY(sc_keymgr_dpe_advance_owner_int(adv_sealing_data, adv_attestation_data));
  sc_keymgr_dpe_diversification_t cdi0_div =
      dice_key_diversifier_for_slot(&kDiceKeyCdi0, kKeymgrDPEAttestAltSlot);
  sc_keymgr_dpe_ecc_key_t cdi0_key = kDiceKeyCdi0;
  cdi0_key.keymgr_dpe_diversifier = &cdi0_div;
  TRY(otbn_boot_cert_ecc_p256_keygen(cdi0_key, &cdi_0_pubkey_id, &curr_pubkey));

  memcpy(&cdi_0_pubkey, &curr_pubkey, sizeof(ecdsa_p256_public_key_t));

  TRY(dice_cdi_0_cert_build(&kZeroDigest, 0, &cdi_0_key_ids, &uds_pubkey,
                            &curr_pubkey, all_certs, &curr_cert_size));
  TRY(sc_keymgr_dpe_erase_slot(kKeymgrDPEAttestSlot));
  cdi_0_offset = perso_blob_to_host.next_free;
  // DO NOT CHANGE THE "CDI_0" STRING BELOW with modifying the `dice_cert_names`
  // collection in sw/host/provisioning/ft_lib/src/lib.rs.
  TRY(perso_tlv_push_cert_to_perso_blob(
      "CDI_0", /*needs_endorsement=*/false, kDiceCertFormat, all_certs,
      curr_cert_size, blob_version, &perso_blob_to_host));

  // Generate CDI_1 keys and cert by advancing Slot 2 -> Slot 1, then erase the
  // retained CDI_0 context in Slot 2.
  curr_cert_size = kCdi1MaxCertSizeBytes;
  compute_keymgr_dpe_owner_binding();
  keymgr_dpe_advance_data_get(&adv_sealing_data, &adv_attestation_data,
                              kKeymgrDPEAttestAltSlot, kKeymgrDPEAttestSlot,
                              kScKeymgrDPESlotPolEraseParent);
  TRY(sc_keymgr_dpe_advance_owner(adv_sealing_data, adv_attestation_data));
  sc_keymgr_dpe_diversification_t cdi1_div =
      dice_key_diversifier_for_slot(&kDiceKeyCdi1, kKeymgrDPEAttestSlot);
  sc_keymgr_dpe_ecc_key_t cdi1_key = kDiceKeyCdi1;
  cdi1_key.keymgr_dpe_diversifier = &cdi1_div;
  TRY(otbn_boot_cert_ecc_p256_keygen(cdi1_key, &cdi_1_pubkey_id, &curr_pubkey));
  TRY(dice_cdi_1_cert_build(&kZeroDigest, &kZeroDigest, &kZeroDigest, 0,
                            kOwnerAppDomainProd, &cdi_1_key_ids, &cdi_0_pubkey,
                            &curr_pubkey, all_certs, &curr_cert_size));
  TRY(sc_keymgr_dpe_erase_slot(kKeymgrDPEAttestAltSlot));
  cdi_1_offset = perso_blob_to_host.next_free;
  // DO NOT CHANGE THE "CDI_1" STRING BELOW with modifying the `dice_cert_names`
  // collection in sw/host/provisioning/ft_lib/src/lib.rs.
  TRY(perso_tlv_push_cert_to_perso_blob(
      "CDI_1", /*needs_endorsement=*/false, kDiceCertFormat, all_certs,
      curr_cert_size, blob_version, &perso_blob_to_host));

  return OK_STATUS();
}

static status_t compute_tbs_was_hmac(perso_blob_t *perso_blob_to_host) {
  // Read out the WAS from NVM.
  hmac_key_t was;
  static_assert(
      kNvmInfoFieldWaferAuthSecretSizeIn32BitWords == kHmacKeyNumWords,
      "WAS size expected to be same size as HMAC-SHA256 key.");
  nvm_ctrl_info_perms_set(kNvmInfoFieldWaferAuthSecret.page,
                          kNvmPagePermsReadOnly);
  nvm_ctrl_info_cfg_set(kNvmInfoFieldWaferAuthSecret.page, kNvmPageCfgRaw);
  TRY(manuf_nvm_info_field_read(kNvmInfoFieldWaferAuthSecret, was.key,
                                kNvmInfoFieldWaferAuthSecretSizeIn32BitWords));

  // Detect the version of the blob.
  perso_blob_version_t version = kPersoBlobVersionV0;
  size_t offset = 0;
  TRY(perso_tlv_get_blob_version(perso_blob_to_host->body,
                                 sizeof(perso_blob_to_host->body), &version,
                                 &offset));

  // Compute HMAC of TBS certs with WAS as the key.
  // HSMs and host tooling will compute an HMAC in big endian format, so we do
  // the same to make the comparison easier.
  sc_hmac_hmac_sha256_init(was, /*big_endian_digest=*/true);
  uint8_t *tlv_buf = perso_blob_to_host->body + offset;
  size_t num_objs = perso_blob_to_host->num_objs;
  if (offset > 0) {
    num_objs--;
  }
  uint32_t obj_size;
  perso_tlv_object_type_t obj_type;
  perso_tlv_cert_obj_t cert_obj;
  for (size_t i = 0; i < num_objs; ++i) {
    obj_type = perso_tlv_object_type(tlv_buf, version);
    obj_size = perso_tlv_object_size(tlv_buf, version);
    if (obj_type == kPersoObjectTypeX509Tbs) {
      TRY(perso_tlv_get_cert_obj(tlv_buf, obj_size, version, &cert_obj));
      hmac_sha256_update(cert_obj.cert_body_p, cert_obj.cert_body_size);
    }
    tlv_buf += obj_size;
  }
  hmac_sha256_process();
  hmac_digest_t digest;
  hmac_sha256_final(&digest);

  // Push hash into perso blob.
  TRY(perso_tlv_push_object_to_perso_blob(kPersoObjectTypeWasTbsHmac,
                                          digest.digest, kHmacDigestNumBytes,
                                          version, perso_blob_to_host));

  // Read complete device ID and push into perso blob. The host will need the
  // device ID to reconstruct the WAS.
  uint32_t device_id[kHwCfgDeviceIdSizeIn32BitWords] = {0};
  TRY(otp_ctrl_testutils_dai_read32_array(&otp_ctrl, kDifOtpCtrlPartitionHwCfg0,
                                          kHwCfgDeviceIdOffset, device_id,
                                          ARRAYSIZE(device_id)));
  TRY(perso_tlv_push_object_to_perso_blob(kPersoObjectTypeDeviceId, device_id,
                                          kHwCfgDeviceIdSizeInBytes, version,
                                          perso_blob_to_host));

  return OK_STATUS();
}

static status_t boot_data_cfg_initialize(void) {
  // Configure the boot data OTP word.
  if (!status_ok(
          manuf_individualize_device_nvm_info_boot_data_cfg_check(&otp_ctrl))) {
    TRY(manuf_individualize_device_field_cfg(
        &otp_ctrl,
        OTP_CTRL_PARAM_CREATOR_SW_CFG_NVM_INFO_BOOT_DATA_CFG_OFFSET));
  }

  // Loads the boot data configuration from OTP.
  nvm_page_cfg_t boot_data_cfg = nvm_ctrl_boot_data_cfg_get();

  nvm_page_perms_t perm = kNvmPagePermsErase;

  // Erase the BootData pages. This is necessary to ensure that the owner
  // block is written to a clean page and to avoid ECC errors in the
  // next boot.
  nvm_ctrl_info_perms_set(kNvmInfoPageBootData0, perm);
  nvm_ctrl_info_perms_set(kNvmInfoPageBootData1, perm);
  nvm_ctrl_info_cfg_set(kNvmInfoPageBootData0, boot_data_cfg);
  nvm_ctrl_info_cfg_set(kNvmInfoPageBootData1, boot_data_cfg);

  TRY(nvm_ctrl_info_erase(kNvmInfoPageBootData0));
  TRY(nvm_ctrl_info_erase(kNvmInfoPageBootData1));

  return OK_STATUS();
}

static status_t install_owner(owner_config_t *config,
                              owner_application_keyring_t *keyring) {
  // Get the boot_data; installing the owner will write it back with the
  // ownership_state set to LockedOwner.
  boot_data_t boot_data;
  TRY(boot_data_read(kLcStateProd, &boot_data));

  // Initialize the ownership-related NVM pages.
  nvm_page_perms_t perm = kNvmPagePermsReadWrite;
  nvm_page_cfg_t cfg = kNvmPageCfgScrambled;
  nvm_ctrl_info_perms_set(kNvmInfoPageOwnerSlot0, perm);
  nvm_ctrl_info_cfg_set(kNvmInfoPageOwnerSlot0, cfg);
  nvm_ctrl_info_perms_set(kNvmInfoPageOwnerSlot1, perm);
  nvm_ctrl_info_cfg_set(kNvmInfoPageOwnerSlot1, cfg);

  // Initializes the boot data NVM configuration in OTP, and erases the boot
  // data pages to avoid integrity errors in the next boot.
  // `sku_creator_owner_init` will write the owner block to the NVM.
  TRY(boot_data_cfg_initialize());

  // Initialize ownership.  This will write the owner block into OwnerSlot0 and
  // set the ownership_state to LockedOwner.  The first boot of the ROM_EXT
  // will create a redundanty copy in OwnerSlot1.
  TRY(sku_creator_owner_init(&boot_data));
  TRY(owner_block_parse(&owner_page[0],
                        /*check_only=*/kHardenedBoolFalse, config, keyring));
  return OK_STATUS();
}

// Returns how much data is left in the perso blob receive buffer (i.e., `body`
// field). Useful when scanning the receive buffer containing perso LTV objects.
static size_t max_available(void) {
  if (perso_blob_from_host.next_free > sizeof(perso_blob_from_host.body))
    return 0;  // This could never happen, but just in case.

  return sizeof(perso_blob_from_host.body) - perso_blob_from_host.next_free;
}

/**
 * Find the next certificate perso LTV object in the receive perso buffer and
 * copy it to the passed in location.
 *
 * @param dest Pointer to pointer in the destination buffer; this function
 *             advances the pointer by the size of the copied certificate perso
 *             LTV object.
 * @param free_room Pointer to the size of the destination buffer; this function
 *                  reduces the size of the buffer by the size of the copied
 *                  certificate perso LTV object.
 */
static perso_blob_version_t perso_blob_from_host_version;
static status_t extract_next_cert(uint8_t **dest, size_t *free_room) {
  // A just in case sanity check that the next free location in the perso blob
  // data buffer is at the end of the buffer.
  if (perso_blob_from_host.next_free > sizeof(perso_blob_from_host.body)) {
    return INTERNAL();  // Something is really screwed up.
  }

  // Scan the received buffer until the next endorsed cert is found.
  while (perso_blob_from_host.num_objs != 0) {
    perso_tlv_cert_obj_t block;

    // Extract the next perso LTV object, aborting if it is not a certificate.
    rom_error_t err = perso_tlv_get_cert_obj(
        perso_blob_from_host.body + perso_blob_from_host.next_free,
        max_available(), perso_blob_from_host_version, &block);
    switch (err) {
      case kErrorOk:
        break;
      case kErrorPersoTlvCertObjNotFound: {
        // The object found is not a certificate. Skip to next perso LTV object.
        perso_blob_from_host.next_free += block.obj_size;
        perso_blob_from_host.num_objs--;
        continue;
      }
      default:
        return INTERNAL();
    }

    // Check there is enough room in the destination buffer to copy the
    // certificate perso LTV object.
    if (*free_room < block.obj_size)
      return RESOURCE_EXHAUSTED();

    // Copy the certificate object to the destination buffer.
    uint8_t *dest_p = *dest;
    memcpy(dest_p, block.obj_p, block.obj_size);

    // Advance destination buffer pointer and reduce free space counter.
    *dest = dest_p + block.obj_size;
    *free_room = *free_room - block.obj_size;

    // Advance pointer to next perso LTV object in the receive buffer.
    perso_blob_from_host.next_free += block.obj_size;
    perso_blob_from_host.num_objs--;
    return OK_STATUS();
  }

  return OK_STATUS();
}

static status_t write_cert_to_dice_page(const cert_nvm_info_layout_t *layout,
                                        perso_tlv_cert_obj_t *block,
                                        uint8_t *cert_data,
                                        uint32_t page_offset,
                                        uint32_t cert_write_size_bytes) {
  base_printf("Importing %s cert to %s ...\n", block->name, layout->group_name);
  if ((page_offset + cert_write_size_bytes) > sizeof(dice_page.data)) {
    LOG_ERROR("%s %s certificate did not fit into the info page.",
              layout->group_name, block->name);
    return OUT_OF_RANGE();
  }

  // The page will be zero-padded between obj_size to cert_write_size_bytes.
  TRY_CHECK(block->obj_size <= cert_write_size_bytes);

  // Copy the actual certificate data into the cert buffer.
  memcpy(dice_page.data + page_offset, cert_data, block->obj_size);

  return OK_STATUS();
}

static status_t write_digest_to_dice_page(const cert_nvm_info_layout_t *layout,
                                          uint32_t page_offset) {
  base_printf("Digesting %s page ...\n", layout->group_name);

  hmac_sha256(dice_page.data, sizeof(dice_page.data), &dice_page.digest);

  return OK_STATUS();
}

size_t orig_num_objects_from_host;
static status_t personalize_endorse_certificates(ujson_t *uj) {
  /*****************************************************************************
   * Certificate Export and Endorsement.
   ****************************************************************************/
  // Export the certificates to the provisioning appliance.
  // DO NOT CHANGE THE BELOW STRING without modifying the host code in
  // sw/host/provisioning/ft_lib/src/lib.rs
  base_printf("Exporting TBS certificates ...\n");
  RESP_OK_PADDED_NO_CRC(ujson_serialize_with_padding_perso_blob_t, uj,
                        &perso_blob_to_host, kPersoBlobSerializedMaxSize);

  // Import endorsed certificates from the provisioning appliance.
  // DO NOT CHANGE THE BELOW STRING without modifying the host code in
  // sw/host/provisioning/ft_lib/src/lib.rs
  base_printf("Importing endorsed certificates ...\n");
  TRY(dif_gpio_write(&gpio, kGpioPinSpiConsoleRxReady, true));
  TRY(ujson_deserialize_perso_blob_t(uj, &perso_blob_from_host));
  TRY(dif_gpio_write(&gpio, kGpioPinSpiConsoleRxReady, false));

  // Detect the version of the blob received from the host.
  perso_blob_from_host.next_free = 0;
  perso_blob_from_host_version = kPersoBlobVersionV0;
  if (perso_blob_from_host.num_objs > 0) {
    size_t offset = 0;
    TRY(perso_tlv_get_blob_version(perso_blob_from_host.body,
                                   sizeof(perso_blob_from_host.body),
                                   &perso_blob_from_host_version, &offset));

    if (offset > 0) {
      perso_blob_from_host.next_free = offset;
      perso_blob_from_host.num_objs--;
    }
  }

  perso_blob_version_t blob_version =
      (perso_blob_version_t)certgen_inputs.blob_version;
  if (perso_blob_from_host_version != blob_version) {
    return INVALID_ARGUMENT();
  }

  /*****************************************************************************
   * Rearrange certificates to prepare for writing to NVM.
   *
   * All certificates are ordered in a buffer (all_certs) according to the order
   * in which they will be written to NVM. That order is:
   * 1. UDS cert
   * 2. CDI_0 cert
   * 3. CDI_1 cert
   * 4. Provision Extension certs
   ****************************************************************************/
  // We start scanning the received perso LTV buffer we received from the host.
  // We assume that the endorsed UDS cert is the first certificate
  // in the buffer (even if preceeded by other types of perso LTV objects).
  //
  // Location where the next cert perso LTV object will be copied to in the
  // `all_certs` buffer.
  uint8_t *next_cert = all_certs;
  // How much room left in the destination (`all_certs`) buffer.
  size_t free_room = sizeof(all_certs);
  // Helper structure caching certificate information from a certificate perso
  // LTV object.
  perso_tlv_cert_obj_t block;

  // CWT DICE doesn't need host to endorse any certificate for it, so all
  // payload are in the "perso_blob_to_host".
  // Default to this setting, and move to X509 setting if the flag is set.
  size_t cert_offsets[3] = {uds_offset, cdi_0_offset, cdi_1_offset};
  size_t cert_offsets_count = 3;
  if (kDiceCertFormat == kDiceCertFormatX509TcbInfo) {
    // Exract the UDS cert perso LTV object.
    TRY(extract_next_cert(&next_cert, &free_room));
    // Extract the two CDI cert perso LTV objects which were endorsed on-device
    // and sent to the host.
    cert_offsets[0] = cert_offsets[1];
    cert_offsets[1] = cert_offsets[2];
    cert_offsets_count = 2;
  }
  // Extract the cert perso LTV objects which were endorsed on-device and send
  // to the host.
  for (size_t i = 0; i < cert_offsets_count; i++) {
    size_t offset = cert_offsets[i];
    TRY(perso_tlv_get_cert_obj(perso_blob_to_host.body + offset,
                               sizeof(perso_blob_to_host.body) - offset,
                               blob_version, &block));
    if (block.obj_size > free_room)
      return RESOURCE_EXHAUSTED();
    memcpy(next_cert, block.obj_p, block.obj_size);
    next_cert += block.obj_size;
    free_room -= block.obj_size;
  }

  orig_num_objects_from_host = perso_blob_from_host.num_objs;
  // Extract the remaining cert perso LTV objects received from the host.
  while (perso_blob_from_host.num_objs)
    TRY(extract_next_cert(&next_cert, &free_room));

  /*****************************************************************************
   * Save Certificates to Flash.
   ****************************************************************************/
  // This is where the certificates to be copied are stored, each one encoded as
  // a perso LTV object. Reset the `next_cert` pointer and `free_room` size.
  next_cert = all_certs;
  free_room = sizeof(all_certs);
  for (size_t i = 0; i < ARRAYSIZE(cert_nvm_layout); i++) {
    const cert_nvm_info_layout_t curr_layout = cert_nvm_layout[i];
    uint32_t page_offset = 0;

    // Skip the page if it is not in use.
    if (!curr_layout.used) {
      continue;
    }

    memset(&dice_page, 0, sizeof(dice_page));

    if (blob_version == kPersoBlobVersionV1) {
      // Write version block to start of the page.
      uint16_t header = 0;
      PERSO_TLV_SET_FIELD(Objh, Type, header, kPersoObjectTypeBlobVersion);
      PERSO_TLV_SET_FIELD(Objh, Size, header,
                          sizeof(perso_tlv_object_header_t) +
                              sizeof(perso_tlv_blob_version_payload_t));
      memcpy(dice_page.data + page_offset, &header, sizeof(uint16_t));
      page_offset += sizeof(uint16_t);

      uint16_t version_val = __builtin_bswap16(kPersoBlobVersionV1);
      memcpy(dice_page.data + page_offset, &version_val, sizeof(uint16_t));
      page_offset += sizeof(uint16_t);

      // Pad to 8 bytes alignment.
      page_offset = util_round_up_to(page_offset, 3);
    }

    // This is a bit brittle, but we expect the sum of {layout}.num_certs values
    // in the following NVM layout sections to be equal to the number of
    // endorsed extension certificates received from the host.
    for (size_t j = 0; j < curr_layout.num_certs; j++) {
      // Extract the cert block from the `all_certs` buffer.
      TRY(perso_tlv_get_cert_obj(next_cert, free_room, blob_version, &block));
      // Round up the size to the nearest word boundary.
      uint32_t cert_size_words = util_size_to_words(block.obj_size);
      uint32_t cert_size_bytes_ru = cert_size_words * sizeof(uint32_t);
      TRY(write_cert_to_dice_page(&curr_layout, &block, next_cert, page_offset,
                                  cert_size_bytes_ru));
      page_offset += cert_size_bytes_ru;
      next_cert += block.obj_size;

      // Each certificate must be 8 bytes aligned (flash word size).
      page_offset = util_round_up_to(page_offset, 3);
    }

    if (curr_layout.need_digest) {
      TRY(write_digest_to_dice_page(&curr_layout, page_offset));
    }

    TRY(nvm_ctrl_info_write(curr_layout.info_page, /*page_offset=*/0,
                            util_size_to_words(sizeof(dice_page)), &dice_page));
  }

  // DO NOT CHANGE THE BELOW STRING without modifying the host code in
  // sw/host/provisioning/ft_lib/src/lib.rs
  base_printf("Finished importing certificates.\n");

  return OK_STATUS();
}

static status_t send_final_hash(ujson_t *uj, serdes_sha256_hash_t *hash) {
  TRY(dif_gpio_write(&gpio, kGpioPinSpiConsoleTxReady, true));
  TRY(RESP_OK_PADDED_NO_CRC(ujson_serialize_with_padding_serdes_sha256_hash_t,
                            uj, hash, kSerdesSha256HashSerializedMaxSize));
  TRY(dif_gpio_write(&gpio, kGpioPinSpiConsoleTxReady, false));
  return OK_STATUS();
}

/**
 * Compare the OTP measurement used during certificate generation with the OTP
 * measurment calculated from the final OTP values. Ensure that the UDS
 * certificate was generated using the correct OTP values.
 */
static status_t check_otp_measurement_pre_lock(hmac_digest_t *measurement,
                                               otp_partition_t partition) {
  hmac_digest_t final_measurement;
  TRY(measure_otp_partition(partition, &final_measurement,
                            /*use_expected_values=*/false));

  TRY_CHECK(final_measurement.digest[1] == measurement->digest[1]);
  TRY_CHECK(final_measurement.digest[0] == measurement->digest[0]);
  return OK_STATUS();
}

/**
 * Compare the OTP measurement used during certificate generation with the
 * digest stored in the OTP. Ensure that the UDS certificate was generated using
 * the correct OTP values.
 */
static status_t check_otp_measurement_post_lock(hmac_digest_t *measurement,
                                                uint32_t offset) {
  uint64_t expected_digest = otp_read64(offset);
  uint32_t digest_hi = expected_digest >> 32;
  uint32_t digest_lo = expected_digest & UINT32_MAX;
  TRY_CHECK(digest_hi == measurement->digest[1]);
  TRY_CHECK(digest_lo == measurement->digest[0]);
  return OK_STATUS();
}

static status_t finalize_otp_partitions(void) {
  TRY(check_next_slot_bootable());

  // Complete the provisioning of OTP OwnerSwCfg partition.
  if (!status_ok(manuf_individualize_device_owner_sw_cfg_check(&otp_ctrl))) {
    TRY(manuf_individualize_device_field_cfg(
        &otp_ctrl, OTP_CTRL_PARAM_OWNER_SW_CFG_ROM_BOOTSTRAP_DIS_OFFSET));
    TRY(check_otp_measurement_pre_lock(&otp_owner_sw_cfg_measurement,
                                       kOtpPartitionOwnerSwCfg));
    TRY(manuf_individualize_device_owner_sw_cfg_lock(&otp_ctrl));
  }
  TRY(check_otp_measurement_post_lock(
      &otp_owner_sw_cfg_measurement,
      OTP_CTRL_PARAM_OWNER_SW_CFG_DIGEST_OFFSET));

  // Complete the provisioning of OTP CreatorSwCfg partition.
  if (!status_ok(manuf_individualize_device_creator_sw_cfg_check(&otp_ctrl))) {
    TRY(manuf_individualize_device_field_cfg(
        &otp_ctrl, OTP_CTRL_PARAM_CREATOR_SW_CFG_MANUF_STATE_OFFSET));
    TRY(manuf_individualize_device_field_cfg(
        &otp_ctrl, OTP_CTRL_PARAM_CREATOR_SW_CFG_IMMUTABLE_ROM_EXT_EN_OFFSET));
    TRY(check_otp_measurement_pre_lock(&otp_creator_sw_cfg_measurement,
                                       kOtpPartitionCreatorSwCfg));
    TRY(manuf_individualize_device_creator_sw_cfg_lock(&otp_ctrl));
  }
  TRY(check_otp_measurement_post_lock(
      &otp_creator_sw_cfg_measurement,
      OTP_CTRL_PARAM_CREATOR_SW_CFG_DIGEST_OFFSET));

  return OK_STATUS();
}

static status_t configure_ate_gpio_indicators(void) {
  // IOR11 / gpio1 pin 26 is for SPI console RX ready signal.
  TRY(dif_pinmux_output_select(
      &pinmux, kTopEarlgreyPinmuxMioOutIor11,
      kTopEarlgreyPinmuxOutselGpio1Gpio0 + kGpioPinSpiConsoleRxReady));
  // IOR10 / gpio1 pin 25 is for SPI console TX ready signal.
  TRY(dif_pinmux_output_select(
      &pinmux, kTopEarlgreyPinmuxMioOutIor10,
      kTopEarlgreyPinmuxOutselGpio1Gpio0 + kGpioPinSpiConsoleTxReady));
  // IOR12 / gpio1 pin 27 is for error reporting.
  TRY(dif_pinmux_output_select(
      &pinmux, kTopEarlgreyPinmuxMioOutIor12,
      kTopEarlgreyPinmuxOutselGpio1Gpio0 + kGpioPinTestError));
  // IOR13 / gpio1 pin 28 is for test done reporting.
  TRY(dif_pinmux_output_select(
      &pinmux, kTopEarlgreyPinmuxMioOutIor13,
      kTopEarlgreyPinmuxOutselGpio1Gpio0 + kGpioPinTestDone));
  // IOR7 / gpio1 pin 22 is for test start reporting.
  TRY(dif_pinmux_output_select(
      &pinmux, kTopEarlgreyPinmuxMioOutIor7,
      kTopEarlgreyPinmuxOutselGpio1Gpio0 + kGpioPinTestStart));
  TRY(dif_gpio_output_set_enabled_all(
      &gpio, (1u << kGpioPinTestStart) | (1u << kGpioPinTestDone) |
                 (1u << kGpioPinTestError) | (1u << kGpioPinSpiConsoleTxReady) |
                 (1u << kGpioPinSpiConsoleRxReady)));
  TRY(dif_gpio_write_all(&gpio, /*write_val=*/0));  // Initialize all to 0.
  return OK_STATUS();
}

static status_t provision(ujson_t *uj) {
  // Provision OTP, NVM secrets, certs, and install the first owner.
  TRY(lc_ctrl_testutils_operational_state_check(&lc_ctrl));
  TRY(personalize_otp_and_nvm_secrets(uj));

  TRY(personalize_gen_dice_certificates(uj));
  owner_config_t owner_config;
  owner_application_keyring_t owner_keyring = {0};
  TRY(install_owner(&owner_config, &owner_keyring));

  // Erase all of the owner-reserved INFO pages before performing any
  // DICE or owner-customized certificate generation.
  TRY(erase_owner_info_pages(&owner_config));

  personalize_extension_pre_endorse_t pre_endorse = {
      .uj = uj,
      .certgen_inputs = &certgen_inputs,
      .perso_blob_to_host = &perso_blob_to_host,
      .cert_nvm_layout = cert_nvm_layout,
      .uds_pubkey = &uds_pubkey,
      .uds_pubkey_id = &uds_pubkey_id,
      .otp_creator_sw_cfg_measurement = &otp_creator_sw_cfg_measurement,
      .otp_owner_sw_cfg_measurement = &otp_owner_sw_cfg_measurement,
      .otp_rot_creator_auth_codesign_measurement =
          &otp_rot_creator_auth_codesign_measurement,
      .otp_rot_creator_auth_state_measurement =
          &otp_rot_creator_auth_state_measurement};
  TRY(personalize_extension_pre_cert_endorse(&pre_endorse));
  TRY(compute_tbs_was_hmac(pre_endorse.perso_blob_to_host));
  TRY(log_self_hash(pre_endorse.perso_blob_to_host));

  // Endorse TBS certs and install in NVM.
  TRY(personalize_endorse_certificates(uj));
  TRY(hash_all_certs());
  personalize_extension_post_endorse_t post_endorse = {
      .uj = uj,
      .perso_blob_from_host = &perso_blob_from_host,
      .cert_nvm_layout = cert_nvm_layout};
  post_endorse.perso_blob_from_host->num_objs = orig_num_objects_from_host;
  TRY(personalize_extension_post_cert_endorse(&post_endorse));

  // Check the hash of all perso objects with the host to confirm integrity of
  // the transmission / provisioning operations.
  serdes_sha256_hash_t hash;
  hmac_sha256_process();
  hmac_sha256_final((hmac_digest_t *)&hash);
  TRY(send_final_hash(uj, &hash));

  // Complete any remaining OTP programming.
  TRY(finalize_otp_partitions());

  return OK_STATUS();
}

bool test_main(void) {
  // Log our boot status in the lifecycle token registers.
  const manifest_t *self = rom_ext_manifest_a_get();
  lifecycle_claim(kMultiBitBool8True);
  lifecycle_set_status(kLifecycleStatusWordRomExtVersion, self->version_minor);
  lifecycle_set_status(kLifecycleStatusWordRomExtSecVersion,
                       self->security_version);
  lifecycle_set_status(kLifecycleStatusWordOwnerVersion, 0);
  lifecycle_set_status(kLifecycleStatusWordDeviceStatus,
                       kLifecycleDeviceStatusPersoStart);
  lifecycle_claim(kMultiBitBool8False);

  // Unconditionally disable the watchdog timer.
  // This is needed to avoid a watchdog reset if enabled in the ROM.
  watchdog_disable();

  // Enable peripherals, ATE GPIO indicators, and the SPI console.
  CHECK_STATUS_OK(peripheral_handles_init());
  pinmux_testutils_init(&pinmux);
  CHECK_STATUS_OK(configure_ate_gpio_indicators());
  CHECK_DIF_OK(dif_gpio_write(&gpio, kGpioPinTestStart, true));
  CHECK_STATUS_OK(entropy_complex_init(kHardenedBoolFalse));
  ujson_t uj = ujson_ottf_console();

  // Read the reset reason directly from the RSTMGR.
  // This is needed to clear the reset reason before the first call to
  // `personalize_otp_and_nvm_secrets()`, which will reset the device.
  uint32_t reason = rstmgr_reason_get();
  if (reason != 0) {
    rstmgr_reason_clear(reason);
  }

  // Execute personalization provisioning sequence.
  status_t result = provision(&uj);
  if (!status_ok(result)) {
    CHECK_DIF_OK(dif_gpio_write(&gpio, kGpioPinTestError, true));
  } else {
    CHECK_DIF_OK(dif_gpio_write(&gpio, kGpioPinTestDone, true));
  }

  // DO NOT CHANGE THE BELOW STRING without modifying the host code in
  // sw/host/provisioning/ft_lib/src/lib.rs
  base_printf("Personalization done.\n");

  return true;
}
