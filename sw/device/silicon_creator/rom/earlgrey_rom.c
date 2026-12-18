// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include <assert.h>
#include <stdbool.h>
#include <stdint.h>

#include "hw/top/dt/otp_ctrl.h"  // Generated.
#include "sw/device/lib/arch/device.h"
#include "sw/device/lib/base/bitfield.h"
#include "sw/device/lib/base/csr.h"
#include "sw/device/lib/base/hardened.h"
#include "sw/device/lib/base/hardened_memory.h"
#include "sw/device/lib/base/macros.h"
#include "sw/device/lib/base/memory.h"
#include "sw/device/lib/base/stdasm.h"
#include "sw/device/silicon_creator/lib/base/boot_measurements.h"
#include "sw/device/silicon_creator/lib/base/sec_mmio.h"
#include "sw/device/silicon_creator/lib/base/static_critical_version.h"
#include "sw/device/silicon_creator/lib/boot_data.h"
#include "sw/device/silicon_creator/lib/boot_log.h"
#include "sw/device/silicon_creator/lib/build_info.h"
#include "sw/device/silicon_creator/lib/cfi.h"
#include "sw/device/silicon_creator/lib/drivers/alert.h"
#include "sw/device/silicon_creator/lib/drivers/ast.h"
#include "sw/device/silicon_creator/lib/drivers/hmac.h"
#include "sw/device/silicon_creator/lib/drivers/ibex.h"
#include "sw/device/silicon_creator/lib/drivers/keymgr_dpe.h"
#include "sw/device/silicon_creator/lib/drivers/kmac.h"
#include "sw/device/silicon_creator/lib/drivers/lifecycle.h"
#include "sw/device/silicon_creator/lib/drivers/otbn.h"
#include "sw/device/silicon_creator/lib/drivers/otp.h"
#include "sw/device/silicon_creator/lib/drivers/pinmux.h"
#include "sw/device/silicon_creator/lib/drivers/pwrmgr.h"
#include "sw/device/silicon_creator/lib/drivers/retention_sram.h"
#include "sw/device/silicon_creator/lib/drivers/rnd.h"
#include "sw/device/silicon_creator/lib/drivers/rstmgr.h"
#include "sw/device/silicon_creator/lib/drivers/sensor_ctrl.h"
#include "sw/device/silicon_creator/lib/drivers/uart.h"
#include "sw/device/silicon_creator/lib/drivers/watchdog.h"
#include "sw/device/silicon_creator/lib/error.h"
#include "sw/device/silicon_creator/lib/nvm_ctrl.h"
#include "sw/device/silicon_creator/lib/shutdown.h"
#include "sw/device/silicon_creator/lib/sigverify/flash_exec.h"
#include "sw/device/silicon_creator/lib/sigverify/mldsa_mu.h"
#include "sw/device/silicon_creator/lib/sigverify/mldsa_verify.h"
#include "sw/device/silicon_creator/lib/sigverify/spx_key.h"
#include "sw/device/silicon_creator/lib/sigverify/spx_verify.h"
#include "sw/device/silicon_creator/lib/sigverify/usage_constraints.h"
#include "sw/device/silicon_creator/lib/stack_utilization.h"
#include "sw/device/silicon_creator/rom/boot_policy.h"
#include "sw/device/silicon_creator/rom/boot_policy_ptrs.h"
#include "sw/device/silicon_creator/rom/bootstrap.h"
#include "sw/device/silicon_creator/rom/rom.h"
#include "sw/device/silicon_creator/rom/rom_epmp.h"
#include "sw/device/silicon_creator/rom/rom_state.h"
#include "sw/device/silicon_creator/rom/sigverify_keys_mldsa.h"
#include "sw/device/silicon_creator/rom/sigverify_otp_keys.h"

#include "hw/top/hmac_regs.h"  // Generated.
#include "hw/top/otp_ctrl_regs.h"
#include "hw/top/rstmgr_regs.h"
#include "hw/top_earlgrey/sw/autogen/top_earlgrey.h"

/**
 * Table of forward branch Control Flow Integrity (CFI) counters.
 *
 * Columns: Name, Initital Value.
 *
 * Each counter is indexed by Name. The Initial Value is used to initialize the
 * counters with unique values with a good hamming distance. The values are
 * restricted to 11-bit to be able use immediate load instructions.

 * Encoding generated with
 * $ ./util/design/sparse-fsm-encode.py -d 6 -m 7 -n 11 \
 *     --avoid-zero -s 1630646358
 *
 * Minimum Hamming distance: 6
 * Maximum Hamming distance: 8
 * Minimum Hamming weight: 6
 * Maximum Hamming weight: 8
 */
// clang-format off
#define ROM_CFI_FUNC_COUNTERS_TABLE(X) \
  X(kCfiRomMain,         0x4ab) \
  X(kCfiRomInit,         0x1df) \
  X(kCfiRomVerify,       0x2ec) \
  X(kCfiRomVerifyImm,    0x565) \
  X(kCfiRomTryBoot,      0x7b6) \
  X(kCfiRomPreBootCheck, 0x339) \
  X(kCfiRomBoot,         0x65a)
// clang-format on

// Define counters and constant values required by the CFI counter macros.
CFI_DEFINE_COUNTERS(rom_counters, ROM_CFI_FUNC_COUNTERS_TABLE);

// Life cycle state of the chip.
lifecycle_state_t lc_state = (lifecycle_state_t)0;
// Boot data from flash.
boot_data_t boot_data = {0};
// Whether we are "simply" waking from low power mode.
static hardened_bool_t waking_from_low_power = 0;
// First stage (ROM-->ROM_EXT) secure boot keys loaded from OTP.
static sigverify_otp_key_ctx_t sigverify_ctx;
// A ram copy of the OTP word controlling how to handle NVM ECC errors.
uint32_t nvm_ecc_exc_handler_en;
// A check value for the reset reason.
uint32_t reset_reason_check;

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

static inline bool rom_console_enabled(void) {
  return otp_read32(OTP_CTRL_PARAM_OWNER_SW_CFG_ROM_BANNER_EN_OFFSET) !=
         kHardenedBoolFalse;
}

/**
 * Prints a banner during bootup.
 *
 * OpenTitan:ssss-pppp-rr
 *
 * Where:
 * - ssss: Silicon Creator ID.
 * - pppp: Product ID.
 * - rr: Revision ID.
 */
static void rom_banner(void) {
  if (!rom_console_enabled()) {
    return;
  }
  //                          a t i T n e p O
  const uint64_t kTitle1 = 0x617469546e65704f;
  //                          : n
  const uint32_t kTitle2 = 0x3a6e;
  const uint32_t kNewline = 0x0a0d;
  lifecycle_hw_rev_t hw;
  lifecycle_hw_rev_get(&hw);
  uart_write_imm(kTitle1);
  uart_write_imm(kTitle2);
  uart_write_hex(hw.silicon_creator_id, sizeof(hw.silicon_creator_id), '-');
  uart_write_hex(hw.product_id, sizeof(hw.product_id), '-');
  uart_write_hex(hw.revision_id, sizeof(hw.revision_id), kNewline);
}

/**
 * Prints a status message indicating that the ROM is entering bootstrap mode.
 */
static void rom_bootstrap_message(void) {
  //                              a r t s t o o b
  const uint64_t kBootstrap1 = 0x61727473746f6f62;
  //                             \n\r 1 : p
  const uint64_t kBootstrap2 = 0x0a0d313a70;
  uart_write_imm(kBootstrap1);
  uart_write_imm(kBootstrap2);
}

/**
 * Performs once-per-boot initialization of ROM modules and peripherals.
 */
OT_WARN_UNUSED_RESULT
static rom_error_t rom_init(void) {
  CFI_FUNC_COUNTER_INCREMENT(rom_counters, kCfiRomInit, 1);
  sec_mmio_init();
  uint32_t reset_reasons = rstmgr_reason_get();
  reset_reason_check =
      reset_reasons ^
      (otp_read32(
           OTP_CTRL_PARAM_OWNER_SW_CFG_ROM_RESET_REASON_CHECK_VALUE_OFFSET) &
       0xFFFF);
  if (reset_reasons != (1U << RSTMGR_RESET_INFO_LOW_POWER_EXIT_BIT)) {
    // The above compares all bits, rather than just the one indication "low
    // power exit", because if there is any other reset reason, besides
    // LOW_POWER_EXIT, it means that the chip did full reset while coming out of
    // low power.  In that case, the state of AON IP blocks would have been
    // reset, and the ROM should not treat this as "waking from low power".
    waking_from_low_power = kHardenedBoolFalse;

    // Initialize pinmux configuration so we can use the UART, (except if waking
    // up from low power, as the pinmux will in such case have retained its
    // previous configuration.)
    pinmux_init();
  } else {
    waking_from_low_power = kHardenedBoolTrue;
  }

  // Configure UART0 as stdout.
  uart_init(kUartNCOValue);

  // Set static_critical region format version.
  static_critical_version = kStaticCriticalVersion2;

  // There are no conditional checks before writing to this CSR because it is
  // expected that if relevant Ibex countermeasures are disabled, this will
  // result in a nop.
  CSR_WRITE(CSR_REG_SECURESEED, rnd_uint32());

  // Write the OTP value to bits 0 to 5 of the cpuctrl CSR.
  uint32_t cpuctrl_csr;
  CSR_READ(CSR_REG_CPUCTRL, &cpuctrl_csr);
  cpuctrl_csr = bitfield_field32_write(
      cpuctrl_csr, (bitfield_field32_t){.mask = 0x3f, .index = 0},
      otp_read32(OTP_CTRL_PARAM_CREATOR_SW_CFG_CPUCTRL_OFFSET));
  CSR_WRITE(CSR_REG_CPUCTRL, cpuctrl_csr);

  lc_state = lifecycle_state_get();

  // Update epmp config for debug rom according to lifecycle state.
  rom_epmp_config_debug_rom(lc_state);

  if (launder32(waking_from_low_power) != kHardenedBoolTrue) {
    HARDENED_CHECK_EQ(waking_from_low_power, kHardenedBoolFalse);
    // Re-initialize the watchdog timer, if the RESET was caused by anything
    // besides waking from low power (which would have left the watchdog in its
    // previous configuration).
    watchdog_init(lc_state);
    SEC_MMIO_WRITE_INCREMENT(kWatchdogSecMmioInit);

    // Re-initialize sensor_ctrl.
    HARDENED_RETURN_IF_ERROR(sensor_ctrl_configure(lc_state));
    pwrmgr_cdc_sync(kSensorCtrlSyncCycles);
  } else {
    HARDENED_CHECK_EQ(waking_from_low_power, kHardenedBoolTrue);
  }

  // Initialize the shutdown policy.
  HARDENED_RETURN_IF_ERROR(shutdown_init(lc_state));

  nvm_ctrl_init();
  SEC_MMIO_WRITE_INCREMENT(kNvmCtrlSecMmioInit);
  nvm_ecc_exc_handler_en =
      otp_read32(OTP_CTRL_PARAM_OWNER_SW_CFG_ROM_NVM_ECC_EXC_HANDLER_EN_OFFSET);

  // Initialize in-memory copy of the ePMP register configuration.
  rom_epmp_state_init(lc_state);

  // Check that AST is in the expected state.
  HARDENED_RETURN_IF_ERROR(ast_check(lc_state));

  // Initialize the retention RAM based on the reset reason and the OTP value.
  // Note: Retention RAM is always reset on PoR regardless of the OTP value.
  uint32_t reset_mask =
      (1 << kRstmgrReasonPowerOn) |
      otp_read32(OTP_CTRL_PARAM_CREATOR_SW_CFG_RET_RAM_RESET_MASK_OFFSET);
  if ((reset_reasons & reset_mask) != 0) {
    retention_sram_init();
    // The high nybble controls the retram readback enable.
    retention_sram_readback_enable(
        otp_read32(OTP_CTRL_PARAM_OWNER_SW_CFG_ROM_SRAM_READBACK_EN_OFFSET) >>
        4);
    retention_sram_get()->creator.last_shutdown_reason = kErrorOk;
  }

  // Initialize boot_log
  boot_log_t *boot_log = &retention_sram_get()->creator.boot_log;
  memset(boot_log, 0, sizeof(*boot_log));
  boot_log->identifier = kBootLogIdentifier;
  boot_log->chip_version = kBuildInfo.scm_revision;
  boot_log->retention_ram_initialized =
      reset_reasons & reset_mask ? kHardenedBoolTrue : kHardenedBoolFalse;

  // Always store the retention RAM version so the ROM_EXT can depend on its
  // accuracy even after scrambling.
  retention_sram_get()->version = kRetentionSramVersion4;

  // Store the reset reason in retention RAM.
  retention_sram_get()->creator.reset_reasons = reset_reasons;

  // Print a nice message.
  if (waking_from_low_power != kHardenedBoolTrue) {
    rom_banner();
  }

  // Double check the reset reason value against the OTP-defined value.
  reset_reason_check = launder32(reset_reason_check) ^ rstmgr_reason_get();
  uint32_t check_val =
      otp_read32(
          OTP_CTRL_PARAM_OWNER_SW_CFG_ROM_RESET_REASON_CHECK_VALUE_OFFSET) >>
      16;
  if (launder32(check_val) != kHardenedBoolFalse) {
    // Double-check the reset reason.
    if (launder32(check_val) == reset_reason_check) {
      HARDENED_CHECK_EQ(check_val, reset_reason_check);
      // Reset reasons equal, do nothing.
    } else {
      return kErrorRomResetReasonFault;
    }
  } else {
    // Configured to not double-check the reset reason.
    HARDENED_CHECK_EQ(check_val, kHardenedBoolFalse);
  }

  // Clear the register if configured to do so.
  if (otp_read32(
          OTP_CTRL_PARAM_OWNER_SW_CFG_ROM_PRESERVE_RESET_REASON_EN_OFFSET) !=
      kHardenedBoolTrue) {
    rstmgr_reason_clear(reset_reasons);
  }

  sec_mmio_check_values(rnd_uint32());
  sec_mmio_check_counters(/*expected_check_count=*/1);

  CFI_FUNC_COUNTER_INCREMENT(rom_counters, kCfiRomInit, 2);
  return kErrorOk;
}

/**
 * Verifies a ROM_EXT.
 *
 * This function performs bounds checks on the fields of the manifest, checks
 * its `identifier` and `security_version` fields, and verifies its signature.
 *
 * @param Manifest of the ROM_EXT to be verified.
 * @param[out] nvm_exec Value to write to the NVM EXEC register.
 * @return Result of the operation.
 */
OT_WARN_UNUSED_RESULT
static rom_error_t rom_verify(const manifest_t *manifest, uint32_t *nvm_exec) {
  // Check security version and manifest constraints.
  //
  // The poisoning work (`anti_rollback`) invalidates signatures if the
  // security version of the manifest is smaller than the minimum required
  // security version.
  const uint32_t extra_word = UINT32_MAX;
  const uint32_t *anti_rollback = NULL;
  size_t anti_rollback_len = 0;
  if (launder32(manifest->security_version) <
      boot_data.min_security_version_rom_ext) {
    anti_rollback = &extra_word;
    anti_rollback_len = sizeof(extra_word);
  }
  *nvm_exec = 0;
  HARDENED_RETURN_IF_ERROR(boot_policy_manifest_check(manifest, &boot_data));
  CFI_FUNC_COUNTER_INCREMENT(rom_counters, kCfiRomVerify, 1);

  // Load secure boot keys from OTP into RAM.
  HARDENED_RETURN_IF_ERROR(sigverify_otp_keys_init(&sigverify_ctx));
  // ML-DSA-87 public key and signature extensions (mandatory).
  const manifest_ext_mldsa87_key_t *ext_mldsa_key = NULL;
  HARDENED_RETURN_IF_ERROR(
      manifest_ext_get_mldsa87_key(manifest, &ext_mldsa_key));
  const manifest_ext_mldsa87_signature_t *ext_mldsa_signature = NULL;
  HARDENED_RETURN_IF_ERROR(
      manifest_ext_get_mldsa87_signature(manifest, &ext_mldsa_signature));

  // Optional SLH-DSA public key and signature extensions (Hybrid slots only):
  // both must be present or both absent.
  const manifest_ext_spx_key_t *ext_spx_key = NULL;
  const manifest_ext_spx_signature_t *ext_spx_signature = NULL;
  const sigverify_spx_key_t *spx_key = NULL;
  const sigverify_spx_signature_t *spx_signature = NULL;
  uint32_t spx_ext_err =
      (uint32_t)manifest_ext_get_spx_key(manifest, &ext_spx_key) +
      (uint32_t)manifest_ext_get_spx_signature(manifest, &ext_spx_signature);
  switch (launder32(spx_ext_err)) {
    case (uint32_t)kErrorOk * 2:
      HARDENED_CHECK_EQ(spx_ext_err, (uint32_t)kErrorOk * 2);
      spx_key = &ext_spx_key->key;
      spx_signature = &ext_spx_signature->signature;
      break;
    case (uint32_t)kErrorManifestBadExtension * 2:
      HARDENED_CHECK_EQ(spx_ext_err, (uint32_t)kErrorManifestBadExtension * 2);
      if (manifest->extensions.entries[0].identifier != 0 ||
          manifest->extensions.entries[1].identifier != 0) {
        return kErrorManifestBadExtension;
      }
      break;
    default:
      return kErrorManifestBadExtension;
  }

  // Match the `"OT-ROOT-v1"` commitment across all 8 unified OTP slots and
  // rebuild `second_share` dynamically for ML-DSA-only slots (0 for Hybrid).
  uint32_t mldsa_tr[kMldsa87TrWords];
  hardened_memshred(mldsa_tr, kMldsa87TrWords);
  const sigverify_rom_mldsa_key_t *mldsa_key = NULL;
  uint32_t second_share = 0;
  HARDENED_RETURN_IF_ERROR(
      sigverify_mldsa_key_get(&sigverify_ctx, &ext_mldsa_key->key, spx_key,
                              lc_state, mldsa_tr, &mldsa_key, &second_share));
  HARDENED_CHECK_NE(mldsa_key, NULL);

  // Measure ROM_EXT and portions of manifest via SHA256 digest.
  // Initialize ROM_EXT measurement in .static_critical with garbage.
  memset(boot_measurements.rom_ext.data, (int)rnd_uint32(),
         sizeof(boot_measurements.rom_ext.data));
  // Add anti-rollback poisoning word to measurement.
  hmac_sha256_init();
  hmac_sha256_update(anti_rollback, anti_rollback_len);
  HARDENED_CHECK_GE(manifest->security_version,
                    boot_data.min_security_version_rom_ext);
  // Add manifest usage constraints to the measurement.
  manifest_usage_constraints_t usage_constraints_from_hw;
  sigverify_usage_constraints_get(manifest->usage_constraints.selector_bits,
                                  &usage_constraints_from_hw);
  hmac_sha256_update(&usage_constraints_from_hw,
                     sizeof(usage_constraints_from_hw));
  // Add remaining part of manifest / ROM_EXT image to the measurement.
  manifest_digest_region_t digest_region = manifest_digest_region_get(manifest);
  hmac_sha256_update(digest_region.start, digest_region.length);
  hmac_sha256_process();
  // `hmac_sha256_final` produces the digest in reverse byte order, matching
  // `.static_critical` `boot_measurements.rom_ext`.
  hmac_digest_t rev_digest;
  hmac_sha256_final(&rev_digest);
  // Copy the ROM_EXT measurement to the .static_critical section.
  static_assert(sizeof(boot_measurements.rom_ext) == sizeof(rev_digest),
                "Unexpected ROM_EXT digest size.");
  memcpy(&boot_measurements.rom_ext, &rev_digest,
         sizeof(boot_measurements.rom_ext));

  // Compute FIPS 204 Pure ML-DSA-87 message representative `mu`.
  uint32_t mldsa_mu[kMldsa87MuWords];
  hardened_memshred(mldsa_mu, kMldsa87MuWords);
  rom_error_t mu_err = mldsa87_compute_mu(
      mldsa_tr, &usage_constraints_from_hw, sizeof(usage_constraints_from_hw),
      anti_rollback, anti_rollback_len, digest_region.start,
      digest_region.length, mldsa_mu);
  hardened_memshred(mldsa_tr, kMldsa87TrWords);
  if (launder32(mu_err) != kErrorOk) {
    hardened_memshred(mldsa_mu, kMldsa87MuWords);
    return mu_err;
  }
  HARDENED_CHECK_EQ(mu_err, kErrorOk);

  CFI_FUNC_COUNTER_INCREMENT(rom_counters, kCfiRomVerify, 2);

  // Dispatch verification mode from the trusted OTP `key_type` word.
  sigverify_key_type_t slot_key_type =
      ((const sigverify_rom_mldsa_key_t *)launderw((uintptr_t)mldsa_key))
          ->entry.key_type;
  *nvm_exec = 0;
  switch (launder32(slot_key_type)) {
    case kSigverifyKeyTypeTestMldsaOnly:
    case kSigverifyKeyTypeDevMldsaOnly:
    case kSigverifyKeyTypeProdMldsaOnly: {
      HARDENED_CHECK_EQ(spx_key, NULL);
      HARDENED_CHECK_EQ(spx_signature, NULL);
      uint32_t mldsa_exec = 0;
      rom_error_t err = sigverify_mldsa87_verify(
          &ext_mldsa_key->key, &ext_mldsa_signature->signature, mldsa_mu,
          /*double_verify=*/kHardenedBoolTrue, &mldsa_exec);
      hardened_memshred(mldsa_mu, kMldsa87MuWords);
      HARDENED_RETURN_IF_ERROR(err);

      uint32_t exec = mldsa_exec ^ second_share;
      HARDENED_CHECK_EQ(exec, kSigverifyFlashExec);
      *nvm_exec = exec;
      return kErrorOk;
    }

    case kSigverifyKeyTypeTestHybrid:
    case kSigverifyKeyTypeDevHybrid:
    case kSigverifyKeyTypeProdHybrid: {
      HARDENED_CHECK_NE(spx_key, NULL);
      HARDENED_CHECK_NE(spx_signature, NULL);
      HARDENED_CHECK_EQ(second_share, 0);

      // Compute the big-endian SHA-384 prehash digest before starting either
      // verification so both message digests complete first.
      hmac_sha384_digest_t sha384_digest;
      hmac_sha384_init();
      if (anti_rollback_len > 0) {
        hmac_sha384_update(anti_rollback, anti_rollback_len);
      }
      hmac_sha384_update(&usage_constraints_from_hw,
                         sizeof(usage_constraints_from_hw));
      hmac_sha384_update(digest_region.start, digest_region.length);
      hmac_sha384_process();
      hmac_sha384_final(&sha384_digest);

      // Verify ML-DSA-87 and SHA-384 prehash SLH-DSA sequentially in random
      // order.
      uint32_t mldsa_exec = 0;
      uint32_t spx_exec = 0;
      rom_error_t err;
      if (rnd_uint32() < 0x80000000) {
        err = sigverify_mldsa87_verify(
            &ext_mldsa_key->key, &ext_mldsa_signature->signature, mldsa_mu,
            /*double_verify=*/kHardenedBoolFalse, &mldsa_exec);
        hardened_memshred(mldsa_mu, kMldsa87MuWords);
        if (launder32(err) != kErrorOk) {
          hardened_memshred(sha384_digest.digest, kHmacSha384DigestNumWords);
          return err;
        }
        HARDENED_CHECK_EQ(err, kErrorOk);

        err = sigverify_spx_verify_prehash_sha384(spx_signature, spx_key,
                                                  &sha384_digest, &spx_exec);
        hardened_memshred(sha384_digest.digest, kHmacSha384DigestNumWords);
        HARDENED_RETURN_IF_ERROR(err);
      } else {
        err = sigverify_spx_verify_prehash_sha384(spx_signature, spx_key,
                                                  &sha384_digest, &spx_exec);
        hardened_memshred(sha384_digest.digest, kHmacSha384DigestNumWords);
        if (launder32(err) != kErrorOk) {
          hardened_memshred(mldsa_mu, kMldsa87MuWords);
          return err;
        }
        HARDENED_CHECK_EQ(err, kErrorOk);

        err = sigverify_mldsa87_verify(
            &ext_mldsa_key->key, &ext_mldsa_signature->signature, mldsa_mu,
            /*double_verify=*/kHardenedBoolFalse, &mldsa_exec);
        hardened_memshred(mldsa_mu, kMldsa87MuWords);
        HARDENED_RETURN_IF_ERROR(err);
      }

      uint32_t exec = mldsa_exec ^ spx_exec;
      HARDENED_CHECK_EQ(exec, kSigverifyFlashExec);
      *nvm_exec = exec;
      return kErrorOk;
    }

    default:
      hardened_memshred(mldsa_mu, kMldsa87MuWords);
      return kErrorSigverifyBadMldsaKey;
  }
}

/* These symbols are defined in
 * `opentitan/sw/device/silicon_creator/rom/rom.ld`, and describes the
 * location of the flash header.
 */
extern char _rom_ext_virtual_start_address[];
extern char _rom_ext_virtual_size[];
/**
 * Compute the virtual address corresponding to the physical address `lma_addr`.
 *
 * @param manifest Pointer to the current manifest.
 * @param lma_addr Load address or physical address.
 * @return the computed virtual address.
 */
OT_WARN_UNUSED_RESULT
static inline uintptr_t rom_ext_vma_get(const manifest_t *manifest,
                                        uintptr_t lma_addr) {
  return (lma_addr - (uintptr_t)manifest +
          (uintptr_t)_rom_ext_virtual_start_address);
}

/**
 * Performs consistency checks before booting a ROM_EXT.
 *
 * All of the checks in this function are expected to pass and any failures
 * result in shutdown.
 */
static void rom_pre_boot_check(void) {
  CFI_FUNC_COUNTER_INCREMENT(rom_counters, kCfiRomPreBootCheck, 1);

  // Check the alert_handler and entropy_src configuration.
  SHUTDOWN_IF_ERROR(alert_config_check(lc_state));
  SHUTDOWN_IF_ERROR(rnd_health_config_check(lc_state, kHardenedBoolTrue));
  CFI_FUNC_COUNTER_INCREMENT(rom_counters, kCfiRomPreBootCheck, 2);

  // Check cached life cycle state against the value reported by hardware.
  lifecycle_state_t lc_state_check = lifecycle_state_get();
  if (launder32(lc_state_check) != lc_state) {
    HARDENED_TRAP();
  }
  HARDENED_CHECK_EQ(lc_state_check, lc_state);
  CFI_FUNC_COUNTER_INCREMENT(rom_counters, kCfiRomPreBootCheck, 3);

  // Check cached boot data.
  rom_error_t boot_data_ok = boot_data_check(&boot_data);
  if (launder32(boot_data_ok) != kErrorOk) {
    HARDENED_TRAP();
  }
  HARDENED_CHECK_EQ(boot_data_ok, kErrorOk);
  CFI_FUNC_COUNTER_INCREMENT(rom_counters, kCfiRomPreBootCheck, 4);

  // Check the ePMP state
  SHUTDOWN_IF_ERROR(epmp_state_check());
  CFI_FUNC_COUNTER_INCREMENT(rom_counters, kCfiRomPreBootCheck, 5);

  // Check the cpuctrl CSR.
  uint32_t cpuctrl_csr;
  uint32_t cpuctrl_otp =
      otp_read32(OTP_CTRL_PARAM_CREATOR_SW_CFG_CPUCTRL_OFFSET);
  CSR_READ(CSR_REG_CPUCTRL, &cpuctrl_csr);
  // We only mask the 8th bit (`ic_scr_key_valid`) to include exception flags
  // (bits 6 and 7) in the check.
  cpuctrl_csr = bitfield_bit32_write(cpuctrl_csr, 8, false);
  if (launder32(cpuctrl_csr) != cpuctrl_otp) {
    HARDENED_TRAP();
  }
  HARDENED_CHECK_EQ(cpuctrl_csr, cpuctrl_otp);
  // Check rstmgr alert and cpu info collection configuration.
  SHUTDOWN_IF_ERROR(
      rstmgr_info_en_check(retention_sram_get()->creator.reset_reasons));
  CFI_FUNC_COUNTER_INCREMENT(rom_counters, kCfiRomPreBootCheck, 6);

  sec_mmio_check_counters(/*expected_check_count=*/6);
  CFI_FUNC_COUNTER_INCREMENT(rom_counters, kCfiRomPreBootCheck, 7);
}

/**
 * Measures the combination of software configuration OTP digests and the digest
 * of the secure boot keys.
 *
 * @param measurement Pointer to the measurement of the partitions.
 * @return rom_error_t Result of the operation.
 */
static rom_error_t rom_measure_otp_partitions(
    keymgr_dpe_binding_value_t *measurement) {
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
  hmac_sha256_update(sigverify_ctx.keys.integrity_measurement.digest,
                     kHmacSha384DigestNumBytes);
  hmac_sha256_process();
  hmac_digest_t otp_measurement;
  hmac_sha256_final(&otp_measurement);
  memcpy(measurement->data, otp_measurement.digest, kHmacDigestNumBytes);
  return kErrorOk;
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
    HARDENED_CHECK_EQ(digest_lo, 0);
    HARDENED_CHECK_EQ(digest_hi, 0);
    return kHardenedBoolFalse;
  }
  HARDENED_CHECK_NE(digest_lo | digest_hi, 0);
  return kHardenedBoolTrue;
}

/**
 * Boots a ROM_EXT.
 *
 * Note: This function should not return under normal conditions. Any returns
 * from this function must result in shutdown.
 *
 * @param manifest Manifest of the ROM_EXT to boot.
 * @param nvm_exec Value to write to the NVM EXEC register.
 * @return rom_error_t Result of the operation.
 */
OT_WARN_UNUSED_RESULT
static rom_error_t rom_boot(const manifest_t *manifest,
                            uintptr_t imm_section_entry_point,
                            uint32_t nvm_exec) {
  CFI_FUNC_COUNTER_INCREMENT(rom_counters, kCfiRomBoot, 1);

  boot_log_t *boot_log = &retention_sram_get()->creator.boot_log;
  boot_log->rom_ext_slot =
      manifest == boot_policy_manifest_a_get() ? kBootSlotA : kBootSlotB;
  boot_log_digest_update(boot_log);

  // The attestation measurement is either the OTP measurement or the binding
  // value from the manifest, depending on the OTP_MEAS_EN OTP switch.
  keymgr_dpe_binding_value_t attestation_measurement;
  uint32_t use_otp_measurement =
      otp_read32(OTP_CTRL_PARAM_OWNER_SW_CFG_ROM_KEYMGR_OTP_MEAS_EN_OFFSET);
  if (launder32(use_otp_measurement) == kHardenedBoolTrue) {
    HARDENED_CHECK_EQ(use_otp_measurement, kHardenedBoolTrue);
    HARDENED_RETURN_IF_ERROR(
        rom_measure_otp_partitions(&attestation_measurement));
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

  // Without a locked SECRET2 partition the hardware does not release the
  // creator root key, which results in a fatal error if the keymgr dpe
  // invokes any derivation operation. Thus leave the keymgr_dpe in reset and
  // let the next stage run.
  hardened_bool_t secret2_locked = rom_secret2_locked();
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
    HARDENED_RETURN_IF_ERROR(sc_keymgr_dpe_advance_initial(kKeymgrDPESealSlot));
  } else {
    HARDENED_CHECK_EQ(secret2_locked, kHardenedBoolFalse);
    // TODO(#30830): Gracefully handle if secret2 is not locked. This option
    // should not brick the ROM code.
  }

  // Verify the values written by the sec_mmio... framework
  sec_mmio_check_values(rnd_uint32());
  sec_mmio_check_counters(/*expected_check_count=*/3);

  // Without a locked SECRET2 partition the hardware does not release the
  // creator root key, which results in a fatal error if the keymgr dpe
  // invokes any derivation operation. Thus leave the keymgr_dpe in reset and
  // let the next stage run.
  secret2_locked = rom_secret2_locked();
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
    HARDENED_RETURN_IF_ERROR(
        sc_keymgr_dpe_advance_creator(adv_sealing_data, adv_attestation_data));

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

  // Verify the values written by the sec_mmio... framework
  sec_mmio_check_values(rnd_uint32());
  sec_mmio_check_counters(/*expected_check_count=*/5);

  // Configure address translation, compute the epmp regions and the entry
  // point for the virtual address in case the address translation is enabled.
  // Otherwise, compute the epmp regions and the entry point for the load
  // address.
  epmp_region_t text_region = manifest_code_region_get(manifest);
  uintptr_t entry_point = manifest_entry_point_get(manifest);
  switch (launder32(manifest->address_translation)) {
    case kHardenedBoolTrue:
      HARDENED_CHECK_EQ(manifest->address_translation, kHardenedBoolTrue);
      ibex_addr_remap_set(0, (uintptr_t)_rom_ext_virtual_start_address,
                          (uintptr_t)manifest, (size_t)_rom_ext_virtual_size);
      SEC_MMIO_WRITE_INCREMENT(kAddressTranslationSecMmioConfigure);

      // Unlock read-only for the whole rom_ext virtual memory.
      HARDENED_RETURN_IF_ERROR(epmp_state_check());
      rom_epmp_unlock_rom_ext_r(
          (epmp_region_t){.start = (uintptr_t)_rom_ext_virtual_start_address,
                          .end = (uintptr_t)_rom_ext_virtual_start_address +
                                 (uintptr_t)_rom_ext_virtual_size});

      // Move the ROM_EXT execution section from the load address to the virtual
      // address.
      text_region.start = rom_ext_vma_get(manifest, text_region.start);
      text_region.end = rom_ext_vma_get(manifest, text_region.end);
      entry_point = rom_ext_vma_get(manifest, entry_point);
      break;
    case kHardenedBoolFalse:
      HARDENED_CHECK_EQ(manifest->address_translation, kHardenedBoolFalse);
      break;
    default:
      HARDENED_TRAP();
  }

  // Unlock execution of ROM_EXT executable code (text) sections.
  HARDENED_RETURN_IF_ERROR(epmp_state_check());
  rom_epmp_unlock_rom_ext_rx(text_region);

  CFI_FUNC_COUNTER_PREPCALL(rom_counters, kCfiRomBoot, 2, kCfiRomPreBootCheck);
  rom_pre_boot_check();
  CFI_FUNC_COUNTER_INCREMENT(rom_counters, kCfiRomBoot, 4);
  CFI_FUNC_COUNTER_CHECK(rom_counters, kCfiRomPreBootCheck, 8);

  // Enable execution of code from flash if signature is verified.
  nvm_ctrl_exec_set(nvm_exec);
  SEC_MMIO_WRITE_INCREMENT(kNvmCtrlSecMmioExecSet);

  // one more "sec_mmio_check_counters" is run inside rom_pre_boot_check()!
  sec_mmio_check_values(rnd_uint32());
  sec_mmio_check_counters(/*expected_check_count=*/8);

  // Jump to ROM_EXT entry point.
  enum {
    /**
     * Expected value of the `kCfiRomTryBoot` counter when jumping to the first
     * ROM_EXT image.
     */
    kCfiRomTryBootManifest0Val = 3 * kCfiIncrement + kCfiRomTryBootVal0,
    /**
     * Expected value of the `kCfiRomTryBoot` counter when jumping to the second
     * ROM_EXT image.
     */
    kCfiRomTryBootManifest1Val = 14 * kCfiIncrement + kCfiRomTryBootVal0,
  };
  const manifest_t *manifest_check = NULL;
  switch (launder32(rom_counters[kCfiRomTryBoot])) {
    case kCfiRomTryBootManifest0Val:
      HARDENED_CHECK_EQ(rom_counters[kCfiRomTryBoot],
                        kCfiRomTryBootManifest0Val);
      manifest_check = boot_policy_manifests_get().ordered[0];
      break;
    case kCfiRomTryBootManifest1Val:
      HARDENED_CHECK_EQ(rom_counters[kCfiRomTryBoot],
                        kCfiRomTryBootManifest1Val);
      manifest_check = boot_policy_manifests_get().ordered[1];
      break;
    default:
      HARDENED_TRAP();
  }
  HARDENED_CHECK_EQ(manifest, manifest_check);

#if OT_BUILD_FOR_STATIC_ANALYZER
  assert(manifest_check != NULL);
#endif

  if (launder32(manifest_check->address_translation) == kHardenedBoolTrue) {
    HARDENED_CHECK_EQ(manifest_check->address_translation, kHardenedBoolTrue);
    HARDENED_CHECK_EQ(rom_ext_vma_get(manifest_check,
                                      manifest_entry_point_get(manifest_check)),
                      entry_point);
  } else {
    HARDENED_CHECK_EQ(manifest_check->address_translation, kHardenedBoolFalse);
    HARDENED_CHECK_EQ(manifest_entry_point_get(manifest_check), entry_point);
  }
  CFI_FUNC_COUNTER_INCREMENT(rom_counters, kCfiRomBoot, 5);

  // In a normal build, this function inlines to nothing.
  stack_utilization_print();

  if (imm_section_entry_point != kHardenedBoolFalse) {
    ((rom_ext_entry_point *)imm_section_entry_point)();
  }
  // Jump to ROM_EXT.
  ((rom_ext_entry_point *)entry_point)();
  return kErrorRomBootFailed;
}

static rom_error_t rom_verify_immutable_section(
    rom_error_t verify_result, const manifest_t *manifest,
    uintptr_t *imm_section_entry_point) {
  CFI_FUNC_COUNTER_INCREMENT(rom_counters, kCfiRomVerifyImm, 1);
  *imm_section_entry_point = kHardenedBoolFalse;
  // Verify the immutable ROM_EXT section.
  uint32_t rom_ext_immutable_section_enabled =
      otp_read32(OTP_CTRL_PARAM_CREATOR_SW_CFG_IMMUTABLE_ROM_EXT_EN_OFFSET);
  if (launder32(rom_ext_immutable_section_enabled) == kHardenedBoolTrue) {
    HARDENED_CHECK_EQ(rom_ext_immutable_section_enabled, kHardenedBoolTrue);
    // Get offset and length of immutable ROM_EXT code partition.
    uintptr_t immutable_rom_ext_start_offset = (uintptr_t)otp_read32(
        OTP_CTRL_PARAM_CREATOR_SW_CFG_IMMUTABLE_ROM_EXT_START_OFFSET_OFFSET);
    size_t immutable_rom_ext_length = (size_t)otp_read32(
        OTP_CTRL_PARAM_CREATOR_SW_CFG_IMMUTABLE_ROM_EXT_LENGTH_OFFSET);
    uintptr_t immutable_rom_ext_entry_point =
        (uintptr_t)manifest + immutable_rom_ext_start_offset;

    // Compute a hash of the code section.
    // Include the start offset and the length of the section in the hash.
    hmac_sha384_init();
    hmac_sha384_update(&immutable_rom_ext_start_offset,
                       /*len=*/sizeof(uintptr_t));
    hmac_sha384_update(&immutable_rom_ext_length, /*len=*/sizeof(size_t));
    hmac_sha384_update((const void *)immutable_rom_ext_entry_point,
                       immutable_rom_ext_length);
    hmac_sha384_process();
    hmac_sha384_digest_t actual_immutable_section_digest;
    hmac_sha384_final(&actual_immutable_section_digest);

    // Validate the hash matches that in OTP; otherwise return
    // `kErrorRomImmSection` so the caller can fall back to the other slot.
    static_assert(
        OTP_CTRL_PARAM_CREATOR_SW_CFG_IMMUTABLE_ROM_EXT_SHA384_HASH_SIZE ==
            kHmacSha384DigestNumBytes,
        "Unexpected immutable ROM_EXT hash OTP field size.");
    hmac_sha384_digest_t immutable_rom_ext_hash;
    otp_read(OTP_CTRL_PARAM_CREATOR_SW_CFG_IMMUTABLE_ROM_EXT_SHA384_HASH_OFFSET,
             immutable_rom_ext_hash.digest, kHmacSha384DigestNumWords);
    size_t i = 0;
    for (; launder32(i) < kHmacSha384DigestNumWords; ++i) {
      if (immutable_rom_ext_hash.digest[i] !=
          actual_immutable_section_digest.digest[i]) {
        return kErrorRomImmSection;
      }
    }
    HARDENED_CHECK_EQ(i, kHmacSha384DigestNumWords);
    // If address translation is enabled, adjust the entry_point.
    if (launder32(manifest->address_translation) == kHardenedBoolTrue) {
      HARDENED_CHECK_EQ(manifest->address_translation, kHardenedBoolTrue);
      immutable_rom_ext_entry_point =
          rom_ext_vma_get(manifest, immutable_rom_ext_entry_point);
    } else {
      HARDENED_CHECK_NE(manifest->address_translation, kHardenedBoolTrue);
    }
    if (launder32(verify_result) == kErrorOk) {
      HARDENED_CHECK_EQ(verify_result, kErrorOk);
      *imm_section_entry_point = immutable_rom_ext_entry_point;
    }
    CFI_FUNC_COUNTER_INCREMENT(rom_counters, kCfiRomVerifyImm, 2);
  } else {
    HARDENED_CHECK_NE(rom_ext_immutable_section_enabled, kHardenedBoolTrue);
    CFI_FUNC_COUNTER_INCREMENT(rom_counters, kCfiRomVerifyImm, 2);
  }
  CFI_FUNC_COUNTER_INCREMENT(rom_counters, kCfiRomVerifyImm, 3);
  return verify_result;
}

/**
 * Attempts to boot ROM_EXTs in the order given by the boot policy module.
 *
 * @return Result of the last attempt.
 */
OT_WARN_UNUSED_RESULT
static rom_error_t rom_try_boot(void) {
  CFI_FUNC_COUNTER_INCREMENT(rom_counters, kCfiRomTryBoot, 1);

  // Read boot data from flash
  HARDENED_RETURN_IF_ERROR(boot_data_read(lc_state, &boot_data));

  boot_policy_manifests_t manifests = boot_policy_manifests_get();
  uint32_t nvm_exec = 0;
  uintptr_t imm_section_entry_point = kHardenedBoolFalse;

  CFI_FUNC_COUNTER_PREPCALL(rom_counters, kCfiRomTryBoot, 2, kCfiRomVerify);
  rom_error_t error = rom_verify(manifests.ordered[0], &nvm_exec);
  CFI_FUNC_COUNTER_PREPCALL(rom_counters, kCfiRomTryBoot, 4, kCfiRomVerifyImm);
  error = rom_verify_immutable_section(error, manifests.ordered[0],
                                       &imm_section_entry_point);
  CFI_FUNC_COUNTER_INCREMENT(rom_counters, kCfiRomTryBoot, 6);

  if (launder32(error) == kErrorOk) {
    HARDENED_CHECK_EQ(error, kErrorOk);
    CFI_FUNC_COUNTER_CHECK(rom_counters, kCfiRomVerify, 3);
    CFI_FUNC_COUNTER_CHECK(rom_counters, kCfiRomVerifyImm, 4);
    CFI_FUNC_COUNTER_INIT(rom_counters, kCfiRomTryBoot);
    CFI_FUNC_COUNTER_PREPCALL(rom_counters, kCfiRomTryBoot, 1, kCfiRomBoot);
    HARDENED_RETURN_IF_ERROR(
        rom_boot(manifests.ordered[0], imm_section_entry_point, nvm_exec));
    return kErrorRomBootFailed;
  }

  // Abort any in-progress HMAC or KMAC operation, wait until OTBN is idle or
  // locked, and wipe OTBN DMEM before attempting Slot B (leaving IMEM loaded).
  hmac_sha256_configure(/*big_endian_digest=*/false);
  kmac_shake256_abort();
  if (sc_otbn_busy_wait_for_done() == kErrorOk) {
    OT_DISCARD(sc_otbn_dmem_sec_wipe());
  }

  CFI_FUNC_COUNTER_PREPCALL(rom_counters, kCfiRomTryBoot, 7, kCfiRomVerify);
  error = rom_verify(manifests.ordered[1], &nvm_exec);
  CFI_FUNC_COUNTER_PREPCALL(rom_counters, kCfiRomTryBoot, 9, kCfiRomVerifyImm);
  HARDENED_RETURN_IF_ERROR(rom_verify_immutable_section(
      error, manifests.ordered[1], &imm_section_entry_point));
  CFI_FUNC_COUNTER_INCREMENT(rom_counters, kCfiRomTryBoot, 11);
  CFI_FUNC_COUNTER_CHECK(rom_counters, kCfiRomVerify, 3);
  CFI_FUNC_COUNTER_CHECK(rom_counters, kCfiRomVerifyImm, 4);
  CFI_FUNC_COUNTER_PREPCALL(rom_counters, kCfiRomTryBoot, 12, kCfiRomBoot);
  HARDENED_RETURN_IF_ERROR(
      rom_boot(manifests.ordered[1], imm_section_entry_point, nvm_exec));
  return kErrorRomBootFailed;
}

/*
 * The bootstrap request is the `kRomStateBootstrapCheck` and
 * `kRomStateBootstrap` ROM states argument. It must be undefined before
 * entering the `kRomStateBootstrapCheck` state as only the
 * `kRomStateBootstrapCheck` run callback or hooks should set it to either
 * `kHardenedBoolFalse` or `kHardenedBoolTrue`.
 */
static hardened_bool_t bootstrap_request = 0;

enum {
  kRomStateCnt = 4,
};

/**
 * Table of ROM states.
 *
 * Encoding generated with:
 * $ ./util/design/sparse-fsm-encode.py -d 6 -m 4 -n 16 \
 *     -s 519644925 --language=c
 */
// clang-format off
#define ROM_STATES(X)                                                               \
  X(kRomStateInit,           0x5616, rom_state_init, NULL)                          \
  X(kRomStateBootstrapCheck, 0x0a92, rom_state_bootstrap_check, &bootstrap_request) \
  X(kRomStateBootstrap,      0xd0a0, rom_state_bootstrap, &bootstrap_request)       \
  X(kRomStateBootRomExt,     0xed14, rom_state_boot_rom_ext, NULL)
// clang-format on

ROM_STATE_INIT_TABLE(rom_states, kRomStateCnt, ROM_STATES);

static OT_WARN_UNUSED_RESULT rom_error_t rom_state_init(void *arg,
                                                        uint32_t *next_state) {
  CFI_FUNC_COUNTER_INIT(rom_counters, kCfiRomMain);

  CFI_FUNC_COUNTER_PREPCALL(rom_counters, kCfiRomMain, 1, kCfiRomInit);
  HARDENED_RETURN_IF_ERROR(rom_init());
  CFI_FUNC_COUNTER_INCREMENT(rom_counters, kCfiRomMain, 3);

  *next_state = kRomStateBootstrapCheck;

  return kErrorOk;
}

static OT_WARN_UNUSED_RESULT rom_error_t
rom_state_bootstrap_check(void *arg, uint32_t *next_state) {
  if (launder32(waking_from_low_power) != kHardenedBoolTrue) {
    HARDENED_CHECK_EQ(waking_from_low_power, kHardenedBoolFalse);

    hardened_bool_t *bootstrap_req = (hardened_bool_t *)arg;

    if (launder32(*bootstrap_req) == 0) {
      // The pre_ hook has not set the bootstrap request flag, it has to be
      // checked and set to True or False
      HARDENED_CHECK_EQ(*bootstrap_req, 0);
      *bootstrap_req = bootstrap_requested();
    }

    // The bootstrap request flag must now be True or False.
    if (launder32(*bootstrap_req) == kHardenedBoolTrue) {
      HARDENED_CHECK_EQ(*bootstrap_req, kHardenedBoolTrue);
      *next_state = kRomStateBootstrap;
      return kErrorOk;
    }
  }

  // We are not bootstrapping, aiming for ROM ext.
  *next_state = kRomStateBootRomExt;
  return kErrorOk;
}

static OT_WARN_UNUSED_RESULT rom_error_t
rom_state_bootstrap(void *arg, uint32_t *next_state) {
  hardened_bool_t *bootstrap_req = (hardened_bool_t *)arg;

  if (launder32(*bootstrap_req) == kHardenedBoolTrue) {
    HARDENED_CHECK_EQ(*bootstrap_req, kHardenedBoolTrue);
    rom_bootstrap_message();
    watchdog_disable();
    // `bootstrap` will not return unless there is an error.
    HARDENED_RETURN_IF_ERROR(bootstrap());
  }

  return kErrorRomBootFailed;
}

static OT_WARN_UNUSED_RESULT rom_error_t
rom_state_boot_rom_ext(void *arg, uint32_t *next_state) {
  // `rom_try_boot` will not return unless there is an error.
  CFI_FUNC_COUNTER_PREPCALL(rom_counters, kCfiRomMain, 4, kCfiRomTryBoot);
  return rom_try_boot();
}

void rom_main(void) {
  CFI_FUNC_COUNTER_INIT(rom_counters, kCfiRomMain);
  shutdown_finalize(rom_state_fsm_walk(rom_states, kRomStateCnt, kRomStateInit,
                                       rom_states_cfi));
}
