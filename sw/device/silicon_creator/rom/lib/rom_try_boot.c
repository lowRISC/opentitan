// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/silicon_creator/rom/lib/rom_try_boot.h"

#include <assert.h>
#include <stdint.h>

#include "sw/device/lib/base/bitfield.h"
#include "sw/device/lib/base/csr.h"
#include "sw/device/lib/base/hardened.h"
#include "sw/device/lib/base/macros.h"
#include "sw/device/lib/base/memory.h"
#include "sw/device/silicon_creator/lib/base/boot_measurements.h"
#include "sw/device/silicon_creator/lib/base/sec_mmio.h"
#include "sw/device/silicon_creator/lib/base/util.h"
#include "sw/device/silicon_creator/lib/boot_data.h"
#include "sw/device/silicon_creator/lib/boot_log.h"
#include "sw/device/silicon_creator/lib/cfi.h"
#include "sw/device/silicon_creator/lib/drivers/alert.h"
#include "sw/device/silicon_creator/lib/drivers/hmac.h"
#include "sw/device/silicon_creator/lib/drivers/ibex.h"
#include "sw/device/silicon_creator/lib/drivers/lifecycle.h"
#include "sw/device/silicon_creator/lib/drivers/otp.h"
#include "sw/device/silicon_creator/lib/drivers/retention_sram.h"
#include "sw/device/silicon_creator/lib/drivers/rnd.h"
#include "sw/device/silicon_creator/lib/drivers/rstmgr.h"
#include "sw/device/silicon_creator/lib/error.h"
#include "sw/device/silicon_creator/lib/manifest.h"
#include "sw/device/silicon_creator/lib/nvm_ctrl.h"
#include "sw/device/silicon_creator/lib/otbn_boot_services.h"
#include "sw/device/silicon_creator/lib/shutdown.h"
#include "sw/device/silicon_creator/lib/sigverify/sigverify.h"
#include "sw/device/silicon_creator/lib/stack_utilization.h"
#include "sw/device/silicon_creator/rom/lib/boot_policy.h"
#include "sw/device/silicon_creator/rom/lib/rom_attestation.h"
#include "sw/device/silicon_creator/rom/lib/rom_epmp.h"
#include "sw/device/silicon_creator/rom/lib/sigverify_keys_ecdsa_p256.h"
#include "sw/device/silicon_creator/rom/lib/sigverify_keys_spx.h"
#include "sw/device/silicon_creator/rom/lib/sigverify_otp_keys.h"

#include "hw/top/otp_ctrl_regs.h"  // Generated.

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
static rom_error_t rom_verify(rom_ctx_t *ctx, const manifest_t *manifest,
                              uint32_t *nvm_exec) {
  HARDENED_RETURN_IF_ERROR(
      boot_policy_manifest_check(manifest, &ctx->boot_data));

  // Check security version and manifest constraints.
  //
  // The poisoning work (`anti_rollback`) invalidates signatures if the
  // security version of the manifest is smaller than the minimum required
  // security version.
  const uint32_t extra_word = UINT32_MAX;
  const uint32_t *anti_rollback = NULL;
  size_t anti_rollback_len = 0;
  if (launder32(manifest->security_version) <
      ctx->boot_data.min_security_version_rom_ext) {
    anti_rollback = &extra_word;
    anti_rollback_len = sizeof(extra_word);
  }
  *nvm_exec = 0;

  // Load OTBN boot services app.
  //
  // This will be reused by later boot stages.
  HARDENED_RETURN_IF_ERROR(otbn_boot_app_load());
  CFI_FUNC_COUNTER_INCREMENT(ctx->rom_counters, kCfiRomVerify, 1);

  // Load secure boot keys from OTP into RAM.
  HARDENED_RETURN_IF_ERROR(sigverify_otp_keys_init(&ctx->sigverify_ctx));
  // ECDSA key.
  const ecdsa_p256_public_key_t *ecdsa_key = NULL;
  HARDENED_RETURN_IF_ERROR(sigverify_ecdsa_p256_key_get(
      &ctx->sigverify_ctx,
      sigverify_ecdsa_p256_key_id_get(&manifest->ecdsa_public_key),
      ctx->lc_state, &ecdsa_key));
  // SPX+ key.
  const sigverify_spx_key_t *spx_key = NULL;
  sigverify_spx_config_id_t spx_config = 0;
  const sigverify_spx_signature_t *spx_signature = NULL;
  uint32_t sigverify_spx_en = sigverify_spx_verify_enabled(ctx->lc_state);
  if (launder32(sigverify_spx_en) != kSigverifySpxDisabledOtp) {
    const manifest_ext_spx_key_t *ext_spx_key;
    HARDENED_RETURN_IF_ERROR(manifest_ext_get_spx_key(manifest, &ext_spx_key));
    HARDENED_RETURN_IF_ERROR(sigverify_spx_key_get(
        &ctx->sigverify_ctx, sigverify_spx_key_id_get(&ext_spx_key->key),
        ctx->lc_state, &spx_key, &spx_config));
    const manifest_ext_spx_signature_t *ext_spx_signature;
    HARDENED_RETURN_IF_ERROR(
        manifest_ext_get_spx_signature(manifest, &ext_spx_signature));
    spx_signature = &ext_spx_signature->signature;
  } else {
    HARDENED_CHECK_EQ(sigverify_spx_en, kSigverifySpxDisabledOtp);
  }

  // Measure ROM_EXT and portions of manifest via SHA256 digest.
  // Initialize ROM_EXT measurement in .static_critical with garbage.
  memset(boot_measurements.rom_ext.data, (int)rnd_uint32(),
         sizeof(boot_measurements.rom_ext.data));
  // Add anti-rollback poisoning word to measurement.
  hmac_sha256_init();
  hmac_sha256_update(anti_rollback, anti_rollback_len);
  HARDENED_CHECK_GE(manifest->security_version,
                    ctx->boot_data.min_security_version_rom_ext);
  // Add manifest usage constraints to the measurement.
  manifest_usage_constraints_t usage_constraints_from_hw;
  sigverify_usage_constraints_get(manifest->usage_constraints.selector_bits,
                                  &usage_constraints_from_hw);
  hmac_sha256_update(&usage_constraints_from_hw,
                     sizeof(usage_constraints_from_hw));
  // Add remaining part of manifest / ROM_EXT image to the measurement.
  manifest_digest_region_t digest_region = manifest_digest_region_get(manifest);
  // Add remaining part of manifest / ROM_EXT image to the measurement.
  hmac_sha256_update(digest_region.start, digest_region.length);
  hmac_sha256_process();
  // The ECDSA verify function expects the digest in reverse order, which
  // is what hmac_sha256_final produces.
  hmac_digest_t rev_digest;
  hmac_sha256_final(&rev_digest);
  // The SPHINCS+ verify function expects the digest in the natural order,
  // so we copy and reverse the bytes.
  hmac_digest_t fwd_digest = rev_digest;
  util_reverse_bytes(&fwd_digest, sizeof(fwd_digest));
  // Copy the ROM_EXT measurement to the .static_critical section.
  static_assert(sizeof(boot_measurements.rom_ext) == sizeof(rev_digest),
                "Unexpected ROM_EXT digest size.");
  memcpy(&boot_measurements.rom_ext, &rev_digest,
         sizeof(boot_measurements.rom_ext));

  CFI_FUNC_COUNTER_INCREMENT(ctx->rom_counters, kCfiRomVerify, 2);

  /**
   * Verify the ECDSA/SPX+ signatures of ROM_EXT.
   *
   * We swap the order of signature verifications randomly.
   */
  *nvm_exec = 0;
  if (rnd_uint32() < 0x80000000) {
    HARDENED_RETURN_IF_ERROR(sigverify_ecdsa_p256_verify(
        &manifest->ecdsa_signature, ecdsa_key, &rev_digest, nvm_exec));

    return sigverify_spx_verify(
        spx_signature, spx_key, spx_config, ctx->lc_state,
        &usage_constraints_from_hw, sizeof(usage_constraints_from_hw),
        anti_rollback, anti_rollback_len, digest_region.start,
        digest_region.length, &fwd_digest, nvm_exec);
  } else {
    HARDENED_RETURN_IF_ERROR(sigverify_spx_verify(
        spx_signature, spx_key, spx_config, ctx->lc_state,
        &usage_constraints_from_hw, sizeof(usage_constraints_from_hw),
        anti_rollback, anti_rollback_len, digest_region.start,
        digest_region.length, &fwd_digest, nvm_exec));

    return sigverify_ecdsa_p256_verify(&manifest->ecdsa_signature, ecdsa_key,
                                       &rev_digest, nvm_exec);
  }
}

/* These symbols are defined in
 * `opentitan/sw/device/silicon_creator/rom/lib/rom.ld`, and describes the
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
 * result in shutdown, so the only way this function returns is on success.
 * On return, advances the global `sec_mmio_ctx.check_count`
 * (sw/device/silicon_creator/lib/base/sec_mmio.c) by exactly 1 (one internal
 * `sec_mmio_check_counters()` call, with no paired `sec_mmio_check_values()`).
 */
static void rom_pre_boot_check(rom_ctx_t *ctx) {
  CFI_FUNC_COUNTER_INCREMENT(ctx->rom_counters, kCfiRomPreBootCheck, 1);

  // Check the alert_handler and entropy_src configuration.
  SHUTDOWN_IF_ERROR(alert_config_check(ctx->lc_state));
  SHUTDOWN_IF_ERROR(rnd_health_config_check(ctx->lc_state, kHardenedBoolTrue));
  CFI_FUNC_COUNTER_INCREMENT(ctx->rom_counters, kCfiRomPreBootCheck, 2);

  // Check cached life cycle state against the value reported by hardware.
  lifecycle_state_t lc_state_check = lifecycle_state_get();
  if (launder32(lc_state_check) != ctx->lc_state) {
    HARDENED_TRAP();
  }
  HARDENED_CHECK_EQ(lc_state_check, ctx->lc_state);
  CFI_FUNC_COUNTER_INCREMENT(ctx->rom_counters, kCfiRomPreBootCheck, 3);

  // Check cached boot data.
  rom_error_t boot_data_ok = boot_data_check(&ctx->boot_data);
  if (launder32(boot_data_ok) != kErrorOk) {
    HARDENED_TRAP();
  }
  HARDENED_CHECK_EQ(boot_data_ok, kErrorOk);
  CFI_FUNC_COUNTER_INCREMENT(ctx->rom_counters, kCfiRomPreBootCheck, 4);

  // Check the ePMP state
  SHUTDOWN_IF_ERROR(epmp_state_check());
  CFI_FUNC_COUNTER_INCREMENT(ctx->rom_counters, kCfiRomPreBootCheck, 5);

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
  CFI_FUNC_COUNTER_INCREMENT(ctx->rom_counters, kCfiRomPreBootCheck, 6);

  sec_mmio_check_counters(/*expected_check_count=*/6);
  CFI_FUNC_COUNTER_INCREMENT(ctx->rom_counters, kCfiRomPreBootCheck, 7);
}

/**
 * Boots a ROM_EXT.
 *
 * Note: This function should not return under normal conditions. Any returns
 * from this function must result in shutdown, so it has no postcondition on
 * `sec_mmio_ctx.check_count` (sw/device/silicon_creator/lib/base/sec_mmio.c)
 * at return -- the exact value reached depends on where on the error path a
 * failure occurred. On the path to a successful boot, before the final,
 * non-returning jump into the ROM_EXT, it advances `check_count` by 7: 4 from
 * `rom_attestation_init()`, 1 from `rom_pre_boot_check()`, and 2 from its own
 * internal `sec_mmio_check_values()` + `sec_mmio_check_counters()` pair.
 *
 * @param boot_slot Slot holding the ROM_EXT to boot.
 * @param nvm_exec Value to write to the NVM EXEC register.
 * @return rom_error_t Result of the operation.
 */
OT_WARN_UNUSED_RESULT
static rom_error_t rom_boot(rom_ctx_t *ctx, boot_slot_t boot_slot,
                            uintptr_t imm_section_entry_point,
                            uint32_t nvm_exec) {
  CFI_FUNC_COUNTER_INCREMENT(ctx->rom_counters, kCfiRomBoot, 1);

  // The ROM_EXT manifest is located at the beginning of the ROM_EXT image.
  const manifest_t *manifest =
      (const manifest_t *)boot_policy_get_image(boot_slot);
  HARDENED_CHECK_NE(manifest, NULL);

  boot_log_t *boot_log = &retention_sram_get()->creator.boot_log;
  boot_log->rom_ext_slot = boot_slot;
  boot_log_digest_update(boot_log);

  HARDENED_RETURN_IF_ERROR(rom_attestation_init(ctx, manifest));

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

  CFI_FUNC_COUNTER_PREPCALL(ctx->rom_counters, kCfiRomBoot, 2,
                            kCfiRomPreBootCheck);
  rom_pre_boot_check(ctx);
  CFI_FUNC_COUNTER_INCREMENT(ctx->rom_counters, kCfiRomBoot, 4);
  CFI_FUNC_COUNTER_CHECK(ctx->rom_counters, kCfiRomPreBootCheck, 8);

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
  boot_policy_t policy;
  HARDENED_RETURN_IF_ERROR(boot_policy_choose_slot(&policy));
  boot_slot_t boot_slot_check = kBootSlotUnspecified;
  switch (launder32(ctx->rom_counters[kCfiRomTryBoot])) {
    case kCfiRomTryBootManifest0Val:
      HARDENED_CHECK_EQ(ctx->rom_counters[kCfiRomTryBoot],
                        kCfiRomTryBootManifest0Val);
      boot_slot_check = boot_policy_get_first_choice(policy);
      break;
    case kCfiRomTryBootManifest1Val:
      HARDENED_CHECK_EQ(ctx->rom_counters[kCfiRomTryBoot],
                        kCfiRomTryBootManifest1Val);
      boot_slot_check = boot_policy_get_second_choice(policy);
      break;
    default:
      HARDENED_TRAP();
  }

  HARDENED_CHECK_EQ(boot_slot, boot_slot_check);
  const manifest_t *manifest_check = boot_policy_get_image(boot_slot_check);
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
  CFI_FUNC_COUNTER_INCREMENT(ctx->rom_counters, kCfiRomBoot, 5);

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
    rom_ctx_t *ctx, rom_error_t verify_result, const manifest_t *manifest,
    uintptr_t *imm_section_entry_point) {
  CFI_FUNC_COUNTER_INCREMENT(ctx->rom_counters, kCfiRomVerifyImm, 1);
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
    CFI_FUNC_COUNTER_INCREMENT(ctx->rom_counters, kCfiRomVerifyImm, 2);
  } else {
    HARDENED_CHECK_NE(rom_ext_immutable_section_enabled, kHardenedBoolTrue);
    CFI_FUNC_COUNTER_INCREMENT(ctx->rom_counters, kCfiRomVerifyImm, 2);
  }
  CFI_FUNC_COUNTER_INCREMENT(ctx->rom_counters, kCfiRomVerifyImm, 3);
  return verify_result;
}

/**
 * Attempts to boot ROM_EXTs in the order given by the boot policy module.
 *
 * @param ctx The ROM context.
 * @return Result of the last attempt.
 */
OT_WARN_UNUSED_RESULT
rom_error_t rom_try_boot(rom_ctx_t *ctx) {
  CFI_FUNC_COUNTER_INCREMENT(ctx->rom_counters, kCfiRomTryBoot, 1);

  // Read boot data from flash
  HARDENED_RETURN_IF_ERROR(boot_data_read(ctx->lc_state, &ctx->boot_data));

  boot_policy_t policy;
  HARDENED_RETURN_IF_ERROR(boot_policy_choose_slot(&policy));
  uint32_t nvm_exec = 0;
  uintptr_t imm_section_entry_point = kHardenedBoolFalse;

  const boot_slot_t slot1 = boot_policy_get_first_choice(policy);
  const void *image1 = boot_policy_load_image(slot1);
  // The ROM_EXT manifest is located at the beginning of the ROM_EXT image.
  const manifest_t *manifest1 = (const manifest_t *)image1;
  HARDENED_CHECK_NE(manifest1, NULL);

  CFI_FUNC_COUNTER_PREPCALL(ctx->rom_counters, kCfiRomTryBoot, 2,
                            kCfiRomVerify);
  rom_error_t verify1 = rom_verify(ctx, manifest1, &nvm_exec);
  CFI_FUNC_COUNTER_PREPCALL(ctx->rom_counters, kCfiRomTryBoot, 4,
                            kCfiRomVerifyImm);
  verify1 = rom_verify_immutable_section(ctx, verify1, manifest1,
                                         &imm_section_entry_point);
  CFI_FUNC_COUNTER_INCREMENT(ctx->rom_counters, kCfiRomTryBoot, 6);

  if (launder32(verify1) == kErrorOk) {
    HARDENED_CHECK_EQ(verify1, kErrorOk);
    CFI_FUNC_COUNTER_CHECK(ctx->rom_counters, kCfiRomVerify, 3);
    CFI_FUNC_COUNTER_CHECK(ctx->rom_counters, kCfiRomVerifyImm, 4);
    CFI_FUNC_COUNTER_INIT(ctx->rom_counters, kCfiRomTryBoot);
    CFI_FUNC_COUNTER_PREPCALL(ctx->rom_counters, kCfiRomTryBoot, 1,
                              kCfiRomBoot);
    HARDENED_RETURN_IF_ERROR(
        rom_boot(ctx, slot1, imm_section_entry_point, nvm_exec));
    return kErrorRomBootFailed;
  }

  boot_policy_unload_image(slot1);
  const boot_slot_t slot2 = boot_policy_get_second_choice(policy);
  const void *image2 = boot_policy_load_image(slot2);
  const manifest_t *manifest2 = (const manifest_t *)image2;
  HARDENED_CHECK_NE(manifest2, NULL);

  CFI_FUNC_COUNTER_PREPCALL(ctx->rom_counters, kCfiRomTryBoot, 7,
                            kCfiRomVerify);
  rom_error_t verify2 = rom_verify(ctx, manifest2, &nvm_exec);
  CFI_FUNC_COUNTER_PREPCALL(ctx->rom_counters, kCfiRomTryBoot, 9,
                            kCfiRomVerifyImm);
  verify2 = rom_verify_immutable_section(ctx, verify2, manifest2,
                                         &imm_section_entry_point);
  if (launder32(verify2) != kErrorOk) {
    HARDENED_CHECK_NE(verify2, kErrorOk);
    // A bad identifier means the second slot holds no recognizable ROM_EXT,
    // which is not a useful diagnostic; report why the first slot failed
    // instead.
    if (launder32(verify2) == kErrorBootPolicyBadIdentifier) {
      HARDENED_CHECK_EQ(verify2, kErrorBootPolicyBadIdentifier);
      return verify1;
    }
    return verify2;
  }
  HARDENED_CHECK_EQ(verify2, kErrorOk);

  CFI_FUNC_COUNTER_INCREMENT(ctx->rom_counters, kCfiRomTryBoot, 11);
  CFI_FUNC_COUNTER_CHECK(ctx->rom_counters, kCfiRomVerify, 3);
  CFI_FUNC_COUNTER_CHECK(ctx->rom_counters, kCfiRomVerifyImm, 4);
  CFI_FUNC_COUNTER_PREPCALL(ctx->rom_counters, kCfiRomTryBoot, 12, kCfiRomBoot);
  HARDENED_RETURN_IF_ERROR(
      rom_boot(ctx, slot2, imm_section_entry_point, nvm_exec));
  return kErrorRomBootFailed;
}
