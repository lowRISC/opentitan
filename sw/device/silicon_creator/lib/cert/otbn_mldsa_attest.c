// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/silicon_creator/lib/cert/otbn_mldsa_attest.h"

#include <stdalign.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#include "hw/top/dt/otbn.h"
#include "sw/device/lib/base/abs_mmio.h"
#include "sw/device/lib/base/hardened.h"
#include "sw/device/lib/base/hardened_memory.h"
#include "sw/device/lib/base/macros.h"
#include "sw/device/silicon_creator/lib/attestation.h"
#include "sw/device/silicon_creator/lib/attestation_seed.h"
#include "sw/device/silicon_creator/lib/base/sec_mmio.h"
#include "sw/device/silicon_creator/lib/drivers/hmac.h"
#include "sw/device/silicon_creator/lib/drivers/keymgr_dpe.h"
#include "sw/device/silicon_creator/lib/drivers/kmac.h"
#include "sw/device/silicon_creator/lib/drivers/otbn.h"
#include "sw/device/silicon_creator/lib/drivers/watchdog.h"
#include "sw/device/silicon_creator/lib/sigverify/mldsa_mu.h"
#include "sw/device/silicon_creator/lib/sigverify/mldsa_verify_otbn_app.h"

#include "hw/top/keymgr_dpe_regs.h"  // Generated.
#include "hw/top/otbn_regs.h"        // Generated.

enum {
  /** Maximum supported index in `AttestationKeySeeds` for DICE (`0..2`). */
  kMldsa87AttestationSeedIdxMax = 2,
  /** Number of 32-bit words in ML-DSA-87 keygen seed `xi` (32 bytes). */
  kMldsa87KeygenSeedWords = 8,
  /** Number of 32-bit words in `mldsa87_sig_z` (4,480 bytes). */
  kMldsa87SigZWords = 4480 / sizeof(uint32_t),
  /** Number of 32-bit words in word-aligned `mldsa87_sig_h` (84 bytes). */
  kMldsa87SigHWords =
      kSigverifyMldsa87SigWords - kMldsa87CTildeWords - kMldsa87SigZWords,
  /** Poison byte written to signature DMEM slots before `SIGN_ABRIDGED`. */
  kMldsa87SigDmemPoisonByte = 0xa5,
  /** Distinct Ibex pre-poison bytes for `sig_out` and `sig_cmp_scratch`. */
  kMldsa87SigOutPoisonByte = 0x5a,
  kMldsa87SigCmpPoisonByte = 0x3c,
};

static_assert((size_t)kMldsa87KeygenSeedWords <= (size_t)kAttestationSeedWords,
              "Attestation seed buffer smaller than ML-DSA-87 xi");
static_assert(kMldsa87SigHWords == 21, "Unexpected ML-DSA-87 hint word count");
static_assert(kMldsa87CTildeWords + kMldsa87SigZWords + kMldsa87SigHWords ==
                  kSigverifyMldsa87SigWords,
              "ML-DSA-87 signature component words must sum to 1157");
static_assert(kCertKeyIdSizeInBytes <= sizeof(hmac_sha384_digest_t),
              "cert_key_id_t must fit inside SHA-384 digest");

/**
 * Resolves the `run_mldsa87` descriptor and verifies it advertises sideload
 * keygen support (`kMldsa87OtbnFlagKeygenSideload`, descriptor check #6).
 */
OT_WARN_UNUSED_RESULT
static rom_error_t resolve_sideload_desc(const mldsa87_otbn_desc_t **desc) {
  HARDENED_RETURN_IF_ERROR(mldsa_otbn_app_resolve(desc));
  if (*desc == NULL ||
      launder32((*desc)->flags & kMldsa87OtbnFlagKeygenSideload) == 0) {
    *desc = NULL;
    return kErrorSigverifyBadMldsaOtbnDesc;
  }
  HARDENED_CHECK_NE((*desc)->flags & kMldsa87OtbnFlagKeygenSideload, 0);
  return kErrorOk;
}

/**
 * Starts OTBN execution, records the `sec_mmio` write count increment, and
 * waits for completion.
 */
OT_WARN_UNUSED_RESULT
static rom_error_t execute_otbn(void) {
  HARDENED_RETURN_IF_ERROR(sc_otbn_execute_start());
  SEC_MMIO_WRITE_INCREMENT(kScOtbnSecMmioExecute);
  return sc_otbn_execute_finish();
}

/**
 * Wipes OTBN DMEM if OTBN is not locked.
 *
 * Checking `sc_otbn_busy_wait_for_done()` first avoids deadlocking on
 * `INTR_STATE.DONE` when OTBN has transitioned to `kScOtbnStatusLocked` under
 * `SOFTWARE_ERRS_FATAL = 1`.
 */
OT_WARN_UNUSED_RESULT
static rom_error_t cleanup_otbn_dmem(void) {
  HARDENED_RETURN_IF_ERROR(sc_otbn_busy_wait_for_done());
  return sc_otbn_dmem_sec_wipe();
}

/**
 * Loads `run_mldsa87`, sideloads the `keymgr_dpe` key for `(dpe_slot, div)`,
 * feeds `additional_seed` from `AttestationKeySeeds[seed_idx]`, and executes
 * `MLDSA87_MODE_KEYGEN_SIDELOAD`, leaving the derived keypair in OTBN DMEM.
 *
 * Always shreds the Ibex seed buffer before returning. Caller is responsible
 * for clearing the OTBN sideload key and wiping OTBN DMEM.
 */
OT_WARN_UNUSED_RESULT
static rom_error_t run_keygen_sideload(
    const mldsa87_otbn_desc_t *desc, uint32_t dpe_slot,
    const sc_keymgr_dpe_diversification_t *div, uint32_t seed_idx) {
  if (launder32(dpe_slot) >= KEYMGR_DPE_PARAM_NUM_MAX_HW_SLOT) {
    return kErrorDiceKeymgrSlotInvalid;
  }
  HARDENED_CHECK_LT(dpe_slot, KEYMGR_DPE_PARAM_NUM_MAX_HW_SLOT);
  if (launder32(seed_idx) > kMldsa87AttestationSeedIdxMax) {
    return kErrorSigverifyBadMldsaKey;
  }
  HARDENED_CHECK_LE(seed_idx, kMldsa87AttestationSeedIdxMax);
  // Fail closed when keymgr_dpe routes KDF traffic to OTBN (run_mldsa87 does
  // not service otbn_keymgr_if and would block waiting for OP_STATUS != WIP).
  HARDENED_RETURN_IF_ERROR(
      sc_keymgr_dpe_kdf_engine_check(kScKeymgrDPEKdfEngineKmac));

  uint32_t seed_words[kAttestationSeedWords] = {0};
  rom_error_t err = otbn_boot_attestation_keygen_seed(seed_idx, seed_words);
  if (launder32(err) != kErrorOk) {
    goto cleanup_seed;
  }
  HARDENED_CHECK_EQ(err, kErrorOk);

  err = sc_otbn_load_app(desc->app);
  if (launder32(err) != kErrorOk) {
    goto cleanup_seed;
  }
  HARDENED_CHECK_EQ(err, kErrorOk);

  uint32_t mode = kMldsa87ModeKeygenSideload;
  err = sc_otbn_dmem_write_public(1, &mode, desc->sym_mode);
  if (launder32(err) != kErrorOk) {
    goto cleanup_seed;
  }
  HARDENED_CHECK_EQ(err, kErrorOk);

  err = sc_otbn_dmem_write(kMldsa87KeygenSeedWords, seed_words,
                           desc->sym_keygen_xi_share0);

cleanup_seed:
  // Shred Ibex copy of the additional seed and clear its CRC-32 residue from
  // OTBN_LOAD_CHECKSUM (writable in both idle and StatusLocked states).
  hardened_memshred(seed_words, ARRAYSIZE(seed_words));
  abs_mmio_write32(
      dt_otbn_primary_reg_block(kDtOtbn) + OTBN_LOAD_CHECKSUM_REG_OFFSET, 0);

  if (launder32(err) != kErrorOk) {
    return err;
  }
  HARDENED_CHECK_EQ(err, kErrorOk);

  sc_keymgr_dpe_diversification_t local_div = *div;
  local_div.sel_src_slot = dpe_slot;

  watchdog_pet();
  HARDENED_RETURN_IF_ERROR(sc_keymgr_dpe_generate_key_otbn(local_div));
  return execute_otbn();
}

/**
 * Reads the three ML-DSA-87 signature components (`c_tilde`, `z`, `h`) from
 * OTBN DMEM into `sig` and verifies the trailing zero-padding byte (offset
 * 4627) produced by `compress_hint` is strictly 0x00.
 */
OT_WARN_UNUSED_RESULT
static rom_error_t read_signature_from_dmem(
    const mldsa87_otbn_desc_t *desc, sigverify_mldsa87_signature_t *sig) {
  HARDENED_RETURN_IF_ERROR(
      sc_otbn_dmem_read(kMldsa87CTildeWords, desc->sym_sig_c_tilde, sig->data));
  HARDENED_RETURN_IF_ERROR(sc_otbn_dmem_read(kMldsa87SigZWords, desc->sym_sig_z,
                                             sig->data + kMldsa87CTildeWords));
  HARDENED_RETURN_IF_ERROR(
      sc_otbn_dmem_read(kMldsa87SigHWords, desc->sym_sig_h,
                        sig->data + kMldsa87CTildeWords + kMldsa87SigZWords));
  uint8_t pad = ((const uint8_t *)sig->data)[kSigverifyMldsa87SigBytes];
  if (launder32(pad) != 0) {
    return kErrorDiceMldsaSignMismatch;
  }
  HARDENED_CHECK_EQ(pad, 0);
  return kErrorOk;
}

/**
 * Poisons all 1,157 words of the ML-DSA-87 signature DMEM buffers prior to
 * executing `MLDSA87_MODE_SIGN_ABRIDGED` so stale words from `SIGN_RND` cannot
 * mask a skipped store or faulted replay. Reuses `scratch` to avoid adding a
 * dedicated DMEM fill helper or allocating a 4.6 KiB stack buffer, then
 * restores `scratch`'s distinct Ibex pre-poison byte.
 */
OT_WARN_UNUSED_RESULT
static rom_error_t poison_signature_dmem(
    const mldsa87_otbn_desc_t *desc, sigverify_mldsa87_signature_t *scratch) {
  static_assert(kMldsa87CTildeWords <= kSigverifyMldsa87SigWords &&
                    kMldsa87SigZWords <= kSigverifyMldsa87SigWords &&
                    kMldsa87SigHWords <= kSigverifyMldsa87SigWords,
                "Scratch buffer must cover every signature field.");
  memset(scratch->data, kMldsa87SigDmemPoisonByte, sizeof(scratch->data));
  rom_error_t err = sc_otbn_dmem_write_public(
      kMldsa87CTildeWords, scratch->data, desc->sym_sig_c_tilde);
  if (launder32(err) == kErrorOk) {
    HARDENED_CHECK_EQ(err, kErrorOk);
    err = sc_otbn_dmem_write_public(kMldsa87SigZWords, scratch->data,
                                    desc->sym_sig_z);
  }
  if (launder32(err) == kErrorOk) {
    HARDENED_CHECK_EQ(err, kErrorOk);
    err = sc_otbn_dmem_write_public(kMldsa87SigHWords, scratch->data,
                                    desc->sym_sig_h);
  }
  memset(scratch->data, kMldsa87SigCmpPoisonByte, sizeof(scratch->data));
  return err;
}

rom_error_t otbn_mldsa_attest_keygen(uint32_t dpe_slot,
                                     const sc_keymgr_dpe_diversification_t *div,
                                     uint32_t seed_idx,
                                     sigverify_mldsa87_key_t *pk,
                                     uint32_t tr[kMldsa87TrWords]) {
  if (div == NULL || pk == NULL) {
    return kErrorSigverifyBadMldsaKey;
  }
  if (launder32(dpe_slot) >= KEYMGR_DPE_PARAM_NUM_MAX_HW_SLOT) {
    return kErrorDiceKeymgrSlotInvalid;
  }
  HARDENED_CHECK_LT(dpe_slot, KEYMGR_DPE_PARAM_NUM_MAX_HW_SLOT);

  const mldsa87_otbn_desc_t *desc = NULL;
  HARDENED_RETURN_IF_ERROR(resolve_sideload_desc(&desc));

  rom_error_t err = run_keygen_sideload(desc, dpe_slot, div, seed_idx);
  if (launder32(err) != kErrorOk) {
    goto cleanup;
  }
  HARDENED_CHECK_EQ(err, kErrorOk);

  err = sc_otbn_dmem_read(kSigverifyMldsa87PkWords, desc->sym_pk_rho, pk->data);
  if (launder32(err) != kErrorOk) {
    goto cleanup;
  }
  HARDENED_CHECK_EQ(err, kErrorOk);

  if (tr != NULL) {
    err = sc_otbn_dmem_read(kMldsa87TrWords, desc->sym_sk_tr, tr);
    if (launder32(err) != kErrorOk) {
      goto cleanup;
    }
    HARDENED_CHECK_EQ(err, kErrorOk);
  }

cleanup:
  {
    rom_error_t clear_err = sc_keymgr_dpe_clear_sideload_key_otbn();
    rom_error_t wipe_err = cleanup_otbn_dmem();
    if (launder32(err) != kErrorOk) {
      return err;
    }
    if (launder32(clear_err) != kErrorOk) {
      return clear_err;
    }
    if (launder32(wipe_err) != kErrorOk) {
      return wipe_err;
    }
    HARDENED_CHECK_EQ(err, kErrorOk);
    HARDENED_CHECK_EQ(clear_err, kErrorOk);
    HARDENED_CHECK_EQ(wipe_err, kErrorOk);
    return kErrorOk;
  }
}

rom_error_t otbn_mldsa_attest_sign(
    uint32_t parent_slot, const sc_keymgr_dpe_diversification_t *parent_div,
    uint32_t parent_seed_idx, otbn_mldsa_tbs_builder_t build_tbs_cb,
    void *tbs_ctx, uint8_t *tbs_buf, size_t tbs_buf_cap,
    sigverify_mldsa87_key_t *parent_pk_scratch,
    sigverify_mldsa87_signature_t *sig_out,
    sigverify_mldsa87_signature_t *sig_cmp_scratch) {
  if (parent_div == NULL || build_tbs_cb == NULL || tbs_buf == NULL ||
      tbs_buf_cap == 0 || parent_pk_scratch == NULL || sig_out == NULL ||
      sig_cmp_scratch == NULL) {
    return kErrorSigverifyBadMldsaSignature;
  }
  if (launder32(parent_slot) >= KEYMGR_DPE_PARAM_NUM_MAX_HW_SLOT) {
    return kErrorDiceKeymgrSlotInvalid;
  }
  HARDENED_CHECK_LT(parent_slot, KEYMGR_DPE_PARAM_NUM_MAX_HW_SLOT);

  // `sig_out` and `sig_cmp_scratch` must not overlap so the DFA comparison
  // cannot trivially match a buffer against itself. (`parent_pk_scratch` and
  // `sig_cmp_scratch` may alias because their lifetimes are disjoint.)
  uintptr_t sig_out_addr = (uintptr_t)sig_out;
  uintptr_t sig_cmp_addr = (uintptr_t)sig_cmp_scratch;
  uintptr_t sig_dist = (sig_out_addr >= sig_cmp_addr)
                           ? (sig_out_addr - sig_cmp_addr)
                           : (sig_cmp_addr - sig_out_addr);
  if (launder32(sig_dist < sizeof(*sig_out)) != 0) {
    return kErrorSigverifyBadMldsaSignature;
  }
  HARDENED_CHECK_GE(sig_dist, sizeof(*sig_out));

  const mldsa87_otbn_desc_t *desc = NULL;
  HARDENED_RETURN_IF_ERROR(resolve_sideload_desc(&desc));

  // DFA completion sentinels: initialized to failure before Step 1 and checked
  // in `cleanup:` so a control-flow fault jumping over Step 6 cannot return
  // `kErrorOk` with an unverified Pass-1 signature.
  hardened_bool_t dfa_eq = kHardenedBoolFalse;
  uint32_t dfa_insn_cnt = 0;
  uint32_t sign_passes = 0;

  // Step 1: Derive Parent.{sk, pk, tr} in OTBN DMEM via sideload keygen.
  rom_error_t err =
      run_keygen_sideload(desc, parent_slot, parent_div, parent_seed_idx);

  // Immediately clear the sideload port once keygen finishes (and
  // unconditionally again during cleanup below).
  rom_error_t clear_err = sc_keymgr_dpe_clear_sideload_key_otbn();
  if (launder32(err) != kErrorOk) {
    goto cleanup;
  }
  HARDENED_CHECK_EQ(err, kErrorOk);
  if (launder32(clear_err) != kErrorOk) {
    err = clear_err;
    goto cleanup;
  }
  HARDENED_CHECK_EQ(clear_err, kErrorOk);

  // Step 2: Read Parent.pk and Parent.sk_tr; derive 20 B big-endian Key ID.
  uint32_t tr[kMldsa87TrWords] = {0};
  err = sc_otbn_dmem_read(kSigverifyMldsa87PkWords, desc->sym_pk_rho,
                          parent_pk_scratch->data);
  if (launder32(err) != kErrorOk) {
    goto cleanup;
  }
  HARDENED_CHECK_EQ(err, kErrorOk);

  err = sc_otbn_dmem_read(kMldsa87TrWords, desc->sym_sk_tr, tr);
  if (launder32(err) != kErrorOk) {
    goto cleanup;
  }
  HARDENED_CHECK_EQ(err, kErrorOk);

  hmac_sha384_digest_t pk_digest;
  hardened_memshred(pk_digest.digest, ARRAYSIZE(pk_digest.digest));
  hmac_sha384(parent_pk_scratch->data, sizeof(parent_pk_scratch->data),
              &pk_digest);
  alignas(4) cert_key_id_t issuer_key_id;
  memcpy(issuer_key_id, pk_digest.digest, sizeof(issuer_key_id));
  hardened_memshred(pk_digest.digest, ARRAYSIZE(pk_digest.digest));

  // Step 3: Build TBS bytes via caller callback.
  size_t tbs_len = tbs_buf_cap;
  err = build_tbs_cb(&issuer_key_id, tbs_ctx, tbs_buf, &tbs_len);
  hardened_memshred((uint32_t *)issuer_key_id,
                    sizeof(issuer_key_id) / sizeof(uint32_t));
  if (launder32(err) != kErrorOk) {
    goto cleanup;
  }
  HARDENED_CHECK_EQ(err, kErrorOk);
  if (launderw(tbs_len) == 0 || launderw(tbs_len) > tbs_buf_cap) {
    err = kErrorSigverifyBadMldsaSignature;
    goto cleanup;
  }
  HARDENED_CHECK_GT(tbs_len, 0);
  HARDENED_CHECK_LE(tbs_len, tbs_buf_cap);

  // Step 4: Compute Pure External-mu `mu` via KMAC SHAKE256 and load into DMEM.
  // X.509 ML-DSA-87 certificates require the empty context (`{0x00, 0x00}`), so
  // reject any non-empty boot-image context before calling
  // `mldsa87_compute_mu`.
  uint32_t mu[kMldsa87MuWords] = {0};
  if (launder32(kSigverifyMldsa87ImageContextSize) != 0) {
    err = kErrorSigverifyBadMldsaSignature;
    goto cleanup;
  }
  HARDENED_CHECK_EQ(kSigverifyMldsa87ImageContextSize, 0);

  err = mldsa87_compute_mu(tr, NULL, 0, NULL, 0, tbs_buf, tbs_len, mu);
  if (launder32(err) != kErrorOk) {
    goto cleanup;
  }
  HARDENED_CHECK_EQ(err, kErrorOk);

  // Restore KMAC message masking and sideload routing cleared by
  // `mldsa87_compute_mu()` before OTBN executes signing passes.
  err = kmac_keymgr_configure();
  if (launder32(err) != kErrorOk) {
    goto cleanup;
  }
  HARDENED_CHECK_EQ(err, kErrorOk);

  err = sc_otbn_dmem_write_public(kMldsa87MuWords, mu, desc->sym_mu);
  if (launder32(err) != kErrorOk) {
    goto cleanup;
  }
  HARDENED_CHECK_EQ(err, kErrorOk);

  // Pre-poison both Ibex signature buffers with distinct non-zero patterns
  // strictly after Step 3 returns so callers may alias `sig_out` with callback
  // inputs (e.g., `subject_pubkey`) and `sig_cmp_scratch` with
  // `parent_pk_scratch`.
  memset(sig_out->data, kMldsa87SigOutPoisonByte, sizeof(sig_out->data));
  memset(sig_cmp_scratch->data, kMldsa87SigCmpPoisonByte,
         sizeof(sig_cmp_scratch->data));

  // Step 5: Execute primary randomized signing (`MLDSA87_MODE_SIGN_RND`).
  uint32_t mode = kMldsa87ModeSignRnd;
  err = sc_otbn_dmem_write_public(1, &mode, desc->sym_mode);
  if (launder32(err) != kErrorOk) {
    goto cleanup;
  }
  HARDENED_CHECK_EQ(err, kErrorOk);

  watchdog_pet();
  err = execute_otbn();
  if (launder32(err) != kErrorOk) {
    goto cleanup;
  }
  HARDENED_CHECK_EQ(err, kErrorOk);

  err = read_signature_from_dmem(desc, sig_out);
  if (launder32(err) != kErrorOk) {
    goto cleanup;
  }
  HARDENED_CHECK_EQ(err, kErrorOk);
  sign_passes += 1;

  // Step 6: Poison signature DMEM, replay winning iteration via
  // `MLDSA87_MODE_SIGN_ABRIDGED`, verify `INSN_CNT`, and compare both passes.
  err = poison_signature_dmem(desc, sig_cmp_scratch);
  if (launder32(err) != kErrorOk) {
    goto cleanup;
  }
  HARDENED_CHECK_EQ(err, kErrorOk);
  // Clear Step 5's retained instruction count while idle before Step 6 runs.
  abs_mmio_write32(
      dt_otbn_primary_reg_block(kDtOtbn) + OTBN_INSN_CNT_REG_OFFSET, 0);

  mode = kMldsa87ModeSignAbridged;
  err = sc_otbn_dmem_write_public(1, &mode, desc->sym_mode);
  if (launder32(err) != kErrorOk) {
    goto cleanup;
  }
  HARDENED_CHECK_EQ(err, kErrorOk);

  watchdog_pet();
  err = execute_otbn();
  if (launder32(err) != kErrorOk) {
    goto cleanup;
  }
  HARDENED_CHECK_EQ(err, kErrorOk);
  sign_passes += 1;

  dfa_insn_cnt = sc_otbn_instruction_count_get();
  if (launder32(dfa_insn_cnt) < kMldsa87SignAbridgedMinInsnCnt) {
    err = kErrorDiceMldsaSignMismatch;
    goto cleanup;
  }
  HARDENED_CHECK_GE(dfa_insn_cnt, kMldsa87SignAbridgedMinInsnCnt);

  err = read_signature_from_dmem(desc, sig_cmp_scratch);
  if (launder32(err) != kErrorOk) {
    goto cleanup;
  }
  HARDENED_CHECK_EQ(err, kErrorOk);

  dfa_eq = hardened_memeq(sig_out->data, sig_cmp_scratch->data,
                          kSigverifyMldsa87SigWords);
  if (launder32(dfa_eq) != kHardenedBoolTrue) {
    err = kErrorDiceMldsaSignMismatch;
    goto cleanup;
  }
  HARDENED_CHECK_EQ(dfa_eq, kHardenedBoolTrue);

cleanup:
  {
    // Always clear sideload key, wipe OTBN DMEM (when not locked), and shred
    // scratch buffers before returning.
    rom_error_t final_clear_err = sc_keymgr_dpe_clear_sideload_key_otbn();
    rom_error_t wipe_err = cleanup_otbn_dmem();
    hardened_memshred(sig_cmp_scratch->data, kSigverifyMldsa87SigWords);

    if (launder32(err) != kErrorOk) {
      hardened_memshred(sig_out->data, kSigverifyMldsa87SigWords);
      return err;
    }
    if (launder32(dfa_eq) != kHardenedBoolTrue ||
        launder32(dfa_insn_cnt) < kMldsa87SignAbridgedMinInsnCnt ||
        launder32(sign_passes) != 2) {
      hardened_memshred(sig_out->data, kSigverifyMldsa87SigWords);
      return kErrorDiceMldsaSignMismatch;
    }
    if (launder32(final_clear_err) != kErrorOk) {
      hardened_memshred(sig_out->data, kSigverifyMldsa87SigWords);
      return final_clear_err;
    }
    if (launder32(wipe_err) != kErrorOk) {
      hardened_memshred(sig_out->data, kSigverifyMldsa87SigWords);
      return wipe_err;
    }
    HARDENED_CHECK_EQ(err, kErrorOk);
    HARDENED_CHECK_EQ(dfa_eq, kHardenedBoolTrue);
    HARDENED_CHECK_GE(dfa_insn_cnt, kMldsa87SignAbridgedMinInsnCnt);
    HARDENED_CHECK_EQ(sign_passes, 2);
    HARDENED_CHECK_EQ(final_clear_err, kErrorOk);
    HARDENED_CHECK_EQ(wipe_err, kErrorOk);
    return kErrorOk;
  }
}
