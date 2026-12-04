// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/silicon_creator/lib/cert/otbn_mldsa_attest.h"

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#include "sw/device/lib/base/hardened.h"
#include "sw/device/lib/base/hardened_memory.h"
#include "sw/device/lib/base/macros.h"
#include "sw/device/silicon_creator/lib/attestation.h"
#include "sw/device/silicon_creator/lib/attestation_seed.h"
#include "sw/device/silicon_creator/lib/base/sec_mmio.h"
#include "sw/device/silicon_creator/lib/drivers/hmac.h"
#include "sw/device/silicon_creator/lib/drivers/keymgr_dpe.h"
#include "sw/device/silicon_creator/lib/drivers/otbn.h"
#include "sw/device/silicon_creator/lib/drivers/watchdog.h"
#include "sw/device/silicon_creator/lib/sigverify/mldsa_mu.h"
#include "sw/device/silicon_creator/lib/sigverify/mldsa_verify_otbn_app.h"

#include "hw/top/keymgr_dpe_regs.h"  // Generated.

enum {
  /** Number of 32-bit words in ML-DSA-87 keygen seed `xi` (32 bytes). */
  kMldsa87KeygenSeedWords = 8,
  /** Number of 32-bit words in `mldsa87_sig_z` (4,480 bytes). */
  kMldsa87SigZWords = 4480 / sizeof(uint32_t),
  /** Number of 32-bit words in word-aligned `mldsa87_sig_h` (84 bytes). */
  kMldsa87SigHWords = kSigverifyMldsa87SigWords - kMldsa87CTildeWords -
      kMldsa87SigZWords,
  /** Poison pattern written to signature DMEM slots before `SIGN_ABRIDGED`. */
  kMldsa87SigPoisonWord = 0xa5a5a5a5,
};

static_assert((size_t)kMldsa87KeygenSeedWords <= (size_t)kAttestationSeedWords,
              "Attestation seed buffer smaller than ML-DSA-87 xi");
static_assert(kMldsa87SigHWords == 21, "Unexpected ML-DSA-87 hint word count");
static_assert(kMldsa87CTildeWords + kMldsa87SigZWords + kMldsa87SigHWords ==
                  kSigverifyMldsa87SigWords,
              "ML-DSA-87 signature component words must sum to 1157");
static_assert(kCertKeyIdSizeInBytes <= sizeof(hmac_digest_sha384_t),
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

  uint32_t seed_words[kAttestationSeedWords] = {0};
  rom_error_t err = otbn_boot_attestation_keygen_seed(seed_idx, seed_words);
  if (launder32(err) == kErrorOk) {
    HARDENED_CHECK_EQ(err, kErrorOk);
    err = sc_otbn_load_app(desc->app);
  }
  if (launder32(err) == kErrorOk) {
    HARDENED_CHECK_EQ(err, kErrorOk);
    uint32_t mode = kMldsa87ModeKeygenSideload;
    err = sc_otbn_dmem_write_public(1, &mode, desc->sym_mode);
  }
  if (launder32(err) == kErrorOk) {
    HARDENED_CHECK_EQ(err, kErrorOk);
    err = sc_otbn_dmem_write(kMldsa87KeygenSeedWords, seed_words,
                             desc->sym_keygen_xi_share0);
  }

  // Shred Ibex copy of the additional seed immediately after transfer.
  hardened_memshred(seed_words, ARRAYSIZE(seed_words));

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
 * mask a skipped store or faulted replay.
 */
OT_WARN_UNUSED_RESULT
static rom_error_t poison_signature_dmem(const mldsa87_otbn_desc_t *desc) {
  HARDENED_RETURN_IF_ERROR(sc_otbn_dmem_set(
      kMldsa87CTildeWords, kMldsa87SigPoisonWord, desc->sym_sig_c_tilde));
  HARDENED_RETURN_IF_ERROR(sc_otbn_dmem_set(
      kMldsa87SigZWords, kMldsa87SigPoisonWord, desc->sym_sig_z));
  return sc_otbn_dmem_set(kMldsa87SigHWords, kMldsa87SigPoisonWord,
                          desc->sym_sig_h);
}

rom_error_t otbn_mldsa_attest_keygen(uint32_t dpe_slot,
                                     const sc_keymgr_dpe_diversification_t *div,
                                     uint32_t seed_idx,
                                     sigverify_mldsa87_key_t *pk,
                                     uint32_t tr[kMldsa87TrWords]) {
  if (div == NULL || pk == NULL) {
    return kErrorSigverifyBadMldsaKey;
  }

  const mldsa87_otbn_desc_t *desc = NULL;
  HARDENED_RETURN_IF_ERROR(resolve_sideload_desc(&desc));

  rom_error_t err = run_keygen_sideload(desc, dpe_slot, div, seed_idx);
  if (launder32(err) == kErrorOk) {
    HARDENED_CHECK_EQ(err, kErrorOk);
    err =
        sc_otbn_dmem_read(kSigverifyMldsa87PkWords, desc->sym_pk_rho, pk->data);
  }
  if (launder32(err) == kErrorOk && tr != NULL) {
    HARDENED_CHECK_EQ(err, kErrorOk);
    err = sc_otbn_dmem_read(kMldsa87TrWords, desc->sym_sk_tr, tr);
  }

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

  // `sig_out` and `sig_cmp_scratch` must not overlap so the DFA comparison
  // cannot trivially match a buffer against itself. (`parent_pk_scratch` and
  // `sig_cmp_scratch` may alias because their lifetimes are disjoint.)
  uintptr_t sig_out_addr = (uintptr_t)sig_out;
  uintptr_t sig_cmp_addr = (uintptr_t)sig_cmp_scratch;
  uintptr_t sig_dist = (sig_out_addr >= sig_cmp_addr)
                           ? (sig_out_addr - sig_cmp_addr)
                           : (sig_cmp_addr - sig_out_addr);
  if (launder32(sig_dist < sizeof(*sig_out))) {
    return kErrorSigverifyBadMldsaSignature;
  }
  HARDENED_CHECK_GE(sig_dist, sizeof(*sig_out));

  const mldsa87_otbn_desc_t *desc = NULL;
  HARDENED_RETURN_IF_ERROR(resolve_sideload_desc(&desc));

  // Step 1: Derive Parent.{sk, pk, tr} in OTBN DMEM via sideload keygen.
  rom_error_t err =
      run_keygen_sideload(desc, parent_slot, parent_div, parent_seed_idx);

  // Immediately clear the sideload port once keygen finishes (and
  // unconditionally again during cleanup below).
  rom_error_t clear_err = sc_keymgr_dpe_clear_sideload_key_otbn();
  if (launder32(err) == kErrorOk && launder32(clear_err) != kErrorOk) {
    err = clear_err;
  }

  // Step 2: Read Parent.pk and Parent.sk_tr; derive 20 B big-endian Key ID.
  uint32_t tr[kMldsa87TrWords] = {0};
  if (launder32(err) == kErrorOk) {
    HARDENED_CHECK_EQ(err, kErrorOk);
    err = sc_otbn_dmem_read(kSigverifyMldsa87PkWords, desc->sym_pk_rho,
                            parent_pk_scratch->data);
  }
  if (launder32(err) == kErrorOk) {
    HARDENED_CHECK_EQ(err, kErrorOk);
    err = sc_otbn_dmem_read(kMldsa87TrWords, desc->sym_sk_tr, tr);
  }

  size_t tbs_len = tbs_buf_cap;
  if (launder32(err) == kErrorOk) {
    HARDENED_CHECK_EQ(err, kErrorOk);
    hmac_digest_sha384_t pk_digest;
    hmac_sha384(parent_pk_scratch->data, sizeof(parent_pk_scratch->data),
                /*big_endian_digest=*/true, &pk_digest);
    cert_key_id_t issuer_key_id;
    memcpy(issuer_key_id, pk_digest.digest, sizeof(issuer_key_id));

    // Step 3: Build TBS bytes via caller callback.
    err = build_tbs_cb(&issuer_key_id, tbs_ctx, tbs_buf, &tbs_len);
    if (launder32(err) == kErrorOk && (tbs_len == 0 || tbs_len > tbs_buf_cap)) {
      err = kErrorSigverifyBadMldsaSignature;
    }
  }

  // Step 4: Compute Pure External-mu `mu` via KMAC SHAKE256 and load into DMEM.
  uint32_t mu[kMldsa87MuWords] = {0};
  if (launder32(err) == kErrorOk) {
    HARDENED_CHECK_EQ(err, kErrorOk);
    err = mldsa_mu_init(tr);
  }
  if (launder32(err) == kErrorOk) {
    HARDENED_CHECK_EQ(err, kErrorOk);
    err = mldsa_mu_update(tbs_buf, tbs_len);
  }
  if (launder32(err) == kErrorOk) {
    HARDENED_CHECK_EQ(err, kErrorOk);
    err = mldsa_mu_final(mu);
  }
  if (launder32(err) == kErrorOk) {
    HARDENED_CHECK_EQ(err, kErrorOk);
    err = sc_otbn_dmem_write_public(kMldsa87MuWords, mu, desc->sym_mu);
  }

  // Step 5: Execute primary randomized signing (`MLDSA87_MODE_SIGN_RND`).
  if (launder32(err) == kErrorOk) {
    HARDENED_CHECK_EQ(err, kErrorOk);
    uint32_t mode = kMldsa87ModeSignRnd;
    err = sc_otbn_dmem_write_public(1, &mode, desc->sym_mode);
  }
  if (launder32(err) == kErrorOk) {
    HARDENED_CHECK_EQ(err, kErrorOk);
    watchdog_pet();
    err = execute_otbn();
  }
  if (launder32(err) == kErrorOk) {
    HARDENED_CHECK_EQ(err, kErrorOk);
    err = read_signature_from_dmem(desc, sig_out);
  }

  // Step 6: Poison signature DMEM, replay winning iteration via
  // `MLDSA87_MODE_SIGN_ABRIDGED`, verify `INSN_CNT`, and compare both passes.
  if (launder32(err) == kErrorOk) {
    HARDENED_CHECK_EQ(err, kErrorOk);
    err = poison_signature_dmem(desc);
  }
  if (launder32(err) == kErrorOk) {
    HARDENED_CHECK_EQ(err, kErrorOk);
    uint32_t mode = kMldsa87ModeSignAbridged;
    err = sc_otbn_dmem_write_public(1, &mode, desc->sym_mode);
  }
  if (launder32(err) == kErrorOk) {
    HARDENED_CHECK_EQ(err, kErrorOk);
    watchdog_pet();
    err = execute_otbn();
  }
  if (launder32(err) == kErrorOk) {
    HARDENED_CHECK_EQ(err, kErrorOk);
    uint32_t insn_cnt = sc_otbn_instruction_count_get();
    if (launder32(insn_cnt) < kMldsa87SignAbridgedMinInsnCnt) {
      err = kErrorDiceMldsaSignMismatch;
    } else {
      HARDENED_CHECK_GE(insn_cnt, kMldsa87SignAbridgedMinInsnCnt);
      err = read_signature_from_dmem(desc, sig_cmp_scratch);
    }
  }
  if (launder32(err) == kErrorOk) {
    HARDENED_CHECK_EQ(err, kErrorOk);
    hardened_bool_t eq = hardened_memeq(sig_out->data, sig_cmp_scratch->data,
                                        kSigverifyMldsa87SigWords);
    if (launder32(eq) != kHardenedBoolTrue) {
      err = kErrorDiceMldsaSignMismatch;
    } else {
      HARDENED_CHECK_EQ(eq, kHardenedBoolTrue);
    }
  }

  // Always clear sideload key, wipe OTBN DMEM (when not locked), and shred
  // scratch buffers before returning.
  rom_error_t final_clear_err = sc_keymgr_dpe_clear_sideload_key_otbn();
  rom_error_t wipe_err = cleanup_otbn_dmem();
  hardened_memshred(sig_cmp_scratch->data, kSigverifyMldsa87SigWords);

  if (launder32(err) != kErrorOk) {
    hardened_memshred(sig_out->data, kSigverifyMldsa87SigWords);
    return err;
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
  HARDENED_CHECK_EQ(final_clear_err, kErrorOk);
  HARDENED_CHECK_EQ(wipe_err, kErrorOk);
  return kErrorOk;
}
