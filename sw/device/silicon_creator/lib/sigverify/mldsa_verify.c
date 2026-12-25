// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/silicon_creator/lib/sigverify/mldsa_verify.h"

#include "sw/device/lib/base/hardened.h"
#include "sw/device/silicon_creator/lib/base/sec_mmio.h"
#include "sw/device/silicon_creator/lib/drivers/hmac.h"
#include "sw/device/silicon_creator/lib/drivers/otbn.h"
#include "sw/device/silicon_creator/lib/sigverify/flash_exec.h"
#include "sw/device/silicon_creator/lib/sigverify/mldsa_verify_otbn_app.h"
#include "sw/device/silicon_creator/lib/sigverify/spx_verify.h"

static_assert((kSigverifyMldsaSuccess ^ kSigverifySpxSuccess) ==
                  kSigverifyFlashExec,
              "ML-DSA and SPHINCS+ success tokens must XOR to flash_exec.");
static_assert((kSigverifyMldsaSuccess ^ kSigverifySpxDisabledOtp) ==
                  kSigverifyFlashExec,
              "ML-DSA success and SPX-disabled tokens must XOR to flash_exec.");

/*
 * Shares for producing `kSigverifyMldsaSuccess` (`0x2f06b4e0`) when XORed
 * together. Combined with `kSigverifySpxSuccess` or `kSigverifySpxDisabledOtp`
 * (`0x8d6c8c17`), this yields `kSigverifyFlashExec` (`0xa26a38f7`).
 *
 * First 15 shares generated with:
 * $ ./util/design/sparse-fsm-encode.py --language=c --avoid-zero \
 *     --seed 2718281828 --distance 6 --states 15 --bits 32
 *
 * The last share is `kSigverifyMldsaSuccess ^ kMldsaShares[0] ^ ... ^
 * kMldsaShares[14]` (`0x334b31ac`). Across all 16 shares:
 *
 * Minimum Hamming distance: 8
 * Maximum Hamming distance: 24
 * Minimum Hamming weight: 12
 * Maximum Hamming weight: 19
 */
static const uint32_t kMldsaShares[kMldsa87CTildeWords] = {
    0x800ed5e2, 0x084dcd38, 0x00f36ab4, 0x753cfea8, 0x80db30c4, 0xf63531b2,
    0xa686bb4f, 0x58e3c348, 0x89c633d2, 0x3ade6fc4, 0xc1a198a5, 0x1906f8c8,
    0xabc53dab, 0x8fa5d261, 0x2695a34a, 0x334b31ac,
};

/**
 * Checks that the zero-padding byte of `sig` (offset 4627) is strictly 0x00.
 */
OT_WARN_UNUSED_RESULT
static rom_error_t check_sig_padding_zero(
    const sigverify_mldsa87_signature_t *sig) {
  uint8_t pad = ((const uint8_t *)sig->data)[kSigverifyMldsa87SigBytes];
  if (launder32(pad) != 0) {
    return kErrorSigverifyBadMldsaSignature;
  }
  HARDENED_CHECK_EQ(pad, 0);
  return kErrorOk;
}

/**
 * Wipes OTBN DMEM if OTBN is not locked.
 *
 * Gating on `sc_otbn_busy_wait_for_done()` avoids hanging in
 * `sc_otbn_dmem_sec_wipe()` if OTBN transitioned to `kScOtbnStatusLocked`
 * (under `SOFTWARE_ERRS_FATAL = 1`, `otbn.sv` ignores `CMD` writes outside
 * `StatusIdle` and already triggers a hardware wipe).
 */
OT_WARN_UNUSED_RESULT
static rom_error_t cleanup_otbn_dmem(void) {
  HARDENED_RETURN_IF_ERROR(sc_otbn_busy_wait_for_done());
  return sc_otbn_dmem_sec_wipe();
}

/**
 * Loads `run_mldsa87`, runs one OTBN verification pass, and reads back the
 * status word (twice) and recovered `c_tilde_prime`.
 */
OT_WARN_UNUSED_RESULT
static rom_error_t mldsa_verify_pass(
    const mldsa87_otbn_desc_t *desc, const sigverify_mldsa87_key_t *key,
    const sigverify_mldsa87_signature_t *sig, const uint32_t *mu, uint32_t *ok,
    uint32_t c_tilde_prime[kMldsa87CTildeWords]) {
  HARDENED_RETURN_IF_ERROR(sc_otbn_load_app(desc->app));

  uint32_t mode = kMldsa87ModeVerify;
  HARDENED_RETURN_IF_ERROR(sc_otbn_dmem_write_public(1, &mode, desc->sym_mode));
  HARDENED_RETURN_IF_ERROR(sc_otbn_dmem_write_public(
      kSigverifyMldsa87PkWords, key->data, desc->sym_pk_rho));
  HARDENED_RETURN_IF_ERROR(sc_otbn_dmem_write_public(
      kSigverifyMldsa87SigWords, sig->data, desc->sym_sig_c_tilde));
  HARDENED_RETURN_IF_ERROR(
      sc_otbn_dmem_write_public(kMldsa87MuWords, mu, desc->sym_mu));

  HARDENED_RETURN_IF_ERROR(sc_otbn_execute_start());
  SEC_MMIO_WRITE_INCREMENT(kScOtbnSecMmioExecute);
  HARDENED_RETURN_IF_ERROR(sc_otbn_execute_finish());

  // Read the status flag twice to match `otbn_boot_sigverify_finish()`.
  HARDENED_RETURN_IF_ERROR(sc_otbn_dmem_read(1, desc->sym_verify_res_ok, ok));
  if (launder32(*ok) != kMldsa87StatusOk) {
    return kErrorSigverifyBadMldsaSignature;
  }
  uint32_t ok_check = 0;
  HARDENED_RETURN_IF_ERROR(
      sc_otbn_dmem_read(1, desc->sym_verify_res_ok, &ok_check));
  if (launder32(ok_check) != kMldsa87StatusOk) {
    return kErrorSigverifyBadMldsaSignature;
  }
  HARDENED_CHECK_EQ(*ok, kMldsa87StatusOk);
  HARDENED_CHECK_EQ(ok_check, kMldsa87StatusOk);

  return sc_otbn_dmem_read(kMldsa87CTildeWords,
                           desc->sym_verify_res_c_tilde_prime, c_tilde_prime);
}

/**
 * Executes two independent OTBN verification passes.
 */
OT_WARN_UNUSED_RESULT
static rom_error_t mldsa_verify_double(
    const mldsa87_otbn_desc_t *desc, const sigverify_mldsa87_key_t *key,
    const sigverify_mldsa87_signature_t *sig, const uint32_t *mu, uint32_t *ok1,
    uint32_t *ok2, uint32_t c_tilde_prime_1[kMldsa87CTildeWords],
    uint32_t c_tilde_prime_2[kMldsa87CTildeWords]) {
  HARDENED_RETURN_IF_ERROR(
      mldsa_verify_pass(desc, key, sig, mu, ok1, c_tilde_prime_1));
  return mldsa_verify_pass(desc, key, sig, mu, ok2, c_tilde_prime_2);
}

/**
 * Checks the two recovered `c_tilde_prime` outputs and produces the value to
 * write to `flash_ctrl`.
 */
OT_WARN_UNUSED_RESULT
static rom_error_t sigverify_mldsa87_check(
    const sigverify_mldsa87_signature_t *sig, uint32_t ok1, uint32_t ok2,
    uint32_t c_tilde_prime_1[kMldsa87CTildeWords],
    const uint32_t c_tilde_prime_2[kMldsa87CTildeWords], uint32_t *flash_exec) {
  // Uses trivial secret sharing (matching `ecdsa_p256_verify.c`) to check both
  // recovered `c_tilde_prime` outputs and produce `flash_exec` and `result`:
  //
  // 1. XOR each word of `c_tilde_prime_1` with `sig->data[j]` and
  //    `kMldsaShares[i]`, producing `kMldsaShares` on match and garbage
  //    otherwise.
  // 2. Fold `c_tilde_prime_1`, `c_tilde_prime_2`, both OTBN status words, and
  //    the zero-padding byte into `diff` and `flash_exec_mldsa`, then map
  //    `flash_exec_mldsa` to `kErrorOk`.
  size_t i = 0;
  for (size_t j = 0; launder32(j) < kMldsa87CTildeWords; ++j, ++i) {
    c_tilde_prime_1[i] ^= sig->data[j] ^ kMldsaShares[i];
  }
  HARDENED_CHECK_EQ(i, kMldsa87CTildeWords);

  uint32_t pad = ((const uint8_t *)sig->data)[kSigverifyMldsa87SigBytes];
  uint32_t diff = (launder32(ok1) ^ kMldsa87StatusOk) |
                  (launder32(ok2) ^ kMldsa87StatusOk) | launder32(pad);
  uint32_t flash_exec_mldsa = 0;
  for (--i; launder32(i) < kMldsa87CTildeWords; --i) {
    // Following three statements set `diff` to `UINT32_MAX` if either pass is
    // incorrect, no change otherwise.
    diff |= (c_tilde_prime_1[i] ^ kMldsaShares[i]) |
            (c_tilde_prime_2[i] ^ sig->data[i]);
    diff |= ~diff + 1;          // Set upper bits to 1 if not 0, no change o/w.
    diff |= ~(diff >> 31) + 1;  // Set to all 1s if MSB is set, no change o/w.

    flash_exec_mldsa ^= c_tilde_prime_1[i];
    // Set `flash_exec_mldsa` to `UINT32_MAX` if verification failed.
    flash_exec_mldsa |= diff;
  }
  HARDENED_CHECK_EQ(i, SIZE_MAX);

  // Note: `kSigverifyMldsaSuccess` is defined such that the following operation
  // produces `kErrorOk`.
  rom_error_t result = sigverify_mldsa87_success_to_ok(flash_exec_mldsa);
  *flash_exec ^= flash_exec_mldsa;
  if (launder32(result) == kErrorOk) {
    HARDENED_CHECK_EQ(result, kErrorOk);
    return result;
  }

  return kErrorSigverifyBadMldsaSignature;
}

void sigverify_mldsa87_compute_key_digest(const sigverify_mldsa87_key_t *key,
                                          hmac_sha384_digest_t *digest) {
  hmac_sha384(key->data, sizeof(key->data), digest);
}

uint32_t sigverify_mldsa87_key_id_get(const sigverify_mldsa87_key_t *key) {
  hmac_sha384_digest_t pk_hash;
  sigverify_mldsa87_compute_key_digest(key, &pk_hash);
  return pk_hash.digest[0];
}

rom_error_t sigverify_mldsa87_verify(const sigverify_mldsa87_key_t *key,
                                     const sigverify_mldsa87_signature_t *sig,
                                     const uint32_t *mu, uint32_t *flash_exec) {
  rom_error_t pad_err = check_sig_padding_zero(sig);
  if (launder32(pad_err) != kErrorOk) {
    *flash_exec ^= UINT32_MAX;
    return pad_err;
  }
  HARDENED_CHECK_EQ(pad_err, kErrorOk);

  const mldsa87_otbn_desc_t *desc = NULL;
  rom_error_t desc_err = mldsa_otbn_app_resolve(&desc);
  if (launder32(desc_err) != kErrorOk) {
    *flash_exec ^= UINT32_MAX;
    return desc_err;
  }
  HARDENED_CHECK_EQ(desc_err, kErrorOk);

  // Initialize stack buffers to non-matching values (with non-zero XOR sum for
  // `c_tilde_prime_1`) so a fault skipping a pass cannot match `sig`.
  uint32_t ok1 = 0;
  uint32_t ok2 = 0;
  uint32_t c_tilde_prime_1[kMldsa87CTildeWords];
  uint32_t c_tilde_prime_2[kMldsa87CTildeWords];
  for (size_t k = 0; k < kMldsa87CTildeWords; ++k) {
    c_tilde_prime_1[k] = sig->data[k] ^ (k == 0 ? 0x5a5aa5a5u : 0xffffffffu);
    c_tilde_prime_2[k] = sig->data[k] ^ 0xa5a55a5au;
  }

  rom_error_t err = mldsa_verify_double(desc, key, sig, mu, &ok1, &ok2,
                                        c_tilde_prime_1, c_tilde_prime_2);
  rom_error_t cleanup_err = cleanup_otbn_dmem();
  if (launder32(err) != kErrorOk) {
    *flash_exec ^= UINT32_MAX;
    return err;
  }
  HARDENED_CHECK_EQ(err, kErrorOk);
  if (launder32(cleanup_err) != kErrorOk) {
    *flash_exec ^= UINT32_MAX;
    return cleanup_err;
  }
  HARDENED_CHECK_EQ(cleanup_err, kErrorOk);

  return sigverify_mldsa87_check(sig, ok1, ok2, c_tilde_prime_1,
                                 c_tilde_prime_2, flash_exec);
}

// Extern declaration for the inline helper in mldsa_verify.h.
extern uint32_t sigverify_mldsa87_success_to_ok(uint32_t v);
