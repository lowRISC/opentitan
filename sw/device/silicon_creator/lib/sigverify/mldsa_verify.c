// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/silicon_creator/lib/sigverify/mldsa_verify.h"

#include <string.h>

#include "sw/device/lib/base/hardened.h"
#include "sw/device/lib/base/hardened_memory.h"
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
 * `sc_otbn_dmem_sec_wipe()` if OTBN is still executing or transitioned to
 * `kScOtbnStatusLocked` (under `SOFTWARE_ERRS_FATAL = 1`, `otbn.sv` ignores
 * `CMD` writes outside `StatusIdle` and already triggers a hardware wipe).
 */
OT_WARN_UNUSED_RESULT
static rom_error_t cleanup_otbn_dmem(void) {
  HARDENED_RETURN_IF_ERROR(sc_otbn_busy_wait_for_done());
  return sc_otbn_dmem_sec_wipe();
}

/**
 * Reads one OTBN verification pass (`ok` read twice + `c_tilde_prime`).
 */
OT_WARN_UNUSED_RESULT
static rom_error_t read_verify_pass(
    const mldsa87_otbn_desc_t *desc, uint32_t *ok1, uint32_t *ok2,
    uint32_t c_tilde_prime[kMldsa87CTildeWords]) {
  rom_error_t err = sc_otbn_execute_finish();
  if (launder32(err) != kErrorOk) {
    return err;
  }
  HARDENED_CHECK_EQ(err, kErrorOk);

  err = sc_otbn_dmem_read(1, desc->sym_verify_res_ok, ok1);
  if (launder32(err) != kErrorOk) {
    return err;
  }
  HARDENED_CHECK_EQ(err, kErrorOk);

  err = sc_otbn_dmem_read(1, desc->sym_verify_res_ok, ok2);
  if (launder32(err) != kErrorOk) {
    return err;
  }
  HARDENED_CHECK_EQ(err, kErrorOk);

  if (launder32(*ok1) != kMldsa87StatusOk ||
      launder32(*ok2) != kMldsa87StatusOk) {
    return kErrorSigverifyBadMldsaSignature;
  }
  HARDENED_CHECK_EQ(*ok1, kMldsa87StatusOk);
  HARDENED_CHECK_EQ(*ok2, kMldsa87StatusOk);

  err = sc_otbn_dmem_read(kMldsa87CTildeWords,
                          desc->sym_verify_res_c_tilde_prime, c_tilde_prime);
  if (launder32(err) != kErrorOk) {
    return err;
  }
  HARDENED_CHECK_EQ(err, kErrorOk);
  return kErrorOk;
}

rom_error_t sigverify_mldsa87_compute_key_digest(
    const sigverify_mldsa87_key_t *key, hmac_sha384_digest_t *digest) {
  if (key == NULL || digest == NULL) {
    return kErrorSigverifyBadMldsaKey;
  }
  hmac_sha384(key->data, sizeof(key->data), digest);
  return kErrorOk;
}

rom_error_t sigverify_mldsa87_key_id_get(const sigverify_mldsa87_key_t *key,
                                         uint32_t *key_id) {
  if (key == NULL || key_id == NULL) {
    return kErrorSigverifyBadMldsaKey;
  }
  hmac_sha384_digest_t pk_hash;
  HARDENED_RETURN_IF_ERROR(sigverify_mldsa87_compute_key_digest(key, &pk_hash));
  *key_id = pk_hash.digest[0];
  return kErrorOk;
}

rom_error_t sigverify_mldsa87_verify_start(
    const sigverify_mldsa87_key_t *key,
    const sigverify_mldsa87_signature_t *sig, const uint32_t *mu) {
  if (key == NULL || mu == NULL) {
    return kErrorSigverifyBadMldsaKey;
  }
  if (sig == NULL) {
    return kErrorSigverifyBadMldsaSignature;
  }
  HARDENED_RETURN_IF_ERROR(check_sig_padding_zero(sig));

  const mldsa87_otbn_desc_t *desc = NULL;
  HARDENED_RETURN_IF_ERROR(mldsa_otbn_app_resolve(&desc));
  if (desc == NULL) {
    return kErrorSigverifyBadMldsaOtbnDesc;
  }

  rom_error_t err = sc_otbn_load_app(desc->app);
  if (launder32(err) != kErrorOk) {
    goto cleanup;
  }
  HARDENED_CHECK_EQ(err, kErrorOk);

  uint32_t mode = kMldsa87ModeVerify;
  err = sc_otbn_dmem_write_public(1, &mode, desc->sym_mode);
  if (launder32(err) != kErrorOk) {
    goto cleanup;
  }
  HARDENED_CHECK_EQ(err, kErrorOk);

  err = sc_otbn_dmem_write_public(kSigverifyMldsa87PkWords, key->data,
                                  desc->sym_pk_rho);
  if (launder32(err) != kErrorOk) {
    goto cleanup;
  }
  HARDENED_CHECK_EQ(err, kErrorOk);

  err = sc_otbn_dmem_write_public(kSigverifyMldsa87SigWords, sig->data,
                                  desc->sym_sig_c_tilde);
  if (launder32(err) != kErrorOk) {
    goto cleanup;
  }
  HARDENED_CHECK_EQ(err, kErrorOk);

  err = sc_otbn_dmem_write_public(kMldsa87MuWords, mu, desc->sym_mu);
  if (launder32(err) != kErrorOk) {
    goto cleanup;
  }
  HARDENED_CHECK_EQ(err, kErrorOk);

  err = sc_otbn_execute_start();
  if (launder32(err) != kErrorOk) {
    goto cleanup;
  }
  HARDENED_CHECK_EQ(err, kErrorOk);
  SEC_MMIO_WRITE_INCREMENT(kScOtbnSecMmioExecute);
  return kErrorOk;

cleanup:
  OT_DISCARD(cleanup_otbn_dmem());
  return err;
}

rom_error_t sigverify_mldsa87_verify_finish(
    const sigverify_mldsa87_signature_t *sig, hardened_bool_t double_verify,
    uint32_t *flash_exec) {
  if (flash_exec == NULL) {
    OT_DISCARD(cleanup_otbn_dmem());
    return kErrorSigverifyBadMldsaSignature;
  }
  if (sig == NULL) {
    *flash_exec ^= UINT32_MAX;
    OT_DISCARD(cleanup_otbn_dmem());
    return kErrorSigverifyBadMldsaSignature;
  }

  uint32_t expected_passes = 0;
  if (launder32(double_verify) == kHardenedBoolTrue) {
    HARDENED_CHECK_EQ(double_verify, kHardenedBoolTrue);
    expected_passes = 2;
  } else if (launder32(double_verify) == kHardenedBoolFalse) {
    HARDENED_CHECK_EQ(double_verify, kHardenedBoolFalse);
    expected_passes = 1;
  } else {
    *flash_exec ^= UINT32_MAX;
    OT_DISCARD(cleanup_otbn_dmem());
    return kErrorSigverifyBadMldsaSignature;
  }

  uint32_t ok1 = 0;
  uint32_t ok2 = 0;
  uint32_t ok1_2 = 0;
  uint32_t ok2_2 = 0;
  uint32_t c_tilde_prime_1[kMldsa87CTildeWords];
  uint32_t c_tilde_prime_2[kMldsa87CTildeWords];
  for (size_t k = 0; k < kMldsa87CTildeWords; ++k) {
    c_tilde_prime_1[k] = sig->data[k] ^ (k == 0 ? 0x5a5aa5a5u : 0xffffffffu);
    c_tilde_prime_2[k] = sig->data[k] ^ 0xa5a55a5au;
  }

  uint32_t passes = 0;
  hardened_bool_t pass2_mmio_counted = kHardenedBoolFalse;
  const mldsa87_otbn_desc_t *desc = NULL;
  rom_error_t err = mldsa_otbn_app_resolve(&desc);
  if (launder32(err) != kErrorOk) {
    goto cleanup;
  }
  HARDENED_CHECK_EQ(err, kErrorOk);
  if (desc == NULL) {
    err = kErrorSigverifyBadMldsaOtbnDesc;
    goto cleanup;
  }

  err = read_verify_pass(desc, &ok1, &ok2, c_tilde_prime_1);
  if (launder32(err) != kErrorOk) {
    goto cleanup;
  }
  HARDENED_CHECK_EQ(err, kErrorOk);
  passes = 1;

  if (launder32(double_verify) == kHardenedBoolTrue) {
    HARDENED_CHECK_EQ(double_verify, kHardenedBoolTrue);

    // Poison DMEM outputs before Pass 2 so a skipped or early-failing second
    // run cannot replay stale Pass 1 outputs.
    uint32_t fail_status = kMldsa87StatusFail;
    err = sc_otbn_dmem_write_public(1, &fail_status, desc->sym_verify_res_ok);
    if (launder32(err) != kErrorOk) {
      goto cleanup;
    }
    HARDENED_CHECK_EQ(err, kErrorOk);

    err = sc_otbn_dmem_write_public(kMldsa87CTildeWords, c_tilde_prime_2,
                                    desc->sym_verify_res_c_tilde_prime);
    if (launder32(err) != kErrorOk) {
      goto cleanup;
    }
    HARDENED_CHECK_EQ(err, kErrorOk);

    // Rewrite `mode` and `sig` without reloading IMEM (`pk` and `mu` remain
    // intact, while `mldsa87_poly_slot0/1` overlaid on `mldsa87_sig_z` in
    // `mldsa87_mem.s` are overwritten during `compute_w_approx` and
    // `use_hint`).
    uint32_t mode = kMldsa87ModeVerify;
    err = sc_otbn_dmem_write_public(1, &mode, desc->sym_mode);
    if (launder32(err) != kErrorOk) {
      goto cleanup;
    }
    HARDENED_CHECK_EQ(err, kErrorOk);

    err = sc_otbn_dmem_write_public(kSigverifyMldsa87SigWords, sig->data,
                                    desc->sym_sig_c_tilde);
    if (launder32(err) != kErrorOk) {
      goto cleanup;
    }
    HARDENED_CHECK_EQ(err, kErrorOk);

    err = sc_otbn_execute_start();
    if (launder32(err) != kErrorOk) {
      goto cleanup;
    }
    HARDENED_CHECK_EQ(err, kErrorOk);
    SEC_MMIO_WRITE_INCREMENT(kScOtbnSecMmioExecute);
    pass2_mmio_counted = kHardenedBoolTrue;

    err = read_verify_pass(desc, &ok1_2, &ok2_2, c_tilde_prime_2);
    if (launder32(err) != kErrorOk) {
      goto cleanup;
    }
    HARDENED_CHECK_EQ(err, kErrorOk);

    hardened_bool_t eq =
        hardened_memeq(c_tilde_prime_1, c_tilde_prime_2, kMldsa87CTildeWords);
    if (launder32(eq) != kHardenedBoolTrue) {
      err = kErrorSigverifyBadMldsaSignature;
      goto cleanup;
    }
    HARDENED_CHECK_EQ(eq, kHardenedBoolTrue);
    passes = 2;
  } else {
    HARDENED_CHECK_EQ(double_verify, kHardenedBoolFalse);
    ok1_2 = ok1;
    ok2_2 = ok2;
    memcpy(c_tilde_prime_2, c_tilde_prime_1, sizeof(c_tilde_prime_2));
  }

  // Independent post-branch pass accounting: if a fault skips the Pass 2
  // block under `double_verify == kHardenedBoolTrue`, both the unconditional
  // `sec_mmio` increment and `HARDENED_CHECK_EQ(passes, expected_passes)` catch
  // the skipped execution.
  if (launder32(double_verify) == kHardenedBoolTrue) {
    HARDENED_CHECK_EQ(double_verify, kHardenedBoolTrue);
    if (launder32(pass2_mmio_counted) != kHardenedBoolTrue) {
      SEC_MMIO_WRITE_INCREMENT(kScOtbnSecMmioExecute);
    }
    HARDENED_CHECK_EQ(passes, 2);
  } else {
    HARDENED_CHECK_EQ(double_verify, kHardenedBoolFalse);
    HARDENED_CHECK_EQ(passes, 1);
  }
  HARDENED_CHECK_EQ(passes, expected_passes);

cleanup:
  // Always wipe DMEM when OTBN is idle before returning.
  {
    rom_error_t cleanup_err = cleanup_otbn_dmem();
    if (launder32(err) != kErrorOk) {
      *flash_exec ^= UINT32_MAX;
      return err;
    }
    if (launder32(cleanup_err) != kErrorOk) {
      *flash_exec ^= UINT32_MAX;
      return cleanup_err;
    }
    HARDENED_CHECK_EQ(err, kErrorOk);
    HARDENED_CHECK_EQ(cleanup_err, kErrorOk);
  }

  if (launder32(ok1) != kMldsa87StatusOk ||
      launder32(ok2) != kMldsa87StatusOk ||
      launder32(ok1_2) != kMldsa87StatusOk ||
      launder32(ok2_2) != kMldsa87StatusOk ||
      launder32(passes) != expected_passes) {
    *flash_exec ^= UINT32_MAX;
    return kErrorSigverifyBadMldsaSignature;
  }
  HARDENED_CHECK_EQ(ok1, kMldsa87StatusOk);
  HARDENED_CHECK_EQ(ok2, kMldsa87StatusOk);
  HARDENED_CHECK_EQ(ok1_2, kMldsa87StatusOk);
  HARDENED_CHECK_EQ(ok2_2, kMldsa87StatusOk);
  HARDENED_CHECK_EQ(passes, expected_passes);

  rom_error_t pad_err = check_sig_padding_zero(sig);
  if (launder32(pad_err) != kErrorOk) {
    *flash_exec ^= UINT32_MAX;
    return kErrorSigverifyBadMldsaSignature;
  }
  HARDENED_CHECK_EQ(pad_err, kErrorOk);

  size_t i = 0;
  for (size_t j = 0; launder32(j) < kMldsa87CTildeWords; ++j, ++i) {
    c_tilde_prime_1[i] ^= sig->data[j] ^ kMldsaShares[i];
  }
  HARDENED_CHECK_EQ(i, kMldsa87CTildeWords);

  uint32_t pad = ((const uint8_t *)sig->data)[kSigverifyMldsa87SigBytes];
  uint32_t diff = (launder32(ok1) ^ kMldsa87StatusOk) |
                  (launder32(ok2) ^ kMldsa87StatusOk) |
                  (launder32(ok1_2) ^ kMldsa87StatusOk) |
                  (launder32(ok2_2) ^ kMldsa87StatusOk) |
                  (launder32(passes) ^ expected_passes) | launder32(pad);
  uint32_t flash_exec_mldsa = 0;
  for (--i; launder32(i) < kMldsa87CTildeWords; --i) {
    diff |= (c_tilde_prime_1[i] ^ kMldsaShares[i]) |
            (c_tilde_prime_2[i] ^ sig->data[i]);
    diff |= ~diff + 1;
    diff |= ~(diff >> 31) + 1;
    flash_exec_mldsa ^= c_tilde_prime_1[i];
    flash_exec_mldsa |= diff;
  }
  HARDENED_CHECK_EQ(i, SIZE_MAX);

  rom_error_t res = sigverify_mldsa87_success_to_ok(flash_exec_mldsa);
  if (launder32(ok1) != kMldsa87StatusOk ||
      launder32(ok2) != kMldsa87StatusOk ||
      launder32(ok1_2) != kMldsa87StatusOk ||
      launder32(ok2_2) != kMldsa87StatusOk ||
      launder32(passes) != expected_passes || launder32(diff) != 0 ||
      launder32(res) != kErrorOk) {
    *flash_exec ^= UINT32_MAX;
    return kErrorSigverifyBadMldsaSignature;
  }
  HARDENED_CHECK_EQ(ok1, kMldsa87StatusOk);
  HARDENED_CHECK_EQ(ok2, kMldsa87StatusOk);
  HARDENED_CHECK_EQ(ok1_2, kMldsa87StatusOk);
  HARDENED_CHECK_EQ(ok2_2, kMldsa87StatusOk);
  HARDENED_CHECK_EQ(passes, expected_passes);
  HARDENED_CHECK_EQ(diff, 0);
  HARDENED_CHECK_EQ(res, kErrorOk);

  *flash_exec ^= flash_exec_mldsa;
  return res;
}

rom_error_t sigverify_mldsa87_verify(const sigverify_mldsa87_key_t *key,
                                     const sigverify_mldsa87_signature_t *sig,
                                     const uint32_t *mu,
                                     hardened_bool_t double_verify,
                                     uint32_t *flash_exec) {
  if (flash_exec == NULL) {
    return kErrorSigverifyBadMldsaSignature;
  }
  rom_error_t err = sigverify_mldsa87_verify_start(key, sig, mu);
  if (launder32(err) != kErrorOk) {
    *flash_exec ^= UINT32_MAX;
    return err;
  }
  HARDENED_CHECK_EQ(err, kErrorOk);
  return sigverify_mldsa87_verify_finish(sig, double_verify, flash_exec);
}

// Extern declaration for the inline helper in mldsa_verify.h.
extern uint32_t sigverify_mldsa87_success_to_ok(uint32_t v);
