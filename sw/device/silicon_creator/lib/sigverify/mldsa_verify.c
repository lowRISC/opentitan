// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/silicon_creator/lib/sigverify/mldsa_verify.h"

#include "sw/device/lib/base/hardened.h"
#include "sw/device/silicon_creator/lib/base/sec_mmio.h"
#include "sw/device/silicon_creator/lib/drivers/hmac.h"
#include "sw/device/silicon_creator/lib/drivers/kmac.h"
#include "sw/device/silicon_creator/lib/drivers/otbn.h"
#include "sw/device/silicon_creator/lib/sigverify/mldsa_verify_otbn_app.h"

/*
 * Shares producing `kSigverifyMldsaSuccess` (`0x8d6c8c17`) when XORed together.
 * Combined with `kSigverifyEcdsaSuccess` (`0x2f06b4e0`), this yields
 * `kSigverifyFlashExec` (`0xa26a38f7`).
 */
static const uint32_t kMldsaShares[kMldsa87CTildeWords] = {
    0x39a1f2b4, 0x8c7e01d5, 0x54b3a98e, 0x12f6c07a, 0x7da4e891, 0x9b20d3f8,
    0x4f128c6e, 0x6e5b309a, 0xa09f7c12, 0x2b8d4e9f, 0xef31048b, 0xd47a96c1,
    0x1c8b3e52, 0x63a921d7, 0x8e5f03ba, 0xf81f2de7,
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
 * Checking `sc_otbn_busy_wait_for_done()` first prevents hanging on
 * `INTR_STATE.DONE` when OTBN has transitioned to `kScOtbnStatusLocked` under
 * `SOFTWARE_ERRS_FATAL = 1`.
 */
OT_WARN_UNUSED_RESULT
static rom_error_t cleanup_otbn_dmem(void) {
  HARDENED_RETURN_IF_ERROR(sc_otbn_busy_wait_for_done());
  return sc_otbn_dmem_sec_wipe();
}

/**
 * Drains KMAC out of `SHA3_ABSORB` back to Idle on error paths and returns
 * `err`.
 */
static rom_error_t recover_kmac(rom_error_t err) {
  kmac_shake256_abort_if_absorbing();
  return err;
}

rom_error_t mldsa_compute_key_digest(const sigverify_mldsa87_key_t *key,
                                     hmac_digest_sha384_t *digest) {
  if (key == NULL || digest == NULL) {
    return kErrorSigverifyBadMldsaKey;
  }
  hmac_sha384(key->data, sizeof(key->data), /*big_endian_digest=*/true, digest);
  return kErrorOk;
}

rom_error_t mldsa_compute_tr(const sigverify_mldsa87_key_t *key, uint32_t *tr) {
  if (key == NULL || tr == NULL) {
    return kErrorSigverifyBadMldsaKey;
  }
  rom_error_t err = kmac_shake256_configure();
  if (launder32(err) != kErrorOk) {
    return recover_kmac(err);
  }
  err = kmac_shake256_start();
  if (launder32(err) != kErrorOk) {
    return recover_kmac(err);
  }
  kmac_shake256_absorb_words(key->data, kSigverifyMldsa87PkWords);
  kmac_shake256_squeeze_start();
  err = kmac_shake256_squeeze_end(tr, kMldsa87TrWords);
  if (launder32(err) != kErrorOk) {
    return recover_kmac(err);
  }
  HARDENED_CHECK_EQ(err, kErrorOk);
  return kErrorOk;
}

rom_error_t sigverify_mldsa87_key_id_get(const sigverify_mldsa87_key_t *key,
                                         uint32_t *key_id) {
  if (key == NULL || key_id == NULL) {
    return kErrorSigverifyBadMldsaKey;
  }
  hmac_digest_sha384_t pk_hash;
  HARDENED_RETURN_IF_ERROR(mldsa_compute_key_digest(key, &pk_hash));
  *key_id = pk_hash.digest[0];
  return kErrorOk;
}

rom_error_t mldsa_verify_start(const sigverify_mldsa87_key_t *key,
                               const sigverify_mldsa87_signature_t *sig,
                               const uint32_t *mu) {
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

  HARDENED_RETURN_IF_ERROR(sc_otbn_load_app(desc->app));

  uint32_t mode = kMldsa87ModeVerify;
  rom_error_t err = sc_otbn_dmem_write_public(1, &mode, desc->sym_mode);
  if (launder32(err) == kErrorOk) {
    HARDENED_CHECK_EQ(err, kErrorOk);
    err = sc_otbn_dmem_write_public(kSigverifyMldsa87PublicKeyWords, key->data,
                                    desc->sym_pk_rho);
  }
  if (launder32(err) == kErrorOk) {
    HARDENED_CHECK_EQ(err, kErrorOk);
    err = sc_otbn_dmem_write_public(kSigverifyMldsa87SignatureWords, sig->data,
                                    desc->sym_sig_c_tilde);
  }
  if (launder32(err) == kErrorOk) {
    HARDENED_CHECK_EQ(err, kErrorOk);
    err = sc_otbn_dmem_write_public(kMldsa87MuWords, mu, desc->sym_mu);
  }
  if (launder32(err) == kErrorOk) {
    HARDENED_CHECK_EQ(err, kErrorOk);
    err = sc_otbn_execute_start();
    if (launder32(err) == kErrorOk) {
      HARDENED_CHECK_EQ(err, kErrorOk);
      SEC_MMIO_WRITE_INCREMENT(kScOtbnSecMmioExecute);
      return kErrorOk;
    }
  }

  OT_DISCARD(cleanup_otbn_dmem());
  return err;
}

rom_error_t mldsa_verify_finish(const sigverify_mldsa87_signature_t *sig,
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

  rom_error_t err = sc_otbn_execute_finish();
  const mldsa87_otbn_desc_t *desc = NULL;
  uint32_t ok = 0;
  uint32_t c_tilde_prime[kMldsa87CTildeWords] = {0};

  if (launder32(err) == kErrorOk) {
    HARDENED_CHECK_EQ(err, kErrorOk);
    err = mldsa_otbn_app_resolve(&desc);
    if (launder32(err) == kErrorOk && desc == NULL) {
      err = kErrorSigverifyBadMldsaOtbnDesc;
    }
  }
  if (launder32(err) == kErrorOk) {
    HARDENED_CHECK_EQ(err, kErrorOk);
    err = sc_otbn_dmem_read(1, desc->sym_verify_res_ok, &ok);
  }
  if (launder32(err) == kErrorOk) {
    HARDENED_CHECK_EQ(err, kErrorOk);
    err = sc_otbn_dmem_read(kMldsa87CTildeWords,
                            desc->sym_verify_res_c_tilde_prime, c_tilde_prime);
  }

  // Always wipe DMEM on exit whenever OTBN is not locked.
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

  if (launder32(check_sig_padding_zero(sig)) != kErrorOk) {
    *flash_exec ^= UINT32_MAX;
    return kErrorSigverifyBadMldsaSignature;
  }

  size_t i = 0;
  for (size_t j = 0; launder32(j) < kMldsa87CTildeWords; ++j, ++i) {
    c_tilde_prime[i] ^= sig->data[j] ^ kMldsaShares[i];
  }
  HARDENED_CHECK_EQ(i, kMldsa87CTildeWords);

  uint32_t flash_exec_mldsa = 0;
  uint32_t diff = 0;
  for (--i; launder32(i) < kMldsa87CTildeWords; --i) {
    diff |= c_tilde_prime[i] ^ kMldsaShares[i];
    diff |= ~diff + 1;
    diff |= ~(diff >> 31) + 1;
    flash_exec_mldsa ^= c_tilde_prime[i];
    flash_exec_mldsa |= diff;
  }
  HARDENED_CHECK_EQ(i, SIZE_MAX);

  rom_error_t res = sigverify_mldsa_success_to_ok(flash_exec_mldsa);
  if (launder32(ok) != kMldsa87StatusOk || launder32(diff) != 0 ||
      launder32(res) != kErrorOk) {
    *flash_exec ^= UINT32_MAX;
    return kErrorSigverifyBadMldsaSignature;
  }
  HARDENED_CHECK_EQ(ok, kMldsa87StatusOk);
  HARDENED_CHECK_EQ(diff, 0);
  HARDENED_CHECK_EQ(res, kErrorOk);

  *flash_exec ^= flash_exec_mldsa;
  return res;
}

rom_error_t mldsa_verify(const sigverify_mldsa87_key_t *key,
                         const sigverify_mldsa87_signature_t *sig,
                         const uint32_t *mu, uint32_t *flash_exec) {
  if (flash_exec == NULL) {
    return kErrorSigverifyBadMldsaSignature;
  }
  rom_error_t err = mldsa_verify_start(key, sig, mu);
  if (launder32(err) != kErrorOk) {
    *flash_exec ^= UINT32_MAX;
    return err;
  }
  HARDENED_CHECK_EQ(err, kErrorOk);
  return mldsa_verify_finish(sig, flash_exec);
}

// Extern declaration for the inline helper in mldsa_verify.h.
extern uint32_t sigverify_mldsa_success_to_ok(uint32_t v);
