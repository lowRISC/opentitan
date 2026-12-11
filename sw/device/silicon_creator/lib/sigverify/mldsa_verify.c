// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/silicon_creator/lib/sigverify/mldsa_verify.h"

#include "sw/device/lib/base/hardened.h"
#include "sw/device/silicon_creator/lib/base/sec_mmio.h"
#include "sw/device/silicon_creator/lib/drivers/otbn.h"
#include "sw/device/silicon_creator/lib/sigverify/ecdsa_p256_verify.h"
#include "sw/device/silicon_creator/lib/sigverify/flash_exec.h"
#include "sw/device/silicon_creator/lib/sigverify/mldsa_verify_otbn_app.h"

static_assert((kSigverifyEcdsaSuccess ^ kSigverifyMldsaSuccess) ==
                  kSigverifyFlashExec,
              "ECDSA and ML-DSA success tokens must XOR to flash_exec.");

/*
 * Shares for producing `kSigverifyMldsaSuccess` (`0x8d6c8c17`) when XORed
 * together. Combined with `kSigverifyEcdsaSuccess` (`0x2f06b4e0`), this yields
 * `kSigverifyFlashExec` (`0xa26a38f7`).
 *
 * First 15 shares generated with:
 * $ ./util/design/sparse-fsm-encode.py --language=c --avoid-zero \
 *     --seed 3149859282 --distance 6 --states 15 --bits 32
 *
 * The last share is `kSigverifyMldsaSuccess ^ kMldsaShares[0] ^ ... ^
 * kMldsaShares[14]` (`0xc3a18948`). Across all 16 shares:
 *
 * Minimum Hamming distance: 9
 * Maximum Hamming distance: 22
 * Minimum Hamming weight: 11
 * Maximum Hamming weight: 21
 */
static const uint32_t kMldsaShares[kMldsa87CTildeWords] = {
    0x732e7230, 0xc2011b5b, 0x58cf5c5a, 0x4a159fe8, 0x3b7f1654, 0xd1a91817,
    0x2fe877c5, 0x01508cf8, 0xa557dd62, 0xdcbdd46e, 0xb822d7a2, 0x8d35e286,
    0x82555d48, 0x1132f06e, 0xf6cccbf6, 0xc3a18948,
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

  rom_error_t err = sc_otbn_load_app(kMldsaVerifyOtbnApp);
  if (launder32(err) == kErrorOk) {
    HARDENED_CHECK_EQ(err, kErrorOk);
    uint32_t mode = kMldsa87ModeVerify;
    err = sc_otbn_dmem_write_public(1, &mode, kMldsaVerifyOtbnMode);
  }
  if (launder32(err) == kErrorOk) {
    HARDENED_CHECK_EQ(err, kErrorOk);
    err = sc_otbn_dmem_write_public(kSigverifyMldsa87PkWords, key->data,
                                    kMldsaVerifyOtbnPk);
  }
  if (launder32(err) == kErrorOk) {
    HARDENED_CHECK_EQ(err, kErrorOk);
    err = sc_otbn_dmem_write_public(kSigverifyMldsa87SigWords, sig->data,
                                    kMldsaVerifyOtbnSig);
  }
  if (launder32(err) == kErrorOk) {
    HARDENED_CHECK_EQ(err, kErrorOk);
    err = sc_otbn_dmem_write_public(kMldsa87MuWords, mu, kMldsaVerifyOtbnMu);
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

rom_error_t sigverify_mldsa87_verify_finish(
    const sigverify_mldsa87_signature_t *sig, uint32_t *flash_exec) {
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
  uint32_t ok1 = 0;
  uint32_t ok2 = 0;
  uint32_t c_tilde_prime[kMldsa87CTildeWords];
  for (size_t k = 0; k < kMldsa87CTildeWords; ++k) {
    c_tilde_prime[k] = ~kMldsaShares[k];
  }

  if (launder32(err) == kErrorOk) {
    HARDENED_CHECK_EQ(err, kErrorOk);
    err = sc_otbn_dmem_read(1, kMldsaVerifyOtbnResOk, &ok1);
  }
  if (launder32(err) == kErrorOk) {
    HARDENED_CHECK_EQ(err, kErrorOk);
    err = sc_otbn_dmem_read(1, kMldsaVerifyOtbnResOk, &ok2);
  }
  if (launder32(err) == kErrorOk && launder32(ok1) == kMldsa87StatusOk &&
      launder32(ok2) == kMldsa87StatusOk) {
    HARDENED_CHECK_EQ(err, kErrorOk);
    HARDENED_CHECK_EQ(ok1, kMldsa87StatusOk);
    HARDENED_CHECK_EQ(ok2, kMldsa87StatusOk);
    err = sc_otbn_dmem_read(kMldsa87CTildeWords, kMldsaVerifyOtbnResCTildePrime,
                            c_tilde_prime);
  }

  // Always wipe DMEM when OTBN is idle before returning.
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

  if (launder32(ok1) != kMldsa87StatusOk ||
      launder32(ok2) != kMldsa87StatusOk) {
    *flash_exec ^= UINT32_MAX;
    return kErrorSigverifyBadMldsaSignature;
  }
  HARDENED_CHECK_EQ(ok1, kMldsa87StatusOk);
  HARDENED_CHECK_EQ(ok2, kMldsa87StatusOk);

  rom_error_t pad_err = check_sig_padding_zero(sig);
  if (launder32(pad_err) != kErrorOk) {
    *flash_exec ^= UINT32_MAX;
    return kErrorSigverifyBadMldsaSignature;
  }
  HARDENED_CHECK_EQ(pad_err, kErrorOk);

  size_t i = 0;
  for (size_t j = 0; launder32(j) < kMldsa87CTildeWords; ++j, ++i) {
    c_tilde_prime[i] ^= sig->data[j] ^ kMldsaShares[i];
  }
  HARDENED_CHECK_EQ(i, kMldsa87CTildeWords);

  uint32_t pad = ((const uint8_t *)sig->data)[kSigverifyMldsa87SigBytes];
  uint32_t diff = (launder32(ok1) ^ kMldsa87StatusOk) |
                  (launder32(ok2) ^ kMldsa87StatusOk) | launder32(pad);
  uint32_t flash_exec_mldsa = 0;
  for (--i; launder32(i) < kMldsa87CTildeWords; --i) {
    diff |= c_tilde_prime[i] ^ kMldsaShares[i];
    diff |= ~diff + 1;
    diff |= ~(diff >> 31) + 1;
    flash_exec_mldsa ^= c_tilde_prime[i];
    flash_exec_mldsa |= diff;
  }
  HARDENED_CHECK_EQ(i, SIZE_MAX);

  rom_error_t res = sigverify_mldsa87_success_to_ok(flash_exec_mldsa);
  if (launder32(ok1) != kMldsa87StatusOk ||
      launder32(ok2) != kMldsa87StatusOk || launder32(diff) != 0 ||
      launder32(res) != kErrorOk) {
    *flash_exec ^= UINT32_MAX;
    return kErrorSigverifyBadMldsaSignature;
  }
  HARDENED_CHECK_EQ(ok1, kMldsa87StatusOk);
  HARDENED_CHECK_EQ(ok2, kMldsa87StatusOk);
  HARDENED_CHECK_EQ(diff, 0);
  HARDENED_CHECK_EQ(res, kErrorOk);

  *flash_exec ^= flash_exec_mldsa;
  return res;
}

rom_error_t sigverify_mldsa87_verify(const sigverify_mldsa87_key_t *key,
                                     const sigverify_mldsa87_signature_t *sig,
                                     const uint32_t *mu, uint32_t *flash_exec) {
  if (flash_exec == NULL) {
    return kErrorSigverifyBadMldsaSignature;
  }
  rom_error_t err = sigverify_mldsa87_verify_start(key, sig, mu);
  if (launder32(err) != kErrorOk) {
    *flash_exec ^= UINT32_MAX;
    return err;
  }
  HARDENED_CHECK_EQ(err, kErrorOk);
  return sigverify_mldsa87_verify_finish(sig, flash_exec);
}

// Extern declaration for the inline helper in mldsa_verify.h.
extern uint32_t sigverify_mldsa87_success_to_ok(uint32_t v);
