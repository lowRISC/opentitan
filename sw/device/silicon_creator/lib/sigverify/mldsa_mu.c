// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/silicon_creator/lib/sigverify/mldsa_mu.h"

#include "sw/device/lib/base/hardened.h"
#include "sw/device/silicon_creator/lib/drivers/kmac.h"

/**
 * Drains KMAC out of `SHA3_ABSORB` back to Idle on error paths and returns
 * `err`.
 */
static rom_error_t recover_kmac(rom_error_t err) {
  kmac_shake256_abort_if_absorbing();
  return err;
}

rom_error_t mldsa_mu_init(const uint32_t *tr) {
  if (tr == NULL) {
    return kErrorSigverifyBadMldsaKey;
  }
  HARDENED_CHECK_LE(kSigverifyMldsa87ImageContextSize, UINT8_MAX);
  rom_error_t err = kmac_shake256_configure();
  if (launder32(err) != kErrorOk) {
    return recover_kmac(err);
  }
  err = kmac_shake256_start();
  if (launder32(err) != kErrorOk) {
    return recover_kmac(err);
  }
  kmac_shake256_absorb_words(tr, kMldsa87TrWords);

  // FIPS 204 §6.2 Pure mode: 0x00 || len(ctx) || ctx (empty context).
  const uint8_t domain_and_len[2] = {
      0x00,
      (uint8_t)kSigverifyMldsa87ImageContextSize,
  };
  kmac_shake256_absorb(domain_and_len, sizeof(domain_and_len));
  if (kSigverifyMldsa87ImageContextSize > 0) {
    kmac_shake256_absorb(kSigverifyMldsa87ImageContext,
                         kSigverifyMldsa87ImageContextSize);
  }
  return kErrorOk;
}

rom_error_t mldsa_mu_update(const void *data, size_t len) {
  if (len == 0) {
    return kErrorOk;
  }
  if (data == NULL) {
    return recover_kmac(kErrorSigverifyBadMldsaSignature);
  }
  kmac_shake256_absorb((const uint8_t *)data, len);
  return kErrorOk;
}

rom_error_t mldsa_mu_final(uint32_t *mu) {
  if (mu == NULL) {
    return recover_kmac(kErrorSigverifyBadMldsaSignature);
  }
  kmac_shake256_squeeze_start();
  rom_error_t err = kmac_shake256_squeeze_end(mu, kMldsa87MuWords);
  if (launder32(err) != kErrorOk) {
    return recover_kmac(err);
  }
  HARDENED_CHECK_EQ(err, kErrorOk);
  return kErrorOk;
}

rom_error_t mldsa_compute_mu(const uint32_t *tr, const void *msg_prefix_1,
                             size_t msg_prefix_1_len, const void *msg_prefix_2,
                             size_t msg_prefix_2_len, const void *msg,
                             size_t msg_len, uint32_t *mu) {
  HARDENED_RETURN_IF_ERROR(mldsa_mu_init(tr));
  HARDENED_RETURN_IF_ERROR(mldsa_mu_update(msg_prefix_1, msg_prefix_1_len));
  HARDENED_RETURN_IF_ERROR(mldsa_mu_update(msg_prefix_2, msg_prefix_2_len));
  HARDENED_RETURN_IF_ERROR(mldsa_mu_update(msg, msg_len));
  return mldsa_mu_final(mu);
}
