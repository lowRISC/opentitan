// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/silicon_creator/lib/sigverify/mldsa_mu.h"

#include "sw/device/lib/base/hardened.h"
#include "sw/device/silicon_creator/lib/drivers/kmac.h"

rom_error_t mldsa87_compute_tr(const sigverify_mldsa87_key_t *key,
                               uint32_t *tr) {
  if (key == NULL || tr == NULL) {
    return kErrorSigverifyBadMldsaKey;
  }
  HARDENED_RETURN_IF_ERROR(kmac_shake256_configure());
  HARDENED_RETURN_IF_ERROR(kmac_shake256_start());
  kmac_shake256_absorb_words(key->data, kSigverifyMldsa87PkWords);
  kmac_shake256_squeeze_start();
  return kmac_shake256_squeeze_end(tr, kMldsa87TrWords);
}

rom_error_t mldsa87_mu_init(const uint32_t *tr) {
  if (tr == NULL) {
    return kErrorSigverifyBadMldsaKey;
  }
  HARDENED_CHECK_LE(kSigverifyMldsa87ImageContextSize, UINT8_MAX);
  HARDENED_RETURN_IF_ERROR(kmac_shake256_configure());
  HARDENED_RETURN_IF_ERROR(kmac_shake256_start());
  kmac_shake256_absorb_words(tr, kMldsa87TrWords);

  // FIPS 204 §5.3 / §6.3 Pure mode: 0x00 || len(ctx) || ctx.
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

rom_error_t mldsa87_mu_update(const void *data, size_t len) {
  if (len == 0) {
    return kErrorOk;
  }
  if (data == NULL) {
    kmac_shake256_abort();
    return kErrorSigverifyBadMldsaSignature;
  }
  kmac_shake256_absorb((const uint8_t *)data, len);
  return kErrorOk;
}

rom_error_t mldsa87_mu_final(uint32_t *mu) {
  if (mu == NULL) {
    kmac_shake256_abort();
    return kErrorSigverifyBadMldsaSignature;
  }
  kmac_shake256_squeeze_start();
  return kmac_shake256_squeeze_end(mu, kMldsa87MuWords);
}

rom_error_t mldsa87_compute_mu(const uint32_t *tr, const void *msg_prefix_1,
                               size_t msg_prefix_1_len,
                               const void *msg_prefix_2,
                               size_t msg_prefix_2_len, const void *msg,
                               size_t msg_len, uint32_t *mu) {
  if (tr == NULL) {
    return kErrorSigverifyBadMldsaKey;
  }
  if ((msg_prefix_1 == NULL && msg_prefix_1_len > 0) ||
      (msg_prefix_2 == NULL && msg_prefix_2_len > 0) ||
      (msg == NULL && msg_len > 0) || mu == NULL) {
    return kErrorSigverifyBadMldsaSignature;
  }
  HARDENED_RETURN_IF_ERROR(mldsa87_mu_init(tr));
  HARDENED_RETURN_IF_ERROR(mldsa87_mu_update(msg_prefix_1, msg_prefix_1_len));
  HARDENED_RETURN_IF_ERROR(mldsa87_mu_update(msg_prefix_2, msg_prefix_2_len));
  HARDENED_RETURN_IF_ERROR(mldsa87_mu_update(msg, msg_len));
  return mldsa87_mu_final(mu);
}
