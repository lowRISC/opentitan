// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/silicon_creator/lib/sigverify/mldsa_commitment.h"

#include "sw/device/lib/base/hardened.h"
#include "sw/device/silicon_creator/lib/drivers/hmac.h"
#include "sw/device/silicon_creator/lib/error.h"

const uint8_t kSigverifyRootCommitmentDomain[kSigverifyCommitmentDomainBytes] =
    {
        'O', 'T', '-', 'R', 'O', 'O', 'T', '-', 'v', '1', 0x00, 0x00,
};

const uint8_t kSigverifyAppkCommitmentDomain[kSigverifyCommitmentDomainBytes] =
    {
        'O', 'T', '-', 'A', 'P', 'P', 'K', '-', 'v', '1', 0x00, 0x00,
};

rom_error_t sigverify_mldsa87_compute_commitment(
    const uint8_t domain[kSigverifyCommitmentDomainBytes], uint32_t alg_id,
    const sigverify_mldsa87_key_t *mldsa_pk, const sigverify_spx_key_t *spx_pk,
    hmac_sha384_digest_t *digest) {
  if (domain == NULL || mldsa_pk == NULL || digest == NULL) {
    return kErrorSigverifyBadMldsaKey;
  }

  switch (launder32(alg_id)) {
    case kSigverifyMldsa87AlgOnly:
      HARDENED_CHECK_EQ(alg_id, kSigverifyMldsa87AlgOnly);
      if (spx_pk != NULL) {
        return kErrorSigverifyBadMldsaKey;
      }
      hmac_sha384_init();
      hmac_sha384_update(domain, kSigverifyCommitmentDomainBytes);
      hmac_sha384_update(&alg_id, sizeof(alg_id));
      hmac_sha384_update_words(mldsa_pk->data, kSigverifyMldsa87PkWords);
      hmac_sha384_process();
      hmac_sha384_final(digest);
      return kErrorOk;

    case kSigverifyMldsa87AlgHybrid:
      HARDENED_CHECK_EQ(alg_id, kSigverifyMldsa87AlgHybrid);
      if (spx_pk == NULL) {
        return kErrorSigverifyBadSpxKey;
      }
      hmac_sha384_init();
      hmac_sha384_update(domain, kSigverifyCommitmentDomainBytes);
      hmac_sha384_update(&alg_id, sizeof(alg_id));
      hmac_sha384_update_words(mldsa_pk->data, kSigverifyMldsa87PkWords);
      hmac_sha384_update_words(spx_pk->data, kSigverifySpxKeyNumWords);
      hmac_sha384_process();
      hmac_sha384_final(digest);
      return kErrorOk;

    default:
      return kErrorSigverifyBadMldsaKey;
  }
}
