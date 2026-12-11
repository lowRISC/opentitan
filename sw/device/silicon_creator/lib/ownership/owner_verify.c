// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/silicon_creator/lib/ownership/owner_verify.h"

#include <stdint.h>

#include "sw/device/lib/base/hardened.h"
#include "sw/device/lib/base/hardened_memory.h"
#include "sw/device/silicon_creator/lib/base/util.h"
#include "sw/device/silicon_creator/lib/drivers/rnd.h"
#include "sw/device/silicon_creator/lib/error.h"
#include "sw/device/silicon_creator/lib/sigverify/ecdsa_p256_key.h"
#include "sw/device/silicon_creator/lib/sigverify/flash_exec.h"
#include "sw/device/silicon_creator/lib/sigverify/mldsa87_key.h"
#include "sw/device/silicon_creator/lib/sigverify/mldsa_commitment.h"
#include "sw/device/silicon_creator/lib/sigverify/mldsa_mu.h"
#include "sw/device/silicon_creator/lib/sigverify/mldsa_verify.h"
#include "sw/device/silicon_creator/lib/sigverify/sigverify.h"
#include "sw/device/silicon_creator/lib/sigverify/sphincsplus/verify.h"
#include "sw/device/silicon_creator/lib/sigverify/spx_verify.h"

static_assert((uint32_t)kOwnershipKeyAlgMldsa87Only ==
                  (uint32_t)kSigverifyMldsa87AlgOnly,
              "Mismatched ML-DSA-87-only algorithm ID.");
static_assert((uint32_t)kOwnershipKeyAlgMldsa87Hybrid ==
                  (uint32_t)kSigverifyMldsa87AlgHybrid,
              "Mismatched ML-DSA-87 hybrid algorithm ID.");

// A version of spx_verify that is tailored to ROM_EXT use cases.
// In particular:
//   - We don't care about the OTP setting for SPX+ in the ROM_EXT.
//   - We don't care about flash_exec in the ROM_EXT.
//   - We have a different series of algorithm identifier values to accommodate
//     hybrid signature schemes.
OT_WARN_UNUSED_RESULT
static rom_error_t owner_spx_verify(
    uint32_t key_alg, const sigverify_spx_key_t *key,
    const sigverify_spx_signature_t *signature, const void *msg_prefix_1,
    size_t msg_prefix_1_len, const void *msg_prefix_2, size_t msg_prefix_2_len,
    const void *msg, size_t msg_len, hmac_digest_t digest,
    uint32_t *flash_exec) {
  if (signature == NULL) {
    return kErrorSigverifySpxNotFound;
  }
  /*
   * Shares for producing kErrorOk if SPHINCS+ verification succeeds.  The first
   * three shares are generated using the `sparse-fsm-encode` script while the
   * last share is
   * `kErrorOk ^ shares[0] ^ ... ^ shares[2]`.
   *
   * Encoding generated with:
   * $ ./util/design/sparse-fsm-encode.py -d 5 -m 3 -n 32 \
   *     -s 1069420 --language=c
   *
   * Minimum Hamming distance: 14
   * Maximum Hamming distance: 20
   * Minimum Hamming weight: 14
   * Maximum Hamming weight: 16
   */

  const uint32_t shares[] = {
      0x11deb806,
      0x06457f69,
      0x647f10c4,
      0x73e4d092,
  };

  sigverify_spx_root_t actual_root;
  sigverify_spx_root_t expected_root;
  spx_public_key_root(key->data, expected_root.data);
  uint32_t i;
  for (i = 0; launder32(i) < kSigverifySpxRootNumWords; ++i) {
    expected_root.data[i] ^= shares[i];
  }

  switch (key_alg) {
    case kOwnershipKeyAlgSpxPure:
    case kOwnershipKeyAlgHybridSpxPure:
      HARDENED_RETURN_IF_ERROR(spx_verify(
          signature->data, kSpxVerifyPureDomainSep, kSpxVerifyPureDomainSepSize,
          msg_prefix_1, msg_prefix_1_len, msg_prefix_2, msg_prefix_2_len, msg,
          msg_len, key->data, actual_root.data));
      break;

    case kOwnershipKeyAlgSpxPrehash:
    case kOwnershipKeyAlgHybridSpxPrehash:
      util_reverse_bytes(digest.digest, sizeof(digest.digest));
      HARDENED_RETURN_IF_ERROR(
          spx_verify(signature->data, kSpxVerifyPrehashDomainSep,
                     kSpxVerifyPrehashDomainSepSize,
                     /*msg_prefix_2=*/NULL, /*msg_prefix_2_len=*/0,
                     /*msg_prefix_3=*/NULL, /*msg_prefix_3_len=*/0,
                     (unsigned char *)digest.digest, sizeof(digest.digest),
                     key->data, actual_root.data));
      break;
    default:
      return kErrorSigverifyBadSpxConfig;
  }
  uint32_t result = 0;
  uint32_t diff = 0;
  *flash_exec = kErrorOk ^ kSigverifySpxSuccess;
  for (--i; launder32(i) < kSigverifySpxRootNumWords; --i) {
    uint32_t val = expected_root.data[i] ^ actual_root.data[i];
    diff |= val ^ shares[i];
    diff |= ~diff + 1;          // Set upper bits to 1 if not 0, no change o/w.
    diff |= ~(diff >> 31) + 1;  // Set all 1s if MSB is set, no change o/w.
    result ^= val;
    result |= diff;

    *flash_exec ^= val;
    *flash_exec |= diff;
  }
  HARDENED_CHECK_EQ(i, SIZE_MAX);
  if (result != kErrorOk) {
    return kErrorSigverifyBadSpxSignature;
  }
  return result;
}

rom_error_t owner_verify(uint32_t key_alg, const owner_keydata_t *key,
                         const ecdsa_p256_signature_t *ecdsa_sig,
                         const sigverify_spx_signature_t *spx_sig,
                         const void *msg_prefix_1, size_t msg_prefix_1_len,
                         const void *msg_prefix_2, size_t msg_prefix_2_len,
                         const void *msg, size_t msg_len,
                         const hmac_digest_t *digest, uint32_t *flash_exec) {
  hardened_bool_t use_ecdsa = kHardenedBoolFalse;
  hardened_bool_t use_spx = kHardenedBoolFalse;
  switch (launder32(key_alg)) {
    case kOwnershipKeyAlgEcdsaP256:
      HARDENED_CHECK_EQ(key_alg, kOwnershipKeyAlgEcdsaP256);
      use_ecdsa = kHardenedBoolTrue;
      break;
    case kOwnershipKeyAlgSpxPure:
    case kOwnershipKeyAlgSpxPrehash:
      use_spx = kHardenedBoolTrue;
      break;
    case kOwnershipKeyAlgHybridSpxPure:
    case kOwnershipKeyAlgHybridSpxPrehash:
      use_ecdsa = kHardenedBoolTrue;
      use_spx = kHardenedBoolTrue;
      break;
    default:
      return kErrorOwnershipInvalidAlgorithm;
  }

  uint32_t ec_flash_exec = 0;
  uint32_t spx_flash_exec = 0;
  rom_error_t ecdsa = kErrorOwnershipInvalidAlgorithm;
  rom_error_t spx = kErrorOwnershipInvalidAlgorithm;

  // Start an ECDSA verify on OTBN (if requested by the key_alg).
  if (launder32(use_ecdsa) == kHardenedBoolTrue) {
    HARDENED_CHECK_EQ(use_ecdsa, kHardenedBoolTrue);
    HARDENED_RETURN_IF_ERROR(sigverify_ecdsa_p256_start(
        ecdsa_sig,
        use_spx == kHardenedBoolTrue ? &key->hybrid.ecdsa : &key->ecdsa,
        digest));
  }

  // While ECDSA verify is running in OTBN, compute the SPX verify on Ibex.
  if (launder32(use_spx) == kHardenedBoolTrue) {
    HARDENED_CHECK_EQ(use_spx, kHardenedBoolTrue);
    spx = owner_spx_verify(
        key_alg, use_ecdsa == kHardenedBoolTrue ? &key->hybrid.spx : &key->spx,
        spx_sig, msg_prefix_1, msg_prefix_1_len, msg_prefix_2, msg_prefix_2_len,
        msg, msg_len, *digest, &spx_flash_exec);
  } else {
    HARDENED_CHECK_EQ(use_spx, kHardenedBoolFalse);
    HARDENED_CHECK_EQ(use_ecdsa, kHardenedBoolTrue);
    HARDENED_CHECK_EQ(key_alg, kOwnershipKeyAlgEcdsaP256);
    spx = kErrorOk;
    spx_flash_exec = kSigverifySpxSuccess;
  }

  // ECDSA should be finished. Poll for completion and get the result.
  if (launder32(use_ecdsa) == kHardenedBoolTrue) {
    HARDENED_CHECK_EQ(use_ecdsa, kHardenedBoolTrue);
    ecdsa = sigverify_ecdsa_p256_finish(ecdsa_sig, &ec_flash_exec);
  } else {
    HARDENED_CHECK_EQ(use_ecdsa, kHardenedBoolFalse);
    HARDENED_CHECK_EQ(use_spx, kHardenedBoolTrue);
    if (launder32(key_alg) == kOwnershipKeyAlgSpxPure) {
      HARDENED_CHECK_EQ(key_alg, kOwnershipKeyAlgSpxPure);
    } else {
      HARDENED_CHECK_EQ(key_alg, kOwnershipKeyAlgSpxPrehash);
    }
    ecdsa = kErrorOk;
    ec_flash_exec = kSigverifyEcdsaSuccess;
  }
  HARDENED_RETURN_IF_ERROR(spx);
  HARDENED_RETURN_IF_ERROR(ecdsa);
  if (flash_exec) {
    *flash_exec = ec_flash_exec ^ spx_flash_exec;
  }
  // Both values should be kErrorOk. Mix them and return the result.
  return (rom_error_t)((spx + ecdsa) >> 1);
}

enum {
  // Two shares whose XOR equals `kSigverifySpxSuccess` (0x8d6c8c17), used to
  // reconstruct the ML-DSA-only second boot-token share from the hardened
  // `OT-APPK-v1` commitment and algorithm checks rather than a bare constant.
  kAppkMldsaOnlyShareAlg = 0x52a3c749u,
  kAppkMldsaOnlyShareCommitment = kSigverifySpxSuccess ^ kAppkMldsaOnlyShareAlg,
};

OT_WARN_UNUSED_RESULT
static rom_error_t verify_appk_commitment_and_compute_mu(
    uint32_t key_alg, const sigverify_mldsa87_key_t *mldsa_pk,
    const sigverify_spx_key_t *spx_pk,
    const sigverify_mldsa87_key_digest_t *expected_commitment,
    const void *msg_prefix_1, size_t msg_prefix_1_len, const void *msg_prefix_2,
    size_t msg_prefix_2_len, const void *msg, size_t msg_len,
    uint32_t mu[kMldsa87MuWords], uint32_t *second_share_out) {
  hmac_sha384_digest_t computed;
  uint32_t i = 0;
  for (; launder32(i) < kSigverifyMldsa87KeyDigestWords; ++i) {
    computed.digest[i] = launder32(~expected_commitment->digest[i]);
  }
  HARDENED_CHECK_EQ(i, kSigverifyMldsa87KeyDigestWords);

  rom_error_t err = sigverify_mldsa87_compute_commitment(
      kSigverifyAppkCommitmentDomain, key_alg, mldsa_pk, spx_pk, &computed);
  if (launder32(err) != kErrorOk) {
    hardened_memshred(computed.digest, kSigverifyMldsa87KeyDigestWords);
    return err;
  }
  HARDENED_CHECK_EQ(err, kErrorOk);

  if (launder32(hardened_memeq(computed.digest, expected_commitment->digest,
                               kSigverifyMldsa87KeyDigestWords)) !=
      kHardenedBoolTrue) {
    hardened_memshred(computed.digest, kSigverifyMldsa87KeyDigestWords);
    return kErrorSigverifyBadMldsaKey;
  }
  HARDENED_CHECK_EQ(hardened_memeq(computed.digest, expected_commitment->digest,
                                   kSigverifyMldsa87KeyDigestWords),
                    kHardenedBoolTrue);

  if (second_share_out != NULL) {
    uint32_t diff = 0;
    for (i = 0; launder32(i) < kSigverifyMldsa87KeyDigestWords; ++i) {
      diff |= computed.digest[i] ^ expected_commitment->digest[i];
    }
    HARDENED_CHECK_EQ(i, kSigverifyMldsa87KeyDigestWords);
    diff |= ~diff + 1;
    diff |= ~(diff >> 31) + 1;
    uint32_t alg_share =
        launder32((launder32(key_alg) ^ kOwnershipKeyAlgMldsa87Only) ^
                  kAppkMldsaOnlyShareAlg);
    *second_share_out =
        (alg_share ^ launder32(kAppkMldsaOnlyShareCommitment)) | diff;
  }

  hardened_memshred(computed.digest, kSigverifyMldsa87KeyDigestWords);

  uint32_t tr[kMldsa87TrWords];
  HARDENED_RETURN_IF_ERROR(mldsa87_compute_tr(mldsa_pk, tr));
  err = mldsa87_compute_mu(tr, msg_prefix_1, msg_prefix_1_len, msg_prefix_2,
                           msg_prefix_2_len, msg, msg_len, mu);
  hardened_memshred(tr, kMldsa87TrWords);
  return err;
}

static void compute_message_sha384(const void *msg_prefix_1,
                                   size_t msg_prefix_1_len,
                                   const void *msg_prefix_2,
                                   size_t msg_prefix_2_len, const void *msg,
                                   size_t msg_len,
                                   hmac_sha384_digest_t *digest) {
  hmac_sha384_init();
  if (msg_prefix_1 != NULL && msg_prefix_1_len > 0) {
    hmac_sha384_update(msg_prefix_1, msg_prefix_1_len);
  }
  if (msg_prefix_2 != NULL && msg_prefix_2_len > 0) {
    hmac_sha384_update(msg_prefix_2, msg_prefix_2_len);
  }
  if (msg != NULL && msg_len > 0) {
    hmac_sha384_update(msg, msg_len);
  }
  hmac_sha384_process();
  hmac_sha384_final(digest);
}

rom_error_t owner_verify_app(const owner_application_key_t *app_key,
                             const ecdsa_p256_signature_t *ecdsa_sig,
                             const sigverify_spx_key_t *spx_pk,
                             const sigverify_spx_signature_t *spx_sig,
                             const sigverify_mldsa87_key_t *mldsa_pk,
                             const sigverify_mldsa87_signature_t *mldsa_sig,
                             const void *msg_prefix_1, size_t msg_prefix_1_len,
                             const void *msg_prefix_2, size_t msg_prefix_2_len,
                             const void *msg, size_t msg_len,
                             const hmac_digest_t *digest,
                             uint32_t *flash_exec) {
  if (flash_exec != NULL) {
    *flash_exec = 0;
  }
  if (app_key == NULL) {
    return kErrorOwnershipInvalidAlgorithm;
  }

  uint32_t key_alg = app_key->key_alg;
  switch (launder32(key_alg)) {
    case kOwnershipKeyAlgEcdsaP256:
    case kOwnershipKeyAlgHybridSpxPure:
    case kOwnershipKeyAlgHybridSpxPrehash:
      if (digest == NULL || mldsa_pk != NULL || mldsa_sig != NULL) {
        return kErrorOwnershipInvalidAlgorithm;
      }
      return owner_verify(key_alg, &app_key->data, ecdsa_sig, spx_sig,
                          msg_prefix_1, msg_prefix_1_len, msg_prefix_2,
                          msg_prefix_2_len, msg, msg_len, digest, flash_exec);

    case kOwnershipKeyAlgMldsa87Only: {
      uint32_t reloaded_alg =
          ((const owner_application_key_t *)launderw((uintptr_t)app_key))
              ->key_alg;
      HARDENED_CHECK_EQ(reloaded_alg, kOwnershipKeyAlgMldsa87Only);
      if (spx_pk != NULL || spx_sig != NULL) {
        return kErrorOwnershipInvalidAlgorithm;
      }
      if (mldsa_pk == NULL || mldsa_sig == NULL) {
        return kErrorSigverifyMldsaNotFound;
      }
      uint32_t mu[kMldsa87MuWords];
      uint32_t second_share = 0;
      rom_error_t err = verify_appk_commitment_and_compute_mu(
          reloaded_alg, mldsa_pk, /*spx_pk=*/NULL, &app_key->data.commitment,
          msg_prefix_1, msg_prefix_1_len, msg_prefix_2, msg_prefix_2_len, msg,
          msg_len, mu, &second_share);
      if (launder32(err) != kErrorOk) {
        hardened_memshred(mu, kMldsa87MuWords);
        return err;
      }
      HARDENED_CHECK_EQ(err, kErrorOk);

      uint32_t mldsa_flash_exec = 0;
      err = sigverify_mldsa87_verify(mldsa_pk, mldsa_sig, mu,
                                     /*double_verify=*/kHardenedBoolTrue,
                                     &mldsa_flash_exec);
      hardened_memshred(mu, kMldsa87MuWords);
      HARDENED_RETURN_IF_ERROR(err);

      uint32_t exec = mldsa_flash_exec ^ second_share;
      HARDENED_CHECK_EQ(exec, kSigverifyFlashExec);
      if (flash_exec != NULL) {
        *flash_exec = exec;
      }
      return kErrorOk;
    }

    case kOwnershipKeyAlgMldsa87Hybrid: {
      uint32_t reloaded_alg =
          ((const owner_application_key_t *)launderw((uintptr_t)app_key))
              ->key_alg;
      HARDENED_CHECK_EQ(reloaded_alg, kOwnershipKeyAlgMldsa87Hybrid);
      if (mldsa_pk == NULL || mldsa_sig == NULL) {
        return kErrorSigverifyMldsaNotFound;
      }
      if (spx_pk == NULL || spx_sig == NULL) {
        return kErrorSigverifySpxNotFound;
      }
      uint32_t mu[kMldsa87MuWords];
      rom_error_t err = verify_appk_commitment_and_compute_mu(
          reloaded_alg, mldsa_pk, spx_pk, &app_key->data.commitment,
          msg_prefix_1, msg_prefix_1_len, msg_prefix_2, msg_prefix_2_len, msg,
          msg_len, mu, /*second_share_out=*/NULL);
      if (launder32(err) != kErrorOk) {
        hardened_memshred(mu, kMldsa87MuWords);
        return err;
      }
      HARDENED_CHECK_EQ(err, kErrorOk);

      hmac_sha384_digest_t sha384_digest;
      compute_message_sha384(msg_prefix_1, msg_prefix_1_len, msg_prefix_2,
                             msg_prefix_2_len, msg, msg_len, &sha384_digest);

      uint32_t mldsa_flash_exec = 0;
      uint32_t spx_flash_exec = 0;
      if (rnd_uint32() < 0x80000000) {
        err = sigverify_mldsa87_verify(mldsa_pk, mldsa_sig, mu,
                                       /*double_verify=*/kHardenedBoolFalse,
                                       &mldsa_flash_exec);
        hardened_memshred(mu, kMldsa87MuWords);
        if (launder32(err) != kErrorOk) {
          hardened_memshred(sha384_digest.digest, kHmacSha384DigestNumWords);
          return err;
        }
        HARDENED_CHECK_EQ(err, kErrorOk);
        err = sigverify_spx_verify_prehash_sha384(
            spx_sig, spx_pk, &sha384_digest, &spx_flash_exec);
        hardened_memshred(sha384_digest.digest, kHmacSha384DigestNumWords);
        HARDENED_RETURN_IF_ERROR(err);
      } else {
        err = sigverify_spx_verify_prehash_sha384(
            spx_sig, spx_pk, &sha384_digest, &spx_flash_exec);
        hardened_memshred(sha384_digest.digest, kHmacSha384DigestNumWords);
        if (launder32(err) != kErrorOk) {
          hardened_memshred(mu, kMldsa87MuWords);
          return err;
        }
        HARDENED_CHECK_EQ(err, kErrorOk);
        err = sigverify_mldsa87_verify(mldsa_pk, mldsa_sig, mu,
                                       /*double_verify=*/kHardenedBoolFalse,
                                       &mldsa_flash_exec);
        hardened_memshred(mu, kMldsa87MuWords);
        HARDENED_RETURN_IF_ERROR(err);
      }
      uint32_t exec = mldsa_flash_exec ^ spx_flash_exec;
      HARDENED_CHECK_EQ(exec, kSigverifyFlashExec);
      if (flash_exec != NULL) {
        *flash_exec = exec;
      }
      return kErrorOk;
    }

    default:
      return kErrorOwnershipInvalidAlgorithm;
  }
}
