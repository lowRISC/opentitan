// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/silicon_creator/rom_ext/rom_ext_verify.h"

#include <string.h>

#include "sw/device/lib/base/hardened.h"
#include "sw/device/silicon_creator/lib/base/boot_measurements.h"
#include "sw/device/silicon_creator/lib/base/chip.h"
#include "sw/device/silicon_creator/lib/boot_data.h"
#include "sw/device/silicon_creator/lib/dbg_print.h"
#include "sw/device/silicon_creator/lib/delegation.h"
#include "sw/device/silicon_creator/lib/drivers/hmac.h"
#include "sw/device/silicon_creator/lib/drivers/rnd.h"
#include "sw/device/silicon_creator/lib/error.h"
#include "sw/device/silicon_creator/lib/manifest.h"
#include "sw/device/silicon_creator/lib/ownership/isfb.h"
#include "sw/device/silicon_creator/lib/ownership/owner_block.h"
#include "sw/device/silicon_creator/lib/ownership/owner_verify.h"
#include "sw/device/silicon_creator/lib/sigverify/ecdsa_p256_key.h"
#include "sw/device/silicon_creator/lib/sigverify/flash_exec.h"
#include "sw/device/silicon_creator/lib/sigverify/spx_key.h"
#include "sw/device/silicon_creator/lib/sigverify/usage_constraints.h"
#include "sw/device/silicon_creator/rom_ext/rom_ext_boot_policy.h"

/**
 * Runs ISFB checks if an ISFB configuration and manifest extension are present.
 */
OT_WARN_UNUSED_RESULT
static rom_error_t check_isfb(const manifest_t *manifest,
                              owner_config_t *owner_config,
                              uint32_t *isfb_check_count) {
  if ((hardened_bool_t)owner_config->isfb != kHardenedBoolFalse) {
    const manifest_ext_isfb_t *ext_isfb;
    rom_error_t error = manifest_ext_get_isfb(manifest, &ext_isfb);
    if (error == kErrorOk) {
      *isfb_check_count = kHardenedBoolFalse;
      RETURN_IF_ERROR(
          isfb_boot_request_process(ext_isfb, owner_config, isfb_check_count));
      // The previous function returns `kErrorOwnershipISFBFailed` if the strike
      // check or product expression check fails. The following check is to
      // detect any faults.
      HARDENED_CHECK_EQ(*isfb_check_count, isfb_expected_count_get(ext_isfb));
    } else {
      HARDENED_CHECK_NE(error, kErrorOk);
    }
  }
  return kErrorOk;
}

/**
 * Computes the BL0 payload measurement into `boot_measurements.bl0` and returns
 * the hardware-evaluated usage constraints, signed digest region, and SHA-256
 * digest.
 */
OT_NOINLINE
static void measure_bl0_payload(
    const manifest_t *manifest, uint32_t selector_bits,
    manifest_usage_constraints_t *usage_constraints_from_hw,
    manifest_digest_region_t *digest_region, hmac_digest_t *act_digest) {
  memset(boot_measurements.bl0.data, (int)rnd_uint32(),
         sizeof(boot_measurements.bl0.data));

  hmac_sha256_init();
  sigverify_usage_constraints_get(selector_bits, usage_constraints_from_hw);
  hmac_sha256_update(usage_constraints_from_hw,
                     sizeof(*usage_constraints_from_hw));
  *digest_region = manifest_digest_region_get(manifest);
  hmac_sha256_update(digest_region->start, digest_region->length);
  // TODO(#19596): add owner configuration block to measurement.
  hmac_sha256_process();
  hmac_sha256_final(act_digest);

  static_assert(sizeof(boot_measurements.bl0) == sizeof(*act_digest),
                "Unexpected BL0 digest size.");
  memcpy(&boot_measurements.bl0, act_digest, sizeof(boot_measurements.bl0));
}

#if OT_ROM_EXT_DELEGATION_ENABLE
/**
 * Domain-separation prefixes for Bit 13 (`allow_production_attestation == 0`)
 * sandboxed KeyMgr sealing and DICE attestation derivation (Decision D6).
 */
static const uint8_t kDelegationSealRestrictedPrefix[32] = {
    'O', 'T', '-', 'D', 'L', 'G', '-', 'S', 'E', 'A', 'L',
    '-', 'R', 'E', 'S', 'T', 'R', 'I', 'C', 'T', 'E', 'D',
    '-', 'v', '1', 0,   0,   0,   0,   0,   0,   0,
};

static const uint8_t kDelegationAttestRestrictedPrefix[32] = {
    'O', 'T', '-', 'D', 'L', 'G', '-', 'A', 'T', 'T', 'E',
    'S', 'T', '-', 'R', 'E', 'S', 'T', 'R', 'I', 'C', 'T',
    'E', 'D', '-', 'v', '1', 0,   0,   0,   0,   0,
};

static_assert(sizeof(kDelegationSealRestrictedPrefix) == 32,
              "Unexpected kDelegationSealRestrictedPrefix size.");
static_assert(sizeof(kDelegationAttestRestrictedPrefix) == 32,
              "Unexpected kDelegationAttestRestrictedPrefix size.");

/**
 * Volatile buffer scrubber to prevent dead-store elimination of local key and
 * certificate buffers in SRAM.
 */
OT_NOINLINE
static void scrub_buffer(void *buf, size_t len) {
  volatile uint8_t *p = (volatile uint8_t *)buf;
  for (size_t i = 0; i < len; ++i) {
    p[i] = 0;
  }
}

/**
 * Defense-in-depth check rejecting all-zero `r` or `s` components of an ECDSA
 * P-256 signature (zero empty-signature bypass in all lifecycle states).
 */
OT_WARN_UNUSED_RESULT
OT_NOINLINE
static hardened_bool_t is_ecdsa_sig_zero(const ecdsa_p256_signature_t *sig) {
  uint32_t r_or = 0;
  uint32_t s_or = 0;
  size_t i = 0;
  for (; launder32((uint32_t)i) < kEcdsaP256SignatureComponentWords; ++i) {
    r_or |= sig->r[i];
    s_or |= sig->s[i];
  }
  HARDENED_CHECK_EQ(i, kEcdsaP256SignatureComponentWords);
  if (launder32(r_or) == 0 || launder32(s_or) == 0) {
    return kHardenedBoolTrue;
  }
  HARDENED_CHECK_NE(r_or, 0);
  HARDENED_CHECK_NE(s_or, 0);
  return kHardenedBoolFalse;
}

/**
 * Verifies one ECDSA P-256 tier signature via `owner_verify()`, enforcing
 * zero empty-signature bypass and returning the deterministic ECDSA share.
 */
OT_WARN_UNUSED_RESULT
OT_NOINLINE
static rom_error_t verify_ecdsa_share(owner_keydata_t *verify_keydata,
                                      const ecdsa_p256_public_key_t *key,
                                      const ecdsa_p256_signature_t *sig,
                                      const hmac_digest_t *digest,
                                      uint32_t *ec_share_out) {
  hardened_bool_t sig_zero = is_ecdsa_sig_zero(sig);
  if (launder32(sig_zero) != kHardenedBoolFalse) {
    return kErrorSigverifyBadEcdsaSignature;
  }
  HARDENED_CHECK_EQ(sig_zero, kHardenedBoolFalse);

  memset(verify_keydata, 0, sizeof(*verify_keydata));
  verify_keydata->ecdsa = *key;

  uint32_t tier_exec = 0;
  rom_error_t err = owner_verify(
      kOwnershipKeyAlgEcdsaP256, verify_keydata, sig, /*spx_sig=*/NULL,
      /*msg_prefix_1=*/NULL, 0, /*msg_prefix_2=*/NULL, 0, /*msg=*/NULL, 0,
      digest, &tier_exec);
  uint32_t share = tier_exec ^ kDelegationSpxSuccess;
  if (launder32(err) != kErrorOk ||
      launder32(share) != kDelegationEcdsaSuccess) {
    return (err != kErrorOk) ? err : kErrorSigverifyBadEcdsaSignature;
  }
  HARDENED_CHECK_EQ(err, kErrorOk);
  HARDENED_CHECK_EQ(share, kDelegationEcdsaSuccess);
  *ec_share_out = share;
  return kErrorOk;
}

/**
 * Verifies one SPHINCS+ (Pure or Prehash) tier signature via `owner_verify()`
 * and returns the deterministic PQ share.
 */
OT_WARN_UNUSED_RESULT
OT_NOINLINE
static rom_error_t verify_spx_share(
    uint32_t spx_alg, owner_keydata_t *verify_keydata,
    const sigverify_spx_key_t *key, const sigverify_spx_signature_t *sig,
    const void *msg_prefix, size_t msg_prefix_len, const void *msg,
    size_t msg_len, const hmac_digest_t *digest, uint32_t *pq_share_out) {
  memset(verify_keydata, 0, sizeof(*verify_keydata));
  verify_keydata->spx = *key;

  uint32_t tier_exec = 0;
  rom_error_t err =
      owner_verify(spx_alg, verify_keydata, /*ecdsa_sig=*/NULL, sig, msg_prefix,
                   msg_prefix_len, /*msg_prefix_2=*/NULL, 0, msg, msg_len,
                   digest, &tier_exec);
  uint32_t share = tier_exec ^ kDelegationEcdsaSuccess;
  if (launder32(err) != kErrorOk || launder32(share) != kDelegationSpxSuccess) {
    return (err != kErrorOk) ? err : kErrorSigverifyBadSpxSignature;
  }
  HARDENED_CHECK_EQ(err, kErrorOk);
  HARDENED_CHECK_EQ(share, kDelegationSpxSuccess);
  *pq_share_out = share;
  return kErrorOk;
}

/**
 * Computes `SHA-256(prefix[32] || input[32])` for Bit 13 restricted KeyMgr
 * sealing and DICE attestation derivation (Decision D6).
 */
OT_NOINLINE
static void derive_restricted_binding(const uint8_t prefix[32],
                                      const void *input, void *out) {
  hmac_sha256_init();
  hmac_sha256_update(prefix, 32);
  hmac_sha256_update(input, sizeof(keymgr_dpe_binding_value_t));
  hmac_sha256_process();
  hmac_digest_t digest;
  hmac_sha256_final(&digest);
  memcpy(out, &digest, sizeof(keymgr_dpe_binding_value_t));
}

/**
 * Verifies a 1-tier or 2-tier delegated BL0 manifest according to the Base
 * Delegation RFC (ECDSA P-256 and Hybrid SPHINCS+ Pure/Prehash).
 */
OT_WARN_UNUSED_RESULT
OT_NOINLINE
static rom_error_t verify_delegated(
    const manifest_t *manifest, char slot_id, const boot_data_t *boot_data,
    const manifest_ext_delegation_chain_t *chain,
    const manifest_ext_delegation_chain_spx_t *chain_spx, uint32_t *flash_exec,
    owner_application_keyring_t *keyring, size_t *verify_key,
    owner_config_t *owner_config, uint32_t *isfb_check_count,
    rom_ext_delegation_info_t *delegation_info) {
  uint32_t cert_count = chain->cert_count;
  if (launder32(cert_count) == 0 ||
      launder32(cert_count) > kDelegationMaxDepth) {
    return kErrorDelegationBadDepth;
  }
  HARDENED_CHECK_GE(cert_count, 1);
  HARDENED_CHECK_LE(cert_count, kDelegationMaxDepth);

  // Copy bounded DLGC records (<= 504 B), delegate SPX public keys (<= 64 B),
  // and scratch buffers into a single contiguous SRAM struct to eliminate
  // TOCTOU and scrub atomically on exit.
  struct {
    manifest_ext_delegation_cert_t certs[kDelegationMaxDepth];
    sigverify_spx_key_t spx_keys[kDelegationMaxDepth];
    owner_keydata_t verify_keydata;
    uint8_t spx_preimage[kDelegationSpxPreimageMaxBytes];
    uint32_t eff_raw_diversifier[8];
  } scratch;
  memset(&scratch, 0, sizeof(scratch));
  memcpy(scratch.certs, chain->certs, cert_count * sizeof(scratch.certs[0]));

  rom_error_t err = kErrorDelegationBadSignature;

  // 1. Resolve Tier-0 Root Application Key from the Owner Keyring.
  err = owner_keyring_find_key(keyring, scratch.certs[0].issuer_key_id,
                               verify_key);
  if (launder32(err) != kErrorOk) {
    goto cleanup;
  }
  HARDENED_CHECK_EQ(err, kErrorOk);
  const owner_application_key_t *root_key = keyring->key[*verify_key];

  // 2. Enforce Root algorithm policy & Hybrid SPX presence (matches Direct Boot
  // `owner_verify.c`: SPX requirement is keyed strictly off
  // `root_key->key_alg`, independent of OTP `CREATOR_SW_CFG_SIGVERIFY_SPX_EN`).
  uint32_t root_alg = root_key->key_alg;
  hardened_bool_t is_hybrid = kHardenedBoolFalse;
  uint32_t spx_alg = 0;
  const manifest_ext_spx_signature_t *ext_spx_signature = NULL;

  switch (launder32(root_alg)) {
    case kOwnershipKeyAlgEcdsaP256:
      HARDENED_CHECK_EQ(root_alg, kOwnershipKeyAlgEcdsaP256);
      if (launder32(scratch.certs[0].delegate_key_alg) !=
              kOwnershipKeyAlgEcdsaP256 ||
          chain_spx != NULL) {
        err = kErrorDelegationBadAlgorithm;
        goto cleanup;
      }
      HARDENED_CHECK_EQ(scratch.certs[0].delegate_key_alg,
                        kOwnershipKeyAlgEcdsaP256);
      HARDENED_CHECK_EQ((uintptr_t)chain_spx, 0);
      is_hybrid = kHardenedBoolFalse;
      break;
    case kOwnershipKeyAlgHybridSpxPure:
      HARDENED_CHECK_EQ(root_alg, kOwnershipKeyAlgHybridSpxPure);
      is_hybrid = kHardenedBoolTrue;
      spx_alg = kOwnershipKeyAlgSpxPure;
      break;
    case kOwnershipKeyAlgHybridSpxPrehash:
      HARDENED_CHECK_EQ(root_alg, kOwnershipKeyAlgHybridSpxPrehash);
      is_hybrid = kHardenedBoolTrue;
      spx_alg = kOwnershipKeyAlgSpxPrehash;
      break;
    default:
      err = kErrorDelegationBadAlgorithm;
      goto cleanup;
  }

  if (launder32(is_hybrid) == kHardenedBoolTrue) {
    HARDENED_CHECK_EQ(is_hybrid, kHardenedBoolTrue);
    if (launder32(scratch.certs[0].delegate_key_alg) != root_alg) {
      err = kErrorDelegationBadAlgorithm;
      goto cleanup;
    }
    HARDENED_CHECK_EQ(scratch.certs[0].delegate_key_alg, root_alg);
    if (chain_spx == NULL) {
      err = kErrorManifestBadExtension;
      goto cleanup;
    }
    if (launder32(chain_spx->cert_count) != cert_count) {
      err = kErrorDelegationBadDepth;
      goto cleanup;
    }
    HARDENED_CHECK_EQ(chain_spx->cert_count, cert_count);
    // Copy bounded delegate SPX public keys (<= 64 B) into SRAM once to
    // eliminate repeated flash/NVM reads (C6-M1).
    size_t k = 0;
    for (; launder32((uint32_t)k) < cert_count; ++k) {
      scratch.spx_keys[k] = chain_spx->entries[k].delegate_spx_key;
    }
    HARDENED_CHECK_EQ(k, cert_count);
    // Payload SPX signature in entries[1], independent of entries[0] spx_key.
    err = manifest_ext_get_spx_signature(manifest, &ext_spx_signature);
    if (launder32(err) != kErrorOk) {
      goto cleanup;
    }
    HARDENED_CHECK_EQ(err, kErrorOk);
  } else {
    HARDENED_CHECK_EQ(is_hybrid, kHardenedBoolFalse);
  }

  // 3. Validate Tier-1 certificate structure and root_key -> cert1 domain
  // containment (C2-M3).
  uint32_t cert0_expected_type =
      (cert_count == 1) ? kCertTypeLeaf : kCertTypeIntermediate;
  err = delegation_validate_cert_structure(
      &scratch.certs[0], cert0_expected_type, CHIP_BL0_IDENTIFIER,
      /*allow_wildcard_domain=*/kHardenedBoolTrue);
  if (launder32(err) != kErrorOk) {
    goto cleanup;
  }
  HARDENED_CHECK_EQ(err, kErrorOk);

  err = delegation_check_domain_containment(
      root_key->key_domain, scratch.certs[0].constraints.key_domain);
  if (launder32(err) != kErrorOk) {
    goto cleanup;
  }
  HARDENED_CHECK_EQ(err, kErrorOk);

  // 4. For 2-tier chains, validate Tier-2 structure, issuer_key_id binding,
  // and strict monotonic policy containment.
  if (launder32(cert_count) == 2) {
    HARDENED_CHECK_EQ(cert_count, 2);
    err = delegation_validate_cert_structure(
        &scratch.certs[1], kCertTypeLeaf, CHIP_BL0_IDENTIFIER,
        /*allow_wildcard_domain=*/kHardenedBoolTrue);
    if (launder32(err) != kErrorOk) {
      goto cleanup;
    }
    HARDENED_CHECK_EQ(err, kErrorOk);

    uint32_t expected_t1_id =
        sigverify_ecdsa_p256_key_id_get(&scratch.certs[0].delegate_public_key);
    if (launder32(is_hybrid) == kHardenedBoolTrue) {
      HARDENED_CHECK_EQ(is_hybrid, kHardenedBoolTrue);
      expected_t1_id ^= sigverify_spx_key_id_get(&scratch.spx_keys[0]);
    } else {
      HARDENED_CHECK_EQ(is_hybrid, kHardenedBoolFalse);
    }
    if (launder32(scratch.certs[1].issuer_key_id) != expected_t1_id) {
      err = kErrorDelegationBadSignature;
      goto cleanup;
    }
    HARDENED_CHECK_EQ(scratch.certs[1].issuer_key_id, expected_t1_id);

    err = delegation_check_containment(&scratch.certs[0], &scratch.certs[1],
                                       root_key->raw_diversifier);
    if (launder32(err) != kErrorOk) {
      goto cleanup;
    }
    HARDENED_CHECK_EQ(err, kErrorOk);
  } else {
    HARDENED_CHECK_EQ(cert_count, 1);
  }

  // 5. Map slot_id strictly ('A'/'B') and evaluate leaf constraints against
  // the BL0 manifest, anti-rollback floor, hardware state, and
  // root_key->usage_constraint.
  boot_slot_t boot_slot;
  switch (launder32((uint32_t)slot_id)) {
    case 'A':
      HARDENED_CHECK_EQ(slot_id, 'A');
      boot_slot = kBootSlotA;
      break;
    case 'B':
      HARDENED_CHECK_EQ(slot_id, 'B');
      boot_slot = kBootSlotB;
      break;
    default:
      err = kErrorDelegationBadConstraint;
      goto cleanup;
  }

  const manifest_ext_delegation_cert_t *leaf = &scratch.certs[cert_count - 1];
  HARDENED_CHECK_EQ(leaf->delegate_key_alg, root_alg);
  err = delegation_check_constraints(manifest,
                                     boot_data->min_security_version_bl0, leaf,
                                     boot_slot, root_key->usage_constraint);
  if (launder32(err) != kErrorOk) {
    goto cleanup;
  }
  HARDENED_CHECK_EQ(err, kErrorOk);

  // Resolve top-down effective raw_diversifier (root -> cert1 -> [cert2]).
  delegation_resolve_diversifier(root_key->raw_diversifier, &scratch.certs[0],
                                 cert_count == 2 ? &scratch.certs[1] : NULL,
                                 scratch.eff_raw_diversifier);

  if (slot_id) {
    dbg_printf("verify: Slot%c;key%u;%C;%C;dlg%u\r\n", slot_id,
               (uint32_t)*verify_key, root_alg, scratch.eff_raw_diversifier[0],
               cert_count);
  }

  // 6. Verify every delegation certificate tier (ECDSA + optional Hybrid SPX)
  // sequentially with zero empty-signature bypasses.
  uint32_t ec_shares[kDelegationMaxDepth + 1] = {0};
  uint32_t pq_shares[kDelegationMaxDepth + 1] = {0};

  size_t t = 0;
  for (; launder32((uint32_t)t) < cert_count; ++t) {
    const void *pq_key = (is_hybrid == kHardenedBoolTrue)
                             ? (const void *)&scratch.spx_keys[t]
                             : NULL;
    size_t pq_key_len =
        (is_hybrid == kHardenedBoolTrue) ? sizeof(scratch.spx_keys[t]) : 0;
    hmac_digest_t cert_digest;
    delegation_cert_digest_compute(
        &scratch.certs[t], t > 0 ? &scratch.certs[0] : NULL, pq_key, pq_key_len,
        /*big_endian_digest=*/false, &cert_digest);

    const ecdsa_p256_public_key_t *issuer_ecdsa_key = NULL;
    if (launder32((uint32_t)t) == 0) {
      HARDENED_CHECK_EQ(t, 0);
      issuer_ecdsa_key = (is_hybrid == kHardenedBoolTrue)
                             ? &root_key->data.hybrid.ecdsa
                             : &root_key->data.ecdsa;
    } else {
      HARDENED_CHECK_EQ(t, 1);
      issuer_ecdsa_key = &scratch.certs[0].delegate_public_key;
    }

    rom_error_t ec_err = verify_ecdsa_share(
        &scratch.verify_keydata, issuer_ecdsa_key,
        &scratch.certs[t].issuer_signature, &cert_digest, &ec_shares[t]);
    if (launder32(ec_err) != kErrorOk) {
      err = kErrorDelegationBadSignature;
      goto cleanup;
    }
    HARDENED_CHECK_EQ(ec_err, kErrorOk);

    if (launder32(is_hybrid) == kHardenedBoolTrue) {
      HARDENED_CHECK_EQ(is_hybrid, kHardenedBoolTrue);
      const uint8_t *spx_msg = NULL;
      size_t spx_msg_len = 0;
      if (launder32(spx_alg) == kOwnershipKeyAlgSpxPure) {
        HARDENED_CHECK_EQ(spx_alg, kOwnershipKeyAlgSpxPure);
        spx_msg_len = delegation_build_spx_preimage(
            &scratch.certs[t], t > 0 ? &scratch.certs[0] : NULL,
            &scratch.spx_keys[t], scratch.spx_preimage);
        spx_msg = scratch.spx_preimage;
      } else {
        HARDENED_CHECK_EQ(spx_alg, kOwnershipKeyAlgSpxPrehash);
      }

      const sigverify_spx_key_t *issuer_spx_key = NULL;
      if (launder32((uint32_t)t) == 0) {
        HARDENED_CHECK_EQ(t, 0);
        issuer_spx_key = &root_key->data.hybrid.spx;
      } else {
        HARDENED_CHECK_EQ(t, 1);
        issuer_spx_key = &scratch.spx_keys[0];
      }

      rom_error_t pq_err = verify_spx_share(
          spx_alg, &scratch.verify_keydata, issuer_spx_key,
          &chain_spx->entries[t].signature, /*msg_prefix=*/NULL, 0, spx_msg,
          spx_msg_len, &cert_digest, &pq_shares[t]);
      if (launder32(pq_err) != kErrorOk) {
        err = kErrorDelegationBadSignature;
        goto cleanup;
      }
      HARDENED_CHECK_EQ(pq_err, kErrorOk);
    } else {
      HARDENED_CHECK_EQ(is_hybrid, kHardenedBoolFalse);
    }
  }
  HARDENED_CHECK_EQ(t, cert_count);

  // 7. Compute BL0 payload measurement (H5 #1: hash ONLY
  // `manifest->usage_constraints.selector_bits`, NOT OR'd with
  // `root_key->usage_constraint`, and never mutate `boot_measurements.bl0`).
  manifest_usage_constraints_t usage_constraints_from_hw;
  manifest_digest_region_t digest_region;
  hmac_digest_t act_digest;
  measure_bl0_payload(manifest, manifest->usage_constraints.selector_bits,
                      &usage_constraints_from_hw, &digest_region, &act_digest);

  // 8. Verify BL0 payload ECDSA (and optional Hybrid SPX) with leaf delegate.
  err = verify_ecdsa_share(&scratch.verify_keydata, &leaf->delegate_public_key,
                           &manifest->ecdsa_signature, &act_digest,
                           &ec_shares[cert_count]);
  if (launder32(err) != kErrorOk) {
    goto cleanup;
  }
  HARDENED_CHECK_EQ(err, kErrorOk);

  if (launder32(is_hybrid) == kHardenedBoolTrue) {
    HARDENED_CHECK_EQ(is_hybrid, kHardenedBoolTrue);
    err = verify_spx_share(
        spx_alg, &scratch.verify_keydata, &scratch.spx_keys[cert_count - 1],
        &ext_spx_signature->signature, &usage_constraints_from_hw,
        sizeof(usage_constraints_from_hw), digest_region.start,
        digest_region.length, &act_digest, &pq_shares[cert_count]);
    if (launder32(err) != kErrorOk) {
      goto cleanup;
    }
    HARDENED_CHECK_EQ(err, kErrorOk);
  } else {
    HARDENED_CHECK_EQ(is_hybrid, kHardenedBoolFalse);
  }

  // 9. Deterministically fold all verified tier shares via odd-multiplier fold
  // (Decision D7: B1 / H6).
  uint32_t folded_exec = 0;
  if (launder32(is_hybrid) == kHardenedBoolTrue) {
    HARDENED_CHECK_EQ(is_hybrid, kHardenedBoolTrue);
    folded_exec =
        delegation_fold_hybrid_shares(ec_shares, pq_shares, cert_count + 1);
  } else {
    HARDENED_CHECK_EQ(is_hybrid, kHardenedBoolFalse);
    folded_exec = delegation_fold_ecdsa_shares(ec_shares, cert_count + 1);
  }
  if (launder32(folded_exec) != kSigverifyFlashExec) {
    err = kErrorDelegationBadSignature;
    goto cleanup;
  }
  HARDENED_CHECK_EQ(folded_exec, kSigverifyFlashExec);

  // 10. Perform ISFB checks if the extension is present.
  err = check_isfb(manifest, owner_config, isfb_check_count);
  if (launder32(err) != kErrorOk) {
    goto cleanup;
  }
  HARDENED_CHECK_EQ(err, kErrorOk);

  *flash_exec = folded_exec;

  if (delegation_info != NULL) {
    delegation_info->is_delegated = kHardenedBoolTrue;
    delegation_info->depth = cert_count;
    delegation_info->usage_constraint = leaf->constraints.usage_constraint;
    memcpy(delegation_info->raw_diversifier, scratch.eff_raw_diversifier,
           sizeof(delegation_info->raw_diversifier));
    delegation_info->key_domain =
        (owner_app_domain_t)scratch.eff_raw_diversifier[0];
  }
  err = kErrorOk;

cleanup:
  scrub_buffer(&scratch, sizeof(scratch));
  if (err != kErrorOk) {
    *flash_exec = 0;
  }
  return err;
}
#endif  // OT_ROM_EXT_DELEGATION_ENABLE

rom_error_t rom_ext_verify(const manifest_t *manifest, char slot_id,
                           const boot_data_t *boot_data, uint32_t *flash_exec,
                           owner_application_keyring_t *keyring,
                           size_t *verify_key, owner_config_t *owner_config,
                           uint32_t *isfb_check_count,
                           rom_ext_delegation_info_t *delegation_info) {
  *flash_exec = 0;
  if (delegation_info != NULL) {
    memset(delegation_info, 0, sizeof(*delegation_info));
    delegation_info->is_delegated = kHardenedBoolFalse;
  }

  rom_error_t policy_err =
      rom_ext_boot_policy_manifest_check(manifest, boot_data);
  if (launder32(policy_err) != kErrorOk) {
#if OT_ROM_EXT_DELEGATION_ENABLE
    // C6-M2: Mark delegated when a bad-constraint manifest carries non-empty
    // entries[8..9] so rom_ext_try_next_stage() hard-halts delegated attacks
    // while preserving A/B fallback for Direct Boot corruption.
    if (delegation_info != NULL &&
        launder32(policy_err) == kErrorDelegationBadConstraint) {
      const manifest_ext_table_entry_t *dlg_cert =
          &manifest->extensions.entries[kManifestExtTableIndexDelegationCert];
      const manifest_ext_table_entry_t *dlg_pq =
          &manifest->extensions.entries[kManifestExtTableIndexDelegationCertPq];
      if (dlg_cert->identifier != 0 || dlg_cert->offset != 0 ||
          dlg_pq->identifier != 0 || dlg_pq->offset != 0) {
        delegation_info->is_delegated = kHardenedBoolTrue;
      }
    }
#endif
    return policy_err;
  }
  HARDENED_CHECK_EQ(policy_err, kErrorOk);

#if OT_ROM_EXT_DELEGATION_ENABLE
  // Scan entries[8..9] fail-closed before dispatching Direct vs. Delegated.
  const manifest_ext_delegation_chain_t *chain = NULL;
  const manifest_ext_delegation_chain_spx_t *chain_spx = NULL;
  rom_error_t dlg_err =
      manifest_ext_get_delegation_chain(manifest, &chain, &chain_spx);
  if (launder32(dlg_err) != kErrorOk) {
    if (delegation_info != NULL) {
      delegation_info->is_delegated = kHardenedBoolTrue;
    }
    return dlg_err;
  }
  HARDENED_CHECK_EQ(dlg_err, kErrorOk);

  if (chain != NULL || chain_spx != NULL) {
    if (delegation_info != NULL) {
      delegation_info->is_delegated = kHardenedBoolTrue;
    }
    if (chain == NULL) {
      return kErrorManifestBadExtension;
    }
    return verify_delegated(manifest, slot_id, boot_data, chain, chain_spx,
                            flash_exec, keyring, verify_key, owner_config,
                            isfb_check_count, delegation_info);
  }
  HARDENED_CHECK_EQ((uintptr_t)chain, 0);
  HARDENED_CHECK_EQ((uintptr_t)chain_spx, 0);
#endif

  // Direct Boot path (depth == 0).
  uint32_t key_id =
      sigverify_ecdsa_p256_key_id_get(&manifest->ecdsa_public_key);
  // Check if there is an SPX+ key.
  const manifest_ext_spx_key_t *ext_spx_key;
  const manifest_ext_spx_signature_t *ext_spx_signature;
  // Initialized to NULL so that the absent-extension case passes a NULL
  // signature to `owner_verify`, which rejects it.  Taking the address of
  // `ext_spx_signature->signature` unconditionally would offset an
  // indeterminate pointer and defeat that check.
  const sigverify_spx_signature_t *spx_signature = NULL;
  rom_error_t spx_err = manifest_ext_get_spx_key(manifest, &ext_spx_key);
  spx_err += manifest_ext_get_spx_signature(manifest, &ext_spx_signature);
  switch ((uint32_t)spx_err) {
    case kErrorOk * 2:
      // Both extensions present: valid SPX+ signature.
      key_id ^= sigverify_spx_key_id_get(&ext_spx_key->key);
      spx_signature = &ext_spx_signature->signature;
      break;
    case kErrorManifestBadExtension * 2:
      // Both extensions absent: ECDSA only.
      break;
    default:
      // One present, one absent: bad configuration.
      return kErrorManifestBadExtension;
  }

  RETURN_IF_ERROR(owner_keyring_find_key(keyring, key_id, verify_key));
  uint32_t key_alg = keyring->key[*verify_key]->key_alg;

  if (slot_id) {
    dbg_printf("verify: Slot%c;key%u;%C;%C\r\n", slot_id, (uint32_t)*verify_key,
               key_alg, keyring->key[*verify_key]->key_domain);
  }

  manifest_usage_constraints_t usage_constraints_from_hw;
  manifest_digest_region_t digest_region;
  hmac_digest_t act_digest;
  measure_bl0_payload(manifest,
                      manifest->usage_constraints.selector_bits |
                          keyring->key[*verify_key]->usage_constraint,
                      &usage_constraints_from_hw, &digest_region, &act_digest);

  uint32_t local_flash_exec = 0;
  RETURN_IF_ERROR(owner_verify(
      key_alg, &keyring->key[*verify_key]->data, &manifest->ecdsa_signature,
      spx_signature, &usage_constraints_from_hw,
      sizeof(usage_constraints_from_hw), NULL, 0, digest_region.start,
      digest_region.length, &act_digest, &local_flash_exec));

  // Perform ISFB checks if the extension is present.
  RETURN_IF_ERROR(check_isfb(manifest, owner_config, isfb_check_count));

  *flash_exec = local_flash_exec;

  if (delegation_info != NULL) {
    delegation_info->is_delegated = kHardenedBoolFalse;
    delegation_info->depth = 0;
    delegation_info->usage_constraint = kDelegationUsageConstraintCapMask;
    memcpy(delegation_info->raw_diversifier,
           keyring->key[*verify_key]->raw_diversifier,
           sizeof(delegation_info->raw_diversifier));
    delegation_info->key_domain =
        (owner_app_domain_t)keyring->key[*verify_key]->key_domain;
  }

  // This is given that we are expected to perform redundant checks on
  // `flash_exec` and `isfb_check_count`. This is also the reason why don't use
  // `HARDENED_RETURN_IF_ERROR` in the `owner_verify` and `isfb_boot_request`
  // calls.
  return kErrorOk;
}

void rom_ext_delegation_attestation_inputs(
    const rom_ext_delegation_info_t *delegation_info, uint32_t ownership_state,
    const keymgr_dpe_binding_value_t *bl0_measurement,
    keymgr_dpe_binding_value_t *sealing_binding,
    keymgr_dpe_binding_value_t *attest_measurement,
    owner_app_domain_t *eff_domain) {
  static_assert(sizeof(delegation_info->raw_diversifier) ==
                    sizeof(keymgr_dpe_binding_value_t),
                "Expect the keymgr dpe binding value to be the same size as an "
                "application key diversifier");
  static_assert(sizeof(hmac_digest_t) == sizeof(keymgr_dpe_binding_value_t),
                "Expect HMAC digest size to match keymgr_dpe_binding_value_t");

  hardened_bool_t restricted = kHardenedBoolFalse;
#if OT_ROM_EXT_DELEGATION_ENABLE
  if (launder32(delegation_info->is_delegated) == kHardenedBoolTrue) {
    HARDENED_CHECK_EQ(delegation_info->is_delegated, kHardenedBoolTrue);
    const uint32_t kAllowProdMask =
        1u << kDelegationUsageBitAllowProductionAttestation;
    uint32_t allow_prod = delegation_info->usage_constraint & kAllowProdMask;
    if (launder32(allow_prod) != kAllowProdMask) {
      HARDENED_CHECK_EQ(allow_prod, 0u);
      restricted = kHardenedBoolTrue;
    } else {
      HARDENED_CHECK_EQ(allow_prod, kAllowProdMask);
    }
  } else {
    HARDENED_CHECK_EQ(delegation_info->is_delegated, kHardenedBoolFalse);
  }
#endif

  // Derive sealing_binding strictly inside LockedOwner (preserving 0x55 guard
  // for all other ownership states).
  if (launder32(ownership_state) == kOwnershipStateLockedOwner) {
    HARDENED_CHECK_EQ(ownership_state, kOwnershipStateLockedOwner);
#if OT_ROM_EXT_DELEGATION_ENABLE
    if (launder32(restricted) == kHardenedBoolTrue) {
      HARDENED_CHECK_EQ(restricted, kHardenedBoolTrue);
      derive_restricted_binding(kDelegationSealRestrictedPrefix,
                                delegation_info->raw_diversifier,
                                sealing_binding);
    } else {
      HARDENED_CHECK_EQ(restricted, kHardenedBoolFalse);
      memcpy(sealing_binding, delegation_info->raw_diversifier,
             sizeof(*sealing_binding));
    }
#else
    memcpy(sealing_binding, delegation_info->raw_diversifier,
           sizeof(*sealing_binding));
#endif
  } else {
    HARDENED_CHECK_NE(ownership_state, kOwnershipStateLockedOwner);
    memset(sealing_binding, 0x55, sizeof(*sealing_binding));
  }

  // Derive effective attestation measurement (leaving `bl0_measurement`
  // unmodified) and effective application domain for DICE CDI_1 and ISFB.
#if OT_ROM_EXT_DELEGATION_ENABLE
  if (launder32(restricted) == kHardenedBoolTrue) {
    HARDENED_CHECK_EQ(restricted, kHardenedBoolTrue);
    derive_restricted_binding(kDelegationAttestRestrictedPrefix,
                              bl0_measurement, attest_measurement);
    *eff_domain = kOwnerAppDomainTest;
  } else {
    HARDENED_CHECK_EQ(restricted, kHardenedBoolFalse);
    memcpy(attest_measurement, bl0_measurement, sizeof(*attest_measurement));
    *eff_domain = delegation_info->key_domain;
  }
#else
  (void)restricted;
  memcpy(attest_measurement, bl0_measurement, sizeof(*attest_measurement));
  *eff_domain = delegation_info->key_domain;
#endif
}
