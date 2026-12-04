// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/silicon_creator/lib/delegation.h"

#include <string.h>

#include "sw/device/lib/base/hardened.h"
#include "sw/device/lib/base/macros.h"
#include "sw/device/silicon_creator/lib/base/chip.h"
#include "sw/device/silicon_creator/lib/drivers/hmac.h"
#include "sw/device/silicon_creator/lib/drivers/lifecycle.h"
#include "sw/device/silicon_creator/lib/drivers/otp.h"
#include "sw/device/silicon_creator/lib/ownership/datatypes.h"

#include "hw/top/otp_ctrl_regs.h"  // Generated.

const uint32_t kDelegationMaskEc[kDelegationMaxDepth + 1] = {
    kDelegationExecMaskEc0,
    kDelegationExecMaskEc1,
    kDelegationExecMaskEc2,
};

const uint32_t kDelegationMaskRomEc[kDelegationMaxDepth + 1] = {
    kDelegationExecMaskRomEc0,
    kDelegationExecMaskRomEc1,
    kDelegationExecMaskRomEc2,
};

const uint32_t kDelegationMaskHyb[kDelegationMaxDepth + 1] = {
    kDelegationExecMaskHyb0,
    kDelegationExecMaskHyb1,
    kDelegationExecMaskHyb2,
};

const uint8_t kDelegationPreimagePrefix[kDelegationPreimagePrefixLen] = {
    'O', 'T', '-', 'D', 'L', 'G', 'C', '-', 'v', '1', 0x00, 0x00,
};

/**
 * Verifies that all 7 words of `key_diversifier` are zero (required whenever
 * wildcard `key_domain == 0` is used in `ROM_EXT`).
 */
OT_WARN_UNUSED_RESULT
static rom_error_t check_zero_diversifier(const uint32_t key_diversifier[7]) {
  uint32_t diff = 0;
  size_t i = 0;
  for (; launder32((uint32_t)i) < 7; ++i) {
    diff |= key_diversifier[i];
  }
  HARDENED_CHECK_EQ(i, 7);
  if (launder32(diff) != 0) {
    return kErrorDelegationBadConstraint;
  }
  HARDENED_CHECK_EQ(diff, 0);
  return kErrorOk;
}

uint32_t delegation_fold_ecdsa_shares(const uint32_t *ec_shares, size_t count) {
  if (ec_shares == NULL || launder32((uint32_t)count) == 0 ||
      launder32((uint32_t)count) > kDelegationMaxDepth + 1) {
    return 0;
  }
  HARDENED_CHECK_GE(count, 1);
  HARDENED_CHECK_LE(count, kDelegationMaxDepth + 1);

  uint32_t acc = kDelegationExecSeed;
  size_t i = 0;
  for (; launder32((uint32_t)i) < count; ++i) {
    acc = DELEGATION_FOLD(acc, ec_shares[i]);
  }
  HARDENED_CHECK_EQ(i, count);

  return acc ^ kDelegationMaskEc[count - 1];
}

uint32_t delegation_fold_rom_ecdsa_shares(const uint32_t *ec_shares,
                                          size_t count,
                                          uint32_t spx_disabled_share) {
  if (ec_shares == NULL || launder32((uint32_t)count) == 0 ||
      launder32((uint32_t)count) > kDelegationMaxDepth + 1) {
    return 0;
  }
  HARDENED_CHECK_GE(count, 1);
  HARDENED_CHECK_LE(count, kDelegationMaxDepth + 1);

  uint32_t acc = DELEGATION_FOLD(kDelegationExecSeed, spx_disabled_share);
  size_t i = 0;
  for (; launder32((uint32_t)i) < count; ++i) {
    acc = DELEGATION_FOLD(acc, ec_shares[i]);
  }
  HARDENED_CHECK_EQ(i, count);

  return acc ^ kDelegationMaskRomEc[count - 1];
}

uint32_t delegation_fold_hybrid_shares(const uint32_t *ec_shares,
                                       const uint32_t *pq_shares,
                                       size_t count) {
  if (ec_shares == NULL || pq_shares == NULL ||
      launder32((uint32_t)count) == 0 ||
      launder32((uint32_t)count) > kDelegationMaxDepth + 1) {
    return 0;
  }
  HARDENED_CHECK_GE(count, 1);
  HARDENED_CHECK_LE(count, kDelegationMaxDepth + 1);

  uint32_t acc = kDelegationExecSeed;
  size_t i = 0;
  for (; launder32((uint32_t)i) < count; ++i) {
    acc = DELEGATION_FOLD(acc, ec_shares[i]);
    acc = DELEGATION_FOLD(acc, pq_shares[i]);
  }
  HARDENED_CHECK_EQ(i, count);

  return acc ^ kDelegationMaskHyb[count - 1];
}

void delegation_cert_digest_compute(
    const manifest_ext_delegation_cert_t *cert,
    const manifest_ext_delegation_cert_t *parent_cert,
    const void *delegate_pq_key, size_t delegate_pq_key_len,
    bool big_endian_digest, hmac_digest_t *digest) {
  hmac_digest_t parent_hash;
  if (parent_cert != NULL) {
    // Tier-2 link hash is ALWAYS standard FIPS 180-4 big-endian SHA-256 over
    // all 252 bytes of certs[0] (including certs[0].issuer_signature).
    hmac_sha256_configure(/*big_endian_digest=*/true);
    hmac_sha256_start();
    hmac_sha256_update(parent_cert, sizeof(*parent_cert));
    hmac_sha256_process();
    hmac_sha256_final(&parent_hash);
  }

  hmac_sha256_configure(big_endian_digest);
  hmac_sha256_start();
  hmac_sha256_update(kDelegationPreimagePrefix,
                     sizeof(kDelegationPreimagePrefix));
  if (parent_cert != NULL) {
    hmac_sha256_update(parent_hash.digest, sizeof(parent_hash.digest));
  }
  hmac_sha256_update(cert, kManifestExtDelegationCertSignedAreaSize);
  if (delegate_pq_key != NULL && delegate_pq_key_len > 0) {
    hmac_sha256_update(delegate_pq_key, delegate_pq_key_len);
  }
  hmac_sha256_process();
  hmac_sha256_final(digest);
}

size_t delegation_build_spx_preimage(
    const manifest_ext_delegation_cert_t *cert,
    const manifest_ext_delegation_cert_t *parent_cert,
    const sigverify_spx_key_t *delegate_spx_key,
    uint8_t out[kDelegationSpxPreimageMaxBytes]) {
  size_t len = 0;
  memcpy(out + len, kDelegationPreimagePrefix,
         sizeof(kDelegationPreimagePrefix));
  len += sizeof(kDelegationPreimagePrefix);

  if (parent_cert != NULL) {
    hmac_digest_t parent_hash;
    hmac_sha256_configure(/*big_endian_digest=*/true);
    hmac_sha256_start();
    hmac_sha256_update(parent_cert, sizeof(*parent_cert));
    hmac_sha256_process();
    hmac_sha256_final(&parent_hash);
    memcpy(out + len, parent_hash.digest, sizeof(parent_hash.digest));
    len += sizeof(parent_hash.digest);
  }

  memcpy(out + len, cert, kManifestExtDelegationCertSignedAreaSize);
  len += kManifestExtDelegationCertSignedAreaSize;

  if (delegate_spx_key != NULL) {
    memcpy(out + len, delegate_spx_key, sizeof(*delegate_spx_key));
    len += sizeof(*delegate_spx_key);
  }
  return len;
}

hardened_bool_t delegation_is_hard_error(rom_error_t err) {
  switch (launder32(err)) {
    case kErrorDelegationBadSlot:
      HARDENED_CHECK_EQ(err, kErrorDelegationBadSlot);
      return kHardenedBoolFalse;
    case kErrorDelegationBadVersion:
      HARDENED_CHECK_EQ(err, kErrorDelegationBadVersion);
      return kHardenedBoolFalse;
    case kErrorBootPolicyRollback:
      HARDENED_CHECK_EQ(err, kErrorBootPolicyRollback);
      return kHardenedBoolFalse;
    case kErrorBootPolicyBadIdentifier:
      HARDENED_CHECK_EQ(err, kErrorBootPolicyBadIdentifier);
      return kHardenedBoolFalse;
    default:
      return kHardenedBoolTrue;
  }
}

uint32_t delegation_lc_state_to_mask(lifecycle_state_t state) {
  switch (launder32(state)) {
    case kLcStateTest:
      HARDENED_CHECK_EQ(state, kLcStateTest);
      return 1u << 0;
    case kLcStateDev:
      HARDENED_CHECK_EQ(state, kLcStateDev);
      return 1u << 1;
    case kLcStateProd:
      HARDENED_CHECK_EQ(state, kLcStateProd);
      return 1u << 2;
    case kLcStateProdEnd:
      HARDENED_CHECK_EQ(state, kLcStateProdEnd);
      return 1u << 3;
    case kLcStateRma:
      HARDENED_CHECK_EQ(state, kLcStateRma);
      return 1u << 4;
    default:
      return 0u;
  }
}

uint32_t delegation_domain_privilege_level(uint32_t domain) {
  switch (launder32(domain)) {
    case kOwnerAppDomainProd:
      HARDENED_CHECK_EQ(domain, kOwnerAppDomainProd);
      return 3u;
    case kOwnerAppDomainDev:
      HARDENED_CHECK_EQ(domain, kOwnerAppDomainDev);
      return 2u;
    case kOwnerAppDomainTest:
      HARDENED_CHECK_EQ(domain, kOwnerAppDomainTest);
      return 1u;
    default:
      return 0u;
  }
}

rom_error_t delegation_check_domain_containment(uint32_t parent_domain,
                                                uint32_t child_domain) {
  uint32_t parent_rank = delegation_domain_privilege_level(parent_domain);
  if (launder32(parent_rank) == 0) {
    return kErrorDelegationBadPolicySubsetting;
  }
  HARDENED_CHECK_NE(parent_rank, 0);

  if (launder32(child_domain) == 0) {
    HARDENED_CHECK_EQ(child_domain, 0);
    return kErrorOk;
  }
  HARDENED_CHECK_NE(child_domain, 0);

  uint32_t child_rank = delegation_domain_privilege_level(child_domain);
  if (launder32(child_rank) == 0 || launder32(child_rank) > parent_rank) {
    return kErrorDelegationBadPolicySubsetting;
  }
  HARDENED_CHECK_NE(child_rank, 0);
  HARDENED_CHECK_LE(child_rank, parent_rank);
  return kErrorOk;
}

rom_error_t delegation_validate_cert_structure(
    const manifest_ext_delegation_cert_t *cert, uint32_t expected_cert_type,
    uint32_t expected_target_id, hardened_bool_t allow_wildcard_domain) {
  if (cert == NULL) {
    return kErrorDelegationBadConstraint;
  }

  // 1. Certificate role must match expected sparse constant.
  if ((launder32(expected_cert_type) != kCertTypeIntermediate &&
       launder32(expected_cert_type) != kCertTypeLeaf) ||
      launder32(cert->cert_type) != expected_cert_type) {
    return kErrorDelegationBadCertType;
  }
  HARDENED_CHECK_EQ(cert->cert_type, expected_cert_type);

  // 2. Certificate format version must be v1 (structural hard failure).
  if (launder32(cert->version) != kDelegationCertVersion1) {
    return kErrorDelegationBadConstraint;
  }
  HARDENED_CHECK_EQ(cert->version, kDelegationCertVersion1);

  // 3. Target identifier must be 'OTB0' or 'OTRE' and match expected stage.
  uint32_t target_id = cert->constraints.target_identifier;
  if ((launder32(target_id) != CHIP_BL0_IDENTIFIER &&
       launder32(target_id) != CHIP_ROM_EXT_IDENTIFIER) ||
      launder32(target_id) != expected_target_id) {
    return kErrorDelegationBadIdentifier;
  }
  HARDENED_CHECK_EQ(target_id, expected_target_id);

  // 4. Security version window & unconditional revocability cap (<=0xFFFFFFFD).
  // Structural/malformed bounds fail hard (`kErrorDelegationBadConstraint`).
  if (launder32(cert->constraints.max_security_version) >
          kDelegationMaxSecVerCap ||
      launder32(cert->constraints.min_security_version) >
          cert->constraints.max_security_version) {
    return kErrorDelegationBadConstraint;
  }
  HARDENED_CHECK_LE(cert->constraints.max_security_version,
                    kDelegationMaxSecVerCap);
  HARDENED_CHECK_LE(cert->constraints.min_security_version,
                    cert->constraints.max_security_version);

  // 5. Reserved bits in allowed_slots (Bits 2..31 must be zero; hard failure).
  if (launder32(cert->constraints.allowed_slots &
                ~kDelegationAllowedSlotsMaskValid) != 0) {
    return kErrorDelegationBadConstraint;
  }
  HARDENED_CHECK_EQ(
      cert->constraints.allowed_slots & ~kDelegationAllowedSlotsMaskValid, 0);

  // 6. Reserved bits in usage_constraint[15..31] and
  // required_selector_bits[12..31].
  if (launder32(cert->constraints.usage_constraint &
                kDelegationUsageConstraintReservedMask) != 0 ||
      launder32(cert->constraints.required_selector_bits &
                kDelegationReqSelReservedMask) != 0) {
    return kErrorDelegationBadConstraint;
  }
  HARDENED_CHECK_EQ(cert->constraints.usage_constraint &
                        kDelegationUsageConstraintReservedMask,
                    0);
  HARDENED_CHECK_EQ(
      cert->constraints.required_selector_bits & kDelegationReqSelReservedMask,
      0);

  // 7. Lifecycle mask validity when Bit 10 is selected.
  uint32_t lc_bit = cert->constraints.usage_constraint &
                    (1u << kManifestSelectorBitLifeCycleState);
  if (launder32(lc_bit) != 0) {
    HARDENED_CHECK_NE(lc_bit, 0);
    uint32_t lc_mask = cert->constraints.life_cycle_state;
    if (launder32(lc_mask) == 0 ||
        launder32(lc_mask & ~kDelegationLcStateMaskValid) != 0) {
      return kErrorDelegationBadLifecycle;
    }
    HARDENED_CHECK_NE(lc_mask, 0);
    HARDENED_CHECK_EQ(lc_mask & ~kDelegationLcStateMaskValid, 0);
  } else {
    HARDENED_CHECK_EQ(lc_bit, 0);
  }

  // 8. Key domain & diversifier validation.
  if (launder32(cert->constraints.key_domain) == 0) {
    HARDENED_CHECK_EQ(cert->constraints.key_domain, 0);
    if (launder32(allow_wildcard_domain) != kHardenedBoolTrue) {
      return kErrorDelegationBadConstraint;
    }
    HARDENED_CHECK_EQ(allow_wildcard_domain, kHardenedBoolTrue);
    HARDENED_RETURN_IF_ERROR(
        check_zero_diversifier(cert->constraints.key_diversifier));
  } else {
    HARDENED_CHECK_NE(cert->constraints.key_domain, 0);
    if (launder32(delegation_domain_privilege_level(
            cert->constraints.key_domain)) == 0) {
      return kErrorDelegationBadConstraint;
    }
    HARDENED_CHECK_NE(
        delegation_domain_privilege_level(cert->constraints.key_domain), 0);
  }

  return kErrorOk;
}

rom_error_t delegation_check_containment(
    const manifest_ext_delegation_cert_t *parent,
    const manifest_ext_delegation_cert_t *child,
    const uint32_t *root_raw_diversifier) {
  if (parent == NULL || child == NULL) {
    return kErrorDelegationBadPolicySubsetting;
  }

  // 1. Exact algorithm invariance (no Hybrid -> ECDSA downgrade).
  if (launder32(child->delegate_key_alg) != parent->delegate_key_alg) {
    return kErrorDelegationBadPolicySubsetting;
  }
  HARDENED_CHECK_EQ(child->delegate_key_alg, parent->delegate_key_alg);

  // 2. Exact target stage invariance (non-zero).
  if (launder32(parent->constraints.target_identifier) == 0 ||
      launder32(child->constraints.target_identifier) !=
          parent->constraints.target_identifier) {
    return kErrorDelegationBadPolicySubsetting;
  }
  HARDENED_CHECK_NE(parent->constraints.target_identifier, 0);
  HARDENED_CHECK_EQ(child->constraints.target_identifier,
                    parent->constraints.target_identifier);

  // 3. Security version window narrowing.
  if (launder32(child->constraints.min_security_version) <
          parent->constraints.min_security_version ||
      launder32(child->constraints.max_security_version) >
          parent->constraints.max_security_version ||
      launder32(child->constraints.min_security_version) >
          child->constraints.max_security_version) {
    return kErrorDelegationBadPolicySubsetting;
  }
  HARDENED_CHECK_GE(child->constraints.min_security_version,
                    parent->constraints.min_security_version);
  HARDENED_CHECK_LE(child->constraints.max_security_version,
                    parent->constraints.max_security_version);
  HARDENED_CHECK_LE(child->constraints.min_security_version,
                    child->constraints.max_security_version);

  // 4. Normalized allowed_slots subsetting (0 normalizes to 0x3).
  if (launder32(parent->constraints.allowed_slots &
                ~kDelegationAllowedSlotsMaskValid) != 0 ||
      launder32(child->constraints.allowed_slots &
                ~kDelegationAllowedSlotsMaskValid) != 0) {
    return kErrorDelegationBadPolicySubsetting;
  }
  uint32_t eff_parent_slots = (parent->constraints.allowed_slots == 0)
                                  ? kDelegationAllowedSlotsMaskValid
                                  : parent->constraints.allowed_slots;
  uint32_t eff_child_slots = (child->constraints.allowed_slots == 0)
                                 ? kDelegationAllowedSlotsMaskValid
                                 : child->constraints.allowed_slots;
  if (launder32(eff_child_slots & ~eff_parent_slots) != 0) {
    return kErrorDelegationBadPolicySubsetting;
  }
  HARDENED_CHECK_EQ(eff_child_slots & ~eff_parent_slots, 0);

  // 5. Expiration epoch narrowing (parent != 0 => child != 0 && child <=
  // parent).
  uint32_t p_hi = parent->constraints.expiration_epoch.timestamp_high;
  uint32_t p_lo = parent->constraints.expiration_epoch.timestamp_low;
  uint32_t p_exp_or = p_hi | p_lo;
  if (launder32(p_exp_or) != 0) {
    HARDENED_CHECK_NE(p_exp_or, 0);
    uint32_t c_hi = child->constraints.expiration_epoch.timestamp_high;
    uint32_t c_lo = child->constraints.expiration_epoch.timestamp_low;
    uint32_t c_exp_or = c_hi | c_lo;
    if (launder32(c_exp_or) == 0 || launder32(c_hi) > p_hi ||
        (launder32(c_hi) == p_hi && launder32(c_lo) > p_lo)) {
      return kErrorDelegationBadPolicySubsetting;
    }
    HARDENED_CHECK_NE(c_exp_or, 0);
    HARDENED_CHECK_LE(c_hi, p_hi);
    if (launder32(c_hi) == p_hi) {
      HARDENED_CHECK_EQ(c_hi, p_hi);
      HARDENED_CHECK_LE(c_lo, p_lo);
    } else {
      HARDENED_CHECK_LT(c_hi, p_hi);
    }
  } else {
    HARDENED_CHECK_EQ(p_exp_or, 0);
  }

  // Defense-in-depth check on reserved bits.
  if (launder32((parent->constraints.usage_constraint |
                 child->constraints.usage_constraint) &
                kDelegationUsageConstraintReservedMask) != 0 ||
      launder32((parent->constraints.required_selector_bits |
                 child->constraints.required_selector_bits) &
                kDelegationReqSelReservedMask) != 0) {
    return kErrorDelegationBadConstraint;
  }

  // 6. Positive capability flags (Bits 11..14) monotonic (child cannot gain
  // bits).
  uint32_t parent_caps =
      parent->constraints.usage_constraint & kDelegationUsageConstraintCapMask;
  uint32_t child_caps =
      child->constraints.usage_constraint & kDelegationUsageConstraintCapMask;
  if (launder32(child_caps & ~parent_caps) != 0) {
    return kErrorDelegationBadPolicySubsetting;
  }
  HARDENED_CHECK_EQ(child_caps & ~parent_caps, 0);

  // 7. Mandatory downstream selectors (Bits 0..11, including
  // lock_key_diversifier Bit 11) must be preserved by child (Base RFC
  // Section 4.3.4).
  if (launder32(parent->constraints.required_selector_bits &
                ~child->constraints.required_selector_bits) != 0) {
    return kErrorDelegationBadPolicySubsetting;
  }
  HARDENED_CHECK_EQ(parent->constraints.required_selector_bits &
                        ~child->constraints.required_selector_bits,
                    0);

  // 8. Hardware selector bits (Bits 0..10) fixed in parent must be retained
  // and value-matched (or subsetted for life_cycle_state) in child.
  uint32_t parent_hw =
      parent->constraints.usage_constraint & kDelegationUsageConstraintHwMask;
  uint32_t child_hw =
      child->constraints.usage_constraint & kDelegationUsageConstraintHwMask;
  if (launder32(parent_hw & ~child_hw) != 0) {
    return kErrorDelegationBadPolicySubsetting;
  }
  HARDENED_CHECK_EQ(parent_hw & ~child_hw, 0);

  size_t i = 0;
  for (; launder32((uint32_t)i) < kLifecycleDeviceIdNumWords; ++i) {
    uint32_t dev_bit = parent_hw & (1u << i);
    if (launder32(dev_bit) != 0) {
      HARDENED_CHECK_NE(dev_bit, 0);
      if (launder32(child->constraints.device_id.device_id[i]) !=
          parent->constraints.device_id.device_id[i]) {
        return kErrorDelegationBadPolicySubsetting;
      }
      HARDENED_CHECK_EQ(child->constraints.device_id.device_id[i],
                        parent->constraints.device_id.device_id[i]);
    } else {
      HARDENED_CHECK_EQ(dev_bit, 0);
    }
  }
  HARDENED_CHECK_EQ(i, kLifecycleDeviceIdNumWords);

  uint32_t creator_bit =
      parent_hw & (1u << kManifestSelectorBitManufStateCreator);
  if (launder32(creator_bit) != 0) {
    HARDENED_CHECK_NE(creator_bit, 0);
    if (launder32(child->constraints.manuf_state_creator) !=
        parent->constraints.manuf_state_creator) {
      return kErrorDelegationBadPolicySubsetting;
    }
    HARDENED_CHECK_EQ(child->constraints.manuf_state_creator,
                      parent->constraints.manuf_state_creator);
  } else {
    HARDENED_CHECK_EQ(creator_bit, 0);
  }

  uint32_t owner_bit = parent_hw & (1u << kManifestSelectorBitManufStateOwner);
  if (launder32(owner_bit) != 0) {
    HARDENED_CHECK_NE(owner_bit, 0);
    if (launder32(child->constraints.manuf_state_owner) !=
        parent->constraints.manuf_state_owner) {
      return kErrorDelegationBadPolicySubsetting;
    }
    HARDENED_CHECK_EQ(child->constraints.manuf_state_owner,
                      parent->constraints.manuf_state_owner);
  } else {
    HARDENED_CHECK_EQ(owner_bit, 0);
  }

  uint32_t lc_bit = parent_hw & (1u << kManifestSelectorBitLifeCycleState);
  if (launder32(lc_bit) != 0) {
    HARDENED_CHECK_NE(lc_bit, 0);
    uint32_t p_lc = parent->constraints.life_cycle_state;
    uint32_t c_lc = child->constraints.life_cycle_state;
    if (launder32(c_lc) == 0 ||
        launder32(c_lc & ~kDelegationLcStateMaskValid) != 0 ||
        launder32(c_lc & ~p_lc) != 0) {
      return kErrorDelegationBadPolicySubsetting;
    }
    HARDENED_CHECK_NE(c_lc, 0);
    HARDENED_CHECK_EQ(c_lc & ~kDelegationLcStateMaskValid, 0);
    HARDENED_CHECK_EQ(c_lc & ~p_lc, 0);
  } else {
    HARDENED_CHECK_EQ(lc_bit, 0);
  }

  // 9. Effective key_domain & key_diversifier top-down resolution and
  // lock_key_diversifier (Bit 11) enforcement.
  const uint32_t *eff_parent_div = NULL;
  if (root_raw_diversifier != NULL) {
    if (launder32(parent->constraints.key_domain) == 0) {
      HARDENED_CHECK_EQ(parent->constraints.key_domain, 0);
      HARDENED_RETURN_IF_ERROR(
          check_zero_diversifier(parent->constraints.key_diversifier));
      eff_parent_div = root_raw_diversifier;
    } else {
      HARDENED_CHECK_NE(parent->constraints.key_domain, 0);
      HARDENED_RETURN_IF_ERROR(delegation_check_domain_containment(
          root_raw_diversifier[0], parent->constraints.key_domain));
      eff_parent_div = parent->constraints.raw_diversifier;
    }
  } else {
    if (launder32(parent->constraints.key_domain) == 0) {
      return kErrorDelegationBadConstraint;
    }
    HARDENED_CHECK_NE(parent->constraints.key_domain, 0);
    eff_parent_div = parent->constraints.raw_diversifier;
  }

  const uint32_t *eff_child_div = NULL;
  if (launder32(child->constraints.key_domain) == 0) {
    HARDENED_CHECK_EQ(child->constraints.key_domain, 0);
    if (root_raw_diversifier == NULL) {
      return kErrorDelegationBadConstraint;
    }
    HARDENED_RETURN_IF_ERROR(
        check_zero_diversifier(child->constraints.key_diversifier));
    eff_child_div = eff_parent_div;
  } else {
    HARDENED_CHECK_NE(child->constraints.key_domain, 0);
    eff_child_div = child->constraints.raw_diversifier;
  }

  HARDENED_RETURN_IF_ERROR(
      delegation_check_domain_containment(eff_parent_div[0], eff_child_div[0]));

  uint32_t lock_div = parent->constraints.required_selector_bits &
                      (1u << kDelegationReqSelBitLockKeyDiversifier);
  if (launder32(lock_div) != 0) {
    HARDENED_CHECK_NE(lock_div, 0);
    uint32_t diff = 0;
    size_t w = 1;
    for (; launder32((uint32_t)w) < 8; ++w) {
      diff |= eff_child_div[w] ^ eff_parent_div[w];
    }
    HARDENED_CHECK_EQ(w, 8);
    if (launder32(diff) != 0) {
      return kErrorDelegationBadPolicySubsetting;
    }
    HARDENED_CHECK_EQ(diff, 0);
  } else {
    HARDENED_CHECK_EQ(lock_div, 0);
  }

  return kErrorOk;
}

rom_error_t delegation_check_constraints(
    const manifest_t *manifest, uint32_t ar_floor,
    const manifest_ext_delegation_cert_t *leaf, boot_slot_t slot,
    uint32_t root_usage_constraint) {
  if (manifest == NULL || leaf == NULL) {
    return kErrorDelegationBadConstraint;
  }

  // 0. Reserved bits in leaf and cross-protocol domain separation on manifest
  // selector_bits[11..31] == 0.
  if (launder32(leaf->constraints.usage_constraint &
                kDelegationUsageConstraintReservedMask) != 0 ||
      launder32(leaf->constraints.required_selector_bits &
                kDelegationReqSelReservedMask) != 0 ||
      launder32(manifest->usage_constraints.selector_bits &
                ~kDelegationUsageConstraintHwMask) != 0) {
    return kErrorDelegationBadConstraint;
  }
  HARDENED_CHECK_EQ(leaf->constraints.usage_constraint &
                        kDelegationUsageConstraintReservedMask,
                    0);
  HARDENED_CHECK_EQ(
      leaf->constraints.required_selector_bits & kDelegationReqSelReservedMask,
      0);
  HARDENED_CHECK_EQ(manifest->usage_constraints.selector_bits &
                        ~kDelegationUsageConstraintHwMask,
                    0);

  // 1. Mandatory stage binding ('OTB0' or 'OTRE'); wildcard 0 is forbidden.
  uint32_t target_id = leaf->constraints.target_identifier;
  if ((launder32(target_id) != CHIP_BL0_IDENTIFIER &&
       launder32(target_id) != CHIP_ROM_EXT_IDENTIFIER) ||
      launder32(manifest->identifier) != target_id) {
    return kErrorDelegationBadIdentifier;
  }
  HARDENED_CHECK_NE(target_id, 0);
  HARDENED_CHECK_EQ(manifest->identifier, target_id);

  // 2a. Structural SVN invariants (revocability cap <= 0xFFFFFFFD and
  // min <= max) fail hard (`kErrorDelegationBadConstraint`).
  if (launder32(leaf->constraints.max_security_version) >
          kDelegationMaxSecVerCap ||
      launder32(leaf->constraints.min_security_version) >
          leaf->constraints.max_security_version) {
    return kErrorDelegationBadConstraint;
  }
  HARDENED_CHECK_LE(leaf->constraints.max_security_version,
                    kDelegationMaxSecVerCap);
  HARDENED_CHECK_LE(leaf->constraints.min_security_version,
                    leaf->constraints.max_security_version);

  // 2b. Operational anti-rollback floor, SVN window, and max_key_version bound
  // fail soft (`kErrorDelegationBadVersion`).
  if (launder32(manifest->security_version) < ar_floor ||
      launder32(leaf->constraints.max_security_version) < ar_floor ||
      launder32(manifest->security_version) <
          leaf->constraints.min_security_version ||
      launder32(manifest->security_version) >
          leaf->constraints.max_security_version ||
      launder32(manifest->max_key_version) >
          leaf->constraints.max_security_version) {
    return kErrorDelegationBadVersion;
  }
  HARDENED_CHECK_GE(manifest->security_version, ar_floor);
  HARDENED_CHECK_GE(leaf->constraints.max_security_version, ar_floor);
  HARDENED_CHECK_GE(manifest->security_version,
                    leaf->constraints.min_security_version);
  HARDENED_CHECK_LE(manifest->security_version,
                    leaf->constraints.max_security_version);
  HARDENED_CHECK_LE(manifest->max_key_version,
                    leaf->constraints.max_security_version);

  // 3. Allowed slots check: reserved bits in `allowed_slots` and invalid `slot`
  // fail hard (`kErrorDelegationBadConstraint`); valid slot disallowed by valid
  // `allowed_slots` fails soft (`kErrorDelegationBadSlot`).
  if (launder32(leaf->constraints.allowed_slots &
                ~kDelegationAllowedSlotsMaskValid) != 0) {
    return kErrorDelegationBadConstraint;
  }
  HARDENED_CHECK_EQ(
      leaf->constraints.allowed_slots & ~kDelegationAllowedSlotsMaskValid, 0);

  uint32_t slot_mask = 0u;
  switch (launder32(slot)) {
    case kBootSlotA:
      HARDENED_CHECK_EQ(slot, kBootSlotA);
      slot_mask = 0x1u;
      break;
    case kBootSlotB:
      HARDENED_CHECK_EQ(slot, kBootSlotB);
      slot_mask = 0x2u;
      break;
    default:
      return kErrorDelegationBadConstraint;
  }
  HARDENED_CHECK_NE(slot_mask, 0);

  uint32_t eff_slots = (leaf->constraints.allowed_slots == 0)
                           ? kDelegationAllowedSlotsMaskValid
                           : leaf->constraints.allowed_slots;
  if (launder32(eff_slots & slot_mask) == 0) {
    return kErrorDelegationBadSlot;
  }
  HARDENED_CHECK_NE(eff_slots & slot_mask, 0);

  // 4. Mandatory downstream hardware selectors (Bits 0..10) including
  // root_usage_constraint.
  uint32_t req_sel =
      (leaf->constraints.required_selector_bits | root_usage_constraint) &
      kDelegationUsageConstraintHwMask;
  uint32_t bound_sel = (leaf->constraints.usage_constraint |
                        manifest->usage_constraints.selector_bits) &
                       kDelegationUsageConstraintHwMask;
  if (launder32(bound_sel & req_sel) != req_sel) {
    return kErrorDelegationBadConstraint;
  }
  HARDENED_CHECK_EQ(bound_sel & req_sel, req_sel);

  // 5. Evaluate hardware selectors fixed by the leaf certificate (Bits 0..10).
  uint32_t cert_sel =
      leaf->constraints.usage_constraint & kDelegationUsageConstraintHwMask;
  uint32_t dev_sel = cert_sel & 0xFFu;
  if (launder32(dev_sel) != 0) {
    HARDENED_CHECK_NE(dev_sel, 0);
    lifecycle_device_id_t hw_device_id;
    lifecycle_device_id_get(&hw_device_id);
    size_t i = 0;
    for (; launder32((uint32_t)i) < kLifecycleDeviceIdNumWords; ++i) {
      uint32_t dev_bit = dev_sel & (1u << i);
      if (launder32(dev_bit) != 0) {
        HARDENED_CHECK_NE(dev_bit, 0);
        if (launder32(leaf->constraints.device_id.device_id[i]) !=
            hw_device_id.device_id[i]) {
          return kErrorDelegationBadDeviceId;
        }
        HARDENED_CHECK_EQ(leaf->constraints.device_id.device_id[i],
                          hw_device_id.device_id[i]);
      } else {
        HARDENED_CHECK_EQ(dev_bit, 0);
      }
    }
    HARDENED_CHECK_EQ(i, kLifecycleDeviceIdNumWords);
  } else {
    HARDENED_CHECK_EQ(dev_sel, 0);
  }

  uint32_t creator_bit =
      cert_sel & (1u << kManifestSelectorBitManufStateCreator);
  if (launder32(creator_bit) != 0) {
    HARDENED_CHECK_NE(creator_bit, 0);
    uint32_t hw_creator =
        otp_read32(OTP_CTRL_PARAM_CREATOR_SW_CFG_MANUF_STATE_OFFSET);
    if (launder32(leaf->constraints.manuf_state_creator) != hw_creator) {
      return kErrorDelegationBadCreatorManufState;
    }
    HARDENED_CHECK_EQ(leaf->constraints.manuf_state_creator, hw_creator);
  } else {
    HARDENED_CHECK_EQ(creator_bit, 0);
  }

  uint32_t owner_bit = cert_sel & (1u << kManifestSelectorBitManufStateOwner);
  if (launder32(owner_bit) != 0) {
    HARDENED_CHECK_NE(owner_bit, 0);
    uint32_t hw_owner =
        otp_read32(OTP_CTRL_PARAM_OWNER_SW_CFG_MANUF_STATE_OFFSET);
    if (launder32(leaf->constraints.manuf_state_owner) != hw_owner) {
      return kErrorDelegationBadOwnerManufState;
    }
    HARDENED_CHECK_EQ(leaf->constraints.manuf_state_owner, hw_owner);
  } else {
    HARDENED_CHECK_EQ(owner_bit, 0);
  }

  uint32_t lc_bit = cert_sel & (1u << kManifestSelectorBitLifeCycleState);
  if (launder32(lc_bit) != 0) {
    HARDENED_CHECK_NE(lc_bit, 0);
    uint32_t lc_mask = leaf->constraints.life_cycle_state;
    if (launder32(lc_mask & ~kDelegationLcStateMaskValid) != 0) {
      return kErrorDelegationBadLifecycle;
    }
    HARDENED_CHECK_EQ(lc_mask & ~kDelegationLcStateMaskValid, 0);
    uint32_t current_lc_mask =
        delegation_lc_state_to_mask(lifecycle_state_get());
    if (launder32(lc_mask & current_lc_mask) == 0) {
      return kErrorDelegationBadLifecycle;
    }
    HARDENED_CHECK_NE(lc_mask & current_lc_mask, 0);
  } else {
    HARDENED_CHECK_EQ(lc_bit, 0);
  }

  return kErrorOk;
}

void delegation_resolve_diversifier(const uint32_t *root_raw_diversifier,
                                    const manifest_ext_delegation_cert_t *cert1,
                                    const manifest_ext_delegation_cert_t *cert2,
                                    uint32_t out_raw_diversifier[8]) {
  if (root_raw_diversifier != NULL) {
    memcpy(out_raw_diversifier, root_raw_diversifier, 8 * sizeof(uint32_t));
  } else {
    memset(out_raw_diversifier, 0, 8 * sizeof(uint32_t));
  }

  if (cert1 != NULL) {
    if (launder32(cert1->constraints.key_domain) != 0) {
      HARDENED_CHECK_NE(cert1->constraints.key_domain, 0);
      memcpy(out_raw_diversifier, cert1->constraints.raw_diversifier,
             8 * sizeof(uint32_t));
    } else {
      HARDENED_CHECK_EQ(cert1->constraints.key_domain, 0);
    }
  }

  if (cert2 != NULL) {
    if (launder32(cert2->constraints.key_domain) != 0) {
      HARDENED_CHECK_NE(cert2->constraints.key_domain, 0);
      memcpy(out_raw_diversifier, cert2->constraints.raw_diversifier,
             8 * sizeof(uint32_t));
    } else {
      HARDENED_CHECK_EQ(cert2->constraints.key_domain, 0);
    }
  }
}
