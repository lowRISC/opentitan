// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_DELEGATION_H_
#define OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_DELEGATION_H_

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#include "sw/device/lib/base/hardened.h"
#include "sw/device/lib/base/macros.h"
#include "sw/device/silicon_creator/lib/boot_data.h"
#include "sw/device/silicon_creator/lib/drivers/hmac.h"
#include "sw/device/silicon_creator/lib/drivers/lifecycle.h"
#include "sw/device/silicon_creator/lib/error.h"
#include "sw/device/silicon_creator/lib/manifest.h"
#include "sw/device/silicon_creator/lib/sigverify/flash_exec.h"
#include "sw/device/silicon_creator/lib/sigverify/spx_key.h"

#ifdef __cplusplus
extern "C" {
#endif

/**
 * Constants for the hardened odd-multiplier execution token fold and canonical
 * detached delegation certificate preimage.
 */
enum {
  /**
   * Initial accumulator seed for multi-tier execution token folding.
   */
  kDelegationExecSeed = 0x6d3b91e5u,

  /**
   * Odd golden-ratio multiplier (invertible mod 2^32) used between folded
   * verification shares to prevent XOR self-cancellation of identical faults.
   */
  kDelegationExecMul = 0x9e3779b1u,

  /**
   * Expected per-tier ECDSA P-256 success share (`kSigverifyEcdsaSuccess`).
   */
  kDelegationEcdsaSuccess = 0x2f06b4e0u,

  /**
   * Expected per-tier SPHINCS+ success / disabled share
   * (`kSigverifySpxSuccess` / `kSigverifySpxDisabledOtp`).
   */
  kDelegationSpxSuccess = 0x8d6c8c17u,

  /**
   * Length in bytes of the fixed domain-separation prefix `"OT-DLGC-v1\0\0"`.
   */
  kDelegationPreimagePrefixLen = 12,

  /**
   * Maximum byte length of a contiguous SPHINCS+ detached preimage buffer:
   * prefix (12 B) + Tier-2 parent SHA-256 (32 B) + cert body (188 B) +
   * delegate SPHINCS+ public key (32 B) = 264 bytes.
   */
  kDelegationSpxPreimageMaxBytes =
      kDelegationPreimagePrefixLen + kHmacDigestNumBytes +
      kManifestExtDelegationCertSignedAreaSize + sizeof(sigverify_spx_key_t),
};

static_assert((uint32_t)(kDelegationEcdsaSuccess ^ kDelegationSpxSuccess) ==
                  (uint32_t)kSigverifyFlashExec,
              "Delegation ECDSA/SPX shares must match kSigverifyFlashExec.");
static_assert(kDelegationSpxPreimageMaxBytes == 264,
              "Unexpected kDelegationSpxPreimageMaxBytes.");

/**
 * Single non-commutative odd-multiplier fold step for execution tokens.
 */
#define DELEGATION_FOLD(acc_, share_) \
  ((uint32_t)((((uint32_t)(acc_)) * kDelegationExecMul) ^ ((uint32_t)(share_))))

/**
 * Compile-time accumulator states and unmasking constants for all 3 folding
 * modes across depths 0 (Direct), 1 (Single Delegation), and 2 (Two-Tier).
 *
 * - ECDSA-only (`ROM_EXT`): folds `ec[0..depth]`.
 * - Mask ROM ECDSA-only: folds `spx_disabled_share` first, then `ec[0..depth]`.
 * - Hybrid (`ECDSA + PQ`): folds `(ec[t], pq[t])` for `t = 0..depth`.
 */
enum {
  kDelegationExecAccEc0 =
      DELEGATION_FOLD(kDelegationExecSeed, kDelegationEcdsaSuccess),
  kDelegationExecAccEc1 =
      DELEGATION_FOLD(kDelegationExecAccEc0, kDelegationEcdsaSuccess),
  kDelegationExecAccEc2 =
      DELEGATION_FOLD(kDelegationExecAccEc1, kDelegationEcdsaSuccess),

  kDelegationExecMaskEc0 = kDelegationExecAccEc0 ^ kSigverifyFlashExec,
  kDelegationExecMaskEc1 = kDelegationExecAccEc1 ^ kSigverifyFlashExec,
  kDelegationExecMaskEc2 = kDelegationExecAccEc2 ^ kSigverifyFlashExec,

  kDelegationExecAccRomSeed =
      DELEGATION_FOLD(kDelegationExecSeed, kDelegationSpxSuccess),
  kDelegationExecAccRomEc0 =
      DELEGATION_FOLD(kDelegationExecAccRomSeed, kDelegationEcdsaSuccess),
  kDelegationExecAccRomEc1 =
      DELEGATION_FOLD(kDelegationExecAccRomEc0, kDelegationEcdsaSuccess),
  kDelegationExecAccRomEc2 =
      DELEGATION_FOLD(kDelegationExecAccRomEc1, kDelegationEcdsaSuccess),

  kDelegationExecMaskRomEc0 = kDelegationExecAccRomEc0 ^ kSigverifyFlashExec,
  kDelegationExecMaskRomEc1 = kDelegationExecAccRomEc1 ^ kSigverifyFlashExec,
  kDelegationExecMaskRomEc2 = kDelegationExecAccRomEc2 ^ kSigverifyFlashExec,

  kDelegationExecAccHyb0Half =
      DELEGATION_FOLD(kDelegationExecSeed, kDelegationEcdsaSuccess),
  kDelegationExecAccHyb0 =
      DELEGATION_FOLD(kDelegationExecAccHyb0Half, kDelegationSpxSuccess),
  kDelegationExecAccHyb1Half =
      DELEGATION_FOLD(kDelegationExecAccHyb0, kDelegationEcdsaSuccess),
  kDelegationExecAccHyb1 =
      DELEGATION_FOLD(kDelegationExecAccHyb1Half, kDelegationSpxSuccess),
  kDelegationExecAccHyb2Half =
      DELEGATION_FOLD(kDelegationExecAccHyb1, kDelegationEcdsaSuccess),
  kDelegationExecAccHyb2 =
      DELEGATION_FOLD(kDelegationExecAccHyb2Half, kDelegationSpxSuccess),

  kDelegationExecMaskHyb0 = kDelegationExecAccHyb0 ^ kSigverifyFlashExec,
  kDelegationExecMaskHyb1 = kDelegationExecAccHyb1 ^ kSigverifyFlashExec,
  kDelegationExecMaskHyb2 = kDelegationExecAccHyb2 ^ kSigverifyFlashExec,
};

// Verify all intermediate accumulator states are non-zero.
static_assert(kDelegationExecAccEc0 != 0 && kDelegationExecAccEc1 != 0 &&
                  kDelegationExecAccEc2 != 0,
              "ECDSA fold accumulator must be non-zero.");
static_assert(kDelegationExecAccRomSeed != 0 && kDelegationExecAccRomEc0 != 0 &&
                  kDelegationExecAccRomEc1 != 0 &&
                  kDelegationExecAccRomEc2 != 0,
              "ROM ECDSA fold accumulator must be non-zero.");
static_assert(kDelegationExecAccHyb0Half != 0 && kDelegationExecAccHyb0 != 0 &&
                  kDelegationExecAccHyb1Half != 0 &&
                  kDelegationExecAccHyb1 != 0 &&
                  kDelegationExecAccHyb2Half != 0 &&
                  kDelegationExecAccHyb2 != 0,
              "Hybrid fold accumulator must be non-zero.");

// Verify all 9 masks are non-zero and never trivially equal to
// kSigverifyFlashExec.
static_assert(
    (uint32_t)kDelegationExecMaskEc0 != 0 &&
        (uint32_t)kDelegationExecMaskEc0 != (uint32_t)kSigverifyFlashExec &&
        (uint32_t)kDelegationExecMaskEc1 != 0 &&
        (uint32_t)kDelegationExecMaskEc1 != (uint32_t)kSigverifyFlashExec &&
        (uint32_t)kDelegationExecMaskEc2 != 0 &&
        (uint32_t)kDelegationExecMaskEc2 != (uint32_t)kSigverifyFlashExec &&
        (uint32_t)kDelegationExecMaskRomEc0 != 0 &&
        (uint32_t)kDelegationExecMaskRomEc0 != (uint32_t)kSigverifyFlashExec &&
        (uint32_t)kDelegationExecMaskRomEc1 != 0 &&
        (uint32_t)kDelegationExecMaskRomEc1 != (uint32_t)kSigverifyFlashExec &&
        (uint32_t)kDelegationExecMaskRomEc2 != 0 &&
        (uint32_t)kDelegationExecMaskRomEc2 != (uint32_t)kSigverifyFlashExec &&
        (uint32_t)kDelegationExecMaskHyb0 != 0 &&
        (uint32_t)kDelegationExecMaskHyb0 != (uint32_t)kSigverifyFlashExec &&
        (uint32_t)kDelegationExecMaskHyb1 != 0 &&
        (uint32_t)kDelegationExecMaskHyb1 != (uint32_t)kSigverifyFlashExec &&
        (uint32_t)kDelegationExecMaskHyb2 != 0 &&
        (uint32_t)kDelegationExecMaskHyb2 != (uint32_t)kSigverifyFlashExec,
    "All 9 execution masks must be non-zero and non-trivial.");

// Verify all 9 masks are pairwise distinct.
static_assert(kDelegationExecMaskEc0 != kDelegationExecMaskEc1 &&
                  kDelegationExecMaskEc0 != kDelegationExecMaskEc2 &&
                  kDelegationExecMaskEc0 != kDelegationExecMaskRomEc0 &&
                  kDelegationExecMaskEc0 != kDelegationExecMaskRomEc1 &&
                  kDelegationExecMaskEc0 != kDelegationExecMaskRomEc2 &&
                  kDelegationExecMaskEc0 != kDelegationExecMaskHyb0 &&
                  kDelegationExecMaskEc0 != kDelegationExecMaskHyb1 &&
                  kDelegationExecMaskEc0 != kDelegationExecMaskHyb2 &&
                  kDelegationExecMaskEc1 != kDelegationExecMaskEc2 &&
                  kDelegationExecMaskEc1 != kDelegationExecMaskRomEc0 &&
                  kDelegationExecMaskEc1 != kDelegationExecMaskRomEc1 &&
                  kDelegationExecMaskEc1 != kDelegationExecMaskRomEc2 &&
                  kDelegationExecMaskEc1 != kDelegationExecMaskHyb0 &&
                  kDelegationExecMaskEc1 != kDelegationExecMaskHyb1 &&
                  kDelegationExecMaskEc1 != kDelegationExecMaskHyb2 &&
                  kDelegationExecMaskEc2 != kDelegationExecMaskRomEc0 &&
                  kDelegationExecMaskEc2 != kDelegationExecMaskRomEc1 &&
                  kDelegationExecMaskEc2 != kDelegationExecMaskRomEc2 &&
                  kDelegationExecMaskEc2 != kDelegationExecMaskHyb0 &&
                  kDelegationExecMaskEc2 != kDelegationExecMaskHyb1 &&
                  kDelegationExecMaskEc2 != kDelegationExecMaskHyb2 &&
                  kDelegationExecMaskRomEc0 != kDelegationExecMaskRomEc1 &&
                  kDelegationExecMaskRomEc0 != kDelegationExecMaskRomEc2 &&
                  kDelegationExecMaskRomEc0 != kDelegationExecMaskHyb0 &&
                  kDelegationExecMaskRomEc0 != kDelegationExecMaskHyb1 &&
                  kDelegationExecMaskRomEc0 != kDelegationExecMaskHyb2 &&
                  kDelegationExecMaskRomEc1 != kDelegationExecMaskRomEc2 &&
                  kDelegationExecMaskRomEc1 != kDelegationExecMaskHyb0 &&
                  kDelegationExecMaskRomEc1 != kDelegationExecMaskHyb1 &&
                  kDelegationExecMaskRomEc1 != kDelegationExecMaskHyb2 &&
                  kDelegationExecMaskRomEc2 != kDelegationExecMaskHyb0 &&
                  kDelegationExecMaskRomEc2 != kDelegationExecMaskHyb1 &&
                  kDelegationExecMaskRomEc2 != kDelegationExecMaskHyb2 &&
                  kDelegationExecMaskHyb0 != kDelegationExecMaskHyb1 &&
                  kDelegationExecMaskHyb0 != kDelegationExecMaskHyb2 &&
                  kDelegationExecMaskHyb1 != kDelegationExecMaskHyb2,
              "All 9 execution token masks must be pairwise distinct.");

/**
 * Compile-time unmasking tables indexed by delegation depth (`0..2`, i.e.,
 * `count - 1`).
 */
extern const uint32_t kDelegationMaskEc[kDelegationMaxDepth + 1];
extern const uint32_t kDelegationMaskRomEc[kDelegationMaxDepth + 1];
extern const uint32_t kDelegationMaskHyb[kDelegationMaxDepth + 1];

/**
 * Canonical 12-byte domain-separation prefix `"OT-DLGC-v1\0\0"`.
 */
extern const uint8_t kDelegationPreimagePrefix[kDelegationPreimagePrefixLen];

/**
 * Deterministically folds `count` (`1..3`, corresponding to depth `0..2`)
 * `ROM_EXT` ECDSA-only verification shares and unmasks with
 * `kDelegationMaskEc` to produce `kSigverifyFlashExec` iff all shares match.
 *
 * Returns `0` (not `kSigverifyFlashExec`) if `count` is outside `[1..3]`.
 *
 * @param ec_shares Array of `count` per-tier ECDSA verification shares.
 * @param count Number of verified tiers (`depth + 1`, must be in `1..3`).
 * @return Unmasked execution token (`kSigverifyFlashExec` on exact match).
 */
OT_WARN_UNUSED_RESULT
uint32_t delegation_fold_ecdsa_shares(const uint32_t *ec_shares, size_t count);

/**
 * Deterministically folds `spx_disabled_share` unconditionally followed by
 * `count` (`1..3`, corresponding to depth `0..2`) Mask ROM ECDSA verification
 * shares, then unmasks with `kDelegationMaskRomEc` to produce
 * `kSigverifyFlashExec` iff `spx_disabled_share == kSigverifySpxDisabledOtp`
 * and all ECDSA shares match.
 *
 * Kept branchless and separate from `delegation_fold_ecdsa_shares()` so a
 * single-bit mode-flag fault cannot skip folding `spx_disabled_share`.
 * Returns `0` (not `kSigverifyFlashExec`) if `count` is outside `[1..3]`.
 *
 * @param ec_shares Array of `count` per-tier ECDSA verification shares.
 * @param count Number of verified tiers (`depth + 1`, must be in `1..3`).
 * @param spx_disabled_share OTP SPX-disabled share
 * (`kSigverifySpxDisabledOtp`).
 * @return Unmasked execution token (`kSigverifyFlashExec` on exact match).
 */
OT_WARN_UNUSED_RESULT
uint32_t delegation_fold_rom_ecdsa_shares(const uint32_t *ec_shares,
                                          size_t count,
                                          uint32_t spx_disabled_share);

/**
 * Deterministically folds `count` (`1..3`, corresponding to depth `0..2`)
 * paired `(ec_shares[t], pq_shares[t])` hybrid verification shares and unmasks
 * with `kDelegationMaskHyb` to produce `kSigverifyFlashExec` iff all shares
 * match.
 *
 * Returns `0` (not `kSigverifyFlashExec`) if `count` is outside `[1..3]`.
 *
 * @param ec_shares Array of `count` per-tier ECDSA verification shares.
 * @param pq_shares Array of `count` per-tier PQC verification shares.
 * @param count Number of verified tiers (`depth + 1`, must be in `1..3`).
 * @return Unmasked execution token (`kSigverifyFlashExec` on exact match).
 */
OT_WARN_UNUSED_RESULT
uint32_t delegation_fold_hybrid_shares(const uint32_t *ec_shares,
                                       const uint32_t *pq_shares, size_t count);

/**
 * Computes the canonical SHA-256 digest of a delegation certificate's detached
 * preimage:
 *   `"OT-DLGC-v1\0\0"` (12 B)
 *   || `[SHA256_BE(parent_cert[0..251]) (32 B) if parent_cert != NULL]`
 *   || `cert[0..187]` (188 B)
 *   || `[delegate_pq_key (delegate_pq_key_len B) if non-NULL && len > 0]`
 *
 * For Tier 2 (`parent_cert != NULL`), the parent certificate hash is ALWAYS
 * computed in standard FIPS 180-4 big-endian byte order (`DIGEST_SWAP = 1`)
 * over all 252 bytes of `parent_cert`.
 *
 * @param cert Certificate being verified.
 * @param parent_cert Parent Tier-1 certificate for Tier 2, or `NULL` for
 *                    Tier 1.
 * @param delegate_pq_key Optional companion delegate PQC public key bound into
 *                        the signature preimage, or `NULL` for ECDSA-only.
 * @param delegate_pq_key_len Length in bytes of `delegate_pq_key` (0 if
 *                            omitted).
 * @param big_endian_digest If false, outputs OTBN little-endian digest order;
 *                          if true, outputs standard FIPS 180-4 big-endian byte
 *                          order.
 * @param[out] digest Computed SHA-256 digest.
 */
void delegation_cert_digest_compute(
    const manifest_ext_delegation_cert_t *cert,
    const manifest_ext_delegation_cert_t *parent_cert,
    const void *delegate_pq_key, size_t delegate_pq_key_len,
    bool big_endian_digest, hmac_digest_t *digest);

/**
 * Builds the contiguous canonical detached preimage buffer for hybrid SPHINCS+
 * verification (`sigverify_spx_verify` / `spx_verify`).
 *
 * Layout written into `out`:
 *   `"OT-DLGC-v1\0\0"` (12 B)
 *   || `[SHA256_BE(parent_cert[0..251]) (32 B) if parent_cert != NULL]`
 *   || `cert[0..187]` (188 B)
 *   || `[delegate_spx_key (32 B) if delegate_spx_key != NULL]`
 *
 * @param cert Certificate being verified.
 * @param parent_cert Parent Tier-1 certificate for Tier 2, or `NULL` for
 *                    Tier 1.
 * @param delegate_spx_key Optional 32-byte delegate SPHINCS+ public key.
 * @param[out] out Output buffer of at least `kDelegationSpxPreimageMaxBytes`
 *                 (264) bytes.
 * @return Exact number of bytes written to `out` (200, 232, or 264).
 */
OT_WARN_UNUSED_RESULT
size_t delegation_build_spx_preimage(
    const manifest_ext_delegation_cert_t *cert,
    const manifest_ext_delegation_cert_t *parent_cert,
    const sigverify_spx_key_t *delegate_spx_key,
    uint8_t out[kDelegationSpxPreimageMaxBytes]);

/**
 * Classifies a boot/delegation error as a hard failure (immediate secure halt,
 * no slot fallback) vs. a soft slot failure (fallback to alternate slot
 * permitted per Base RFC Section 4.3.5).
 *
 * Returns `kHardenedBoolFalse` ONLY for soft slot errors
 * (`kErrorDelegationBadSlot`, `kErrorDelegationBadVersion`,
 * `kErrorBootPolicyRollback`, `kErrorBootPolicyBadIdentifier`), and
 * `kHardenedBoolTrue` (fail-closed) for all structural, cryptographic, and
 * containment errors.
 *
 * @param err Error code returned by slot verification.
 * @return `kHardenedBoolTrue` if hard error (no fallback), `kHardenedBoolFalse`
 *         if soft slot error.
 */
OT_WARN_UNUSED_RESULT
hardened_bool_t delegation_is_hard_error(rom_error_t err);

/**
 * Maps a `lifecycle_state_t` to the 5-bit `life_cycle_state` constraint mask:
 * - Bit 0 (0x01): `kLcStateTest`
 * - Bit 1 (0x02): `kLcStateDev`
 * - Bit 2 (0x04): `kLcStateProd`
 * - Bit 3 (0x08): `kLcStateProdEnd`
 * - Bit 4 (0x10): `kLcStateRma`
 * - Unknown state: `0` (fail-closed).
 *
 * @param state Hardware lifecycle state.
 * @return Corresponding 1-hot bitmask, or `0` for unrecognized states.
 */
OT_WARN_UNUSED_RESULT
uint32_t delegation_lc_state_to_mask(lifecycle_state_t state);

/**
 * Maps an `owner_app_domain_t` to its explicit monotonic privilege rank:
 * - `kOwnerAppDomainProd` -> 3
 * - `kOwnerAppDomainDev`  -> 2
 * - `kOwnerAppDomainTest` -> 1
 * - Any other value       -> 0 (invalid).
 *
 * @param domain Application key domain identifier.
 * @return Explicit privilege rank (`1..3`), or `0` if unrecognized.
 */
OT_WARN_UNUSED_RESULT
uint32_t delegation_domain_privilege_level(uint32_t domain);

/**
 * Verifies that `child_domain` does not escalate privilege above
 * `parent_domain` (`Test < Dev < Prod`).
 *
 * A wildcard `child_domain == 0` is treated as inheriting `parent_domain`
 * (still requiring `parent_domain` to be valid).
 *
 * Caller Obligation (Depth 1 & Depth 2):
 * - In `ROM_EXT` Depth-1 boot (`cert_count == 1`),
 * `delegation_check_containment` is not invoked; callers MUST call
 * `delegation_check_domain_containment( root_key->key_domain,
 * cert1->constraints.key_domain)` explicitly and MUST verify
 * `cert1->delegate_key_alg == root_key->key_alg`.
 * - In both Mask ROM and `ROM_EXT`, callers MUST always verify Tier-1
 *   `cert1->delegate_key_alg` against the active Tier-0 Root algorithm policy.
 *
 * @param parent_domain Parent effective key domain (must be Prod/Dev/Test).
 * @param child_domain Child key domain (Prod/Dev/Test, or 0 for inheritance).
 * @return `kErrorOk` if monotonic, else `kErrorDelegationBadPolicySubsetting`.
 */
OT_WARN_UNUSED_RESULT
rom_error_t delegation_check_domain_containment(uint32_t parent_domain,
                                                uint32_t child_domain);

/**
 * Validates the static structure and field invariants of a single delegation
 * certificate.
 *
 * Structural/malformed certificate errors return hard error codes
 * (`kErrorDelegationBadCertType`, `kErrorDelegationBadIdentifier`,
 * `kErrorDelegationBadLifecycle`, `kErrorDelegationBadConstraint`), never soft
 * slot-fallback errors
 * (`kErrorDelegationBadVersion`/`kErrorDelegationBadSlot`).
 *
 * Enforces:
 * - `cert_type == expected_cert_type` (`kCertTypeIntermediate` or
 *   `kCertTypeLeaf`) -> else `kErrorDelegationBadCertType`
 * - `version == kDelegationCertVersion1` -> else
 * `kErrorDelegationBadConstraint`
 * - `target_identifier == expected_target_id` (must be `CHIP_BL0_IDENTIFIER`
 *   or `CHIP_ROM_EXT_IDENTIFIER`; wildcard 0 rejected) -> else
 *   `kErrorDelegationBadIdentifier`
 * - `min_security_version <= max_security_version <= 0xFFFFFFFDu` -> else
 *   `kErrorDelegationBadConstraint`
 * - `(allowed_slots & ~0x3u) == 0` -> else `kErrorDelegationBadConstraint`
 * - `(usage_constraint & 0xFFFF8000u) == 0` -> else
 *   `kErrorDelegationBadConstraint`
 * - `(required_selector_bits & 0xFFFFF000u) == 0` -> else
 *   `kErrorDelegationBadConstraint`
 * - If Bit 10 set: `life_cycle_state != 0 && (life_cycle_state & ~0x1Fu) == 0`
 *   -> else `kErrorDelegationBadLifecycle`
 * - `key_domain` rules: if `key_domain == 0`, rejected unless
 *   `allow_wildcard_domain == kHardenedBoolTrue` AND
 *   `key_diversifier[0..6] == {0}`; otherwise requires a valid
 *   `Prod`/`Dev`/`Test` domain -> else `kErrorDelegationBadConstraint`.
 *
 * Caller Obligation: Callers MUST separately verify `cert1->delegate_key_alg`
 * against the Tier-0 Root algorithm policy and, for `ROM_EXT` Depth 1, enforce
 * `delegation_check_domain_containment(root_key->key_domain,
 * cert1->constraints.key_domain)`.
 *
 * @param cert Delegation certificate to validate.
 * @param expected_cert_type Expected role (`kCertTypeIntermediate` or
 *                           `kCertTypeLeaf`).
 * @param expected_target_id Expected boot-stage identifier (`'OTB0'` or
 *                           `'OTRE'`).
 * @param allow_wildcard_domain `kHardenedBoolFalse` in Mask ROM;
 *                              `kHardenedBoolTrue` in `ROM_EXT`.
 * @return `kErrorOk` or a hard `kErrorDelegationBad*` error.
 */
OT_WARN_UNUSED_RESULT
rom_error_t delegation_validate_cert_structure(
    const manifest_ext_delegation_cert_t *cert, uint32_t expected_cert_type,
    uint32_t expected_target_id, hardened_bool_t allow_wildcard_domain);

/**
 * Hardened 2-tier policy containment check ensuring `child` (Cert_2) is a
 * strict subset of or equal to `parent` (Cert_1) across all policy dimensions.
 *
 * When `root_raw_diversifier` is non-NULL (`ROM_EXT` mode), wildcard
 * `key_domain == 0` inherits top-down (`root -> parent -> child`) and
 * `root_raw_diversifier[0] -> parent.key_domain` monotonicity is also enforced.
 * When `root_raw_diversifier` is NULL (Mask ROM mode), wildcard
 * `key_domain == 0` is rejected.
 *
 * Caller Obligation: Callers MUST still verify `parent->delegate_key_alg`
 * against the Tier-0 Root algorithm policy (this function verifies
 * `child->delegate_key_alg == parent->delegate_key_alg`).
 *
 * @param parent Tier-1 Intermediate certificate.
 * @param child Tier-2 Leaf certificate.
 * @param root_raw_diversifier Optional pointer to 8-word root key
 *                             `raw_diversifier` (`NULL` in Mask ROM).
 * @return `kErrorOk`, `kErrorDelegationBadPolicySubsetting`, or
 *         `kErrorDelegationBadConstraint`.
 */
OT_WARN_UNUSED_RESULT
rom_error_t delegation_check_containment(
    const manifest_ext_delegation_cert_t *parent,
    const manifest_ext_delegation_cert_t *child,
    const uint32_t *root_raw_diversifier);

/**
 * Evaluates leaf delegation certificate constraints against the target payload
 * manifest, anti-rollback floor, active slot, and physical hardware (OTP and
 * Lifecycle Controller).
 *
 * Error Classification:
 * - Structural/malformed leaf invariants (`max_security_version > 0xFFFFFFFD`,
 *   `min > max`, `(allowed_slots & ~0x3u) != 0`, invalid `slot`, reserved bits)
 *   return HARD `kErrorDelegationBadConstraint`.
 * - Operational SVN/anti-rollback failures (`manifest.security_version` vs
 *   `ar_floor` or `[min, max]`, `leaf.max < ar_floor`,
 *   `manifest.max_key_version > max`) return SOFT `kErrorDelegationBadVersion`.
 * - Valid `allowed_slots` disallowing valid `slot` (`kBootSlotA`/`kBootSlotB`)
 *   returns SOFT `kErrorDelegationBadSlot`.
 *
 * @param manifest Target image manifest (`ROM_EXT` or `BL0`).
 * @param ar_floor Active on-device anti-rollback floor for this boot stage.
 * @param leaf Verified leaf delegation certificate.
 * @param slot Active NVM boot slot (`kBootSlotA` or `kBootSlotB`).
 * @param root_usage_constraint Hardware selector bits inherited from the root
 *                              key (`0` in Mask ROM;
 *                              `root_key->usage_constraint` in `ROM_EXT`).
 * @return `kErrorOk` or the specific `kErrorDelegationBad*` error.
 */
OT_WARN_UNUSED_RESULT
rom_error_t delegation_check_constraints(
    const manifest_t *manifest, uint32_t ar_floor,
    const manifest_ext_delegation_cert_t *leaf, boot_slot_t slot,
    uint32_t root_usage_constraint);

/**
 * Resolves the effective 8-word `raw_diversifier` (`key_domain ||
 * key_diversifier[7]`) top-down across `root_raw_diversifier -> cert1 ->
 * cert2`.
 *
 * Any tier with `key_domain == 0` inherits its immediate parent's effective
 * `raw_diversifier` (never jumping past `cert1` back to `root`).
 *
 * @param root_raw_diversifier Optional 8-word root key `raw_diversifier`
 *                             (`NULL` in Mask ROM).
 * @param cert1 Optional Tier-1 certificate (`NULL` in Direct Boot).
 * @param cert2 Optional Tier-2 certificate (`NULL` in Direct / 1-Tier Boot).
 * @param[out] out_raw_diversifier Effective 8-word `raw_diversifier`.
 */
void delegation_resolve_diversifier(const uint32_t *root_raw_diversifier,
                                    const manifest_ext_delegation_cert_t *cert1,
                                    const manifest_ext_delegation_cert_t *cert2,
                                    uint32_t out_raw_diversifier[8]);

#ifdef __cplusplus
}
#endif

#endif  // OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_DELEGATION_H_
