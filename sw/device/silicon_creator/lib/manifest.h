// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_MANIFEST_H_
#define OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_MANIFEST_H_

#include <limits.h>
#include <stddef.h>

#include "sw/device/lib/base/macros.h"
#include "sw/device/silicon_creator/lib/base/chip.h"
#include "sw/device/silicon_creator/lib/drivers/lifecycle.h"
#include "sw/device/silicon_creator/lib/epmp_state.h"
#include "sw/device/silicon_creator/lib/error.h"
#include "sw/device/silicon_creator/lib/keymgr_dpe_binding_value.h"
#include "sw/device/silicon_creator/lib/sigverify/ecdsa_p256_key.h"
#include "sw/device/silicon_creator/lib/sigverify/mldsa87_key.h"
#include "sw/device/silicon_creator/lib/sigverify/rsa_key.h"
#include "sw/device/silicon_creator/lib/sigverify/spx_key.h"

#ifdef __cplusplus
extern "C" {
#endif  // __cplusplus

/**
 * Usage constraints.
 *
 * This struct is used to constrain a boot stage image to a set of devices based
 * on their device IDs, creator and/or owner manufacturing states, and life
 * cycle states. Bits of `selector_bits` determine which fields (or individual
 * words of a field as in the case of `device_id`) must be read from the
 * hardware during verification. Unselected fields must be set to
 * `MANIFEST_USAGE_CONSTRAINT_UNSELECTED_WORD_VAL` to be able to generate a
 * consistent value during verification.
 */
typedef struct manifest_usage_constraints {
  /**
   * Usage constraint selector bits.
   *
   * The bits of this field are mapped to the remaining fields as follows:
   * - Bits 0-7: `device_id[0-7]`
   * - Bit 8   : `manuf_state_creator`
   * - Bit 9   : `manuf_state_owner`
   * - Bit 10  : `life_cycle_state`
   */
  uint32_t selector_bits;
  /**
   * Device identifier value which is compared against the `DEVICE_ID` value
   * stored in the `HW_CFG0` partition in OTP.
   *
   * Mapped to bits 0-7 of `selector_bits`.
   */
  lifecycle_device_id_t device_id;
  /**
   * Device Silicon Creator manufacting status compared against the
   * `CREATOR_SW_MANUF_STATUS` value stored in the `CREATOR_SW_CFG` partition in
   * OTP.
   *
   * Mapped to bit 8 of `selector_bits`.
   */
  uint32_t manuf_state_creator;
  /**
   * Device Silicon Owner manufacturing status compared against the
   * `OWNER_SW_MANUF_STATUS` value stored in the `OWNER_SW_CFG` partition in
   * OTP.
   *
   * Mapped to bit 9 of `selector_bits`.
   */
  uint32_t manuf_state_owner;
  /**
   * Device life cycle status compared against the status reported by the life
   * cycle controller.
   *
   * Mapped to bit 10 of `selector_bits`.
   */
  uint32_t life_cycle_state;
} manifest_usage_constraints_t;

/**
 * Value to use for unselected usage constraint words.
 */
#define MANIFEST_USAGE_CONSTRAINT_UNSELECTED_WORD_VAL 0xA5A5A5A5

/**
 * `selector_bits` bit indices for usage constraints fields.
 */
enum {
  /**
   * Bits mapped to the `device_id` field.
   */
  kManifestSelectorBitDeviceIdFirst = 0,
  kManifestSelectorBitDeviceIdLast = 7,

  /**
   * Bit mapped to the `manuf_state_creator` field.
   */
  kManifestSelectorBitManufStateCreator = 8,
  /**
   * Bit mapped to the `manuf_state_owner` field.
   */
  kManifestSelectorBitManufStateOwner = 9,
  /**
   * Bit mapped to the `life_cycle_state` field.
   */
  kManifestSelectorBitLifeCycleState = 10,
};

/**
 * Manifest timestamp.
 */
typedef struct manifest_timestamp {
  /**
   * Least significant word of the timestamp.
   */
  uint32_t timestamp_low;
  /**
   * Most significant word of the timestamp.
   */
  uint32_t timestamp_high;
} manifest_timestamp_t;

/**
 * Manifest extensions table entry.
 *
 * An extension with index `i` exists if the `identifier` of the `i`th entry in
 * the extension table matches the `identifier` of the extension and its
 * `offset` is greater than zero.
 */
typedef struct manifest_ext_table_entry {
  /**
   * Extension identifier.
   *
   * Must match the `identifier` value in the extension's header.
   */
  uint32_t identifier;
  /**
   * Offset of this extension relative to the start of the manifest.
   */
  uint32_t offset;
} manifest_ext_table_entry_t;

/**
 * Manifest extensions table.
 */
typedef struct manifest_ext_table {
  manifest_ext_table_entry_t entries[CHIP_MANIFEST_EXT_TABLE_ENTRY_COUNT];
} manifest_ext_table_t;

/**
 * Manifest version.
 */
typedef struct manifest_version {
  /**
   * Minor manifest format version.
   *
   * ROM doesn't check this field. Thus, this field can be used to update the
   * manifest format without breaking the forward compatibility of ROM.
   */
  uint16_t minor;
  /**
   * Major manifest format version.
   *
   * This field can be used to maintain or break forward compatibility in ROM
   * while preserving backward compatibility in ROM_EXT. ROM requires the major
   * version to be `kManifestFormatVersionMajor2`.
   */
  uint16_t major;
} manifest_version_t;

/**
 * Manifest versions.
 */
enum {
  kManifestVersionMajor1 = CHIP_MANIFEST_VERSION_MAJOR_1,
  kManifestVersionMajor2 = CHIP_MANIFEST_VERSION_MAJOR_2,
  kManifestVersionMinor1 = CHIP_MANIFEST_VERSION_MINOR_1,
};

/**
 * Manifest for boot stage images stored in flash.
 *
 * OpenTitan secure boot, at a minimum, consists of three boot stages: ROM,
 * ROM_EXT, and the first owner boot stage, e.g. BL0. ROM is stored in the
 * read-only ROM while remaining stages are stored in flash. This structure
 * must be placed at the start of ROM_EXT and first owner boot stage images so
 * that ROM and ROM_EXT can verify the integrity and authenticity of the next
 * stage and configure peripherals as needed before handing over execution.
 *
 * Use of this struct for stages following the first owner boot stage is
 * optional.
 *
 * Note: The definitions in
 * sw/host/rom_ext_image_tools/signer/image/src/manifest.rs must be updated if
 * this struct is modified. Please see the instructions in that file.
 */
typedef struct manifest {
  /**
   * The kManifestVersionMajor2 manifest only ecdsa-p256-sha256 signature.
   *
   * On-target verification should also integrate usage constraints comparison
   * to signature verification to harden it against potential attacks. During
   * verification, the digest of an image should be computed by first reading
   * the usage constraints from the hardware and then concatenating the rest of
   * the image:
   *
   *   digest = SHA256(usage_constraints_from_hw || rest_of_the_image)
   *
   * The start and the length of the region that should be concatenated to the
   * usage constraints read from the hardware can be obtained using
   * `manifest_digest_region_get()`.
   */
  /**
   * ECDSA P256 signature of the image.
   *
   * ECDSA P256 signature of the image generated using a NIST P256 ECC key
   * and the SHA-256 hash function.
   */
  ecdsa_p256_signature_t ecdsa_signature;
  /**
   * Reserved bytes for signature.
   */
  uint32_t reserved_signature[40];
  /**
   * Reserved bytes. These bytes are not signed by the signature above.
   *
   * The signed region of an image starts immediately after this field and ends
   * at the end of the image.
   */
  uint32_t reserved_unsigned[40];
  /**
   * Usage constraints.
   */
  manifest_usage_constraints_t usage_constraints;
  /**
   * Signer's ECDSA NIST P256 ECC public key.
   */
  ecdsa_p256_public_key_t ecdsa_public_key;
  /**
   * Reserved bytes for public key.
   */
  uint32_t reserved_public_key[40];
  /**
   * Reserved bytes.
   *
   * When allocating reserved bytes, please allocate from the end of this field
   * to allow for the potential size expansion of the public key field above.
   */
  uint32_t reserved[40];
  /**
   * Address translation (hardened boolean).
   */
  uint32_t address_translation;
  /**
   * Manifest identifier.
   */
  uint32_t identifier;
  /**
   * Manifest format major and minor version.
   *
   * These version values can be used to maintain or break forward compatibility
   * in ROM while preserving backward compatibility in ROM_EXT. ROM requires the
   * major version to be `kManifestVersionMajor2`.
   */
  manifest_version_t manifest_version;
  /**
   * Offset of the end of the signed region relative to the start of the
   * manifest.
   */
  uint32_t signed_region_end;
  /**
   * Length of the image including the manifest in bytes.
   *
   * Note that the length includes the signature but the signature is excluded
   * from the signed region.
   */
  uint32_t length;
  /**
   * Image major version.
   */
  uint32_t version_major;
  /**
   * Image minor version.
   */
  uint32_t version_minor;
  /**
   * Security version of the image used for anti-rollback protection.
   */
  uint32_t security_version;
  /**
   * Image timestamp.
   *
   * Unix timestamp that gives the creation time of the image, seconds since
   * 00:00:00 on January 1, 1970 UTC (the Unix Epoch).
   */
  manifest_timestamp_t timestamp;
  /**
   * Binding value used by key manager to derive secret values.
   *
   * A change in this value changes the secret value of key manager, and
   * consequently, the versioned keys and identity seeds generated at subsequent
   * boot stages.
   */
  keymgr_dpe_binding_value_t binding_value;
  /**
   * Maximum allowed version for keys generated at the next boot stage.
   */
  uint32_t max_key_version;
  /**
   * Offset of the start of the executable region of the image from the start
   * of the manifest in bytes.
   */
  uint32_t code_start;
  /**
   * Offset of the end of the executable region (exclusive) of the image from
   * the start of the manifest in bytes.
   */
  uint32_t code_end;
  /**
   * Offset of the first instruction to execute in the image from the start of
   * the manifest in bytes.
   */
  uint32_t entry_point;
  /**
   * Extensions.
   */
  manifest_ext_table_t extensions;
} manifest_t;

OT_ASSERT_MEMBER_OFFSET(manifest_t, ecdsa_signature, 0);
OT_ASSERT_MEMBER_OFFSET(manifest_t, reserved_signature, 64);
OT_ASSERT_MEMBER_OFFSET(manifest_t, reserved_unsigned, 224);
OT_ASSERT_MEMBER_OFFSET(manifest_t, usage_constraints, 384);
OT_ASSERT_MEMBER_OFFSET(manifest_t, ecdsa_public_key, 432);
OT_ASSERT_MEMBER_OFFSET(manifest_t, reserved_public_key, 496);
OT_ASSERT_MEMBER_OFFSET(manifest_t, reserved, 656);
OT_ASSERT_MEMBER_OFFSET(manifest_t, address_translation, 816);
OT_ASSERT_MEMBER_OFFSET(manifest_t, identifier, 820);
OT_ASSERT_MEMBER_OFFSET(manifest_t, manifest_version, 824);
OT_ASSERT_MEMBER_OFFSET(manifest_t, signed_region_end, 828);
OT_ASSERT_MEMBER_OFFSET(manifest_t, length, 832);
OT_ASSERT_MEMBER_OFFSET(manifest_t, version_major, 836);
OT_ASSERT_MEMBER_OFFSET(manifest_t, version_minor, 840);
OT_ASSERT_MEMBER_OFFSET(manifest_t, security_version, 844);
OT_ASSERT_MEMBER_OFFSET(manifest_t, timestamp, 848);
OT_ASSERT_MEMBER_OFFSET(manifest_t, binding_value, 856);
OT_ASSERT_MEMBER_OFFSET(manifest_t, max_key_version, 888);
OT_ASSERT_MEMBER_OFFSET(manifest_t, code_start, 892);
OT_ASSERT_MEMBER_OFFSET(manifest_t, code_end, 896);
OT_ASSERT_MEMBER_OFFSET(manifest_t, entry_point, 900);
OT_ASSERT_MEMBER_OFFSET(manifest_t, extensions, 904);
OT_ASSERT_SIZE(manifest_t, CHIP_MANIFEST_SIZE);

/**
 * Region of an image that should be included in the digest computation.
 */
typedef struct manifest_digest_region {
  /**
   * Start of the region.
   */
  const void *start;
  /**
   * Length of the region in bytes.
   */
  size_t length;
} manifest_digest_region_t;

/**
 * Required manifest extension header.
 */
typedef struct manifest_ext_header {
  /**
   * Identifier.
   *
   * A high HW constant with a realively high HD from other extensions'
   * identifiers.
   */
  uint32_t identifier;
  /**
   * Name.
   *
   * 4 ASCII characters for ease of debugging.
   */
  uint32_t name;
} manifest_ext_header_t;

/**
 * Extension identifiers and names.
 */
enum {
  /**
   * Identifiers.
   *
   * These are high HW constants with a relatively high HD from each other.
   */
  kManifestExtIdSpxKey = 0x94ac01ec,
  kManifestExtIdSpxSignature = 0xad77f84a,
  kManifestExtIdSecVerWrite = 0x3f086a41,
  kManifestExtIdMldsa87Key = 0xa3e247b8,
  kManifestExtIdMldsa87Signature = 0x4714ac7d,
  kManifestExtIdDelegationCert = 0xcb49a2b1,
  kManifestExtIdDelegationCertSpx = 0xb6ea8a5c,
  kManifestExtIdDelegationCertMldsa = 0x5caa663b,

  /**
   * Fixed manifest extension table indices for variable-length delegation
   * containers.
   */
  kManifestExtTableIndexDelegationCert = 8,
  kManifestExtTableIndexDelegationCertPq = 9,

  /**
   * ASCII "ISFB".
   *
   * Integration Specific Firmware Binding (ISFB) extension.
   */
  kManifestExtIdIsfb = 0x42465349,
  /**
   * ASCII "ISFE".
   *
   * Integration Specific Firmware Binding (ISFB) erase policy extension.
   */
  kManifestExtIdIsfbErase = 0x45465349,
  /**
   * ASCII "OWTB".
   */
  kManifestExtIdOwnerTransferBlob = 0x4254574f,
  /**
   * ASCII "EXT0".
   */
  kManifestExtNameSpxKey = 0x30545845,
  /**
   * ASCII "EXT1".
   */
  kManifestExtNameSpxSignature = 0x31545845,
  /**
   * ASCII "ML8K".
   */
  kManifestExtNameMldsa87Key = 0x4b384c4d,
  /**
   * ASCII "ML8S".
   */
  kManifestExtNameMldsa87Signature = 0x53384c4d,
  /**
   * ASCII "DLGC".
   */
  kManifestExtNameDelegationCert = 0x43474c44,
  /**
   * ASCII "DLGS".
   */
  kManifestExtNameDelegationCertSpx = 0x53474c44,
  /**
   * ASCII "DLGM" (reserved for ML-DSA-87 delegation).
   */
  kManifestExtNameDelegationCertMldsa = 0x4d474c44,
};

/**
 * Manifest extension: SPHINCS+ public key.
 */
typedef struct manifest_ext_spx_key {
  /**
   * Required manifest header.
   */
  manifest_ext_header_t header;
  /**
   * SPHINCS+ public key used to sign the image.
   */
  sigverify_spx_key_t key;
} manifest_ext_spx_key_t;

/**
 * Manifest extension: SPHINCS+ signature.
 */
typedef struct manifest_ext_spx_signature {
  /**
   * Required manifest header.
   */
  manifest_ext_header_t header;
  /**
   * SPHINCS+ signature of the image.
   */
  sigverify_spx_signature_t signature;
} manifest_ext_spx_signature_t;

/**
 * Manifest extension: ML-DSA-87 public key.
 */
typedef struct manifest_ext_mldsa87_key {
  /**
   * Required manifest header.
   */
  manifest_ext_header_t header;
  /**
   * ML-DSA-87 public key used to sign the image.
   */
  sigverify_mldsa87_key_t key;
} manifest_ext_mldsa87_key_t;
OT_ASSERT_SIZE(manifest_ext_mldsa87_key_t, 2600);

/**
 * Manifest extension: ML-DSA-87 signature.
 */
typedef struct manifest_ext_mldsa87_signature {
  /**
   * Required manifest header.
   */
  manifest_ext_header_t header;
  /**
   * ML-DSA-87 signature of the image.
   */
  sigverify_mldsa87_signature_t signature;
} manifest_ext_mldsa87_signature_t;
OT_ASSERT_SIZE(manifest_ext_mldsa87_signature_t, 4636);

/**
 * Manifest extension: Write the securty version.
 */
typedef struct manifest_ext_secver_write {
  /**
   * Required manifest header.
   */
  manifest_ext_header_t header;
  /**
   * Hardened bool indicating whether or not to write the security version to
   * boot data.
   */
  uint32_t write;
} manifest_ext_secver_write_t;

/**
 * Product expression used in the `manifest_ext_isfb_t` extension.
 *
 * The product expression is a 32-bit value that is compared against the product
 * word in the ISFB info flash page. The comparison is done by applying the mask
 * to the product word and comparing the result to the value.
 */
typedef struct manifest_ext_product_expr {
  uint32_t mask;
  uint32_t value;
} manifest_ext_product_expr_t;
OT_ASSERT_SIZE(manifest_ext_product_expr_t, 8);

/**
 * Manifest extension: Integration Specific Firmware Binding (ISFB).
 *
 * The Integration Specific Firmware Binding (ISFB) extension is used to bind
 * firmware to certain integrator-device phases (e.g. restrict firmware to
 * unreleased integrator devices only). The `ROM_EXT` needs to perform these
 * constraint checks instead of the firmware because the rescure protocol
 * bypasses any owner firmware level enforcement.
 *
 * This extension also provides a mechanism to enable firmware owners to perform
 * their own rollback and upgrade automated testing. The rollback policy is
 * implemented on top of the `strike_bits` provided in the ISFB info flash
 * region.
 */
typedef struct manifest_ext_isfb {
  /**
   * Required manifest header.
   */
  manifest_ext_header_t header;
  /**
   * Strikeout mask.
   *
   * The size of this array is equal to 128 strike bits packed into uint32_t
   * words. Each strike bit corresponds to a uint32_t word in the ISFB info
   * flash page.
   *
   * For each 1-bit in the strike mask, the corresponding flash word in the ISFB
   * info flash page must have a non-zero value.
   */
  uint32_t strike_mask[128 / (CHAR_BIT * sizeof(uint32_t))];
  /**
   * Number of product expressions that follow. Must be less than or equal to
   * the number of `product_words` in the `owner_isfb_config_t` configuration.
   */
  uint32_t product_expr_count;
  /**
   * Product expressions. The size of this array is equal to
   * `product_expr_count`.
   */
  manifest_ext_product_expr_t product_expr[];
} manifest_ext_isfb_t;
OT_ASSERT_MEMBER_OFFSET(manifest_ext_isfb_t, header, 0);
OT_ASSERT_MEMBER_OFFSET(manifest_ext_isfb_t, strike_mask, 8);
OT_ASSERT_MEMBER_OFFSET(manifest_ext_isfb_t, product_expr_count, 24);
OT_ASSERT_MEMBER_OFFSET(manifest_ext_isfb_t, product_expr, 28);
OT_ASSERT_SIZE(manifest_ext_isfb_t, 28);

/**
 * Manifest extension: ISFB erase policy.
 *
 * The ISFB erase policy extension is used to allow or disallow erasing the ISFB
 * info flash region.
 *
 * This extension should be attached to the firmware's signed manifest to
 * indicate that a firmware image may erase the ISFB info page.  This extension
 * is required when the configuration indicates that the isfb_erase extension
 * must be present to authorize erase operations.
 */
typedef struct manifest_ext_isfb_erase {
  /**
   * Required manifest header.
   */
  manifest_ext_header_t header;
  /**
   * Hardened bool indicating whether or not to allow erasing the ISFB region.
   */
  uint32_t erase_allowed;
} manifest_ext_isfb_erase_t;

/**
 * Manifest extension: Owner Transfer Blob.
 */
typedef struct manifest_ext_owner_transfer_blob {
  /**
   * Required manifest header.
   */
  manifest_ext_header_t header;
  /**
   * Owner block configuration.
   *
   * Note: The detached signature is a variable-sized struct and has an
   * independent scanning function, so it is included as a flexible array
   * member below to document its possible existence. Omitting a fixed-size
   * signature from this struct does not affect manifest extension access,
   * since the offset for subsequent extensions is calculated by the host tool
   * and explicitly listed in the manifest extension table.
   */
  uint8_t owner_block[2048];
  /**
   * Detached signature.
   */
  uint8_t detached_signature[];
} manifest_ext_owner_transfer_blob_t;

/**
 * Constants for delegation certificates and usage constraint bitmasks.
 */
enum {
  /**
   * Sparse high-HD 32-bit certificate role identifiers (HD = 19).
   */
  kCertTypeIntermediate = 0xdca2659d,
  kCertTypeLeaf = 0x0e1eb892,

  /**
   * Maximum supported delegation chain depth.
   */
  kDelegationMaxDepth = 2,

  /**
   * Delegation certificate format version 1.
   */
  kDelegationCertVersion1 = 1,

  /**
   * Maximum revocable security version ceiling (`UINT32_MAX - 2`).
   *
   * Capped at `0xFFFFFFFD` so `max + 1 <= 0xFFFFFFFE < UINT32_MAX` always
   * remains revocable via anti-rollback.
   */
  kDelegationMaxSecVerCap = 0xFFFFFFFDu,

  /**
   * Hardware selector bits mask (Bits 0..10) shared between manifest
   * `usage_constraints.selector_bits` and delegation `usage_constraint` /
   * `required_selector_bits`.
   */
  kDelegationUsageConstraintHwMask = 0x7FFu,

  /**
   * Positive capability flag bit indices in `usage_constraint` (Bits 11..14).
   */
  kDelegationUsageBitAllowOwnershipTransfer = 11,
  kDelegationUsageBitAllowDebug = 12,
  kDelegationUsageBitAllowProductionAttestation = 13,
  kDelegationUsageBitAllowSecverRatchet = 14,

  /**
   * Mask of positive capability flags (Bits 11..14) in `usage_constraint`.
   */
  kDelegationUsageConstraintCapMask = 0x7800u,

  /**
   * Reserved bits (Bits 15..31) in `usage_constraint` (must be zero).
   */
  kDelegationUsageConstraintReservedMask = 0xFFFF8000u,

  /**
   * Bit index in `required_selector_bits` forcing child Cert_2 to preserve
   * Cert_1's effective `key_diversifier[7]`.
   */
  kDelegationReqSelBitLockKeyDiversifier = 11,

  /**
   * Reserved bits (Bits 12..31) in `required_selector_bits` (must be zero).
   */
  kDelegationReqSelReservedMask = 0xFFFFF000u,

  /**
   * Valid 5-bit mask for `life_cycle_state`:
   * Bit 0 = Test, Bit 1 = Dev, Bit 2 = Prod, Bit 3 = ProdEnd, Bit 4 = RMA.
   */
  kDelegationLcStateMaskValid = 0x1Fu,

  /**
   * Valid 2-bit mask for `allowed_slots` (Bit 0 = Slot A, Bit 1 = Slot B).
   */
  kDelegationAllowedSlotsMaskValid = 0x3u,
};

/**
 * Delegation policy constraints block (108 bytes, 0 implicit padding).
 */
typedef struct delegation_constraints {
  /**
   * Mandatory target binary identifier: `CHIP_BL0_IDENTIFIER` ('OTB0') or
   * `CHIP_ROM_EXT_IDENTIFIER` ('OTRE'). Wildcard 0 is unconditionally rejected.
   */
  uint32_t target_identifier;
  /**
   * Minimum and maximum `security_version` allowed for the target image.
   */
  uint32_t min_security_version;
  uint32_t max_security_version;
  /**
   * Allowed NVM slots bitmask (Bit 0: Slot A = 0x1, Bit 1: Slot B = 0x2;
   * 0 normalizes to 0x3).
   */
  uint32_t allowed_slots;
  /**
   * Expiration epoch (enforced off-device and by the OS; ignored by early boot
   * except for monotonic narrowing in 2-tier containment).
   */
  manifest_timestamp_t expiration_epoch;
  /**
   * Usage constraints bitmask:
   * - Bits 0..10: Hardware selector bits fixed by this certificate.
   * - Bits 11..14: Positive `allow_*` capability flags.
   * - Bits 15..31: Reserved (must be 0).
   */
  uint32_t usage_constraint;
  /**
   * Mandatory downstream selector bits (Bits 0..10) and `lock_key_diversifier`
   * policy flag (Bit 11). Bits 12..31 reserved (must be 0).
   */
  uint32_t required_selector_bits;
  /**
   * Target device ID compared against OTP `HW_CFG0` (Bits 0..7).
   */
  lifecycle_device_id_t device_id;
  /**
   * Target Silicon Creator manufacturing state compared against OTP (Bit 8).
   */
  uint32_t manuf_state_creator;
  /**
   * Target Silicon Owner manufacturing state compared against OTP (Bit 9).
   */
  uint32_t manuf_state_owner;
  /**
   * Allowed device life cycle states 5-bit mask (Bit 10).
   */
  uint32_t life_cycle_state;
  /**
   * Application key domain (`kOwnerAppDomainProd`/`Dev`/`Test`) and KeyMgr
   * sealing diversifier (32 bytes total).
   */
  union {
    struct {
      uint32_t key_domain;
      uint32_t key_diversifier[7];
    };
    uint32_t raw_diversifier[8];
  };
} delegation_constraints_t;
OT_ASSERT_MEMBER_OFFSET(delegation_constraints_t, target_identifier, 0);
OT_ASSERT_MEMBER_OFFSET(delegation_constraints_t, min_security_version, 4);
OT_ASSERT_MEMBER_OFFSET(delegation_constraints_t, max_security_version, 8);
OT_ASSERT_MEMBER_OFFSET(delegation_constraints_t, allowed_slots, 12);
OT_ASSERT_MEMBER_OFFSET(delegation_constraints_t, expiration_epoch, 16);
OT_ASSERT_MEMBER_OFFSET(delegation_constraints_t, usage_constraint, 24);
OT_ASSERT_MEMBER_OFFSET(delegation_constraints_t, required_selector_bits, 28);
OT_ASSERT_MEMBER_OFFSET(delegation_constraints_t, device_id, 32);
OT_ASSERT_MEMBER_OFFSET(delegation_constraints_t, manuf_state_creator, 64);
OT_ASSERT_MEMBER_OFFSET(delegation_constraints_t, manuf_state_owner, 68);
OT_ASSERT_MEMBER_OFFSET(delegation_constraints_t, life_cycle_state, 72);
OT_ASSERT_MEMBER_OFFSET(delegation_constraints_t, key_domain, 76);
OT_ASSERT_MEMBER_OFFSET(delegation_constraints_t, key_diversifier, 80);
OT_ASSERT_MEMBER_OFFSET(delegation_constraints_t, raw_diversifier, 76);
OT_ASSERT_SIZE(delegation_constraints_t, 108);

/**
 * Single delegation certificate record (252 bytes).
 */
typedef struct manifest_ext_delegation_cert {
  /**
   * Certificate role (`kCertTypeIntermediate` or `kCertTypeLeaf`).
   */
  uint32_t cert_type;
  /**
   * Certificate format version (`kDelegationCertVersion1`).
   */
  uint32_t version;
  /**
   * Issuer key ID (Root key or Tier-1 Delegate key).
   */
  uint32_t issuer_key_id;
  /**
   * Delegate key algorithm (`ownership_key_alg_t`).
   */
  uint32_t delegate_key_alg;
  /**
   * Delegate ECDSA P-256 public key (64 bytes).
   */
  ecdsa_p256_public_key_t delegate_public_key;
  /**
   * Delegation policy constraints block (108 bytes).
   */
  delegation_constraints_t constraints;
  /**
   * Issuer ECDSA P-256 signature (64 bytes) over the canonical detached
   * preimage.
   */
  ecdsa_p256_signature_t issuer_signature;
} manifest_ext_delegation_cert_t;
OT_ASSERT_MEMBER_OFFSET(manifest_ext_delegation_cert_t, cert_type, 0);
OT_ASSERT_MEMBER_OFFSET(manifest_ext_delegation_cert_t, version, 4);
OT_ASSERT_MEMBER_OFFSET(manifest_ext_delegation_cert_t, issuer_key_id, 8);
OT_ASSERT_MEMBER_OFFSET(manifest_ext_delegation_cert_t, delegate_key_alg, 12);
OT_ASSERT_MEMBER_OFFSET(manifest_ext_delegation_cert_t, delegate_public_key,
                        16);
OT_ASSERT_MEMBER_OFFSET(manifest_ext_delegation_cert_t, constraints, 80);
OT_ASSERT_MEMBER_OFFSET(manifest_ext_delegation_cert_t, issuer_signature, 188);
OT_ASSERT_SIZE(manifest_ext_delegation_cert_t, 252);

enum {
  /**
   * Size of the signed body prefix (`cert[0..187]`) of a
   * `manifest_ext_delegation_cert_t`.
   */
  kManifestExtDelegationCertSignedAreaSize =
      offsetof(manifest_ext_delegation_cert_t, issuer_signature),
};
static_assert(kManifestExtDelegationCertSignedAreaSize == 188,
              "Delegation cert signed area size mismatch.");

/**
 * Packed delegation certificate chain container ('DLGC') stored at
 * `manifest->extensions.entries[8]` inside `manifest->signed_region_end`.
 *
 * Total byte size: 12 + `cert_count` * 252 (264 B depth 1, 516 B depth 2).
 */
typedef struct manifest_ext_delegation_chain {
  manifest_ext_header_t header;
  uint32_t cert_count;
  manifest_ext_delegation_cert_t certs[];
} manifest_ext_delegation_chain_t;
OT_ASSERT_MEMBER_OFFSET(manifest_ext_delegation_chain_t, header, 0);
OT_ASSERT_MEMBER_OFFSET(manifest_ext_delegation_chain_t, cert_count, 8);
OT_ASSERT_MEMBER_OFFSET(manifest_ext_delegation_chain_t, certs, 12);
OT_ASSERT_SIZE(manifest_ext_delegation_chain_t, 12);

/**
 * Single hybrid SPHINCS+ delegation companion entry (7,888 bytes).
 */
typedef struct manifest_ext_delegation_spx_entry {
  sigverify_spx_key_t delegate_spx_key;
  sigverify_spx_signature_t signature;
} manifest_ext_delegation_spx_entry_t;
OT_ASSERT_MEMBER_OFFSET(manifest_ext_delegation_spx_entry_t, delegate_spx_key,
                        0);
OT_ASSERT_MEMBER_OFFSET(manifest_ext_delegation_spx_entry_t, signature, 32);
OT_ASSERT_SIZE(manifest_ext_delegation_spx_entry_t, 7888);

/**
 * Packed hybrid SPHINCS+ delegation companion container ('DLGS') stored at
 * `manifest->extensions.entries[9]` strictly outside
 * `manifest->signed_region_end`.
 *
 * Total byte size: 12 + `cert_count` * 7888 (7,900 B depth 1, 15,788 B depth
 * 2).
 */
typedef struct manifest_ext_delegation_chain_spx {
  manifest_ext_header_t header;
  uint32_t cert_count;
  manifest_ext_delegation_spx_entry_t entries[];
} manifest_ext_delegation_chain_spx_t;
OT_ASSERT_MEMBER_OFFSET(manifest_ext_delegation_chain_spx_t, header, 0);
OT_ASSERT_MEMBER_OFFSET(manifest_ext_delegation_chain_spx_t, cert_count, 8);
OT_ASSERT_MEMBER_OFFSET(manifest_ext_delegation_chain_spx_t, entries, 12);
OT_ASSERT_SIZE(manifest_ext_delegation_chain_spx_t, 12);

/**
 * Table of manifest extensions.
 *
 * Columns: Table index, type name, extenstion name, identifier, signed or not.
 *
 * Indices 0 to 5 are fixed by Earl Grey 1.0.0 and must not be reused. Index 5
 * is the `owner_transfer_blob` extension on the `earlgrey_1.0.0` branch.
 *
 * Indices 8 and 9 are reserved for the variable-length delegation chain
 * containers (`DLGC`, signed = true, at index 8; `DLGS` or reserved `DLGM`,
 * signed = false, at index 9). Because their size depends on `cert_count`,
 * they are NOT generated via `DEFINE_GETTER` and MUST be retrieved through
 * `manifest_ext_get_delegation_chain()`.
 */
// clang-format off
#define MANIFEST_EXTENSIONS(X) \
  X(0, manifest_ext_spx_key_t,             spx_key,             kManifestExtIdSpxKey,            true ) \
  X(1, manifest_ext_spx_signature_t,       spx_signature,       kManifestExtIdSpxSignature,      false) \
  X(2, manifest_ext_secver_write_t,        secver_write,        kManifestExtIdSecVerWrite,       true)  \
  X(3, manifest_ext_isfb_t,                isfb,                kManifestExtIdIsfb,              true)  \
  X(4, manifest_ext_isfb_erase_t,          isfb_erase,          kManifestExtIdIsfbErase,         true)  \
  X(5, manifest_ext_owner_transfer_blob_t, owner_transfer_blob, kManifestExtIdOwnerTransferBlob, false) \
  X(6, manifest_ext_mldsa87_key_t,         mldsa87_key,         kManifestExtIdMldsa87Key,        true)  \
  X(7, manifest_ext_mldsa87_signature_t,   mldsa87_signature,   kManifestExtIdMldsa87Signature,  false)
// clang-format on

#if defined(OT_PLATFORM_RV32) || defined(MANIFEST_UNIT_TEST_)
/**
 * Checks the fields of a manifest.
 *
 * This function performs several basic checks to ensure that
 * - Executable region is non-empty, inside the image, located after the
 * manifest, and word aligned, and
 * - Entry point is inside the executable region and word aligned.
 *
 * @param manfiest A manifest.
 * @return Result of the operation.
 */
OT_WARN_UNUSED_RESULT
inline rom_error_t manifest_check(const manifest_t *manifest) {
  // Major version must be `kManifestVersionMajor2`.
  if (manifest->manifest_version.major != kManifestVersionMajor2) {
    return kErrorManifestBadVersionMajor;
  }

  // Usage constraint selector bits 11..31 must be zero to enforce
  // cross-protocol domain separation from delegation certificates.
  if (launder32(manifest->usage_constraints.selector_bits &
                ~kDelegationUsageConstraintHwMask) != 0) {
    return kErrorDelegationBadConstraint;
  }
  HARDENED_CHECK_EQ(manifest->usage_constraints.selector_bits &
                        ~kDelegationUsageConstraintHwMask,
                    0);

  // Signed region must be inside the image.
  if (manifest->signed_region_end > manifest->length) {
    return kErrorManifestBadSignedRegion;
  }

  // Executable region must be non-empty, inside the signed region, located
  // after the manifest, and word aligned.
  if (manifest->code_start >= manifest->code_end ||
      manifest->code_start < sizeof(manifest_t) ||
      manifest->code_end > manifest->signed_region_end ||
      (manifest->code_start & 0x3) != 0 || (manifest->code_end & 0x3) != 0) {
    return kErrorManifestBadCodeRegion;
  }

  // Entry point must be inside the executable region and word aligned.
  if (manifest->entry_point < manifest->code_start ||
      manifest->entry_point >= manifest->code_end ||
      (manifest->entry_point & 0x3) != 0) {
    return kErrorManifestBadEntryPoint;
  }

  // Manifest extension offset must be word aligned and within the image.
  for (size_t i = 0; i < CHIP_MANIFEST_EXT_TABLE_ENTRY_COUNT; ++i) {
    uint32_t offset = manifest->extensions.entries[i].offset;
    if (offset != 0) {
      if ((offset & 0x3) != 0 || offset < sizeof(manifest_t) ||
          manifest->length < sizeof(manifest_ext_header_t) ||
          offset > manifest->length - sizeof(manifest_ext_header_t)) {
        return kErrorManifestBadExtension;
      }
    }
  }

  return kErrorOk;
}

/**
 * Gets the region of the image that should be included in the digest
 * computation.
 *
 * Digest region of an image starts immediately after the `usage_constraints`
 * field of its manifest and ends at the end of the image.
 *
 * @param manifest A manifest.
 * return digest_region Region of the image that should be included in the
 * digest computation.
 */
OT_WARN_UNUSED_RESULT
inline manifest_digest_region_t manifest_digest_region_get(
    const manifest_t *manifest) {
  enum {
    kDigestRegionOffset = offsetof(manifest_t, usage_constraints) +
                          sizeof(manifest->usage_constraints),
  };
  return (manifest_digest_region_t){
      .start = (const char *)manifest + kDigestRegionOffset,
      .length = manifest->signed_region_end - kDigestRegionOffset,
  };
}

/**
 * Gets the executable region of the image.
 *
 * @param manifest A manifest.
 * return Executable region of the image.
 */
OT_WARN_UNUSED_RESULT
inline epmp_region_t manifest_code_region_get(const manifest_t *manifest) {
  return (epmp_region_t){
      .start = (ot_word_t)manifest + manifest->code_start,
      .end = (ot_word_t)manifest + manifest->code_end,
  };
}

/**
 * Gets the entry point of an image.
 *
 * Entry point is the address that a boot stage jumps to transfer execution to
 * the next stage in the boot chain. This function returns a `uintptr_t` instead
 * of a function pointer to accommodate for entry points with different
 * parameters and return types.
 *
 * @param manfiest A manifest.
 * return Entry point address.
 */
OT_WARN_UNUSED_RESULT
inline uintptr_t manifest_entry_point_get(const manifest_t *manifest) {
  return (uintptr_t)manifest + manifest->entry_point;
}

#define DEFINE_GETTER(index_, type_, name_, id_, _)                            \
  OT_WARN_UNUSED_RESULT                                                        \
                                                                               \
  inline rom_error_t manifest_ext_get_##name_(const manifest_t *manifest,      \
                                              const type_ **name_) {           \
    enum {                                                                     \
      kMinSize = CHIP_MANIFEST_SIZE,                                           \
      kMaxSize = CHIP_ROM_EXT_RESIZABLE_SIZE_MAX - sizeof(type_),              \
    };                                                                         \
    const manifest_ext_table_entry_t *entry =                                  \
        &manifest->extensions.entries[index_];                                 \
    uint32_t table_id = entry->identifier;                                     \
    uint32_t offset = entry->offset;                                           \
    if (launder32(table_id) == id_) {                                          \
      HARDENED_CHECK_EQ(table_id, id_);                                        \
      if (launder32(offset) >= kMinSize && launder32(offset) < kMaxSize &&     \
          launder32(manifest->length) >= sizeof(type_) &&                      \
          launder32(offset) <= launder32(manifest->length) - sizeof(type_)) {  \
        HARDENED_CHECK_GE(offset, kMinSize);                                   \
        HARDENED_CHECK_LT(offset, kMaxSize);                                   \
        HARDENED_CHECK_LE(offset, manifest->length - sizeof(type_));           \
        uintptr_t ext_address = (uintptr_t)((char *)manifest + entry->offset); \
        uint32_t header_id =                                                   \
            ((manifest_ext_header_t *)ext_address)->identifier;                \
        if (launder32(header_id) == id_) {                                     \
          HARDENED_CHECK_EQ(header_id, id_);                                   \
          *name_ = (const type_ *)ext_address;                                 \
          return kErrorOk;                                                     \
        }                                                                      \
      }                                                                        \
    }                                                                          \
    return kErrorManifestBadExtension;                                         \
  }

/**
 * Getters for manifest extensions.
 */
MANIFEST_EXTENSIONS(DEFINE_GETTER)

#else  // defined(OT_PLATFORM_RV32) || defined(MANIFEST_UNIT_TEST_)
/**
 * Declarations for the functions above that should be defined in tests.
 */
rom_error_t manifest_check(const manifest_t *manifest);
manifest_digest_region_t manifest_digest_region_get(const manifest_t *manifest);
epmp_region_t manifest_code_region_get(const manifest_t *manifest);
uintptr_t manifest_entry_point_get(const manifest_t *manifest);

// Manifest extension getters.
rom_error_t manifest_ext_get_spx_key(const manifest_t *manifest,
                                     const manifest_ext_spx_key_t **spx_key);
rom_error_t manifest_ext_get_spx_signature(
    const manifest_t *manifest,
    const manifest_ext_spx_signature_t **spx_signature);
rom_error_t manifest_ext_get_isfb(const manifest_t *manifest,
                                  const manifest_ext_isfb_t **isfb);
rom_error_t manifest_ext_get_isfb_erase(
    const manifest_t *manifest, const manifest_ext_isfb_erase_t **isfb_erase);
rom_error_t manifest_ext_get_mldsa87_key(
    const manifest_t *manifest, const manifest_ext_mldsa87_key_t **mldsa87_key);
rom_error_t manifest_ext_get_mldsa87_signature(
    const manifest_t *manifest,
    const manifest_ext_mldsa87_signature_t **mldsa87_signature);

#endif  // defined(OT_PLATFORM_RV32) || defined(MANIFEST_UNIT_TEST_)

/**
 * Validates and retrieves the optional delegation certificate chain container
 * (`entries[8]`, 'DLGC', strictly inside `signed_region_end`) and optional
 * companion SPHINCS+ container (`entries[9]`, 'DLGS', strictly outside
 * `signed_region_end`).
 *
 * Enforces `manifest->length <= CHIP_ROM_EXT_RESIZABLE_SIZE_MAX` and
 * `manifest->signed_region_end <= manifest->length`, scans all 15 extension
 * table slots, and fails closed if any delegation extension ID appears outside
 * its reserved slot, if `entries[9]` is orphaned or specifies the reserved
 * ML-DSA-87 container (`DLGM`), if `entries[9]` is non-empty when `chain_spx`
 * is `NULL` (`kErrorDelegationBadAlgorithm`), if `cert_count` is 0 or exceeds
 * `kDelegationMaxDepth`, or if any bounds/alignment/header check fails.
 *
 * For Direct Boot (both `entries[8]` and `entries[9]` zeroed and no misplaced
 * delegation IDs), sets `*chain = NULL` (and `*chain_spx = NULL` if non-NULL)
 * and returns `kErrorOk`.
 *
 * @param manifest A manifest.
 * @param[out] chain Pointer to the validated `DLGC` container, or `NULL` for
 *                   Direct Boot.
 * @param[out] chain_spx Optional output pointer to the validated `DLGS`
 *                       container, or `NULL` if caller does not permit a PQC
 *                       companion container (non-empty `entries[9]` fails
 *                       closed with `kErrorDelegationBadAlgorithm`).
 * @return `kErrorOk` on success, `kErrorDelegationBadDepth` on invalid or
 *         mismatched `cert_count`, `kErrorDelegationBadAlgorithm` on reserved
 *         `DLGM` or unaccepted `entries[9]`, or `kErrorManifestBadExtension` on
 *         structural errors.
 */
OT_WARN_UNUSED_RESULT
rom_error_t manifest_ext_get_delegation_chain(
    const manifest_t *manifest, const manifest_ext_delegation_chain_t **chain,
    const manifest_ext_delegation_chain_spx_t **chain_spx);

#ifdef __cplusplus
}  // extern "C"
#endif  // __cplusplus

#endif  // OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_MANIFEST_H_
