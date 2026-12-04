# Manifest Format

<p style="color: red; text-align: right;">
  Status: Draft
</p>

This document describes the manifest format for boot stage images stored in flash.

OpenTitan secure boot, at a minimum, consists of three boot stages: `ROM`,
`ROM_EXT`, and the first owner boot stage, e.g. `BL0`. `ROM` is stored in the
read-only ROM while remaining stages are stored in flash. `ROM` and
`ROM_EXT` require the manifest described in this document to be at the start of
`ROM_EXT` and first owner boot stage images so that they can verify the
integrity and authenticity of the next stage and configure peripherals as
needed before handing over execution. Use of this manifest for stages following
the first owner boot stage is optional.

The following table lists the fields of the manifest along with their sizes,
alignments, and offsets from the start of the manifest in bytes. The last
column provides the corresponding C data type of each field for illustration
purposes. All manifest fields are stored little-endian and the total size of
the manifest is 1024 bytes.

| Field                 | Size (bytes) | Alignment (bytes) | Offset (bytes) | C Data Type    |
| --------------------- | ------------ | ----------------- | -------------- | -------------- |
| `signature`           | 384          | 4                 | 0              | `uint32_t[96]` |
| `selector_bits`       | 4            | 4                 | 384            | `uint32_t`     |
| `device_id`           | 32           | 4                 | 388            | `uint32_t[8]`  |
| `manuf_state_creator` | 4            | 4                 | 420            | `uint32_t`     |
| `manuf_state_owner`   | 4            | 4                 | 424            | `uint32_t`     |
| `life_cycle_state`    | 4            | 4                 | 428            | `uint32_t`     |
| `public_key`          | 384          | 4                 | 432            | `uint32_t[96]` |
| `address_translation` | 4            | 4                 | 816            | `uint32_t`     |
| `identifier`          | 4            | 4                 | 820            | `uint32_t`     |
| `manifest_version`    | 4            | 4                 | 824            | `uint32_t`     |
| `signed_region_end`   | 4            | 4                 | 828            | `uint32_t`     |
| `length`              | 4            | 4                 | 832            | `uint32_t`     |
| `version_major`       | 4            | 4                 | 836            | `uint32_t`     |
| `version_minor`       | 4            | 4                 | 840            | `uint32_t`     |
| `security_version`    | 4            | 4                 | 844            | `uint32_t`     |
| `timestamp`           | 8            | 4                 | 848            | `uint32_t[2]`  |
| `binding_value`       | 32           | 4                 | 856            | `uint32_t[8]`  |
| `max_key_version`     | 4            | 4                 | 888            | `uint32_t`     |
| `code_start`          | 4            | 4                 | 892            | `uint32_t`     |
| `code_end`            | 4            | 4                 | 896            | `uint32_t`     |
| `entry_point`         | 4            | 4                 | 900            | `uint32_t`     |
| `extensions`          | 120          | 4                 | 904            | `uint32_t[30]` |


# Field Descriptions

Some fields like `signature` and `public_key` depend on the version of the manifest.

*   `signature` (v1): [`RSASSA-PKCS1-v1_5`][rsassa_pkcs1_v1_5] signature of the
    image generated using a 3072-bit RSA private key and the SHA-256 hash
    function. The signed region of an image starts immediately after this
    field and extends to the end of the image.

*   `signature` (v2): ECDSA P256 signature of the image generated using a NIST
    P256 ECC key and the SHA-256 hash function. The signed region of an image
    starts immediately after the end of the union encapsulating this field and
    ends at the end of the image. Only the first 64 bytes of this field contain
    the signature. The following 320 bytes are `0xa5` padding bytes.

*   `selector_bits`: This field, along with the following four fields, is used
    to constrain a boot stage image to a set of devices based on their device
    IDs, creator and/or manufacturing states and life cycle states. Bits of
    this field determine which fields (or individual words of a field as in
    the case of `device_id`) must be read from the hardware during
    verification. Unselected fields must be set to
    `MANIFEST_USAGE_CONSTRAINT_UNSELECTED_WORD_VAL` to be able to generate a
    consistent value during verification. Bits 0-7 are mapped to words 0-7 of
    `device_id` and bits 8-10 are mapped to `manuf_state_creator`,
    `manuf_state_owner`, and `life_cycle_state`, respectively.

*   `device_id`: Device identifier value which is compared against the
    `DEVICE_ID` value stored in the `HW_CFG0` partition in OTP. Mapped to bits
     0-7 of `selector_bits`.

*   `manuf_state_creator`: Device silicon creator manufacturing status compared
    against the `CREATOR_SW_MANUF_STATUS` value stored in the `CREATOR_SW_CFG`
    partition in OTP. Mapped to bit 8 of `selector_bits`.

*   `manuf_state_owner`: Device silicon owner manufacturing status compared
    against the `OWNER_SW_MANUF_STATUS` value stored in the `OWNER_SW_CFG`
    partition in OTP. Mapped to bit 9 of `selector_bits`.

*   `life_cycle_state`: Device life cycle state compared against the state
    reported by the life cycle controller. Mapped to bit 10 of `selector_bits`.

*   `public_key` (v1): Modulus of the signer's 3072-bit RSA public key.

*   `public_key` (v2): Signer's ECDSA NIST P256 ECC public key. Only the first
    64 bytes of this field contain the public key. The following 320 bytes are
    `0xa5` padding bytes.

*   `address_translation`: A hardened boolean representing whether address
    translation should be used for the `ROM_EXT` (see the [Ibex wrapper
    documentation](https://opentitan.org/book/hw/ip/rv_core_ibex)).
    This value should be either `0x739` (true) or `0x1d4` (false).

*   `identifier`: Image identifier used to identify boot stage images. The
    value of this field must be `0x4552544f` (ASCII: "OTRE") for a `ROM_EXT`
    image and `0x3042544f` (ASCII: "OTB0") for the first owner stage.

*   `manifest_version`: Manifest format major and minor version. These version
    values can be used to maintain or break forward compatibility in ROM while
    preserving backward compatibility in ROM_EXT. ROM requires the major version
    to be `kManifestFormatVersionMajor1`.

*   `signed_region_end`: Offset of the end of the signed region relative to the
    start of the manifest.

*   `length`: Length of the image (including the manifest) in bytes.

*   `version_major`: Major version of the image.

*   `version_minor`: Minor version of the image.

*   `security_version`: Security version of the image used for anti-rollback
    protection. Must be a monotonically increasing integer.

*   `timestamp`: Unix timestamp of the creation time of the image. 64 bits with
    32-bit alignment.

*   `binding_value`: Binding value used by the [key manager][key_manager] to
    derive secret values. A change in this value changes the secret value of
    the key manager, and consequently, the versioned keys and identity seeds
    generated at subsequent boot stages.

*   `max_key_version`: Maximum allowed version for keys generated by the
    [key manager][key_manager] at the next boot stage.

*   `code_start`: Offset of the start of the executable region of the image
    from the start of the manifest in bytes. Must be 4-byte word aligned.

*   `code_end`: Offset of the end of the executable region of the image
    (exclusive) from the start of the manifest in bytes. Note that the range
    from `code_start` to `code_end` must cover all machine instructions, i.e.
    .vectors, .crt, and .text, in the image. Must be 4-byte word aligned.

*   `entry_point`: Offset of the first instruction to execute in the image from
    the start of the manifest in bytes. Must be 4-byte word aligned.

*   `extensions`: Extensions. Supported manifest extensions include post-quantum
    ML-DSA-87 verification (`mldsa87_key` and `mldsa87_signature`, pinned by
    48-byte big-endian `SHA-384(pk_raw)` digests in OTP and Owner `APPK` blocks),
    SPHINCS+, `secver_write`, `isfb`, `isfb_erase`, and `owner_transfer_blob`.

# `IMM_ROM_EXT` Metadata, Shared OTBN Descriptor, and DICE Handoff

`ROM_EXT` images split execution into an immutable prefix (`IMM_ROM_EXT`, capped
at 64 KiB) and a mutable body (combined `ROM_EXT` capped at 128 KiB):

*   **`.imm_section_version` (`32 B`):** Resides at the end of `IMM_ROM_EXT`.
    Offset `20` stores `otbn_desc_offset`, the unsigned byte offset from
    `_rom_ext_immutable_start` to the `96`-byte `.imm_otbn_desc`
    (`mldsa87_otbn_desc_t`) descriptor in `IMM_ROM_EXT` `.rodata`. Mutable
    `ROM_EXT` validates all IMEM/DMEM/symbol bounds through
    `mldsa_otbn_app_resolve()` so both stages share the single `run_mldsa87` OTBN
    image embedded in `IMM_ROM_EXT` without duplicating it in mutable `ROM_EXT`.
*   **`.imm_cdi0_handoff` (`8,240 B`):** Placed at an identical fixed SRAM VMA in
    both `imm_section_common.ld` and `rom_ext_common.ld` (`48`-byte header +
    `8,192`-byte raw DER `CDI_0` buffer). `IMM_ROM_EXT` zeroes the header
    unconditionally on entry, writes a newly minted ML-DSA-87 `CDI_0` certificate
    on cache miss without performing RRAM writes, and mutable `ROM_EXT` flushes
    it to `EmulRegionA` (`Page 4` + `Pages 8..23`) and shreds the section before
    `BL0` handoff.
*   **`EmulRegionA` lockdown and `METADATA_HIGH` slot discovery:** Mutable
    `ROM_EXT` discovers the active `CDI_0` `keymgr_dpe` slot via hardware
    `METADATA_HIGH` registers (`sc_keymgr_dpe_find_active_slot()`), writes
    `CDI_1` to `EmulRegionA` (`Page 5` + `Pages 24..39`), and locks
    `EMUL_INFO_REGION_0/1` via `nvm_ctrl_creator_info_pages_lockdown()` (leaving
    `Pages 0..3` inaccessible and `Pages 4..63` read-only for `BL0` reads of
    `UDS`, `CDI_0`, and `CDI_1`). See
    [Device Attestation](../../../../../doc/security/specs/attestation/README.md#earl-grey-2-pure-ml-dsa-87-x509-dice-attestation)
    for the full 64-page map.

[rsassa_pkcs1_v1_5]: https://datatracker.ietf.org/doc/html/rfc8017#section-8.2
[key_manager]: ../../../../../hw/ip/keymgr
