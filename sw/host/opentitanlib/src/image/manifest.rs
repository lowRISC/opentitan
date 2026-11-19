// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

//! Structs for reading and writing manifests of flash boot stage images.
//!
//! Note: The structs below must match the definitions in
//! sw/device/silicon_creator/lib/manifest.h.

#![deny(warnings)]
#![deny(unused)]
#![deny(unsafe_code)]

use crate::with_unknown;
use anyhow::{Result, ensure};
use byteorder::{LittleEndian, WriteBytesExt};
use serde::{Deserialize, Serialize};
use serde_annotate::Annotate;
use std::io::Write;
use zerocopy::{FromBytes, Immutable, IntoBytes, KnownLayout};

// Currently, these definitions must be updated manually but they can be
// generated using the following commands (requires bindgen):
//   cargo install bindgen
//   cd "${REPO_TOP}"
//   bindgen --allowlist-type manifest_t --allowlist-var "MANIFEST_.*" \
//      --allowlist-var "CHIP_.*" \
//      --no-doc-comments --no-layout-tests \
//      sw/device/silicon_creator/lib/manifest.h \
//      sw/device/silicon_creator/lib/base/chip.h \
//      -- -I./ -Isw/device/lib/base/freestanding
// TODO: Generate some constants as hex if possible, replacing manually for now.

pub const CHIP_MANIFEST_SIZE: u32 = 1024;

// TODO(moidx): Update to a valid number once we figure out a manifest
// versioning scheme.
pub const CHIP_MANIFEST_VERSION_MAJOR2: u16 = 0x0002;
pub const CHIP_MANIFEST_VERSION_MINOR1: u16 = 0x6c47;
pub const CHIP_MANIFEST_VERSION_MAJOR1: u16 = 0x71c3;
pub const CHIP_MANIFEST_EXT_TABLE_COUNT: usize = 15;
pub const MANIFEST_USAGE_CONSTRAINT_UNSELECTED_WORD_VAL: u32 = 0xa5a5a5a5;
pub const MANIFEST_EXT_ID_SPX_KEY: u32 = 0x94ac01ec;
pub const MANIFEST_EXT_ID_SPX_SIGNATURE: u32 = 0xad77f84a;
pub const MANIFEST_EXT_ID_IMAGE_TYPE: u32 = 0x494d4754;
pub const MANIFEST_EXT_ID_SECVER_WRITE: u32 = 0x3f086a41;
pub const MANIFEST_EXT_ID_ISFB: u32 = 0x42465349;
pub const MANIFEST_EXT_ID_ISFB_ERASE: u32 = 0x45465349;
pub const MANIFEST_EXT_ID_OWNER_TRANSFER_BLOB: u32 = 0x4254574f;
pub const MANIFEST_EXT_ID_MLDSA87_KEY: u32 = 0xa3e247b8;
pub const MANIFEST_EXT_ID_MLDSA87_SIGNATURE: u32 = 0x4714ac7d;
pub const MANIFEST_EXT_ID_DELEGATION_CERT: u32 = 0xcb49a2b1;
pub const MANIFEST_EXT_ID_DELEGATION_CERT_SPX: u32 = 0xb6ea8a5c;
pub const MANIFEST_EXT_ID_DELEGATION_CERT_MLDSA: u32 = 0x5caa663b;
pub const MANIFEST_EXT_NAME_SPX_KEY: u32 = 0x30545845;
pub const MANIFEST_EXT_NAME_SPX_SIGNATURE: u32 = 0x31545845;
pub const MANIFEST_EXT_NAME_IMAGE_TYPE: u32 = 0x494d4754;
pub const MANIFEST_EXT_NAME_SECVER_WRITE: u32 = 0x56434553;
pub const MANIFEST_EXT_NAME_ISFB: u32 = 0x42465349;
pub const MANIFEST_EXT_NAME_ISFB_ERASE: u32 = 0x45465349;
pub const MANIFEST_EXT_NAME_OWNER_TRANSFER_BLOB: u32 = 0x4254574f;
pub const MANIFEST_EXT_NAME_MLDSA87_KEY: u32 = 0x4b384c4d;
pub const MANIFEST_EXT_NAME_MLDSA87_SIGNATURE: u32 = 0x53384c4d;
pub const MANIFEST_EXT_NAME_DELEGATION_CERT: u32 = 0x43474c44; // "DLGC"
pub const MANIFEST_EXT_NAME_DELEGATION_CERT_SPX: u32 = 0x53474c44; // "DLGS"
pub const MANIFEST_EXT_NAME_DELEGATION_CERT_MLDSA: u32 = 0x4d474c44; // "DLGM" (reserved)
pub const DELEGATION_CERT_TYPE_INTERMEDIATE: u32 = 0xdca2659d;
pub const DELEGATION_CERT_TYPE_LEAF: u32 = 0x0e1eb892;
pub const DELEGATION_MAX_DEPTH: usize = 2;
pub const DELEGATION_CERT_VERSION_1: u32 = 1;
pub const MANIFEST_EXT_TABLE_ENTRY_DELEGATION_CHAIN: usize = 8;
pub const MANIFEST_EXT_TABLE_ENTRY_DELEGATION_CHAIN_PQ: usize = 9;
pub const DELEGATION_PREIMAGE_DOMAIN_PREFIX: &[u8; 12] = b"OT-DLGC-v1\0\0";
pub const DELEGATION_MAX_SECURITY_VERSION_CAP: u32 = 0xFFFF_FFFD;
pub const DELEGATION_USAGE_CONSTRAINT_HARDWARE_MASK: u32 = 0x0000_07FF;
pub const DELEGATION_USAGE_CONSTRAINT_CAPABILITY_MASK: u32 = 0x0000_7800;
pub const DELEGATION_USAGE_CONSTRAINT_RESERVED_MASK: u32 = 0xFFFF_8000;
pub const DELEGATION_REQUIRED_SELECTOR_BITS_HARDWARE_MASK: u32 = 0x0000_07FF;
pub const DELEGATION_REQUIRED_SELECTOR_BITS_LOCK_DIVERSIFIER: u32 = 1 << 11;
pub const DELEGATION_REQUIRED_SELECTOR_BITS_RESERVED_MASK: u32 = 0xFFFF_F000;
pub const DELEGATION_ALLOWED_SLOTS_MASK: u32 = 0x0000_0003;
pub const DELEGATION_LC_STATE_MASK: u32 = 0x0000_001F;
pub const CHIP_ROM_EXT_IDENTIFIER: u32 = 0x4552544f;
pub const CHIP_BL0_IDENTIFIER: u32 = 0x3042544f;
pub const CHIP_ROM_EXT_SIZE_MIN: u32 = 8788;
pub const CHIP_ROM_EXT_SIZE_MAX: u32 = 0x10000;
pub const CHIP_BL0_SIZE_MIN: u32 = 8788;
pub const CHIP_BL0_SIZE_MAX: u32 = 0x70000;

with_unknown! {
    pub enum ManifestKind: u32 {
        RomExt = CHIP_ROM_EXT_IDENTIFIER,
        Application = CHIP_BL0_IDENTIFIER,
    }
}

/// Buffer of reserved bytes.
///
/// This struct is used to hold reserved bytes in the manifest to pad fields
/// with 0xa5 to match layout specifications.
#[repr(C)]
#[derive(KnownLayout, Immutable, IntoBytes, FromBytes, Debug, Clone, Copy)]
pub struct ReservedBuffer<const COUNT: usize> {
    a: [u8; COUNT],
}

impl<const COUNT: usize> Default for ReservedBuffer<COUNT> {
    fn default() -> Self {
        Self {
            a: std::array::from_fn(|_| 0xa5),
        }
    }
}

/// Manifest for boot stage images stored in flash.
#[repr(C)]
#[derive(KnownLayout, Immutable, IntoBytes, FromBytes, Debug, Default)]
pub struct Manifest {
    pub signature: SigverifyBuffer,
    pub reserved_signature: ReservedBuffer<160>,
    pub reserved_unsigned: ReservedBuffer<160>,
    pub usage_constraints: ManifestUsageConstraints,
    pub pub_key: SigverifyBuffer,
    pub reserved_public_key: ReservedBuffer<160>,
    pub reserved: ReservedBuffer<160>,
    pub address_translation: u32,
    pub identifier: u32,
    pub manifest_version: ManifestVersion,
    pub signed_region_end: u32,
    pub length: u32,
    pub version_major: u32,
    pub version_minor: u32,
    pub security_version: u32,
    pub timestamp: Timestamp,
    pub binding_value: KeymgrBindingValue,
    pub max_key_version: u32,
    pub code_start: u32,
    pub code_end: u32,
    pub entry_point: u32,
    pub extensions: ManifestExtTable,
}

/// A type that holds 2 16-bit values for manifest major and minor format versions.
#[repr(C)]
#[derive(Immutable, IntoBytes, FromBytes, Debug, Default, Copy, Clone)]
pub struct ManifestVersion {
    pub minor: u16,
    pub major: u16,
}

/// A type that holds 1964 32-bit words for SPHINCS+ signatures.
#[repr(C)]
#[derive(KnownLayout, Immutable, IntoBytes, FromBytes, Debug, Copy, Clone, PartialEq, Eq)]
pub struct SigverifySpxSignature {
    pub data: [u32; 1964usize],
}

impl Default for SigverifySpxSignature {
    fn default() -> Self {
        Self {
            data: [0; 1964usize],
        }
    }
}

/// Extension header.
#[repr(C)]
#[derive(
    KnownLayout,
    Immutable,
    IntoBytes,
    FromBytes,
    Debug,
    Default,
    Copy,
    Clone,
    PartialEq,
    Eq,
    Serialize,
    Deserialize,
)]
pub struct ManifestExtHeader {
    pub identifier: u32,
    pub name: u32,
}

impl ManifestExtHeader {
    pub fn write(&self, dest: &mut impl Write) -> Result<()> {
        dest.write_all(self.as_bytes())?;
        Ok(())
    }
}

/// SPHINCS+ signature manifest extension.
#[repr(C)]
#[derive(KnownLayout, Immutable, IntoBytes, FromBytes, Debug, Default)]
pub struct ManifestExtSpxSignature {
    pub header: ManifestExtHeader,
    pub signature: SigverifySpxSignature,
}

/// A type that holds 8 32-bit words for SPHINCS+ public keys.
#[repr(C)]
#[derive(
    KnownLayout, Immutable, IntoBytes, FromBytes, Debug, Default, Copy, Clone, PartialEq, Eq,
)]
pub struct SigverifySpxKey {
    pub data: [u32; 8usize],
}

/// SPHINCS+ public key manifest extension.
#[repr(C)]
#[derive(KnownLayout, Immutable, IntoBytes, FromBytes, Debug, Default)]
pub struct ManifestExtSpxKey {
    pub header: ManifestExtHeader,
    pub key: SigverifySpxKey,
}

/// Size of an ML-DSA-87 public key in bytes (FIPS-204).
pub const MLDSA87_PUBLIC_KEY_BYTES: usize = 2592;
/// Size of an ML-DSA-87 signature in bytes (FIPS-204).
pub const MLDSA87_SIGNATURE_BYTES: usize = 4627;
/// Context string of the ML-DSA-87 image signature (FIPS-204). Must match
/// `kSigverifyMldsa87ImageContext` in `sw/device/silicon_creator/lib/sigverify/mldsa87_key.c`.
pub const MLDSA87_IMAGE_CONTEXT: &[u8] = b"";

/// A type that holds an ML-DSA-87 signature, zero-padded to a whole number of 32-bit words.
#[repr(C)]
#[derive(Immutable, IntoBytes, FromBytes, Debug, Copy, Clone)]
pub struct SigverifyMldsa87Signature {
    pub data: [u32; MLDSA87_SIGNATURE_BYTES.div_ceil(size_of::<u32>())],
}

impl Default for SigverifyMldsa87Signature {
    fn default() -> Self {
        Self {
            data: [0; MLDSA87_SIGNATURE_BYTES.div_ceil(size_of::<u32>())],
        }
    }
}

/// ML-DSA-87 signature manifest extension.
#[repr(C)]
#[derive(Immutable, IntoBytes, FromBytes, Debug, Default)]
pub struct ManifestExtMldsa87Signature {
    pub header: ManifestExtHeader,
    pub signature: SigverifyMldsa87Signature,
}

/// A type that holds an ML-DSA-87 public key as 32-bit words.
#[repr(C)]
#[derive(Immutable, IntoBytes, FromBytes, Debug, Copy, Clone)]
pub struct SigverifyMldsa87Key {
    pub data: [u32; MLDSA87_PUBLIC_KEY_BYTES / size_of::<u32>()],
}

impl Default for SigverifyMldsa87Key {
    fn default() -> Self {
        Self {
            data: [0; MLDSA87_PUBLIC_KEY_BYTES / size_of::<u32>()],
        }
    }
}

/// ML-DSA-87 public key manifest extension.
#[repr(C)]
#[derive(Immutable, IntoBytes, FromBytes, Debug, Default)]
pub struct ManifestExtMldsa87Key {
    pub header: ManifestExtHeader,
    pub key: SigverifyMldsa87Key,
}

/// A type that holds 16 32-bit words for ECDSA-P256.
#[repr(C)]
#[derive(Immutable, IntoBytes, FromBytes, Debug, Clone, Copy, Default)]
pub struct SigverifyBuffer {
    pub data: [u32; 16usize],
}

#[repr(C)]
#[derive(Immutable, IntoBytes, FromBytes, Debug, Default)]
pub struct ManifestExtImageType {
    pub header: ManifestExtHeader,
    pub image_type: u32,
}

/// SecVer Write manifest extension
#[repr(C)]
#[derive(Immutable, IntoBytes, FromBytes, Debug, Default)]
pub struct ManifestExtSecVerWrite {
    pub header: ManifestExtHeader,
    pub write: u32,
}

/// Integrator Specific Firmware Binding product expression.
#[derive(Debug, Deserialize, Annotate)]
pub struct ManifestExtIsfbProductExpr {
    pub mask: u32,
    pub value: u32,
}

/// Integrator Specific Firmware Binding manifest extension.
#[derive(Debug, Serialize, Deserialize)]
pub struct ManifestExtIsfb {
    pub header: ManifestExtHeader,
    pub strike_mask: u128,
    pub product_expr_count: u32,
    pub product_expr: Vec<ManifestExtIsfbProductExpr>,
}

impl ManifestExtIsfb {
    pub fn write(&self, dest: &mut impl Write) -> Result<()> {
        self.header.write(dest)?;
        dest.write_u128::<LittleEndian>(self.strike_mask)?;
        dest.write_u32::<LittleEndian>(self.product_expr_count)?;
        for x in &self.product_expr {
            dest.write_u32::<LittleEndian>(x.mask)?;
            dest.write_u32::<LittleEndian>(x.value)?;
        }
        Ok(())
    }

    pub fn to_vec(&self) -> Result<Vec<u8>> {
        let mut buf = Vec::new();
        self.write(&mut buf)?;
        Ok(buf)
    }
}

#[repr(C)]
#[derive(Immutable, IntoBytes, FromBytes, Debug, Default)]
pub struct ManifestExtIsfbErasePolicy {
    pub header: ManifestExtHeader,
    pub erase_allowed: u32,
}

/// A type that holds the 256-bit device identifier.
#[repr(C)]
#[derive(Immutable, IntoBytes, FromBytes, Debug, Default)]
pub struct LifecycleDeviceId {
    pub device_id: [u32; 8usize],
}

/// Manifest usage constraints.
#[repr(C)]
#[derive(Immutable, IntoBytes, FromBytes, Debug)]
pub struct ManifestUsageConstraints {
    pub selector_bits: u32,
    pub device_id: LifecycleDeviceId,
    pub manuf_state_creator: u32,
    pub manuf_state_owner: u32,
    pub life_cycle_state: u32,
}

impl Default for ManifestUsageConstraints {
    fn default() -> Self {
        Self {
            selector_bits: 0,
            device_id: LifecycleDeviceId {
                device_id: [MANIFEST_USAGE_CONSTRAINT_UNSELECTED_WORD_VAL; 8usize],
            },
            manuf_state_creator: MANIFEST_USAGE_CONSTRAINT_UNSELECTED_WORD_VAL,
            manuf_state_owner: MANIFEST_USAGE_CONSTRAINT_UNSELECTED_WORD_VAL,
            life_cycle_state: MANIFEST_USAGE_CONSTRAINT_UNSELECTED_WORD_VAL,
        }
    }
}

/// Manifest timestamp
#[repr(C)]
#[derive(
    KnownLayout, Immutable, IntoBytes, FromBytes, Debug, Default, Copy, Clone, PartialEq, Eq,
)]
pub struct Timestamp {
    pub timestamp_low: u32,
    pub timestamp_high: u32,
}

/// Alias matching C `manifest_timestamp_t`.
pub type ManifestTimestamp = Timestamp;

/// ECDSA P-256 public key in OpenTitan little-endian word order (`ecdsa_p256_public_key_t`).
#[repr(C)]
#[derive(
    KnownLayout, Immutable, IntoBytes, FromBytes, Debug, Default, Copy, Clone, PartialEq, Eq,
)]
pub struct SigverifyEcdsaP256PublicKey {
    pub x: [u32; 8usize],
    pub y: [u32; 8usize],
}

/// ECDSA P-256 signature in OpenTitan little-endian word order (`ecdsa_p256_signature_t`).
#[repr(C)]
#[derive(
    KnownLayout, Immutable, IntoBytes, FromBytes, Debug, Default, Copy, Clone, PartialEq, Eq,
)]
pub struct SigverifyEcdsaP256Signature {
    pub r: [u32; 8usize],
    pub s: [u32; 8usize],
}

/// Delegation policy constraints block (108 bytes, zero implicit padding).
///
/// Must match `delegation_constraints_t` in `sw/device/silicon_creator/lib/manifest.h`.
#[repr(C)]
#[derive(
    KnownLayout, Immutable, IntoBytes, FromBytes, Debug, Default, Copy, Clone, PartialEq, Eq,
)]
pub struct DelegationConstraints {
    pub target_identifier: u32,
    pub min_security_version: u32,
    pub max_security_version: u32,
    pub allowed_slots: u32,
    pub expiration_epoch: ManifestTimestamp,
    pub usage_constraint: u32,
    pub required_selector_bits: u32,
    pub device_id: [u32; 8usize],
    pub manuf_state_creator: u32,
    pub manuf_state_owner: u32,
    pub life_cycle_state: u32,
    pub key_domain: u32,
    pub key_diversifier: [u32; 7usize],
}

/// Single Option 2 delegation certificate record (252 bytes, no inner `ManifestExtHeader`).
///
/// Must match `manifest_ext_delegation_cert_t` in `sw/device/silicon_creator/lib/manifest.h`.
#[repr(C)]
#[derive(
    KnownLayout, Immutable, IntoBytes, FromBytes, Debug, Default, Copy, Clone, PartialEq, Eq,
)]
pub struct ManifestExtDelegationCert {
    pub cert_type: u32,
    pub version: u32,
    pub issuer_key_id: u32,
    pub delegate_key_alg: u32,
    pub delegate_public_key: SigverifyEcdsaP256PublicKey,
    pub constraints: DelegationConstraints,
    pub issuer_signature: SigverifyEcdsaP256Signature,
}

/// Fixed 12-byte header prefix shared by `DLGC` and `DLGS` packed containers.
#[repr(C)]
#[derive(
    KnownLayout, Immutable, IntoBytes, FromBytes, Debug, Default, Copy, Clone, PartialEq, Eq,
)]
pub struct ManifestExtDelegationChainHeader {
    pub header: ManifestExtHeader,
    pub cert_count: u32,
}

/// Packed `DLGC` delegation chain container stored at `manifest.extensions.entries[8]` (`signed = true`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ManifestExtDelegationChain {
    pub header: ManifestExtHeader,
    pub cert_count: u32,
    pub certs: Vec<ManifestExtDelegationCert>,
}

impl ManifestExtDelegationChain {
    pub const HEADER_SIZE: usize = std::mem::size_of::<ManifestExtDelegationChainHeader>();
    pub const CERT_SIZE: usize = std::mem::size_of::<ManifestExtDelegationCert>();

    pub fn write(&self, dest: &mut impl Write) -> Result<()> {
        ensure!(
            self.cert_count as usize == self.certs.len(),
            "DLGC cert_count ({}) does not match certs.len() ({})",
            self.cert_count,
            self.certs.len()
        );
        self.header.write(dest)?;
        dest.write_u32::<LittleEndian>(self.cert_count)?;
        for cert in &self.certs {
            dest.write_all(cert.as_bytes())?;
        }
        Ok(())
    }

    pub fn to_vec(&self) -> Result<Vec<u8>> {
        let mut buf = Vec::with_capacity(Self::HEADER_SIZE + self.certs.len() * Self::CERT_SIZE);
        self.write(&mut buf)?;
        Ok(buf)
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self> {
        ensure!(
            bytes.len() >= Self::HEADER_SIZE,
            "DLGC buffer too short: {} < {}",
            bytes.len(),
            Self::HEADER_SIZE
        );
        let prefix = ManifestExtDelegationChainHeader::read_from_bytes(&bytes[..Self::HEADER_SIZE])
            .map_err(|e| anyhow::anyhow!("Failed to read DLGC header: {e:?}"))?;
        ensure!(
            prefix.header.identifier == MANIFEST_EXT_ID_DELEGATION_CERT,
            "Unexpected DLGC identifier: 0x{:08x}",
            prefix.header.identifier
        );
        ensure!(
            prefix.header.name == MANIFEST_EXT_NAME_DELEGATION_CERT,
            "Unexpected DLGC name: 0x{:08x}",
            prefix.header.name
        );
        let count = prefix.cert_count as usize;
        ensure!(
            (1..=DELEGATION_MAX_DEPTH).contains(&count),
            "Invalid DLGC cert_count: {} (must be 1..={})",
            count,
            DELEGATION_MAX_DEPTH
        );
        let expected_len = Self::HEADER_SIZE + count * Self::CERT_SIZE;
        ensure!(
            bytes.len() >= expected_len,
            "DLGC buffer truncated: {} < {}",
            bytes.len(),
            expected_len
        );
        let mut certs = Vec::with_capacity(count);
        for i in 0..count {
            let start = Self::HEADER_SIZE + i * Self::CERT_SIZE;
            let cert =
                ManifestExtDelegationCert::read_from_bytes(&bytes[start..start + Self::CERT_SIZE])
                    .map_err(|e| anyhow::anyhow!("Failed to read DLGC cert[{i}]: {e:?}"))?;
            certs.push(cert);
        }
        Ok(Self {
            header: prefix.header,
            cert_count: prefix.cert_count,
            certs,
        })
    }
}

/// Single Option 2 Hybrid SPHINCS+ companion entry (7,888 bytes).
///
/// Must match `manifest_ext_delegation_spx_entry_t` in `sw/device/silicon_creator/lib/manifest.h`.
#[repr(C)]
#[derive(
    KnownLayout, Immutable, IntoBytes, FromBytes, Debug, Default, Copy, Clone, PartialEq, Eq,
)]
pub struct ManifestExtDelegationSpxEntry {
    pub delegate_spx_key: SigverifySpxKey,
    pub signature: SigverifySpxSignature,
}

/// Packed `DLGS` companion container stored at `manifest.extensions.entries[9]` (`signed = false`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ManifestExtDelegationChainSpx {
    pub header: ManifestExtHeader,
    pub cert_count: u32,
    pub entries: Vec<ManifestExtDelegationSpxEntry>,
}

impl ManifestExtDelegationChainSpx {
    pub const HEADER_SIZE: usize = std::mem::size_of::<ManifestExtDelegationChainHeader>();
    pub const ENTRY_SIZE: usize = std::mem::size_of::<ManifestExtDelegationSpxEntry>();

    pub fn write(&self, dest: &mut impl Write) -> Result<()> {
        ensure!(
            self.cert_count as usize == self.entries.len(),
            "DLGS cert_count ({}) does not match entries.len() ({})",
            self.cert_count,
            self.entries.len()
        );
        self.header.write(dest)?;
        dest.write_u32::<LittleEndian>(self.cert_count)?;
        for entry in &self.entries {
            dest.write_all(entry.as_bytes())?;
        }
        Ok(())
    }

    pub fn to_vec(&self) -> Result<Vec<u8>> {
        let mut buf = Vec::with_capacity(Self::HEADER_SIZE + self.entries.len() * Self::ENTRY_SIZE);
        self.write(&mut buf)?;
        Ok(buf)
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self> {
        ensure!(
            bytes.len() >= Self::HEADER_SIZE,
            "DLGS buffer too short: {} < {}",
            bytes.len(),
            Self::HEADER_SIZE
        );
        let prefix = ManifestExtDelegationChainHeader::read_from_bytes(&bytes[..Self::HEADER_SIZE])
            .map_err(|e| anyhow::anyhow!("Failed to read DLGS header: {e:?}"))?;
        ensure!(
            prefix.header.identifier == MANIFEST_EXT_ID_DELEGATION_CERT_SPX,
            "Unexpected DLGS identifier: 0x{:08x}",
            prefix.header.identifier
        );
        ensure!(
            prefix.header.name == MANIFEST_EXT_NAME_DELEGATION_CERT_SPX,
            "Unexpected DLGS name: 0x{:08x}",
            prefix.header.name
        );
        let count = prefix.cert_count as usize;
        ensure!(
            (1..=DELEGATION_MAX_DEPTH).contains(&count),
            "Invalid DLGS cert_count: {} (must be 1..={})",
            count,
            DELEGATION_MAX_DEPTH
        );
        let expected_len = Self::HEADER_SIZE + count * Self::ENTRY_SIZE;
        ensure!(
            bytes.len() >= expected_len,
            "DLGS buffer truncated: {} < {}",
            bytes.len(),
            expected_len
        );
        let mut entries = Vec::with_capacity(count);
        for i in 0..count {
            let start = Self::HEADER_SIZE + i * Self::ENTRY_SIZE;
            let entry = ManifestExtDelegationSpxEntry::read_from_bytes(
                &bytes[start..start + Self::ENTRY_SIZE],
            )
            .map_err(|e| anyhow::anyhow!("Failed to read DLGS entry[{i}]: {e:?}"))?;
            entries.push(entry);
        }
        Ok(Self {
            header: prefix.header,
            cert_count: prefix.cert_count,
            entries,
        })
    }
}

macro_rules! const_assert {
    ($cond:expr $(,)?) => {
        const _: () = assert!($cond);
    };
}

const_assert!(std::mem::size_of::<SigverifyEcdsaP256PublicKey>() == 64);
const_assert!(std::mem::size_of::<SigverifyEcdsaP256Signature>() == 64);
const_assert!(std::mem::size_of::<ManifestTimestamp>() == 8);
const_assert!(std::mem::size_of::<DelegationConstraints>() == 108);
const_assert!(std::mem::offset_of!(DelegationConstraints, target_identifier) == 0);
const_assert!(std::mem::offset_of!(DelegationConstraints, min_security_version) == 4);
const_assert!(std::mem::offset_of!(DelegationConstraints, max_security_version) == 8);
const_assert!(std::mem::offset_of!(DelegationConstraints, allowed_slots) == 12);
const_assert!(std::mem::offset_of!(DelegationConstraints, expiration_epoch) == 16);
const_assert!(std::mem::offset_of!(DelegationConstraints, usage_constraint) == 24);
const_assert!(std::mem::offset_of!(DelegationConstraints, required_selector_bits) == 28);
const_assert!(std::mem::offset_of!(DelegationConstraints, device_id) == 32);
const_assert!(std::mem::offset_of!(DelegationConstraints, manuf_state_creator) == 64);
const_assert!(std::mem::offset_of!(DelegationConstraints, manuf_state_owner) == 68);
const_assert!(std::mem::offset_of!(DelegationConstraints, life_cycle_state) == 72);
const_assert!(std::mem::offset_of!(DelegationConstraints, key_domain) == 76);
const_assert!(std::mem::offset_of!(DelegationConstraints, key_diversifier) == 80);

const_assert!(std::mem::size_of::<ManifestExtDelegationCert>() == 252);
const_assert!(std::mem::offset_of!(ManifestExtDelegationCert, cert_type) == 0);
const_assert!(std::mem::offset_of!(ManifestExtDelegationCert, version) == 4);
const_assert!(std::mem::offset_of!(ManifestExtDelegationCert, issuer_key_id) == 8);
const_assert!(std::mem::offset_of!(ManifestExtDelegationCert, delegate_key_alg) == 12);
const_assert!(std::mem::offset_of!(ManifestExtDelegationCert, delegate_public_key) == 16);
const_assert!(std::mem::offset_of!(ManifestExtDelegationCert, constraints) == 80);
const_assert!(std::mem::offset_of!(ManifestExtDelegationCert, issuer_signature) == 188);

const_assert!(std::mem::size_of::<ManifestExtDelegationChainHeader>() == 12);
const_assert!(std::mem::offset_of!(ManifestExtDelegationChainHeader, header) == 0);
const_assert!(std::mem::offset_of!(ManifestExtDelegationChainHeader, cert_count) == 8);

const_assert!(std::mem::size_of::<ManifestExtDelegationSpxEntry>() == 7888);
const_assert!(std::mem::offset_of!(ManifestExtDelegationSpxEntry, delegate_spx_key) == 0);
const_assert!(std::mem::offset_of!(ManifestExtDelegationSpxEntry, signature) == 32);

#[repr(C)]
#[derive(Immutable, IntoBytes, FromBytes, Debug, Default)]
pub struct KeymgrBindingValue {
    pub data: [u32; 8usize],
}

#[repr(C)]
#[derive(KnownLayout, Immutable, IntoBytes, FromBytes, Debug, Default, Copy, Clone)]
pub struct ManifestExtTableEntry {
    pub identifier: u32,
    pub offset: u32,
}

#[repr(C)]
#[derive(KnownLayout, Immutable, IntoBytes, FromBytes, Debug, Default, Copy, Clone)]
pub struct ManifestExtTable {
    pub entries: [ManifestExtTableEntry; CHIP_MANIFEST_EXT_TABLE_COUNT],
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::mem::{offset_of, size_of};

    /// Checks the layout of the manifest struct.
    ///
    /// Implemented as a function because using `offset_of!` at compile-time
    /// requires a nightly compiler.
    #[test]
    pub fn test_manifest_layout() {
        assert_eq!(offset_of!(Manifest, signature), 0);
        assert_eq!(offset_of!(Manifest, reserved_signature), 64);
        assert_eq!(offset_of!(Manifest, reserved_unsigned), 224);
        assert_eq!(offset_of!(Manifest, usage_constraints), 384);
        assert_eq!(offset_of!(Manifest, pub_key), 432);
        assert_eq!(offset_of!(Manifest, reserved_public_key), 496);
        assert_eq!(offset_of!(Manifest, reserved), 656);
        assert_eq!(offset_of!(Manifest, address_translation), 816);
        assert_eq!(offset_of!(Manifest, identifier), 820);
        assert_eq!(offset_of!(Manifest, manifest_version), 824);
        assert_eq!(offset_of!(Manifest, signed_region_end), 828);
        assert_eq!(offset_of!(Manifest, length), 832);
        assert_eq!(offset_of!(Manifest, version_major), 836);
        assert_eq!(offset_of!(Manifest, version_minor), 840);
        assert_eq!(offset_of!(Manifest, security_version), 844);
        assert_eq!(offset_of!(Manifest, timestamp), 848);
        assert_eq!(offset_of!(Manifest, binding_value), 856);
        assert_eq!(offset_of!(Manifest, max_key_version), 888);
        assert_eq!(offset_of!(Manifest, code_start), 892);
        assert_eq!(offset_of!(Manifest, code_end), 896);
        assert_eq!(offset_of!(Manifest, entry_point), 900);
        assert_eq!(offset_of!(Manifest, extensions), 904);
        assert_eq!(size_of::<Manifest>(), CHIP_MANIFEST_SIZE as usize);
    }

    #[test]
    pub fn test_delegation_cert_layout() {
        // Exact Option 2 sizes and offsets matching C manifest.h.
        assert_eq!(size_of::<DelegationConstraints>(), 108);
        assert_eq!(offset_of!(DelegationConstraints, target_identifier), 0);
        assert_eq!(offset_of!(DelegationConstraints, min_security_version), 4);
        assert_eq!(offset_of!(DelegationConstraints, max_security_version), 8);
        assert_eq!(offset_of!(DelegationConstraints, allowed_slots), 12);
        assert_eq!(offset_of!(DelegationConstraints, expiration_epoch), 16);
        assert_eq!(offset_of!(DelegationConstraints, usage_constraint), 24);
        assert_eq!(
            offset_of!(DelegationConstraints, required_selector_bits),
            28
        );
        assert_eq!(offset_of!(DelegationConstraints, device_id), 32);
        assert_eq!(offset_of!(DelegationConstraints, manuf_state_creator), 64);
        assert_eq!(offset_of!(DelegationConstraints, manuf_state_owner), 68);
        assert_eq!(offset_of!(DelegationConstraints, life_cycle_state), 72);
        assert_eq!(offset_of!(DelegationConstraints, key_domain), 76);
        assert_eq!(offset_of!(DelegationConstraints, key_diversifier), 80);

        assert_eq!(size_of::<ManifestExtDelegationCert>(), 252);
        assert_eq!(offset_of!(ManifestExtDelegationCert, cert_type), 0);
        assert_eq!(offset_of!(ManifestExtDelegationCert, version), 4);
        assert_eq!(offset_of!(ManifestExtDelegationCert, issuer_key_id), 8);
        assert_eq!(offset_of!(ManifestExtDelegationCert, delegate_key_alg), 12);
        assert_eq!(
            offset_of!(ManifestExtDelegationCert, delegate_public_key),
            16
        );
        assert_eq!(offset_of!(ManifestExtDelegationCert, constraints), 80);
        assert_eq!(offset_of!(ManifestExtDelegationCert, issuer_signature), 188);

        assert_eq!(size_of::<ManifestExtDelegationChainHeader>(), 12);
        assert_eq!(size_of::<ManifestExtDelegationSpxEntry>(), 7888);
        assert_eq!(
            offset_of!(ManifestExtDelegationSpxEntry, delegate_spx_key),
            0
        );
        assert_eq!(offset_of!(ManifestExtDelegationSpxEntry, signature), 32);

        // Verify packed container serialized wire sizes for depth 1 and depth 2.
        let dlgc_d1 = ManifestExtDelegationChain {
            header: ManifestExtHeader {
                identifier: MANIFEST_EXT_ID_DELEGATION_CERT,
                name: MANIFEST_EXT_NAME_DELEGATION_CERT,
            },
            cert_count: 1,
            certs: vec![ManifestExtDelegationCert::default()],
        };
        assert_eq!(dlgc_d1.to_vec().unwrap().len(), 264);

        let dlgc_d2 = ManifestExtDelegationChain {
            header: ManifestExtHeader {
                identifier: MANIFEST_EXT_ID_DELEGATION_CERT,
                name: MANIFEST_EXT_NAME_DELEGATION_CERT,
            },
            cert_count: 2,
            certs: vec![
                ManifestExtDelegationCert::default(),
                ManifestExtDelegationCert::default(),
            ],
        };
        assert_eq!(dlgc_d2.to_vec().unwrap().len(), 516);

        let dlgs_d1 = ManifestExtDelegationChainSpx {
            header: ManifestExtHeader {
                identifier: MANIFEST_EXT_ID_DELEGATION_CERT_SPX,
                name: MANIFEST_EXT_NAME_DELEGATION_CERT_SPX,
            },
            cert_count: 1,
            entries: vec![ManifestExtDelegationSpxEntry::default()],
        };
        assert_eq!(dlgs_d1.to_vec().unwrap().len(), 7900);

        let dlgs_d2 = ManifestExtDelegationChainSpx {
            header: ManifestExtHeader {
                identifier: MANIFEST_EXT_ID_DELEGATION_CERT_SPX,
                name: MANIFEST_EXT_NAME_DELEGATION_CERT_SPX,
            },
            cert_count: 2,
            entries: vec![
                ManifestExtDelegationSpxEntry::default(),
                ManifestExtDelegationSpxEntry::default(),
            ],
        };
        assert_eq!(dlgs_d2.to_vec().unwrap().len(), 15788);

        // Verify sparse constants & Hamming distance properties.
        assert_eq!(MANIFEST_EXT_ID_DELEGATION_CERT, 0xcb49a2b1);
        assert_eq!(
            MANIFEST_EXT_NAME_DELEGATION_CERT,
            u32::from_le_bytes(*b"DLGC")
        );
        assert_eq!(MANIFEST_EXT_ID_DELEGATION_CERT_SPX, 0xb6ea8a5c);
        assert_eq!(
            MANIFEST_EXT_NAME_DELEGATION_CERT_SPX,
            u32::from_le_bytes(*b"DLGS")
        );
        assert_eq!(MANIFEST_EXT_ID_DELEGATION_CERT_MLDSA, 0x5caa663b);
        assert_eq!(
            MANIFEST_EXT_NAME_DELEGATION_CERT_MLDSA,
            u32::from_le_bytes(*b"DLGM")
        );
        assert_eq!(DELEGATION_CERT_TYPE_INTERMEDIATE, 0xdca2659d);
        assert_eq!(DELEGATION_CERT_TYPE_LEAF, 0x0e1eb892);
        assert_eq!(
            (DELEGATION_CERT_TYPE_INTERMEDIATE ^ DELEGATION_CERT_TYPE_LEAF).count_ones(),
            19
        );
        assert_eq!(MANIFEST_EXT_TABLE_ENTRY_DELEGATION_CHAIN, 8);
        assert_eq!(MANIFEST_EXT_TABLE_ENTRY_DELEGATION_CHAIN_PQ, 9);
    }
}
