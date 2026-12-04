// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

use anyhow::{Context, Result, bail, ensure};
use serde::{self, Deserialize, Deserializer, Serialize, Serializer};
use std::path::{Path, PathBuf};
use thiserror::Error;
use zerocopy::{FromBytes, IntoBytes};

use crate::chip::boolean::HardenedBool;
use crate::crypto::ecdsa::{EcdsaPrivateKey, EcdsaPublicKey, EcdsaRawPublicKey, EcdsaRawSignature};
use crate::crypto::mldsa::load_mldsa_key;
use crate::crypto::sha256::Sha256Digest;
use crate::image::manifest::*;
use crate::image::manifest_def::le_bytes_to_word_arr;
use crate::ownership::{ApplicationKeyDomain, OwnershipKeyAlg};
use crate::util::num_de::HexEncoded;
use crate::util::parse_int::ParseInt;
use crate::with_unknown;
use ml_dsa::{MlDsa87, VerifyingKey};
use sphincsplus::{DecodeKey, SpxDomain, SpxPublicKey};

#[derive(Debug, Error)]
pub enum ManifestExtError {
    #[error("Extension ID 0x{0:x} has duplicate extension data.")]
    DuplicateEntry(u32),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PathOrRaw<T> {
    Path(PathBuf),
    Raw(T),
}

impl<T: Serialize> Serialize for PathOrRaw<T> {
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: Serializer,
    {
        match self {
            PathOrRaw::Path(path) => path.serialize(serializer),
            PathOrRaw::Raw(raw) => raw.serialize(serializer),
        }
    }
}

impl<'de, T: Deserialize<'de>> Deserialize<'de> for PathOrRaw<T> {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        struct PathOrRawVisitor<U>(std::marker::PhantomData<U>);
        impl<'de, U: Deserialize<'de>> serde::de::Visitor<'de> for PathOrRawVisitor<U> {
            type Value = PathOrRaw<U>;

            fn expecting(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
                f.write_str("a file path string or raw key/signature object")
            }

            fn visit_str<E: serde::de::Error>(self, v: &str) -> Result<Self::Value, E> {
                Ok(PathOrRaw::Path(PathBuf::from(v)))
            }

            fn visit_string<E: serde::de::Error>(self, v: String) -> Result<Self::Value, E> {
                Ok(PathOrRaw::Path(PathBuf::from(v)))
            }

            fn visit_map<A: serde::de::MapAccess<'de>>(
                self,
                map: A,
            ) -> Result<Self::Value, A::Error> {
                let raw = U::deserialize(serde::de::value::MapAccessDeserializer::new(map))?;
                Ok(PathOrRaw::Raw(raw))
            }

            fn visit_seq<A: serde::de::SeqAccess<'de>>(
                self,
                seq: A,
            ) -> Result<Self::Value, A::Error> {
                let raw = U::deserialize(serde::de::value::SeqAccessDeserializer::new(seq))?;
                Ok(PathOrRaw::Raw(raw))
            }
        }
        deserializer.deserialize_any(PathOrRawVisitor(std::marker::PhantomData))
    }
}

/// Byte vector serialized as lowercase hex string and deserialized from either a hex string
/// (optional `"0x"` prefix) or a sequence of byte integers.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct HexBytes(pub Vec<u8>);

impl Serialize for HexBytes {
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: Serializer,
    {
        serializer.serialize_str(&hex::encode(&self.0))
    }
}

impl<'de> Deserialize<'de> for HexBytes {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        struct HexBytesVisitor;
        impl<'de> serde::de::Visitor<'de> for HexBytesVisitor {
            type Value = HexBytes;

            fn expecting(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
                f.write_str("a hex string or sequence of bytes")
            }

            fn visit_str<E: serde::de::Error>(self, v: &str) -> Result<Self::Value, E> {
                let s = v
                    .strip_prefix("0x")
                    .or_else(|| v.strip_prefix("0X"))
                    .unwrap_or(v);
                let bytes = hex::decode(s).map_err(E::custom)?;
                Ok(HexBytes(bytes))
            }

            fn visit_seq<A: serde::de::SeqAccess<'de>>(
                self,
                mut seq: A,
            ) -> Result<Self::Value, A::Error> {
                let mut bytes = Vec::new();
                while let Some(b) = seq.next_element::<u8>()? {
                    bytes.push(b);
                }
                Ok(HexBytes(bytes))
            }
        }
        deserializer.deserialize_any(HexBytesVisitor)
    }
}

/// Raw ECDSA P-256 public key in OpenTitan little-endian byte order (`x`, `y`).
#[derive(Debug, Clone, PartialEq, Eq, Deserialize, Serialize)]
pub struct RawEcdsaKeySpec {
    pub x: HexBytes,
    pub y: HexBytes,
}

impl From<&EcdsaRawPublicKey> for RawEcdsaKeySpec {
    fn from(k: &EcdsaRawPublicKey) -> Self {
        Self {
            x: HexBytes(k.x.clone()),
            y: HexBytes(k.y.clone()),
        }
    }
}

impl TryFrom<&RawEcdsaKeySpec> for EcdsaRawPublicKey {
    type Error = anyhow::Error;
    fn try_from(v: &RawEcdsaKeySpec) -> Result<Self> {
        ensure!(
            v.x.0.len() == 32,
            "ECDSA public key x must be 32 bytes (got {})",
            v.x.0.len()
        );
        ensure!(
            v.y.0.len() == 32,
            "ECDSA public key y must be 32 bytes (got {})",
            v.y.0.len()
        );
        Ok(EcdsaRawPublicKey {
            x: v.x.0.clone(),
            y: v.y.0.clone(),
        })
    }
}

/// Raw ECDSA P-256 signature in OpenTitan little-endian byte order (`r`, `s`).
#[derive(Debug, Clone, PartialEq, Eq, Deserialize, Serialize)]
pub struct RawEcdsaSigSpec {
    pub r: HexBytes,
    pub s: HexBytes,
}

impl From<&EcdsaRawSignature> for RawEcdsaSigSpec {
    fn from(s: &EcdsaRawSignature) -> Self {
        Self {
            r: HexBytes(s.r.clone()),
            s: HexBytes(s.s.clone()),
        }
    }
}

impl TryFrom<&RawEcdsaSigSpec> for EcdsaRawSignature {
    type Error = anyhow::Error;
    fn try_from(v: &RawEcdsaSigSpec) -> Result<Self> {
        ensure!(
            v.r.0.len() == 32,
            "ECDSA signature r must be 32 bytes (got {})",
            v.r.0.len()
        );
        ensure!(
            v.s.0.len() == 32,
            "ECDSA signature s must be 32 bytes (got {})",
            v.s.0.len()
        );
        Ok(EcdsaRawSignature {
            r: v.r.0.clone(),
            s: v.s.0.clone(),
        })
    }
}

/// Raw SPHINCS+ key or signature bytes (accepts `{ data: "<hex>" }`, `{ key: "<hex>" }`,
/// `{ hex: "<hex>" }`, or a JSON byte array `[u8, ...]`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RawSpxBytesSpec(pub Vec<u8>);

impl Serialize for RawSpxBytesSpec {
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: Serializer,
    {
        #[derive(Serialize)]
        struct Wrapper<'a> {
            data: HexBytes,
            #[serde(skip)]
            _phantom: std::marker::PhantomData<&'a ()>,
        }
        Wrapper {
            data: HexBytes(self.0.clone()),
            _phantom: std::marker::PhantomData,
        }
        .serialize(serializer)
    }
}

impl<'de> Deserialize<'de> for RawSpxBytesSpec {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        struct Visitor;
        impl<'de> serde::de::Visitor<'de> for Visitor {
            type Value = RawSpxBytesSpec;
            fn expecting(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
                f.write_str("a byte array or object with `data`/`key`/`hex` field")
            }
            fn visit_seq<A: serde::de::SeqAccess<'de>>(
                self,
                mut seq: A,
            ) -> Result<Self::Value, A::Error> {
                let mut v = Vec::new();
                while let Some(b) = seq.next_element::<u8>()? {
                    v.push(b);
                }
                Ok(RawSpxBytesSpec(v))
            }
            fn visit_map<A: serde::de::MapAccess<'de>>(
                self,
                mut map: A,
            ) -> Result<Self::Value, A::Error> {
                let mut found: Option<HexBytes> = None;
                while let Some(k) = map.next_key::<String>()? {
                    match k.as_str() {
                        "data" | "key" | "hex" | "signature" => {
                            found = Some(map.next_value::<HexBytes>()?);
                        }
                        _ => {
                            let _ = map.next_value::<serde::de::IgnoredAny>()?;
                        }
                    }
                }
                found
                    .map(|h| RawSpxBytesSpec(h.0))
                    .ok_or_else(|| serde::de::Error::missing_field("data"))
            }
        }
        deserializer.deserialize_any(Visitor)
    }
}

fn parse_u32_str(s: &str) -> Result<u32, String> {
    u32::from_str(s.trim()).map_err(|e| format!("invalid u32 `{s}`: {e}"))
}

fn de_u32_flex<'de, D: Deserializer<'de>>(deserializer: D) -> Result<u32, D::Error> {
    struct Visitor;
    impl<'de> serde::de::Visitor<'de> for Visitor {
        type Value = u32;
        fn expecting(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
            f.write_str("a u32 integer or hex/decimal string")
        }
        fn visit_u64<E: serde::de::Error>(self, v: u64) -> Result<u32, E> {
            u32::try_from(v).map_err(E::custom)
        }
        fn visit_i64<E: serde::de::Error>(self, v: i64) -> Result<u32, E> {
            u32::try_from(v).map_err(E::custom)
        }
        fn visit_str<E: serde::de::Error>(self, v: &str) -> Result<u32, E> {
            parse_u32_str(v).map_err(E::custom)
        }
    }
    deserializer.deserialize_any(Visitor)
}

#[derive(Deserialize)]
struct FlexU32(#[serde(deserialize_with = "de_u32_flex")] u32);

fn de_u32_array_flex<'de, D: Deserializer<'de>, const N: usize>(
    deserializer: D,
) -> Result<[u32; N], D::Error> {
    let vals = Vec::<FlexU32>::deserialize(deserializer)?;
    if vals.len() != N {
        return Err(serde::de::Error::invalid_length(
            vals.len(),
            &format!("an array of {N} u32 values").as_str(),
        ));
    }
    let mut out = [0u32; N];
    for (dst, src) in out.iter_mut().zip(vals.into_iter()) {
        *dst = src.0;
    }
    Ok(out)
}

fn ser_u32_hex<S: Serializer>(v: &u32, serializer: S) -> Result<S::Ok, S::Error> {
    serializer.serialize_str(&format!("0x{v:08x}"))
}

fn ser_u32_array_hex<S: Serializer, const N: usize>(
    v: &[u32; N],
    serializer: S,
) -> Result<S::Ok, S::Error> {
    let strs: Vec<String> = v.iter().map(|w| format!("0x{w:08x}")).collect();
    strs.serialize(serializer)
}

fn parse_cert_type_str(s: &str) -> Result<u32, String> {
    match s.trim() {
        "INTR" | "Intermediate" | "INTERMEDIATE" | "intermediate" => {
            Ok(DELEGATION_CERT_TYPE_INTERMEDIATE)
        }
        "LEAF" | "Leaf" | "leaf" => Ok(DELEGATION_CERT_TYPE_LEAF),
        other => parse_u32_str(other),
    }
}

fn de_cert_type_opt<'de, D: Deserializer<'de>>(deserializer: D) -> Result<Option<u32>, D::Error> {
    struct Visitor;
    impl<'de> serde::de::Visitor<'de> for Visitor {
        type Value = Option<u32>;
        fn expecting(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
            f.write_str("`INTR`, `LEAF`, a u32 integer/hex string, or null")
        }
        fn visit_none<E: serde::de::Error>(self) -> Result<Self::Value, E> {
            Ok(None)
        }
        fn visit_unit<E: serde::de::Error>(self) -> Result<Self::Value, E> {
            Ok(None)
        }
        fn visit_u64<E: serde::de::Error>(self, v: u64) -> Result<Self::Value, E> {
            u32::try_from(v).map(Some).map_err(E::custom)
        }
        fn visit_i64<E: serde::de::Error>(self, v: i64) -> Result<Self::Value, E> {
            u32::try_from(v).map(Some).map_err(E::custom)
        }
        fn visit_str<E: serde::de::Error>(self, v: &str) -> Result<Self::Value, E> {
            parse_cert_type_str(v).map(Some).map_err(E::custom)
        }
    }
    deserializer.deserialize_any(Visitor)
}

fn ser_cert_type_opt<S: Serializer>(v: &Option<u32>, serializer: S) -> Result<S::Ok, S::Error> {
    match v {
        None => serializer.serialize_none(),
        Some(val) if *val == DELEGATION_CERT_TYPE_INTERMEDIATE => serializer.serialize_str("INTR"),
        Some(val) if *val == DELEGATION_CERT_TYPE_LEAF => serializer.serialize_str("LEAF"),
        Some(val) => serializer.serialize_str(&format!("0x{val:08x}")),
    }
}

fn de_target_identifier<'de, D: Deserializer<'de>>(deserializer: D) -> Result<u32, D::Error> {
    struct Visitor;
    impl<'de> serde::de::Visitor<'de> for Visitor {
        type Value = u32;
        fn expecting(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
            f.write_str("`OTB0`, `OTRE`, or a non-zero u32 target_identifier")
        }
        fn visit_u64<E: serde::de::Error>(self, v: u64) -> Result<u32, E> {
            u32::try_from(v).map_err(E::custom)
        }
        fn visit_i64<E: serde::de::Error>(self, v: i64) -> Result<u32, E> {
            u32::try_from(v).map_err(E::custom)
        }
        fn visit_str<E: serde::de::Error>(self, v: &str) -> Result<u32, E> {
            match v.trim() {
                "OTB0" | "BL0" | "bl0" => Ok(CHIP_BL0_IDENTIFIER),
                "OTRE" | "ROM_EXT" | "rom_ext" => Ok(CHIP_ROM_EXT_IDENTIFIER),
                other => parse_u32_str(other).map_err(E::custom),
            }
        }
    }
    deserializer.deserialize_any(Visitor)
}

fn de_key_alg<'de, D: Deserializer<'de>>(deserializer: D) -> Result<u32, D::Error> {
    struct Visitor;
    impl<'de> serde::de::Visitor<'de> for Visitor {
        type Value = u32;
        fn expecting(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
            f.write_str(
                "`EcdsaP256`/`P256`, `HybridSpxPure`/`H+Pu`, `HybridSpxPrehash`/`H+S2`, or u32",
            )
        }
        fn visit_u64<E: serde::de::Error>(self, v: u64) -> Result<u32, E> {
            u32::try_from(v).map_err(E::custom)
        }
        fn visit_i64<E: serde::de::Error>(self, v: i64) -> Result<u32, E> {
            u32::try_from(v).map_err(E::custom)
        }
        fn visit_str<E: serde::de::Error>(self, v: &str) -> Result<u32, E> {
            match v.trim() {
                "EcdsaP256" | "P256" => Ok(u32::from(OwnershipKeyAlg::EcdsaP256)),
                "HybridSpxPure" | "H+Pu" => Ok(u32::from(OwnershipKeyAlg::HybridSpxPure)),
                "HybridSpxPrehash" | "H+S2" => Ok(u32::from(OwnershipKeyAlg::HybridSpxPrehash)),
                other => parse_u32_str(other).map_err(E::custom),
            }
        }
    }
    deserializer.deserialize_any(Visitor)
}

fn de_key_domain<'de, D: Deserializer<'de>>(deserializer: D) -> Result<u32, D::Error> {
    struct Visitor;
    impl<'de> serde::de::Visitor<'de> for Visitor {
        type Value = u32;
        fn expecting(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
            f.write_str("`Prod`, `Dev`, `Test`, `Unknown`/0, or u32")
        }
        fn visit_u64<E: serde::de::Error>(self, v: u64) -> Result<u32, E> {
            u32::try_from(v).map_err(E::custom)
        }
        fn visit_i64<E: serde::de::Error>(self, v: i64) -> Result<u32, E> {
            u32::try_from(v).map_err(E::custom)
        }
        fn visit_str<E: serde::de::Error>(self, v: &str) -> Result<u32, E> {
            match v.trim() {
                "" | "Unknown" | "unknown" | "None" | "none" => Ok(0),
                "Prod" | "prod" | "PROD" => Ok(u32::from(ApplicationKeyDomain::Prod)),
                "Dev" | "dev" | "dev_" | "DEV" => Ok(u32::from(ApplicationKeyDomain::Dev)),
                "Test" | "test" | "TEST" => Ok(u32::from(ApplicationKeyDomain::Test)),
                other => parse_u32_str(other).map_err(E::custom),
            }
        }
    }
    deserializer.deserialize_any(Visitor)
}

fn de_expiration_epoch<'de, D: Deserializer<'de>>(deserializer: D) -> Result<[u32; 2], D::Error> {
    struct Visitor;
    impl<'de> serde::de::Visitor<'de> for Visitor {
        type Value = [u32; 2];
        fn expecting(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
            f.write_str("`[low, high]`, `{timestamp_low, timestamp_high}`, or u64")
        }
        fn visit_u64<E: serde::de::Error>(self, v: u64) -> Result<[u32; 2], E> {
            Ok([(v & 0xFFFF_FFFF) as u32, (v >> 32) as u32])
        }
        fn visit_i64<E: serde::de::Error>(self, v: i64) -> Result<[u32; 2], E> {
            let u = u64::try_from(v).map_err(E::custom)?;
            self.visit_u64(u)
        }
        fn visit_str<E: serde::de::Error>(self, v: &str) -> Result<[u32; 2], E> {
            let u = u64::from_str(v.trim()).map_err(E::custom)?;
            self.visit_u64(u)
        }
        fn visit_seq<A: serde::de::SeqAccess<'de>>(self, mut seq: A) -> Result<[u32; 2], A::Error> {
            let low = seq
                .next_element::<FlexU32>()?
                .ok_or_else(|| serde::de::Error::invalid_length(0, &self))?
                .0;
            let high = seq
                .next_element::<FlexU32>()?
                .ok_or_else(|| serde::de::Error::invalid_length(1, &self))?
                .0;
            if seq.next_element::<serde::de::IgnoredAny>()?.is_some() {
                return Err(serde::de::Error::invalid_length(3, &self));
            }
            Ok([low, high])
        }
        fn visit_map<A: serde::de::MapAccess<'de>>(self, mut map: A) -> Result<[u32; 2], A::Error> {
            let mut low = 0u32;
            let mut high = 0u32;
            while let Some(k) = map.next_key::<String>()? {
                match k.as_str() {
                    "timestamp_low" | "low" => low = map.next_value::<FlexU32>()?.0,
                    "timestamp_high" | "high" => high = map.next_value::<FlexU32>()?.0,
                    _ => {
                        let _ = map.next_value::<serde::de::IgnoredAny>()?;
                    }
                }
            }
            Ok([low, high])
        }
    }
    deserializer.deserialize_any(Visitor)
}

fn default_delegation_version() -> u32 {
    DELEGATION_CERT_VERSION_1
}

fn default_delegate_key_alg() -> u32 {
    u32::from(OwnershipKeyAlg::EcdsaP256)
}

fn default_max_security_version() -> u32 {
    DELEGATION_MAX_SECURITY_VERSION_CAP
}

fn default_allowed_slots() -> u32 {
    DELEGATION_ALLOWED_SLOTS_MASK
}

fn default_usage_constraint() -> u32 {
    DELEGATION_USAGE_CONSTRAINT_CAPABILITY_MASK
}

/// HJSON/JSON specification for a single Option 2 delegation certificate inside `DLGC`.
#[derive(Clone, Debug, Deserialize, PartialEq, Serialize)]
pub struct DelegationCertSpec {
    #[serde(
        default,
        deserialize_with = "de_cert_type_opt",
        serialize_with = "ser_cert_type_opt"
    )]
    pub cert_type: Option<u32>,
    #[serde(
        default = "default_delegation_version",
        deserialize_with = "de_u32_flex"
    )]
    pub version: u32,
    #[serde(
        default,
        deserialize_with = "de_u32_flex",
        serialize_with = "ser_u32_hex"
    )]
    pub issuer_key_id: u32,
    #[serde(
        default = "default_delegate_key_alg",
        deserialize_with = "de_key_alg",
        serialize_with = "ser_u32_hex"
    )]
    pub delegate_key_alg: u32,
    pub delegate_public_key: PathOrRaw<RawEcdsaKeySpec>,
    #[serde(
        deserialize_with = "de_target_identifier",
        serialize_with = "ser_u32_hex"
    )]
    pub target_identifier: u32,
    #[serde(default, deserialize_with = "de_u32_flex")]
    pub min_security_version: u32,
    #[serde(
        default = "default_max_security_version",
        deserialize_with = "de_u32_flex",
        serialize_with = "ser_u32_hex"
    )]
    pub max_security_version: u32,
    #[serde(
        default = "default_allowed_slots",
        deserialize_with = "de_u32_flex",
        serialize_with = "ser_u32_hex"
    )]
    pub allowed_slots: u32,
    #[serde(
        default,
        deserialize_with = "de_expiration_epoch",
        serialize_with = "ser_u32_array_hex"
    )]
    pub expiration_epoch: [u32; 2],
    #[serde(
        default = "default_usage_constraint",
        deserialize_with = "de_u32_flex",
        serialize_with = "ser_u32_hex"
    )]
    pub usage_constraint: u32,
    #[serde(
        default,
        deserialize_with = "de_u32_flex",
        serialize_with = "ser_u32_hex"
    )]
    pub required_selector_bits: u32,
    #[serde(
        default,
        deserialize_with = "de_u32_array_flex",
        serialize_with = "ser_u32_array_hex"
    )]
    pub device_id: [u32; 8],
    #[serde(
        default,
        deserialize_with = "de_u32_flex",
        serialize_with = "ser_u32_hex"
    )]
    pub manuf_state_creator: u32,
    #[serde(
        default,
        deserialize_with = "de_u32_flex",
        serialize_with = "ser_u32_hex"
    )]
    pub manuf_state_owner: u32,
    #[serde(
        default,
        deserialize_with = "de_u32_flex",
        serialize_with = "ser_u32_hex"
    )]
    pub life_cycle_state: u32,
    #[serde(
        default,
        deserialize_with = "de_key_domain",
        serialize_with = "ser_u32_hex"
    )]
    pub key_domain: u32,
    #[serde(
        default,
        deserialize_with = "de_u32_array_flex",
        serialize_with = "ser_u32_array_hex"
    )]
    pub key_diversifier: [u32; 7],
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub issuer_signature: Option<PathOrRaw<RawEcdsaSigSpec>>,
}

/// HJSON/JSON specification for a single Option 2 Hybrid SPX companion entry inside `DLGS`.
#[derive(Clone, Debug, Deserialize, PartialEq, Serialize)]
pub struct DelegationSpxEntrySpec {
    pub delegate_spx_key: PathOrRaw<RawSpxBytesSpec>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub signature: Option<PathOrRaw<RawSpxBytesSpec>>,
}

with_unknown! {
    /// Known manifest extension variant IDs.
    #[derive(Default)]
    pub enum ManifestExtId: u32 {
        spx_key = MANIFEST_EXT_ID_SPX_KEY,
        spx_signature = MANIFEST_EXT_ID_SPX_SIGNATURE,
        image_type = MANIFEST_EXT_ID_IMAGE_TYPE,
        secver_write = MANIFEST_EXT_ID_SECVER_WRITE,
        isfb = MANIFEST_EXT_ID_ISFB,
        isfb_erase = MANIFEST_EXT_ID_ISFB_ERASE,
        owner_transfer_blob = MANIFEST_EXT_ID_OWNER_TRANSFER_BLOB,
        mldsa87_key = MANIFEST_EXT_ID_MLDSA87_KEY,
        mldsa87_signature = MANIFEST_EXT_ID_MLDSA87_SIGNATURE,
        delegation_cert = MANIFEST_EXT_ID_DELEGATION_CERT,
        delegation_cert_spx = MANIFEST_EXT_ID_DELEGATION_CERT_SPX,
        delegation_cert_mldsa = MANIFEST_EXT_ID_DELEGATION_CERT_MLDSA,
    }
}

/// Top level spec for manifest extension HJSON files.
#[derive(Default, Debug, Deserialize, Serialize)]
pub struct ManifestExtSpec {
    pub extension_params: Vec<ManifestExtEntrySpec>,
    #[serde(skip)]
    relative_path: Option<PathBuf>,
}

#[derive(Debug, Clone, PartialEq, Deserialize, Serialize)]
pub struct ProductExpr {
    pub mask: HexEncoded<u32>,
    pub value: HexEncoded<u32>,
}

/// Specs for the known extension variants.
///
/// This includes a raw variant that can take any id, name, and value.
#[derive(Clone, Debug, Deserialize, PartialEq, Serialize)]
pub enum ManifestExtEntrySpec {
    #[serde(alias = "spx_key")]
    SpxKey {
        /// The path to the SPHINCS+ public or private key.
        spx_key: PathBuf,
    },
    #[serde(alias = "spx_signature")]
    SpxSignature {
        /// The path to the SPHINCS+ signature.
        spx_signature: PathBuf,
    },
    #[serde(alias = "mldsa87_key")]
    Mldsa87Key {
        /// The path to the ML-DSA-87 public or private key.
        mldsa87_key: PathBuf,
    },
    #[serde(alias = "mldsa87_signature")]
    Mldsa87Signature {
        /// The path to the ML-DSA-87 signature.
        mldsa87_signature: PathBuf,
    },

    #[serde(alias = "image_type")]
    ImageType { image_type: u32 },

    #[serde(alias = "secver_write")]
    SecVerWrite {
        /// Whether or not to write the security version into boot data.
        secver_write: bool,
    },

    #[serde(alias = "integrator_specific_firmware_binding")]
    Isfb {
        strike_mask: HexEncoded<u128>,
        product_expr: Vec<ProductExpr>,
    },

    #[serde(alias = "isfb_erase_policy")]
    IsfbErasePolicy { erase_allowed: bool },

    #[serde(alias = "owner_transfer_blob")]
    OwnerTransferBlob {
        owner_block: PathBuf,
        #[serde(default)]
        detached_signature: Option<PathBuf>,
    },

    #[serde(alias = "delegation_chain")]
    DelegationChain {
        certs: Vec<DelegationCertSpec>,
        /// Optional Tier-0 Root ECDSA key path for self-contained manifest signing flows.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        root_ecdsa_key: Option<PathBuf>,
        /// Optional issuer ECDSA private key paths (`[root]` for depth 1; `[root, interm]` for depth 2).
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        issuer_ecdsa_keys: Vec<PathBuf>,
    },

    #[serde(alias = "delegation_chain_spx")]
    DelegationChainSpx {
        entries: Vec<DelegationSpxEntrySpec>,
        /// Optional Tier-0 Root SPX key path.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        root_spx_key: Option<PathBuf>,
        /// Optional issuer SPX private key paths (`[root]` for depth 1; `[root, interm]` for depth 2).
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        issuer_spx_keys: Vec<PathBuf>,
    },

    #[serde(alias = "raw")]
    Raw {
        name: HexEncoded<u32>,
        identifier: HexEncoded<u32>,
        signed: bool,
        #[serde(default)]
        alignment: Option<HexEncoded<u32>>,
        #[serde(default)]
        value: Option<Vec<HexEncoded<u8>>>,
        #[serde(default)]
        file: Option<PathBuf>,
    },
}

#[derive(Debug)]
pub enum ManifestExtEntry {
    SpxKey(ManifestExtSpxKey),
    SpxSignature(Box<ManifestExtSpxSignature>),
    Mldsa87Key(Box<ManifestExtMldsa87Key>),
    Mldsa87Signature(Box<ManifestExtMldsa87Signature>),
    ImageType(ManifestExtImageType),
    SecVerWrite(ManifestExtSecVerWrite),
    Isfb(ManifestExtIsfb),
    IsfbErasePolicy(ManifestExtIsfbErasePolicy),
    OwnerTransferBlob {
        header: ManifestExtHeader,
        owner_block: Vec<u8>,
        detached_signature: Option<Vec<u8>>,
    },
    DelegationChain(ManifestExtDelegationChain),
    DelegationChainSpx(ManifestExtDelegationChainSpx),
    Raw {
        header: ManifestExtHeader,
        alignment: u32,
        data: Vec<u8>,
    },
}

impl ManifestExtSpec {
    /// Reads in a `ManifestExtSpec` from an HJSON file.
    ///
    /// The parent of `path` (the directory containing the HJSON file to be loaded) is used when
    /// resolving relative paths for any extension data that references a file.
    pub fn read_from_file(path: &Path) -> Result<Self> {
        let mut spec: Self = deser_hjson::from_str(&std::fs::read_to_string(path)?)?;
        spec.relative_path = path.parent().map(|v| v.to_owned());
        Ok(spec)
    }

    /// The partent of the path that was provided when loading this spec.
    pub fn source_path(&self) -> Option<&Path> {
        self.relative_path.as_deref()
    }
}

impl ManifestExtEntrySpec {
    pub fn id(&self) -> u32 {
        match self {
            ManifestExtEntrySpec::SpxKey { spx_key: _ } => MANIFEST_EXT_ID_SPX_KEY,
            ManifestExtEntrySpec::SpxSignature { spx_signature: _ } => {
                MANIFEST_EXT_ID_SPX_SIGNATURE
            }
            ManifestExtEntrySpec::Mldsa87Key { .. } => MANIFEST_EXT_ID_MLDSA87_KEY,
            ManifestExtEntrySpec::Mldsa87Signature { .. } => MANIFEST_EXT_ID_MLDSA87_SIGNATURE,
            ManifestExtEntrySpec::SecVerWrite { .. } => MANIFEST_EXT_ID_SECVER_WRITE,
            ManifestExtEntrySpec::Isfb { .. } => MANIFEST_EXT_ID_ISFB,
            ManifestExtEntrySpec::IsfbErasePolicy { .. } => MANIFEST_EXT_ID_ISFB_ERASE,
            ManifestExtEntrySpec::ImageType { image_type: _ } => MANIFEST_EXT_ID_IMAGE_TYPE,
            ManifestExtEntrySpec::OwnerTransferBlob { .. } => MANIFEST_EXT_ID_OWNER_TRANSFER_BLOB,
            ManifestExtEntrySpec::DelegationChain { .. } => MANIFEST_EXT_ID_DELEGATION_CERT,
            ManifestExtEntrySpec::DelegationChainSpx { .. } => MANIFEST_EXT_ID_DELEGATION_CERT_SPX,
            ManifestExtEntrySpec::Raw { identifier, .. } => **identifier,
        }
    }

    pub fn is_signed(&self) -> bool {
        match self {
            ManifestExtEntrySpec::SpxKey { .. }
            | ManifestExtEntrySpec::Mldsa87Key { .. }
            | ManifestExtEntrySpec::SecVerWrite { .. }
            | ManifestExtEntrySpec::Isfb { .. }
            | ManifestExtEntrySpec::IsfbErasePolicy { .. }
            | ManifestExtEntrySpec::ImageType { .. }
            | ManifestExtEntrySpec::DelegationChain { .. } => true,
            ManifestExtEntrySpec::SpxSignature { .. }
            | ManifestExtEntrySpec::Mldsa87Signature { .. }
            | ManifestExtEntrySpec::OwnerTransferBlob { .. }
            | ManifestExtEntrySpec::DelegationChainSpx { .. } => false,
            ManifestExtEntrySpec::Raw { signed, .. } => *signed,
        }
    }
}

impl ManifestExtEntry {
    /// Creates a new manifest extension from a given SPHINCS+ `key`.
    pub fn new_spx_key_entry(key: &SpxPublicKey) -> Result<Self> {
        Ok(ManifestExtEntry::SpxKey(ManifestExtSpxKey {
            header: ManifestExtHeader {
                identifier: MANIFEST_EXT_ID_SPX_KEY,
                name: MANIFEST_EXT_NAME_SPX_KEY,
            },
            key: SigverifySpxKey {
                data: le_bytes_to_word_arr(key.as_bytes())?,
            },
        }))
    }

    /// Creates a new manifest extension from a given SPHINCS+ `signature`.
    pub fn new_spx_signature_entry(signature: &[u8]) -> Result<Self> {
        Ok(ManifestExtEntry::SpxSignature(Box::new(
            ManifestExtSpxSignature {
                header: ManifestExtHeader {
                    identifier: MANIFEST_EXT_ID_SPX_SIGNATURE,
                    name: MANIFEST_EXT_NAME_SPX_SIGNATURE,
                },
                signature: SigverifySpxSignature {
                    data: le_bytes_to_word_arr(signature)?,
                },
            },
        )))
    }

    /// Creates a new manifest extension from a given ML-DSA-87 `key`.
    pub fn new_mldsa87_key_entry(key: &VerifyingKey<MlDsa87>) -> Result<Self> {
        Ok(ManifestExtEntry::Mldsa87Key(Box::new(
            ManifestExtMldsa87Key {
                header: ManifestExtHeader {
                    identifier: MANIFEST_EXT_ID_MLDSA87_KEY,
                    name: MANIFEST_EXT_NAME_MLDSA87_KEY,
                },
                key: SigverifyMldsa87Key {
                    data: le_bytes_to_word_arr(&key.encode())?,
                },
            },
        )))
    }

    /// Creates a new manifest extension from a given ML-DSA-87 `signature`.
    pub fn new_mldsa87_signature_entry(signature: &[u8]) -> Result<Self> {
        ensure!(
            signature.len() == MLDSA87_SIGNATURE_BYTES,
            "Unexpected ML-DSA-87 signature length {}",
            signature.len()
        );
        Ok(ManifestExtEntry::Mldsa87Signature(Box::new(
            ManifestExtMldsa87Signature {
                header: ManifestExtHeader {
                    identifier: MANIFEST_EXT_ID_MLDSA87_SIGNATURE,
                    name: MANIFEST_EXT_NAME_MLDSA87_SIGNATURE,
                },
                signature: SigverifyMldsa87Signature {
                    data: le_bytes_to_word_arr(signature)?,
                },
            },
        )))
    }

    pub fn new_image_type_entry(image_type: u32) -> Result<Self> {
        Ok(ManifestExtEntry::ImageType(ManifestExtImageType {
            header: ManifestExtHeader {
                identifier: MANIFEST_EXT_ID_IMAGE_TYPE,
                name: MANIFEST_EXT_NAME_IMAGE_TYPE,
            },
            image_type,
        }))
    }

    pub fn new_secver_write_entry(write: u32) -> Result<Self> {
        Ok(ManifestExtEntry::SecVerWrite(ManifestExtSecVerWrite {
            header: ManifestExtHeader {
                identifier: MANIFEST_EXT_ID_SECVER_WRITE,
                name: MANIFEST_EXT_NAME_SECVER_WRITE,
            },
            write,
        }))
    }

    pub fn new_isfb_erase_policy_entry(erase_allowed: u32) -> Result<Self> {
        Ok(ManifestExtEntry::IsfbErasePolicy(
            ManifestExtIsfbErasePolicy {
                header: ManifestExtHeader {
                    identifier: MANIFEST_EXT_ID_ISFB_ERASE,
                    name: MANIFEST_EXT_NAME_ISFB_ERASE,
                },
                erase_allowed,
            },
        ))
    }

    pub fn new_isfb_entry(strike_mask: u128, product_expr_spec: Vec<ProductExpr>) -> Result<Self> {
        let product_expr_count = product_expr_spec.len() as u32;
        let product_expr = product_expr_spec
            .into_iter()
            .map(|expr| ManifestExtIsfbProductExpr {
                mask: expr.mask.0,
                value: expr.value.0,
            })
            .collect();
        Ok(ManifestExtEntry::Isfb(ManifestExtIsfb {
            header: ManifestExtHeader {
                identifier: MANIFEST_EXT_ID_ISFB,
                name: MANIFEST_EXT_NAME_ISFB,
            },
            strike_mask,
            product_expr_count,
            product_expr,
        }))
    }

    /// Creates a new manifest extension from a given `spec`.
    pub fn from_spec(spec: &ManifestExtEntrySpec) -> Result<Self> {
        Ok(match spec {
            ManifestExtEntrySpec::SpxKey { spx_key } => {
                ManifestExtEntry::new_spx_key_entry(&SpxPublicKey::read_pem_file(spx_key)?)?
            }
            ManifestExtEntrySpec::SpxSignature { spx_signature } => {
                ManifestExtEntry::new_spx_signature_entry(&std::fs::read(spx_signature)?)?
            }
            ManifestExtEntrySpec::Mldsa87Key { mldsa87_key } => {
                ManifestExtEntry::new_mldsa87_key_entry(&load_mldsa_key::<MlDsa87>(mldsa87_key)?.0)?
            }
            ManifestExtEntrySpec::Mldsa87Signature { mldsa87_signature } => {
                ManifestExtEntry::new_mldsa87_signature_entry(&std::fs::read(mldsa87_signature)?)?
            }
            ManifestExtEntrySpec::ImageType { image_type } => {
                ManifestExtEntry::new_image_type_entry(*image_type)?
            }
            ManifestExtEntrySpec::SecVerWrite { secver_write } => {
                ManifestExtEntry::new_secver_write_entry(
                    (if *secver_write {
                        HardenedBool::True
                    } else {
                        HardenedBool::False
                    })
                    .into(),
                )?
            }
            ManifestExtEntrySpec::IsfbErasePolicy { erase_allowed } => {
                ManifestExtEntry::new_isfb_erase_policy_entry(
                    (if *erase_allowed {
                        HardenedBool::True
                    } else {
                        HardenedBool::False
                    })
                    .into(),
                )?
            }
            ManifestExtEntrySpec::Isfb {
                strike_mask,
                product_expr,
            } => ManifestExtEntry::new_isfb_entry(**strike_mask, product_expr.to_vec())?,
            ManifestExtEntrySpec::OwnerTransferBlob {
                owner_block,
                detached_signature,
            } => {
                let owner_data = std::fs::read(owner_block).with_context(|| {
                    format!("Failed to read owner block file {:?}", owner_block)
                })?;
                anyhow::ensure!(
                    owner_data.len() == 2048,
                    "Owner block must be exactly 2048 bytes (got {})",
                    owner_data.len()
                );
                let sig_data = match detached_signature {
                    Some(path) => {
                        let mut data = std::fs::read(path).with_context(|| {
                            format!("Failed to read detached signature file {:?}", path)
                        })?;
                        anyhow::ensure!(
                            data.len() <= 8192,
                            "Detached signature size ({}) exceeds maximum limit (8192 bytes)",
                            data.len()
                        );
                        data.resize(8192, 0xff);
                        Some(data)
                    }
                    None => None,
                };
                ManifestExtEntry::OwnerTransferBlob {
                    header: ManifestExtHeader {
                        identifier: MANIFEST_EXT_ID_OWNER_TRANSFER_BLOB,
                        name: MANIFEST_EXT_NAME_OWNER_TRANSFER_BLOB,
                    },
                    owner_block: owner_data,
                    detached_signature: sig_data,
                }
            }
            ManifestExtEntrySpec::DelegationChain { certs, .. } => {
                ManifestExtEntry::new_delegation_chain_from_specs(certs)?
            }
            ManifestExtEntrySpec::DelegationChainSpx { entries, .. } => {
                ManifestExtEntry::new_delegation_chain_spx_from_specs(entries)?
            }
            ManifestExtEntrySpec::Raw {
                name,
                identifier,
                alignment,
                value,
                file,
                ..
            } => {
                let data = if let Some(path) = file {
                    std::fs::read(path)
                        .with_context(|| format!("Failed to read raw extension file {:?}", path))?
                } else if let Some(val) = value {
                    val.iter().map(|v| **v).collect()
                } else {
                    anyhow::bail!("Raw extension must specify either value or file");
                };
                ManifestExtEntry::Raw {
                    header: ManifestExtHeader {
                        identifier: **identifier,
                        name: **name,
                    },
                    alignment: alignment.as_ref().map(|v| **v).unwrap_or(4),
                    data,
                }
            }
        })
    }

    /// Creates a new packed `DLGC` (`ManifestExtDelegationChain`) extension from cert records.
    pub fn new_delegation_chain_entry(certs: Vec<ManifestExtDelegationCert>) -> Result<Self> {
        let chain = ManifestExtDelegationChain {
            header: ManifestExtHeader {
                identifier: MANIFEST_EXT_ID_DELEGATION_CERT,
                name: MANIFEST_EXT_NAME_DELEGATION_CERT,
            },
            cert_count: u32::try_from(certs.len())?,
            certs,
        };
        validate_delegation_chain(&chain, /*require_signed=*/ false)?;
        Ok(ManifestExtEntry::DelegationChain(chain))
    }

    /// Creates a new packed `DLGC` extension from HJSON/JSON `DelegationCertSpec` entries.
    pub fn new_delegation_chain_from_specs(specs: &[DelegationCertSpec]) -> Result<Self> {
        ensure!(
            (1..=DELEGATION_MAX_DEPTH).contains(&specs.len()),
            "delegation_chain must contain 1..={} certificates (got {})",
            DELEGATION_MAX_DEPTH,
            specs.len()
        );
        let mut certs = Vec::with_capacity(specs.len());
        for (idx, spec) in specs.iter().enumerate() {
            let default_role = if idx + 1 == specs.len() {
                DELEGATION_CERT_TYPE_LEAF
            } else {
                DELEGATION_CERT_TYPE_INTERMEDIATE
            };
            let cert_type = spec.cert_type.unwrap_or(default_role);
            let raw_pk = load_ecdsa_public_key_spec(&spec.delegate_public_key)?;
            let delegate_public_key = SigverifyEcdsaP256PublicKey {
                x: le_bytes_to_word_arr(&raw_pk.x)?,
                y: le_bytes_to_word_arr(&raw_pk.y)?,
            };
            let issuer_signature = match &spec.issuer_signature {
                Some(sig_spec) => {
                    let raw_sig = load_ecdsa_signature_spec(sig_spec)?;
                    SigverifyEcdsaP256Signature {
                        r: le_bytes_to_word_arr(&raw_sig.r)?,
                        s: le_bytes_to_word_arr(&raw_sig.s)?,
                    }
                }
                None => SigverifyEcdsaP256Signature::default(),
            };
            certs.push(ManifestExtDelegationCert {
                cert_type,
                version: spec.version,
                issuer_key_id: spec.issuer_key_id,
                delegate_key_alg: spec.delegate_key_alg,
                delegate_public_key,
                constraints: DelegationConstraints {
                    target_identifier: spec.target_identifier,
                    min_security_version: spec.min_security_version,
                    max_security_version: spec.max_security_version,
                    allowed_slots: spec.allowed_slots,
                    expiration_epoch: ManifestTimestamp {
                        timestamp_low: spec.expiration_epoch[0],
                        timestamp_high: spec.expiration_epoch[1],
                    },
                    usage_constraint: spec.usage_constraint,
                    required_selector_bits: spec.required_selector_bits,
                    device_id: spec.device_id,
                    manuf_state_creator: spec.manuf_state_creator,
                    manuf_state_owner: spec.manuf_state_owner,
                    life_cycle_state: spec.life_cycle_state,
                    key_domain: spec.key_domain,
                    key_diversifier: spec.key_diversifier,
                },
                issuer_signature,
            });
        }
        Self::new_delegation_chain_entry(certs)
    }

    /// Creates a new packed `DLGS` (`ManifestExtDelegationChainSpx`) extension from SPX entries.
    pub fn new_delegation_chain_spx_entry(
        entries: Vec<ManifestExtDelegationSpxEntry>,
    ) -> Result<Self> {
        ensure!(
            (1..=DELEGATION_MAX_DEPTH).contains(&entries.len()),
            "delegation_chain_spx must contain 1..={} entries (got {})",
            DELEGATION_MAX_DEPTH,
            entries.len()
        );
        Ok(ManifestExtEntry::DelegationChainSpx(
            ManifestExtDelegationChainSpx {
                header: ManifestExtHeader {
                    identifier: MANIFEST_EXT_ID_DELEGATION_CERT_SPX,
                    name: MANIFEST_EXT_NAME_DELEGATION_CERT_SPX,
                },
                cert_count: u32::try_from(entries.len())?,
                entries,
            },
        ))
    }

    /// Creates a new packed `DLGS` extension from HJSON/JSON `DelegationSpxEntrySpec` entries.
    pub fn new_delegation_chain_spx_from_specs(specs: &[DelegationSpxEntrySpec]) -> Result<Self> {
        ensure!(
            (1..=DELEGATION_MAX_DEPTH).contains(&specs.len()),
            "delegation_chain_spx must contain 1..={} entries (got {})",
            DELEGATION_MAX_DEPTH,
            specs.len()
        );
        let mut entries = Vec::with_capacity(specs.len());
        for spec in specs {
            let key_bytes = match &spec.delegate_spx_key {
                PathOrRaw::Path(path) => SpxPublicKey::read_pem_file(path)
                    .with_context(|| format!("Failed to read SPX key {:?}", path))?
                    .as_bytes()
                    .to_vec(),
                PathOrRaw::Raw(raw) => raw.0.clone(),
            };
            ensure!(
                key_bytes.len() == 32,
                "SPX delegate public key must be 32 bytes (got {})",
                key_bytes.len()
            );
            let signature = match &spec.signature {
                Some(sig_spec) => {
                    let sig_bytes = match sig_spec {
                        PathOrRaw::Path(path) => std::fs::read(path)
                            .with_context(|| format!("Failed to read SPX signature {:?}", path))?,
                        PathOrRaw::Raw(raw) => raw.0.clone(),
                    };
                    ensure!(
                        sig_bytes.len() == std::mem::size_of::<SigverifySpxSignature>(),
                        "SPX delegate signature must be {} bytes (got {})",
                        std::mem::size_of::<SigverifySpxSignature>(),
                        sig_bytes.len()
                    );
                    SigverifySpxSignature {
                        data: le_bytes_to_word_arr(&sig_bytes)?,
                    }
                }
                None => SigverifySpxSignature::default(),
            };
            entries.push(ManifestExtDelegationSpxEntry {
                delegate_spx_key: SigverifySpxKey {
                    data: le_bytes_to_word_arr(&key_bytes)?,
                },
                signature,
            });
        }
        Self::new_delegation_chain_spx_entry(entries)
    }

    /// Parses a serialized manifest extension starting at `data` with expected `id`.
    pub fn parse(id: u32, data: &[u8]) -> Result<Self> {
        ensure!(
            data.len() >= std::mem::size_of::<ManifestExtHeader>(),
            "Extension 0x{id:08x} buffer too short ({} bytes)",
            data.len()
        );
        let header =
            ManifestExtHeader::read_from_bytes(&data[..std::mem::size_of::<ManifestExtHeader>()])
                .map_err(|e| anyhow::anyhow!("Failed to parse extension header: {e:?}"))?;
        ensure!(
            header.identifier == id,
            "Extension header ID 0x{:08x} does not match table ID 0x{:08x}",
            header.identifier,
            id
        );
        match id {
            MANIFEST_EXT_ID_SPX_KEY => {
                let sz = std::mem::size_of::<ManifestExtSpxKey>();
                ensure!(data.len() >= sz, "SpxKey extension truncated");
                let ext = ManifestExtSpxKey::read_from_bytes(&data[..sz])
                    .map_err(|e| anyhow::anyhow!("Failed to parse SpxKey: {e:?}"))?;
                Ok(ManifestExtEntry::SpxKey(ext))
            }
            MANIFEST_EXT_ID_SPX_SIGNATURE => {
                let sz = std::mem::size_of::<ManifestExtSpxSignature>();
                ensure!(data.len() >= sz, "SpxSignature extension truncated");
                let ext = ManifestExtSpxSignature::read_from_bytes(&data[..sz])
                    .map_err(|e| anyhow::anyhow!("Failed to parse SpxSignature: {e:?}"))?;
                Ok(ManifestExtEntry::SpxSignature(Box::new(ext)))
            }
            MANIFEST_EXT_ID_MLDSA87_KEY => {
                let sz = std::mem::size_of::<ManifestExtMldsa87Key>();
                ensure!(data.len() >= sz, "Mldsa87Key extension truncated");
                let ext = ManifestExtMldsa87Key::read_from_bytes(&data[..sz])
                    .map_err(|e| anyhow::anyhow!("Failed to parse Mldsa87Key: {e:?}"))?;
                Ok(ManifestExtEntry::Mldsa87Key(Box::new(ext)))
            }
            MANIFEST_EXT_ID_MLDSA87_SIGNATURE => {
                let sz = std::mem::size_of::<ManifestExtMldsa87Signature>();
                ensure!(data.len() >= sz, "Mldsa87Signature extension truncated");
                let ext = ManifestExtMldsa87Signature::read_from_bytes(&data[..sz])
                    .map_err(|e| anyhow::anyhow!("Failed to parse Mldsa87Signature: {e:?}"))?;
                Ok(ManifestExtEntry::Mldsa87Signature(Box::new(ext)))
            }
            MANIFEST_EXT_ID_IMAGE_TYPE => {
                let sz = std::mem::size_of::<ManifestExtImageType>();
                ensure!(data.len() >= sz, "ImageType extension truncated");
                let ext = ManifestExtImageType::read_from_bytes(&data[..sz])
                    .map_err(|e| anyhow::anyhow!("Failed to parse ImageType: {e:?}"))?;
                Ok(ManifestExtEntry::ImageType(ext))
            }
            MANIFEST_EXT_ID_SECVER_WRITE => {
                let sz = std::mem::size_of::<ManifestExtSecVerWrite>();
                ensure!(data.len() >= sz, "SecVerWrite extension truncated");
                let ext = ManifestExtSecVerWrite::read_from_bytes(&data[..sz])
                    .map_err(|e| anyhow::anyhow!("Failed to parse SecVerWrite: {e:?}"))?;
                Ok(ManifestExtEntry::SecVerWrite(ext))
            }
            MANIFEST_EXT_ID_ISFB => {
                ensure!(data.len() >= 28, "ISFB extension truncated");
                let strike_mask = u128::from_le_bytes(data[8..24].try_into()?);
                let product_expr_count = u32::from_le_bytes(data[24..28].try_into()?);
                let expected = 28usize
                    .checked_add((product_expr_count as usize) * 8)
                    .ok_or_else(|| anyhow::anyhow!("ISFB product_expr_count overflow"))?;
                ensure!(data.len() >= expected, "ISFB product_expr truncated");
                let mut product_expr = Vec::with_capacity(product_expr_count as usize);
                for i in 0..product_expr_count as usize {
                    let base = 28 + i * 8;
                    let mask = u32::from_le_bytes(data[base..base + 4].try_into()?);
                    let value = u32::from_le_bytes(data[base + 4..base + 8].try_into()?);
                    product_expr.push(ManifestExtIsfbProductExpr { mask, value });
                }
                Ok(ManifestExtEntry::Isfb(ManifestExtIsfb {
                    header,
                    strike_mask,
                    product_expr_count,
                    product_expr,
                }))
            }
            MANIFEST_EXT_ID_ISFB_ERASE => {
                let sz = std::mem::size_of::<ManifestExtIsfbErasePolicy>();
                ensure!(data.len() >= sz, "IsfbErasePolicy extension truncated");
                let ext = ManifestExtIsfbErasePolicy::read_from_bytes(&data[..sz])
                    .map_err(|e| anyhow::anyhow!("Failed to parse IsfbErasePolicy: {e:?}"))?;
                Ok(ManifestExtEntry::IsfbErasePolicy(ext))
            }
            MANIFEST_EXT_ID_OWNER_TRANSFER_BLOB => {
                ensure!(
                    data.len() >= 8 + 2048,
                    "OwnerTransferBlob extension truncated"
                );
                let owner_block = data[8..8 + 2048].to_vec();
                let detached_signature = if data.len() > 8 + 2048 {
                    Some(data[8 + 2048..].to_vec())
                } else {
                    None
                };
                Ok(ManifestExtEntry::OwnerTransferBlob {
                    header,
                    owner_block,
                    detached_signature,
                })
            }
            MANIFEST_EXT_ID_DELEGATION_CERT => Ok(ManifestExtEntry::DelegationChain(
                ManifestExtDelegationChain::from_bytes(data)?,
            )),
            MANIFEST_EXT_ID_DELEGATION_CERT_SPX => Ok(ManifestExtEntry::DelegationChainSpx(
                ManifestExtDelegationChainSpx::from_bytes(data)?,
            )),
            _ => Ok(ManifestExtEntry::Raw {
                header,
                alignment: 4,
                data: data[8..].to_vec(),
            }),
        }
    }

    /// Returns the required alignment of this extension in bytes.
    pub fn alignment(&self) -> u32 {
        match self {
            ManifestExtEntry::OwnerTransferBlob { .. } => 2048,
            ManifestExtEntry::Raw { alignment, .. } => *alignment,
            _ => 4,
        }
    }

    /// Returns the header portion of this extension.
    pub fn header(&self) -> &ManifestExtHeader {
        match self {
            ManifestExtEntry::SpxKey(key) => &key.header,
            ManifestExtEntry::SpxSignature(sig) => &sig.header,
            ManifestExtEntry::Mldsa87Key(key) => &key.header,
            ManifestExtEntry::Mldsa87Signature(sig) => &sig.header,
            ManifestExtEntry::ImageType(image_type) => &image_type.header,
            ManifestExtEntry::SecVerWrite(sv) => &sv.header,
            ManifestExtEntry::Isfb(isfb) => &isfb.header,
            ManifestExtEntry::IsfbErasePolicy(erase) => &erase.header,
            ManifestExtEntry::OwnerTransferBlob { header, .. } => header,
            ManifestExtEntry::DelegationChain(chain) => &chain.header,
            ManifestExtEntry::DelegationChainSpx(chain) => &chain.header,
            ManifestExtEntry::Raw {
                header,
                alignment: _,
                data: _,
            } => header,
        }
    }

    /// Allocates a new byte `Vec<u8>` and writes the binary extension data to it.
    pub fn to_vec(&self) -> Vec<u8> {
        match self {
            ManifestExtEntry::SpxKey(key) => key.as_bytes().to_vec(),
            ManifestExtEntry::SpxSignature(sig) => sig.as_bytes().to_vec(),
            ManifestExtEntry::Mldsa87Key(key) => key.as_bytes().to_vec(),
            ManifestExtEntry::Mldsa87Signature(sig) => sig.as_bytes().to_vec(),
            ManifestExtEntry::ImageType(image_type) => image_type.as_bytes().to_vec(),
            ManifestExtEntry::SecVerWrite(sv) => sv.as_bytes().to_vec(),
            ManifestExtEntry::Isfb(isfb) => isfb.to_vec().unwrap(),
            ManifestExtEntry::IsfbErasePolicy(erase) => erase.as_bytes().to_vec(),
            ManifestExtEntry::OwnerTransferBlob {
                header,
                owner_block,
                detached_signature,
            } => {
                let mut v = header.as_bytes().to_vec();
                v.extend_from_slice(owner_block);
                if let Some(sig) = detached_signature {
                    v.extend_from_slice(sig);
                }
                v
            }
            ManifestExtEntry::DelegationChain(chain) => chain.to_vec().unwrap(),
            ManifestExtEntry::DelegationChainSpx(chain) => chain.to_vec().unwrap(),
            ManifestExtEntry::Raw {
                header,
                alignment: _,
                data,
            } => header.as_bytes().iter().chain(data).copied().collect(),
        }
    }
}

impl TryFrom<&ManifestExtEntry> for ManifestExtEntrySpec {
    type Error = anyhow::Error;

    fn try_from(entry: &ManifestExtEntry) -> Result<Self> {
        Ok(match entry {
            ManifestExtEntry::ImageType(it) => ManifestExtEntrySpec::ImageType {
                image_type: it.image_type,
            },
            ManifestExtEntry::SecVerWrite(sv) => ManifestExtEntrySpec::SecVerWrite {
                secver_write: sv.write == u32::from(HardenedBool::True),
            },
            ManifestExtEntry::Isfb(isfb) => ManifestExtEntrySpec::Isfb {
                strike_mask: HexEncoded(isfb.strike_mask),
                product_expr: isfb
                    .product_expr
                    .iter()
                    .map(|e| ProductExpr {
                        mask: HexEncoded(e.mask),
                        value: HexEncoded(e.value),
                    })
                    .collect(),
            },
            ManifestExtEntry::IsfbErasePolicy(erase) => ManifestExtEntrySpec::IsfbErasePolicy {
                erase_allowed: erase.erase_allowed == u32::from(HardenedBool::True),
            },
            ManifestExtEntry::DelegationChain(chain) => {
                let certs = chain
                    .certs
                    .iter()
                    .map(|c| DelegationCertSpec {
                        cert_type: Some(c.cert_type),
                        version: c.version,
                        issuer_key_id: c.issuer_key_id,
                        delegate_key_alg: c.delegate_key_alg,
                        delegate_public_key: PathOrRaw::Raw(RawEcdsaKeySpec {
                            x: HexBytes(c.delegate_public_key.x.as_bytes().to_vec()),
                            y: HexBytes(c.delegate_public_key.y.as_bytes().to_vec()),
                        }),
                        target_identifier: c.constraints.target_identifier,
                        min_security_version: c.constraints.min_security_version,
                        max_security_version: c.constraints.max_security_version,
                        allowed_slots: c.constraints.allowed_slots,
                        expiration_epoch: [
                            c.constraints.expiration_epoch.timestamp_low,
                            c.constraints.expiration_epoch.timestamp_high,
                        ],
                        usage_constraint: c.constraints.usage_constraint,
                        required_selector_bits: c.constraints.required_selector_bits,
                        device_id: c.constraints.device_id,
                        manuf_state_creator: c.constraints.manuf_state_creator,
                        manuf_state_owner: c.constraints.manuf_state_owner,
                        life_cycle_state: c.constraints.life_cycle_state,
                        key_domain: c.constraints.key_domain,
                        key_diversifier: c.constraints.key_diversifier,
                        issuer_signature: if is_ecdsa_signature_zero(&c.issuer_signature) {
                            None
                        } else {
                            Some(PathOrRaw::Raw(RawEcdsaSigSpec {
                                r: HexBytes(c.issuer_signature.r.as_bytes().to_vec()),
                                s: HexBytes(c.issuer_signature.s.as_bytes().to_vec()),
                            }))
                        },
                    })
                    .collect();
                ManifestExtEntrySpec::DelegationChain {
                    certs,
                    root_ecdsa_key: None,
                    issuer_ecdsa_keys: Vec::new(),
                }
            }
            ManifestExtEntry::DelegationChainSpx(chain) => {
                let entries = chain
                    .entries
                    .iter()
                    .map(|e| DelegationSpxEntrySpec {
                        delegate_spx_key: PathOrRaw::Raw(RawSpxBytesSpec(
                            e.delegate_spx_key.as_bytes().to_vec(),
                        )),
                        signature: if is_spx_signature_zero(&e.signature) {
                            None
                        } else {
                            Some(PathOrRaw::Raw(RawSpxBytesSpec(
                                e.signature.as_bytes().to_vec(),
                            )))
                        },
                    })
                    .collect();
                ManifestExtEntrySpec::DelegationChainSpx {
                    entries,
                    root_spx_key: None,
                    issuer_spx_keys: Vec::new(),
                }
            }
            ManifestExtEntry::SpxKey(key) => ManifestExtEntrySpec::Raw {
                name: HexEncoded(key.header.name),
                identifier: HexEncoded(key.header.identifier),
                signed: true,
                alignment: None,
                value: Some(key.key.as_bytes().iter().copied().map(HexEncoded).collect()),
                file: None,
            },
            ManifestExtEntry::SpxSignature(sig) => ManifestExtEntrySpec::Raw {
                name: HexEncoded(sig.header.name),
                identifier: HexEncoded(sig.header.identifier),
                signed: false,
                alignment: None,
                value: Some(
                    sig.signature
                        .as_bytes()
                        .iter()
                        .copied()
                        .map(HexEncoded)
                        .collect(),
                ),
                file: None,
            },
            ManifestExtEntry::Mldsa87Key(key) => ManifestExtEntrySpec::Raw {
                name: HexEncoded(key.header.name),
                identifier: HexEncoded(key.header.identifier),
                signed: true,
                alignment: None,
                value: Some(key.key.as_bytes().iter().copied().map(HexEncoded).collect()),
                file: None,
            },
            ManifestExtEntry::Mldsa87Signature(sig) => ManifestExtEntrySpec::Raw {
                name: HexEncoded(sig.header.name),
                identifier: HexEncoded(sig.header.identifier),
                signed: false,
                alignment: None,
                value: Some(
                    sig.signature
                        .as_bytes()
                        .iter()
                        .copied()
                        .map(HexEncoded)
                        .collect(),
                ),
                file: None,
            },
            ManifestExtEntry::OwnerTransferBlob {
                header,
                owner_block,
                detached_signature,
            } => {
                let mut data = owner_block.clone();
                if let Some(sig) = detached_signature {
                    data.extend_from_slice(sig);
                }
                ManifestExtEntrySpec::Raw {
                    name: HexEncoded(header.name),
                    identifier: HexEncoded(header.identifier),
                    signed: false,
                    alignment: Some(HexEncoded(2048)),
                    value: Some(data.into_iter().map(HexEncoded).collect()),
                    file: None,
                }
            }
            ManifestExtEntry::Raw {
                header,
                alignment,
                data,
            } => ManifestExtEntrySpec::Raw {
                name: HexEncoded(header.name),
                identifier: HexEncoded(header.identifier),
                signed: true,
                alignment: if *alignment == 4 {
                    None
                } else {
                    Some(HexEncoded(*alignment))
                },
                value: Some(data.iter().copied().map(HexEncoded).collect()),
                file: None,
            },
        })
    }
}

fn load_ecdsa_public_key_spec(spec: &PathOrRaw<RawEcdsaKeySpec>) -> Result<EcdsaRawPublicKey> {
    match spec {
        PathOrRaw::Path(path) => {
            let pub_key = EcdsaPublicKey::load(path)
                .or_else(|_| EcdsaPrivateKey::load(path).map(|priv_k| priv_k.public_key()))
                .with_context(|| format!("Failed to load ECDSA public/private key {:?}", path))?;
            Ok(EcdsaRawPublicKey::try_from(&pub_key)?)
        }
        PathOrRaw::Raw(raw) => EcdsaRawPublicKey::try_from(raw),
    }
}

fn load_ecdsa_signature_spec(spec: &PathOrRaw<RawEcdsaSigSpec>) -> Result<EcdsaRawSignature> {
    match spec {
        PathOrRaw::Path(path) => EcdsaRawSignature::read_from_file(path),
        PathOrRaw::Raw(raw) => EcdsaRawSignature::try_from(raw),
    }
}

/// Constructs the canonical Option 2 detached preimage signed by both ECDSA P-256 and
/// Hybrid SPHINCS+ for a delegation certificate:
///
/// ```text
/// "OT-DLGC-v1\0\0" (12 B)
///   || [SHA-256(parent_cert_bytes_252[0..252]) (32 B, FIPS 180-4 big-endian), Tier 2 only]
///   || cert_bytes_252[0..188] (188 B)
///   || [delegate_spx_key[0..32] (32 B), Hybrid SPX only]
/// ```
pub fn delegation_cert_preimage(
    cert_bytes_252: &[u8],
    parent_cert_bytes_252: Option<&[u8]>,
    delegate_spx_key: Option<&[u8; 32]>,
) -> Vec<u8> {
    assert_eq!(
        cert_bytes_252.len(),
        std::mem::size_of::<ManifestExtDelegationCert>(),
        "cert_bytes_252 must be exactly 252 bytes"
    );
    let mut preimage = Vec::with_capacity(
        DELEGATION_PREIMAGE_DOMAIN_PREFIX.len()
            + if parent_cert_bytes_252.is_some() {
                32
            } else {
                0
            }
            + 188
            + if delegate_spx_key.is_some() { 32 } else { 0 },
    );
    preimage.extend_from_slice(DELEGATION_PREIMAGE_DOMAIN_PREFIX);
    if let Some(parent) = parent_cert_bytes_252 {
        assert_eq!(
            parent.len(),
            std::mem::size_of::<ManifestExtDelegationCert>(),
            "parent_cert_bytes_252 must be exactly 252 bytes"
        );
        // Standard FIPS 180-4 big-endian SHA-256 over all 252 bytes of certs[0]
        // (including certs[0].issuer_signature).
        let parent_hash = Sha256Digest::hash(parent);
        preimage.extend_from_slice(parent_hash.as_ref());
    }
    preimage.extend_from_slice(&cert_bytes_252[0..188]);
    if let Some(spx_key) = delegate_spx_key {
        preimage.extend_from_slice(spx_key);
    }
    preimage
}

/// Returns `Ok(None)` for ECDSA-only (`P256`), `Ok(Some(SpxDomain::Pure))` for `H+Pu`,
/// `Ok(Some(SpxDomain::PreHashedSha256))` for `H+S2`, or an error for unsupported algorithms.
pub fn delegation_cert_alg_spx_domain(alg: u32) -> Result<Option<SpxDomain>> {
    match OwnershipKeyAlg(alg) {
        OwnershipKeyAlg::EcdsaP256 => Ok(None),
        OwnershipKeyAlg::HybridSpxPure => Ok(Some(SpxDomain::Pure)),
        OwnershipKeyAlg::HybridSpxPrehash => Ok(Some(SpxDomain::PreHashedSha256)),
        _ => bail!("Unsupported delegation delegate_key_alg: 0x{alg:08x}"),
    }
}

/// Returns true iff all 64 bytes of `sig` are zero.
pub fn is_ecdsa_signature_zero(sig: &SigverifyEcdsaP256Signature) -> bool {
    sig.r.iter().all(|&w| w == 0) && sig.s.iter().all(|&w| w == 0)
}

/// Returns true iff all 7,856 bytes of `sig` are zero.
pub fn is_spx_signature_zero(sig: &SigverifySpxSignature) -> bool {
    sig.data.iter().all(|&w| w == 0)
}

/// Enforces Base RFC Section 4.3.3 cross-protocol domain separation on `manifest.usage_constraints.selector_bits`.
pub fn validate_manifest_selector_bits(selector_bits: u32) -> Result<()> {
    ensure!(
        (selector_bits & !DELEGATION_USAGE_CONSTRAINT_HARDWARE_MASK) == 0,
        "Manifest usage_constraints.selector_bits (0x{selector_bits:08x}) has reserved bits 11..31 set"
    );
    Ok(())
}

fn delegation_domain_rank(domain: u32) -> Result<u8> {
    match ApplicationKeyDomain(domain) {
        ApplicationKeyDomain::Test => Ok(1),
        ApplicationKeyDomain::Dev => Ok(2),
        ApplicationKeyDomain::Prod => Ok(3),
        _ => bail!("Invalid delegation key_domain: 0x{domain:08x}"),
    }
}

/// Validates structural and policy invariants of a single Option 2 delegation certificate.
pub fn validate_delegation_cert(cert: &ManifestExtDelegationCert) -> Result<()> {
    ensure!(
        cert.version == DELEGATION_CERT_VERSION_1,
        "Unsupported delegation cert version: {} (expected {})",
        cert.version,
        DELEGATION_CERT_VERSION_1
    );
    ensure!(
        cert.cert_type == DELEGATION_CERT_TYPE_INTERMEDIATE
            || cert.cert_type == DELEGATION_CERT_TYPE_LEAF,
        "Invalid delegation cert_type: 0x{:08x}",
        cert.cert_type
    );
    let _ = delegation_cert_alg_spx_domain(cert.delegate_key_alg)?;
    let c = &cert.constraints;
    ensure!(
        c.target_identifier == CHIP_BL0_IDENTIFIER
            || c.target_identifier == CHIP_ROM_EXT_IDENTIFIER,
        "Delegation cert target_identifier (0x{:08x}) must be CHIP_BL0_IDENTIFIER ('OTB0') or CHIP_ROM_EXT_IDENTIFIER ('OTRE')",
        c.target_identifier
    );
    ensure!(
        c.max_security_version <= DELEGATION_MAX_SECURITY_VERSION_CAP,
        "Delegation cert max_security_version (0x{:08x}) exceeds revocability cap 0x{:08x}",
        c.max_security_version,
        DELEGATION_MAX_SECURITY_VERSION_CAP
    );
    ensure!(
        c.min_security_version <= c.max_security_version,
        "Delegation cert min_security_version ({}) > max_security_version ({})",
        c.min_security_version,
        c.max_security_version
    );
    ensure!(
        (c.usage_constraint & DELEGATION_USAGE_CONSTRAINT_RESERVED_MASK) == 0,
        "Delegation cert usage_constraint (0x{:08x}) has reserved bits 15..31 set",
        c.usage_constraint
    );
    ensure!(
        (c.required_selector_bits & DELEGATION_REQUIRED_SELECTOR_BITS_RESERVED_MASK) == 0,
        "Delegation cert required_selector_bits (0x{:08x}) has reserved bits 12..31 set",
        c.required_selector_bits
    );
    ensure!(
        (c.allowed_slots & !DELEGATION_ALLOWED_SLOTS_MASK) == 0,
        "Delegation cert allowed_slots (0x{:08x}) has reserved bits set",
        c.allowed_slots
    );
    ensure!(
        (c.life_cycle_state & !DELEGATION_LC_STATE_MASK) == 0,
        "Delegation cert life_cycle_state (0x{:08x}) has reserved bits 5..31 set",
        c.life_cycle_state
    );
    if (c.usage_constraint & (1u32 << 10)) != 0 {
        ensure!(
            c.life_cycle_state != 0,
            "Delegation cert life_cycle_state must be non-zero when usage_constraint Bit 10 is set"
        );
    }
    if c.target_identifier == CHIP_ROM_EXT_IDENTIFIER {
        // Mask ROM Companion RFC Section 3 & Section 4.2: Mask ROM has no owner_block wildcard domain and
        // rejects Hybrid SPX delegation fail-closed.
        ensure!(
            c.key_domain != 0,
            "Mask ROM delegation cert ('OTRE') requires explicit non-zero key_domain (Prod/Dev/Test)"
        );
        ensure!(
            OwnershipKeyAlg(cert.delegate_key_alg) == OwnershipKeyAlg::EcdsaP256,
            "Mask ROM delegation cert ('OTRE') only supports EcdsaP256 (got 0x{:08x})",
            cert.delegate_key_alg
        );
    }
    if c.key_domain == 0 {
        ensure!(
            c.key_diversifier == [0u32; 7],
            "Delegation cert key_diversifier must be all zeros when key_domain == 0"
        );
    } else {
        let _ = delegation_domain_rank(c.key_domain)?;
    }
    Ok(())
}

/// Validates RFC Section 4.3.4 monotonic policy containment for Tier-2 delegation (`parent -> child`).
pub fn validate_delegation_containment(
    parent: &ManifestExtDelegationCert,
    child: &ManifestExtDelegationCert,
) -> Result<()> {
    ensure!(
        child.delegate_key_alg == parent.delegate_key_alg,
        "Tier-2 delegate_key_alg (0x{:08x}) must match parent (0x{:08x})",
        child.delegate_key_alg,
        parent.delegate_key_alg
    );
    let p = &parent.constraints;
    let c = &child.constraints;
    ensure!(
        c.target_identifier == p.target_identifier,
        "Tier-2 target_identifier (0x{:08x}) must match parent (0x{:08x})",
        c.target_identifier,
        p.target_identifier
    );
    ensure!(
        c.min_security_version >= p.min_security_version,
        "Tier-2 min_security_version ({}) < parent ({})",
        c.min_security_version,
        p.min_security_version
    );
    ensure!(
        c.max_security_version <= p.max_security_version,
        "Tier-2 max_security_version ({}) > parent ({})",
        c.max_security_version,
        p.max_security_version
    );
    let eff_slots_p = if p.allowed_slots == 0 {
        DELEGATION_ALLOWED_SLOTS_MASK
    } else {
        p.allowed_slots
    };
    let eff_slots_c = if c.allowed_slots == 0 {
        DELEGATION_ALLOWED_SLOTS_MASK
    } else {
        c.allowed_slots
    };
    ensure!(
        (eff_slots_c & !eff_slots_p) == 0,
        "Tier-2 allowed_slots (0x{:x}) widens parent (0x{:x})",
        c.allowed_slots,
        p.allowed_slots
    );
    // Expiration epoch narrowing (parent != 0 => child != 0 && child <= parent).
    let p_exp = ((p.expiration_epoch.timestamp_high as u64) << 32)
        | (p.expiration_epoch.timestamp_low as u64);
    if p_exp != 0 {
        let c_exp = ((c.expiration_epoch.timestamp_high as u64) << 32)
            | (c.expiration_epoch.timestamp_low as u64);
        ensure!(
            c_exp != 0 && c_exp <= p_exp,
            "Tier-2 expiration_epoch (0x{c_exp:016x}) must be non-zero and <= parent (0x{p_exp:016x})"
        );
    }
    let sel_p = p.usage_constraint & DELEGATION_USAGE_CONSTRAINT_HARDWARE_MASK;
    let sel_c = c.usage_constraint & DELEGATION_USAGE_CONSTRAINT_HARDWARE_MASK;
    ensure!(
        (sel_p & !sel_c) == 0,
        "Tier-2 dropped hardware selector bits fixed by parent (parent=0x{sel_p:03x}, child=0x{sel_c:03x})"
    );
    ensure!(
        (p.required_selector_bits & !c.required_selector_bits) == 0,
        "Tier-2 dropped required_selector_bits from parent (parent=0x{:03x}, child=0x{:03x})",
        p.required_selector_bits,
        c.required_selector_bits
    );
    for i in 0..8 {
        if (sel_p & (1u32 << i)) != 0 {
            ensure!(
                c.device_id[i] == p.device_id[i],
                "Tier-2 device_id[{i}] mismatch against parent-fixed value"
            );
        }
    }
    if (sel_p & (1u32 << 8)) != 0 {
        ensure!(
            c.manuf_state_creator == p.manuf_state_creator,
            "Tier-2 manuf_state_creator mismatch against parent"
        );
    }
    if (sel_p & (1u32 << 9)) != 0 {
        ensure!(
            c.manuf_state_owner == p.manuf_state_owner,
            "Tier-2 manuf_state_owner mismatch against parent"
        );
    }
    if (sel_p & (1u32 << 10)) != 0 {
        ensure!(
            c.life_cycle_state != 0 && (c.life_cycle_state & !p.life_cycle_state) == 0,
            "Tier-2 life_cycle_state (0x{:02x}) widens parent (0x{:02x})",
            c.life_cycle_state,
            p.life_cycle_state
        );
    }
    let cap_p = (p.usage_constraint & DELEGATION_USAGE_CONSTRAINT_CAPABILITY_MASK) >> 11;
    let cap_c = (c.usage_constraint & DELEGATION_USAGE_CONSTRAINT_CAPABILITY_MASK) >> 11;
    ensure!(
        (cap_c & !cap_p) == 0,
        "Tier-2 escalated capability bits 11..14 (parent=0x{cap_p:x}, child=0x{cap_c:x})"
    );
    if p.key_domain != 0 && c.key_domain != 0 {
        ensure!(
            delegation_domain_rank(c.key_domain)? <= delegation_domain_rank(p.key_domain)?,
            "Tier-2 escalated key_domain (parent=0x{:08x}, child=0x{:08x})",
            p.key_domain,
            c.key_domain
        );
    }
    // Under lock_key_diversifier (Bit 11), only enforce equality when parent explicitly specifies
    // key_domain != 0 (when p.key_domain == 0, on-chip inherits owner_block's root_raw_diversifier).
    if (p.required_selector_bits & DELEGATION_REQUIRED_SELECTOR_BITS_LOCK_DIVERSIFIER) != 0
        && p.key_domain != 0
    {
        let eff_div_c = if c.key_domain == 0 {
            p.key_diversifier
        } else {
            c.key_diversifier
        };
        ensure!(
            eff_div_c == p.key_diversifier,
            "Tier-2 altered key_diversifier while parent lock_key_diversifier (Bit 11) is set"
        );
    }
    Ok(())
}

/// Validates a packed `DLGC` chain's depth, role ordering, per-cert constraints, containment,
/// and (when `require_signed == true`) non-zero `issuer_signature` on every certificate.
pub fn validate_delegation_chain(
    chain: &ManifestExtDelegationChain,
    require_signed: bool,
) -> Result<()> {
    let count = chain.cert_count as usize;
    ensure!(
        (1..=DELEGATION_MAX_DEPTH).contains(&count),
        "Invalid delegation chain depth: {} (must be 1..={})",
        count,
        DELEGATION_MAX_DEPTH
    );
    ensure!(
        chain.certs.len() == count,
        "DLGC cert_count ({}) != certs.len() ({})",
        count,
        chain.certs.len()
    );
    for (idx, cert) in chain.certs.iter().enumerate() {
        validate_delegation_cert(cert)
            .with_context(|| format!("Invalid delegation certificate at tier {idx}"))?;
        let expected_role = if idx + 1 == count {
            DELEGATION_CERT_TYPE_LEAF
        } else {
            DELEGATION_CERT_TYPE_INTERMEDIATE
        };
        ensure!(
            cert.cert_type == expected_role,
            "Delegation cert[{idx}] has cert_type 0x{:08x} (expected 0x{:08x})",
            cert.cert_type,
            expected_role
        );
        if require_signed {
            ensure!(
                !is_ecdsa_signature_zero(&cert.issuer_signature),
                "Delegation cert[{idx}] is unsigned (all-zero issuer_signature)"
            );
        }
    }
    if count == 2 {
        validate_delegation_containment(&chain.certs[0], &chain.certs[1])?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::util::hexdump::hexdump_string;
    use crate::util::num_de::HexEncoded;
    use crate::util::testdata;

    #[test]
    fn test_manifest_ext_from_hjson() {
        let spec = ManifestExtSpec::read_from_file(&testdata("image/manifest_ext.hjson")).unwrap();
        assert_eq!(spec.source_path(), Some(testdata("image").as_path()));
        assert_eq!(spec.extension_params.len(), 9);
        assert_eq!(
            spec.extension_params[0],
            ManifestExtEntrySpec::SpxKey {
                spx_key: "test_spx.pem".into()
            }
        );
        assert!(spec.extension_params[0].is_signed());
        assert_eq!(
            spec.extension_params[1],
            ManifestExtEntrySpec::SecVerWrite { secver_write: true }
        );
        assert!(spec.extension_params[1].is_signed());
        assert_eq!(
            spec.extension_params[2],
            ManifestExtEntrySpec::Isfb {
                strike_mask: HexEncoded(0x0fedcba987654321fedcba9876543210),
                product_expr: vec![
                    ProductExpr {
                        mask: HexEncoded(0xffffffff),
                        value: HexEncoded(0xa5a5a5a5),
                    },
                    ProductExpr {
                        mask: HexEncoded(0xf0f0f0f0),
                        value: HexEncoded(0xa0a0a0a0),
                    },
                ]
            }
        );
        assert!(spec.extension_params[2].is_signed());
        assert_eq!(
            spec.extension_params[3],
            ManifestExtEntrySpec::IsfbErasePolicy {
                erase_allowed: false
            }
        );
        assert!(spec.extension_params[3].is_signed());
        assert_eq!(
            spec.extension_params[4],
            ManifestExtEntrySpec::Raw {
                name: HexEncoded(0xbeef),
                identifier: HexEncoded(0xabcd),
                signed: true,
                alignment: None,
                value: Some([0x01, 0x23, 0x45, 0x67].map(HexEncoded).to_vec()),
                file: None,
            }
        );
        assert!(spec.extension_params[4].is_signed());
        assert_eq!(
            spec.extension_params[5],
            ManifestExtEntrySpec::SpxSignature {
                spx_signature: "test_signature.bin".into()
            }
        );
        assert!(!spec.extension_params[5].is_signed());
        assert_eq!(
            spec.extension_params[6],
            ManifestExtEntrySpec::OwnerTransferBlob {
                owner_block: "owner_block.bin".into(),
                detached_signature: Some("signature.bin".into()),
            }
        );
        assert!(!spec.extension_params[6].is_signed());
        assert_eq!(
            spec.extension_params[7],
            ManifestExtEntrySpec::Mldsa87Key {
                mldsa87_key: "test_mldsa87.pem".into()
            }
        );
        assert!(spec.extension_params[7].is_signed());
        assert_eq!(
            spec.extension_params[8],
            ManifestExtEntrySpec::Mldsa87Signature {
                mldsa87_signature: "test_mldsa87_signature.bin".into()
            }
        );
        assert!(!spec.extension_params[8].is_signed());
    }

    const MAN_EXT_ISFB_CONF: &str = "\
00000000: 49 53 46 42 49 53 46 42 10 32 54 76 98 ba dc fe  ISFBISFB.2Tv....
00000010: 21 43 65 87 a9 cb ed 0f 02 00 00 00 4f 30 50 10  !Ce.........O0P.
00000020: 05 00 00 01 f0 f0 f0 f0 a0 a0 a0 a0              ............
";
    #[test]
    fn test_man_ext_isfb_write() -> Result<()> {
        let isfb = ManifestExtEntry::new_isfb_entry(
            0x0fedcba987654321fedcba9876543210,
            vec![
                ProductExpr {
                    mask: HexEncoded(0x1050304f),
                    value: HexEncoded(0x01000005),
                },
                ProductExpr {
                    mask: HexEncoded(0xf0f0f0f0),
                    value: HexEncoded(0xa0a0a0a0),
                },
            ],
        )?;

        let bin = isfb.to_vec();
        eprintln!("{}", hexdump_string(&bin)?);
        assert_eq!(hexdump_string(&bin)?, MAN_EXT_ISFB_CONF);
        Ok(())
    }

    const MAN_EXT_ISFB_ERASE_POLICY: &str = "\
00000000: 49 53 46 45 49 53 46 45 d4 01 00 00              ISFEISFE....
";

    #[test]
    fn test_man_ext_isfb_erase_policy_write() -> Result<()> {
        let isfb = ManifestExtEntry::new_isfb_erase_policy_entry(HardenedBool::False.into())?;

        let bin = isfb.to_vec();
        eprintln!("{}", hexdump_string(&bin)?);
        assert_eq!(hexdump_string(&bin)?, MAN_EXT_ISFB_ERASE_POLICY);
        Ok(())
    }

    fn make_kat_certs() -> (
        ManifestExtDelegationCert,
        ManifestExtDelegationCert,
        [u8; 32],
    ) {
        let mut c0 = ManifestExtDelegationCert {
            cert_type: DELEGATION_CERT_TYPE_INTERMEDIATE,
            version: DELEGATION_CERT_VERSION_1,
            issuer_key_id: 0x1122_3344,
            delegate_key_alg: u32::from(OwnershipKeyAlg::EcdsaP256),
            constraints: DelegationConstraints {
                target_identifier: CHIP_BL0_IDENTIFIER,
                min_security_version: 1,
                max_security_version: 10,
                allowed_slots: 3,
                usage_constraint: 0x7800,
                ..Default::default()
            },
            ..Default::default()
        };
        c0.delegate_public_key.x[0] = 0x0102_0304;
        c0.delegate_public_key.y[0] = 0x0506_0708;
        c0.issuer_signature.r[0] = 0xaabb_ccdd;
        c0.issuer_signature.s[0] = 0x1122_3344;

        let mut c1 = ManifestExtDelegationCert {
            cert_type: DELEGATION_CERT_TYPE_LEAF,
            version: DELEGATION_CERT_VERSION_1,
            issuer_key_id: 0x0102_0304,
            delegate_key_alg: u32::from(OwnershipKeyAlg::EcdsaP256),
            constraints: DelegationConstraints {
                target_identifier: CHIP_BL0_IDENTIFIER,
                min_security_version: 2,
                max_security_version: 5,
                allowed_slots: 1,
                usage_constraint: 0x7000,
                ..Default::default()
            },
            ..Default::default()
        };
        c1.delegate_public_key.x[0] = 0x5566_7788;
        c1.delegate_public_key.y[0] = 0x99aa_bbcc;

        let spx: [u8; 32] = std::array::from_fn(|i| i as u8);
        (c0, c1, spx)
    }

    #[test]
    fn test_delegation_canonical_preimage_kat() {
        let (c0, c1, spx) = make_kat_certs();
        assert_eq!(
            Sha256Digest::hash(c0.as_bytes()).to_string(),
            "ca09dbe6ac7dc660abcb18838f819ef796cb1dd68860d1e4707a730c32c73e70"
        );

        let p_t1_ec = delegation_cert_preimage(c0.as_bytes(), None, None);
        assert_eq!(p_t1_ec.len(), 200);
        assert_eq!(&p_t1_ec[0..12], b"OT-DLGC-v1\0\0");
        assert_eq!(
            Sha256Digest::hash(&p_t1_ec).to_string(),
            "d625ea8d8b8d8b6a9b6ebd4425866486f5d7cf3dfb93576deafbd9a14c3f6ff6"
        );

        let p_t2_ec = delegation_cert_preimage(c1.as_bytes(), Some(c0.as_bytes()), None);
        assert_eq!(p_t2_ec.len(), 232);
        assert_eq!(
            Sha256Digest::hash(&p_t2_ec).to_string(),
            "7e60080ea3ffca0a4bbfb8d0fefa8fa2a8237a994969585304e6f6f326de7cc3"
        );

        let p_t1_hy = delegation_cert_preimage(c0.as_bytes(), None, Some(&spx));
        assert_eq!(p_t1_hy.len(), 232);
        assert_eq!(
            Sha256Digest::hash(&p_t1_hy).to_string(),
            "e2502895c42d18adf5ba98651f409c3ecaa3c8184b990e13d904b63b4246643b"
        );

        let p_t2_hy = delegation_cert_preimage(c1.as_bytes(), Some(c0.as_bytes()), Some(&spx));
        assert_eq!(p_t2_hy.len(), 264);
        assert_eq!(
            Sha256Digest::hash(&p_t2_hy).to_string(),
            "54379e80719f2bb7db2c23d3c65deb3f39baf9a2162e9e6f717f135e92eec1b9"
        );

        // Tampering 1 bit in certs[0].issuer_signature MUST change Tier-2 digest.
        let mut c0_tampered = c0;
        c0_tampered.issuer_signature.r[0] ^= 1;
        let p_t2_tampered =
            delegation_cert_preimage(c1.as_bytes(), Some(c0_tampered.as_bytes()), None);
        assert_ne!(
            Sha256Digest::hash(&p_t2_tampered),
            Sha256Digest::hash(&p_t2_ec)
        );

        // Tampering 1 bit in delegate_spx_key MUST change Hybrid digest.
        let mut spx_tampered = spx;
        spx_tampered[0] ^= 1;
        let p_t1_hy_tampered = delegation_cert_preimage(c0.as_bytes(), None, Some(&spx_tampered));
        assert_ne!(
            Sha256Digest::hash(&p_t1_hy_tampered),
            Sha256Digest::hash(&p_t1_hy)
        );
    }

    #[test]
    fn test_delegation_c2_k1_cross_language_kat() {
        // Exact C `C2-K1` KAT structs from `sw/device/silicon_creator/lib/delegation_unittest.cc`
        // proving bit-for-bit C-vs-Rust wire format & canonical preimage parity.
        let cert0 = ManifestExtDelegationCert {
            cert_type: 0xdca2_659d,
            version: 1,
            issuer_key_id: 0x1122_3344,
            delegate_key_alg: 0x7550_2b48,
            delegate_public_key: SigverifyEcdsaP256PublicKey {
                x: std::array::from_fn(|i| 0x1000_0000 + i as u32),
                y: std::array::from_fn(|i| 0x2000_0000 + i as u32),
            },
            constraints: DelegationConstraints {
                target_identifier: 0x3042_544f,
                min_security_version: 1,
                max_security_version: 10,
                allowed_slots: 0x3,
                expiration_epoch: ManifestTimestamp {
                    timestamp_low: 0x5566_7788,
                    timestamp_high: 0x0000_0001,
                },
                usage_constraint: 0x7800,
                required_selector_bits: 0x00ff,
                device_id: std::array::from_fn(|i| 0xa000_0000 + i as u32),
                manuf_state_creator: 0x5045_5253,
                manuf_state_owner: 0x4f57_4e52,
                life_cycle_state: 0x04,
                key_domain: 0x646f_7270,
                key_diversifier: std::array::from_fn(|i| 0x3000_0000 + i as u32),
            },
            issuer_signature: SigverifyEcdsaP256Signature {
                r: std::array::from_fn(|i| 0x4000_0000 + i as u32),
                s: std::array::from_fn(|i| 0x5000_0000 + i as u32),
            },
        };

        let cert1 = ManifestExtDelegationCert {
            cert_type: 0x0e1e_b892,
            version: 1,
            issuer_key_id: 0x1000_0000,
            delegate_key_alg: 0x7550_2b48,
            delegate_public_key: SigverifyEcdsaP256PublicKey {
                x: std::array::from_fn(|i| 0x6000_0000 + i as u32),
                y: std::array::from_fn(|i| 0x7000_0000 + i as u32),
            },
            constraints: DelegationConstraints {
                target_identifier: 0x3042_544f,
                min_security_version: 2,
                max_security_version: 5,
                allowed_slots: 0x1,
                expiration_epoch: ManifestTimestamp {
                    timestamp_low: 0x5566_7788,
                    timestamp_high: 0x0000_0001,
                },
                usage_constraint: 0x7800,
                required_selector_bits: 0x00ff,
                device_id: std::array::from_fn(|i| 0xa000_0000 + i as u32),
                manuf_state_creator: 0x5045_5253,
                manuf_state_owner: 0x4f57_4e52,
                life_cycle_state: 0x04,
                key_domain: 0x5f76_6564,
                key_diversifier: std::array::from_fn(|i| 0x8000_0000 + i as u32),
            },
            issuer_signature: SigverifyEcdsaP256Signature {
                r: std::array::from_fn(|i| 0x9000_0000 + i as u32),
                s: std::array::from_fn(|i| 0xb000_0000 + i as u32),
            },
        };

        let spx_key_struct = SigverifySpxKey {
            data: std::array::from_fn(|i| 0xc000_0000 + i as u32),
        };
        let mut delegate_spx_key = [0u8; 32];
        delegate_spx_key.copy_from_slice(spx_key_struct.as_bytes());

        // 1. SHA256(cert0[0..252])
        assert_eq!(
            Sha256Digest::hash(cert0.as_bytes()).to_string(),
            "edd0ce909b52aa1d2cab2bde039d9078040b8ac0d6d99ee302ef0ce8359a41e4"
        );
        // 2. Tier-1 ECDSA (200 B)
        let p_t1_ecdsa = delegation_cert_preimage(cert0.as_bytes(), None, None);
        assert_eq!(p_t1_ecdsa.len(), 200);
        assert_eq!(
            Sha256Digest::hash(&p_t1_ecdsa).to_string(),
            "e94959660d4d119b1df7079e00fb2e314a243c3184dca9fbe1511e7a33479c30"
        );
        // 3. Tier-2 ECDSA (232 B)
        let p_t2_ecdsa = delegation_cert_preimage(cert1.as_bytes(), Some(cert0.as_bytes()), None);
        assert_eq!(p_t2_ecdsa.len(), 232);
        assert_eq!(
            Sha256Digest::hash(&p_t2_ecdsa).to_string(),
            "1fcbfe0a0e914d011e073c0d7c7c1d0b8749bb9c0da6c94ad9c0e50f3064a88c"
        );
        // 4. Tier-1 Hybrid SPX (232 B)
        let p_t1_hybrid = delegation_cert_preimage(cert0.as_bytes(), None, Some(&delegate_spx_key));
        assert_eq!(p_t1_hybrid.len(), 232);
        assert_eq!(
            Sha256Digest::hash(&p_t1_hybrid).to_string(),
            "ff8a43b125ffb8836fe1a202e30266cf27d8350f7834aa6f1de7541e21cb1967"
        );
        // 5. Tier-2 Hybrid SPX (264 B)
        let p_t2_hybrid = delegation_cert_preimage(
            cert1.as_bytes(),
            Some(cert0.as_bytes()),
            Some(&delegate_spx_key),
        );
        assert_eq!(p_t2_hybrid.len(), 264);
        assert_eq!(
            Sha256Digest::hash(&p_t2_hybrid).to_string(),
            "447424c5b51e8c40408fbfb61e3c7318824a1a62bea98296950165066abebfb9"
        );
    }

    #[test]
    fn test_delegation_reject_unsigned_and_invalid_configs() {
        let (mut c0, mut c1, _) = make_kat_certs();
        c0.cert_type = DELEGATION_CERT_TYPE_LEAF;

        // Valid signed single cert passes both require_signed=false and true.
        let valid_chain = ManifestExtDelegationChain {
            header: ManifestExtHeader {
                identifier: MANIFEST_EXT_ID_DELEGATION_CERT,
                name: MANIFEST_EXT_NAME_DELEGATION_CERT,
            },
            cert_count: 1,
            certs: vec![c0],
        };
        assert!(validate_delegation_chain(&valid_chain, true).is_ok());

        // Missing / all-zero issuer_signature rejected when require_signed=true (zero empty-sig bypass).
        let mut unsigned_cert = c0;
        unsigned_cert.issuer_signature = SigverifyEcdsaP256Signature::default();
        let unsigned_chain = ManifestExtDelegationChain {
            header: valid_chain.header,
            cert_count: 1,
            certs: vec![unsigned_cert],
        };
        assert!(validate_delegation_chain(&unsigned_chain, true).is_err());

        // cert_count == 0 and cert_count > 2 rejected.
        assert!(ManifestExtEntry::new_delegation_chain_entry(vec![]).is_err());
        assert!(ManifestExtEntry::new_delegation_chain_entry(vec![c0, c0, c0]).is_err());

        // max_security_version >= 0xFFFFFFFE rejected unconditionally.
        let mut bad_max = c0;
        bad_max.constraints.max_security_version = 0xFFFF_FFFE;
        assert!(validate_delegation_cert(&bad_max).is_err());
        bad_max.constraints.max_security_version = 0xFFFF_FFFF;
        assert!(validate_delegation_cert(&bad_max).is_err());

        // Non-zero reserved bits in usage_constraint[15..31] rejected.
        let mut bad_usage = c0;
        bad_usage.constraints.usage_constraint = 0x8000;
        assert!(validate_delegation_cert(&bad_usage).is_err());

        // Non-zero reserved bits in required_selector_bits[12..31] rejected.
        let mut bad_req = c0;
        bad_req.constraints.required_selector_bits = 0x1000;
        assert!(validate_delegation_cert(&bad_req).is_err());

        // Wildcard target_identifier == 0 and arbitrary non-OTB0/OTRE identifiers rejected (C3-H1).
        let mut bad_target = c0;
        bad_target.constraints.target_identifier = 0;
        assert!(validate_delegation_cert(&bad_target).is_err());
        bad_target.constraints.target_identifier = 0x1234_5678;
        assert!(validate_delegation_cert(&bad_target).is_err());

        // Bit 10 (life_cycle_state selector) set with life_cycle_state == 0 rejected (C3-H1).
        let mut bad_lc = c0;
        bad_lc.constraints.usage_constraint |= 1 << 10;
        bad_lc.constraints.life_cycle_state = 0;
        assert!(validate_delegation_cert(&bad_lc).is_err());
        bad_lc.constraints.life_cycle_state = 0x04; // PROD bit set -> valid
        assert!(validate_delegation_cert(&bad_lc).is_ok());

        // Mask ROM ('OTRE') rejects key_domain == 0 and Hybrid SPX (C3-H1).
        let mut otre_cert = c0;
        otre_cert.constraints.target_identifier = CHIP_ROM_EXT_IDENTIFIER;
        otre_cert.constraints.key_domain = 0;
        assert!(validate_delegation_cert(&otre_cert).is_err());
        otre_cert.constraints.key_domain = u32::from(ApplicationKeyDomain::Prod);
        assert!(validate_delegation_cert(&otre_cert).is_ok());
        otre_cert.delegate_key_alg = u32::from(OwnershipKeyAlg::HybridSpxPure);
        assert!(validate_delegation_cert(&otre_cert).is_err());
        otre_cert.delegate_key_alg = u32::from(OwnershipKeyAlg::HybridSpxPrehash);
        assert!(validate_delegation_cert(&otre_cert).is_err());

        // Unsupported version != 1 rejected.
        let mut bad_ver = c0;
        bad_ver.version = 2;
        assert!(validate_delegation_cert(&bad_ver).is_err());

        // Manifest selector_bits[11..31] != 0 rejected.
        assert!(validate_manifest_selector_bits(0x7FF).is_ok());
        assert!(validate_manifest_selector_bits(0x800).is_err());
        assert!(validate_manifest_selector_bits(0x8000_0000).is_err());

        // Tier-2 containment checks: escalating Bit 13 or domain Dev->Prod rejected.
        let mut parent = c0;
        parent.cert_type = DELEGATION_CERT_TYPE_INTERMEDIATE;
        parent.constraints.usage_constraint = 0x5800; // Bit 13 == 0
        parent.constraints.key_domain = u32::from(ApplicationKeyDomain::Dev);
        c1.constraints.usage_constraint = 0x7800; // tries to set Bit 13 == 1
        assert!(validate_delegation_containment(&parent, &c1).is_err());

        c1.constraints.usage_constraint = 0x5800;
        c1.constraints.key_domain = u32::from(ApplicationKeyDomain::Prod); // Dev -> Prod escalation
        assert!(validate_delegation_containment(&parent, &c1).is_err());

        // Expiration epoch narrowing (C3-H1): parent != 0 => child != 0 && child <= parent.
        c1.constraints.key_domain = u32::from(ApplicationKeyDomain::Dev);
        parent.constraints.expiration_epoch = ManifestTimestamp {
            timestamp_low: 0x0000_0100,
            timestamp_high: 0x0000_0002,
        };
        // child == 0 (tries to remove expiry) -> rejected
        c1.constraints.expiration_epoch = ManifestTimestamp {
            timestamp_low: 0,
            timestamp_high: 0,
        };
        assert!(validate_delegation_containment(&parent, &c1).is_err());
        // child > parent (low word higher) -> rejected
        c1.constraints.expiration_epoch = ManifestTimestamp {
            timestamp_low: 0x0000_0101,
            timestamp_high: 0x0000_0002,
        };
        assert!(validate_delegation_containment(&parent, &c1).is_err());
        // child > parent (high word higher, low word lower) -> rejected
        c1.constraints.expiration_epoch = ManifestTimestamp {
            timestamp_low: 0x0000_0001,
            timestamp_high: 0x0000_0003,
        };
        assert!(validate_delegation_containment(&parent, &c1).is_err());
        // child <= parent -> accepted
        c1.constraints.expiration_epoch = ManifestTimestamp {
            timestamp_low: 0xFFFF_FFFF,
            timestamp_high: 0x0000_0001,
        };
        assert!(validate_delegation_containment(&parent, &c1).is_ok());
        // parent == 0 -> child may narrow to finite epoch -> accepted
        parent.constraints.expiration_epoch = ManifestTimestamp {
            timestamp_low: 0,
            timestamp_high: 0,
        };
        assert!(validate_delegation_containment(&parent, &c1).is_ok());

        // lock_key_diversifier (Bit 11) host check (C3-M4):
        // 1) When parent.key_domain != 0, child altering key_diversifier is rejected.
        parent.constraints.required_selector_bits =
            DELEGATION_REQUIRED_SELECTOR_BITS_LOCK_DIVERSIFIER;
        c1.constraints.required_selector_bits = DELEGATION_REQUIRED_SELECTOR_BITS_LOCK_DIVERSIFIER;
        parent.constraints.key_diversifier = [1, 2, 3, 4, 5, 6, 7];
        c1.constraints.key_diversifier = [1, 2, 3, 4, 5, 6, 8];
        assert!(validate_delegation_containment(&parent, &c1).is_err());
        c1.constraints.key_diversifier = [1, 2, 3, 4, 5, 6, 7];
        assert!(validate_delegation_containment(&parent, &c1).is_ok());
        // 2) When parent.key_domain == 0 (BL0 wildcard inheriting owner_block root_raw_diversifier),
        //    host does not falsely reject a child specifying a non-zero diversifier.
        parent.constraints.key_domain = 0;
        parent.constraints.key_diversifier = [0; 7];
        c1.constraints.key_domain = u32::from(ApplicationKeyDomain::Dev);
        c1.constraints.key_diversifier = [9, 8, 7, 6, 5, 4, 3];
        assert!(validate_delegation_containment(&parent, &c1).is_ok());
    }

    #[test]
    fn test_delegation_hjson_defaults_and_roundtrip() -> Result<()> {
        let hjson = r#"{
            extension_params: [
                {
                    delegation_chain: {
                        certs: [
                            {
                                cert_type: "LEAF",
                                target_identifier: "OTB0",
                                delegate_public_key: {
                                    x: "0403020100000000000000000000000000000000000000000000000000000000",
                                    y: "0807060500000000000000000000000000000000000000000000000000000000"
                                }
                            }
                        ]
                    }
                }
            ]
        }"#;
        let spec: ManifestExtSpec = deser_hjson::from_str(hjson)?;
        assert_eq!(spec.extension_params.len(), 1);
        assert!(spec.extension_params[0].is_signed());
        assert_eq!(
            spec.extension_params[0].id(),
            MANIFEST_EXT_ID_DELEGATION_CERT
        );

        let entry = ManifestExtEntry::from_spec(&spec.extension_params[0])?;
        let bytes = entry.to_vec();
        assert_eq!(bytes.len(), 264);

        let parsed = ManifestExtEntry::parse(MANIFEST_EXT_ID_DELEGATION_CERT, &bytes)?;
        match &parsed {
            ManifestExtEntry::DelegationChain(chain) => {
                assert_eq!(chain.cert_count, 1);
                let c = &chain.certs[0];
                assert_eq!(c.cert_type, DELEGATION_CERT_TYPE_LEAF);
                assert_eq!(c.version, DELEGATION_CERT_VERSION_1);
                assert_eq!(c.delegate_key_alg, u32::from(OwnershipKeyAlg::EcdsaP256));
                assert_eq!(c.constraints.target_identifier, CHIP_BL0_IDENTIFIER);
                assert_eq!(c.constraints.min_security_version, 0);
                assert_eq!(
                    c.constraints.max_security_version,
                    DELEGATION_MAX_SECURITY_VERSION_CAP
                );
                assert_eq!(c.constraints.allowed_slots, 3);
                assert_eq!(c.constraints.expiration_epoch.timestamp_low, 0);
                assert_eq!(c.constraints.expiration_epoch.timestamp_high, 0);
                assert_eq!(c.constraints.usage_constraint, 0x7800);
                assert_eq!(c.constraints.required_selector_bits, 0);
                assert_eq!(c.delegate_public_key.x[0], 0x0102_0304);
                assert_eq!(c.delegate_public_key.y[0], 0x0506_0708);
            }
            other => panic!("Expected DelegationChain, got {other:?}"),
        }

        // Round-trip ManifestExtEntry -> ManifestExtEntrySpec -> JSON -> ManifestExtEntrySpec -> bytes.
        let round_spec = ManifestExtEntrySpec::try_from(&parsed)?;
        let json_str = serde_json::to_string(&round_spec)?;
        let re_spec: ManifestExtEntrySpec = deser_hjson::from_str(&json_str)?;
        let re_entry = ManifestExtEntry::from_spec(&re_spec)?;
        assert_eq!(re_entry.to_vec(), bytes);

        // Missing target_identifier must fail deserialization.
        let missing_target = r#"{
            extension_params: [
                {
                    delegation_chain: {
                        certs: [
                            {
                                delegate_public_key: {
                                    x: "0403020100000000000000000000000000000000000000000000000000000000",
                                    y: "0807060500000000000000000000000000000000000000000000000000000000"
                                }
                            }
                        ]
                    }
                }
            ]
        }"#;
        assert!(deser_hjson::from_str::<ManifestExtSpec>(missing_target).is_err());

        Ok(())
    }
}
