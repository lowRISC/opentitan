// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

use std::io::{Read, Write};
use std::path::Path;
use std::str::FromStr;

use anyhow::{Context, Result, anyhow, bail, ensure};
use ml_dsa::common::getrandom::SysRng;
use ml_dsa::pkcs8::der::asn1::OctetStringRef;
use ml_dsa::pkcs8::der::oid::db::fips204;
use ml_dsa::pkcs8::der::zeroize::Zeroizing;
use ml_dsa::pkcs8::der::{AnyRef, Decode, SliceReader, Tag, Tagged};
use ml_dsa::pkcs8::spki::AssociatedAlgorithmIdentifier;
use ml_dsa::pkcs8::{
    DecodePublicKey, EncodePrivateKey, EncodePublicKey, LineEnding, ObjectIdentifier,
    PrivateKeyInfoRef, SecretDocument, SubjectPublicKeyInfoRef,
};
use ml_dsa::{Keypair, MlDsa87, MlDsaParams, Seed, Signature, SigningKey, VerifyingKey};
use serde::Deserialize;
use serde_annotate::Annotate;
use sha2::{Digest, Sha384};
use strum::{Display, EnumString};

use super::Error;

/// ML-DSA parameter sets with PKCS#8 / SubjectPublicKeyInfo support.
pub trait MldsaPkcs8Params:
    MlDsaParams + AssociatedAlgorithmIdentifier<Params = AnyRef<'static>>
{
}

impl<P> MldsaPkcs8Params for P where
    P: MlDsaParams + AssociatedAlgorithmIdentifier<Params = AnyRef<'static>>
{
}

/// ML-DSA parameter sets.
#[derive(Copy, Clone, PartialEq, Eq, Debug, EnumString, Display)]
#[strum(ascii_case_insensitive)]
pub enum MldsaParameterSet {
    #[strum(serialize = "ML-DSA-44")]
    Mldsa44,
    #[strum(serialize = "ML-DSA-65")]
    Mldsa65,
    #[strum(serialize = "ML-DSA-87")]
    Mldsa87,
}

impl MldsaParameterSet {
    /// Returns the parameter set with the given object identifier.
    pub fn from_oid(oid: ObjectIdentifier) -> Option<Self> {
        match oid {
            fips204::ID_ML_DSA_44 => Some(Self::Mldsa44),
            fips204::ID_ML_DSA_65 => Some(Self::Mldsa65),
            fips204::ID_ML_DSA_87 => Some(Self::Mldsa87),
            _ => None,
        }
    }
}

/// Formats that can be used to represent ML-DSA keys: PKCS#8 for private keys,
/// and `SubjectPublicKeyInfo` for public keys.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, EnumString, Display)]
#[strum(ascii_case_insensitive)]
pub enum MldsaKeyFormat {
    #[default]
    #[strum(to_string = "pem", serialize = "pkcs8-pem")]
    Pem,
    #[strum(to_string = "der", serialize = "pkcs8-der")]
    Der,
}

impl MldsaKeyFormat {
    /// Standard file extension for a private key in this format.
    pub fn ext(&self) -> &'static str {
        match self {
            Self::Pem => "pem",
            Self::Der => "der",
        }
    }

    /// Standard file extension for a public key in this format.
    pub fn pub_ext(&self) -> String {
        format!("pub.{}", self.ext())
    }
}

/// Decodes a PEM or DER encoded key into its DER encoding.
fn decode_key(input: &[u8]) -> Result<SecretDocument> {
    if input.trim_ascii_start().starts_with(b"-----BEGIN") {
        let pem = std::str::from_utf8(input).context("Failed to read PEM contents as UTF-8")?;
        Ok(SecretDocument::from_pem(pem)?.1)
    } else {
        Ok(SecretDocument::try_from(input)?)
    }
}

/// Reads a PEM or DER encoded key file into its DER encoding.
pub fn read_mldsa_key_file(path: impl AsRef<Path>) -> Result<SecretDocument> {
    let path = path.as_ref();
    let data = Zeroizing::new(
        std::fs::read(path).with_context(|| format!("Failed to read file: {path:?}"))?,
    );
    decode_key(&data)
}

/// Decodes the seed + expanded form of an ML-DSA private key.
fn signing_key_from_seed_and_expanded<P: MldsaPkcs8Params>(
    private_key: &[u8],
) -> Result<SigningKey<P>> {
    let (seed, expanded) = AnyRef::from_der(private_key)?.sequence(|r: &mut SliceReader<'_>| {
        Ok::<_, ml_dsa::pkcs8::der::Error>((
            <&OctetStringRef>::decode(r)?.as_bytes(),
            <&OctetStringRef>::decode(r)?.as_bytes(),
        ))
    })?;
    let seed = Zeroizing::new(
        Seed::try_from(seed).map_err(|_| anyhow!("Bad ML-DSA seed length {}", seed.len()))?,
    );
    let key = SigningKey::<P>::from_seed(&seed);
    // The ml-dsa crate doesn't natively support the seed + expanded form, instead encouraging
    // use of the seed form, and so marks this functionality as deprecated. If a future crate
    // version drops this function, this check should probably be dropped.
    #[allow(deprecated)]
    let derived = Zeroizing::new(key.expanded_key().to_expanded());
    ensure!(
        derived.as_slice() == expanded,
        "ML-DSA expanded private key does not match the seed"
    );
    Ok(key)
}

/// Decodes an ML-DSA private key from a PKCS#8v1 (PrivateKeyInfo) or PKCS#8v2
/// (OneAsymmetricKey) in the seed or seed + expanded form.
fn signing_key_from_pkcs8<P: MldsaPkcs8Params>(
    info: PrivateKeyInfoRef<'_>,
) -> Result<SigningKey<P>> {
    info.algorithm
        .assert_algorithm_oid(P::ALGORITHM_IDENTIFIER.oid)?;
    let private_key = info.private_key.as_bytes();
    let key = match AnyRef::from_der(private_key)?.tag() {
        Tag::Sequence => signing_key_from_seed_and_expanded::<P>(private_key)?,
        Tag::OctetString => bail!("Expanded-only ML-DSA private keys are not supported"),
        _ => SigningKey::<P>::try_from(info.clone())?,
    };
    if let Some(public_key) = &info.public_key {
        ensure!(
            public_key.as_bytes() == Some(key.verifying_key().encode().as_slice()),
            "ML-DSA public key does not match the private key"
        );
    }
    Ok(key)
}

/// Load an ML-DSA private key from its PEM or DER encoded PKCS#8 bytes.
pub fn mldsa_private_key_from_bytes<P: MldsaPkcs8Params>(input: &[u8]) -> Result<SigningKey<P>> {
    let doc = decode_key(input)?;
    signing_key_from_pkcs8(PrivateKeyInfoRef::from_der(doc.as_bytes())?)
}

/// Load an ML-DSA private key from a PEM or DER file.
pub fn load_mldsa_private_key<P: MldsaPkcs8Params>(
    path: impl AsRef<Path>,
) -> Result<SigningKey<P>> {
    let doc = read_mldsa_key_file(path)?;
    signing_key_from_pkcs8(PrivateKeyInfoRef::from_der(doc.as_bytes())?)
}

/// Write an ML-DSA private key (seed form) to a file in the given format.
pub fn save_mldsa_private_key<P: MldsaPkcs8Params>(
    key: &SigningKey<P>,
    path: impl AsRef<Path>,
    format: MldsaKeyFormat,
) -> Result<()> {
    let path = path.as_ref();
    match format {
        MldsaKeyFormat::Pem => std::fs::write(path, key.to_pkcs8_pem(LineEnding::default())?),
        MldsaKeyFormat::Der => std::fs::write(path, key.to_pkcs8_der()?.as_bytes()),
    }
    .with_context(|| format!("Failed to write file: {path:?}"))
}

/// Load an ML-DSA public key from its PEM or DER encoded SubjectPublicKeyInfo bytes.
pub fn mldsa_public_key_from_bytes<P: MldsaPkcs8Params>(input: &[u8]) -> Result<VerifyingKey<P>> {
    Ok(VerifyingKey::from_public_key_der(
        decode_key(input)?.as_bytes(),
    )?)
}

/// Load an ML-DSA public key from a PEM or DER file.
pub fn load_mldsa_public_key<P: MldsaPkcs8Params>(
    path: impl AsRef<Path>,
) -> Result<VerifyingKey<P>> {
    Ok(VerifyingKey::from_public_key_der(
        read_mldsa_key_file(path)?.as_bytes(),
    )?)
}

/// Decodes the DER encoding of an ML-DSA public key (SubjectPublicKeyInfo)
/// or private key (PKCS#8), returning the public key and, for a private key,
/// the private key.
pub fn mldsa_key_from_der<P: MldsaPkcs8Params>(
    der: &[u8],
) -> Result<(VerifyingKey<P>, Option<SigningKey<P>>)> {
    // Pick the decoder by structure so that its errors are not masked by
    // the other one.
    if let Ok(spki) = SubjectPublicKeyInfoRef::from_der(der) {
        return Ok((VerifyingKey::try_from(spki)?, None));
    }
    let info = PrivateKeyInfoRef::from_der(der)
        .context("Not an ML-DSA public (SubjectPublicKeyInfo) or private (PKCS#8) key")?;
    let key = signing_key_from_pkcs8(info)?;
    Ok((key.verifying_key(), Some(key)))
}

/// Load an ML-DSA public or private key from a PEM or DER file, returning the
/// public key and, for a private key file, the private key.
pub fn load_mldsa_key<P: MldsaPkcs8Params>(
    path: impl AsRef<Path>,
) -> Result<(VerifyingKey<P>, Option<SigningKey<P>>)> {
    mldsa_key_from_der(read_mldsa_key_file(path)?.as_bytes())
}

/// Write an ML-DSA public key to a file in the given format.
pub fn save_mldsa_public_key<P: MldsaPkcs8Params>(
    key: &VerifyingKey<P>,
    path: impl AsRef<Path>,
    format: MldsaKeyFormat,
) -> Result<()> {
    let path = path.as_ref();
    match format {
        MldsaKeyFormat::Pem => std::fs::write(path, key.to_public_key_pem(LineEnding::default())?),
        MldsaKeyFormat::Der => std::fs::write(path, key.to_public_key_der()?.as_bytes()),
    }
    .with_context(|| format!("Failed to write file: {path:?}"))
}

/// Returns the parameter set of the DER encoding of an ML-DSA public or private key.
pub fn mldsa_parameter_set_from_der(der: &[u8]) -> Result<MldsaParameterSet> {
    let oid = match SubjectPublicKeyInfoRef::from_der(der) {
        Ok(spki) => spki.algorithm.oid,
        Err(_) => PrivateKeyInfoRef::from_der(der)?.algorithm.oid,
    };
    MldsaParameterSet::from_oid(oid).ok_or_else(|| anyhow!("Not an ML-DSA key: {oid}"))
}

/// Signs `msg` under the `context` string (pure mode).
pub fn mldsa_sign<P: MlDsaParams>(
    key: &SigningKey<P>,
    context: &[u8],
    msg: &[u8],
) -> Result<Signature<P>> {
    key.expanded_key()
        .sign_randomized(msg, context, &mut SysRng)
        .map_err(|_| anyhow!("ML-DSA signature generation failed"))
}

/// Verifies the encoded `signature` of `msg` under the `context` string (pure mode).
pub fn mldsa_verify<P: MlDsaParams>(
    key: &VerifyingKey<P>,
    context: &[u8],
    signature: &[u8],
    msg: &[u8],
) -> Result<()> {
    let signature = Signature::<P>::try_from(signature)
        .map_err(|_| anyhow!("Malformed ML-DSA signature of length {}", signature.len()))?;
    ensure!(
        key.verify_with_context(msg, context, &signature),
        "ML-DSA signature did not pass verification"
    );
    Ok(())
}

/// Domain-separation prefix for OTP root key commitments (`OT-ROOT-v1`).
pub const ROOT_COMMITMENT_DOMAIN: &[u8; 12] = b"OT-ROOT-v1\0\0";

/// Domain-separation prefix for owner APPK key commitments (`OT-APPK-v1`).
pub const APPK_COMMITMENT_DOMAIN: &[u8; 12] = b"OT-APPK-v1\0\0";

/// Shared sparse algorithm identifier for ML-DSA-87 only (matches
/// `kSigverifyMldsa87AlgOnly` / `kOwnershipKeyAlgMldsa87Only`).
pub const MLDSA87_ALG_ONLY: u32 = 0x90c7_6d6c;

/// Shared sparse algorithm identifier for hybrid ML-DSA-87 + SLH-DSA
/// SHA-384 prehash (matches `kSigverifyMldsa87AlgHybrid` /
/// `kOwnershipKeyAlgMldsa87Hybrid`).
pub const MLDSA87_ALG_HYBRID: u32 = 0x030a_ccaf;

/// Big-endian 48-byte SHA-384 domain-separated commitment for an ML-DSA-87 or
/// hybrid ML-DSA-87 + SLH-DSA key, matching `sigverify_mldsa87_key_digest_t` on
/// device:
///
///   `SHA-384(domain[12] || LE32(alg_id) || pk_mldsa [2592 B] || pk_slhdsa)`
///
/// where `pk_slhdsa` is omitted (0 bytes) for `MLDSA87_ALG_ONLY` and 32 bytes
/// for `MLDSA87_ALG_HYBRID`.
#[derive(Clone, Debug, Deserialize, PartialEq, Eq, Annotate)]
pub struct MldsaRawDigest {
    #[serde(with = "serde_bytes")]
    #[annotate(format = hexstr)]
    pub digest: Vec<u8>,
}

impl Default for MldsaRawDigest {
    fn default() -> Self {
        Self {
            digest: vec![0; Self::SIZE],
        }
    }
}

impl FromStr for MldsaRawDigest {
    type Err = Error;

    /// Loads an ML-DSA-87 public or private key file and computes its
    /// `OT-APPK-v1` ML-DSA-87-only commitment.
    fn from_str(s: &str) -> std::result::Result<Self, Self::Err> {
        let (vk, _) = load_mldsa_key::<MlDsa87>(Path::new(s)).map_err(Error::InvalidPublicKey)?;
        Self::appk_only(&vk).map_err(Error::InvalidPublicKey)
    }
}

impl MldsaRawDigest {
    pub const SIZE: usize = 48;

    /// Computes a domain-separated 48-byte SHA-384 key commitment.
    pub fn compute_commitment(
        domain: &[u8; 12],
        alg_id: u32,
        mldsa_pk: &VerifyingKey<MlDsa87>,
        spx_pk: Option<&[u8]>,
    ) -> Result<Self> {
        match (alg_id, spx_pk) {
            (MLDSA87_ALG_ONLY, None) => {}
            (MLDSA87_ALG_HYBRID, Some(spx)) => {
                ensure!(
                    spx.len() == 32,
                    "Invalid SLH-DSA public key length: {} (expected 32)",
                    spx.len()
                );
            }
            (MLDSA87_ALG_ONLY, Some(_)) => {
                bail!("ML-DSA-87-only commitment must not include an SLH-DSA public key");
            }
            (MLDSA87_ALG_HYBRID, None) => {
                bail!("Hybrid ML-DSA-87 commitment requires a 32-byte SLH-DSA public key");
            }
            _ => bail!("Unsupported ML-DSA-87 commitment algorithm id: {alg_id:#010x}"),
        }
        let mut hasher = Sha384::new();
        hasher.update(domain);
        hasher.update(alg_id.to_le_bytes());
        hasher.update(mldsa_pk.encode().as_slice());
        if let Some(spx) = spx_pk {
            hasher.update(spx);
        }
        Ok(Self {
            digest: hasher.finalize().to_vec(),
        })
    }

    /// Computes the `OT-ROOT-v1` commitment for an ML-DSA-87-only root key.
    pub fn root_only(mldsa_pk: &VerifyingKey<MlDsa87>) -> Result<Self> {
        Self::compute_commitment(ROOT_COMMITMENT_DOMAIN, MLDSA87_ALG_ONLY, mldsa_pk, None)
    }

    /// Computes the `OT-ROOT-v1` commitment for a hybrid ML-DSA-87 + SLH-DSA root key.
    pub fn root_hybrid(mldsa_pk: &VerifyingKey<MlDsa87>, spx_pk: &[u8]) -> Result<Self> {
        Self::compute_commitment(
            ROOT_COMMITMENT_DOMAIN,
            MLDSA87_ALG_HYBRID,
            mldsa_pk,
            Some(spx_pk),
        )
    }

    /// Computes the `OT-APPK-v1` commitment for an ML-DSA-87-only application key.
    pub fn appk_only(mldsa_pk: &VerifyingKey<MlDsa87>) -> Result<Self> {
        Self::compute_commitment(APPK_COMMITMENT_DOMAIN, MLDSA87_ALG_ONLY, mldsa_pk, None)
    }

    /// Computes the `OT-APPK-v1` commitment for a hybrid ML-DSA-87 + SLH-DSA application key.
    pub fn appk_hybrid(mldsa_pk: &VerifyingKey<MlDsa87>, spx_pk: &[u8]) -> Result<Self> {
        Self::compute_commitment(
            APPK_COMMITMENT_DOMAIN,
            MLDSA87_ALG_HYBRID,
            mldsa_pk,
            Some(spx_pk),
        )
    }

    pub fn read(src: &mut impl Read) -> Result<Self> {
        let mut digest = vec![0u8; Self::SIZE];
        src.read_exact(&mut digest)?;
        Ok(Self { digest })
    }

    pub fn write(&self, dest: &mut impl Write) -> Result<()> {
        ensure!(
            self.digest.len() == Self::SIZE,
            Error::InvalidPublicKey(anyhow!(
                "Invalid ML-DSA-87 key digest length: {} (expected {})",
                self.digest.len(),
                Self::SIZE
            ))
        );
        dest.write_all(&self.digest)?;
        Ok(())
    }
}

#[cfg(test)]
mod test {
    use super::*;
    use crate::util::testdata;
    use ml_dsa::pkcs8::der::Encode;
    use ml_dsa::pkcs8::der::asn1::BitStringRef;
    use ml_dsa::{Generate, MlDsa65, MlDsa87};

    #[test]
    fn key_encoding() -> Result<()> {
        let sk = SigningKey::<MlDsa87>::try_generate()?;
        let pk = sk.verifying_key();
        let pem = sk.to_pkcs8_pem(LineEnding::default())?;
        assert_eq!(mldsa_private_key_from_bytes::<MlDsa87>(pem.as_bytes())?, sk);
        let der = sk.to_pkcs8_der()?;
        assert_eq!(mldsa_private_key_from_bytes::<MlDsa87>(der.as_bytes())?, sk);
        let pem = pk.to_public_key_pem(LineEnding::default())?;
        assert_eq!(mldsa_public_key_from_bytes::<MlDsa87>(pem.as_bytes())?, pk);
        let der = pk.to_public_key_der()?;
        assert_eq!(mldsa_public_key_from_bytes::<MlDsa87>(der.as_bytes())?, pk);

        // A private key cannot be loaded as a public key and vice versa.
        assert!(mldsa_private_key_from_bytes::<MlDsa87>(der.as_bytes()).is_err());
        let der = sk.to_pkcs8_der()?;
        assert!(mldsa_public_key_from_bytes::<MlDsa87>(der.as_bytes()).is_err());
        // The parameter set must match.
        assert!(mldsa_private_key_from_bytes::<MlDsa65>(der.as_bytes()).is_err());
        Ok(())
    }

    /// Encodes `sk` as a PKCS#8v2 (OneAsymmetricKey) containing `pk`.
    fn to_pkcs8_v2(sk: &SigningKey<MlDsa87>, pk: &VerifyingKey<MlDsa87>) -> Result<Vec<u8>> {
        let v1 = sk.to_pkcs8_der()?;
        let mut info = PrivateKeyInfoRef::from_der(v1.as_bytes())?;
        let pk = pk.encode();
        info.public_key = Some(BitStringRef::new(0, &pk)?);
        Ok(info.to_der()?)
    }

    #[test]
    fn pkcs8_v2() -> Result<()> {
        let sk = SigningKey::<MlDsa87>::try_generate()?;
        let v2 = to_pkcs8_v2(&sk, &sk.verifying_key())?;
        assert_eq!(mldsa_private_key_from_bytes::<MlDsa87>(&v2)?, sk);

        // The public key must match the private key.
        let other = SigningKey::<MlDsa87>::try_generate()?;
        let v2 = to_pkcs8_v2(&sk, &other.verifying_key())?;
        assert!(mldsa_private_key_from_bytes::<MlDsa87>(&v2).is_err());
        // The consistency error is reported when loading a key of unknown kind.
        let err = mldsa_key_from_der::<MlDsa87>(&v2).unwrap_err();
        assert!(err.to_string().contains("does not match the private key"));
        Ok(())
    }

    #[test]
    fn sign_verify() -> Result<()> {
        let sk = SigningKey::<MlDsa87>::try_generate()?;
        let pk = sk.verifying_key();
        let sig = mldsa_sign(&sk, b"context", b"message")?.encode();
        mldsa_verify(&pk, b"context", &sig, b"message")?;
        assert!(mldsa_verify(&pk, b"other", &sig, b"message").is_err());
        assert!(mldsa_verify(&pk, b"context", &sig, b"other").is_err());
        assert!(mldsa_verify(&pk, b"context", &sig[1..], b"message").is_err());

        // The context string may be at most 255 bytes long.
        mldsa_sign(&sk, &[0x5a; 255], b"message")?;
        assert!(mldsa_sign(&sk, &[0x5a; 256], b"message").is_err());
        Ok(())
    }

    #[test]
    fn parameter_set() {
        let oid = MlDsa87::ALGORITHM_IDENTIFIER.oid;
        assert_eq!(
            MldsaParameterSet::from_oid(oid),
            Some(MldsaParameterSet::Mldsa87)
        );
        assert_eq!(
            "ml-dsa-87".parse::<MldsaParameterSet>(),
            Ok(MldsaParameterSet::Mldsa87)
        );
    }

    /// Known answer test vector: generated with OpenSSL 3.5.
    const KAT_MESSAGE: &[u8] = b"The quick brown fox jumps over the lazy dog";
    const KAT_CONTEXT: &[u8] = b"OpenTitan";

    #[test]
    fn known_answer() -> Result<()> {
        let public = std::fs::read(testdata("mldsa/mldsa87.pub.pem"))?;
        let signature = std::fs::read(testdata("mldsa/mldsa87.sig"))?;
        let pk = mldsa_public_key_from_bytes::<MlDsa87>(&public)?;
        mldsa_verify(&pk, KAT_CONTEXT, &signature, KAT_MESSAGE)
    }

    #[test]
    fn openssl_interop() -> Result<()> {
        // Private keys generated with OpenSSL 3.5 in its three output formats.
        let seed_priv = std::fs::read(testdata("mldsa/openssl_mldsa87.seed-priv.pem"))?;
        let seed_only = std::fs::read_to_string(testdata("mldsa/openssl_mldsa87.seed-only.pem"))?;
        let priv_only = std::fs::read(testdata("mldsa/openssl_mldsa87.priv-only.pem"))?;
        let public = std::fs::read(testdata("mldsa/openssl_mldsa87.pub.pem"))?;

        let pk = mldsa_public_key_from_bytes::<MlDsa87>(&public)?;
        let both = mldsa_private_key_from_bytes::<MlDsa87>(&seed_priv)?;
        let seed = mldsa_private_key_from_bytes::<MlDsa87>(seed_only.as_bytes())?;
        assert_eq!(both, seed);
        assert_eq!(seed.verifying_key(), pk);
        assert_eq!(
            *seed.to_pkcs8_pem(LineEnding::LF)?,
            seed_only.replace("\r\n", "\n")
        );
        let err = mldsa_private_key_from_bytes::<MlDsa87>(&priv_only).unwrap_err();
        assert!(err.to_string().contains("Expanded-only"));
        Ok(())
    }

    #[test]
    fn raw_digest() -> Result<()> {
        let pk_path = testdata("mldsa/mldsa87.pub.pem");
        let sk_path = testdata("mldsa/openssl_mldsa87.seed-only.pem");
        let openssl_pk_path = testdata("mldsa/openssl_mldsa87.pub.pem");

        let from_pk = MldsaRawDigest::from_str(pk_path.to_str().unwrap())?;
        assert_eq!(from_pk.digest.len(), MldsaRawDigest::SIZE);
        let pk = mldsa_public_key_from_bytes::<MlDsa87>(&std::fs::read(&pk_path)?)?;
        assert_eq!(from_pk, MldsaRawDigest::appk_only(&pk)?);

        // Verify domain separation between OT-APPK-v1 and OT-ROOT-v1, and
        // between ML-DSA-only and hybrid commitments.
        let root_only = MldsaRawDigest::root_only(&pk)?;
        assert_ne!(from_pk, root_only);
        let spx = [0x42u8; 32];
        let appk_hybrid = MldsaRawDigest::appk_hybrid(&pk, &spx)?;
        let root_hybrid = MldsaRawDigest::root_hybrid(&pk, &spx)?;
        assert_ne!(appk_hybrid, from_pk);
        assert_ne!(appk_hybrid, root_hybrid);

        // Independent SHA-384 check of OT-APPK-v1 hybrid encoding.
        let mut h = Sha384::new();
        h.update(b"OT-APPK-v1\0\0");
        h.update(MLDSA87_ALG_HYBRID.to_le_bytes());
        h.update(pk.encode().as_slice());
        h.update(spx);
        assert_eq!(appk_hybrid.digest, h.finalize().as_slice());

        // Mismatched algorithm / SPX presence is rejected.
        assert!(
            MldsaRawDigest::compute_commitment(
                APPK_COMMITMENT_DOMAIN,
                MLDSA87_ALG_ONLY,
                &pk,
                Some(&spx)
            )
            .is_err()
        );
        assert!(
            MldsaRawDigest::compute_commitment(
                APPK_COMMITMENT_DOMAIN,
                MLDSA87_ALG_HYBRID,
                &pk,
                None
            )
            .is_err()
        );
        assert!(
            MldsaRawDigest::compute_commitment(
                APPK_COMMITMENT_DOMAIN,
                MLDSA87_ALG_HYBRID,
                &pk,
                Some(&[0u8; 31])
            )
            .is_err()
        );

        // Private and public key files yield the same commitment.
        let from_sk = MldsaRawDigest::from_str(sk_path.to_str().unwrap())?;
        let from_ossl_pk = MldsaRawDigest::from_str(openssl_pk_path.to_str().unwrap())?;
        assert_eq!(from_sk, from_ossl_pk);

        // Binary write/read roundtrip.
        let mut buf = Vec::new();
        from_pk.write(&mut buf)?;
        assert_eq!(buf.len(), MldsaRawDigest::SIZE);
        let decoded = MldsaRawDigest::read(&mut std::io::Cursor::new(&buf))?;
        assert_eq!(decoded, from_pk);
        Ok(())
    }
}
