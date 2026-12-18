// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

use anyhow::{Context, Result, bail, ensure};
use indexmap::IndexMap;
use num_bigint_dig::BigUint;

use foreign_types::ForeignTypeRef;
use openssl::asn1::{Asn1IntegerRef, Asn1ObjectRef, Asn1StringRef, Asn1TimeRef};
use openssl::bn::{BigNum, BigNumContext, BigNumRef};
use openssl::ec::{EcGroupRef, EcKey};
use openssl::ecdsa::EcdsaSig;
use openssl::nid::Nid;
use openssl::pkey::Public;
use openssl::x509::{X509, X509NameRef};

use crate::asn1::{Oid, der, x509};

use crate::template::{
    self, AttributeType, EcCurve, EcPublicKeyInfo, EcdsaSignature, KeyUsage, Name, Signature,
    SubjectPublicKeyInfo, Value,
};

pub mod extension;

fn curve_from_ecgroup(group: &EcGroupRef) -> Result<EcCurve> {
    let Some(name) = group.curve_name() else {
        bail!("only curves with standard names are supported")
    };
    match name {
        Nid::X9_62_PRIME256V1 => Ok(EcCurve::Prime256v1),
        _ => bail!("curve {:?} is not supported", name),
    }
}

impl TryFrom<&Asn1ObjectRef> for AttributeType {
    type Error = anyhow::Error;

    fn try_from(obj: &Asn1ObjectRef) -> Result<AttributeType, Self::Error> {
        // Try to match attriutes that OpenSSL does not known about.
        for attr in [
            AttributeType::TpmVendor,
            AttributeType::TpmModel,
            AttributeType::TpmVersion,
        ] {
            if obj.to_owned().as_slice() == attr.oid().to_der().unwrap().as_slice() {
                return Ok(attr);
            }
        }
        Ok(match obj.nid() {
            Nid::COUNTRYNAME => AttributeType::Country,
            Nid::ORGANIZATIONNAME => AttributeType::Organization,
            Nid::ORGANIZATIONALUNITNAME => AttributeType::OrganizationalUnit,
            Nid::STATEORPROVINCENAME => AttributeType::State,
            Nid::COMMONNAME => AttributeType::CommonName,
            Nid::SERIALNUMBER => AttributeType::SerialNumber,
            _ => bail!("unrecognized OID {:?}", obj),
        })
    }
}

fn asn1int_to_bn(field: &str, bn: &Asn1IntegerRef) -> Result<Value<BigUint>> {
    Ok(Value::literal(BigUint::from_bytes_be(
        &bn.to_bn()
            .with_context(|| format!("could not extract {} from certificate", field))?
            .to_vec(),
    )))
}

fn asn1bignum_to_bn(bn: &BigNumRef) -> Value<BigUint> {
    Value::literal(BigUint::from_bytes_be(&bn.to_vec()))
}

fn asn1str_to_str(field: &str, s: &Asn1StringRef) -> Result<Value<String>> {
    Ok(Value::literal(
        s.as_utf8()
            .with_context(|| format!("could not extract {} from certificate", field))?
            .to_string(),
    ))
}

fn asn1time_to_string(time: &Asn1TimeRef) -> Result<Value<String>> {
    // OpenSSL guarantees that an ASN1_TIME is in fact just a typedef for ASN1_STRING
    // https://www.openssl.org/docs/man1.1.1/man3/ASN1_TIME_to_generalizedtime.html
    let time_str = time.as_ptr() as *mut openssl_sys::ASN1_STRING;
    // SAFETY: the above pointer is guaranteed to be valid since `time` is valid reference.
    let time_type = unsafe { openssl_sys::ASN1_STRING_type(time_str) };
    // FIXME: we only support GeneralizedTime and openssl_sys does not export the OpenSSL method to
    // convert to a GeneralizedTime so we just error out.
    if time_type == openssl_sys::V_ASN1_UTCTIME {
        bail!("time uses UtcTime but only GeneralizedTime is supported")
    }
    if time_type != openssl_sys::V_ASN1_GENERALIZEDTIME {
        bail!("time uses type {time_type} but only GeneralizedTime is supported")
    }
    // SAFETY: the above pointer is guaranteed to be valid since `time` is valid reference.
    let time_str = unsafe { Asn1StringRef::from_ptr(time_str) }.as_slice();
    Ok(Value::literal(
        std::str::from_utf8(time_str)
            .context("GeneralizedTime is not a valid UTF8 string")?
            .to_string(),
    ))
}

fn asn1name_to_name(field: &str, name: &X509NameRef) -> Result<Name> {
    // FIXME The OpenSSL representation of names is a bit odd: it flattens
    // the sequence of sets into a sequence but for each name entry remembers
    // the index into the sequence. Unfortunately, we need to call X509_NAME_ENTRY_set
    // to get the index but this is not exported by openssl-sys. For now, and since
    // multi-valued RDNs are rare, simply assume that all sets have size 1.
    let mut name_res = Name::new();
    for entry in name.entries() {
        let attr = AttributeType::try_from(entry.object())?;
        let mut res = IndexMap::new();
        res.insert(attr, asn1str_to_str(field, entry.data())?);
        name_res.push(res)
    }
    Ok(name_res)
}

fn extract_ec_pubkey(eckey: &EcKey<Public>) -> Result<EcPublicKeyInfo> {
    let mut ctx = BigNumContext::new().unwrap();
    let mut x = BigNum::new().unwrap();
    let mut y = BigNum::new().unwrap();
    eckey
        .public_key()
        .affine_coordinates(eckey.group(), &mut x, &mut y, &mut ctx)
        .unwrap();
    Ok(template::EcPublicKeyInfo {
        curve: curve_from_ecgroup(eckey.group())?,
        public_key: template::EcPublicKey {
            x: asn1bignum_to_bn(&x),
            y: asn1bignum_to_bn(&y),
        },
    })
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum MldsaVariant {
    Mldsa44,
    Mldsa65,
    Mldsa87,
}

impl MldsaVariant {
    fn from_oid(oid: &asn1::ObjectIdentifier) -> Result<Self> {
        if *oid == asn1::ObjectIdentifier::from_string(Oid::Mldsa44.oid()).unwrap() {
            Ok(Self::Mldsa44)
        } else if *oid == asn1::ObjectIdentifier::from_string(Oid::Mldsa65.oid()).unwrap() {
            Ok(Self::Mldsa65)
        } else if *oid == asn1::ObjectIdentifier::from_string(Oid::Mldsa87.oid()).unwrap() {
            Ok(Self::Mldsa87)
        } else {
            bail!("unsupported ML-DSA OID: {}", oid)
        }
    }

    fn pk_len(self) -> usize {
        match self {
            Self::Mldsa44 => 1312,
            Self::Mldsa65 => 1952,
            Self::Mldsa87 => 2592,
        }
    }

    fn sig_len(self) -> usize {
        match self {
            Self::Mldsa44 => 2420,
            Self::Mldsa65 => 3309,
            Self::Mldsa87 => 4627,
        }
    }

    fn into_spki(self, pk_bytes: Vec<u8>) -> SubjectPublicKeyInfo {
        let info = template::MldsaPublicKeyInfo {
            public_key: Value::Literal(pk_bytes),
        };
        match self {
            Self::Mldsa44 => SubjectPublicKeyInfo::Mldsa44(info),
            Self::Mldsa65 => SubjectPublicKeyInfo::Mldsa65(info),
            Self::Mldsa87 => SubjectPublicKeyInfo::Mldsa87(info),
        }
    }

    fn into_signature(self, sig_bytes: Vec<u8>) -> Signature {
        let value = Some(Value::Literal(sig_bytes));
        match self {
            Self::Mldsa44 => Signature::Mldsa44 { value },
            Self::Mldsa65 => Signature::Mldsa65 { value },
            Self::Mldsa87 => Signature::Mldsa87 { value },
        }
    }
}

#[derive(asn1::Asn1Read)]
struct MldsaAlgorithmIdentifier {
    algorithm: asn1::ObjectIdentifier,
}

#[derive(asn1::Asn1Read)]
struct MldsaSubjectPublicKeyInfo<'a> {
    algorithm: MldsaAlgorithmIdentifier,
    subject_public_key: asn1::BitString<'a>,
}

fn parse_mldsa_spki(spki_der: &[u8]) -> Result<SubjectPublicKeyInfo> {
    let spki = asn1::parse_single::<MldsaSubjectPublicKeyInfo>(spki_der)
        .context("failed to parse ML-DSA SubjectPublicKeyInfo DER")?;
    ensure!(
        spki.subject_public_key.padding_bits() == 0,
        "ML-DSA SubjectPublicKeyInfo BIT STRING has non-zero padding bits: {}",
        spki.subject_public_key.padding_bits()
    );
    let variant = MldsaVariant::from_oid(&spki.algorithm.algorithm).with_context(|| {
        format!(
            "key type not supported by the parser: {}",
            spki.algorithm.algorithm
        )
    })?;
    let pk_bytes = spki.subject_public_key.as_bytes().to_vec();
    ensure!(
        pk_bytes.len() == variant.pk_len(),
        "Unexpected {:?} public key length: {} (expected {})",
        variant,
        pk_bytes.len(),
        variant.pk_len()
    );
    Ok(variant.into_spki(pk_bytes))
}

fn extract_mldsa_spki_from_cert_der(cert_der: &[u8]) -> Result<SubjectPublicKeyInfo> {
    let spki_der = asn1::parse_single::<asn1::Sequence>(cert_der)
        .context("failed to parse outer X.509 Certificate SEQUENCE")?
        .parse(|cert_parser| {
            let tbs = cert_parser.read_element::<asn1::Sequence>()?;
            let _sig_alg = cert_parser.read_element::<asn1::Tlv>()?;
            let _sig_val = cert_parser.read_element::<asn1::Tlv>()?;
            tbs.parse(|tbs_parser| {
                let _version = tbs_parser.read_element::<Option<asn1::Explicit<asn1::Tlv, 0>>>()?;
                let _serial = tbs_parser.read_element::<asn1::Tlv>()?;
                let _signature = tbs_parser.read_element::<asn1::Tlv>()?;
                let _issuer = tbs_parser.read_element::<asn1::Tlv>()?;
                let _validity = tbs_parser.read_element::<asn1::Tlv>()?;
                let _subject = tbs_parser.read_element::<asn1::Tlv>()?;
                let spki_tlv = tbs_parser.read_element::<asn1::Tlv>()?;
                while !tbs_parser.is_empty() {
                    let _ = tbs_parser.read_element::<asn1::Tlv>()?;
                }
                Ok::<_, asn1::ParseError>(spki_tlv.full_data())
            })
        })
        .context("failed to extract SubjectPublicKeyInfo from X.509 certificate DER")?;
    parse_mldsa_spki(spki_der)
}

fn extract_ecdsa_signature(x509: &X509) -> Result<EcdsaSignature> {
    let ecdsa_sig = EcdsaSig::from_der(x509.signature().as_slice())
        .context("cannot extract ECDSA signature from certificate")?;
    Ok(EcdsaSignature {
        r: asn1bignum_to_bn(ecdsa_sig.r()),
        s: asn1bignum_to_bn(ecdsa_sig.s()),
    })
}

fn extract_mldsa_signature_from_cert_der(cert_der: &[u8]) -> Result<Signature> {
    // Parse outer Certificate DER directly so ML-DSA signatures work on
    // OpenSSL < 3.5 and strictly enforce RFC 9881 Section 2 (absent
    // AlgorithmIdentifier parameters on both TBS and outer signatureAlgorithm,
    // matching OIDs, and zero BIT STRING padding bits).
    let (tbs_sig_alg, outer_sig_alg, sig_val) = asn1::parse_single::<asn1::Sequence>(cert_der)
        .context("failed to parse outer X.509 Certificate SEQUENCE")?
        .parse(|cert_parser| {
            let tbs = cert_parser.read_element::<asn1::Sequence>()?;
            let outer_sig_alg = cert_parser.read_element::<MldsaAlgorithmIdentifier>()?;
            let sig_val = cert_parser.read_element::<asn1::BitString>()?;
            let tbs_sig_alg = tbs.parse(|tbs_parser| {
                let _version = tbs_parser.read_element::<Option<asn1::Explicit<asn1::Tlv, 0>>>()?;
                let _serial = tbs_parser.read_element::<asn1::Tlv>()?;
                let tbs_sig_alg = tbs_parser.read_element::<MldsaAlgorithmIdentifier>()?;
                while !tbs_parser.is_empty() {
                    let _ = tbs_parser.read_element::<asn1::Tlv>()?;
                }
                Ok::<_, asn1::ParseError>(tbs_sig_alg)
            })?;
            Ok::<_, asn1::ParseError>((tbs_sig_alg, outer_sig_alg, sig_val))
        })
        .context("failed to parse ML-DSA signature from X.509 certificate DER")?;

    ensure!(
        tbs_sig_alg.algorithm == outer_sig_alg.algorithm,
        "mismatched TBS ({}) and outer ({}) ML-DSA signature algorithm OIDs",
        tbs_sig_alg.algorithm,
        outer_sig_alg.algorithm
    );
    ensure!(
        sig_val.padding_bits() == 0,
        "ML-DSA signatureValue BIT STRING has non-zero padding bits: {}",
        sig_val.padding_bits()
    );

    let variant = MldsaVariant::from_oid(&outer_sig_alg.algorithm)?;
    let sig_bytes = sig_val.as_bytes().to_vec();
    ensure!(
        sig_bytes.len() == variant.sig_len(),
        "Unexpected {:?} signature length: {} (expected {})",
        variant,
        sig_bytes.len(),
        variant.sig_len()
    );
    Ok(variant.into_signature(sig_bytes))
}

fn extract_signature(x509: &X509, cert_der: &[u8]) -> Result<Signature> {
    let sig_alg_obj = x509.signature_algorithm().object();
    if sig_alg_obj.nid() == Nid::ECDSA_WITH_SHA256 {
        return Ok(Signature::EcdsaWithSha256 {
            value: Some(extract_ecdsa_signature(x509)?),
        });
    }

    extract_mldsa_signature_from_cert_der(cert_der).with_context(|| {
        format!(
            "unsupported or invalid signature algorithm {:?}",
            sig_alg_obj
        )
    })
}

/// Generate a X509 certificate from a pre-computed TBS and signature.
pub fn generate_certificate_from_tbs(tbs: Vec<u8>, signature: &Signature) -> Result<Vec<u8>> {
    // Generate certificate.
    let tbs = Value::Literal(tbs);
    let cert =
        der::Der::generate(|builder| x509::X509::push_certificate(builder, &tbs, signature))?;
    Ok(cert)
}

/// Generate a X509 certificate from a template that specifies all variables.
/// If the template does not specify the values of the signature, a signature
/// with "zero" values will be generated.
pub fn generate_certificate(tmpl: &template::Template) -> Result<Vec<u8>> {
    // Generate TBS.
    let tbs =
        der::Der::generate(|builder| x509::X509::push_tbs_certificate(builder, &tmpl.certificate))?;
    let tbs = Value::Literal(tbs);
    // Generate certificate.
    let cert = der::Der::generate(|builder| {
        x509::X509::push_certificate(builder, &tbs, &tmpl.certificate.signature)
    })?;
    Ok(cert)
}

fn get_subject_alt_name(x509: &X509) -> Result<Name> {
    let Some(names) = x509.subject_alt_names() else {
        return Ok(Name::default());
    };
    // We expect a single general name.
    let mut iter = names.iter();
    let Some(general_name) = iter.next() else {
        return Ok(Name::default());
    };
    ensure!(
        iter.next().is_none(),
        "only one general name is supported for subject alt names"
    );
    let x509_name_ref = general_name
        .directory_name()
        .context("only directory names are supported for subject alt names")?;
    asn1name_to_name("Subject Alternative Names", x509_name_ref)
}

/// Parse a X509 certificate
pub fn parse_certificate(cert: &[u8]) -> Result<template::Certificate> {
    let x509 = X509::from_der(cert).context("could not parse certificate with openssl")?;
    let raw_extensions =
        extension::x509_get_extensions(&x509).context("could not parse X509 extensions")?;
    let mut private_extensions = Vec::new();
    let mut basic_constraints = None;
    let mut key_usage: Option<KeyUsage> = None;
    let mut auth_key_id = None;
    let mut subj_key_id = None;
    for ext in raw_extensions {
        match ext.object.nid() {
            // Ignore extensions that are standard and handled by openssl.
            Nid::BASIC_CONSTRAINTS => {
                ensure!(
                    basic_constraints.is_none(),
                    "certificate contains several basic constraints extensions"
                );
                basic_constraints = Some(
                    extension::parse_basic_constraints(&ext)
                        .context("could not parse X509 basic constraints")?,
                );
            }
            Nid::KEY_USAGE => {
                key_usage = Some(
                    extension::parse_key_usage(&ext).context("could not parse X509 key usage")?,
                );
            }
            Nid::AUTHORITY_KEY_IDENTIFIER => {
                // Although OpenSSL will parse the authority key identifier correctly, it will sometimes
                // pretend that it doesn't exist if the certificate is unusual (i.e. all key usage bit
                // set to false) without showing any error. Since this is very confusing, we may as well
                // parse it ourselves.
                auth_key_id = Some(Value::Literal(
                    extension::parse_authority_key_id(&ext)
                        .context("could not parse authority key identifier")?,
                ));
            }
            Nid::SUBJECT_ALT_NAME => (),
            Nid::SUBJECT_KEY_IDENTIFIER => {
                // Same issue as with authority key identifier.
                subj_key_id = Some(Value::Literal(
                    extension::parse_subject_key_id(&ext)
                        .context("could not parse subject key identifier")?,
                ));
            }
            _ => private_extensions
                .push(extension::parse_extension(&ext).context("could not parse X509 extension")?),
        }
    }

    let subject_public_key_info = match x509.public_key() {
        Ok(pkey) if pkey.id() == openssl::pkey::Id::EC => {
            SubjectPublicKeyInfo::EcPublicKey(extract_ec_pubkey(&pkey.ec_key().unwrap())?)
        }
        _ => extract_mldsa_spki_from_cert_der(cert)?,
    };
    Ok(template::Certificate {
        serial_number: asn1int_to_bn("serial number", x509.serial_number())?,
        issuer: asn1name_to_name("issuer", x509.issuer_name())?,
        subject: asn1name_to_name("subject", x509.subject_name())?,
        not_before: asn1time_to_string(x509.not_before())
            .context("cannot parse not_before time")?,
        not_after: asn1time_to_string(x509.not_after()).context("cannot parse not_after time")?,
        subject_public_key_info,
        authority_key_identifier: auth_key_id,
        subject_key_identifier: subj_key_id,
        basic_constraints,
        key_usage,
        subject_alt_name: get_subject_alt_name(&x509)?,
        private_extensions,
        signature: extract_signature(&x509, cert)?,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn build_spki_der(
        oid_str: &str,
        with_null_param: bool,
        padding_bits: u8,
        pk: &[u8],
    ) -> Vec<u8> {
        let oid = asn1::ObjectIdentifier::from_string(oid_str).unwrap();
        let bitstring = asn1::BitString::new(pk, padding_bits).unwrap();
        asn1::write(|w| {
            w.write_element(&asn1::SequenceWriter::new(&|w| {
                w.write_element(&asn1::SequenceWriter::new(&|w| {
                    w.write_element(&oid)?;
                    if with_null_param {
                        w.write_element(&())?;
                    }
                    Ok(())
                }))?;
                w.write_element(&bitstring)
            }))
        })
        .unwrap()
    }

    fn build_minimal_mldsa_cert_der(
        tbs_oid: &str,
        outer_oid: &str,
        tbs_null_param: bool,
        outer_null_param: bool,
        sig_padding_bits: u8,
        sig: &[u8],
        pk: &[u8],
    ) -> Vec<u8> {
        let tbs_oid = asn1::ObjectIdentifier::from_string(tbs_oid).unwrap();
        let outer_oid = asn1::ObjectIdentifier::from_string(outer_oid).unwrap();
        let pk_oid = asn1::ObjectIdentifier::from_string(Oid::Mldsa87.oid()).unwrap();
        let pk_bs = asn1::BitString::new(pk, 0).unwrap();
        let sig_bs = asn1::BitString::new(sig, sig_padding_bits).unwrap();
        asn1::write(|w| {
            w.write_element(&asn1::SequenceWriter::new(&|w| {
                // TBSCertificate
                w.write_element(&asn1::SequenceWriter::new(&|w| {
                    w.write_element(&asn1::Explicit::<u8, 0>::new(2))?;
                    w.write_element(&1u8)?;
                    w.write_element(&asn1::SequenceWriter::new(&|w| {
                        w.write_element(&tbs_oid)?;
                        if tbs_null_param {
                            w.write_element(&())?;
                        }
                        Ok(())
                    }))?;
                    w.write_element(&asn1::SequenceWriter::new(&|_| Ok(())))?;
                    w.write_element(&asn1::SequenceWriter::new(&|_| Ok(())))?;
                    w.write_element(&asn1::SequenceWriter::new(&|_| Ok(())))?;
                    w.write_element(&asn1::SequenceWriter::new(&|w| {
                        w.write_element(&asn1::SequenceWriter::new(&|w| w.write_element(&pk_oid)))?;
                        w.write_element(&pk_bs)
                    }))
                }))?;
                // signatureAlgorithm
                w.write_element(&asn1::SequenceWriter::new(&|w| {
                    w.write_element(&outer_oid)?;
                    if outer_null_param {
                        w.write_element(&())?;
                    }
                    Ok(())
                }))?;
                // signatureValue
                w.write_element(&sig_bs)
            }))
        })
        .unwrap()
    }

    #[test]
    fn parse_mldsa_spki_valid_and_errors() {
        let pattern = |len: usize, seed: usize| -> Vec<u8> {
            (0..len).map(|i| ((i + seed) % 251) as u8).collect()
        };
        for (oid, variant, len) in [
            (Oid::Mldsa44.oid(), MldsaVariant::Mldsa44, 1312usize),
            (Oid::Mldsa65.oid(), MldsaVariant::Mldsa65, 1952usize),
            (Oid::Mldsa87.oid(), MldsaVariant::Mldsa87, 2592usize),
        ] {
            let pk = pattern(len, 17);
            let der = build_spki_der(oid, false, 0, &pk);
            assert_eq!(
                parse_mldsa_spki(&der).unwrap(),
                variant.into_spki(pk.clone())
            );

            // Reject non-absent NULL parameters (RFC 9881 Section 2).
            let der_with_null = build_spki_der(oid, true, 0, &pk);
            let err = parse_mldsa_spki(&der_with_null).unwrap_err().to_string();
            assert!(
                err.contains("SubjectPublicKeyInfo DER"),
                "unexpected: {err}"
            );

            // Reject non-zero BIT STRING padding bits (last byte low bit masked to 0).
            let mut pk_padded = pk.clone();
            pk_padded[len - 1] &= 0xfe;
            let der_padded = build_spki_der(oid, false, 1, &pk_padded);
            let err = parse_mldsa_spki(&der_padded).unwrap_err().to_string();
            assert!(err.contains("non-zero padding bits"), "unexpected: {err}");

            // Reject truncated and oversized public key lengths.
            for bad_len in [len - 1, len + 1] {
                let der_bad = build_spki_der(oid, false, 0, &pattern(bad_len, 17));
                let err = parse_mldsa_spki(&der_bad).unwrap_err().to_string();
                assert!(err.contains("public key length"), "unexpected: {err}");
            }
        }

        // Reject unsupported OID (using a valid ML-DSA-87 length so OID check must fire).
        let der_unknown = build_spki_der(Oid::Sha256.oid(), false, 0, &pattern(2592, 3));
        let err = parse_mldsa_spki(&der_unknown).unwrap_err().to_string();
        assert!(err.contains("key type not supported"), "unexpected: {err}");
    }

    #[test]
    fn extract_mldsa_der_helpers_enforce_rfc9881() {
        let pattern = |len: usize, seed: usize| -> Vec<u8> {
            (0..len).map(|i| ((i + seed) % 251) as u8).collect()
        };
        let pk = pattern(2592, 41);
        let sig = pattern(4627, 83);
        let valid_cert = build_minimal_mldsa_cert_der(
            Oid::Mldsa87.oid(),
            Oid::Mldsa87.oid(),
            false,
            false,
            0,
            &sig,
            &pk,
        );
        assert_eq!(
            extract_mldsa_spki_from_cert_der(&valid_cert).unwrap(),
            SubjectPublicKeyInfo::Mldsa87(template::MldsaPublicKeyInfo {
                public_key: Value::Literal(pk.clone()),
            })
        );
        assert_eq!(
            extract_mldsa_signature_from_cert_der(&valid_cert).unwrap(),
            Signature::Mldsa87 {
                value: Some(Value::Literal(sig.clone())),
            }
        );

        // Reject NULL parameters in TBS signature AlgorithmIdentifier.
        let bad_tbs_null_param = build_minimal_mldsa_cert_der(
            Oid::Mldsa87.oid(),
            Oid::Mldsa87.oid(),
            true,
            false,
            0,
            &sig,
            &pk,
        );
        let err = extract_mldsa_signature_from_cert_der(&bad_tbs_null_param)
            .unwrap_err()
            .to_string();
        assert!(
            err.contains("failed to parse ML-DSA signature"),
            "unexpected: {err}"
        );

        // Reject NULL parameters in outer signatureAlgorithm.
        let bad_null_param = build_minimal_mldsa_cert_der(
            Oid::Mldsa87.oid(),
            Oid::Mldsa87.oid(),
            false,
            true,
            0,
            &sig,
            &pk,
        );
        let err = extract_mldsa_signature_from_cert_der(&bad_null_param)
            .unwrap_err()
            .to_string();
        assert!(
            err.contains("failed to parse ML-DSA signature"),
            "unexpected: {err}"
        );

        // Reject non-zero BIT STRING padding bits in signatureValue.
        let mut sig_padded = sig.clone();
        sig_padded[4626] &= 0xfe;
        let bad_padding = build_minimal_mldsa_cert_der(
            Oid::Mldsa87.oid(),
            Oid::Mldsa87.oid(),
            false,
            false,
            1,
            &sig_padded,
            &pk,
        );
        let err = extract_mldsa_signature_from_cert_der(&bad_padding)
            .unwrap_err()
            .to_string();
        assert!(err.contains("non-zero padding bits"), "unexpected: {err}");

        // Reject mismatched TBS vs outer signature OID.
        let mismatched_oid = build_minimal_mldsa_cert_der(
            Oid::Mldsa65.oid(),
            Oid::Mldsa87.oid(),
            false,
            false,
            0,
            &sig,
            &pk,
        );
        let err = extract_mldsa_signature_from_cert_der(&mismatched_oid)
            .unwrap_err()
            .to_string();
        assert!(err.contains("mismatched TBS"), "unexpected: {err}");

        // Reject truncated and oversized ML-DSA-87 signature lengths.
        for bad_len in [4626usize, 4628usize] {
            let bad_sig_len = build_minimal_mldsa_cert_der(
                Oid::Mldsa87.oid(),
                Oid::Mldsa87.oid(),
                false,
                false,
                0,
                &pattern(bad_len, 83),
                &pk,
            );
            let err = extract_mldsa_signature_from_cert_der(&bad_sig_len)
                .unwrap_err()
                .to_string();
            assert!(err.contains("signature length"), "unexpected: {err}");
        }
    }
}
