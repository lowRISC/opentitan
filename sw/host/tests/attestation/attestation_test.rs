// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#![allow(clippy::bool_assert_comparison)]
use anyhow::{Context, Result, anyhow, bail, ensure};
use base64ct::{Base64, Decoder};
use clap::Parser;
use indexmap::IndexMap;
use ml_dsa::pkcs8::der::asn1::BitStringRef;
use ml_dsa::pkcs8::der::oid::db::fips204;
use ml_dsa::pkcs8::der::{AnyRef, Decode, Encode, Reader, SliceReader, Tag, Tagged};
use ml_dsa::pkcs8::spki::{AlgorithmIdentifierRef, SubjectPublicKeyInfoRef};
use ml_dsa::{Keypair, MlDsa87, Seed, SigningKey, VerifyingKey};
use num_bigint_dig::BigUint;
use regex::Regex;
use sha2::{Digest, Sha384};
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

use opentitanlib::app::{TransportWrapper, UartRx};
use opentitanlib::crypto::mldsa::{mldsa_sign, mldsa_verify};
use opentitanlib::crypto::sha256::Sha256Digest;
use opentitanlib::image::image::Image;
use opentitanlib::io::console::ConsoleExt;
use opentitanlib::io::uart::Uart;
use opentitanlib::ownership::OwnerBlock;
use opentitanlib::test_utils::init::InitializeTest;
use opentitanlib::uart::console::UartConsole;
use opentitanlib::util::file::FromReader;

use ot_certs::asn1::der::Der as OtCertsDer;
use ot_certs::asn1::x509::X509 as OtCertsX509;
use ot_certs::template::{
    AttributeType, BasicConstraints, Certificate, CertificateExtension, KeyUsage,
    MldsaPublicKeyInfo, Name, Signature, SubjectPublicKeyInfo, Value,
};
use ot_certs::x509;

const MLDSA87_PK_BYTES: usize = 2592;
const MLDSA87_SIG_BYTES: usize = 4627;
const UDS_UPLOAD_CHUNK_BYTES: usize = 12;

#[derive(Debug, Parser)]
struct Opts {
    #[command(flatten)]
    init: InitializeTest,

    /// Optional Stage-2 ROM_EXT + Owner firmware bundle for two-stage UDS shim
    /// provisioning and full Root CA -> UDS -> CDI_0 -> CDI_1 verification.
    #[arg(long)]
    stage2_firmware: Option<PathBuf>,

    /// Console receive timeout.
    #[arg(long, value_parser = humantime::parse_duration, default_value = "30s")]
    timeout: Duration,
}

// A helper trait for extracting data out of the `Value` type.
trait GetValue<T> {
    fn get_value(&self) -> &T;
}

impl<T: std::fmt::Debug> GetValue<T> for Value<T> {
    fn get_value(&self) -> &T {
        match self {
            Value::Variable(_) => panic!("Not expecting a Variable: {self:?}"),
            Value::Literal(x) => x,
        }
    }
}

impl<T: std::fmt::Debug> GetValue<T> for Option<Value<T>> {
    fn get_value(&self) -> &T {
        match self {
            None => panic!("Not expecting Option::None"),
            Some(Value::Variable(_)) => panic!("Not expecting a Variable: {self:?}"),
            Some(Value::Literal(x)) => x,
        }
    }
}

fn get_optional_base64_blob(haystack: &str, rx: &str) -> Result<Option<Vec<u8>>> {
    let rx = Regex::new(rx)?;
    let Some(encoded) = rx.captures(haystack) else {
        return Ok(None);
    };
    let mut bin = Vec::new();
    if !encoded[1].is_empty() {
        let mut decoder = Decoder::<Base64>::new(encoded[1].as_bytes())?;
        decoder.decode_to_end(&mut bin)?;
    }
    Ok(Some(bin))
}

fn get_base64_blob(haystack: &str, rx: &str) -> Result<Vec<u8>> {
    get_optional_base64_blob(haystack, rx)?
        .ok_or_else(|| anyhow!("Encoded blob not found for regex {rx:?}"))
}

fn extract_mldsa87_pubkey_bytes(key: &SubjectPublicKeyInfo) -> Result<&[u8]> {
    match key {
        SubjectPublicKeyInfo::Mldsa87(info) => {
            let pk = info.public_key.get_value();
            ensure!(
                pk.len() == MLDSA87_PK_BYTES,
                "Expected {MLDSA87_PK_BYTES}-byte ML-DSA-87 public key, got {}",
                pk.len()
            );
            Ok(pk.as_slice())
        }
        other => bail!("Expected ML-DSA-87 SubjectPublicKeyInfo, got {other:?}"),
    }
}

/// Hermetically verifies an RFC 9881 Pure ML-DSA-87 X.509 certificate signature
/// using `ml-dsa` + `der` (without relying on host OpenSSL ML-DSA support).
fn verify_mldsa87_cert_signature(cert_der: &[u8], issuer_pk_raw: &[u8]) -> Result<()> {
    ensure!(
        issuer_pk_raw.len() == MLDSA87_PK_BYTES,
        "Expected {MLDSA87_PK_BYTES}-byte ML-DSA-87 issuer public key, got {}",
        issuer_pk_raw.len()
    );

    let (tbs_any, outer_alg, sig_bits) = AnyRef::from_der(cert_der)
        .context("Failed to parse outer X.509 Certificate DER")?
        .sequence(|r: &mut SliceReader<'_>| {
            let tbs = AnyRef::decode(r)?;
            let alg = AlgorithmIdentifierRef::decode(r)?;
            let sig = BitStringRef::decode(r)?;
            Ok::<_, ml_dsa::pkcs8::der::Error>((tbs, alg, sig))
        })
        .context("Failed to parse X.509 Certificate SEQUENCE fields")?;

    ensure!(
        tbs_any.tag() == Tag::Sequence,
        "TBSCertificate is not a SEQUENCE"
    );

    // Verify inner TBSCertificate.signature AlgorithmIdentifier matches
    // RFC 9881 ML-DSA-87 OID with absent parameters.
    let tbs_alg = tbs_any
        .sequence(|r: &mut SliceReader<'_>| {
            let first = AnyRef::decode(r)?;
            let _serial = if first.tag().is_context_specific() {
                AnyRef::decode(r)?
            } else {
                first
            };
            let sig_alg = AlgorithmIdentifierRef::decode(r)?;
            while !r.is_finished() {
                let _ = AnyRef::decode(r)?;
            }
            Ok::<_, ml_dsa::pkcs8::der::Error>(sig_alg)
        })
        .context("Failed to parse TBSCertificate.signature AlgorithmIdentifier")?;

    ensure!(
        outer_alg.oid == fips204::ID_ML_DSA_87 && outer_alg.parameters.is_none(),
        "Outer signatureAlgorithm must be RFC 9881 ML-DSA-87 with absent parameters"
    );
    ensure!(
        tbs_alg.oid == fips204::ID_ML_DSA_87 && tbs_alg.parameters.is_none(),
        "TBSCertificate.signature must be RFC 9881 ML-DSA-87 with absent parameters"
    );
    ensure!(
        sig_bits.unused_bits() == 0,
        "ML-DSA-87 signatureValue BIT STRING has non-zero unused bits: {}",
        sig_bits.unused_bits()
    );
    ensure!(
        sig_bits.raw_bytes().len() == MLDSA87_SIG_BYTES,
        "Expected {MLDSA87_SIG_BYTES}-byte ML-DSA-87 signature, got {}",
        sig_bits.raw_bytes().len()
    );

    let tbs_der = tbs_any
        .to_der()
        .context("Failed to encode TBSCertificate DER")?;

    let spki = SubjectPublicKeyInfoRef {
        algorithm: AlgorithmIdentifierRef {
            oid: fips204::ID_ML_DSA_87,
            parameters: None,
        },
        subject_public_key: BitStringRef::new(0, issuer_pk_raw)?,
    };
    let vk = VerifyingKey::<MlDsa87>::try_from(spki)
        .map_err(|e| anyhow!("Failed to decode ML-DSA-87 verifying key: {e:?}"))?;
    mldsa_verify(&vk, b"", sig_bits.raw_bytes(), &tbs_der)
        .context("ML-DSA-87 X.509 certificate signature verification failed")
}

fn single_serial_name(serial_hex: String) -> Name {
    let mut rdn = IndexMap::new();
    rdn.insert(AttributeType::SerialNumber, Value::Literal(serial_hex));
    vec![rdn]
}

/// Builds and signs a Root-CA-endorsed RFC 9881 ML-DSA-87 X.509 UDS certificate.
fn build_root_endorsed_mldsa87_uds_cert(
    root_sk: &SigningKey<MlDsa87>,
    uds_pk_raw: &[u8],
) -> Result<Vec<u8>> {
    ensure!(
        uds_pk_raw.len() == MLDSA87_PK_BYTES,
        "Expected {MLDSA87_PK_BYTES}-byte UDS public key, got {}",
        uds_pk_raw.len()
    );

    let root_pk_encoded = root_sk.verifying_key().encode();
    let root_key_id = Sha384::digest(root_pk_encoded.as_slice())[..20].to_vec();
    let uds_key_id = Sha384::digest(uds_pk_raw)[..20].to_vec();

    let uds_cert = Certificate {
        serial_number: Value::Literal(BigUint::from_bytes_be(&uds_key_id)),
        not_before: Value::Literal("20180322235959Z".to_string()),
        not_after: Value::Literal("99991231235959Z".to_string()),
        issuer: single_serial_name(hex::encode(&root_key_id)),
        subject: single_serial_name(hex::encode(&uds_key_id)),
        subject_public_key_info: SubjectPublicKeyInfo::Mldsa87(MldsaPublicKeyInfo {
            public_key: Value::Literal(uds_pk_raw.to_vec()),
        }),
        authority_key_identifier: Some(Value::Literal(root_key_id)),
        subject_key_identifier: Some(Value::Literal(uds_key_id)),
        basic_constraints: Some(BasicConstraints {
            ca: Value::Literal(true),
        }),
        key_usage: Some(KeyUsage {
            digital_signature: None,
            key_agreement: None,
            cert_sign: Some(Value::Literal(true)),
        }),
        subject_alt_name: Name::new(),
        private_extensions: Vec::new(),
        signature: Signature::Mldsa87 { value: None },
    };

    let tbs_der = OtCertsDer::generate(|b| OtCertsX509::push_tbs_certificate(b, &uds_cert))?;
    let sig = mldsa_sign(root_sk, b"", &tbs_der)?.encode();
    let cert_der = x509::generate_certificate_from_tbs(
        tbs_der,
        &Signature::Mldsa87 {
            value: Some(Value::Literal(sig.as_slice().to_vec())),
        },
    )?;

    // Self-verify generated UDS certificate before transmitting to the DUT.
    verify_mldsa87_cert_signature(&cert_der, root_pk_encoded.as_slice())?;
    Ok(cert_der)
}

fn check_public_key(key: &SubjectPublicKeyInfo, id: &[u8], subject: &Name) -> Result<bool> {
    let hash = match key {
        SubjectPublicKeyInfo::EcPublicKey(info) => {
            let mut material = Vec::new();
            let x = &info.public_key.x.get_value().to_bytes_be();
            let y = &info.public_key.y.get_value().to_bytes_be();
            material.extend(vec![0; 32 - x.len()]);
            material.extend(x);
            material.extend(vec![0; 32 - y.len()]);
            material.extend(y);
            Sha256Digest::hash(&material).to_vec()
        }
        SubjectPublicKeyInfo::Mldsa44(info) | SubjectPublicKeyInfo::Mldsa65(info) => {
            Sha256Digest::hash(info.public_key.get_value()).to_vec()
        }
        SubjectPublicKeyInfo::Mldsa87(info) => Sha384::digest(info.public_key.get_value()).to_vec(),
    };

    let keyid = &hash[..20];
    log::info!("computed id = {:?}", hex::encode(keyid));
    log::info!("         id = {:?}", hex::encode(id));

    let name = subject[0][&AttributeType::SerialNumber].get_value();
    log::info!("    subject = {:?}", name);

    Ok(keyid == id && &hex::encode(keyid) == name)
}

struct CapturedCerts {
    uds: Option<Vec<u8>>,
    cdi0: Vec<u8>,
    cdi1: Vec<u8>,
    raw_output: String,
}

/// Captures full console output (without `UartConsole`'s 32 KiB ring buffer
/// truncation, which ML-DSA-87 UDS+CDI_0+CDI_1 base64 lines exceed) until the
/// target emits a line ending in `PASS!`, `FAIL!`, or `BFV:<hex>`.
fn capture_console_until_done(uart: &dyn Uart, timeout: Duration) -> Result<String> {
    let deadline = Instant::now() + timeout;
    let mut output = String::new();
    let mut line_start = 0usize;
    let mut buf = [0u8; 512];
    let done_rx = Regex::new(r"PASS!$|FAIL!$|BFV:([0-9A-Fa-f]{8})$")?;

    loop {
        let now = Instant::now();
        ensure!(
            now < deadline,
            "Timed out waiting for PASS!/FAIL!/BFV on console (captured {} bytes)",
            output.len()
        );
        let remaining = deadline
            .saturating_duration_since(now)
            .min(Duration::from_millis(200));
        let n = uart.read_timeout(&mut buf, remaining)?;
        if n == 0 {
            continue;
        }
        output.push_str(&String::from_utf8_lossy(&buf[..n]));
        while let Some(nl_rel) = output[line_start..].find('\n') {
            let line_end = line_start + nl_rel;
            let line = output[line_start..line_end].trim_end_matches('\r');
            let preview: String = line.chars().take(160).collect();
            log::info!("[console] {preview}");
            if done_rx.is_match(line) {
                return Ok(output);
            }
            line_start = line_end + 1;
        }
    }
}

fn capture_and_verify_certs(
    opts: &Opts,
    transport: &TransportWrapper,
    image_path: &Path,
    owner_history: &[u8],
    expected_root_pk: Option<&[u8]>,
    expected_uds_cert: Option<&[u8]>,
) -> Result<CapturedCerts> {
    let uart = transport.uart("console")?;
    let output = capture_console_until_done(&*uart, opts.timeout)?;
    let passed = output
        .lines()
        .any(|line| line.trim_end_matches('\r').ends_with("PASS!"));
    ensure!(passed, "Device did not finish with PASS!");

    // Note: An absent UDS line is allowed on single-stage FPGA environments
    // unless `expected_uds_cert` / `expected_root_pk` requires it; malformed
    // base64 still fails.
    let uds_bin = get_optional_base64_blob(&output, r"(?m)^UDS: ([^\r\n]+)\r?$")?;
    let cdi0_bin = get_base64_blob(&output, r"(?m)^CDI_0: ([^\r\n]+)\r?$")?;
    let cdi1_bin = get_base64_blob(&output, r"(?m)^CDI_1: ([^\r\n]+)\r?$")?;
    let owner_page_0 = get_base64_blob(&output, r"(?m)^OWNER_PAGE_0: ([^\r\n]+)\r?$")?;
    let owner_page_1 = get_base64_blob(&output, r"(?m)^OWNER_PAGE_1: ([^\r\n]+)\r?$")?;

    let cdi0 = x509::parse_certificate(&cdi0_bin)?;
    let cdi1 = x509::parse_certificate(&cdi1_bin)?;

    // Verify UDS certificate and Root CA -> UDS -> CDI_0 chain when provisioned
    // (mandatory in two-stage shim mode).
    if let Some(expected_uds) = expected_uds_cert {
        let actual_uds = uds_bin
            .as_deref()
            .ok_or_else(|| anyhow!("Expected provisioned UDS certificate, but none was printed"))?;
        ensure!(
            actual_uds == expected_uds,
            "Read-back UDS certificate bytes differ from provisioned UDS certificate"
        );
    }

    if let Some(uds_der) = uds_bin.as_deref() {
        let uds = x509::parse_certificate(uds_der)?;
        log::info!("Checking UDS DICE certificate");
        ensure!(
            check_public_key(
                &uds.subject_public_key_info,
                uds.subject_key_identifier.get_value(),
                &uds.subject,
            )?,
            "UDS subject public key does not match subjectKeyIdentifier or subject SerialNumber"
        );
        let uds_pk = extract_mldsa87_pubkey_bytes(&uds.subject_public_key_info)?;
        if let Some(root_pk) = expected_root_pk {
            let root_spki = SubjectPublicKeyInfo::Mldsa87(MldsaPublicKeyInfo {
                public_key: Value::Literal(root_pk.to_vec()),
            });
            ensure!(
                check_public_key(
                    &root_spki,
                    uds.authority_key_identifier.get_value(),
                    &uds.issuer,
                )?,
                "Root CA public key does not match UDS authorityKeyIdentifier or issuer"
            );
            verify_mldsa87_cert_signature(uds_der, root_pk)
                .context("Root CA -> UDS ML-DSA-87 signature verification failed")?;
            log::info!("Verified Root CA -> UDS ML-DSA-87 signature");
        }
        ensure!(
            check_public_key(
                &uds.subject_public_key_info,
                cdi0.authority_key_identifier.get_value(),
                &cdi0.issuer,
            )?,
            "UDS public key does not match CDI_0 authorityKeyIdentifier or issuer"
        );
        verify_mldsa87_cert_signature(&cdi0_bin, uds_pk)
            .context("UDS -> CDI_0 ML-DSA-87 signature verification failed")?;
        log::info!("Verified UDS -> CDI_0 ML-DSA-87 signature");
    } else {
        ensure!(
            expected_root_pk.is_none(),
            "Two-stage test requires a provisioned UDS certificate"
        );
    }

    // Cryptographically verify CDI_0 -> CDI_1 ML-DSA-87 signature.
    let cdi0_pk = extract_mldsa87_pubkey_bytes(&cdi0.subject_public_key_info)?;
    verify_mldsa87_cert_signature(&cdi1_bin, cdi0_pk)
        .context("CDI_0 -> CDI_1 ML-DSA-87 signature verification failed")?;
    log::info!("Verified CDI_0 -> CDI_1 ML-DSA-87 signature");

    let image = Image::read_from_file(image_path)?;
    let measurements = image
        .subimages()?
        .iter()
        .map(|s| s.compute_digest().unwrap())
        .collect::<Vec<_>>();
    let owner_measurements = [
        // The owner page digests should not include the signature or seal fields.
        Sha256Digest::hash(&owner_page_0[0..OwnerBlock::SIGNATURE_OFFSET]).to_vec(),
        Sha256Digest::hash(&owner_page_1[0..OwnerBlock::SIGNATURE_OFFSET]).to_vec(),
    ];

    let CertificateExtension::DiceTcbInfo(dice) = &cdi0.private_extensions[0];
    log::info!("Checking CDI_0 (ROM_EXT) DICE certificate");
    assert!(check_public_key(
        &cdi0.subject_public_key_info,
        cdi0.subject_key_identifier.get_value(),
        &cdi0.subject,
    )?);
    assert_eq!(dice.model.get_value(), "ROM_EXT");
    assert_eq!(dice.vendor.get_value(), "OpenTitan");
    assert_eq!(dice.layer.get_value(), &BigUint::from(1u8));
    let fw_ids = dice.fw_ids.as_ref().expect("list of fw_ids");
    assert_eq!(fw_ids.len(), 1);
    assert_eq!(fw_ids[0].digest.get_value(), &measurements[0].as_ref());

    let CertificateExtension::DiceTcbInfo(dice) = &cdi1.private_extensions[0];
    log::info!("Checking CDI_1 (Owner) DICE certificate");
    let _ = extract_mldsa87_pubkey_bytes(&cdi1.subject_public_key_info)?;
    assert!(check_public_key(
        &cdi1.subject_public_key_info,
        cdi1.subject_key_identifier.get_value(),
        &cdi1.subject,
    )?);
    assert!(check_public_key(
        &cdi0.subject_public_key_info,
        cdi1.authority_key_identifier.get_value(),
        &cdi1.issuer,
    )?);
    assert_eq!(dice.model.get_value(), "Owner");
    assert_eq!(dice.vendor.get_value(), "OpenTitan");
    assert_eq!(dice.layer.get_value(), &BigUint::from(2u8));
    let fw_ids = dice.fw_ids.as_ref().expect("list of fw_ids");
    assert_eq!(fw_ids.len(), 3);
    assert_eq!(fw_ids[0].digest.get_value(), &measurements[1].as_ref());
    assert_eq!(fw_ids[1].digest.get_value(), &owner_measurements[0]);
    assert_eq!(fw_ids[2].digest.get_value(), &owner_history);

    Ok(CapturedCerts {
        uds: uds_bin,
        cdi0: cdi0_bin,
        cdi1: cdi1_bin,
        raw_output: output,
    })
}

fn run_two_stage_mldsa_full_chain(
    opts: &Opts,
    transport: &TransportWrapper,
    stage2_path: &Path,
    owner_history: &[u8],
) -> Result<()> {
    let uart = transport.uart("console")?;

    // Stage 1: Wait for `mldsa_uds_shim` to emit the hardware-sideloaded
    // ML-DSA-87 UDS public key and signal readiness for the UDS certificate.
    log::info!("Stage 1: Waiting for mldsa_uds_shim UDS_PK");
    let stage1_capture = UartConsole::wait_for_bytes(
        &*uart,
        r"(?msR)UDS_PK: .*?READY_FOR_UDS_CERT$|FAIL!$|BFV:([0-9A-Fa-f]{8})$",
        opts.timeout,
    )?;
    ensure!(
        stage1_capture[0].ends_with("READY_FOR_UDS_CERT"),
        "Stage 1 shim failed before READY_FOR_UDS_CERT: {}",
        stage1_capture[0]
    );
    let uds_pk_raw = get_base64_blob(&stage1_capture[0], r"(?m)^UDS_PK: ([^\r\n]+)\r?$")?;
    ensure!(
        uds_pk_raw.len() == MLDSA87_PK_BYTES,
        "Unexpected UDS public key length: {} (expected {MLDSA87_PK_BYTES})",
        uds_pk_raw.len()
    );

    // Build and sign a deterministic Root-CA-endorsed ML-DSA-87 UDS cert.
    let root_sk = SigningKey::<MlDsa87>::from_seed(&Seed::from([0x5au8; 32]));
    let root_pk_encoded = root_sk.verifying_key().encode();
    let uds_cert_der = build_root_endorsed_mldsa87_uds_cert(&root_sk, &uds_pk_raw)?;
    log::info!(
        "Stage 1: Uploading {}-byte Root-CA-endorsed ML-DSA-87 UDS cert",
        uds_cert_der.len()
    );

    let len_line = format!("{:08x}\n", uds_cert_der.len());
    uart.write(len_line.as_bytes())?;
    let _ = UartConsole::wait_for(&*uart, r"ACK_LEN\r?\n", opts.timeout)?;

    for chunk in uds_cert_der.chunks(UDS_UPLOAD_CHUNK_BYTES) {
        let hex_line = format!("{}\n", hex::encode(chunk));
        uart.write(hex_line.as_bytes())?;
        let _ = UartConsole::wait_for(&*uart, r"ACK\r?\n", opts.timeout)?;
    }

    let finish = UartConsole::wait_for_bytes(
        &*uart,
        r"(?msR)UDS_WRITTEN.*PASS!$|FAIL!$|BFV:([0-9A-Fa-f]{8})$",
        opts.timeout,
    )?;
    ensure!(
        finish[0].ends_with("PASS!"),
        "Stage 1 shim did not finish cleanly: {}",
        finish[0]
    );
    log::info!("Stage 1 complete: UDS cert stored in EmulRegionA[48..63]");

    // Stage 2 (cold boot): Bootstrap `dice_x509_rom_ext_owner_bundle` and
    // verify Root CA -> UDS -> CDI_0 -> CDI_1.
    log::info!("Stage 2 (cold boot): Bootstrapping {:?}", stage2_path);
    opts.init.bootstrap.load(transport, stage2_path)?;
    let cold = capture_and_verify_certs(
        opts,
        transport,
        stage2_path,
        owner_history,
        Some(root_pk_encoded.as_slice()),
        Some(&uds_cert_der),
    )?;
    log::info!(
        "Stage 2 cold boot verified: UDS={} B, CDI_0={} B, CDI_1={} B",
        cold.uds.as_ref().map_or(0, Vec::len),
        cold.cdi0.len(),
        cold.cdi1.len()
    );

    // Stage 2 (warm reset): Reset target and confirm zero CDI_0/CDI_1 refresh
    // warnings and byte-identical UDS, CDI_0, and CDI_1 certificates.
    log::info!("Stage 2 (warm reset): Verifying RRAM cache hit");
    transport.reset(UartRx::Clear)?;
    let warm = capture_and_verify_certs(
        opts,
        transport,
        stage2_path,
        owner_history,
        Some(root_pk_encoded.as_slice()),
        Some(&uds_cert_der),
    )?;
    ensure!(
        cold.raw_output.contains("CDI_0 certificate not valid"),
        "Expected CDI_0 cache-miss refresh on cold boot"
    );
    ensure!(
        cold.raw_output.contains("CDI_1 certificate not valid"),
        "Expected CDI_1 cache-miss refresh on cold boot"
    );
    ensure!(
        !warm.raw_output.contains("CDI_0 certificate not valid"),
        "Unexpected CDI_0 refresh on warm boot"
    );
    ensure!(
        !warm.raw_output.contains("CDI_1 certificate not valid"),
        "Unexpected CDI_1 refresh on warm boot"
    );
    ensure!(
        warm.uds == cold.uds && warm.cdi0 == cold.cdi0 && warm.cdi1 == cold.cdi1,
        "Warm-boot certificates differed from cold-boot certificates"
    );
    log::info!("Stage 2 warm boot cache-hit verified");

    Ok(())
}

fn main() -> Result<()> {
    let opts = Opts::parse();
    opts.init.init_logging();
    let transport = opts.init.init_target()?;
    // If there haven't been any ownership transfers, the owner history will be all ones.
    let owner_history = [255u8; 32];
    if let Some(stage2_path) = opts.stage2_firmware.as_deref() {
        run_two_stage_mldsa_full_chain(&opts, &transport, stage2_path, &owner_history)?;
    } else {
        let image_path = opts
            .init
            .bootstrap
            .bootstrap
            .as_deref()
            .ok_or_else(|| anyhow!("--bootstrap path is required"))?;
        capture_and_verify_certs(&opts, &transport, image_path, &owner_history, None, None)?;
    }
    Ok(())
}
