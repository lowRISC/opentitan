// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

use anyhow::Result;
use hex::FromHex;
use num_bigint_dig::BigUint;
use serde::{Deserialize, Serialize};
use std::cmp::min;
use std::time::Duration;

use cryptotest_commands::commands::CryptotestCommand;
use cryptotest_commands::rsa_commands::{
    CryptotestRsaKeygen, CryptotestRsaKeygenResp, CryptotestRsaSign, CryptotestRsaSignResp,
    CryptotestRsaVerify, CryptotestRsaVerifyResp, RsaSubcommand,
};

use opentitanlib::console::spi::SpiConsoleDevice;
use opentitanlib::test_utils::rpc::{ConsoleRecv, ConsoleSend};
use rand::RngCore;
use rand::SeedableRng;
use rand_chacha::ChaCha8Rng;

// OpenTitan uJSON allocates 514 bytes for these arrays
const RSA_MAX_BYTES: usize = 512;
const RSA_MAX_MSG_BYTES: usize = 514;

// Hashing algorithm IDs matching the C firmware
const HASH_SHA256: usize = 0;
const HASH_SHA384: usize = 1;
const HASH_SHA512: usize = 2;
const HASH_SHA3_256: usize = 3;
const HASH_SHA3_384: usize = 4;
const HASH_SHA3_512: usize = 5;
const HASH_SHA3_224: usize = 6;

// Padding mode IDs matching the C firmware
const PADDING_PKCS: usize = 0;
const PADDING_PSS: usize = 1;
const PADDING_OAEP: usize = 2;

// Signature verification input structs

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
struct RsaTestCase {
    tc_id: usize,
    #[serde(default)]
    n: Option<String>,
    #[serde(default)]
    e: Option<String>,
    #[serde(default)]
    d: Option<String>,
    // Legacy vectors use `msg`/`sig`; FIPS186-5 vectors use `message`/`signature`.
    #[serde(default, alias = "message")]
    msg: Option<String>,
    #[serde(default, alias = "signature")]
    sig: Option<String>,
    #[serde(default)]
    pt: Option<String>,
    #[serde(default)]
    ct: Option<String>,
    #[serde(default)]
    label: Option<String>,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
struct RsaTestGroup {
    tg_id: usize,
    test_type: String,
    modulo: usize,
    hash_alg: String,
    #[serde(default)]
    sig_type: Option<String>,
    // FIPS186-5 vectors carry the public key per group instead of per test.
    #[serde(default)]
    n: Option<String>,
    #[serde(default)]
    e: Option<String>,
    // FIPS186-5 PSS parameters.
    #[serde(default)]
    salt_len: Option<usize>,
    #[serde(default)]
    mask_function: Option<String>,
    tests: Vec<RsaTestCase>,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct RsaTestVectorSet {
    vs_id: usize,
    algorithm: String,
    #[serde(default)]
    mode: Option<String>,
    revision: String,
    #[serde(default)]
    is_sample: bool,
    test_groups: Vec<RsaTestGroup>,
}

// Signature verification result structs

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct RsaResultCase {
    pub tc_id: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub test_passed: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub ct: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub pt: Option<String>,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct RsaResultGroup {
    pub tg_id: usize,
    pub tests: Vec<RsaResultCase>,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct RsaResultVectorSet {
    pub vs_id: usize,
    pub algorithm: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub mode: Option<String>,
    pub revision: String,
    #[serde(default)]
    pub is_sample: bool,
    pub test_groups: Vec<RsaResultGroup>,
}

// Signature generation input structs

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
struct RsaSignGenTestCase {
    tc_id: usize,
    message: String,
    #[serde(default)]
    deferred: bool,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
struct RsaSignGenTestGroup {
    tg_id: usize,
    test_type: String,
    modulo: usize,
    hash_alg: String,
    #[serde(default)]
    sig_type: Option<String>,
    // FIPS186-5 PSS parameters.
    #[serde(default)]
    salt_len: Option<usize>,
    #[serde(default)]
    mask_function: Option<String>,
    tests: Vec<RsaSignGenTestCase>,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct RsaSignGenTestVectorSet {
    vs_id: usize,
    algorithm: String,
    #[serde(default)]
    mode: Option<String>,
    revision: String,
    #[serde(default)]
    is_sample: bool,
    test_groups: Vec<RsaSignGenTestGroup>,
}

// Signature generation result structs

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct RsaSignGenResultCase {
    pub tc_id: usize,
    pub signature: String,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct RsaSignGenResultGroup {
    pub tg_id: usize,
    pub n: String,
    pub e: String,
    pub tests: Vec<RsaSignGenResultCase>,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct RsaSignGenResultVectorSet {
    pub vs_id: usize,
    pub algorithm: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub mode: Option<String>,
    pub revision: String,
    #[serde(default)]
    pub is_sample: bool,
    pub test_groups: Vec<RsaSignGenResultGroup>,
}

// Helper functions

fn map_hash_alg(alg: &str) -> Result<usize> {
    match alg.to_uppercase().as_str() {
        "SHA-256" | "SHA2-256" => Ok(HASH_SHA256),
        "SHA-384" | "SHA2-384" => Ok(HASH_SHA384),
        "SHA-512" | "SHA2-512" => Ok(HASH_SHA512),
        "SHA3-224" => Ok(HASH_SHA3_224),
        "SHA3-256" => Ok(HASH_SHA3_256),
        "SHA3-384" => Ok(HASH_SHA3_384),
        "SHA3-512" => Ok(HASH_SHA3_512),
        _ => Err(std::io::Error::from(std::io::ErrorKind::InvalidInput).into()),
    }
}

fn map_padding(sig_type: Option<&str>) -> usize {
    match sig_type.unwrap_or("pkcs1v1.5").to_lowercase().as_str() {
        "pss" => PADDING_PSS,
        "oaep" => PADDING_OAEP,
        _ => PADDING_PKCS,
    }
}

fn hash_digest_bytes(hashing: usize) -> usize {
    match hashing {
        HASH_SHA3_224 => 28,
        HASH_SHA256 | HASH_SHA3_256 => 32,
        HASH_SHA384 | HASH_SHA3_384 => 48,
        _ => 64,
    }
}

/// Returns the (hashing, padding) IDs for a test group, or `None` (after
/// logging a warning) if the firmware/cryptolib cannot run the group.
///
/// The approved `otcrypto_rsa_hash_*_final` APIs only accept SHA-2 via
/// `otcrypto_hash_init` (and PSS additionally requires MGF1 with a salt length
/// equal to the digest length), so SHA-3 or other PSS parameters are skipped.
fn group_params(
    tg_id: usize,
    hash_alg: &str,
    sig_type: Option<&str>,
    salt_len: Option<usize>,
    mask_function: Option<&str>,
) -> Option<(usize, usize)> {
    let Ok(hashing) = map_hash_alg(hash_alg) else {
        log::warn!("Skipping tg_id {tg_id}: unsupported hashAlg {hash_alg}");
        return None;
    };
    if matches!(
        hashing,
        HASH_SHA3_224 | HASH_SHA3_256 | HASH_SHA3_384 | HASH_SHA3_512
    ) {
        log::warn!(
            "Skipping tg_id {tg_id}: RSA with {hash_alg} is not supported by approved hash_*_final APIs"
        );
        return None;
    }
    let padding = map_padding(sig_type);
    if padding == PADDING_PSS {
        if let Some(mgf) = mask_function
            && !mgf.eq_ignore_ascii_case("mgf1")
        {
            log::warn!("Skipping tg_id {tg_id}: unsupported PSS maskFunction {mgf}");
            return None;
        }
        if let Some(salt_len) = salt_len
            && salt_len != hash_digest_bytes(hashing)
        {
            log::warn!(
                "Skipping tg_id {tg_id}: PSS saltLen {salt_len} != digest length {}",
                hash_digest_bytes(hashing)
            );
            return None;
        }
    }
    Some((hashing, padding))
}

fn u32_to_be_hex(v: u32) -> String {
    let bytes = v.to_be_bytes();
    let significant = bytes.iter().skip_while(|&&b| b == 0);
    let vec: Vec<u8> = significant.copied().collect();
    let hex = hex::encode_upper(&vec);
    // ensure even length
    if hex.len() % 2 == 1 {
        format!("0{}", hex)
    } else {
        hex
    }
}

// Signature Verification

fn run_rsa_verify_case(
    timeout: Duration,
    spi_console: &SpiConsoleDevice,
    tg: &RsaTestGroup,
    tc: &RsaTestCase,
    padding: usize,
    hashing: usize,
) -> Result<RsaResultCase> {
    // OpenTitan uses little-endian integers; reverse `n` and `sig`.
    let missing = |f: &str| std::io::Error::other(format!("tc_id {}: missing '{f}'", tc.tc_id));
    let n_hex =
        tc.n.as_ref()
            .or(tg.n.as_ref())
            .ok_or_else(|| missing("n"))?;
    let e_hex =
        tc.e.as_ref()
            .or(tg.e.as_ref())
            .ok_or_else(|| missing("e"))?;
    let mut n = Vec::<u8>::from_hex(n_hex)?;
    n.reverse();

    let mut sig = Vec::<u8>::from_hex(tc.sig.as_ref().ok_or_else(|| missing("signature"))?)?;
    sig.reverse();

    let msg = Vec::<u8>::from_hex(tc.msg.as_ref().ok_or_else(|| missing("message"))?)?;

    let e_bytes = Vec::<u8>::from_hex(e_hex)?;
    let mut e: u32 = 0;
    for &b in &e_bytes {
        e = (e << 8) | (b as u32);
    }

    let mut n_array = arrayvec::ArrayVec::<u8, RSA_MAX_BYTES>::new();
    n_array.try_extend_from_slice(&n)?;

    let mut msg_array = arrayvec::ArrayVec::<u8, RSA_MAX_MSG_BYTES>::new();
    msg_array.try_extend_from_slice(&msg)?;

    let mut sig_array = arrayvec::ArrayVec::<u8, RSA_MAX_MSG_BYTES>::new();
    sig_array.try_extend_from_slice(&sig)?;

    CryptotestCommand::Rsa.send(spi_console)?;
    RsaSubcommand::RsaHashVerify.send(spi_console)?;

    CryptotestRsaVerify {
        padding,
        security_level: tg.modulo,
        hashing,
        e,
        n: n_array,
        sig_len: sig.len(),
        sig: sig_array,
        msg_len: msg.len(),
        msg: msg_array,
    }
    .send(spi_console)?;

    let resp = CryptotestRsaVerifyResp::recv(spi_console, timeout, false, false)?;

    Ok(RsaResultCase {
        tc_id: tc.tc_id,
        test_passed: Some(resp.result),
        ct: None,
        pt: None,
    })
}

fn run_rsa_group(
    timeout: Duration,
    spi_console: &SpiConsoleDevice,
    algorithm: &str,
    tg: &RsaTestGroup,
    skip_stride: usize,
    start_offset: usize,
) -> Result<Option<RsaResultGroup>> {
    log::info!("tg_id: {}", tg.tg_id);
    let mut result_cases = Vec::new();

    let Some((hashing, padding)) = group_params(
        tg.tg_id,
        &tg.hash_alg,
        tg.sig_type.as_deref(),
        tg.salt_len,
        tg.mask_function.as_deref(),
    ) else {
        return Ok(None);
    };

    let stride = min(skip_stride, tg.tests.len());
    let offset = if stride > 0 { start_offset % stride } else { 0 };
    log::info!("Tests options: skip_stride: {}, offset: {}", stride, offset);

    for tc in &tg.tests {
        if stride > 0 && (tc.tc_id % stride) != offset {
            continue;
        }

        log::info!("tc_id: {}", tc.tc_id);

        if algorithm.contains("sigVer") || algorithm == "RSA" {
            result_cases.push(run_rsa_verify_case(
                timeout,
                spi_console,
                tg,
                tc,
                padding,
                hashing,
            )?);
        } else {
            return Err(std::io::Error::other(format!(
                "Algorithm {} not implemented in harness",
                algorithm
            ))
            .into());
        }
    }
    Ok(Some(RsaResultGroup {
        tg_id: tg.tg_id,
        tests: result_cases,
    }))
}

pub fn run_rsa_vector_set(
    timeout: Duration,
    spi_console: &SpiConsoleDevice,
    vs: &RsaTestVectorSet,
    skip_stride_arg: usize,
    seed_arg: Option<u64>,
) -> Result<RsaResultVectorSet> {
    log::info!("vs_id: {}", vs.vs_id);

    let seed = seed_arg.unwrap_or_else(rand::random::<u64>);
    log::info!("Using seed {}", seed);

    let mut drng = ChaCha8Rng::seed_from_u64(seed);
    let (skip_stride, start_offset) = match (drng.next_u32() as usize).checked_rem(skip_stride_arg)
    {
        Some(offset) => (skip_stride_arg, offset),
        None => (1usize, 0usize),
    };

    let mut result_groups = Vec::with_capacity(vs.test_groups.len());

    for tg in &vs.test_groups {
        result_groups.extend(run_rsa_group(
            timeout,
            spi_console,
            &vs.algorithm,
            tg,
            skip_stride,
            start_offset,
        )?);
    }

    Ok(RsaResultVectorSet {
        vs_id: vs.vs_id,
        algorithm: vs.algorithm.clone(),
        mode: vs.mode.clone(),
        revision: vs.revision.clone(),
        is_sample: vs.is_sample,
        test_groups: result_groups,
    })
}

// Signature Generation

// Runs key generation on the device
fn run_rsa_keygen(
    timeout: Duration,
    spi_console: &SpiConsoleDevice,
    security_level: usize,
    padding: usize,
) -> Result<(Vec<u8>, Vec<u8>, u32)> {
    CryptotestCommand::Rsa.send(spi_console)?;
    RsaSubcommand::RsaKeygen.send(spi_console)?;

    CryptotestRsaKeygen {
        security_level,
        padding,
    }
    .send(spi_console)?;

    let resp = CryptotestRsaKeygenResp::recv(spi_console, timeout, false, false)?;

    // Convert to little-endian.
    let n_le = resp.n.as_slice()[..resp.n_len].to_vec();
    let d_le = resp.d.as_slice()[..resp.d_len].to_vec();

    Ok((n_le, d_le, resp.e))
}

// Signs `tc.message` with the provided key, verifies the resulting signature,
// and returns the test result case with the signature.
#[allow(clippy::too_many_arguments)]
fn run_rsa_sign_case(
    timeout: Duration,
    spi_console: &SpiConsoleDevice,
    security_level: usize,
    padding: usize,
    hashing: usize,
    n_le: &[u8],
    d_le: &[u8],
    e: u32,
    tc: &RsaSignGenTestCase,
) -> Result<RsaSignGenResultCase> {
    let msg = Vec::<u8>::from_hex(&tc.message)?;

    let mut n_array = arrayvec::ArrayVec::<u8, RSA_MAX_BYTES>::new();
    n_array.try_extend_from_slice(n_le)?;

    let mut d_array = arrayvec::ArrayVec::<u8, RSA_MAX_BYTES>::new();
    d_array.try_extend_from_slice(d_le)?;

    let mut msg_array = arrayvec::ArrayVec::<u8, RSA_MAX_MSG_BYTES>::new();
    msg_array.try_extend_from_slice(&msg)?;

    let label_array = arrayvec::ArrayVec::<u8, RSA_MAX_MSG_BYTES>::new();

    CryptotestCommand::Rsa.send(spi_console)?;
    RsaSubcommand::RsaHashSignVerify.send(spi_console)?;

    CryptotestRsaSign {
        msg: msg_array.clone(),
        msg_len: msg.len(),
        e,
        d: d_array,
        n: n_array.clone(),
        security_level,
        label: label_array,
        label_len: 0,
        hashing,
        padding,
    }
    .send(spi_console)?;

    let sign_resp = CryptotestRsaSignResp::recv(spi_console, timeout, false, false)?;

    let sig_len = sign_resp.signature_len;
    let sig_le = sign_resp.signature.as_slice()[..sig_len].to_vec();

    // Verify the signature we just produced.
    let mut sig_array = arrayvec::ArrayVec::<u8, RSA_MAX_MSG_BYTES>::new();
    sig_array.try_extend_from_slice(&sig_le)?;

    CryptotestCommand::Rsa.send(spi_console)?;
    RsaSubcommand::RsaHashVerify.send(spi_console)?;

    CryptotestRsaVerify {
        msg: msg_array,
        msg_len: msg.len(),
        e,
        n: n_array,
        security_level,
        sig: sig_array,
        sig_len,
        hashing,
        padding,
    }
    .send(spi_console)?;

    let verify_resp = CryptotestRsaVerifyResp::recv(spi_console, timeout, false, false)?;

    if !verify_resp.result {
        return Err(std::io::Error::other(format!(
            "Sign-then-verify failed for tc_id {}",
            tc.tc_id
        ))
        .into());
    }

    // ACVP output uses big-endian hex for the signature.
    let mut sig_be = sig_le;
    sig_be.reverse();

    Ok(RsaSignGenResultCase {
        tc_id: tc.tc_id,
        signature: hex::encode_upper(&sig_be),
    })
}

fn run_rsa_siggen_group(
    timeout: Duration,
    spi_console: &SpiConsoleDevice,
    tg: &RsaSignGenTestGroup,
    skip_stride: usize,
    start_offset: usize,
) -> Result<Option<RsaSignGenResultGroup>> {
    log::info!("tg_id: {}", tg.tg_id);

    let Some((hashing, padding)) = group_params(
        tg.tg_id,
        &tg.hash_alg,
        tg.sig_type.as_deref(),
        tg.salt_len,
        tg.mask_function.as_deref(),
    ) else {
        return Ok(None);
    };

    // One key generation per group; all test cases in the group reuse the key.
    let (n_le, d_le, e) = run_rsa_keygen(timeout, spi_console, tg.modulo, padding)?;

    // Convert n and e to big-endian hex for the ACVP result.
    let mut n_be = n_le.clone();
    n_be.reverse();
    let n_hex = hex::encode_upper(&n_be);
    let e_hex = u32_to_be_hex(e);

    let stride = min(skip_stride, tg.tests.len());
    let offset = if stride > 0 { start_offset % stride } else { 0 };
    log::info!("Tests options: skip_stride: {}, offset: {}", stride, offset);

    let mut result_cases = Vec::new();
    for tc in &tg.tests {
        if stride > 0 && (tc.tc_id % stride) != offset {
            continue;
        }

        log::info!("tc_id: {}", tc.tc_id);

        result_cases.push(run_rsa_sign_case(
            timeout,
            spi_console,
            tg.modulo,
            padding,
            hashing,
            &n_le,
            &d_le,
            e,
            tc,
        )?);
    }

    Ok(Some(RsaSignGenResultGroup {
        tg_id: tg.tg_id,
        n: n_hex,
        e: e_hex,
        tests: result_cases,
    }))
}

// RSA Key Generation (ACVP keyGen mode)

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
struct RsaKeyGenTestCase {
    tc_id: usize,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
struct RsaKeyGenTestGroup {
    tg_id: usize,
    modulo: usize,
    tests: Vec<RsaKeyGenTestCase>,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct RsaKeyGenTestVectorSet {
    vs_id: usize,
    algorithm: String,
    mode: String,
    revision: String,
    #[serde(default)]
    is_sample: bool,
    test_groups: Vec<RsaKeyGenTestGroup>,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct RsaKeyGenResultCase {
    pub tc_id: usize,
    pub e: String,
    pub p: String,
    pub q: String,
    pub n: String,
    pub d: String,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct RsaKeyGenResultGroup {
    pub tg_id: usize,
    pub tests: Vec<RsaKeyGenResultCase>,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct RsaKeyGenResultVectorSet {
    pub vs_id: usize,
    pub algorithm: String,
    pub mode: String,
    pub revision: String,
    #[serde(default)]
    pub is_sample: bool,
    pub test_groups: Vec<RsaKeyGenResultGroup>,
}

fn biguint_gcd(mut a: BigUint, mut b: BigUint) -> BigUint {
    let zero = BigUint::from(0u32);
    while b != zero {
        let r = &a % &b;
        a = b;
        b = r;
    }
    a
}

fn biguint_to_fixed_be(val: &BigUint, len: usize) -> Result<Vec<u8>> {
    let raw = val.to_bytes_be();
    if raw.len() > len {
        return Err(std::io::Error::other(format!(
            "BigUint length {} exceeds expected {} bytes",
            raw.len(),
            len
        ))
        .into());
    }
    let mut out = vec![0u8; len];
    out[len - raw.len()..].copy_from_slice(&raw);
    Ok(out)
}

/// Recovers the unique RSA prime factors `(p, q)` from `(n, e, d)` using
/// NIST SP 800-56B Rev 2, Appendix C.1, returning big-endian byte arrays of
/// length `n_le.len() / 2` with `p >= q`.
fn recover_rsa_primes(n_le: &[u8], e: u32, d_le: &[u8]) -> Result<(Vec<u8>, Vec<u8>)> {
    let n = BigUint::from_bytes_le(n_le);
    let d = BigUint::from_bytes_le(d_le);
    let zero = BigUint::from(0u32);
    let one = BigUint::from(1u32);
    let two = BigUint::from(2u32);
    let n_minus_1 = &n - &one;

    // k = e * d - 1 = 2^t * r with r odd.
    let mut r = BigUint::from(e) * &d - &one;
    let mut t = 0usize;
    while (&r & &one) == zero {
        r >>= 1;
        t += 1;
    }
    if t == 0 {
        return Err(std::io::Error::other("Invalid RSA key: e*d - 1 is odd").into());
    }

    for g_u32 in 2u32..1000u32 {
        let g = BigUint::from(g_u32);
        let mut x = g.modpow(&r, &n);
        if x == one || x == n_minus_1 {
            continue;
        }
        for _ in 0..t {
            let y = x.modpow(&two, &n);
            if y == one {
                let p = biguint_gcd(&x - &one, n.clone());
                if p > one && p < n {
                    let q = &n / &p;
                    if &p * &q == n {
                        let prime_bytes = n_le.len() / 2;
                        let (hi, lo) = if p >= q { (p, q) } else { (q, p) };
                        return Ok((
                            biguint_to_fixed_be(&hi, prime_bytes)?,
                            biguint_to_fixed_be(&lo, prime_bytes)?,
                        ));
                    }
                }
                break;
            }
            if y == n_minus_1 {
                break;
            }
            x = y;
        }
    }

    Err(std::io::Error::other("Failed to recover RSA primes (p, q) from (n, e, d)").into())
}

fn run_rsa_keygen_acvp_case(
    timeout: Duration,
    spi_console: &SpiConsoleDevice,
    security_level: usize,
    tc: &RsaKeyGenTestCase,
) -> Result<RsaKeyGenResultCase> {
    // Use the approved `otcrypto_rsa_keygen` path (`RsaKeygen`) on device and
    // recover the unique prime factors (p, q) from (n, e, d) on the host.
    let (n_le, d_le, e) = run_rsa_keygen(timeout, spi_console, security_level, PADDING_PKCS)?;
    let (p_be, q_be) = recover_rsa_primes(&n_le, e, &d_le)?;

    // Convert n and d from little-endian to big-endian hex for ACVP output.
    let mut n_be = n_le;
    n_be.reverse();
    let mut d_be = d_le;
    d_be.reverse();

    Ok(RsaKeyGenResultCase {
        tc_id: tc.tc_id,
        e: u32_to_be_hex(e),
        p: hex::encode_upper(&p_be),
        q: hex::encode_upper(&q_be),
        n: hex::encode_upper(&n_be),
        d: hex::encode_upper(&d_be),
    })
}

fn run_rsa_keygen_acvp_group(
    timeout: Duration,
    spi_console: &SpiConsoleDevice,
    tg: &RsaKeyGenTestGroup,
) -> Result<RsaKeyGenResultGroup> {
    log::info!("tg_id: {}", tg.tg_id);
    let mut result_cases = Vec::new();
    for tc in &tg.tests {
        log::info!("tc_id: {}", tc.tc_id);
        result_cases.push(run_rsa_keygen_acvp_case(
            timeout,
            spi_console,
            tg.modulo,
            tc,
        )?);
    }
    Ok(RsaKeyGenResultGroup {
        tg_id: tg.tg_id,
        tests: result_cases,
    })
}

pub fn run_rsa_keygen_acvp_vector_set(
    timeout: Duration,
    spi_console: &SpiConsoleDevice,
    vs: &RsaKeyGenTestVectorSet,
) -> Result<RsaKeyGenResultVectorSet> {
    log::info!("vs_id: {}", vs.vs_id);
    let mut result_groups = Vec::new();
    for tg in &vs.test_groups {
        result_groups.push(run_rsa_keygen_acvp_group(timeout, spi_console, tg)?);
    }
    Ok(RsaKeyGenResultVectorSet {
        vs_id: vs.vs_id,
        algorithm: vs.algorithm.clone(),
        mode: vs.mode.clone(),
        revision: vs.revision.clone(),
        is_sample: false,
        test_groups: result_groups,
    })
}

pub fn run_rsa_siggen_vector_set(
    timeout: Duration,
    spi_console: &SpiConsoleDevice,
    vs: &RsaSignGenTestVectorSet,
    skip_stride_arg: usize,
    seed_arg: Option<u64>,
) -> Result<RsaSignGenResultVectorSet> {
    log::info!("vs_id: {}", vs.vs_id);

    let seed = seed_arg.unwrap_or_else(rand::random::<u64>);
    log::info!("Using seed {}", seed);

    let mut drng = ChaCha8Rng::seed_from_u64(seed);
    let (skip_stride, start_offset) = match (drng.next_u32() as usize).checked_rem(skip_stride_arg)
    {
        Some(offset) => (skip_stride_arg, offset),
        None => (1usize, 0usize),
    };

    let mut result_groups = Vec::with_capacity(vs.test_groups.len());
    for tg in &vs.test_groups {
        result_groups.extend(run_rsa_siggen_group(
            timeout,
            spi_console,
            tg,
            skip_stride,
            start_offset,
        )?);
    }

    Ok(RsaSignGenResultVectorSet {
        vs_id: vs.vs_id,
        algorithm: vs.algorithm.clone(),
        mode: vs.mode.clone(),
        revision: vs.revision.clone(),
        is_sample: vs.is_sample,
        test_groups: result_groups,
    })
}
