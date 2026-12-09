// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

use anyhow::Result;
use arrayvec::ArrayVec;
use hex::FromHex;
use serde::{Deserialize, Serialize};
use std::cmp::min;
use std::time::Duration;

use cryptotest_commands::commands::CryptotestCommand;
use cryptotest_commands::ed25519_commands::{
    CryptotestEd25519KeygenResp, CryptotestEd25519Message, CryptotestEd25519Operation,
    CryptotestEd25519PrivateKey, CryptotestEd25519PublicKey, CryptotestEd25519SignMode,
    CryptotestEd25519SignResp, CryptotestEd25519Signature, CryptotestEd25519VerifyOutput,
};

use opentitanlib::console::spi::SpiConsoleDevice;
use opentitanlib::test_utils::rpc::{ConsoleRecv, ConsoleSend};
use rand::RngCore;
use rand::SeedableRng;
use rand_chacha::ChaCha8Rng;

const ED25519_PRIVATE_KEY_BYTES: usize = 32;
const ED25519_PUBLIC_KEY_BYTES: usize = 32;

// sigVer test case - all three payload fields are required.
// Making them non-optional lets serde distinguish sigVer vectors (which have
// all three) from sigGen vectors (which have only `message`).

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
struct EddsaTestCase {
    tc_id: usize,
    message: String,
    q: String,
    signature: String,
    #[serde(default)]
    context: Option<String>,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
struct EddsaTestGroup {
    tg_id: usize,
    test_type: String,
    curve: String,
    pre_hash: bool,
    tests: Vec<EddsaTestCase>,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct EddsaTestVectorSet {
    vs_id: usize,
    algorithm: String,
    mode: String,
    revision: String,
    #[serde(default)]
    is_sample: bool,
    test_groups: Vec<EddsaTestGroup>,
}

// sigGen test case - only `message` is present in the input vectors.

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
struct EddsaSignGenTestCase {
    tc_id: usize,
    message: String,
    #[serde(default)]
    context: Option<String>,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
struct EddsaSignGenTestGroup {
    tg_id: usize,
    test_type: String,
    curve: String,
    pre_hash: bool,
    tests: Vec<EddsaSignGenTestCase>,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct EddsaSignGenTestVectorSet {
    vs_id: usize,
    algorithm: String,
    mode: String,
    revision: String,
    #[serde(default)]
    is_sample: bool,
    test_groups: Vec<EddsaSignGenTestGroup>,
}

// sigVer result structs

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct EddsaResultCase {
    pub tc_id: usize,
    pub test_passed: bool,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct EddsaResultGroup {
    pub tg_id: usize,
    pub tests: Vec<EddsaResultCase>,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct EddsaResultVectorSet {
    pub vs_id: usize,
    pub algorithm: String,
    pub mode: String,
    pub revision: String,
    #[serde(default)]
    pub is_sample: bool,
    pub test_groups: Vec<EddsaResultGroup>,
}

// sigGen result structs

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct EddsaSignGenResultCase {
    pub tc_id: usize,
    pub signature: String,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct EddsaSignGenResultGroup {
    pub tg_id: usize,
    pub q: String,
    pub tests: Vec<EddsaSignGenResultCase>,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct EddsaSignGenResultVectorSet {
    pub vs_id: usize,
    pub algorithm: String,
    pub mode: String,
    pub revision: String,
    #[serde(default)]
    pub is_sample: bool,
    pub test_groups: Vec<EddsaSignGenResultGroup>,
}

// Signature Verification

// Selects the device EdDSA mode for a test case.
//
// preHash = false -> pure Ed25519 (RFC 8032 5.1, no dom2 prefix).
// preHash = true  -> Ed25519ph (RFC 8032 5.1 with PH = SHA-512 and
//                    dom2(1, context)). The device computes SHA-512(M) itself
//                    (otcrypto HashEddsa mode); the host sends the raw message.
//
// The cryptolib only implements an empty context: HashEddsa hard-codes
// dom2(1, "") and pure Ed25519 has no context (Ed25519ctx is not provided).
// Test cases with a non-empty context are therefore rejected.
fn eddsa_sign_mode(
    pre_hash: bool,
    tc_id: usize,
    context: &Option<String>,
) -> Result<CryptotestEd25519SignMode> {
    if context.as_deref().is_some_and(|c| !c.is_empty()) {
        return Err(std::io::Error::other(format!(
            "tc_id {}: non-empty EdDSA context is not supported by the cryptolib",
            tc_id
        ))
        .into());
    }
    Ok(if pre_hash {
        CryptotestEd25519SignMode::HashEddsa
    } else {
        CryptotestEd25519SignMode::Eddsa
    })
}

fn run_eddsa_verify_case(
    timeout: Duration,
    spi_console: &SpiConsoleDevice,
    pre_hash: bool,
    tc: &EddsaTestCase,
) -> Result<EddsaResultCase> {
    let sign_mode = eddsa_sign_mode(pre_hash, tc.tc_id, &tc.context)?;
    let msg = Vec::<u8>::from_hex(&tc.message)?;
    let q = Vec::<u8>::from_hex(&tc.q)?;
    let sig = Vec::<u8>::from_hex(&tc.signature)?;

    CryptotestCommand::Ed25519.send(spi_console)?;
    CryptotestEd25519Operation::Verify.send(spi_console)?;
    sign_mode.send(spi_console)?;

    CryptotestEd25519Message {
        input: ArrayVec::try_from(msg.as_slice())
            .map_err(|_| std::io::Error::other("Ed25519 message too large"))?,
        input_len: msg.len(),
    }
    .send(spi_console)?;

    CryptotestEd25519Signature {
        signature: ArrayVec::try_from(sig.as_slice())
            .map_err(|_| std::io::Error::other("Ed25519 signature unexpected length"))?,
        signature_len: sig.len(),
    }
    .send(spi_console)?;

    CryptotestEd25519PublicKey {
        public_key: ArrayVec::try_from(q.as_slice())
            .map_err(|_| std::io::Error::other("Ed25519 public key unexpected length"))?,
        public_key_len: q.len(),
    }
    .send(spi_console)?;

    // Private key is unused for verify; send empty shares.
    CryptotestEd25519PrivateKey {
        d0: ArrayVec::new(),
        d0_len: 0,
        d1: ArrayVec::new(),
        d1_len: 0,
    }
    .send(spi_console)?;

    let output = CryptotestEd25519VerifyOutput::recv(spi_console, timeout, false, false)?;
    let test_passed = match output {
        CryptotestEd25519VerifyOutput::Success => true,
        CryptotestEd25519VerifyOutput::Failure => false,
        CryptotestEd25519VerifyOutput::IntValue(v) => {
            return Err(std::io::Error::other(format!(
                "Unexpected Ed25519 verify output value: {}",
                v
            ))
            .into());
        }
    };

    Ok(EddsaResultCase {
        tc_id: tc.tc_id,
        test_passed,
    })
}

fn run_eddsa_group(
    timeout: Duration,
    spi_console: &SpiConsoleDevice,
    tg: &EddsaTestGroup,
    skip_stride: usize,
    start_offset: usize,
) -> Result<Option<EddsaResultGroup>> {
    log::info!("tg_id: {} (preHash: {})", tg.tg_id, tg.pre_hash);

    let stride = min(skip_stride, tg.tests.len());
    let offset = if stride > 0 { start_offset % stride } else { 0 };
    log::info!("Tests options: skip_stride: {}, offset: {}", stride, offset);

    let mut result_cases = Vec::new();
    for tc in &tg.tests {
        if stride > 0 && (tc.tc_id % stride) != offset {
            continue;
        }
        log::info!("tc_id: {}", tc.tc_id);
        result_cases.push(run_eddsa_verify_case(
            timeout,
            spi_console,
            tg.pre_hash,
            tc,
        )?);
    }

    Ok(Some(EddsaResultGroup {
        tg_id: tg.tg_id,
        tests: result_cases,
    }))
}

pub fn run_eddsa_vector_set(
    timeout: Duration,
    spi_console: &SpiConsoleDevice,
    vs: &EddsaTestVectorSet,
    skip_stride_arg: usize,
    seed_arg: Option<u64>,
) -> Result<EddsaResultVectorSet> {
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
        result_groups.extend(run_eddsa_group(
            timeout,
            spi_console,
            tg,
            skip_stride,
            start_offset,
        )?);
    }

    Ok(EddsaResultVectorSet {
        vs_id: vs.vs_id,
        algorithm: vs.algorithm.clone(),
        mode: vs.mode.clone(),
        revision: vs.revision.clone(),
        is_sample: vs.is_sample,
        test_groups: result_groups,
    })
}

// Key Generation

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
struct EddsaKeygenTestCase {
    tc_id: usize,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
struct EddsaKeygenTestGroup {
    tg_id: usize,
    test_type: String,
    curve: String,
    tests: Vec<EddsaKeygenTestCase>,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct EddsaKeygenTestVectorSet {
    vs_id: usize,
    algorithm: String,
    mode: String,
    revision: String,
    #[serde(default)]
    is_sample: bool,
    test_groups: Vec<EddsaKeygenTestGroup>,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct EddsaKeygenResultCase {
    pub tc_id: usize,
    pub d: String,
    pub q: String,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct EddsaKeygenResultGroup {
    pub tg_id: usize,
    pub tests: Vec<EddsaKeygenResultCase>,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct EddsaKeygenResultVectorSet {
    pub vs_id: usize,
    pub algorithm: String,
    pub mode: String,
    pub revision: String,
    #[serde(default)]
    pub is_sample: bool,
    pub test_groups: Vec<EddsaKeygenResultGroup>,
}

fn run_eddsa_keygen_case(
    timeout: Duration,
    spi_console: &SpiConsoleDevice,
    tc: &EddsaKeygenTestCase,
) -> Result<EddsaKeygenResultCase> {
    CryptotestCommand::Ed25519.send(spi_console)?;
    CryptotestEd25519Operation::KeyGen.send(spi_console)?;

    let resp = CryptotestEd25519KeygenResp::recv(spi_console, timeout, false, false)?;

    let d_bytes = resp.d.as_slice()[..resp.d_len].to_vec();
    let q_bytes = resp.q.as_slice()[..resp.q_len].to_vec();

    Ok(EddsaKeygenResultCase {
        tc_id: tc.tc_id,
        d: hex::encode_upper(&d_bytes),
        q: hex::encode_upper(&q_bytes),
    })
}

fn run_eddsa_keygen_group(
    timeout: Duration,
    spi_console: &SpiConsoleDevice,
    tg: &EddsaKeygenTestGroup,
) -> Result<EddsaKeygenResultGroup> {
    log::info!("tg_id: {}", tg.tg_id);

    let mut result_cases = Vec::new();
    for tc in &tg.tests {
        log::info!("tc_id: {}", tc.tc_id);
        result_cases.push(run_eddsa_keygen_case(timeout, spi_console, tc)?);
    }

    Ok(EddsaKeygenResultGroup {
        tg_id: tg.tg_id,
        tests: result_cases,
    })
}

pub fn run_eddsa_keygen_vector_set(
    timeout: Duration,
    spi_console: &SpiConsoleDevice,
    vs: &EddsaKeygenTestVectorSet,
) -> Result<EddsaKeygenResultVectorSet> {
    log::info!("vs_id: {}", vs.vs_id);

    let mut result_groups = Vec::with_capacity(vs.test_groups.len());
    for tg in &vs.test_groups {
        result_groups.push(run_eddsa_keygen_group(timeout, spi_console, tg)?);
    }

    Ok(EddsaKeygenResultVectorSet {
        vs_id: vs.vs_id,
        algorithm: vs.algorithm.clone(),
        mode: vs.mode.clone(),
        revision: vs.revision.clone(),
        is_sample: vs.is_sample,
        test_groups: result_groups,
    })
}

// Signature Generation

// Signs `tc.message` using the provided 32-byte seed (sent as d0; d1 = zeros)
// and public key via `SignVerify` (`otcrypto_ed25519_sign_verify`).
fn run_eddsa_sign_case(
    timeout: Duration,
    spi_console: &SpiConsoleDevice,
    seed: &[u8; ED25519_PRIVATE_KEY_BYTES],
    pubkey: &[u8; ED25519_PUBLIC_KEY_BYTES],
    pre_hash: bool,
    tc: &EddsaSignGenTestCase,
) -> Result<EddsaSignGenResultCase> {
    let sign_mode = eddsa_sign_mode(pre_hash, tc.tc_id, &tc.context)?;
    let msg = Vec::<u8>::from_hex(&tc.message)?;

    CryptotestCommand::Ed25519.send(spi_console)?;
    CryptotestEd25519Operation::SignVerify.send(spi_console)?;
    sign_mode.send(spi_console)?;

    CryptotestEd25519Message {
        input: ArrayVec::try_from(msg.as_slice())
            .map_err(|_| std::io::Error::other("Ed25519 message too large"))?,
        input_len: msg.len(),
    }
    .send(spi_console)?;

    CryptotestEd25519PublicKey {
        public_key: ArrayVec::try_from(pubkey.as_slice())
            .map_err(|_| std::io::Error::other("Ed25519 public key too large"))?,
        public_key_len: pubkey.len(),
    }
    .send(spi_console)?;

    // Use the seed as d0; d1 = zeros so that the effective key equals the seed.
    CryptotestEd25519PrivateKey {
        d0: ArrayVec::try_from(seed.as_slice())
            .map_err(|_| std::io::Error::other("Ed25519 seed too large"))?,
        d0_len: seed.len(),
        d1: ArrayVec::new(),
        d1_len: 0,
    }
    .send(spi_console)?;

    let resp = CryptotestEd25519SignResp::recv(spi_console, timeout, false, false)?;

    let sig_len = resp.signature_len;
    let sig_bytes = resp.signature.as_slice()[..sig_len].to_vec();

    Ok(EddsaSignGenResultCase {
        tc_id: tc.tc_id,
        signature: hex::encode_upper(&sig_bytes),
    })
}

// Generates an Ed25519 key pair on the device (otcrypto_ed25519_keygen, seed
// drawn from the device DRBG) and returns `(seed, pubkey)`.
fn device_ed25519_keypair(
    timeout: Duration,
    spi_console: &SpiConsoleDevice,
) -> Result<(
    [u8; ED25519_PRIVATE_KEY_BYTES],
    [u8; ED25519_PUBLIC_KEY_BYTES],
)> {
    CryptotestCommand::Ed25519.send(spi_console)?;
    CryptotestEd25519Operation::KeyGen.send(spi_console)?;
    let resp = CryptotestEd25519KeygenResp::recv(spi_console, timeout, false, false)?;
    let seed: [u8; ED25519_PRIVATE_KEY_BYTES] = resp.d.as_slice()[..resp.d_len]
        .try_into()
        .map_err(|_| std::io::Error::other("Ed25519 keygen returned unexpected seed length"))?;
    let pubkey: [u8; ED25519_PUBLIC_KEY_BYTES] = resp.q.as_slice()[..resp.q_len]
        .try_into()
        .map_err(|_| std::io::Error::other("Ed25519 keygen returned unexpected key length"))?;
    Ok((seed, pubkey))
}

fn run_eddsa_siggen_group(
    timeout: Duration,
    spi_console: &SpiConsoleDevice,
    tg: &EddsaSignGenTestGroup,
    skip_stride: usize,
    start_offset: usize,
) -> Result<EddsaSignGenResultGroup> {
    log::info!("tg_id: {} (preHash: {})", tg.tg_id, tg.pre_hash);

    // Generate this group's key pair on the device.
    // All test cases within the group share the same key.
    let (seed, pubkey) = device_ed25519_keypair(timeout, spi_console)?;
    let q_hex = hex::encode_upper(&pubkey);

    let stride = min(skip_stride, tg.tests.len());
    let offset = if stride > 0 { start_offset % stride } else { 0 };
    log::info!("Tests options: skip_stride: {}, offset: {}", stride, offset);

    let mut result_cases = Vec::new();

    for tc in &tg.tests {
        if stride > 0 && (tc.tc_id % stride) != offset {
            continue;
        }
        log::info!("tc_id: {}", tc.tc_id);

        let case = run_eddsa_sign_case(timeout, spi_console, &seed, &pubkey, tg.pre_hash, tc)?;
        result_cases.push(case);
    }

    Ok(EddsaSignGenResultGroup {
        tg_id: tg.tg_id,
        q: q_hex,
        tests: result_cases,
    })
}

pub fn run_eddsa_siggen_vector_set(
    timeout: Duration,
    spi_console: &SpiConsoleDevice,
    vs: &EddsaSignGenTestVectorSet,
    skip_stride_arg: usize,
    seed_arg: Option<u64>,
) -> Result<EddsaSignGenResultVectorSet> {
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
        result_groups.push(run_eddsa_siggen_group(
            timeout,
            spi_console,
            tg,
            skip_stride,
            start_offset,
        )?);
    }

    Ok(EddsaSignGenResultVectorSet {
        vs_id: vs.vs_id,
        algorithm: vs.algorithm.clone(),
        mode: vs.mode.clone(),
        revision: vs.revision.clone(),
        is_sample: vs.is_sample,
        test_groups: result_groups,
    })
}
