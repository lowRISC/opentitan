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
use cryptotest_commands::sha_commands::{
    CryptotestShaInput, CryptotestShaMode, CryptotestShaOutput,
};
use cryptotest_commands::stream_commands::CryptotestStreamHashMode;

use crate::{mct, stream};

use opentitanlib::console::spi::SpiConsoleDevice;
use opentitanlib::test_utils::rpc::{ConsoleRecv, ConsoleSend};
use rand::RngCore;
use rand::SeedableRng;
use rand_chacha::ChaCha8Rng;

const SHA_CMD_MAX_MSG_BYTES: usize = 256;
const SHA_CMD_MAX_DIGEST_BYTES: usize = 256;

/// Returns the SHAKE variant (true for SHAKE-256) if `mode` is a SHAKE mode.
fn shake_variant(mode: &CryptotestShaMode) -> Option<bool> {
    match mode {
        CryptotestShaMode::SHAKE_128 => Some(false),
        CryptotestShaMode::SHAKE_256 => Some(true),
        _ => None,
    }
}

/// Returns why a test case cannot be run by the firmware, if anything.
fn unsupported_reason(mode: &CryptotestShaMode, tc: &ShaTestCase) -> Option<String> {
    if !tc.len.is_multiple_of(8) {
        return Some(format!("bit-oriented message (len {})", tc.len));
    }
    // Long SHA-2/SHA-3 messages are streamed. SHAKE messages and outputs beyond
    // the single-shot buffers are streamed up to the device-side buffer sizes.
    if shake_variant(mode).is_some() && tc.len / 8 > stream::STREAM_MAX_BUFFERED_HASH_BYTES {
        return Some(format!(
            "message ({} bytes) exceeds the firmware limit",
            tc.len / 8
        ));
    }
    match tc.out_len {
        Some(bits) if bits % 8 != 0 => Some(format!("bit-oriented outLen {bits}")),
        Some(bits) if bits / 8 > stream::STREAM_MAX_XOF_OUT_BYTES => Some(format!(
            "outLen ({} bytes) exceeds the firmware limit",
            bits / 8
        )),
        _ => None,
    }
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
struct ShaTestCase {
    tc_id: usize,
    len: usize,
    msg: String,
    // Present for SHAKE AFT; absent for fixed-length SHA2/SHA3.
    out_len: Option<usize>,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
struct ShaTestGroup {
    tg_id: usize,
    test_type: String,
    tests: Vec<ShaTestCase>,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct ShaTestVectorSet {
    vs_id: usize,
    algorithm: String,
    revision: String,
    #[serde(default)]
    is_sample: bool,
    test_groups: Vec<ShaTestGroup>,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct ShaResultCase {
    pub tc_id: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub md: Option<String>,
    // Present in SHAKE results (bits); absent for fixed-length SHA2/SHA3.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub out_len: Option<usize>,
    // Present for MCT test groups.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub results_array: Option<Vec<mct::ShaMctResult>>,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct ShaResultGroup {
    pub tg_id: usize,
    pub tests: Vec<ShaResultCase>,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct ShaResultVectorSet {
    pub vs_id: usize,
    pub algorithm: String,
    pub revision: String,
    #[serde(default)]
    pub is_sample: bool,
    pub test_groups: Vec<ShaResultGroup>,
}

/// Maps a fixed-length SHA mode to the streaming hash mode (None for SHAKE).
fn stream_hash_mode(mode: &CryptotestShaMode) -> Option<CryptotestStreamHashMode> {
    match mode {
        CryptotestShaMode::SHA2_256 => Some(CryptotestStreamHashMode::Sha256),
        CryptotestShaMode::SHA2_384 => Some(CryptotestStreamHashMode::Sha384),
        CryptotestShaMode::SHA2_512 => Some(CryptotestStreamHashMode::Sha512),
        CryptotestShaMode::SHA3_224 => Some(CryptotestStreamHashMode::Sha3_224),
        CryptotestShaMode::SHA3_256 => Some(CryptotestStreamHashMode::Sha3_256),
        CryptotestShaMode::SHA3_384 => Some(CryptotestStreamHashMode::Sha3_384),
        CryptotestShaMode::SHA3_512 => Some(CryptotestStreamHashMode::Sha3_512),
        _ => None,
    }
}

fn run_sha_case(
    timeout: Duration,
    spi_console: &SpiConsoleDevice,
    mode: &CryptotestShaMode,
    tc: &ShaTestCase,
) -> Result<ShaResultCase> {
    log::info!("tc_id: {}", tc.tc_id);

    // `len` is in bits; we only retain byte-aligned vectors so len/8 is exact.
    let msg_len_bytes = tc.len / 8;
    let msg_bytes: Vec<u8> = if msg_len_bytes == 0 {
        vec![]
    } else {
        let full = Vec::<u8>::from_hex(tc.msg.as_bytes())?;
        full[..msg_len_bytes].to_vec()
    };

    // Messages larger than the single-shot buffer use chunked transfer.
    if msg_bytes.len() > SHA_CMD_MAX_MSG_BYTES
        && let Some(stream_mode) = stream_hash_mode(mode)
    {
        let md = stream::hash(timeout, spi_console, stream_mode, &msg_bytes)?;
        return Ok(ShaResultCase {
            tc_id: tc.tc_id,
            md: Some(hex::encode_upper(&md)),
            out_len: tc.out_len,
            results_array: None,
        });
    }

    // `out_len` in the test case is in bits; convert to bytes.
    // Absent for fixed-length SHA2/SHA3 (firmware ignores the field); present for SHAKE AFT.
    let out_len_bytes = tc.out_len.map(|bits| bits / 8).unwrap_or(0);

    // SHAKE messages or outputs larger than the single-shot buffers use chunked
    // transfer in both directions.
    if let Some(is_shake256) = shake_variant(mode)
        && (msg_bytes.len() > SHA_CMD_MAX_MSG_BYTES || out_len_bytes > SHA_CMD_MAX_DIGEST_BYTES)
    {
        let md = stream::shake(timeout, spi_console, is_shake256, &msg_bytes, out_len_bytes)?;
        return Ok(ShaResultCase {
            tc_id: tc.tc_id,
            md: Some(hex::encode_upper(&md)),
            out_len: tc.out_len,
            results_array: None,
        });
    }

    CryptotestCommand::Sha.send(spi_console)?;
    mode.send(spi_console)?;

    let mut msg_arr: ArrayVec<u8, SHA_CMD_MAX_MSG_BYTES> = ArrayVec::new();
    msg_arr.try_extend_from_slice(&msg_bytes)?;

    CryptotestShaInput {
        msg: msg_arr,
        msg_len: msg_len_bytes as u32,
        out_len: out_len_bytes as u32,
    }
    .send(spi_console)?;

    let output = CryptotestShaOutput::recv(spi_console, timeout, false, false)?;
    let digest_len = output.digest_len as usize;
    let md = hex::encode_upper(&output.digest[..digest_len]);

    Ok(ShaResultCase {
        tc_id: tc.tc_id,
        md: Some(md),
        out_len: tc.out_len,
        results_array: None,
    })
}

fn run_sha_mct_case(
    timeout: Duration,
    spi_console: &SpiConsoleDevice,
    algorithm: &str,
    tc: &ShaTestCase,
) -> Result<ShaResultCase> {
    log::info!("tc_id: {} (MCT)", tc.tc_id);
    let seed = Vec::<u8>::from_hex(tc.msg.as_bytes())?;
    let start = std::time::Instant::now();
    let results = mct::run_sha_mct(timeout, spi_console, algorithm, &seed)?;
    log::info!("SHA MCT tc_id {} took {:?}", tc.tc_id, start.elapsed());
    Ok(ShaResultCase {
        tc_id: tc.tc_id,
        md: None,
        out_len: None,
        results_array: Some(results),
    })
}

fn run_sha_group(
    timeout: Duration,
    spi_console: &SpiConsoleDevice,
    algorithm: &str,
    mode: &CryptotestShaMode,
    tg: &ShaTestGroup,
    skip_stride: usize,
    start_offset: usize,
) -> Result<ShaResultGroup> {
    log::info!("tg_id: {}", tg.tg_id);
    let mut result_cases: Vec<ShaResultCase> = Vec::new();

    let stride = min(skip_stride, tg.tests.len());
    let offset = if stride > 0 { start_offset % stride } else { 0 };
    log::info!("Tests options: skip_stride: {}, offset: {}", stride, offset);

    for tc in &tg.tests {
        if stride > 0 && (tc.tc_id % stride) != offset {
            continue;
        }
        if let Some(reason) = unsupported_reason(mode, tc) {
            log::warn!("Skipping tc_id {}: {}", tc.tc_id, reason);
            continue;
        }
        if tg.test_type == "MCT" {
            result_cases.push(run_sha_mct_case(timeout, spi_console, algorithm, tc)?);
        } else {
            result_cases.push(run_sha_case(timeout, spi_console, mode, tc)?);
        }
    }

    Ok(ShaResultGroup {
        tg_id: tg.tg_id,
        tests: result_cases,
    })
}

pub fn run_sha_vector_set(
    timeout: Duration,
    spi_console: &SpiConsoleDevice,
    vs: &ShaTestVectorSet,
    skip_stride_arg: usize,
    seed_arg: Option<u64>,
) -> Result<ShaResultVectorSet> {
    log::info!("vs_id: {}", vs.vs_id);

    let seed = seed_arg.unwrap_or_else(rand::random::<u64>);
    log::info!("Using seed {}", seed);

    let mut drng = ChaCha8Rng::seed_from_u64(seed);
    let (skip_stride, start_offset) = match (drng.next_u32() as usize).checked_rem(skip_stride_arg)
    {
        Some(offset) => (skip_stride_arg, offset),
        None => (1usize, 0usize),
    };

    let mode = match vs.algorithm.as_str() {
        "SHA2-256" => CryptotestShaMode::SHA2_256,
        "SHA2-384" => CryptotestShaMode::SHA2_384,
        "SHA2-512" => CryptotestShaMode::SHA2_512,
        "SHA3-224" => CryptotestShaMode::SHA3_224,
        "SHA3-256" => CryptotestShaMode::SHA3_256,
        "SHA3-384" => CryptotestShaMode::SHA3_384,
        "SHA3-512" => CryptotestShaMode::SHA3_512,
        "SHAKE-128" => CryptotestShaMode::SHAKE_128,
        "SHAKE-256" => CryptotestShaMode::SHAKE_256,
        _ => anyhow::bail!("Unsupported SHA algorithm: {}", vs.algorithm),
    };

    let mut result_groups: Vec<ShaResultGroup> = Vec::with_capacity(vs.test_groups.len());
    for tg in &vs.test_groups {
        result_groups.push(run_sha_group(
            timeout,
            spi_console,
            &vs.algorithm,
            &mode,
            tg,
            skip_stride,
            start_offset,
        )?);
    }

    Ok(ShaResultVectorSet {
        vs_id: vs.vs_id,
        algorithm: vs.algorithm.clone(),
        revision: vs.revision.clone(),
        is_sample: vs.is_sample,
        test_groups: result_groups,
    })
}
