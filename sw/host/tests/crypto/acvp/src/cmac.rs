// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

use anyhow::Result;

use arrayvec::ArrayVec;
use hex::FromHex;
use rand::RngCore;
use rand::SeedableRng;
use rand_chacha::ChaCha8Rng;
use serde::{Deserialize, Serialize};
use std::cmp::min;
use std::time::Duration;

use cryptotest_commands::cmac_commands::{
    CryptotestCmacAck, CryptotestCmacChunk, CryptotestCmacOutput, CryptotestCmacRequest,
};
use cryptotest_commands::commands::CryptotestCommand;

use opentitanlib::console::spi::SpiConsoleDevice;
use opentitanlib::test_utils::rpc::{ConsoleRecv, ConsoleSend};

// NIST ACVP JSON schema definitions
// Test vectors: https://pages.nist.gov/ACVP/draft-fussell-acvp-mac.html#name-cmac-test-vectors
// Test results: https://pages.nist.gov/ACVP/draft-fussell-acvp-mac.html#name-cmac-test-vector-responses

/// Must match CMAC_CMD_MAX_CHUNK_BYTES in cmac_commands.h.
const CMAC_CHUNK_BYTES: usize = 1024;

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
struct CmacTestCase {
    tc_id: usize,
    key: String,
    #[serde(alias = "msg")]
    message: String,
    #[serde(default)]
    mac: Option<String>,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
struct CmacTestGroup {
    tg_id: usize,
    test_type: String,
    direction: String,
    key_len: usize,
    msg_len: usize,
    mac_len: usize,
    tests: Vec<CmacTestCase>,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct CmacTestVectorSet {
    vs_id: usize,
    algorithm: String,
    revision: String,
    #[serde(default)]
    is_sample: bool,
    test_groups: Vec<CmacTestGroup>,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct CmacResultCase {
    pub tc_id: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub mac: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub test_passed: Option<bool>,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct CmacResultGroup {
    pub tg_id: usize,
    pub tests: Vec<CmacResultCase>,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct CmacResultVectorSet {
    pub vs_id: usize,
    pub algorithm: String,
    pub revision: String,
    #[serde(default)]
    pub is_sample: bool,
    pub test_groups: Vec<CmacResultGroup>,
}

fn run_cmac_case(
    timeout: Duration,
    spi_console: &SpiConsoleDevice,
    tg: &CmacTestGroup,
    tc: &CmacTestCase,
) -> Result<CmacResultCase> {
    log::info!("tc_id: {}", tc.tc_id);
    let key = Vec::<u8>::from_hex(tc.key.as_bytes())?;
    let msg = Vec::<u8>::from_hex(tc.message.as_bytes())?;
    let verify = match tg.direction.as_str() {
        "gen" => false,
        "ver" => true,
        d => anyhow::bail!("Unsupported CMAC direction: {d}"),
    };
    if !tg.mac_len.is_multiple_of(8) || !tg.msg_len.is_multiple_of(8) {
        anyhow::bail!("CMAC macLen/msgLen must be byte-aligned");
    }
    let tag_len = tg.mac_len / 8;
    let mut tag = ArrayVec::new();
    if verify {
        let mac = Vec::<u8>::from_hex(
            tc.mac
                .as_ref()
                .ok_or_else(|| anyhow::anyhow!("ver test missing 'mac'"))?
                .as_bytes(),
        )?;
        tag =
            ArrayVec::try_from(mac.as_slice()).map_err(|_| anyhow::anyhow!("CMAC mac too long"))?;
    }

    CryptotestCommand::Cmac.send(spi_console)?;
    CryptotestCmacRequest {
        key: ArrayVec::try_from(key.as_slice())
            .map_err(|_| anyhow::anyhow!("CMAC key too long"))?,
        key_len: key.len(),
        msg_len: msg.len(),
        tag_len,
        verify,
        tag,
    }
    .send(spi_console)?;
    for chunk in msg.chunks(CMAC_CHUNK_BYTES) {
        CryptotestCmacChunk {
            data: ArrayVec::try_from(chunk).unwrap(),
            data_len: chunk.len(),
        }
        .send(spi_console)?;
        let _ = CryptotestCmacAck::recv(spi_console, timeout, true, false)?;
    }
    let out = CryptotestCmacOutput::recv(spi_console, timeout, false, false)?;

    Ok(if verify {
        CmacResultCase {
            tc_id: tc.tc_id,
            mac: None,
            test_passed: Some(out.tag_valid),
        }
    } else {
        CmacResultCase {
            tc_id: tc.tc_id,
            mac: Some(hex::encode_upper(&out.tag[..min(tag_len, out.tag_len)])),
            test_passed: None,
        }
    })
}

pub fn run_cmac_vector_set(
    timeout: Duration,
    spi_console: &SpiConsoleDevice,
    vs: &CmacTestVectorSet,
    skip_stride_arg: usize,
    seed_arg: Option<u64>,
) -> Result<CmacResultVectorSet> {
    log::info!("vs_id: {}", vs.vs_id);
    if vs.algorithm != "CMAC-AES" {
        anyhow::bail!("Unsupported CMAC algorithm: {}", vs.algorithm);
    }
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
        log::info!("tg_id: {}", tg.tg_id);
        let stride = min(skip_stride, tg.tests.len());
        let offset = if stride > 0 { start_offset % stride } else { 0 };
        let mut tests = Vec::new();
        for tc in &tg.tests {
            if stride > 0 && (tc.tc_id % stride) != offset {
                continue;
            }
            tests.push(run_cmac_case(timeout, spi_console, tg, tc)?);
        }
        result_groups.push(CmacResultGroup {
            tg_id: tg.tg_id,
            tests,
        });
    }
    Ok(CmacResultVectorSet {
        vs_id: vs.vs_id,
        algorithm: vs.algorithm.clone(),
        revision: vs.revision.clone(),
        is_sample: vs.is_sample,
        test_groups: result_groups,
    })
}
