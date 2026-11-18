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

use cryptotest_commands::commands::CryptotestCommand;
use cryptotest_commands::gmac_commands::{
    CryptotestGmacAck, CryptotestGmacChunk, CryptotestGmacOutput, CryptotestGmacRequest,
};

use opentitanlib::console::spi::SpiConsoleDevice;
use opentitanlib::test_utils::rpc::{ConsoleRecv, ConsoleSend};

// NIST ACVP JSON schema definitions (ACVP-AES-GMAC):
// https://pages.nist.gov/ACVP/draft-celi-acvp-symmetric.html
//
// Only external IV generation is supported. GMAC is GCM with an empty payload;
// encrypt returns `tag`, decrypt returns `testPassed`.

/// Must match GMAC_CMD_MAX_CHUNK_BYTES in gmac_commands.h.
const GMAC_CHUNK_BYTES: usize = 1024;

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
struct GmacTestCase {
    tc_id: usize,
    key: String,
    #[serde(default)]
    aad: String,
    iv: String,
    #[serde(default)]
    tag: Option<String>,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
struct GmacTestGroup {
    tg_id: usize,
    test_type: String,
    direction: String,
    key_len: usize,
    iv_len: usize,
    #[serde(default)]
    iv_gen: Option<String>,
    #[serde(default)]
    payload_len: usize,
    aad_len: usize,
    tag_len: usize,
    tests: Vec<GmacTestCase>,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct GmacTestVectorSet {
    vs_id: usize,
    algorithm: String,
    revision: String,
    #[serde(default)]
    is_sample: bool,
    test_groups: Vec<GmacTestGroup>,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct GmacResultCase {
    pub tc_id: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub tag: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub test_passed: Option<bool>,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct GmacResultGroup {
    pub tg_id: usize,
    pub tests: Vec<GmacResultCase>,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct GmacResultVectorSet {
    pub vs_id: usize,
    pub algorithm: String,
    pub revision: String,
    #[serde(default)]
    pub is_sample: bool,
    pub test_groups: Vec<GmacResultGroup>,
}

fn run_gmac_case(
    timeout: Duration,
    spi_console: &SpiConsoleDevice,
    tg: &GmacTestGroup,
    tc: &GmacTestCase,
) -> Result<GmacResultCase> {
    log::info!("tc_id: {}", tc.tc_id);
    let encrypt = match tg.direction.as_str() {
        "encrypt" => true,
        "decrypt" => false,
        d => anyhow::bail!("Unsupported GMAC direction: {d}"),
    };
    if !tg.tag_len.is_multiple_of(8) || !tg.aad_len.is_multiple_of(8) {
        anyhow::bail!("GMAC tagLen/aadLen must be byte-aligned");
    }
    let key = Vec::<u8>::from_hex(tc.key.as_bytes())?;
    let iv = Vec::<u8>::from_hex(tc.iv.as_bytes())?;
    let aad = Vec::<u8>::from_hex(tc.aad.as_bytes())?;
    let tag_len = tg.tag_len / 8;
    let mut tag = ArrayVec::new();
    if !encrypt {
        let t = Vec::<u8>::from_hex(
            tc.tag
                .as_ref()
                .ok_or_else(|| anyhow::anyhow!("decrypt test missing 'tag'"))?
                .as_bytes(),
        )?;
        tag = ArrayVec::try_from(t.as_slice()).map_err(|_| anyhow::anyhow!("GMAC tag too long"))?;
    }

    CryptotestCommand::Gmac.send(spi_console)?;
    CryptotestGmacRequest {
        encrypt,
        key: ArrayVec::try_from(key.as_slice())
            .map_err(|_| anyhow::anyhow!("GMAC key too long"))?,
        key_len: key.len(),
        iv: ArrayVec::try_from(iv.as_slice()).map_err(|_| anyhow::anyhow!("GMAC IV too long"))?,
        iv_len: iv.len(),
        aad_len: aad.len(),
        tag,
        tag_len,
    }
    .send(spi_console)?;
    for chunk in aad.chunks(GMAC_CHUNK_BYTES) {
        CryptotestGmacChunk {
            data: ArrayVec::try_from(chunk).unwrap(),
            data_len: chunk.len(),
        }
        .send(spi_console)?;
        let _ = CryptotestGmacAck::recv(spi_console, timeout, true, false)?;
    }
    let out = CryptotestGmacOutput::recv(spi_console, timeout, false, false)?;

    Ok(if encrypt {
        GmacResultCase {
            tc_id: tc.tc_id,
            tag: Some(hex::encode_upper(&out.tag[..min(tag_len, out.tag_len)])),
            test_passed: None,
        }
    } else {
        GmacResultCase {
            tc_id: tc.tc_id,
            tag: None,
            test_passed: Some(out.tag_valid),
        }
    })
}

pub fn run_gmac_vector_set(
    timeout: Duration,
    spi_console: &SpiConsoleDevice,
    vs: &GmacTestVectorSet,
    skip_stride_arg: usize,
    seed_arg: Option<u64>,
) -> Result<GmacResultVectorSet> {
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
        log::info!("tg_id: {}", tg.tg_id);
        if tg.payload_len != 0 {
            anyhow::bail!("GMAC group {} has non-zero payloadLen", tg.tg_id);
        }
        if let Some(iv_gen) = &tg.iv_gen
            && iv_gen != "external"
        {
            anyhow::bail!("GMAC ivGen {iv_gen} not supported");
        }
        let stride = min(skip_stride, tg.tests.len());
        let offset = if stride > 0 { start_offset % stride } else { 0 };
        let mut tests = Vec::new();
        for tc in &tg.tests {
            if stride > 0 && (tc.tc_id % stride) != offset {
                continue;
            }
            tests.push(run_gmac_case(timeout, spi_console, tg, tc)?);
        }
        result_groups.push(GmacResultGroup {
            tg_id: tg.tg_id,
            tests,
        });
    }
    Ok(GmacResultVectorSet {
        vs_id: vs.vs_id,
        algorithm: vs.algorithm.clone(),
        revision: vs.revision.clone(),
        is_sample: vs.is_sample,
        test_groups: result_groups,
    })
}
