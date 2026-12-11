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

use cryptotest_commands::aes_kwp_commands::{CryptotestAesKwpOutput, CryptotestAesKwpRequest};
use cryptotest_commands::commands::CryptotestCommand;

use opentitanlib::console::spi::SpiConsoleDevice;
use opentitanlib::test_utils::rpc::{ConsoleRecv, ConsoleSend};

// NIST ACVP JSON schema definitions (ACVP-AES-KWP):
// https://pages.nist.gov/ACVP/draft-celi-acvp-symmetric.html
//
// encrypt -> {tcId, ct}; decrypt -> {tcId, pt} or {tcId, testPassed: false}.
// Only kwCipher "cipher" (forward AES) is supported.
//
// If the device rejects a test case (RESP_ERR, e.g. because the cryptolib KWP
// implementation does not support payloads of 8 bytes or less), the case is
// logged and omitted from the response so that the gap is visible instead of
// silently producing an answer.

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
struct KwpTestCase {
    tc_id: usize,
    key: String,
    #[serde(default)]
    pt: Option<String>,
    #[serde(default)]
    ct: Option<String>,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
struct KwpTestGroup {
    tg_id: usize,
    test_type: String,
    direction: String,
    key_len: usize,
    #[serde(default)]
    kw_cipher: Option<String>,
    payload_len: usize,
    tests: Vec<KwpTestCase>,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct KwpTestVectorSet {
    vs_id: usize,
    algorithm: String,
    revision: String,
    #[serde(default)]
    is_sample: bool,
    test_groups: Vec<KwpTestGroup>,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct KwpResultCase {
    pub tc_id: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub ct: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub pt: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub test_passed: Option<bool>,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct KwpResultGroup {
    pub tg_id: usize,
    pub tests: Vec<KwpResultCase>,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct KwpResultVectorSet {
    pub vs_id: usize,
    pub algorithm: String,
    pub revision: String,
    #[serde(default)]
    pub is_sample: bool,
    pub test_groups: Vec<KwpResultGroup>,
}

fn run_kwp_case(
    timeout: Duration,
    spi_console: &SpiConsoleDevice,
    encrypt: bool,
    tc: &KwpTestCase,
) -> Result<Option<KwpResultCase>> {
    log::info!("tc_id: {}", tc.tc_id);
    let key = Vec::<u8>::from_hex(tc.key.as_bytes())?;
    let input_hex = if encrypt { &tc.pt } else { &tc.ct };
    let input = Vec::<u8>::from_hex(
        input_hex
            .as_ref()
            .ok_or_else(|| anyhow::anyhow!("KWP test {} missing pt/ct", tc.tc_id))?
            .as_bytes(),
    )?;

    CryptotestCommand::AesKwp.send(spi_console)?;
    CryptotestAesKwpRequest {
        encrypt,
        key: ArrayVec::try_from(key.as_slice()).map_err(|_| anyhow::anyhow!("KWP key too long"))?,
        key_len: key.len(),
        input: ArrayVec::try_from(input.as_slice())
            .map_err(|_| anyhow::anyhow!("KWP input too long"))?,
        input_len: input.len(),
    }
    .send(spi_console)?;
    let out = match CryptotestAesKwpOutput::recv(spi_console, timeout, false, false) {
        Ok(out) => out,
        Err(e) => {
            log::warn!(
                "KWP tc_id {} ({} B input) rejected by device: {e}",
                tc.tc_id,
                input.len()
            );
            return Ok(None);
        }
    };
    let output = hex::encode_upper(&out.output[..min(out.output_len, out.output.len())]);
    Ok(Some(if encrypt {
        KwpResultCase {
            tc_id: tc.tc_id,
            ct: Some(output),
            pt: None,
            test_passed: None,
        }
    } else if out.success {
        KwpResultCase {
            tc_id: tc.tc_id,
            ct: None,
            pt: Some(output),
            test_passed: None,
        }
    } else {
        KwpResultCase {
            tc_id: tc.tc_id,
            ct: None,
            pt: None,
            test_passed: Some(false),
        }
    }))
}

pub fn run_kwp_vector_set(
    timeout: Duration,
    spi_console: &SpiConsoleDevice,
    vs: &KwpTestVectorSet,
    skip_stride_arg: usize,
    seed_arg: Option<u64>,
) -> Result<KwpResultVectorSet> {
    log::info!("vs_id: {}", vs.vs_id);
    let seed = seed_arg.unwrap_or_else(rand::random::<u64>);
    log::info!("Using seed {}", seed);
    let mut drng = ChaCha8Rng::seed_from_u64(seed);
    let (skip_stride, start_offset) = match (drng.next_u32() as usize).checked_rem(skip_stride_arg)
    {
        Some(offset) => (skip_stride_arg, offset),
        None => (1usize, 0usize),
    };

    let mut rejected = 0usize;
    let mut result_groups = Vec::with_capacity(vs.test_groups.len());
    for tg in &vs.test_groups {
        log::info!("tg_id: {}", tg.tg_id);
        if let Some(c) = &tg.kw_cipher
            && c != "cipher"
        {
            anyhow::bail!("KWP kwCipher {c} not supported");
        }
        let encrypt = match tg.direction.as_str() {
            "encrypt" => true,
            "decrypt" => false,
            d => anyhow::bail!("Unsupported KWP direction: {d}"),
        };
        let stride = min(skip_stride, tg.tests.len());
        let offset = if stride > 0 { start_offset % stride } else { 0 };
        let mut tests = Vec::new();
        for tc in &tg.tests {
            if stride > 0 && (tc.tc_id % stride) != offset {
                continue;
            }
            match run_kwp_case(timeout, spi_console, encrypt, tc)? {
                Some(r) => tests.push(r),
                None => rejected += 1,
            }
        }
        result_groups.push(KwpResultGroup {
            tg_id: tg.tg_id,
            tests,
        });
    }
    if rejected > 0 {
        log::warn!("KWP: {rejected} test case(s) rejected by the device and omitted");
    }
    Ok(KwpResultVectorSet {
        vs_id: vs.vs_id,
        algorithm: vs.algorithm.clone(),
        revision: vs.revision.clone(),
        is_sample: vs.is_sample,
        test_groups: result_groups,
    })
}
