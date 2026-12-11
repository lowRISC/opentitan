// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

use anyhow::{Result, bail};

use arrayvec::ArrayVec;
use hex::FromHex;
use serde::{Deserialize, Serialize};
use std::cmp::min;
use std::time::Duration;

use cryptotest_commands::commands::CryptotestCommand;
use cryptotest_commands::drbg_commands::{CryptotestDrbgInput, CryptotestDrbgOutput};

use opentitanlib::console::spi::SpiConsoleDevice;
use opentitanlib::test_utils::rpc::{ConsoleRecv, ConsoleSend};
use rand::RngCore;
use rand::SeedableRng;
use rand_chacha::ChaCha8Rng;

// NIST ACVP JSON schema definitions
// Test vectors: https://pages.nist.gov/ACVP/draft-vassilev-acvp-drbg.html#name-test-vectors
// Test results: https://pages.nist.gov/ACVP/draft-vassilev-acvp-drbg.html#name-test-vector-responses
//
// Only the CSRNG-backed `ctrDRBG` (AES-256, no derivation function, no
// prediction resistance) is supported. The device performs all DRBG
// operations; the host only forwards the ACVP inputs (MSB-first byte strings)
// and relays the device output.

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
struct DrbgOtherInput {
    intended_use: String,
    additional_input: String,
    entropy_input: String,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
struct DrbgTestCase {
    tc_id: usize,
    entropy_input: String,
    #[serde(default)]
    nonce: String,
    #[serde(default)]
    perso_string: String,
    other_input: Vec<DrbgOtherInput>,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
struct DrbgTestGroup {
    tg_id: usize,
    test_type: String,
    der_func: bool,
    re_seed: bool,
    pred_resistance: bool,
    entropy_input_len: usize,
    nonce_len: usize,
    perso_string_len: usize,
    additional_input_len: usize,
    returned_bits_len: usize,
    mode: String,
    tests: Vec<DrbgTestCase>,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct DrbgTestVectorSet {
    vs_id: usize,
    algorithm: String,
    revision: String,
    #[serde(default)]
    is_sample: bool,
    test_groups: Vec<DrbgTestGroup>,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct DrbgResultCase {
    pub tc_id: usize,
    pub returned_bits: String,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct DrbgResultGroup {
    pub tg_id: usize,
    pub tests: Vec<DrbgResultCase>,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct DrbgResultVectorSet {
    pub vs_id: usize,
    pub algorithm: String,
    pub revision: String,
    #[serde(default)]
    pub is_sample: bool,
    pub test_groups: Vec<DrbgResultGroup>,
}

fn to_array<const N: usize>(name: &str, hex_str: &str) -> Result<ArrayVec<u8, N>> {
    let bytes = Vec::<u8>::from_hex(hex_str.as_bytes())?;
    match ArrayVec::try_from(bytes.as_slice()) {
        Ok(a) => Ok(a),
        Err(_) => bail!("{name} is {} bytes; firmware maximum is {N}", bytes.len()),
    }
}

fn run_drbg_case(
    timeout: Duration,
    spi_console: &SpiConsoleDevice,
    tg: &DrbgTestGroup,
    tc: &DrbgTestCase,
) -> Result<DrbgResultCase> {
    log::info!("tc_id: {}", tc.tc_id);
    if !tc.nonce.is_empty() {
        bail!(
            "tc {}: nonce is not supported without a derivation function",
            tc.tc_id
        );
    }

    // ACVP DRBG AFT sequence (no prediction resistance):
    //   instantiate(entropyInput, nonce, persoString)
    //   [reseed(otherInput[i].entropyInput, otherInput[i].additionalInput)]
    //   generate(returnedBitsLen, otherInput[j].additionalInput)   (discarded)
    //   generate(returnedBitsLen, otherInput[k].additionalInput)   (returnedBits)
    let mut reseed: Option<&DrbgOtherInput> = None;
    let mut generates: Vec<&DrbgOtherInput> = Vec::with_capacity(2);
    for oi in &tc.other_input {
        match oi.intended_use.as_str() {
            "reSeed" if reseed.is_none() && generates.is_empty() => reseed = Some(oi),
            "generate" => generates.push(oi),
            other => bail!(
                "tc {}: unsupported otherInput sequence at '{other}'",
                tc.tc_id
            ),
        }
    }
    if generates.len() != 2 || reseed.is_some() != tg.re_seed {
        bail!(
            "tc {}: expected {}2 generate calls in otherInput",
            tc.tc_id,
            if tg.re_seed { "1 reSeed + " } else { "" }
        );
    }

    let (reseed_entropy, reseed_addl) = match reseed {
        Some(r) => (
            to_array("reseed entropyInput", &r.entropy_input)?,
            to_array("reseed additionalInput", &r.additional_input)?,
        ),
        None => (ArrayVec::new(), ArrayVec::new()),
    };
    let entropy = to_array("entropyInput", &tc.entropy_input)?;
    let perso = to_array("persoString", &tc.perso_string)?;
    let addl_1 = to_array("additionalInput", &generates[0].additional_input)?;
    let addl_2 = to_array("additionalInput", &generates[1].additional_input)?;

    CryptotestCommand::Drbg.send(spi_console)?;
    CryptotestDrbgInput {
        entropy_len: entropy.len(),
        entropy,
        personalization_string_len: perso.len(),
        personalization_string: perso,
        reseed: reseed.is_some() as u8,
        reseed_entropy_len: reseed_entropy.len(),
        reseed_entropy,
        reseed_additional_input_len: reseed_addl.len(),
        reseed_additional_input: reseed_addl,
        additional_input_1_len: addl_1.len(),
        additional_input_1: addl_1,
        additional_input_2_len: addl_2.len(),
        additional_input_2: addl_2,
        output_len: tg.returned_bits_len / 8,
    }
    .send(spi_console)?;

    let out = CryptotestDrbgOutput::recv(spi_console, timeout, false, false)?;
    if out.output_len != tg.returned_bits_len / 8 {
        bail!(
            "tc {}: device returned {} bytes, expected {}",
            tc.tc_id,
            out.output_len,
            tg.returned_bits_len / 8
        );
    }
    Ok(DrbgResultCase {
        tc_id: tc.tc_id,
        returned_bits: hex::encode_upper(&out.output[..out.output_len]),
    })
}

fn run_drbg_group(
    timeout: Duration,
    spi_console: &SpiConsoleDevice,
    tg: &DrbgTestGroup,
    skip_stride: usize,
    start_offset: usize,
) -> Result<DrbgResultGroup> {
    log::info!("tg_id: {}", tg.tg_id);
    if tg.test_type != "AFT"
        || tg.der_func
        || tg.pred_resistance
        || tg.nonce_len != 0
        || tg.mode != "AES-256"
        || !tg.returned_bits_len.is_multiple_of(8)
    {
        bail!(
            "tg {}: unsupported group (testType {}, mode {}, derFunc {}, predResistance {}, \
             nonceLen {}); only AFT AES-256 no-df no-PR is supported",
            tg.tg_id,
            tg.test_type,
            tg.mode,
            tg.der_func,
            tg.pred_resistance,
            tg.nonce_len
        );
    }
    log::debug!(
        "entropyInputLen {} persoStringLen {} additionalInputLen {}",
        tg.entropy_input_len,
        tg.perso_string_len,
        tg.additional_input_len
    );

    let mut result_cases: Vec<DrbgResultCase> = Vec::new();
    // Ensure that at least one test per group is run
    let stride = min(skip_stride, tg.tests.len());
    let offset = if stride > 0 { start_offset % stride } else { 0 };
    log::info!("Tests options: skip_stride: {}, offset: {}", stride, offset);

    for tc in &tg.tests {
        if stride > 0 && (tc.tc_id % stride) != offset {
            continue;
        }
        result_cases.push(run_drbg_case(timeout, spi_console, tg, tc)?);
    }
    Ok(DrbgResultGroup {
        tg_id: tg.tg_id,
        tests: result_cases,
    })
}

pub fn run_drbg_vector_set(
    timeout: Duration,
    spi_console: &SpiConsoleDevice,
    vs: &DrbgTestVectorSet,
    skip_stride_arg: usize,
    seed_arg: Option<u64>,
) -> Result<DrbgResultVectorSet> {
    log::info!("vs_id: {}", vs.vs_id);
    if vs.algorithm != "ctrDRBG" {
        bail!("Unsupported DRBG algorithm: {}", vs.algorithm);
    }

    let seed = seed_arg.unwrap_or_else(rand::random::<u64>);
    log::info!("Using seed {}", seed);
    let mut drng = ChaCha8Rng::seed_from_u64(seed);
    let (skip_stride, start_offset) = match (drng.next_u32() as usize).checked_rem(skip_stride_arg)
    {
        Some(offset) => (skip_stride_arg, offset),
        // if skip_stride_arg is 0, skip_stride is set to 1 to execute all the tests
        None => (1usize, 0usize),
    };

    let mut result_groups = Vec::with_capacity(vs.test_groups.len());
    for tg in &vs.test_groups {
        result_groups.push(run_drbg_group(
            timeout,
            spi_console,
            tg,
            skip_stride,
            start_offset,
        )?);
    }
    Ok(DrbgResultVectorSet {
        vs_id: vs.vs_id,
        algorithm: vs.algorithm.clone(),
        revision: vs.revision.clone(),
        is_sample: vs.is_sample,
        test_groups: result_groups,
    })
}
