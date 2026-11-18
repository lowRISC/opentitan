// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

use anyhow::Result;

use hex::FromHex;
use serde::{Deserialize, Serialize};
use std::cmp::min;
use std::time::Duration;

use cryptotest_commands::commands::CryptotestCommand;

use cryptotest_commands::hmac_commands::{
    CryptotestHmacHashAlg, CryptotestHmacKey, CryptotestHmacMessage, CryptotestHmacTag,
};

use opentitanlib::console::spi::SpiConsoleDevice;
use opentitanlib::test_utils::rpc::{ConsoleRecv, ConsoleSend};
use rand::RngCore;
use rand::SeedableRng;
use rand_chacha::ChaCha8Rng;

// NIST ACVP JSON schema definitions
// Test vectors: https://pages.nist.gov/ACVP/draft-fussell-acvp-mac.html#name-hmac-test-vectors
// Test results: https://pages.nist.gov/ACVP/draft-fussell-acvp-mac.html#name-hmac-test-vector-responses

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
struct HmacTestCase {
    tc_id: usize,
    key: String,
    msg: String,
    // Revision 2.0 carries the lengths (in bits) per test case.
    #[serde(default)]
    key_len: Option<usize>,
    #[serde(default)]
    msg_len: Option<usize>,
    #[serde(default)]
    mac_len: Option<usize>,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
struct HmacTestGroup {
    tg_id: usize,
    test_type: String,
    // Revision 1.0 carries the lengths (in bits) per test group.
    #[serde(default)]
    key_len: Option<usize>,
    #[serde(default)]
    msg_len: Option<usize>,
    #[serde(default)]
    mac_len: Option<usize>,
    tests: Vec<HmacTestCase>,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct HmacTestVectorSet {
    vs_id: usize,
    algorithm: String,
    revision: String,
    #[serde(default)]
    is_sample: bool,
    test_groups: Vec<HmacTestGroup>,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct HmacResultCase {
    pub tc_id: usize,
    pub mac: String,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct HmacResultGroup {
    pub tg_id: usize,
    pub tests: Vec<HmacResultCase>,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct HmacResultVectorSet {
    pub vs_id: usize,
    pub algorithm: String,
    pub revision: String,
    #[serde(default)]
    pub is_sample: bool,
    pub test_groups: Vec<HmacResultGroup>,
}

fn run_hmac_case(
    timeout: Duration,
    spi_console: &SpiConsoleDevice,
    algorithm: &CryptotestHmacHashAlg,
    mac_len: usize,
    tc: &HmacTestCase,
) -> Result<Option<HmacResultCase>> {
    log::info!("tc_id: {}", tc.tc_id);
    let key = Vec::<u8>::from_hex(tc.key.as_bytes())?;
    let msg = Vec::<u8>::from_hex(tc.msg.as_bytes())?;

    if !mac_len.is_multiple_of(8) {
        log::warn!(
            "Skipping tc_id {}: macLen {} is not a multiple of 8",
            tc.tc_id,
            mac_len
        );
        return Ok(None);
    }
    // Check the firmware buffer limits before sending anything to the device.
    let Ok(key_arr) = arrayvec::ArrayVec::try_from(key.as_slice()) else {
        log::warn!(
            "Skipping tc_id {}: key ({} bytes) exceeds the firmware limit",
            tc.tc_id,
            key.len()
        );
        return Ok(None);
    };
    let Ok(msg_arr) = arrayvec::ArrayVec::try_from(msg.as_slice()) else {
        log::warn!(
            "Skipping tc_id {}: message ({} bytes) exceeds the firmware limit",
            tc.tc_id,
            msg.len()
        );
        return Ok(None);
    };

    CryptotestCommand::Hmac.send(spi_console)?;
    algorithm.send(spi_console)?;
    CryptotestHmacKey {
        key: key_arr,
        key_len: key.len(),
    }
    .send(spi_console)?;

    CryptotestHmacMessage {
        message: msg_arr,
        message_len: msg.len(),
    }
    .send(spi_console)?;

    let hmac_output = CryptotestHmacTag::recv(spi_console, timeout, false, false)?;

    let returned_bits = hmac_output.tag[..std::cmp::min(mac_len / 8, hmac_output.tag_len)]
        .iter()
        .try_fold(String::new(), |mut acc, w| {
            core::fmt::write(&mut acc, core::format_args!("{:02x}", w))
                .or(Err(std::io::Error::from(std::io::ErrorKind::Other)))?;
            Ok::<String, std::io::Error>(acc)
        })?;

    Ok(Some(HmacResultCase {
        tc_id: tc.tc_id,
        mac: returned_bits,
    }))
}

fn run_hmac_group(
    timeout: Duration,
    spi_console: &SpiConsoleDevice,
    algorithm: &CryptotestHmacHashAlg,
    tg: &HmacTestGroup,
    skip_stride: usize,
    start_offset: usize,
) -> Result<HmacResultGroup> {
    log::info!("tg_id: {}", tg.tg_id);
    let mut result_cases: Vec<HmacResultCase> = Vec::new();

    // Ensure that at least one test per group is run
    let stride = min(skip_stride, tg.tests.len());

    // Prevent division by zero if a test group happens to be entirely empty
    let offset = if stride > 0 { start_offset % stride } else { 0 };
    log::info!("Tests options: skip_stride: {}, offset: {}", stride, offset);

    for tc in &tg.tests {
        if stride > 0 && (tc.tc_id % stride) != offset {
            // Skip test
            continue;
        }

        let Some(mac_len) = tc.mac_len.or(tg.mac_len) else {
            anyhow::bail!("tc_id {}: missing macLen", tc.tc_id);
        };
        result_cases.extend(run_hmac_case(timeout, spi_console, algorithm, mac_len, tc)?);
    }
    Ok(HmacResultGroup {
        tg_id: tg.tg_id,
        tests: result_cases,
    })
}

pub fn run_hmac_vector_set(
    timeout: Duration,
    spi_console: &SpiConsoleDevice,
    vs: &HmacTestVectorSet,
    skip_stride_arg: usize,
    seed_arg: Option<u64>,
) -> Result<HmacResultVectorSet> {
    log::info!("vs_id: {}", vs.vs_id);

    let seed = seed_arg.unwrap_or_else(rand::random::<u64>);
    log::info!("Using seed {}", seed);

    // Create a deterministic RNG from the seed for skipping
    let mut drng = ChaCha8Rng::seed_from_u64(seed);
    let (skip_stride, start_offset) = match (drng.next_u32() as usize).checked_rem(skip_stride_arg)
    {
        Some(offset) => (skip_stride_arg, offset),
        // if skip_stride_arg is 0, skip_stride is set to 1 to execute all the tests
        None => (1usize, 0usize),
    };

    let mut result_groups: Vec<HmacResultGroup> = Vec::with_capacity(vs.test_groups.len());
    let algorithm = match vs.algorithm.as_str() {
        "HMAC-SHA2-256" => CryptotestHmacHashAlg::Sha256,
        "HMAC-SHA2-384" => CryptotestHmacHashAlg::Sha384,
        "HMAC-SHA2-512" => CryptotestHmacHashAlg::Sha512,
        _ => return Err(std::io::Error::from(std::io::ErrorKind::InvalidInput).into()),
    };

    for tg in &vs.test_groups {
        result_groups.push(run_hmac_group(
            timeout,
            spi_console,
            &algorithm,
            tg,
            skip_stride,
            start_offset,
        )?);
    }

    Ok(HmacResultVectorSet {
        vs_id: vs.vs_id,
        algorithm: vs.algorithm.clone(),
        revision: vs.revision.clone(),
        is_sample: vs.is_sample,
        test_groups: result_groups,
    })
}
