// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

use anyhow::Result;
use hex::FromHex;
use serde::{Deserialize, Serialize};
use std::cmp::min;
use std::time::Duration;

use opentitanlib::console::spi::SpiConsoleDevice;
use rand::RngCore;
use rand::SeedableRng;
use rand_chacha::ChaCha8Rng;

use crate::stream;

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
struct CshakeTestCase {
    tc_id: usize,
    msg: String,
    #[serde(default)]
    function_name: String,
    #[serde(default)]
    customization: String,
    #[serde(default)]
    customization_hex: String,
    #[serde(default)]
    out_len: Option<usize>,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
struct CshakeTestGroup {
    tg_id: usize,
    test_type: String,
    #[serde(default)]
    hex_customization: bool,
    // Legacy local testvector schema fields.
    #[serde(default)]
    mac_len: Option<usize>,
    // ACVP MCT parameters (in bits).
    #[serde(default)]
    min_out_len: Option<u32>,
    #[serde(default)]
    max_out_len: Option<u32>,
    #[serde(default)]
    out_len_increment: Option<u32>,
    tests: Vec<CshakeTestCase>,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct CshakeTestVectorSet {
    vs_id: usize,
    algorithm: String,
    revision: String,
    #[serde(default)]
    is_sample: bool,
    test_groups: Vec<CshakeTestGroup>,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct CshakeMctResult {
    pub md: String,
    pub out_len: usize,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct CshakeResultCase {
    pub tc_id: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub mac: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub md: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub out_len: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub results_array: Option<Vec<CshakeMctResult>>,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct CshakeResultGroup {
    pub tg_id: usize,
    pub tests: Vec<CshakeResultCase>,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct CshakeResultVectorSet {
    pub vs_id: usize,
    pub algorithm: String,
    pub revision: String,
    #[serde(default)]
    pub is_sample: bool,
    pub test_groups: Vec<CshakeResultGroup>,
}

fn run_cshake_aft_case(
    timeout: Duration,
    spi_console: &SpiConsoleDevice,
    is_cshake256: bool,
    tg: &CshakeTestGroup,
    tc: &CshakeTestCase,
) -> Result<CshakeResultCase> {
    log::info!("tc_id: {}", tc.tc_id);
    let msg = Vec::<u8>::from_hex(tc.msg.as_bytes())?;

    if let Some(mac_len) = tg.mac_len {
        // Legacy in-repo vector format (hex customization, `mac` output).
        let cust_str = Vec::<u8>::from_hex(tc.customization.as_bytes()).unwrap_or_default();
        let out = stream::cshake(
            timeout,
            spi_console,
            is_cshake256,
            &msg,
            &[],
            &cust_str,
            mac_len / 8,
        )?;
        return Ok(CshakeResultCase {
            tc_id: tc.tc_id,
            mac: Some(hex::encode(&out)),
            md: None,
            out_len: None,
            results_array: None,
        });
    }

    let out_len_bits = tc
        .out_len
        .ok_or_else(|| anyhow::anyhow!("tc_id {}: missing outLen", tc.tc_id))?;
    if !out_len_bits.is_multiple_of(8) {
        anyhow::bail!(
            "tc_id {}: outLen {} is not byte-aligned",
            tc.tc_id,
            out_len_bits
        );
    }
    let func_name = tc.function_name.as_bytes();
    let cust_str = if tg.hex_customization {
        Vec::<u8>::from_hex(tc.customization_hex.as_bytes())?
    } else {
        tc.customization.as_bytes().to_vec()
    };

    let out = stream::cshake(
        timeout,
        spi_console,
        is_cshake256,
        &msg,
        func_name,
        &cust_str,
        out_len_bits / 8,
    )?;

    Ok(CshakeResultCase {
        tc_id: tc.tc_id,
        mac: None,
        md: Some(hex::encode_upper(&out)),
        out_len: Some(out_len_bits),
        results_array: None,
    })
}

fn run_cshake_mct_case(
    timeout: Duration,
    spi_console: &SpiConsoleDevice,
    is_cshake256: bool,
    is_sample: bool,
    tg: &CshakeTestGroup,
    tc: &CshakeTestCase,
) -> Result<CshakeResultCase> {
    log::info!("tc_id: {} (MCT)", tc.tc_id);
    let min_out_len = tg
        .min_out_len
        .ok_or_else(|| anyhow::anyhow!("tg_id {}: MCT missing minOutLen", tg.tg_id))?;
    let max_out_len = tg
        .max_out_len
        .ok_or_else(|| anyhow::anyhow!("tg_id {}: MCT missing maxOutLen", tg.tg_id))?;
    let out_len_increment = tg
        .out_len_increment
        .ok_or_else(|| anyhow::anyhow!("tg_id {}: MCT missing outLenIncrement", tg.tg_id))?;

    let outer_iters = if is_sample { 3 } else { 100 };
    let mut msg = Vec::<u8>::from_hex(tc.msg.as_bytes())?;
    let mut cust = Vec::<u8>::new();
    let mut output_len = max_out_len;
    let mut results = Vec::with_capacity(outer_iters);

    for i in 0..outer_iters {
        log::info!("cSHAKE MCT outer iteration {}/{}", i + 1, outer_iters);
        let iter = stream::cshake_mct_iter(
            timeout,
            spi_console,
            is_cshake256,
            tg.hex_customization,
            min_out_len,
            max_out_len,
            out_len_increment,
            output_len,
            &msg,
            &cust,
        )?;
        results.push(CshakeMctResult {
            out_len: iter.digest.len() * 8,
            md: hex::encode_upper(&iter.digest),
        });
        output_len = iter.next_output_len;
        msg = iter.next_msg;
        cust = iter.next_cust;
    }

    Ok(CshakeResultCase {
        tc_id: tc.tc_id,
        mac: None,
        md: None,
        out_len: None,
        results_array: Some(results),
    })
}

fn run_cshake_group(
    timeout: Duration,
    spi_console: &SpiConsoleDevice,
    is_cshake256: bool,
    is_sample: bool,
    tg: &CshakeTestGroup,
    skip_stride: usize,
    start_offset: usize,
) -> Result<CshakeResultGroup> {
    log::info!("tg_id: {}", tg.tg_id);
    let mut result_cases: Vec<CshakeResultCase> = Vec::new();

    if tg.test_type == "MCT" {
        for tc in &tg.tests {
            result_cases.push(run_cshake_mct_case(
                timeout,
                spi_console,
                is_cshake256,
                is_sample,
                tg,
                tc,
            )?);
        }
        return Ok(CshakeResultGroup {
            tg_id: tg.tg_id,
            tests: result_cases,
        });
    }

    let stride = min(skip_stride, tg.tests.len());
    let offset = if stride > 0 { start_offset % stride } else { 0 };
    log::info!("Tests options: skip_stride: {}, offset: {}", stride, offset);

    for tc in &tg.tests {
        if stride > 0 && (tc.tc_id % stride) != offset {
            continue;
        }
        result_cases.push(run_cshake_aft_case(
            timeout,
            spi_console,
            is_cshake256,
            tg,
            tc,
        )?);
    }
    Ok(CshakeResultGroup {
        tg_id: tg.tg_id,
        tests: result_cases,
    })
}

pub fn run_cshake_vector_set(
    timeout: Duration,
    spi_console: &SpiConsoleDevice,
    vs: &CshakeTestVectorSet,
    skip_stride_arg: usize,
    seed_arg: Option<u64>,
) -> Result<CshakeResultVectorSet> {
    log::info!("vs_id: {}", vs.vs_id);

    let seed = seed_arg.unwrap_or_else(rand::random::<u64>);
    log::info!("Using seed {}", seed);

    let mut drng = ChaCha8Rng::seed_from_u64(seed);
    let (skip_stride, start_offset) = match (drng.next_u32() as usize).checked_rem(skip_stride_arg)
    {
        Some(offset) => (skip_stride_arg, offset),
        None => (1usize, 0usize),
    };

    let is_cshake256 = match vs.algorithm.as_str() {
        "cSHAKE-128" => false,
        "cSHAKE-256" => true,
        _ => return Err(std::io::Error::from(std::io::ErrorKind::InvalidInput).into()),
    };

    let mut result_groups: Vec<CshakeResultGroup> = Vec::with_capacity(vs.test_groups.len());
    for tg in &vs.test_groups {
        result_groups.push(run_cshake_group(
            timeout,
            spi_console,
            is_cshake256,
            vs.is_sample,
            tg,
            skip_stride,
            start_offset,
        )?);
    }

    Ok(CshakeResultVectorSet {
        vs_id: vs.vs_id,
        algorithm: vs.algorithm.clone(),
        revision: vs.revision.clone(),
        is_sample: vs.is_sample,
        test_groups: result_groups,
    })
}
