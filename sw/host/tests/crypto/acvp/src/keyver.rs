// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

//! ECDSA keyVer (P-256/P-384) and EdDSA keyVer (Ed25519).
//!
//! The device validates the public key with the cryptolib point-on-curve
//! checks; the host only converts encodings.

use anyhow::Result;
use hex::FromHex;
use serde::{Deserialize, Serialize};
use std::time::Duration;

use cryptotest_commands::commands::CryptotestCommand;
use cryptotest_commands::ecc_acvp_commands::{
    CryptotestEccAcvpCurve, CryptotestEccAcvpOperation, CryptotestEccAcvpResult,
};

use opentitanlib::console::spi::SpiConsoleDevice;
use opentitanlib::test_utils::rpc::{ConsoleRecv, ConsoleSend};

use crate::kas_ecc::{be_hex_to_le, make_point, nist_curve};

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
struct KeyVerTestCase {
    tc_id: usize,
    // ECDSA
    #[serde(default)]
    qx: Option<String>,
    #[serde(default)]
    qy: Option<String>,
    // EdDSA
    #[serde(default)]
    q: Option<String>,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
struct KeyVerTestGroup {
    tg_id: usize,
    test_type: String,
    curve: String,
    tests: Vec<KeyVerTestCase>,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct KeyVerTestVectorSet {
    vs_id: usize,
    algorithm: String,
    mode: String,
    revision: String,
    #[serde(default)]
    is_sample: bool,
    test_groups: Vec<KeyVerTestGroup>,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct KeyVerResultCase {
    pub tc_id: usize,
    pub test_passed: bool,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct KeyVerResultGroup {
    pub tg_id: usize,
    pub tests: Vec<KeyVerResultCase>,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct KeyVerResultVectorSet {
    pub vs_id: usize,
    pub algorithm: String,
    pub mode: String,
    pub revision: String,
    #[serde(default)]
    pub is_sample: bool,
    pub test_groups: Vec<KeyVerResultGroup>,
}

fn run_case(
    timeout: Duration,
    spi_console: &SpiConsoleDevice,
    eddsa: bool,
    curve: CryptotestEccAcvpCurve,
    tc: &KeyVerTestCase,
) -> Result<KeyVerResultCase> {
    let missing = |f: &str| std::io::Error::other(format!("tc_id {} missing {}", tc.tc_id, f));
    let (op, point) = if eddsa {
        // The RFC 8032 encoding is a byte string; send it unchanged.
        let q = Vec::<u8>::from_hex(tc.q.as_deref().ok_or_else(|| missing("q"))?)?;
        (
            CryptotestEccAcvpOperation::EddsaKeyVer,
            make_point(&q, &[])?,
        )
    } else {
        let qx = be_hex_to_le(tc.qx.as_deref().ok_or_else(|| missing("qx"))?)?;
        let qy = be_hex_to_le(tc.qy.as_deref().ok_or_else(|| missing("qy"))?)?;
        (
            CryptotestEccAcvpOperation::EcdsaKeyVer,
            make_point(&qx, &qy)?,
        )
    };

    CryptotestCommand::EccAcvp.send(spi_console)?;
    op.send(spi_console)?;
    curve.send(spi_console)?;
    point.send(spi_console)?;
    let resp = CryptotestEccAcvpResult::recv(spi_console, timeout, false, false)?;
    log::info!(
        "tc_id {}: testPassed {} (CMVP indicator {})",
        tc.tc_id,
        resp.test_passed != 0,
        resp.cmvp_indicator
    );
    Ok(KeyVerResultCase {
        tc_id: tc.tc_id,
        test_passed: resp.test_passed != 0,
    })
}

pub fn run_keyver_vector_set(
    timeout: Duration,
    spi_console: &SpiConsoleDevice,
    vs: &KeyVerTestVectorSet,
) -> Result<KeyVerResultVectorSet> {
    log::info!("vs_id: {}", vs.vs_id);
    let eddsa = match vs.algorithm.as_str() {
        "EDDSA" => true,
        "ECDSA" => false,
        a => return Err(std::io::Error::other(format!("Unsupported keyVer: {}", a)).into()),
    };
    let mut result_groups = Vec::with_capacity(vs.test_groups.len());
    for tg in &vs.test_groups {
        log::info!("tg_id: {} ({})", tg.tg_id, tg.curve);
        let curve = if eddsa {
            if tg.curve != "ED-25519" {
                return Err(
                    std::io::Error::other(format!("Unsupported curve: {}", tg.curve)).into(),
                );
            }
            CryptotestEccAcvpCurve::Ed25519
        } else {
            nist_curve(&tg.curve)?.0
        };
        let mut cases = Vec::with_capacity(tg.tests.len());
        for tc in &tg.tests {
            cases.push(run_case(timeout, spi_console, eddsa, curve.clone(), tc)?);
        }
        result_groups.push(KeyVerResultGroup {
            tg_id: tg.tg_id,
            tests: cases,
        });
    }
    Ok(KeyVerResultVectorSet {
        vs_id: vs.vs_id,
        algorithm: vs.algorithm.clone(),
        mode: vs.mode.clone(),
        revision: vs.revision.clone(),
        is_sample: vs.is_sample,
        test_groups: result_groups,
    })
}
