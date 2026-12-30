// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

//! KAS-ECC-SSC (SP 800-56Ar3 shared secret computation) for P-256/P-384.
//!
//! AFT: the device generates the IUT ephemeral key pair and computes z.
//! VAL: the device recomputes z from the supplied IUT private key and compares
//! it with the supplied z. The host only converts encodings.

use anyhow::Result;
use arrayvec::ArrayVec;
use hex::FromHex;
use serde::{Deserialize, Serialize};
use std::time::Duration;

use cryptotest_commands::commands::CryptotestCommand;
use cryptotest_commands::ecc_acvp_commands::{
    CryptotestEccAcvpCurve, CryptotestEccAcvpKasAftResp, CryptotestEccAcvpOperation,
    CryptotestEccAcvpPoint, CryptotestEccAcvpResult, CryptotestEccAcvpScalar,
};

use opentitanlib::console::spi::SpiConsoleDevice;
use opentitanlib::test_utils::rpc::{ConsoleRecv, ConsoleSend};

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
struct KasEccTestCase {
    tc_id: usize,
    ephemeral_public_server_x: String,
    ephemeral_public_server_y: String,
    #[serde(default)]
    ephemeral_private_iut: Option<String>,
    #[serde(default)]
    ephemeral_public_iut_x: Option<String>,
    #[serde(default)]
    ephemeral_public_iut_y: Option<String>,
    #[serde(default)]
    z: Option<String>,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
struct KasEccTestGroup {
    tg_id: usize,
    test_type: String,
    domain_parameter_generation_mode: String,
    scheme: String,
    kas_role: String,
    #[serde(default)]
    hash_function_z: Option<String>,
    tests: Vec<KasEccTestCase>,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct KasEccTestVectorSet {
    vs_id: usize,
    algorithm: String,
    revision: String,
    #[serde(default)]
    is_sample: bool,
    test_groups: Vec<KasEccTestGroup>,
}

/// AFT responses carry the IUT public key and z; VAL responses carry
/// testPassed only.
#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct KasEccResultCase {
    pub tc_id: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub ephemeral_public_iut_x: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub ephemeral_public_iut_y: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub z: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub test_passed: Option<bool>,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct KasEccResultGroup {
    pub tg_id: usize,
    pub tests: Vec<KasEccResultCase>,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct KasEccResultVectorSet {
    pub vs_id: usize,
    pub algorithm: String,
    pub revision: String,
    #[serde(default)]
    pub is_sample: bool,
    pub test_groups: Vec<KasEccResultGroup>,
}

/// Returns the device curve and the field size in bytes.
pub fn nist_curve(name: &str) -> Result<(CryptotestEccAcvpCurve, usize)> {
    match name {
        "P-256" => Ok((CryptotestEccAcvpCurve::P256, 32)),
        "P-384" => Ok((CryptotestEccAcvpCurve::P384, 48)),
        _ => Err(std::io::Error::other(format!("Unsupported curve: {}", name)).into()),
    }
}

/// Converts a big-endian ACVP hex integer into little-endian device bytes.
pub fn be_hex_to_le(hex_str: &str) -> Result<Vec<u8>> {
    let mut v = Vec::<u8>::from_hex(hex_str)?;
    v.reverse();
    Ok(v)
}

/// Converts little-endian device bytes into an uppercase big-endian hex
/// string of exactly `len` bytes (leading zeros kept, as ACVP expects).
pub fn le_to_be_hex(le: &[u8], len: usize) -> String {
    let mut be: Vec<u8> = le[..len].to_vec();
    be.reverse();
    hex::encode_upper(&be)
}

pub fn make_point(x_le: &[u8], y_le: &[u8]) -> Result<CryptotestEccAcvpPoint> {
    Ok(CryptotestEccAcvpPoint {
        x: ArrayVec::try_from(x_le).map_err(|_| std::io::Error::other("x too long"))?,
        x_len: x_le.len(),
        y: ArrayVec::try_from(y_le).map_err(|_| std::io::Error::other("y too long"))?,
        y_len: y_le.len(),
    })
}

fn make_scalar(le: &[u8]) -> Result<CryptotestEccAcvpScalar> {
    Ok(CryptotestEccAcvpScalar {
        value: ArrayVec::try_from(le).map_err(|_| std::io::Error::other("scalar too long"))?,
        value_len: le.len(),
    })
}

fn run_aft_case(
    timeout: Duration,
    spi_console: &SpiConsoleDevice,
    curve: CryptotestEccAcvpCurve,
    field_bytes: usize,
    tc: &KasEccTestCase,
) -> Result<KasEccResultCase> {
    let server = make_point(
        &be_hex_to_le(&tc.ephemeral_public_server_x)?,
        &be_hex_to_le(&tc.ephemeral_public_server_y)?,
    )?;
    CryptotestCommand::EccAcvp.send(spi_console)?;
    CryptotestEccAcvpOperation::KasSscAft.send(spi_console)?;
    curve.send(spi_console)?;
    server.send(spi_console)?;

    let resp = CryptotestEccAcvpKasAftResp::recv(spi_console, timeout, false, false)?;
    log::info!("tc_id {}: CMVP indicator {}", tc.tc_id, resp.cmvp_indicator);
    if resp.ok == 0 || resp.z_len != field_bytes {
        return Err(std::io::Error::other(format!(
            "KAS-ECC-SSC AFT tc_id {}: device rejected the server public key",
            tc.tc_id
        ))
        .into());
    }
    Ok(KasEccResultCase {
        tc_id: tc.tc_id,
        ephemeral_public_iut_x: Some(le_to_be_hex(&resp.qx, field_bytes)),
        ephemeral_public_iut_y: Some(le_to_be_hex(&resp.qy, field_bytes)),
        z: Some(le_to_be_hex(&resp.z, field_bytes)),
        test_passed: None,
    })
}

fn run_val_case(
    timeout: Duration,
    spi_console: &SpiConsoleDevice,
    curve: CryptotestEccAcvpCurve,
    tc: &KasEccTestCase,
) -> Result<KasEccResultCase> {
    let missing = |f: &str| std::io::Error::other(format!("VAL tc_id {} missing {}", tc.tc_id, f));
    let server = make_point(
        &be_hex_to_le(&tc.ephemeral_public_server_x)?,
        &be_hex_to_le(&tc.ephemeral_public_server_y)?,
    )?;
    let d = make_scalar(&be_hex_to_le(
        tc.ephemeral_private_iut
            .as_deref()
            .ok_or_else(|| missing("ephemeralPrivateIut"))?,
    )?)?;
    let z = make_scalar(&be_hex_to_le(tc.z.as_deref().ok_or_else(|| missing("z"))?)?)?;

    CryptotestCommand::EccAcvp.send(spi_console)?;
    CryptotestEccAcvpOperation::KasSscVal.send(spi_console)?;
    curve.send(spi_console)?;
    server.send(spi_console)?;
    d.send(spi_console)?;
    z.send(spi_console)?;

    let resp = CryptotestEccAcvpResult::recv(spi_console, timeout, false, false)?;
    log::info!("tc_id {}: CMVP indicator {}", tc.tc_id, resp.cmvp_indicator);
    Ok(KasEccResultCase {
        tc_id: tc.tc_id,
        ephemeral_public_iut_x: None,
        ephemeral_public_iut_y: None,
        z: None,
        test_passed: Some(resp.test_passed != 0),
    })
}

pub fn run_kas_ecc_vector_set(
    timeout: Duration,
    spi_console: &SpiConsoleDevice,
    vs: &KasEccTestVectorSet,
) -> Result<KasEccResultVectorSet> {
    log::info!("vs_id: {}", vs.vs_id);
    let mut result_groups = Vec::with_capacity(vs.test_groups.len());
    for tg in &vs.test_groups {
        log::info!("tg_id: {} ({} {})", tg.tg_id, tg.test_type, tg.kas_role);
        if tg.scheme != "ephemeralUnified" {
            return Err(std::io::Error::other(format!(
                "Unsupported KAS-ECC-SSC scheme: {}",
                tg.scheme
            ))
            .into());
        }
        if tg.hash_function_z.is_some() {
            return Err(std::io::Error::other("hashFunctionZ is not supported").into());
        }
        let (curve, field_bytes) = nist_curve(&tg.domain_parameter_generation_mode)?;
        let mut cases = Vec::with_capacity(tg.tests.len());
        for tc in &tg.tests {
            log::info!("tc_id: {}", tc.tc_id);
            cases.push(match tg.test_type.as_str() {
                "AFT" => run_aft_case(timeout, spi_console, curve.clone(), field_bytes, tc)?,
                "VAL" => run_val_case(timeout, spi_console, curve.clone(), tc)?,
                t => {
                    return Err(std::io::Error::other(format!("Unknown testType {}", t)).into());
                }
            });
        }
        result_groups.push(KasEccResultGroup {
            tg_id: tg.tg_id,
            tests: cases,
        });
    }
    Ok(KasEccResultVectorSet {
        vs_id: vs.vs_id,
        algorithm: vs.algorithm.clone(),
        revision: vs.revision.clone(),
        is_sample: vs.is_sample,
        test_groups: result_groups,
    })
}
