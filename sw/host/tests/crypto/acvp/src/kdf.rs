// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

//! ACVP harness for the SP 800-108 key-based KDFs:
//!
//! * `KDF` revision `1.0` (SP 800-108r1 counter mode with an HMAC-SHA2 PRF),
//!   backed by `otcrypto_kdf_ctr_hmac`.
//! * `KDF` mode `KMAC` revision `Sp800-108r1` (KDF-KMAC), backed by
//!   `otcrypto_kmac_kdf`.
//!
//! All cryptographic computation happens on the device. For the counter-mode
//! KDF, ACVP lets the IUT choose the fixed input data; this harness picks a
//! deterministic label/context per test case (seeded from vsId/tgId/tcId),
//! sends them to the device, and reports the fixed data exactly as the
//! cryptolib builds it after the 32-bit counter:
//! `Label || 0x00 || Context || [L]_32` (big-endian `L` in bits).

use anyhow::{Result, bail};
use arrayvec::ArrayVec;
use hex::FromHex;
use serde::{Deserialize, Serialize};
use std::time::Duration;

use cryptotest_commands::commands::CryptotestCommand;
use cryptotest_commands::kdf_commands::{
    CryptotestKdfAlgorithm, CryptotestKdfContext, CryptotestKdfKey, CryptotestKdfLabel,
    CryptotestKdfMode, CryptotestKdfOutput, CryptotestKdfRequiredOutputLength,
};

use opentitanlib::console::spi::SpiConsoleDevice;
use opentitanlib::test_utils::rpc::{ConsoleRecv, ConsoleSend};
use rand::RngCore;
use rand::SeedableRng;
use rand_chacha::ChaCha8Rng;

// NIST ACVP JSON schema definitions
// KDF108: https://pages.nist.gov/ACVP/draft-celi-acvp-kbkdf.html
// KDF-KMAC (SP 800-108r1): https://pages.nist.gov/ACVP/draft-celi-acvp-kbkdf.html

/// Firmware buffer limits (sw/device/tests/crypto/cryptotest/json/kdf_commands.h).
const KDF_CMD_MAX_KEY_BYTES: usize = 192;
const KDF_CMD_MAX_LABEL_BYTES: usize = 192;
const KDF_CMD_MAX_CONTEXT_BYTES: usize = 512;
const KDF_CMD_MAX_OUTPUT_BYTES: usize = 256;

/// Length of the label and context the harness chooses for KDF108.
const KDF108_LABEL_BYTES: usize = 16;
const KDF108_CONTEXT_BYTES: usize = 16;

/// KMAC HWIP customization string (prefix) limit (`kKmacCustStrMaxSize`).
const KMAC_KDF_MAX_LABEL_BYTES: usize = 32;
/// Key sizes supported by the KMAC HWIP, in bytes.
const KMAC_KEY_BYTES: [usize; 5] = [16, 24, 32, 48, 64];

/// CMVP service indicator values reported by the firmware.
const CMVP_INDICATOR_NOT_APPROVED: u32 = 2;

// ---------------------------------------------------------------------------
// KDF108 counter mode (algorithm "KDF", revision "1.0")
// ---------------------------------------------------------------------------

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
struct Kdf108TestCase {
    tc_id: usize,
    key_in: String,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
struct Kdf108TestGroup {
    tg_id: usize,
    test_type: String,
    kdf_mode: String,
    mac_mode: String,
    counter_location: String,
    counter_length: usize,
    key_out_length: usize,
    tests: Vec<Kdf108TestCase>,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct Kdf108TestVectorSet {
    vs_id: usize,
    algorithm: String,
    revision: String,
    #[serde(default)]
    is_sample: bool,
    test_groups: Vec<Kdf108TestGroup>,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct Kdf108ResultCase {
    pub tc_id: usize,
    pub key_out: String,
    pub fixed_data: String,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct Kdf108ResultGroup {
    pub tg_id: usize,
    pub tests: Vec<Kdf108ResultCase>,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct Kdf108ResultVectorSet {
    pub vs_id: usize,
    pub algorithm: String,
    pub revision: String,
    #[serde(default)]
    pub is_sample: bool,
    pub test_groups: Vec<Kdf108ResultGroup>,
}

// ---------------------------------------------------------------------------
// KDF-KMAC (algorithm "KDF", mode "KMAC", revision "Sp800-108r1")
// ---------------------------------------------------------------------------

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
struct KdfKmacTestCase {
    tc_id: usize,
    key_derivation_key: String,
    #[serde(default)]
    context: String,
    #[serde(default)]
    label: String,
    derived_key_length: usize,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
struct KdfKmacTestGroup {
    tg_id: usize,
    test_type: String,
    mac_mode: String,
    tests: Vec<KdfKmacTestCase>,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct KdfKmacTestVectorSet {
    vs_id: usize,
    algorithm: String,
    mode: String,
    revision: String,
    #[serde(default)]
    is_sample: bool,
    test_groups: Vec<KdfKmacTestGroup>,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct KdfKmacResultCase {
    pub tc_id: usize,
    pub derived_key: String,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct KdfKmacResultGroup {
    pub tg_id: usize,
    pub tests: Vec<KdfKmacResultCase>,
}

#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct KdfKmacResultVectorSet {
    pub vs_id: usize,
    pub algorithm: String,
    pub mode: String,
    pub revision: String,
    #[serde(default)]
    pub is_sample: bool,
    pub test_groups: Vec<KdfKmacResultGroup>,
}

// ---------------------------------------------------------------------------
// Shared helpers
// ---------------------------------------------------------------------------

/// Returns `(skip_stride, start_offset)` following the convention used by the
/// other ACVP modules (a stride of 0 runs every test).
fn stride_params(skip_stride_arg: usize, seed_arg: Option<u64>) -> (usize, usize) {
    let seed = seed_arg.unwrap_or_else(rand::random::<u64>);
    log::info!("Using seed {}", seed);
    let mut drng = ChaCha8Rng::seed_from_u64(seed);
    match (drng.next_u32() as usize).checked_rem(skip_stride_arg) {
        Some(offset) => (skip_stride_arg, offset),
        None => (1usize, 0usize),
    }
}

fn is_selected(tc_id: usize, n_tests: usize, skip_stride: usize, start_offset: usize) -> bool {
    let stride = skip_stride.min(n_tests);
    if stride == 0 {
        return true;
    }
    (tc_id % stride) == (start_offset % stride)
}

/// Converts an ACVP bit length into a byte length supported by the firmware.
fn out_bytes(tc_id: usize, bits: usize) -> Result<usize> {
    if bits == 0 || !bits.is_multiple_of(8) {
        bail!("tc_id {tc_id}: output length {bits} bits is not a positive multiple of 8");
    }
    let bytes = bits / 8;
    if bytes > KDF_CMD_MAX_OUTPUT_BYTES {
        bail!(
            "tc_id {tc_id}: output length {bytes} B exceeds firmware limit {KDF_CMD_MAX_OUTPUT_BYTES} B"
        );
    }
    Ok(bytes)
}

/// Sends one KDF request to the device and returns the derived bytes.
#[allow(clippy::too_many_arguments)]
fn device_kdf(
    timeout: Duration,
    spi_console: &SpiConsoleDevice,
    tc_id: usize,
    algorithm: CryptotestKdfAlgorithm,
    mode: &CryptotestKdfMode,
    key: &[u8],
    label: &[u8],
    context: &[u8],
    out_len: usize,
    not_approved: &mut usize,
) -> Result<Vec<u8>> {
    if key.is_empty() || key.len() > KDF_CMD_MAX_KEY_BYTES {
        bail!(
            "tc_id {tc_id}: key length {} B unsupported by firmware (1..={KDF_CMD_MAX_KEY_BYTES})",
            key.len()
        );
    }
    if label.len() > KDF_CMD_MAX_LABEL_BYTES {
        bail!(
            "tc_id {tc_id}: label length {} B exceeds firmware limit {KDF_CMD_MAX_LABEL_BYTES} B",
            label.len()
        );
    }
    if context.len() > KDF_CMD_MAX_CONTEXT_BYTES {
        bail!(
            "tc_id {tc_id}: context length {} B exceeds firmware limit {KDF_CMD_MAX_CONTEXT_BYTES} B",
            context.len()
        );
    }

    CryptotestCommand::Kdf.send(spi_console)?;
    algorithm.send(spi_console)?;
    mode.send(spi_console)?;
    CryptotestKdfRequiredOutputLength {
        required_output_length: out_len,
    }
    .send(spi_console)?;
    CryptotestKdfKey {
        key: ArrayVec::try_from(key).unwrap(),
        key_len: key.len(),
    }
    .send(spi_console)?;
    CryptotestKdfLabel {
        label: ArrayVec::try_from(label).unwrap(),
        label_len: label.len(),
    }
    .send(spi_console)?;
    CryptotestKdfContext {
        context: ArrayVec::try_from(context).unwrap(),
        context_len: context.len(),
    }
    .send(spi_console)?;

    let resp = CryptotestKdfOutput::recv(spi_console, timeout, false, false)?;
    if resp.output_len != out_len || resp.output.len() < out_len {
        bail!(
            "tc_id {tc_id}: device returned {} B, expected {out_len} B",
            resp.output_len
        );
    }
    if resp.cmvp_indicator == CMVP_INDICATOR_NOT_APPROVED {
        log::warn!("tc_id {tc_id}: cryptolib reported a NON-APPROVED service");
        *not_approved += 1;
    }
    Ok(resp.output[..out_len].to_vec())
}

// ---------------------------------------------------------------------------
// KDF108 counter mode
// ---------------------------------------------------------------------------

/// Deterministically chooses a label (no 0x00 bytes, as the cryptolib uses
/// 0x00 as the label/context separator) and a context for a test case.
fn kdf108_label_context(vs_id: usize, tg_id: usize, tc_id: usize) -> (Vec<u8>, Vec<u8>) {
    let seed = ((vs_id as u64) << 32) ^ ((tg_id as u64) << 16) ^ (tc_id as u64);
    let mut rng = ChaCha8Rng::seed_from_u64(seed);
    let mut label = Vec::with_capacity(KDF108_LABEL_BYTES);
    while label.len() < KDF108_LABEL_BYTES {
        let b = (rng.next_u32() & 0xff) as u8;
        if b != 0 {
            label.push(b);
        }
    }
    let mut context = vec![0u8; KDF108_CONTEXT_BYTES];
    rng.fill_bytes(&mut context);
    (label, context)
}

pub fn run_kdf108_vector_set(
    timeout: Duration,
    spi_console: &SpiConsoleDevice,
    vs: &Kdf108TestVectorSet,
    skip_stride_arg: usize,
    seed_arg: Option<u64>,
) -> Result<Kdf108ResultVectorSet> {
    log::info!("vs_id: {} (KDF108 counter)", vs.vs_id);
    let (skip_stride, start_offset) = stride_params(skip_stride_arg, seed_arg);
    let mut not_approved = 0usize;
    let mut n_run = 0usize;

    let mut result_groups = Vec::with_capacity(vs.test_groups.len());
    for tg in &vs.test_groups {
        log::info!("tg_id: {}", tg.tg_id);
        if tg.test_type != "AFT" {
            bail!("tg_id {}: unsupported testType {}", tg.tg_id, tg.test_type);
        }
        if tg.kdf_mode != "counter" {
            bail!("tg_id {}: unsupported kdfMode {}", tg.tg_id, tg.kdf_mode);
        }
        // otcrypto_kdf_ctr_hmac places a 32-bit big-endian counter before the
        // fixed data.
        if tg.counter_location != "before fixed data" || tg.counter_length != 32 {
            bail!(
                "tg_id {}: unsupported counterLocation/counterLength {}/{}",
                tg.tg_id,
                tg.counter_location,
                tg.counter_length
            );
        }
        let mode = match tg.mac_mode.as_str() {
            "HMAC-SHA2-256" => CryptotestKdfMode::Sha256,
            "HMAC-SHA2-384" => CryptotestKdfMode::Sha384,
            "HMAC-SHA2-512" => CryptotestKdfMode::Sha512,
            m => bail!("tg_id {}: unsupported macMode {}", tg.tg_id, m),
        };
        let l_bits = tg.key_out_length;
        let mut result_cases = Vec::new();
        for tc in &tg.tests {
            if !is_selected(tc.tc_id, tg.tests.len(), skip_stride, start_offset) {
                continue;
            }
            log::info!("tc_id: {}", tc.tc_id);
            let out_len = out_bytes(tc.tc_id, l_bits)?;
            let key = Vec::<u8>::from_hex(tc.key_in.as_bytes())?;
            let (label, context) = kdf108_label_context(vs.vs_id, tg.tg_id, tc.tc_id);
            let key_out = device_kdf(
                timeout,
                spi_console,
                tc.tc_id,
                CryptotestKdfAlgorithm::KdfCtr,
                &mode,
                &key,
                &label,
                &context,
                out_len,
                &mut not_approved,
            )?;
            // Fixed data exactly as otcrypto_kdf_ctr_hmac feeds it to the PRF
            // after [i]_32: Label || 0x00 || Context || [L]_32.
            let mut fixed_data = label;
            fixed_data.push(0x00);
            fixed_data.extend_from_slice(&context);
            fixed_data.extend_from_slice(&((out_len * 8) as u32).to_be_bytes());
            result_cases.push(Kdf108ResultCase {
                tc_id: tc.tc_id,
                key_out: hex::encode(key_out),
                fixed_data: hex::encode(fixed_data),
            });
            n_run += 1;
        }
        result_groups.push(Kdf108ResultGroup {
            tg_id: tg.tg_id,
            tests: result_cases,
        });
    }
    log::info!(
        "vs_id {}: ran {} KDF108 tests, {} reported non-approved",
        vs.vs_id,
        n_run,
        not_approved
    );

    Ok(Kdf108ResultVectorSet {
        vs_id: vs.vs_id,
        algorithm: vs.algorithm.clone(),
        revision: vs.revision.clone(),
        is_sample: vs.is_sample,
        test_groups: result_groups,
    })
}

// ---------------------------------------------------------------------------
// KDF-KMAC
// ---------------------------------------------------------------------------

pub fn run_kdf_kmac_vector_set(
    timeout: Duration,
    spi_console: &SpiConsoleDevice,
    vs: &KdfKmacTestVectorSet,
    skip_stride_arg: usize,
    seed_arg: Option<u64>,
) -> Result<KdfKmacResultVectorSet> {
    log::info!("vs_id: {} (KDF-KMAC)", vs.vs_id);
    let (skip_stride, start_offset) = stride_params(skip_stride_arg, seed_arg);
    let mut not_approved = 0usize;
    let mut n_run = 0usize;

    let mut result_groups = Vec::with_capacity(vs.test_groups.len());
    for tg in &vs.test_groups {
        log::info!("tg_id: {}", tg.tg_id);
        if tg.test_type != "AFT" {
            bail!("tg_id {}: unsupported testType {}", tg.tg_id, tg.test_type);
        }
        let mode = match tg.mac_mode.as_str() {
            "KMAC-128" => CryptotestKdfMode::Kmac128,
            "KMAC-256" => CryptotestKdfMode::Kmac256,
            m => bail!("tg_id {}: unsupported macMode {}", tg.tg_id, m),
        };
        let mut result_cases = Vec::new();
        for tc in &tg.tests {
            if !is_selected(tc.tc_id, tg.tests.len(), skip_stride, start_offset) {
                continue;
            }
            log::info!("tc_id: {}", tc.tc_id);
            let out_len = out_bytes(tc.tc_id, tc.derived_key_length)?;
            let key = Vec::<u8>::from_hex(tc.key_derivation_key.as_bytes())?;
            // SP 800-108r1 KDF-KMAC: X = Context (KMAC message), S = Label
            // (KMAC customization string).
            let context = Vec::<u8>::from_hex(tc.context.as_bytes())?;
            let label = Vec::<u8>::from_hex(tc.label.as_bytes())?;
            if !KMAC_KEY_BYTES.contains(&key.len()) {
                bail!(
                    "tc_id {}: KMAC HWIP does not support a {} B key (supported: {:?})",
                    tc.tc_id,
                    key.len(),
                    KMAC_KEY_BYTES
                );
            }
            if label.len() > KMAC_KDF_MAX_LABEL_BYTES {
                bail!(
                    "tc_id {}: label {} B exceeds KMAC HWIP customization limit {} B",
                    tc.tc_id,
                    label.len(),
                    KMAC_KDF_MAX_LABEL_BYTES
                );
            }
            let derived_key = device_kdf(
                timeout,
                spi_console,
                tc.tc_id,
                CryptotestKdfAlgorithm::KmacKdf,
                &mode,
                &key,
                &label,
                &context,
                out_len,
                &mut not_approved,
            )?;
            result_cases.push(KdfKmacResultCase {
                tc_id: tc.tc_id,
                derived_key: hex::encode(derived_key),
            });
            n_run += 1;
        }
        result_groups.push(KdfKmacResultGroup {
            tg_id: tg.tg_id,
            tests: result_cases,
        });
    }
    log::info!(
        "vs_id {}: ran {} KDF-KMAC tests, {} reported non-approved",
        vs.vs_id,
        n_run,
        not_approved
    );

    Ok(KdfKmacResultVectorSet {
        vs_id: vs.vs_id,
        algorithm: vs.algorithm.clone(),
        mode: vs.mode.clone(),
        revision: vs.revision.clone(),
        is_sample: vs.is_sample,
        test_groups: result_groups,
    })
}
