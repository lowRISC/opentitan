// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

//! ACVP Monte Carlo Tests (MCT) for SHA-2/SHA-3 and AES block modes.
//!
//! The device runs each outer iteration (1000 inner iterations, chaining and
//! key shuffle) in a single `Mct` command. The host only records the values of
//! every outer iteration and copies the `next_*` outputs back into the next
//! request; it performs no cryptographic computation.

use anyhow::Result;
use arrayvec::ArrayVec;
use serde::{Deserialize, Serialize};
use std::time::Duration;

use cryptotest_commands::commands::CryptotestCommand;
use cryptotest_commands::mct_commands::{
    CryptotestMctAesInput, CryptotestMctAesMode, CryptotestMctAesOperation, CryptotestMctAesOutput,
    CryptotestMctShaInput, CryptotestMctShaMode, CryptotestMctShaOutput, CryptotestMctSubcommand,
};

use opentitanlib::console::spi::SpiConsoleDevice;
use opentitanlib::test_utils::rpc::{ConsoleRecv, ConsoleSend};

const MCT_OUTER_ITERATIONS: usize = 100;
const MCT_AES_BLOCK_BYTES: usize = 16;
const MCT_CMD_MAX_KEY_BYTES: usize = 32;
const MCT_CMD_MAX_DIGEST_BYTES: usize = 64;

/// Minimum console timeout for one outer MCT iteration (1000 device-side
/// operations), which can be slow under emulation.
const MCT_MIN_TIMEOUT: Duration = Duration::from_secs(600);

/// One entry of the SHA MCT `resultsArray`.
#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct ShaMctResult {
    pub md: String,
}

/// One entry of the AES MCT `resultsArray`.
#[derive(Deserialize, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct AesMctResult {
    pub key: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub iv: Option<String>,
    pub pt: String,
    pub ct: String,
}

fn mct_timeout(timeout: Duration) -> Duration {
    timeout.max(MCT_MIN_TIMEOUT)
}

/// Runs the ACVP SHA "standard" MCT for `algorithm` starting from `seed`.
pub fn run_sha_mct(
    timeout: Duration,
    spi_console: &SpiConsoleDevice,
    algorithm: &str,
    seed: &[u8],
) -> Result<Vec<ShaMctResult>> {
    let mode = match algorithm {
        "SHA2-256" => CryptotestMctShaMode::Sha256,
        "SHA2-384" => CryptotestMctShaMode::Sha384,
        "SHA2-512" => CryptotestMctShaMode::Sha512,
        "SHA3-224" => CryptotestMctShaMode::Sha3_224,
        "SHA3-256" => CryptotestMctShaMode::Sha3_256,
        "SHA3-384" => CryptotestMctShaMode::Sha3_384,
        "SHA3-512" => CryptotestMctShaMode::Sha3_512,
        _ => anyhow::bail!("Unsupported SHA MCT algorithm: {}", algorithm),
    };

    let mut results = Vec::with_capacity(MCT_OUTER_ITERATIONS);
    let mut seed = seed.to_vec();
    for i in 0..MCT_OUTER_ITERATIONS {
        log::debug!("SHA MCT outer iteration {}", i);
        CryptotestCommand::Mct.send(spi_console)?;
        CryptotestMctSubcommand::Sha.send(spi_console)?;
        mode.send(spi_console)?;
        let mut seed_arr: ArrayVec<u8, MCT_CMD_MAX_DIGEST_BYTES> = ArrayVec::new();
        seed_arr.try_extend_from_slice(&seed)?;
        CryptotestMctShaInput {
            seed: seed_arr,
            seed_len: seed.len() as u32,
        }
        .send(spi_console)?;
        let out = CryptotestMctShaOutput::recv(spi_console, mct_timeout(timeout), false, false)?;
        let md = out.md[..out.md_len as usize].to_vec();
        results.push(ShaMctResult {
            md: hex::encode_upper(&md),
        });
        // The device's digest is the next seed.
        seed = md;
    }
    Ok(results)
}

/// Runs the ACVP AES MCT for `algorithm` (ACVP-AES-{ECB,CBC,CFB128,OFB}).
///
/// `input` is PT[0] for encryption and CT[0] for decryption; `iv` is ignored
/// for ECB.
pub fn run_aes_mct(
    timeout: Duration,
    spi_console: &SpiConsoleDevice,
    algorithm: &str,
    encrypt: bool,
    key: &[u8],
    iv: &[u8],
    input: &[u8],
) -> Result<Vec<AesMctResult>> {
    let mode = match algorithm {
        "ACVP-AES-ECB" => CryptotestMctAesMode::Ecb,
        "ACVP-AES-CBC" => CryptotestMctAesMode::Cbc,
        "ACVP-AES-CFB128" => CryptotestMctAesMode::Cfb128,
        "ACVP-AES-OFB" => CryptotestMctAesMode::Ofb,
        _ => anyhow::bail!("Unsupported AES MCT algorithm: {}", algorithm),
    };
    let has_iv = !matches!(mode, CryptotestMctAesMode::Ecb);
    let operation = if encrypt {
        CryptotestMctAesOperation::Encrypt
    } else {
        CryptotestMctAesOperation::Decrypt
    };
    if input.len() != MCT_AES_BLOCK_BYTES || (has_iv && iv.len() != MCT_AES_BLOCK_BYTES) {
        anyhow::bail!("AES MCT input and IV must be one block");
    }

    let mut key = key.to_vec();
    let mut iv: [u8; MCT_AES_BLOCK_BYTES] = if has_iv {
        iv.try_into()?
    } else {
        [0u8; MCT_AES_BLOCK_BYTES]
    };
    let mut input: [u8; MCT_AES_BLOCK_BYTES] = input.try_into()?;

    let mut results = Vec::with_capacity(MCT_OUTER_ITERATIONS);
    for i in 0..MCT_OUTER_ITERATIONS {
        log::debug!("AES MCT outer iteration {}", i);
        CryptotestCommand::Mct.send(spi_console)?;
        CryptotestMctSubcommand::Aes.send(spi_console)?;
        mode.send(spi_console)?;
        operation.send(spi_console)?;
        let mut key_arr: ArrayVec<u8, MCT_CMD_MAX_KEY_BYTES> = ArrayVec::new();
        key_arr.try_extend_from_slice(&key)?;
        CryptotestMctAesInput {
            key: key_arr,
            key_len: key.len() as u32,
            iv: ArrayVec::from(iv),
            input: ArrayVec::from(input),
        }
        .send(spi_console)?;
        let out = CryptotestMctAesOutput::recv(spi_console, mct_timeout(timeout), false, false)?;
        let output = &out.output[..MCT_AES_BLOCK_BYTES];

        let (pt, ct) = if encrypt {
            (hex::encode_upper(input), hex::encode_upper(output))
        } else {
            (hex::encode_upper(output), hex::encode_upper(input))
        };
        results.push(AesMctResult {
            key: hex::encode_upper(&key),
            iv: has_iv.then(|| hex::encode_upper(iv)),
            pt,
            ct,
        });

        // Next outer iteration's Key, IV and input, as computed by the device.
        key = out.next_key[..out.next_key_len as usize].to_vec();
        iv.copy_from_slice(&out.next_iv[..MCT_AES_BLOCK_BYTES]);
        input.copy_from_slice(&out.next_input[..MCT_AES_BLOCK_BYTES]);
    }
    Ok(results)
}
