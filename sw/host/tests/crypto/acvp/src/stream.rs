// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

//! Chunked ("streaming") transfer helpers for messages that exceed the
//! single-shot command buffers. See
//! sw/device/tests/crypto/cryptotest/json/stream_commands.h for the protocol.
//! The host only splits the input into chunks and concatenates the device's
//! output chunks; all cryptographic processing happens on the device.

use anyhow::Result;
use arrayvec::ArrayVec;
use std::time::Duration;

use cryptotest_commands::commands::CryptotestCommand;
use cryptotest_commands::stream_commands::{
    CryptotestStreamAck, CryptotestStreamAesInit, CryptotestStreamAesMode, CryptotestStreamChunk,
    CryptotestStreamGcmFinalInput, CryptotestStreamGcmFinalOutput, CryptotestStreamGcmInit,
    CryptotestStreamHashDigest, CryptotestStreamHashMode, CryptotestStreamOperation,
    CryptotestStreamSubcommand,
};

use opentitanlib::console::spi::SpiConsoleDevice;
use opentitanlib::test_utils::rpc::{ConsoleRecv, ConsoleSend};

/// Maximum bytes per chunk (STREAM_CMD_CHUNK_BYTES). Multiple of the AES
/// block size so every non-final chunk is block aligned.
pub const STREAM_CHUNK_BYTES: usize = 1024;
const STREAM_CMD_MAX_KEY_BYTES: usize = 32;
const STREAM_CMD_AES_BLOCK_BYTES: usize = 16;
const STREAM_CMD_MAX_TAG_BYTES: usize = 16;

fn send_subcommand(spi_console: &SpiConsoleDevice, sub: CryptotestStreamSubcommand) -> Result<()> {
    CryptotestCommand::Stream.send(spi_console)?;
    sub.send(spi_console)?;
    Ok(())
}

fn send_chunk(spi_console: &SpiConsoleDevice, data: &[u8]) -> Result<()> {
    let mut arr: ArrayVec<u8, STREAM_CHUNK_BYTES> = ArrayVec::new();
    arr.try_extend_from_slice(data)?;
    CryptotestStreamChunk {
        data: arr,
        data_len: data.len() as u32,
    }
    .send(spi_console)?;
    Ok(())
}

/// Hashes `msg` on the device with Init/Update/Final.
pub fn hash(
    timeout: Duration,
    spi_console: &SpiConsoleDevice,
    mode: CryptotestStreamHashMode,
    msg: &[u8],
) -> Result<Vec<u8>> {
    send_subcommand(spi_console, CryptotestStreamSubcommand::HashInit)?;
    mode.send(spi_console)?;
    CryptotestStreamAck::recv(spi_console, timeout, false, false)?;
    for chunk in msg.chunks(STREAM_CHUNK_BYTES) {
        send_subcommand(spi_console, CryptotestStreamSubcommand::HashUpdate)?;
        send_chunk(spi_console, chunk)?;
        CryptotestStreamAck::recv(spi_console, timeout, false, false)?;
    }
    send_subcommand(spi_console, CryptotestStreamSubcommand::HashFinal)?;
    let out = CryptotestStreamHashDigest::recv(spi_console, timeout, false, false)?;
    Ok(out.digest[..out.digest_len as usize].to_vec())
}

/// Encrypts/decrypts `input` on the device with an AES block mode, chunk by
/// chunk with the IV chained on the device.
pub fn aes(
    timeout: Duration,
    spi_console: &SpiConsoleDevice,
    mode: CryptotestStreamAesMode,
    encrypt: bool,
    key: &[u8],
    iv: &[u8; STREAM_CMD_AES_BLOCK_BYTES],
    input: &[u8],
) -> Result<Vec<u8>> {
    send_subcommand(spi_console, CryptotestStreamSubcommand::AesInit)?;
    mode.send(spi_console)?;
    if encrypt {
        CryptotestStreamOperation::Encrypt.send(spi_console)?;
    } else {
        CryptotestStreamOperation::Decrypt.send(spi_console)?;
    }
    let mut key_arr: ArrayVec<u8, STREAM_CMD_MAX_KEY_BYTES> = ArrayVec::new();
    key_arr.try_extend_from_slice(key)?;
    CryptotestStreamAesInit {
        key: key_arr,
        key_len: key.len() as u32,
        iv: ArrayVec::from(*iv),
    }
    .send(spi_console)?;
    CryptotestStreamAck::recv(spi_console, timeout, false, false)?;

    let mut output = Vec::with_capacity(input.len());
    for chunk in input.chunks(STREAM_CHUNK_BYTES) {
        send_subcommand(spi_console, CryptotestStreamSubcommand::AesUpdate)?;
        send_chunk(spi_console, chunk)?;
        let out = CryptotestStreamChunk::recv(spi_console, timeout, false, false)?;
        output.extend_from_slice(&out.data[..out.data_len as usize]);
    }
    send_subcommand(spi_console, CryptotestStreamSubcommand::AesFinal)?;
    CryptotestStreamAck::recv(spi_console, timeout, false, false)?;
    Ok(output)
}

/// Result of a streamed AES-GCM operation.
pub struct GcmResult {
    pub output: Vec<u8>,
    pub tag: Vec<u8>,
    pub tag_valid: bool,
}

/// AES-GCM on the device with Init/UpdateAad/Update/Final. `tag` is the
/// expected tag for decryption and ignored for encryption.
#[allow(clippy::too_many_arguments)]
pub fn gcm(
    timeout: Duration,
    spi_console: &SpiConsoleDevice,
    encrypt: bool,
    key: &[u8],
    iv: &[u8],
    aad: &[u8],
    input: &[u8],
    tag: &[u8],
    tag_len: usize,
) -> Result<GcmResult> {
    send_subcommand(spi_console, CryptotestStreamSubcommand::GcmInit)?;
    if encrypt {
        CryptotestStreamOperation::Encrypt.send(spi_console)?;
    } else {
        CryptotestStreamOperation::Decrypt.send(spi_console)?;
    }
    let mut key_arr: ArrayVec<u8, STREAM_CMD_MAX_KEY_BYTES> = ArrayVec::new();
    key_arr.try_extend_from_slice(key)?;
    let mut iv_arr: ArrayVec<u8, STREAM_CMD_AES_BLOCK_BYTES> = ArrayVec::new();
    iv_arr.try_extend_from_slice(iv)?;
    CryptotestStreamGcmInit {
        key: key_arr,
        key_len: key.len() as u32,
        iv: iv_arr,
        iv_len: iv.len() as u32,
    }
    .send(spi_console)?;
    CryptotestStreamAck::recv(spi_console, timeout, false, false)?;

    for chunk in aad.chunks(STREAM_CHUNK_BYTES) {
        send_subcommand(spi_console, CryptotestStreamSubcommand::GcmUpdateAad)?;
        send_chunk(spi_console, chunk)?;
        CryptotestStreamAck::recv(spi_console, timeout, false, false)?;
    }

    let mut output = Vec::with_capacity(input.len());
    for chunk in input.chunks(STREAM_CHUNK_BYTES) {
        send_subcommand(spi_console, CryptotestStreamSubcommand::GcmUpdate)?;
        send_chunk(spi_console, chunk)?;
        let out = CryptotestStreamChunk::recv(spi_console, timeout, false, false)?;
        output.extend_from_slice(&out.data[..out.data_len as usize]);
    }

    send_subcommand(spi_console, CryptotestStreamSubcommand::GcmFinal)?;
    let mut tag_arr: ArrayVec<u8, STREAM_CMD_MAX_TAG_BYTES> = ArrayVec::new();
    if encrypt {
        tag_arr.try_extend_from_slice(&vec![0u8; tag_len])?;
    } else {
        tag_arr.try_extend_from_slice(tag)?;
    }
    CryptotestStreamGcmFinalInput {
        tag: tag_arr,
        tag_len: tag_len as u32,
    }
    .send(spi_console)?;
    let fin = CryptotestStreamGcmFinalOutput::recv(spi_console, timeout, false, false)?;
    output.extend_from_slice(&fin.data[..fin.data_len as usize]);
    Ok(GcmResult {
        output,
        tag: fin.tag[..fin.tag_len as usize].to_vec(),
        tag_valid: fin.tag_valid,
    })
}
