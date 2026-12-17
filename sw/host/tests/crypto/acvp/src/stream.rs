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
    CryptotestStreamCshakeInit, CryptotestStreamCshakeMctInput, CryptotestStreamCshakeMctOutput,
    CryptotestStreamGcmFinalInput, CryptotestStreamGcmFinalOutput, CryptotestStreamGcmInit,
    CryptotestStreamHashDigest, CryptotestStreamHashMode, CryptotestStreamKmacInit,
    CryptotestStreamOperation, CryptotestStreamReadOutputReq, CryptotestStreamShakeInit,
    CryptotestStreamSubcommand,
};

use opentitanlib::console::spi::SpiConsoleDevice;
use opentitanlib::test_utils::rpc::{ConsoleRecv, ConsoleSend};

/// Maximum bytes per chunk (STREAM_CMD_CHUNK_BYTES). Multiple of the AES
/// block size so every non-final chunk is block aligned.
pub const STREAM_CHUNK_BYTES: usize = 1024;
/// Largest message the device buffers for the one-shot SHA-3 family
/// (STREAM_CMD_MAX_BUFFERED_HASH_BYTES).
pub const STREAM_MAX_BUFFERED_HASH_BYTES: usize = 8192;
/// Largest XOF output the device holds (STREAM_CMD_MAX_XOF_OUT_BYTES).
pub const STREAM_MAX_XOF_OUT_BYTES: usize = 8192;
const STREAM_CMD_MAX_KEY_BYTES: usize = 32;
const STREAM_CMD_MAX_KMAC_KEY_BYTES: usize = 64;
const STREAM_CMD_MAX_PREFIX_BYTES: usize = 36;
const STREAM_CMD_MCT_MSG_BYTES: usize = 32;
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

fn read_output(
    timeout: Duration,
    spi_console: &SpiConsoleDevice,
    total_len: usize,
) -> Result<Vec<u8>> {
    let mut out = Vec::with_capacity(total_len);
    let mut offset = 0usize;
    while offset < total_len {
        let len = (total_len - offset).min(STREAM_CHUNK_BYTES);
        send_subcommand(spi_console, CryptotestStreamSubcommand::ReadOutput)?;
        CryptotestStreamReadOutputReq {
            offset: offset as u32,
            len: len as u32,
        }
        .send(spi_console)?;
        let chunk = CryptotestStreamChunk::recv(spi_console, timeout, false, false)?;
        out.extend_from_slice(&chunk.data[..chunk.data_len as usize]);
        offset += chunk.data_len as usize;
    }
    Ok(out)
}

/// Runs KMAC-128/256 via approved `otcrypto_kmac` with chunked input/output.
pub fn kmac(
    timeout: Duration,
    spi_console: &SpiConsoleDevice,
    is_kmac256: bool,
    key: &[u8],
    msg: &[u8],
    cust: &[u8],
    out_len: usize,
) -> Result<Vec<u8>> {
    send_subcommand(spi_console, CryptotestStreamSubcommand::KmacInit)?;
    let mut key_arr: ArrayVec<u8, STREAM_CMD_MAX_KMAC_KEY_BYTES> = ArrayVec::new();
    key_arr.try_extend_from_slice(key)?;
    let mut cust_arr: ArrayVec<u8, STREAM_CMD_MAX_PREFIX_BYTES> = ArrayVec::new();
    cust_arr.try_extend_from_slice(cust)?;
    CryptotestStreamKmacInit {
        is_kmac256,
        key: key_arr,
        key_len: key.len() as u32,
        cust: cust_arr,
        cust_len: cust.len() as u32,
        out_len: out_len as u32,
    }
    .send(spi_console)?;
    CryptotestStreamAck::recv(spi_console, timeout, false, false)?;

    for chunk in msg.chunks(STREAM_CHUNK_BYTES) {
        send_subcommand(spi_console, CryptotestStreamSubcommand::KmacUpdate)?;
        send_chunk(spi_console, chunk)?;
        CryptotestStreamAck::recv(spi_console, timeout, false, false)?;
    }

    send_subcommand(spi_console, CryptotestStreamSubcommand::KmacFinal)?;
    let ack = CryptotestStreamAck::recv(spi_console, timeout, false, false)?;
    read_output(timeout, spi_console, ack.total_len as usize)
}

/// Runs cSHAKE-128/256 via approved `otcrypto_cshake{128,256}` with chunked I/O.
pub fn cshake(
    timeout: Duration,
    spi_console: &SpiConsoleDevice,
    is_cshake256: bool,
    msg: &[u8],
    func_name: &[u8],
    cust: &[u8],
    out_len: usize,
) -> Result<Vec<u8>> {
    send_subcommand(spi_console, CryptotestStreamSubcommand::CshakeInit)?;
    let mut fn_arr: ArrayVec<u8, STREAM_CMD_MAX_PREFIX_BYTES> = ArrayVec::new();
    fn_arr.try_extend_from_slice(func_name)?;
    let mut cust_arr: ArrayVec<u8, STREAM_CMD_MAX_PREFIX_BYTES> = ArrayVec::new();
    cust_arr.try_extend_from_slice(cust)?;
    CryptotestStreamCshakeInit {
        is_cshake256,
        func_name: fn_arr,
        func_name_len: func_name.len() as u32,
        cust: cust_arr,
        cust_len: cust.len() as u32,
        out_len: out_len as u32,
    }
    .send(spi_console)?;
    CryptotestStreamAck::recv(spi_console, timeout, false, false)?;

    for chunk in msg.chunks(STREAM_CHUNK_BYTES) {
        send_subcommand(spi_console, CryptotestStreamSubcommand::CshakeUpdate)?;
        send_chunk(spi_console, chunk)?;
        CryptotestStreamAck::recv(spi_console, timeout, false, false)?;
    }

    send_subcommand(spi_console, CryptotestStreamSubcommand::CshakeFinal)?;
    let ack = CryptotestStreamAck::recv(spi_console, timeout, false, false)?;
    read_output(timeout, spi_console, ack.total_len as usize)
}

/// Runs SHAKE-128/256 via approved `otcrypto_shake{128,256}` with chunked I/O.
pub fn shake(
    timeout: Duration,
    spi_console: &SpiConsoleDevice,
    is_shake256: bool,
    msg: &[u8],
    out_len: usize,
) -> Result<Vec<u8>> {
    send_subcommand(spi_console, CryptotestStreamSubcommand::ShakeInit)?;
    CryptotestStreamShakeInit {
        is_shake256,
        out_len: out_len as u32,
    }
    .send(spi_console)?;
    CryptotestStreamAck::recv(spi_console, timeout, false, false)?;

    for chunk in msg.chunks(STREAM_CHUNK_BYTES) {
        send_subcommand(spi_console, CryptotestStreamSubcommand::ShakeUpdate)?;
        send_chunk(spi_console, chunk)?;
        CryptotestStreamAck::recv(spi_console, timeout, false, false)?;
    }

    send_subcommand(spi_console, CryptotestStreamSubcommand::ShakeFinal)?;
    let ack = CryptotestStreamAck::recv(spi_console, timeout, false, false)?;
    read_output(timeout, spi_console, ack.total_len as usize)
}

/// Result of one outer cSHAKE MCT iteration: the last digest and the inputs
/// for the next iteration.
pub struct CshakeMctIter {
    pub digest: Vec<u8>,
    pub next_output_len: u32,
    pub next_msg: Vec<u8>,
    pub next_cust: Vec<u8>,
}

/// Runs one outer iteration (1000 inner rounds) of ACVP cSHAKE MCT on device.
#[allow(clippy::too_many_arguments)]
pub fn cshake_mct_iter(
    timeout: Duration,
    spi_console: &SpiConsoleDevice,
    is_cshake256: bool,
    hex_customization: bool,
    min_out_len: u32,
    max_out_len: u32,
    out_len_increment: u32,
    output_len: u32,
    msg: &[u8],
    cust: &[u8],
) -> Result<CshakeMctIter> {
    let mct_timeout = timeout.max(Duration::from_secs(600));
    send_subcommand(spi_console, CryptotestStreamSubcommand::CshakeMctIter)?;
    let mut msg_arr: ArrayVec<u8, STREAM_CMD_MCT_MSG_BYTES> = ArrayVec::new();
    msg_arr.try_extend_from_slice(msg)?;
    let mut cust_arr: ArrayVec<u8, STREAM_CMD_MAX_PREFIX_BYTES> = ArrayVec::new();
    cust_arr.try_extend_from_slice(cust)?;
    CryptotestStreamCshakeMctInput {
        is_cshake256,
        hex_customization,
        min_out_len,
        max_out_len,
        out_len_increment,
        output_len,
        msg: msg_arr,
        msg_len: msg.len() as u32,
        cust: cust_arr,
        cust_len: cust.len() as u32,
    }
    .send(spi_console)?;
    let out = CryptotestStreamCshakeMctOutput::recv(spi_console, mct_timeout, false, false)?;
    let digest = read_output(timeout, spi_console, out.digest_len as usize)?;
    Ok(CshakeMctIter {
        digest,
        next_output_len: out.next_output_len,
        next_msg: out.next_msg.to_vec(),
        next_cust: out.next_cust[..out.next_cust_len as usize].to_vec(),
    })
}
