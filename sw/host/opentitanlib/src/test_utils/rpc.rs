// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
use anyhow::Result;
use crc::{CRC_32_ISO_HDLC, Crc};
use serde::de::DeserializeOwned;
use serde::{Deserialize, Serialize};
use std::time::Duration;
use thiserror::Error;

use crate::impl_serializable_error;
use crate::io::console::ext::{PassFail, PassFailResult};
use crate::io::console::{ConsoleDevice, ConsoleExt};
use crate::regex;
use crate::test_utils::status::Status;

// Bring in the auto-generated sources.
include!(env!("ottf"));

/// Errors related to the OTTF RPC protocol.
#[derive(Error, Debug, Serialize, Deserialize)]
pub enum RpcError {
    #[error(
        "CRC didn't match received json body: computed {computed_crc}, received \
        {received_crc}, body = {msg_body:?}"
    )]
    CrcMismatch {
        computed_crc: u32,
        received_crc: u32,
        msg_body: String,
    },
    #[error("message of {len} bytes is longer than its maximum of {max_size} bytes")]
    MessageTooLong { len: usize, max_size: usize },
}
impl_serializable_error!(RpcError);

pub trait ConsoleSend<T>
where
    T: ConsoleDevice + ?Sized,
{
    fn send(&self, device: &T) -> Result<String>;
    fn send_with_crc(&self, device: &T) -> Result<String>;
    fn send_with_padding(&self, device: &T, max_size: usize) -> Result<String>;
    fn send_with_padding_and_crc(&self, device: &T, max_size: usize, quiet: bool)
    -> Result<String>;
}

impl<T, U> ConsoleSend<T> for U
where
    T: ConsoleDevice + ?Sized,
    U: Serialize,
{
    fn send(&self, device: &T) -> Result<String> {
        let s = serde_json::to_string(self)?;
        log::info!("Sending: {}", s);
        device.write(s.as_bytes())?;
        Ok(s)
    }

    fn send_with_crc(&self, device: &T) -> Result<String> {
        let s = serde_json::to_string(self)?;
        log::info!("Sending: {}", s);
        device.write(s.as_bytes())?;
        let actual_crc = OttfCrc {
            crc: Crc::<u32>::new(&CRC_32_ISO_HDLC).checksum(s.as_bytes()),
        };
        let crc_s = actual_crc.send(device)?;
        Ok(s + &crc_s)
    }

    fn send_with_padding(&self, device: &T, max_size: usize) -> Result<String> {
        let mut s = serde_json::to_string(self)?;
        let pad_len = padding_len(&s, max_size)?;
        let pad_str = ' '.to_string().repeat(pad_len);
        s.insert_str(s.len() - 1, &pad_str);
        device.write(s.as_bytes())?;
        Ok(s)
    }

    fn send_with_padding_and_crc(
        &self,
        device: &T,
        max_size: usize,
        quiet: bool,
    ) -> Result<String> {
        // Craft the UJSON string and pad with whitespace.
        let mut s = serde_json::to_string(self)?;
        let pad_len = padding_len(&s, max_size)?;
        let pad_str = ' '.to_string().repeat(pad_len);
        s.insert_str(s.len() - 1, &pad_str);
        // Craft the CRC and pad with whitespace.
        let actual_crc = OttfCrc {
            crc: Crc::<u32>::new(&CRC_32_ISO_HDLC).checksum(s.as_bytes()),
        };
        let max_crc = OttfCrc { crc: u32::MAX };
        let mut crc_s = serde_json::to_string(&actual_crc)?;
        let max_crc_s = serde_json::to_string(&max_crc)?;
        let crc_pad_str = ' '.to_string().repeat(max_crc_s.len() - crc_s.len());
        crc_s.insert_str(crc_s.len() - 1, &crc_pad_str);
        // Send bytes to the DUT.
        if !quiet {
            log::info!("Sending: {}", s.clone() + &crc_s);
        }
        device.write(s.as_bytes())?;
        device.write(crc_s.as_bytes())?;
        Ok(s + &crc_s)
    }
}

pub trait ConsoleRecv<T>
where
    T: ConsoleDevice + ?Sized,
{
    fn recv(device: &T, timeout: Duration, quiet: bool, skip_crc: bool) -> Result<Self>
    where
        Self: Sized;
}

impl<T, U> ConsoleRecv<T> for U
where
    T: ConsoleDevice + ?Sized,
    U: DeserializeOwned,
{
    fn recv(device: &T, timeout: Duration, quiet: bool, skip_crc: bool) -> Result<Self>
    where
        Self: Sized,
    {
        let device = device.coverage();
        let device: &dyn ConsoleDevice = if quiet { &device } else { &device.logged() };
        let result = device.wait_for_line(
            PassFail(
                regex!(r"RESP_OK:(.*) CRC:([0-9]+)"),
                regex!(r"RESP_ERR:(.*) CRC:([0-9]+)"),
            ),
            timeout,
        )?;
        println!();
        match result {
            PassFailResult::Pass(cap) => {
                let json_str = &cap[1];
                let crc_str = &cap[2];
                if !skip_crc {
                    check_crc(json_str, crc_str)?;
                }
                Ok(serde_json::from_str::<Self>(json_str)?)
            }
            PassFailResult::Fail(cap) => {
                let json_str = &cap[1];
                let crc_str = &cap[2];
                check_crc(json_str, crc_str)?;
                Err(serde_json::from_str::<Status>(json_str)?)?
            }
        }
    }
}

fn padding_len(msg: &str, max_size: usize) -> Result<usize> {
    let len = msg.len();
    max_size
        .checked_sub(len)
        .ok_or_else(|| RpcError::MessageTooLong { len, max_size }.into())
}

fn check_crc(json_str: &str, crc_str: &str) -> Result<()> {
    let crc = crc_str.parse::<u32>()?;
    let actual_crc = Crc::<u32>::new(&CRC_32_ISO_HDLC).checksum(json_str.as_bytes());
    if crc != actual_crc {
        return Err(RpcError::CrcMismatch {
            computed_crc: actual_crc,
            received_crc: crc,
            msg_body: json_str.to_string(),
        }
        .into());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::cell::RefCell;
    use std::task::{Context, Poll};

    /// Records what is sent.
    #[derive(Default)]
    struct MockConsole(RefCell<Vec<u8>>);

    impl ConsoleDevice for MockConsole {
        fn poll_read(&self, _cx: &mut Context<'_>, _buf: &mut [u8]) -> Poll<Result<usize>> {
            Poll::Pending
        }

        fn write(&self, buf: &[u8]) -> Result<()> {
            self.0.borrow_mut().extend_from_slice(buf);
            Ok(())
        }
    }

    #[test]
    fn padding_fills_up_to_max_size() -> Result<()> {
        let device = MockConsole::default();
        let msg = OttfCrc { crc: 1 };
        assert_eq!(msg.send_with_padding(&device, 9)?, r#"{"crc":1}"#);
        assert_eq!(msg.send_with_padding(&device, 12)?, r#"{"crc":1   }"#);
        Ok(())
    }

    #[test]
    fn padding_rejects_messages_above_max_size() {
        let device = MockConsole::default();
        let msg = OttfCrc { crc: 1 };
        assert!(msg.send_with_padding(&device, 8).is_err());
        assert!(msg.send_with_padding_and_crc(&device, 8, true).is_err());
        assert!(device.0.borrow().is_empty());
    }
}
