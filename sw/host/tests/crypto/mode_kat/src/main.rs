// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

use std::thread;
use std::time::Duration;

use anyhow::{Result, bail};
use clap::Parser;

use opentitanlib::app::{TransportWrapper, UartRx};
use opentitanlib::console::spi::SpiConsoleDevice;
use opentitanlib::execute_test;
use opentitanlib::test_utils::init::InitializeTest;
use opentitanlib::test_utils::rpc::{ConsoleRecv, ConsoleSend};
use opentitanlib::uart::console::UartConsole;

mod mode_commands;
use mode_commands::{CmvpModeOperation, CmvpModeOutput};

const HARDENED_BYTE_BOOL_TRUE: u8 = 0xa5;
const HARDENED_BYTE_BOOL_FALSE: u8 = 0x4b;
const LOCK_STATE_ENTROPY: u8 = 0xd6;

const KAT_BIT_HASH_SHA256: u32 = 1 << 0;
const KAT_BIT_HASH_SHA512: u32 = 1 << 2;
const KAT_BIT_RNG: u32 = 1 << 4;

#[derive(Debug, Parser)]
struct Opts {
    #[command(flatten)]
    init: InitializeTest,

    /// Console receive timeout.
    #[arg(long, value_parser = humantime::parse_duration, default_value = "10s")]
    timeout: Duration,

    /// Test to execute: sequence, show_status, on_demand, on_demand_conditional, or mode.
    #[arg(long, default_value = "mode")]
    test: String,
}

fn lock_state_str(val: u8) -> &'static str {
    match val {
        HARDENED_BYTE_BOOL_FALSE => "UNLOCKED",
        HARDENED_BYTE_BOOL_TRUE => "HARD_LOCKED",
        LOCK_STATE_ENTROPY => "ENTROPY_LOCKED",
        _ => "UNKNOWN",
    }
}

fn connect_console<'a>(
    opts: &Opts,
    transport: &'a TransportWrapper,
) -> Result<(
    std::rc::Rc<dyn opentitanlib::io::spi::Target>,
    Duration,
    String,
)> {
    let spi = transport.spi("BOOTSTRAP")?;
    Ok((spi, opts.timeout, opts.init.backend_opts.interface.clone()))
}

fn open_spi_console<'a>(
    spi: &'a dyn opentitanlib::io::spi::Target,
    interface: &str,
    timeout: Duration,
) -> Result<SpiConsoleDevice<'a>> {
    let console = SpiConsoleDevice::new(spi, None, false, Some(interface))?;
    let _ = UartConsole::wait_for(&console, r"Running [^\r\n]*", timeout)?;
    Ok(console)
}

fn send_op(
    console: &SpiConsoleDevice<'_>,
    op: CmvpModeOperation,
    timeout: Duration,
) -> Result<CmvpModeOutput> {
    op.send(console)?;
    let out = CmvpModeOutput::recv(console, timeout, false, false)?;
    log::info!(
        "op={:?} status={:#010x} ok={} show_status={} ({:#04x}) kat_state={:#010x} self_check={:#04x}",
        op,
        out.status,
        out.status_ok,
        lock_state_str(out.show_status),
        out.show_status,
        out.kat_state,
        out.self_check_state
    );
    Ok(out)
}

fn reset_board(transport: &TransportWrapper) -> Result<()> {
    log::info!("Step: Resetting board");
    transport.reset_with_delay(UartRx::Keep, Duration::from_millis(50))?;
    thread::sleep(Duration::from_secs(1));
    Ok(())
}

/// Row 7: Show that the integrity test is performed before the module is operational.
fn test_sequence(opts: &Opts, transport: &TransportWrapper) -> Result<()> {
    log::info!("Test: sequence (row 7 - integrity before operational)");
    {
        let (spi, timeout, iface) = connect_console(opts, transport)?;
        let console = open_spi_console(&*spi, &iface, timeout)?;
        let pre = send_op(&console, CmvpModeOperation::TrySha256, timeout)?;
        if pre.status_ok {
            bail!("Expected TrySha256 to fail before otcrypto_init/integrity check");
        }
    }

    reset_board(transport)?;

    {
        let (spi, timeout, iface) = connect_console(opts, transport)?;
        let console = open_spi_console(&*spi, &iface, timeout)?;
        let init = send_op(&console, CmvpModeOperation::Init, timeout)?;
        if !init.status_ok
            || init.self_check_state != HARDENED_BYTE_BOOL_TRUE
            || init.show_status != HARDENED_BYTE_BOOL_FALSE
        {
            bail!("Expected Init to pass integrity check and enter UNLOCKED state");
        }
        let post = send_op(&console, CmvpModeOperation::TrySha256, timeout)?;
        if !post.status_ok {
            bail!("Expected TrySha256 to succeed after Init");
        }
        CmvpModeOperation::Quit.send(&console)?;
        let _ = UartConsole::wait_for(&console, r"PASS!|FAIL!", timeout)?;
    }
    Ok(())
}

/// Row 33: Show Status service output.
fn test_show_status(opts: &Opts, transport: &TransportWrapper) -> Result<()> {
    log::info!("Test: show_status (row 33)");
    let (spi, timeout, iface) = connect_console(opts, transport)?;
    let console = open_spi_console(&*spi, &iface, timeout)?;
    let init = send_op(&console, CmvpModeOperation::Init, timeout)?;
    if !init.status_ok {
        bail!("Expected Init to succeed");
    }
    let st = send_op(&console, CmvpModeOperation::ShowStatus, timeout)?;
    if st.show_status != HARDENED_BYTE_BOOL_FALSE {
        bail!("Expected UNLOCKED status, got {:#04x}", st.show_status);
    }
    CmvpModeOperation::Quit.send(&console)?;
    let _ = UartConsole::wait_for(&console, r"PASS!|FAIL!", timeout)?;
    Ok(())
}

/// Row 42: On-demand pre-operational integrity self-test via module restart.
fn test_on_demand(opts: &Opts, transport: &TransportWrapper) -> Result<()> {
    log::info!("Test: on_demand (row 42 - integrity check via restart)");
    {
        let (spi, timeout, iface) = connect_console(opts, transport)?;
        let console = open_spi_console(&*spi, &iface, timeout)?;
        let init1 = send_op(&console, CmvpModeOperation::Init, timeout)?;
        if !init1.status_ok || init1.self_check_state != HARDENED_BYTE_BOOL_TRUE {
            bail!("First Init failed integrity check");
        }
    }

    reset_board(transport)?;

    {
        let (spi, timeout, iface) = connect_console(opts, transport)?;
        let console = open_spi_console(&*spi, &iface, timeout)?;
        let pre = send_op(&console, CmvpModeOperation::ShowStatus, timeout)?;
        if pre.self_check_state == HARDENED_BYTE_BOOL_TRUE {
            bail!("Expected self_check_state cleared after reset");
        }
        let init2 = send_op(&console, CmvpModeOperation::Init, timeout)?;
        if !init2.status_ok || init2.self_check_state != HARDENED_BYTE_BOOL_TRUE {
            bail!("Second Init after reset failed integrity check");
        }
        CmvpModeOperation::Quit.send(&console)?;
        let _ = UartConsole::wait_for(&console, r"PASS!|FAIL!", timeout)?;
    }
    Ok(())
}

/// Row 43: On-demand conditional self-tests via module restart.
fn test_on_demand_conditional(opts: &Opts, transport: &TransportWrapper) -> Result<()> {
    log::info!("Test: on_demand_conditional (row 43 - KATs via restart)");
    {
        let (spi, timeout, iface) = connect_console(opts, transport)?;
        let console = open_spi_console(&*spi, &iface, timeout)?;
        let init1 = send_op(&console, CmvpModeOperation::Init, timeout)?;
        if !init1.status_ok {
            bail!("First Init failed");
        }
        let sha1 = send_op(&console, CmvpModeOperation::TrySha256, timeout)?;
        if !sha1.status_ok || (sha1.kat_state & KAT_BIT_HASH_SHA256) == 0 {
            bail!("Expected SHA-256 KAT bit set after first TrySha256");
        }
    }

    reset_board(transport)?;

    {
        let (spi, timeout, iface) = connect_console(opts, transport)?;
        let console = open_spi_console(&*spi, &iface, timeout)?;
        let init2 = send_op(&console, CmvpModeOperation::Init, timeout)?;
        if !init2.status_ok
            || (init2.kat_state & (KAT_BIT_RNG | KAT_BIT_HASH_SHA512))
                != (KAT_BIT_RNG | KAT_BIT_HASH_SHA512)
        {
            bail!("Expected RNG and SHA-512 KATs to re-run on Init after reset");
        }
        if (init2.kat_state & KAT_BIT_HASH_SHA256) != 0 {
            bail!("Expected lazy SHA-256 KAT bit cleared after reset");
        }
        let sha2 = send_op(&console, CmvpModeOperation::TrySha256, timeout)?;
        if !sha2.status_ok || (sha2.kat_state & KAT_BIT_HASH_SHA256) == 0 {
            bail!("Expected SHA-256 KAT to re-run on first use after reset");
        }
        CmvpModeOperation::Quit.send(&console)?;
        let _ = UartConsole::wait_for(&console, r"PASS!|FAIL!", timeout)?;
    }
    Ok(())
}

/// Row 47: Error state entry and recovery via module reset.
fn test_mode(opts: &Opts, transport: &TransportWrapper) -> Result<()> {
    log::info!("Test: mode (row 47 - reset recovers from error state)");
    {
        let (spi, timeout, iface) = connect_console(opts, transport)?;
        let console = open_spi_console(&*spi, &iface, timeout)?;
        let init = send_op(&console, CmvpModeOperation::Init, timeout)?;
        if !init.status_ok {
            bail!("Initial Init failed");
        }
        let fault = send_op(&console, CmvpModeOperation::ForceFault, timeout)?;
        if fault.show_status != HARDENED_BYTE_BOOL_TRUE {
            bail!("Expected HARD_LOCKED after ForceFault");
        }
        let blocked_sha = send_op(&console, CmvpModeOperation::TrySha256, timeout)?;
        if blocked_sha.status_ok {
            bail!("Expected TrySha256 rejected while locked");
        }
        let blocked_int = send_op(&console, CmvpModeOperation::IntegrityCheck, timeout)?;
        if blocked_int.status_ok {
            bail!("Expected IntegrityCheck rejected while locked");
        }
    }

    reset_board(transport)?;

    {
        let (spi, timeout, iface) = connect_console(opts, transport)?;
        let console = open_spi_console(&*spi, &iface, timeout)?;
        let init_after = send_op(&console, CmvpModeOperation::Init, timeout)?;
        if !init_after.status_ok || init_after.show_status != HARDENED_BYTE_BOOL_FALSE {
            bail!("Expected Init to recover to UNLOCKED after reset");
        }
        let sha_after = send_op(&console, CmvpModeOperation::TrySha256, timeout)?;
        if !sha_after.status_ok {
            bail!("Expected TrySha256 to succeed after reset recovery");
        }
        CmvpModeOperation::Quit.send(&console)?;
        let _ = UartConsole::wait_for(&console, r"PASS!|FAIL!", timeout)?;
    }
    Ok(())
}

fn main() -> Result<()> {
    let opts = Opts::parse();
    opts.init.init_logging();
    let transport = opts.init.init_target()?;

    match opts.test.as_str() {
        "sequence" => {
            execute_test!(test_sequence, &opts, &transport);
        }
        "show_status" => {
            execute_test!(test_show_status, &opts, &transport);
        }
        "on_demand" => {
            execute_test!(test_on_demand, &opts, &transport);
        }
        "on_demand_conditional" => {
            execute_test!(test_on_demand_conditional, &opts, &transport);
        }
        "mode" => {
            execute_test!(test_mode, &opts, &transport);
        }
        other => bail!("Invalid --test value: {other}"),
    }

    Ok(())
}
