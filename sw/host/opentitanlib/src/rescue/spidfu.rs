// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

use anyhow::{Result, bail};
use std::cell::RefCell;
use std::rc::Rc;
use std::time::{Duration, Instant};
use zerocopy::{Immutable, IntoBytes};

use crate::app::{TransportWrapper, UartRx};
use crate::chip::rom_error::RomError;
use crate::io::spi::Target;
use crate::rescue::dfu::*;
use crate::rescue::{EntryMode, Rescue, RescueError, RescueMode, RescueParams};
use crate::spiflash::SpiFlash;
use crate::spiflash::sfdp::Sdfu;

#[repr(C)]
#[derive(Default, Debug, Immutable, IntoBytes)]
struct SetupData {
    request_type: u8,
    request: u8,
    value: u16,
    index: u16,
    length: u16,
}

pub struct SpiDfu {
    spi: Rc<dyn Target>,
    flash: RefCell<SpiFlash>,
    sdfu: RefCell<Sdfu>,
    params: RescueParams,
    reset_delay: Duration,
    enter_delay: Duration,
}

impl SpiDfu {
    const SET_INTERFACE: u8 = 0x0b;

    pub fn new(spi: Rc<dyn Target>, params: RescueParams) -> Self {
        SpiDfu {
            spi,
            flash: RefCell::default(),
            sdfu: RefCell::default(),
            params,
            reset_delay: Duration::from_millis(50),
            enter_delay: Duration::from_secs(5),
        }
    }

    fn wait_for_device(spi: &dyn Target, timeout: Duration) -> Result<SpiFlash> {
        let deadline = Instant::now() + timeout;
        loop {
            match SpiFlash::from_spi(spi) {
                Ok(flash) => return Ok(flash),
                Err(e) => {
                    if Instant::now() < deadline {
                        std::thread::sleep(Duration::from_millis(100));
                    } else {
                        return Err(e);
                    }
                }
            }
        }
    }
}

impl Rescue for SpiDfu {
    fn enter(&self, transport: &TransportWrapper, mode: EntryMode) -> Result<()> {
        log::info!(
            "Setting {:?}({}) to trigger rescue mode.",
            self.params.trigger,
            self.params.value
        );
        self.params.set_trigger(transport, true)?;
        match mode {
            EntryMode::Reset => transport.reset_with_delay(UartRx::Keep, self.reset_delay)?,
            EntryMode::Reboot => {
                self.reboot()?;
                // Give the chip a chance to reset before attempting to re-read
                // the SFDP from the SPI device.
                std::thread::sleep(Duration::from_millis(100));
            }
            EntryMode::None => {}
        }

        let flash = Self::wait_for_device(&*self.spi, self.enter_delay);
        log::info!("Rescue triggered; clearing trigger condition.");
        self.params.set_trigger(transport, false)?;
        let mut flash = flash?;
        log::info!("Flash = {:?}", flash.sfdp);
        if let Some(sdfu) = flash.sfdp.as_ref().and_then(|sfdp| sfdp.sdfu.as_ref()) {
            self.sdfu.replace(sdfu.clone());
        } else {
            return Err(RescueError::NotFound(
                "Could not find SDFU parameters in the SDFP table".into(),
            )
            .into());
        }
        flash.set_address_mode_auto(&*self.spi)?;
        // The device needs every page of a block, also pages of 0xFF.
        flash.program_ff_optimization = false;
        self.flash.replace(flash);
        Ok(())
    }

    fn set_mode(&self, mode: RescueMode) -> Result<()> {
        let setting = match mode {
            // FIXME: Remap "send" modes to their corresponding "recv" mode.
            // The firmware will stage the recv data, then enter the send mode.
            RescueMode::Rescue => RescueMode::Rescue,
            RescueMode::RescueB => RescueMode::RescueB,
            RescueMode::DeviceId => RescueMode::DeviceId,
            RescueMode::BootLog => RescueMode::BootLog,
            RescueMode::BootSvcReq => RescueMode::BootSvcRsp,
            RescueMode::BootSvcRsp => RescueMode::BootSvcRsp,
            RescueMode::OwnerBlock => RescueMode::GetOwnerPage0,
            RescueMode::GetOwnerPage0 => RescueMode::GetOwnerPage0,
            _ => bail!(RescueError::BadMode(format!(
                "mode {mode:?} not supported by DFU"
            ))),
        };

        log::info!("Mode {mode} is AltSetting {setting}");
        let setting = u32::from(setting);
        // This is a proprietary version of the standard USB SetInterface command.
        self.write_control(
            DfuRequestType::Vendor.into(),
            Self::SET_INTERFACE,
            (setting >> 16) as u16,
            setting as u16,
            &[],
        )?;
        Ok(())
    }

    fn set_speed(&self, _speed: u32) -> Result<u32> {
        log::warn!("set_speed is not implemented for DFU");
        Ok(0)
    }

    fn reboot(&self) -> Result<()> {
        SpiFlash::chip_reset(&*self.spi)?;
        Ok(())
    }

    fn send(&self, data: &[u8]) -> Result<()> {
        let sdfu = self.sdfu.borrow();
        for chunk in data.chunks(sdfu.dfu_size as usize) {
            let _ = self.download(chunk)?;
            let status = loop {
                let status = self.get_status()?;
                match status.state() {
                    DfuState::DnLoadIdle | DfuState::Error => {
                        break status;
                    }
                    _ => {
                        std::thread::sleep(Duration::from_millis(status.poll_timeout() as u64));
                    }
                }
            };
            status.status()?;
        }
        // Send a zero-length chunk to signal the end.
        let _ = self.download(&[])?;
        let status = self.get_status()?;
        log::warn!("State after DFU download: {}", status.state());
        status.status()?;
        Ok(())
    }

    fn recv(&self) -> Result<Vec<u8>> {
        let sdfu = self.sdfu.borrow();
        let mut data = vec![0u8; sdfu.dfu_size as usize];
        /*
         * FIXME: what am I supposed to do here?
         * The spec seems to indicate that I should keep performing `upload` until I get back a
         * short or zero length packet.
        let mut offset = 0;
        loop {
            log::info!("upload at {offset}");
            let length = self.upload(&mut data[offset..])?;
            if length == 0 || length < data.len() - offset {
                break;
            }
            offset += length;
        }
        */
        self.upload(&mut data)?;
        let status = self.get_status()?;
        log::warn!("State after DFU upload: {}", status.state());
        status.status()?;
        Ok(data)
    }
}

impl DfuOperations for SpiDfu {
    fn get_interface(&self) -> u8 {
        0
    }

    // Implement a USB-like control write transaction using OpenTitan's SPI interface.
    // - Prepare an 8-byte SetupData structure and write it to the Mailbox.
    //   Note: `flash.program` polls the SPI status BUSY bit for completion.
    // - Read the Setup status back from the mailbox.  The status will be a
    //   single 4-byte word of type `RomError`.
    // - Write the data phase of the control transaction to SPI addresss 0.
    fn write_control(
        &self,
        request_type: u8,
        request: u8,
        value: u16,
        index: u16,
        data: &[u8],
    ) -> Result<usize> {
        let setup = SetupData {
            request_type,
            request,
            value,
            index,
            length: data.len().try_into()?,
        };
        let flash = self.flash.borrow();
        let sdfu = self.sdfu.borrow();
        flash.program(&*self.spi, sdfu.mailbox_address, setup.as_bytes())?;

        let mut result = [0u8; 4];
        flash.read(&*self.spi, sdfu.mailbox_address, &mut result)?;
        Result::<(), RomError>::from(RomError(u32::from_le_bytes(result)))?;

        flash.program(&*self.spi, 0, data)?;
        Ok(data.len())
    }

    // Implement a USB-like control read transaction using OpenTitan's SPI interface.
    // - Prepare an 8-byte SetupData structure and write it to the Mailbox.
    //   Note: `flash.program` polls the SPI status BUSY bit for completion.
    // - Read the Setup status back from the mailbox.  The status will be a
    //   single 4-byte word of type `RomError`.
    // - Read the data phase from SPI address 0.
    fn read_control(
        &self,
        request_type: u8,
        request: u8,
        value: u16,
        index: u16,
        data: &mut [u8],
    ) -> Result<usize> {
        let setup = SetupData {
            request_type,
            request,
            value,
            index,
            length: data.len().try_into()?,
        };
        let flash = self.flash.borrow();
        let sdfu = self.sdfu.borrow();
        flash.program(&*self.spi, sdfu.mailbox_address, setup.as_bytes())?;

        let mut result = [0u8; 4];
        flash.read(&*self.spi, sdfu.mailbox_address, &mut result)?;
        Result::<(), RomError>::from(RomError(u32::from_le_bytes(result)))?;

        flash.read(&*self.spi, 0, data)?;
        Ok(data.len())
    }
}

#[cfg(test)]
mod test {
    use super::*;
    use crate::app::TransportWrapperBuilder;
    use crate::chip::boot_svc::BootSlot;
    use crate::io::eeprom::Transaction;
    use crate::io::spi::{AssertChipSelect, MaxSizes, Transfer, TransferMode};
    use crate::rescue::{RescueProtocol, RescueTrigger};
    use crate::transport::EmptyTransport;
    use std::cell::Cell;

    const MAILBOX: u32 = 0x800;

    // The SFDP table of the ROM_EXT: the bytes of kRescueSfdpTable in sfdp.c.
    const SFDP: [u8; 76] = [
        0x53, 0x46, 0x44, 0x50, 0x05, 0x01, 0x01, 0xff, 0x00, 0x00, 0x01, 0x09, 0x18, 0x00, 0x00,
        0xff, 0xef, 0x00, 0x01, 0x04, 0x3c, 0x00, 0x00, 0x0c, 0xfd, 0x20, 0x80, 0xff, 0xff, 0x7f,
        0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xee, 0xff, 0xff, 0xff, 0xff,
        0xff, 0x00, 0x00, 0xff, 0xff, 0x00, 0x00, 0x0c, 0x20, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x53, 0x44, 0x46, 0x55, 0x10, 0x00, 0x01, 0x00, 0x00, 0x08, 0x00, 0x00, 0x00, 0x04, 0x00,
        0x08,
    ];

    // A fake of the SPI-DFU device. It accepts every request and block, and
    // writes at most the prepared bytes for an upload into its read buffer, as
    // rescue_spi.c does. The prepared status follows an upload or the empty block
    // that ends a download.
    struct FakeSpi {
        buffer: RefCell<Vec<u8>>,
        upload: Vec<u8>,
        last_status: [u8; 6],
        downloading: Cell<bool>,
        // Address and data of each PAGE_PROGRAM outside of the mailbox.
        pages: RefCell<Vec<(u32, Vec<u8>)>>,
    }

    impl FakeSpi {
        fn new(upload: &[u8], last_status: [u8; 6]) -> Rc<Self> {
            Rc::new(FakeSpi {
                buffer: RefCell::new(vec![0xEE; 2048]),
                upload: upload.to_vec(),
                last_status,
                downloading: Cell::new(false),
                pages: RefCell::default(),
            })
        }

        fn setup(&self, setup: &[u8]) {
            let answer = match setup[1] {
                1 => {
                    self.downloading.set(setup[6..8] != [0, 0]);
                    vec![]
                }
                2 => self.upload.clone(),
                3 if self.downloading.get() => STATUS_BLOCK.to_vec(),
                3 => self.last_status.to_vec(),
                _ => vec![],
            };
            self.buffer.borrow_mut()[..answer.len()].copy_from_slice(&answer);
        }
    }

    impl Target for FakeSpi {
        fn get_transfer_mode(&self) -> Result<TransferMode> {
            unimplemented!()
        }
        fn set_transfer_mode(&self, _mode: TransferMode) -> Result<()> {
            unimplemented!()
        }
        fn get_bits_per_word(&self) -> Result<u32> {
            unimplemented!()
        }
        fn set_bits_per_word(&self, _bits_per_word: u32) -> Result<()> {
            unimplemented!()
        }
        fn get_max_speed(&self) -> Result<u32> {
            unimplemented!()
        }
        fn set_max_speed(&self, _max_speed: u32) -> Result<()> {
            unimplemented!()
        }
        fn supports_bidirectional_transfer(&self) -> Result<bool> {
            unimplemented!()
        }
        fn supports_tpm_poll(&self) -> Result<bool> {
            unimplemented!()
        }
        fn get_max_transfer_count(&self) -> Result<usize> {
            unimplemented!()
        }
        fn get_max_transfer_sizes(&self) -> Result<MaxSizes> {
            Ok(MaxSizes {
                read: 4096,
                write: 4096,
            })
        }
        fn run_transaction(&self, _transaction: &mut [Transfer]) -> Result<()> {
            unimplemented!()
        }
        fn assert_cs(self: Rc<Self>) -> Result<AssertChipSelect> {
            unimplemented!()
        }
        fn run_eeprom_transactions(&self, transactions: &mut [Transaction]) -> Result<()> {
            for transaction in transactions {
                match transaction {
                    Transaction::Read(cmd, buf) => {
                        let address = cmd.get_address() as usize;
                        if cmd.get_opcode()[0] == SpiFlash::READ_SFDP {
                            buf.fill(0xFF);
                            buf[..SFDP.len()].copy_from_slice(&SFDP);
                        } else if address == MAILBOX as usize {
                            buf.copy_from_slice(&u32::from(RomError::Ok).to_le_bytes());
                        } else {
                            buf.copy_from_slice(&self.buffer.borrow()[..buf.len()]);
                        }
                    }
                    Transaction::Write(cmd, data) => {
                        assert_eq!(cmd.get_opcode()[0], SpiFlash::PAGE_PROGRAM);
                        if cmd.get_address() == MAILBOX {
                            self.setup(data);
                        } else {
                            self.pages
                                .borrow_mut()
                                .push((cmd.get_address(), data.to_vec()));
                        }
                    }
                    _ => {}
                }
            }
            Ok(())
        }
    }

    // Answers to DFU_GETSTATUS: status, poll timeout (3 bytes), state, string.
    const STATUS_OK: [u8; 6] = [DfuError::Ok.0, 0, 0, 0, DfuState::Idle.0, 0];
    const STATUS_BLOCK: [u8; 6] = [DfuError::Ok.0, 0, 0, 0, DfuState::DnLoadIdle.0, 0];
    const STATUS_ERROR: [u8; 6] = [DfuError::Vendor.0, 0, 0, 0, DfuState::Error.0, 0];

    // Enter rescue through the production path.
    fn rescue(spi: &Rc<FakeSpi>) -> SpiDfu {
        let params = RescueParams {
            protocol: RescueProtocol::SpiDfu,
            trigger: RescueTrigger::Gpio,
            value: "NULL".into(),
            spi: Default::default(),
            uart: Default::default(),
            usb_serial: None,
            enter_delay: Duration::ZERO,
        };
        let transport = TransportWrapperBuilder::new("fake".into(), false)
            .build(Box::new(EmptyTransport))
            .unwrap();
        let rescue = SpiDfu::new(spi.clone(), params);
        rescue.enter(&transport, EntryMode::None).unwrap();
        rescue
    }

    fn pages(data: &[u8]) -> Vec<(u32, Vec<u8>)> {
        (0..)
            .step_by(256)
            .zip(data.chunks(256).map(Vec::from))
            .collect()
    }

    #[test]
    fn test_send_final_status() -> Result<()> {
        let data = [0xA5; 2048];
        let spi = FakeSpi::new(&[], STATUS_OK);
        rescue(&spi).send(&data)?;
        assert_eq!(*spi.pages.borrow(), pages(&data));
        let spi = FakeSpi::new(&[], STATUS_ERROR);
        let error = rescue(&spi).send(&data).unwrap_err();
        assert_eq!(error.downcast::<DfuError>()?, DfuError::Vendor);
        Ok(())
    }

    #[test]
    fn test_recv_final_status() -> Result<()> {
        let data = [0xA5; 2048];
        assert_eq!(rescue(&FakeSpi::new(&data, STATUS_OK)).recv()?, data);
        let error = rescue(&FakeSpi::new(&data, STATUS_ERROR))
            .recv()
            .unwrap_err();
        assert_eq!(error.downcast::<DfuError>()?, DfuError::Vendor);
        Ok(())
    }

    // The device must get every page: opentitantool erases the other slot with a
    // block of 0xFF, and an image can contain such pages.
    #[test]
    fn test_send_pages_of_ff() -> Result<()> {
        let mut image = [0xA5; 2048];
        image[256..512].fill(0xFF);
        for data in [[0xFF; 2048], image] {
            let spi = FakeSpi::new(&[], STATUS_OK);
            rescue(&spi).update_firmware(BootSlot::SlotB, &data)?;
            assert_eq!(*spi.pages.borrow(), pages(&data));
        }
        Ok(())
    }
}
