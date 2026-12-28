// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

use anyhow::{Result, bail, ensure};
use std::cell::{Cell, Ref, RefCell};
use std::time::Duration;

use crate::app::{TransportWrapper, UartRx};
use crate::io::usb::UsbDevice;
use crate::rescue::dfu::*;
use crate::rescue::{EntryMode, Rescue, RescueError, RescueMode, RescueParams};

pub struct UsbDfu {
    usb: RefCell<Option<Box<dyn UsbDevice>>>,
    interface: Cell<u8>,
    params: RescueParams,
    reset_delay: Duration,
}

impl UsbDfu {
    const CLASS: u8 = 254;
    const SUBCLASS: u8 = 1;
    const PROTOCOL: u8 = 2;
    pub fn new(params: RescueParams) -> Self {
        UsbDfu {
            usb: RefCell::new(None),
            interface: Cell::default(),
            params,
            reset_delay: Duration::from_millis(50),
        }
    }

    fn device(&self) -> Ref<'_, dyn UsbDevice> {
        let usb = self.usb.borrow();
        Ref::map(usb, |d| &**d.as_ref().expect("device handle"))
    }
}

impl Rescue for UsbDfu {
    fn enter(&self, transport: &TransportWrapper, mode: EntryMode) -> Result<()> {
        log::info!(
            "Setting {:?}({}) to trigger rescue mode.",
            self.params.trigger,
            self.params.value
        );
        self.params.set_trigger(transport, true)?;

        match mode {
            EntryMode::Reset => transport.reset_with_delay(UartRx::Keep, self.reset_delay)?,
            EntryMode::Reboot => self.reboot()?,
            EntryMode::None => {}
        }

        let device = transport.usb()?.device_by_interface_with_timeout(
            Self::CLASS,
            Self::SUBCLASS,
            Self::PROTOCOL,
            self.params.usb_serial.as_deref(),
            self.params.enter_delay,
        );
        log::info!("Rescue triggered; clearing trigger condition.");
        self.params.set_trigger(transport, false)?;
        let device = device?;

        let mut found = false;
        let config = device.active_configuration()?;
        for intf in config.interface_alt_settings() {
            let desc = intf.descriptor()?;
            if desc.class == Self::CLASS
                && desc.subclass == Self::SUBCLASS
                && desc.protocol == Self::PROTOCOL
            {
                device.claim_interface(desc.intf_num)?;
                self.interface.set(desc.intf_num);
                found = true;
                break;
            }
        }
        ensure!(found, RescueError::NotFound("no DFU interface".into()));
        self.usb.replace(Some(device));
        Ok(())
    }

    fn set_mode(&self, mode: RescueMode) -> Result<()> {
        let setting = match mode {
            // FIXME: the RescueMode to AltSetting values either need to be permanently fixed, or
            // the alt interfaces need to describe themselves via a string descriptor.
            RescueMode::Rescue => 0,
            RescueMode::RescueB => 1,
            RescueMode::DeviceId => 2,
            RescueMode::BootLog => 3,
            RescueMode::BootSvcReq => 4,
            RescueMode::BootSvcRsp => 4,
            RescueMode::OwnerBlock => 5,
            RescueMode::GetOwnerPage0 => 5,
            _ => bail!(RescueError::BadMode(format!(
                "mode {mode:?} not supported by DFU"
            ))),
        };

        let device = self.device();
        log::info!("Mode {mode} is AltSetting {setting}");
        device.set_alternate_setting(self.interface.get(), setting)?;
        Ok(())
    }

    fn set_speed(&self, _speed: u32) -> Result<u32> {
        log::warn!("set_speed is not implemented for DFU");
        Ok(0)
    }

    fn reboot(&self) -> Result<()> {
        let usb = self.device();
        usb.release_interface(self.interface.get())?;
        match usb.reset() {
            Ok(_) => {}
            Err(e) => log::warn!("USB reset: {e}"),
        }
        Ok(())
    }

    fn send(&self, data: &[u8]) -> Result<()> {
        for chunk in data.chunks(2048) {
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
        let mut data = vec![0u8; 2048];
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
        let length = self.upload(&mut data)?;
        data.truncate(length);
        let status = self.get_status()?;
        log::warn!("State after DFU upload: {}", status.state());
        status.status()?;
        Ok(data)
    }
}

impl DfuOperations for UsbDfu {
    fn write_control(
        &self,
        request_type: u8,
        request: u8,
        value: u16,
        index: u16,
        data: &[u8],
    ) -> Result<usize> {
        let usb = self.device();
        usb.write_control(request_type, request, value, index, data)
    }

    fn read_control(
        &self,
        request_type: u8,
        request: u8,
        value: u16,
        index: u16,
        data: &mut [u8],
    ) -> Result<usize> {
        let usb = self.device();
        usb.read_control(request_type, request, value, index, data)
    }

    fn get_interface(&self) -> u8 {
        self.interface.get()
    }
}

#[cfg(test)]
mod test {
    use super::*;
    use crate::app::TransportWrapperBuilder;
    use crate::io::usb::{UsbContext, desc};
    use crate::rescue::{RescueProtocol, RescueTrigger};
    use crate::transport::{Capabilities, Capability, Transport};
    use std::rc::Rc;

    // A USB device that accepts every OUT request and answers IN requests with
    // the given bytes. The status after a block of a download is always OK.
    #[derive(Default)]
    struct FakeDevice {
        upload: Vec<u8>,
        status: Vec<u8>,
        state: Cell<DfuState>,
        config: Vec<u8>,
    }

    impl UsbDevice for FakeDevice {
        fn get_vendor_id(&self) -> u16 {
            unimplemented!()
        }
        fn get_product_id(&self) -> u16 {
            unimplemented!()
        }
        fn get_serial_number(&self) -> Option<&str> {
            unimplemented!()
        }
        fn get_parent(&self) -> Result<Box<dyn UsbDevice>> {
            unimplemented!()
        }
        fn set_active_configuration(&self, _config: u8) -> Result<()> {
            unimplemented!()
        }
        fn claim_interface(&self, _iface: u8) -> Result<()> {
            Ok(())
        }
        fn release_interface(&self, _iface: u8) -> Result<()> {
            unimplemented!()
        }
        fn set_alternate_setting(&self, _iface: u8, _setting: u8) -> Result<()> {
            Ok(())
        }
        fn kernel_driver_active(&self, _iface: u8) -> Result<bool> {
            unimplemented!()
        }
        fn detach_kernel_driver(&self, _iface: u8) -> Result<()> {
            unimplemented!()
        }
        fn attach_kernel_driver(&self, _iface: u8) -> Result<()> {
            unimplemented!()
        }
        fn device_descriptor(&self) -> desc::Device<'_> {
            unimplemented!()
        }
        fn active_configuration(&self) -> Result<desc::Configuration<'_>> {
            Ok(desc::Configuration::new(&self.config))
        }
        fn bus_number(&self) -> u8 {
            unimplemented!()
        }
        fn address(&self) -> u8 {
            unimplemented!()
        }
        fn port_numbers(&self) -> Result<Vec<u8>> {
            unimplemented!()
        }
        fn read_string_descriptor_ascii(&self, _idx: u8) -> Result<String> {
            unimplemented!()
        }
        fn reset(&self) -> Result<()> {
            unimplemented!()
        }
        fn get_timeout(&self) -> Duration {
            Duration::ZERO
        }
        fn write_control_timeout(
            &self,
            _request_type: u8,
            _request: u8,
            _value: u16,
            _index: u16,
            buf: &[u8],
            _timeout: Duration,
        ) -> Result<usize> {
            self.state.set(if buf.is_empty() {
                DfuState::Idle
            } else {
                DfuState::DnLoadIdle
            });
            Ok(buf.len())
        }
        fn read_control_timeout(
            &self,
            _request_type: u8,
            request: u8,
            _value: u16,
            _index: u16,
            buf: &mut [u8],
            _timeout: Duration,
        ) -> Result<usize> {
            let answer = match DfuRequest(request) {
                DfuRequest::UpLoad => self.upload.as_slice(),
                _ if self.state.get() == DfuState::DnLoadIdle => &STATUS_BLOCK,
                _ => self.status.as_slice(),
            };
            buf[..answer.len()].copy_from_slice(answer);
            Ok(answer.len())
        }
        fn read_bulk_timeout(&self, _ep: u8, _data: &mut [u8], _t: Duration) -> Result<usize> {
            unimplemented!()
        }
        fn write_bulk_timeout(&self, _ep: u8, _data: &[u8], _t: Duration) -> Result<usize> {
            unimplemented!()
        }
    }

    // A transport with one USB device that has the given configuration.
    #[derive(Clone)]
    struct FakeTransport(Vec<u8>);

    impl Transport for FakeTransport {
        fn capabilities(&self) -> Result<Capabilities> {
            Ok(Capabilities::new(Capability::USB))
        }
        fn usb(&self) -> Result<Rc<dyn UsbContext>> {
            Ok(Rc::new(self.clone()))
        }
    }

    impl UsbContext for FakeTransport {
        fn scan(
            &self,
            _vid: Option<u16>,
            _pid: Option<u16>,
            _protocol: Option<(u8, u8, u8)>,
            _serial: Option<&str>,
        ) -> Result<Vec<Box<dyn UsbDevice>>> {
            Ok(vec![Box::new(FakeDevice {
                config: self.0.clone(),
                ..Default::default()
            })])
        }
    }

    fn rescue(upload: &[u8], status: &[u8]) -> UsbDfu {
        let rescue = UsbDfu::new(RescueParams {
            protocol: RescueProtocol::UsbDfu,
            trigger: RescueTrigger::Gpio,
            value: "NULL".into(),
            spi: Default::default(),
            uart: Default::default(),
            usb_serial: None,
            enter_delay: Duration::ZERO,
        });
        rescue.usb.replace(Some(Box::new(FakeDevice {
            upload: upload.into(),
            status: status.into(),
            ..Default::default()
        })));
        rescue
    }

    // Answers to DFU_GETSTATUS: status, poll timeout (3 bytes), state, string.
    const STATUS_OK: [u8; 6] = [DfuError::Ok.0, 0, 0, 0, DfuState::Idle.0, 0];
    const STATUS_BLOCK: [u8; 6] = [DfuError::Ok.0, 0, 0, 0, DfuState::DnLoadIdle.0, 0];
    const STATUS_ERROR: [u8; 6] = [DfuError::Vendor.0, 0, 0, 0, DfuState::Error.0, 0];

    #[test]
    fn test_send_final_status() {
        let data = [0xA5; 2048];
        assert!(rescue(&[], &STATUS_OK).send(&data).is_ok());
        let error = rescue(&[], &STATUS_ERROR).send(&data).unwrap_err();
        assert_eq!(error.downcast::<DfuError>().unwrap(), DfuError::Vendor);
    }

    #[test]
    fn test_recv_final_status() {
        let data = [0xA5; 2048];
        assert_eq!(rescue(&data, &STATUS_OK).recv().unwrap(), data);
        assert!(rescue(&data, &STATUS_ERROR).recv().is_err());
    }

    #[test]
    fn test_recv_short() {
        let data = rescue(&[0xA5; 128], &STATUS_OK).recv().unwrap();
        assert_eq!(data.len(), 128);
    }

    #[test]
    fn test_device_id_empty() {
        assert!(rescue(&[], &STATUS_OK).get_device_id().is_err());
    }

    #[test]
    fn test_short_status() {
        assert!(rescue(&[], &STATUS_OK).get_status().is_ok());
        assert!(rescue(&[], &STATUS_OK[..5]).get_status().is_err());
    }

    #[test]
    fn test_short_state() {
        let state = rescue(&[], &[DfuState::Error.0]).get_state().unwrap();
        assert_eq!(state, DfuState::Error);
        assert!(rescue(&[], &[]).get_state().is_err());
    }

    // Enter rescue on a device with a single interface, number 3.
    fn enter(class: u8) -> Result<u8> {
        let config = [9, 2, 18, 0, 1, 1, 0, 0x80, 50];
        let interface = [9, 4, 3, 0, 0, class, UsbDfu::SUBCLASS, UsbDfu::PROTOCOL, 0];
        let transport = TransportWrapperBuilder::new("fake".into(), false)
            .build(Box::new(FakeTransport([config, interface].concat())))?;
        let rescue = rescue(&[], &[]);
        rescue.enter(&transport, EntryMode::None)?;
        Ok(rescue.get_interface())
    }

    #[test]
    fn test_enter() {
        assert_eq!(enter(UsbDfu::CLASS).unwrap(), 3);
        assert!(enter(3).is_err());
    }
}
