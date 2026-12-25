// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

use anyhow::Result;
use byteorder::{LittleEndian, ReadBytesExt, WriteBytesExt};
use serde::Deserialize;
use serde_annotate::Annotate;
use std::io::{Read, Write};

use ot_hal::util::multibits::MultiBitBool4;

use super::GlobalFlags;
use super::misc::{TlvHeader, TlvTag};
use crate::image::manifest::{
    CHIP_NVM_PAGE_SIZE, CHIP_NVM_SLOT_RESERVED_SIZE, CHIP_NVM_SLOT_SIZE, CHIP_ROM_EXT_SIZE_MAX,
};

/// Describes the proprerties of a flash region.
#[derive(Debug, Default, Clone, Copy, Deserialize, Annotate, PartialEq)]
pub struct FlashFlags {
    /// Read operations are allowed in this region.
    #[serde(default)]
    pub read: bool,
    /// Program operations are allowed in this region.
    #[serde(default)]
    pub program: bool,
    /// Erase operations are allowed in this region.
    #[serde(default)]
    pub erase: bool,
    /// Scrambling is enabled in this region.
    #[serde(default)]
    pub scramble: bool,
    /// ECC memory correction is enabled in this region.
    #[serde(default)]
    pub ecc: bool,
    /// The high endurance feature is enabled in this region.
    #[serde(default)]
    pub high_endurance: bool,
    /// Forbid program and erase operations when in the active flash side.
    #[serde(default)]
    pub protect_when_active: bool,
    /// Lock the configuration of this region.
    #[serde(default)]
    pub lock: bool,
}

impl FlashFlags {
    const TRUE: u64 = MultiBitBool4::True.0 as u64;
    const FALSE: u64 = MultiBitBool4::False.0 as u64;

    /// A basic set of flash properties.
    pub fn basic() -> Self {
        FlashFlags {
            read: true,
            program: true,
            erase: true,
            scramble: true,
            ecc: true,
            high_endurance: true,
            ..Default::default()
        }
    }

    /// A set of flash properties appropriate for the ROM_EXT region.
    pub fn rom_ext() -> Self {
        Self {
            read: true,
            program: true,
            erase: true,
            protect_when_active: true,
            ..Default::default()
        }
    }

    /// A set of flash properties appropriate for the owner firmware region.
    pub fn firmware() -> Self {
        Self {
            read: true,
            program: true,
            erase: true,
            scramble: true,
            ecc: true,
            protect_when_active: true,
            ..Default::default()
        }
    }

    /// A set of flash properties appropriate for the owner filesystem region.
    pub fn filesystem() -> Self {
        Self {
            read: true,
            program: true,
            erase: true,
            high_endurance: true,
            ..Default::default()
        }
    }

    /// A set of flash properties appropriate for owner info pages.
    pub fn info_page() -> Self {
        Self {
            read: true,
            program: true,
            erase: true,
            scramble: true,
            ecc: true,
            ..Default::default()
        }
    }
}

impl From<u64> for FlashFlags {
    fn from(flags: u64) -> Self {
        #[rustfmt::skip]
        let value = Self {
            // First 32-bit word: access/protection flags.
            read:                 flags & 0xF == Self::TRUE,
            program:              (flags >> 4) & 0xF == Self::TRUE,
            erase:                (flags >> 8) & 0xF == Self::TRUE,
            protect_when_active:  (flags >> 24) & 0xF == Self::TRUE,
            lock:                 (flags >> 28) & 0xF == Self::TRUE,

            // Second 32-bit word: flash properties.
            scramble:             (flags >> 32) & 0xF == Self::TRUE,
            ecc:                  (flags >> 36) & 0xF == Self::TRUE,
            high_endurance:       (flags >> 40) & 0xF == Self::TRUE,
        };
        value
    }
}

impl From<FlashFlags> for u64 {
    fn from(flags: FlashFlags) -> u64 {
        #[rustfmt::skip]
        let value =
            // First 32-bit word: access/protection flags.
            if flags.read                 { FlashFlags::TRUE } else { FlashFlags::FALSE } |
            if flags.program              { FlashFlags::TRUE } else { FlashFlags::FALSE } << 4 |
            if flags.erase                { FlashFlags::TRUE } else { FlashFlags::FALSE } << 8 |
            if flags.protect_when_active  { FlashFlags::TRUE } else { FlashFlags::FALSE } << 24 |
            if flags.lock                 { FlashFlags::TRUE } else { FlashFlags::FALSE } << 28 |

            // Second 32-bit word: flash properties.
            if flags.scramble             { FlashFlags::TRUE } else { FlashFlags::FALSE } << 32 |
            if flags.ecc                  { FlashFlags::TRUE } else { FlashFlags::FALSE } << 36 |
            if flags.high_endurance       { FlashFlags::TRUE } else { FlashFlags::FALSE } << 40 ;
        value
    }
}

/// Describes a region to which a set of flags apply.
#[derive(Debug, Default, Deserialize, Annotate, PartialEq)]
pub struct OwnerFlashRegion {
    /// The start of the region (in pages).
    pub start: u16,
    /// The size of the region (in pages).
    pub size: u16,
    #[serde(flatten)]
    pub flags: FlashFlags,
}

impl OwnerFlashRegion {
    const SIZE: usize = 12;
    pub fn new(start: u16, size: u16, flags: FlashFlags) -> Self {
        Self { start, size, flags }
    }
    pub fn read(src: &mut impl Read, crypt: u64) -> Result<Self> {
        let start = src.read_u16::<LittleEndian>()?;
        let size = src.read_u16::<LittleEndian>()?;
        let flags = FlashFlags::from(src.read_u64::<LittleEndian>()? ^ crypt);
        Ok(Self { start, size, flags })
    }
    pub fn write(&self, dest: &mut impl Write, crypt: u64) -> Result<()> {
        dest.write_u16::<LittleEndian>(self.start)?;
        dest.write_u16::<LittleEndian>(self.size)?;
        dest.write_u64::<LittleEndian>(u64::from(self.flags) ^ crypt)?;
        Ok(())
    }
}

/// Describes the overall flash configuration for data pages.
#[derive(Debug, Deserialize, Annotate, PartialEq)]
pub struct OwnerFlashConfig {
    /// Header identifying this struct.
    #[serde(
        skip_serializing_if = "GlobalFlags::not_debug",
        default = "OwnerFlashConfig::default_header"
    )]
    pub header: TlvHeader,
    /// A list of flash region configurations.
    pub config: Vec<OwnerFlashRegion>,
}

impl Default for OwnerFlashConfig {
    fn default() -> Self {
        Self {
            header: Self::default_header(),
            config: Vec::new(),
        }
    }
}

impl OwnerFlashConfig {
    const BASE_SIZE: usize = 8;
    /// Size of the filesystem region in the `basic()` layout.
    const BASIC_FILESYSTEM_SIZE: u32 = 64 * 1024;

    pub fn default_header() -> TlvHeader {
        TlvHeader::new(TlvTag::FlashConfig, 0, "0.0")
    }
    /// Default per-slot layout derived from the slot spec: ROM_EXT, then
    /// firmware, then a filesystem region ending at the reserved slot tail.
    pub fn basic() -> Self {
        const _: () = assert!(CHIP_NVM_PAGE_SIZE > 0);
        const fn pages(bytes: u32) -> u16 {
            assert!(bytes.is_multiple_of(CHIP_NVM_PAGE_SIZE));
            let count = bytes / CHIP_NVM_PAGE_SIZE;
            assert!(count <= u16::MAX as u32);
            count as u16
        }
        const SLOT: u16 = pages(CHIP_NVM_SLOT_SIZE);
        const ROM_EXT: u16 = pages(CHIP_ROM_EXT_SIZE_MAX);
        const FILESYSTEM: u16 = pages(OwnerFlashConfig::BASIC_FILESYSTEM_SIZE);
        const USABLE: u16 = pages(CHIP_NVM_SLOT_SIZE - CHIP_NVM_SLOT_RESERVED_SIZE);
        const _: () = assert!(USABLE > ROM_EXT + FILESYSTEM);
        const FIRMWARE: u16 = USABLE - ROM_EXT - FILESYSTEM;
        Self {
            header: TlvHeader::new(TlvTag::FlashConfig, 0, "0.0"),
            config: vec![
                OwnerFlashRegion::new(0, ROM_EXT, FlashFlags::rom_ext()),
                OwnerFlashRegion::new(ROM_EXT, FIRMWARE, FlashFlags::firmware()),
                OwnerFlashRegion::new(ROM_EXT + FIRMWARE, FILESYSTEM, FlashFlags::filesystem()),
                OwnerFlashRegion::new(SLOT, ROM_EXT, FlashFlags::rom_ext()),
                OwnerFlashRegion::new(SLOT + ROM_EXT, FIRMWARE, FlashFlags::firmware()),
                OwnerFlashRegion::new(
                    SLOT + ROM_EXT + FIRMWARE,
                    FILESYSTEM,
                    FlashFlags::filesystem(),
                ),
            ],
        }
    }
    pub fn read(src: &mut impl Read, header: TlvHeader) -> Result<Self> {
        let config_len = (header.length - Self::BASE_SIZE) / OwnerFlashRegion::SIZE;
        let mut config = Vec::new();
        for i in 0..config_len {
            let crypt = 0x1111_1111_1111_1111u64 * (i as u64);
            config.push(OwnerFlashRegion::read(src, crypt)?)
        }
        Ok(Self { header, config })
    }
    pub fn write(&self, dest: &mut impl Write) -> Result<()> {
        let header = TlvHeader::new(
            TlvTag::FlashConfig,
            Self::BASE_SIZE + self.config.len() * OwnerFlashRegion::SIZE,
            "0.0",
        );
        header.write(dest)?;
        for (i, config) in self.config.iter().enumerate() {
            let crypt = 0x1111_1111_1111_1111u64 * (i as u64);
            config.write(dest, crypt)?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod test {
    use super::*;
    use crate::util::hexdump::{hexdump_parse, hexdump_string};

    #[rustfmt::skip]
    const OWNER_FLASH_CONFIG_BIN: &str =
r#"00000000: 46 4c 53 48 2c 00 00 00 00 00 00 00 96 09 00 99  FLSH,...........
00000010: 69 09 00 00 01 00 02 00 77 18 11 88 88 18 11 11  i.......w.......
00000020: 03 00 05 00 44 24 22 bb 44 24 22 22              ....D$".D$""
"#;

    const OWNER_FLASH_CONFIG_JSON: &str = r#"{
  config: [
    {
      start: 0,
      size: 0,
      read: true,
      program: false,
      erase: false,
      scramble: false,
      ecc: true,
      high_endurance: false,
      protect_when_active: false,
      lock: false
    },
    {
      start: 1,
      size: 2,
      read: true,
      program: true,
      erase: false,
      scramble: false,
      ecc: false,
      high_endurance: false,
      protect_when_active: false,
      lock: false
    },
    {
      start: 3,
      size: 5,
      read: true,
      program: true,
      erase: true,
      scramble: true,
      ecc: true,
      high_endurance: true,
      protect_when_active: false,
      lock: false
    }
  ]
}"#;

    #[test]
    fn test_owner_flash_config_write() -> Result<()> {
        let ofr = OwnerFlashConfig {
            header: TlvHeader::default(),
            config: vec![
                OwnerFlashRegion::new(
                    0,
                    0,
                    FlashFlags {
                        read: true,
                        ecc: true,
                        ..Default::default()
                    },
                ),
                OwnerFlashRegion::new(
                    1,
                    2,
                    FlashFlags {
                        read: true,
                        program: true,
                        ..Default::default()
                    },
                ),
                OwnerFlashRegion::new(3, 5, FlashFlags::basic()),
            ],
        };
        let mut bin = Vec::new();
        ofr.write(&mut bin)?;
        eprintln!("{}", hexdump_string(&bin)?);
        assert_eq!(hexdump_string(&bin)?, OWNER_FLASH_CONFIG_BIN);
        Ok(())
    }

    #[test]
    fn test_owner_flash_config_read() -> Result<()> {
        let buf = hexdump_parse(OWNER_FLASH_CONFIG_BIN)?;
        let mut cur = std::io::Cursor::new(&buf);
        let header = TlvHeader::read(&mut cur)?;
        let ofr = OwnerFlashConfig::read(&mut cur, header)?;
        let doc = serde_annotate::serialize(&ofr)?.to_json5().to_string();
        assert_eq!(doc, OWNER_FLASH_CONFIG_JSON);
        Ok(())
    }

    #[test]
    fn test_owner_flash_config_basic_layout() {
        let pages = |bytes: u32| (bytes / CHIP_NVM_PAGE_SIZE) as u16;
        let cfg = OwnerFlashConfig::basic();
        assert_eq!(cfg.config.len(), 6);
        // Slot A: contiguous regions from 0 to the start of the reserved tail.
        assert_eq!(cfg.config[0].start, 0);
        assert_eq!(cfg.config[0].size, pages(CHIP_ROM_EXT_SIZE_MAX));
        assert!(cfg.config[1].size > 0);
        assert_eq!(
            cfg.config[2].size,
            pages(OwnerFlashConfig::BASIC_FILESYSTEM_SIZE)
        );
        assert_eq!(cfg.config[0].flags, FlashFlags::rom_ext());
        assert_eq!(cfg.config[1].flags, FlashFlags::firmware());
        assert_eq!(cfg.config[2].flags, FlashFlags::filesystem());
        for i in 1..3 {
            let prev = &cfg.config[i - 1];
            assert_eq!(cfg.config[i].start, prev.start + prev.size);
        }
        let last = &cfg.config[2];
        assert_eq!(
            last.start + last.size,
            pages(CHIP_NVM_SLOT_SIZE - CHIP_NVM_SLOT_RESERVED_SIZE)
        );
        // Slot B mirrors slot A one slot later.
        for i in 0..3 {
            assert_eq!(
                cfg.config[i + 3].start,
                cfg.config[i].start + pages(CHIP_NVM_SLOT_SIZE)
            );
            assert_eq!(cfg.config[i + 3].size, cfg.config[i].size);
            assert_eq!(cfg.config[i + 3].flags, cfg.config[i].flags);
        }
    }
}
