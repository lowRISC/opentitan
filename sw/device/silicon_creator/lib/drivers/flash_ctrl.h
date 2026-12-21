// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
#ifndef OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_DRIVERS_FLASH_CTRL_H_
#define OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_DRIVERS_FLASH_CTRL_H_

#include <limits.h>

#include "sw/device/lib/base/bitfield.h"
#include "sw/device/lib/base/hardened.h"
#include "sw/device/lib/base/multibits.h"
#include "sw/device/silicon_creator/lib/base/sec_mmio.h"
#include "sw/device/silicon_creator/lib/error.h"

#include "hw/top_earlgrey/sw/autogen/top_earlgrey.h"

#ifdef __cplusplus
extern "C" {
#endif

#define FLASH_CTRL_CSR0_REGWEN_REG_OFFSET 0x0

/**
 * A flash partition.
 *
 * Each `flash_ctrl_partition_t` enumeration constant is a bitfield with the
 * following layout:
 * - Bit 0: Data (0) or information (1) partition.
 * - Bits 1-2: Information partition type [0, 2].
 */
typedef enum flash_ctrl_partition {
  /**
   * Data Partition.
   */
  kFlashCtrlPartitionData = 0,
  /**
   * Information partition of type 0.
   *
   * This partition has 10 pages.
   */
  kFlashCtrlPartitionInfo0 = (0 << 1) | 1,
  /**
   * Information partition of type 1.
   *
   * This partition has 1 page.
   */
  kFlashCtrlPartitionInfo1 = (1 << 1) | 1,
  /**
   * Information partition of type 2.
   *
   * This partition has 2 pages.
   */
  kFlashCtrlPartitionInfo2 = (2 << 1) | 1,
} flash_ctrl_partition_t;

/**
 * Bit and field definitions to get partition and info partition type from a
 * `flash_ctrl_partition_t`.
 */
#define FLASH_CTRL_PARTITION_BIT_IS_INFO 0
#define FLASH_CTRL_PARTITION_FIELD_INFO_TYPE \
  ((bitfield_field32_t){.mask = 0x3, .index = 1})

/**
 * Table of flash information pages.
 *
 * Columns: Name, bank index, page index.
 * We use an X macro to faciliate writing enums, switch statements, and unit
 * tests using the contants here. All information pages in this table are of
 * type 0 since silicon creator code does not need to access information pages
 * of other types.
 */
// clang-format off
#define FLASH_CTRL_INFO_PAGES_DEFINE(X) \
  /**
   * Bank 0 information partition type 0 pages.
   */ \
  X(kFlashCtrlInfoPageFactoryId,           0, 0) \
  X(kFlashCtrlInfoPageCreatorSecret,       0, 1) \
  X(kFlashCtrlInfoPageOwnerSecret,         0, 2) \
  X(kFlashCtrlInfoPageWaferAuthSecret,     0, 3) \
  X(kFlashCtrlInfoPageAttestationKeySeeds, 0, 4) \
  X(kFlashCtrlInfoPageOwnerReserved0,      0, 5) \
  X(kFlashCtrlInfoPageOwnerReserved1,      0, 6) \
  X(kFlashCtrlInfoPageOwnerReserved2,      0, 7) \
  X(kFlashCtrlInfoPageOwnerReserved3,      0, 8) \
  X(kFlashCtrlInfoPageFactoryCerts,        0, 9) \
  /**
   * Bank 1 information partition type 0 pages.
   */ \
  X(kFlashCtrlInfoPageBootData0,           1, 0) \
  X(kFlashCtrlInfoPageBootData1,           1, 1) \
  X(kFlashCtrlInfoPageOwnerSlot0,          1, 2) \
  X(kFlashCtrlInfoPageOwnerSlot1,          1, 3) \
  X(kFlashCtrlInfoPageCreatorReserved0,    1, 4) \
  X(kFlashCtrlInfoPageOwnerReserved4,      1, 5) \
  X(kFlashCtrlInfoPageOwnerReserved5,      1, 6) \
  X(kFlashCtrlInfoPageOwnerReserved6,      1, 7) \
  X(kFlashCtrlInfoPageOwnerReserved7,      1, 8) \
  X(kFlashCtrlInfoPageDiceCerts,           1, 9) \
// clang-format on

/**
 * A struct for storing base, config write-enable register, and config register
 * addresses of an info page.
 */
typedef struct flash_ctrl_info_page {
  /**
   * Base address.
   */
  uint32_t base_addr;
  /**
   * Config write-enable register address.
   */
  uint32_t cfg_wen_addr;
  /**
   * Config register address.
   */
  uint32_t cfg_addr;
} flash_ctrl_info_page_t;

/**
 * Helper macro for declaring an extern `flash_ctrl_info_page_t`.
 * @param name_ Name of the enumeration constant.
 * @param bank_ Bank of the info page.
 * @param page_ Page of the info page.
 */
#define INFO_PAGE_STRUCT_DECL_(name_, bank_, page_) \
  extern const flash_ctrl_info_page_t name_;

/**
 * Info pages.
 */
FLASH_CTRL_INFO_PAGES_DEFINE(INFO_PAGE_STRUCT_DECL_);

#undef INFO_PAGE_STRUCT_DECL_

/**
 * Bitfields for `CREATOR_SW_CFG_FLASH_DATA_DEFAULT_CFG` and
 * `CREATOR_SW_CFG_FLASH_INFO_BOOT_DATA_CFG` OTP items.
 *
 * Defined here to be able to use in tests.
 */
#define FLASH_CTRL_OTP_FIELD_SCRAMBLING \
  (bitfield_field32_t) { .mask = UINT8_MAX, .index = CHAR_BIT * 0 }
#define FLASH_CTRL_OTP_FIELD_ECC \
  (bitfield_field32_t) { .mask = UINT8_MAX, .index = CHAR_BIT * 1 }
#define FLASH_CTRL_OTP_FIELD_HE \
  (bitfield_field32_t) { .mask = UINT8_MAX, .index = CHAR_BIT * 2 }

/**
 * Bitfields for `CREATOR_SW_CFG_FLASH_HW_INFO_CFG_OVERRIDE` OTP item.
 *
 * Defined here to be able to use in tests.
 */
#define FLASH_CTRL_OTP_FIELD_HW_INFO_CFG_OVERRIDE_SCRAMBLE_DIS \
  (bitfield_field32_t) { .mask = UINT8_MAX, .index = CHAR_BIT * 0 }
#define FLASH_CTRL_OTP_FIELD_HW_INFO_CFG_OVERRIDE_ECC_DIS \
  (bitfield_field32_t) { .mask = UINT8_MAX, .index = CHAR_BIT * 1 }

/**
 * The following constants represent the expected number of sec_mmio
 * register writes performed by functions in provided in this module. See
 * `SEC_MMIO_WRITE_INCREMENT()` for more details.
 *
 * Example:
 * ```
 *  flash_ctrl_init();
 *  SEC_MMIO_WRITE_INCREMENT(kFlashCtrlSecMmioInit);
 * ```
 */
enum {
  kFlashCtrlSecMmioCertInfoPageCreatorCfg = 2,
  kFlashCtrlSecMmioCertInfoPageOwnerRestrict = 2,
  kFlashCtrlSecMmioCertInfoPageRoLockdown = 3,
  kFlashCtrlSecMmioCertInfoPagesOwnerRestrict = 5,
  kFlashCtrlSecMmioCreatorInfoPagesLockdown = 26,
  kFlashCtrlSecMmioDataDefaultCfgSet = 1,
  kFlashCtrlSecMmioDataDefaultPermsSet = 1,
  kFlashCtrlSecMmioExecSet = 1,
  kFlashCtrlSecMmioInfoCfgSet = 1,
  kFlashCtrlSecMmioInfoCfgLock = 1,
  kFlashCtrlSecMmioInfoPermsSet = 1,
  kFlashCtrlSecMmioBankErasePermsSet = 1,
  kFlashCtrlSecMmioInit = 3,
  kFlashCtrlSecMmioDataRegionProtect = 2,
  kFlashCtrlSecMmioDataRegionProtectLock = 1,
  kFlashCtrlSecMmioPrimLockdown = 1,
};

/**
 * Value of a word in flash after erase.
 */
enum {
  kFlashCtrlErasedWord = UINT32_MAX,
};

/**
 * Kicks off the initialization of the flash controller.
 *
 * This must complete before flash can be accessed. The init status can be
 * queried by calling `flash_ctrl_status_get()` and checking `init_wip`.
 *
 * The caller is responsible for calling
 * `SEC_MMIO_WRITE_INCREMENT(kFlashCtrlSecMmioInit)` when sec_mmio is being
 * used to check expectations.
 */
void flash_ctrl_init(void);

/**
 * Status bits.
 */
typedef struct flash_ctrl_status {
  /**
   * Flash read FIFO full, software must consume data.
   */
  bool rd_full;
  /**
   * Flash read FIFO empty.
   */
  bool rd_empty;
  /**
   * Flash program FIFO full, software must consume data.
   */
  bool prog_full;
  /**
   * Flash program FIFO empty.
   */
  bool prog_empty;
  /**
   * Flash controller undergoing init.
   */
  bool init_wip;
} flash_ctrl_status_t;

/**
 * Query the status registers on the flash controller.
 *
 * This function checks the various status bits as described in
 * `flash_ctrl_status_t`.
 *
 * @param[out] status The current status of the flash controller.
 */
void flash_ctrl_status_get(flash_ctrl_status_t *status);

/**
 * Error code bits.
 */
typedef struct flash_ctrl_error_code {
  /**
   * Flash macro error occured.
   */
  bool macro_err;
  /**
   * Shadow register update error.
   */
  bool update_err;
  /**
   * Flash program type is unavailable.
   */
  bool prog_type_err;
  /**
   * Flash program window resolution error. Start and end of programming region
   * are in different windows.
   */
  bool prog_win_err;
  /**
   * Flash programming error, could be an integrity error. Read the
   * STD_FAULT_STATUS register.
   */
  bool prog_err;
  /**
   * Flash read error, could be an integrity error. Read the STD_FAULT_STATUS
   * register.
   */
  bool rd_err;
  /**
   * Flash access permission error. Read the ERR_ADDR register for the faulting
   * address.
   */
  bool mp_err;
  /**
   * Software has supplied an undefined flash operation.
   */
  bool op_err;
} flash_ctrl_error_code_t;

/**
 * Query the error code register on the flash controller.
 *
 * This function checks the various error code bits as described in
 * `flash_ctrl_error_code_t`.
 *
 * @param[out] error_code The current error code of the flash controller.
 */
void flash_ctrl_error_code_get(flash_ctrl_error_code_t *error_code);

/**
 * Reads data from the data partition.
 *
 * The flash controller will truncate to the closest, lower word aligned
 * address. For example, if 0x13 is supplied, the controller will perform a read
 * at address 0x10.
 *
 * @param addr Address to read from.
 * @param word_count Number of bus words to read.
 * @param[out] data Buffer to store the read data. Must be word aligned.
 * @return Result of the operation.
 */
OT_WARN_UNUSED_RESULT
rom_error_t flash_ctrl_data_read(uint32_t addr, uint32_t word_count,
                                 void *data);

/**
 * Reads data from an information page.
 *
 * The flash controller will truncate to the closest, lower word aligned
 * address. For example, if 0x13 is supplied, the controller will start reading
 * at address 0x10.
 *
 * @param info_page Information page to read from.
 * @param offset Offset from the start of the page.
 * @param word_count Number of bus words to read.
 * @param[out] data Buffer to store the read data. Must be word aligned.
 * @return Result of the operation.
 */
OT_WARN_UNUSED_RESULT
rom_error_t flash_ctrl_info_read(const flash_ctrl_info_page_t *info_page,
                                 uint32_t offset, uint32_t word_count,
                                 void *data);

/**
 * Reads data from an information page, returning all zeros if a read error code
 * is encountered.
 *
 * The flash controller will truncate to the closest, lower word aligned
 * address. For example, if 0x13 is supplied, the controller will start reading
 * at address 0x10.
 *
 * @param info_page Information page to read from.
 * @param offset Offset from the start of the page.
 * @param word_count Number of bus words to read.
 * @param[out] data Buffer to store the read data. Must be word aligned.
 * @return Result of the operation.
 */
OT_WARN_UNUSED_RESULT
rom_error_t flash_ctrl_info_read_zeros_on_read_error(
    const flash_ctrl_info_page_t *info_page, uint32_t offset,
    uint32_t word_count, void *data);

/**
 * Writes data to the data partition.
 *
 * The flash controller will truncate to the closest, lower word aligned
 * address. For example, if 0x13 is supplied, the controller will start writing
 * at address 0x10.
 *
 * @param addr Address to write to.
 * @param word_count Number of bus words to write.
 * @param data Data to write. Must be word aligned.
 * @return Result of the operation.
 */
OT_WARN_UNUSED_RESULT
rom_error_t flash_ctrl_data_write(uint32_t addr, uint32_t word_count,
                                  const void *data);

/**
 * Writes data to an information page.
 *
 * The flash controller will truncate to the closest, lower word aligned
 * address. For example, if 0x13 is supplied, the controller will start writing
 * at address 0x10.
 *
 * @param info_page Information page to write to.
 * @param offset Offset from the start of the page.
 * @param word_count Number of bus words to write.
 * @param data Data to write. Must be word aligned.
 * @return Result of the operation.
 */
OT_WARN_UNUSED_RESULT
rom_error_t flash_ctrl_info_write(const flash_ctrl_info_page_t *info_page,
                                  uint32_t offset, uint32_t word_count,
                                  const void *data);

/*
 * Encoding generated with
 * $ ./util/design/sparse-fsm-encode.py -d 5 -m 2 -n 32 \
 *     -s 2181785819 --language=c
 *
 * Minimum Hamming distance: 14
 * Maximum Hamming distance: 14
 * Minimum Hamming weight: 14
 * Maximum Hamming weight: 18
 */

typedef enum flash_ctrl_erase_type {
  /**
   * Erase a page.
   */
  kFlashCtrlEraseTypePage = 0xaf0eab8b,
  /**
   * Erase a bank.
   */
  kFlashCtrlEraseTypeBank = 0x80329be9,
} flash_ctrl_erase_type_t;

/**
 * Erases a data partition page or bank.
 *
 * The flash controller will truncate to the closest page boundary for page
 * erase operations, and to the nearest bank aligned boundary for bank erase
 * operations.
 *
 * @param addr Address that falls within the bank or page being deleted.
 * @param erase_type Whether to erase a page or a bank.
 * @return Result of the operation.
 */
OT_WARN_UNUSED_RESULT
rom_error_t flash_ctrl_data_erase(uint32_t addr,
                                  flash_ctrl_erase_type_t erase_type);

/**
 * Verifies that a data partition page or bank was erased.
 *
 * @param addr Address that falls within the bank or page erased.
 * @param erase_type Whether to verify a page or a bank.
 * @return Result of the operation.
 */
OT_WARN_UNUSED_RESULT
rom_error_t flash_ctrl_data_erase_verify(uint32_t addr,
                                         flash_ctrl_erase_type_t erase_type);

/**
 * Erases an information partition page or bank.
 *
 * @param info_page Information page to erase for page erases, or a page within
 * the bank to erase for bank erases.
 * @param erase_type Whether to erase a page or a bank.
 * @return Result of the operation.
 */
OT_WARN_UNUSED_RESULT
rom_error_t flash_ctrl_info_erase(const flash_ctrl_info_page_t *info_page,
                                  flash_ctrl_erase_type_t erase_type);

/**
 * A struct for specifying access permissions.
 *
 * flash_ctrl config registers use 4-bits for boolean values. Use
 * `kMultiBitBool4True` to enable and `kMultiBitBool4False` to disable
 * permissions.
 *
 * The bitfields in this stuct match up with the bitfields in the peripheral
 * register.
 */
typedef struct flash_ctrl_perms {
  uint32_t _pad0 : 4;
  /**
   * Read.
   */
  uint32_t read : 4;
  /**
   * Write.
   */
  uint32_t write : 4;
  /**
   * Erase.
   */
  uint32_t erase : 4;
  uint32_t _pad1 : 16;
} flash_ctrl_perms_t;
OT_ASSERT_SIZE(flash_ctrl_perms_t, 4);

/**
 * Sets default access permissions for the data partition.
 *
 * A permission is enabled only if the corresponding field in `perms` is
 * `kMultiBitBool4True`.
 *
 * The caller is responsible for calling
 * `SEC_MMIO_WRITE_INCREMENT(kFlashCtrlSecMmioDataDefaultPermsSet)` when
 * sec_mmio is being used to check expectations.
 *
 * @param perms New permissions.
 */
void flash_ctrl_data_default_perms_set(flash_ctrl_perms_t perms);

/**
 * Sets access permissions for an info page.
 *
 * A permission is enabled only if the corresponding field in `perms` is
 * `kMultiBitBool4True`.
 *
 * * The caller is responsible for calling
 * `SEC_MMIO_WRITE_INCREMENT(kFlashCtrlSecMmioInfoPermsSet)` when sec_mmio is
 * being used to check expectations.
 *
 * @param info_page An information page.
 * @param perms New permissions.
 */
void flash_ctrl_info_perms_set(const flash_ctrl_info_page_t *info_page,
                               flash_ctrl_perms_t perms);

/**
 * A struct for flash configuration settings.
 *
 * flash_ctrl config registers use 4-bits for boolean values. Use
 * `kMultiBitBool4True` to enable and `kMultiBitBool4False` to disable
 * these settings.
 *
 * The bitfields in this stuct match up with the bitfields in the peripheral
 * register.
 */
typedef struct flash_ctrl_cfg {
  uint32_t _pad0 : 16;
  /**
   * Scrambling.
   */
  uint32_t scrambling : 4;
  /**
   * ECC.
   */
  uint32_t ecc : 4;
  /**
   * High endurance.
   */
  uint32_t he : 4;
  uint32_t _pad1 : 4;
} flash_ctrl_cfg_t;
OT_ASSERT_SIZE(flash_ctrl_cfg_t, 4);

/**
 * Sets default configuration settings for the data partition.
 *
 * The caller is responsible for calling
 * `SEC_MMIO_WRITE_INCREMENT(kFlashCtrlSecMmioDataDefaultCfgSet)` when sec_mmio
 * is being used to check expectations.
 *
 * @param cfg New configuration settings.
 */
void flash_ctrl_data_default_cfg_set(flash_ctrl_cfg_t cfg);

/**
 * Reads the current default configuration settings for the data partition.
 *
 * @return Current configuration settings.
 */
flash_ctrl_cfg_t flash_ctrl_data_default_cfg_get(void);

/**
 * Reads the boot data info page configuration settings from OTP.
 *
 * @return Current OTP configuration settings.
 */
flash_ctrl_cfg_t flash_ctrl_boot_data_cfg_get(void);

/**
 * A type for flash_ctrl memory protection region indices.
 */
typedef uint32_t flash_ctrl_region_index_t;

/**
 * Configure memory protection for a region of pages.
 *
 * Based on the `region` parameter, this function overwrites the
 * `MP_REGION_${region}` and `MP_REGION_CFG_${region}` registers. Calling this
 * function invalidates previously-configured protections for `region`.
 *
 * @param region The index of the region to protect.
 * @param page_offset The index of the first page in the region.
 * @param num_pages The number of pages in the region.
 * @param perms The read/write/erase permissions for this region.
 * @param cfg Flash config values that are used to fill in some fields of the
 *            `MP_REGION_CFG_${region}` register.
 * @param lock Lock the configuration for this region.
 */
void flash_ctrl_data_region_protect(flash_ctrl_region_index_t region,
                                    uint32_t page_offset, uint32_t num_pages,
                                    flash_ctrl_perms_t perms,
                                    flash_ctrl_cfg_t cfg, hardened_bool_t lock);

/**
 * Saved state of a data memory protection region.
 */
typedef struct flash_ctrl_data_region_state {
  uint32_t mp_region;      // Raw MP_REGION_<n> value.
  uint32_t mp_region_cfg;  // Raw MP_REGION_CFG_<n> value.
} flash_ctrl_data_region_state_t;

/**
 * Saves the configuration of a data memory protection region.
 *
 * Reads the `MP_REGION_${region}` and `MP_REGION_CFG_${region}` registers into
 * `state`.
 *
 * @param region The index of the region to save.
 * @param[out] state Saved register values for the region.
 */
void flash_ctrl_data_region_save(flash_ctrl_region_index_t region,
                                 flash_ctrl_data_region_state_t *state);

/**
 * Restores the configuration of a data memory protection region.
 *
 * Temporarily disables `MP_REGION_CFG_${region}` before writing `state` back to
 * `MP_REGION_${region}` and `MP_REGION_CFG_${region}`.
 *
 * @param region The index of the region to restore.
 * @param state Saved register values to restore.
 */
void flash_ctrl_data_region_restore(
    flash_ctrl_region_index_t region,
    const flash_ctrl_data_region_state_t *state);

/**
 * Sets configuration settings for an info page.
 *
 * The caller is responsible for calling
 * `SEC_MMIO_WRITE_INCREMENT(kFlashCtrlSecMmioInfoCfgSet)` when sec_mmio is
 * being used to check expectations.
 *
 * @param info_page An information page.
 * @param cfg New configuration settings.
 */
void flash_ctrl_info_cfg_set(const flash_ctrl_info_page_t *info_page,
                             flash_ctrl_cfg_t cfg);

/**
 * Write-locks configuration settings for an info page.
 *
 * The caller is responsible for calling
 * `SEC_MMIO_WRITE_INCREMENT(kFlashCtrlSecMmioInfoCfgLock)` when sec_mmio is
 * being used to check expectations.
 *
 * @param info_page An information page.
 * @param cfg New configuration settings.
 */
void flash_ctrl_info_cfg_lock(const flash_ctrl_info_page_t *info_page);

/**
 * Set bank erase permissions for both flash banks.
 *
 * The caller is responsible for calling
 * `SEC_MMIO_WRITE_INCREMENT(kFlashCtrlSecMmioBankErasePermsSet)` when
 * sec_mmio is being used to check expectations.
 *
 * @param enable Whether to enable bank erase.
 */
void flash_ctrl_bank_erase_perms_set(hardened_bool_t enable);

/**
 * Disable and lock bank erase permissions for both flash banks.
 *
 * This function disables bank erase and locks the configuration register.
 * Once locked, the bank erase permissions cannot be changed until the next
 * reset.
 */
void flash_ctrl_bank_erase_disable(void);

/**
 * Enable execution from flash.
 *
 * Note: a ePMP region must also be configured in order to execute code in
 * flash.
 *
 * The caller is responsible for calling
 * `SEC_MMIO_WRITE_INCREMENT(kFlashCtrlSecMmioExecSet)` when sec_mmio is being
 * used to check expectations.
 *
 * @param exec_val Value to write to the `flash_ctrl.EXEC` register.
 * `FLASH_CTRL_PARAM_EXEC_EN` will enable execution, all other values will
 * disable execution.
 */
void flash_ctrl_exec_set(uint32_t exec_val);

/**
 * Disables all access to silicon creator info pages (as well as all info
 * partition type 1 and type 2 pages in both banks) until next reset.
 *
 * This function must be called in ROM_EXT before handing over execution to the
 * first owner boot stage.
 *
 * The caller is responsible for calling
 * `SEC_MMIO_WRITE_INCREMENT(kFlashCtrlSecMmioCreatorInfoPagesLockdown)` when
 * sec_mmio is being used to check expectations.
 */
void flash_ctrl_creator_info_pages_lockdown(void);

/**
 * Certificate info page configurations and permissions.
 *
 * Certificate info pages are fully accessable by the creator code (ROM +
 * ROM_EXT), but read-only for owner code.
 */
extern const flash_ctrl_cfg_t kCertificateInfoPageCfg;
extern const flash_ctrl_perms_t kCertificateInfoPageCreatorAccess;
extern const flash_ctrl_perms_t kCertificateInfoPageOwnerAccess;

/**
 * Configures certificate flash info pages for access by the silicon creator.
 *
 * Flash info pages that hold device certificates are fully accessable by the
 * silicon creator, but are restricted to read-only access by the ROM_EXT before
 * handing over execution to the owner boot stage.
 *
 * The caller is responsible for calling
 * `SEC_MMIO_WRITE_INCREMENT(kFlashCtrlSecMmioCertInfoPageCreatorCfg)`
 * when sec_mmio is being used to check expectations.
 */
void flash_ctrl_cert_info_page_creator_cfg(
    const flash_ctrl_info_page_t *info_page);

/**
 * Restricts access of certificate flash info pages to read-only for the silicon
 * owner.
 *
 * The caller is responsible for calling
 * `SEC_MMIO_WRITE_INCREMENT(kFlashCtrlSecMmioCertInfoPagesOwnerRestrict)`
 * when sec_mmio is being used to check expectations.
 */
void flash_ctrl_cert_info_page_owner_restrict(
    const flash_ctrl_info_page_t *info_page);

/**
 * Configures a certificate flash info page with certificate settings, restricts
 * access to read-only, and locks its configuration register.
 *
 * Unlike calling `flash_ctrl_cert_info_page_creator_cfg()` followed by
 * `flash_ctrl_cert_info_page_owner_restrict()`, write and erase permissions are
 * never enabled.
 *
 * The caller is responsible for calling
 * `SEC_MMIO_WRITE_INCREMENT(kFlashCtrlSecMmioCertInfoPageRoLockdown)`
 * when sec_mmio is being used to check expectations.
 */
void flash_ctrl_cert_info_page_ro_lockdown(
    const flash_ctrl_info_page_t *info_page);

/**
 * Builds a `flash_ctrl_info_page_t` struct for a given bank and page.
 *
 * @param bank Bank index.
 * @param page Page index.
 * @param[out] info_page Pointer to the `flash_ctrl_info_page_t` struct to fill.
 * @return Result of the operation.
 */
rom_error_t flash_ctrl_info_type0_params_build(
    uint8_t bank, uint8_t page, flash_ctrl_info_page_t *info_page);

/**
 * Locks down FLASH controller prim interface.
 *
 * The caller is responsible for calling
 * `SEC_MMIO_WRITE_INCREMENT(kFlashCtrlSecMmioPrimLockdown)`
 * when sec_mmio is being used to check expectations.
 */
static inline void flash_ctrl_prim_lockdown(void) {
  sec_mmio_write32(TOP_EARLGREY_FLASH_CTRL_PRIM_BASE_ADDR +
                       FLASH_CTRL_CSR0_REGWEN_REG_OFFSET,
                   0);
}

#ifdef __cplusplus
}
#endif

#endif  // OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_DRIVERS_FLASH_CTRL_H_
