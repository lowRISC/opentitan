// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/silicon_creator/rom_ext/imm_section/imm_section.h"

#include <stddef.h>
#include <stdnoreturn.h>

#include "hw/top/dt/lc_ctrl.h"       // Generated.
#include "hw/top/dt/otp_ctrl.h"      // Generated.
#include "hw/top/dt/rstmgr.h"        // Generated.
#include "hw/top/dt/rv_core_ibex.h"  // Generated.
#include "hw/top/dt/uart.h"          // Generated.
#include "sw/device/lib/arch/device.h"
#include "sw/device/lib/base/abs_mmio.h"
#include "sw/device/lib/base/bitfield.h"
#include "sw/device/lib/base/hardened.h"
#include "sw/device/lib/base/macros.h"
#include "sw/device/lib/base/memory.h"
#include "sw/device/lib/base/multibits.h"
#include "sw/device/lib/coverage/api.h"
#include "sw/device/silicon_creator/lib/base/boot_measurements.h"
#include "sw/device/silicon_creator/lib/base/imm_cdi0_handoff.h"
#include "sw/device/silicon_creator/lib/base/sec_mmio.h"
#include "sw/device/silicon_creator/lib/cert/dice_chain.h"
#include "sw/device/silicon_creator/lib/dbg_print.h"
#include "sw/device/silicon_creator/lib/drivers/keymgr_dpe.h"
#include "sw/device/silicon_creator/lib/drivers/otbn.h"
#include "sw/device/silicon_creator/lib/drivers/retention_sram.h"
#include "sw/device/silicon_creator/lib/drivers/rnd.h"
#include "sw/device/silicon_creator/lib/drivers/uart.h"
#include "sw/device/silicon_creator/lib/drivers/watchdog.h"
#include "sw/device/silicon_creator/lib/epmp_state.h"
#include "sw/device/silicon_creator/lib/error.h"
#include "sw/device/silicon_creator/lib/manifest.h"
#include "sw/device/silicon_creator/lib/nvm_ctrl.h"
#include "sw/device/silicon_creator/lib/ownership/ownership_key.h"
#include "sw/device/silicon_creator/rom_ext/imm_section/imm_section_epmp.h"
#include "sw/device/silicon_creator/rom_ext/rom_ext_manifest.h"

#include "hw/top/lc_ctrl_regs.h"       // Generated.
#include "hw/top/otp_ctrl_regs.h"      // Generated.
#include "hw/top/rstmgr_regs.h"        // Generated.
#include "hw/top/rv_core_ibex_regs.h"  // Generated.
#include "hw/top/uart_regs.h"          // Generated.

enum {
  // Sparse OTP encodings for `OWNER_SW_CFG_ROM_ERROR_REPORTING` (matching
  // `shutdown_error_redact_t` in `sw/device/silicon_creator/lib/shutdown.h`,
  // duplicated locally so `IMM_ROM_EXT` does not depend on `shutdown.c` or
  // exec-env-specific `kClockFreqCpuHz` / `kBuildInfo` constants).
  kImmErrorRedactNone = 0xe2290aa5,
  kImmErrorRedactError = 0x3367d3d4,
  kImmErrorRedactModule = 0x1e791123,
  kImmErrorRedactAll = 0x48eb4bd9,
};

/**
 * Redacts `reason` according to the current life cycle state and
 * `OWNER_SW_CFG_ROM_ERROR_REPORTING` OTP policy, mirroring `shutdown.c`.
 */
OT_WARN_UNUSED_RESULT
static uint32_t imm_section_redact_error(rom_error_t reason) {
  if (reason == kErrorOk) {
    return 0;
  }

  const uint32_t lc_ctrl_base = dt_lc_ctrl_primary_reg_block(kDtLcCtrl);
  uint32_t raw_state = bitfield_field32_read(
      abs_mmio_read32(lc_ctrl_base + LC_CTRL_LC_STATE_REG_OFFSET),
      LC_CTRL_LC_STATE_STATE_FIELD);

  uint32_t severity;
  switch (raw_state) {
    case LC_CTRL_LC_STATE_STATE_VALUE_TEST_UNLOCKED0:
    case LC_CTRL_LC_STATE_STATE_VALUE_TEST_UNLOCKED1:
    case LC_CTRL_LC_STATE_STATE_VALUE_TEST_UNLOCKED2:
    case LC_CTRL_LC_STATE_STATE_VALUE_TEST_UNLOCKED3:
    case LC_CTRL_LC_STATE_STATE_VALUE_TEST_UNLOCKED4:
    case LC_CTRL_LC_STATE_STATE_VALUE_TEST_UNLOCKED5:
    case LC_CTRL_LC_STATE_STATE_VALUE_TEST_UNLOCKED6:
    case LC_CTRL_LC_STATE_STATE_VALUE_TEST_UNLOCKED7:
    case LC_CTRL_LC_STATE_STATE_VALUE_RMA:
      severity = kImmErrorRedactNone;
      break;
    case LC_CTRL_LC_STATE_STATE_VALUE_DEV:
    case LC_CTRL_LC_STATE_STATE_VALUE_PROD:
    case LC_CTRL_LC_STATE_STATE_VALUE_PROD_END:
      severity = abs_mmio_read32(
          dt_otp_ctrl_primary_reg_block(kDtOtpCtrl) +
          OTP_CTRL_SW_CFG_WINDOW_REG_OFFSET +
          OTP_CTRL_PARAM_OWNER_SW_CFG_ROM_ERROR_REPORTING_OFFSET);
      break;
    default:
      severity = kImmErrorRedactAll;
      break;
  }

  uint32_t redacted = (uint32_t)reason;
  switch (severity) {
    case kImmErrorRedactModule:
      redacted = bitfield_field32_write(redacted, ROM_ERROR_FIELD_MODULE, 0);
      OT_FALLTHROUGH_INTENDED;
    case kImmErrorRedactError:
      redacted = bitfield_field32_write(redacted, ROM_ERROR_FIELD_ERROR, 0);
      OT_FALLTHROUGH_INTENDED;
    case kImmErrorRedactNone:
      break;
    case kImmErrorRedactAll:
      OT_FALLTHROUGH_INTENDED;
    default:
      redacted = kErrorUnknown;
      break;
  }
  return redacted;
}

/**
 * Exec-env-independent fault handler for immutable ROM_EXT.
 *
 * Records the redacted error in retention SRAM, logs `BFV:<hex>` on UART0 if
 * Mask ROM left TX enabled, flushes TXIDLE, and requests a chip reset without
 * referencing exec-env-specific `kClockFreqCpuHz` or `kBuildInfo` symbols.
 */
OT_NOINLINE
static noreturn void imm_section_fault_handler(rom_error_t error) {
  uint32_t redacted_error = imm_section_redact_error(error);
  retention_sram_get()->creator.last_shutdown_reason =
      (rom_error_t)redacted_error;

  uint32_t uart_ctrl = abs_mmio_read32(
      dt_uart_reg_block(kDtUart0, kDtUartRegBlockCore) + UART_CTRL_REG_OFFSET);
  if (bitfield_bit32_read(uart_ctrl, UART_CTRL_TX_BIT) &&
      bitfield_field32_read(uart_ctrl, UART_CTRL_NCO_FIELD) != 0) {
    dbg_printf("BFV:%x\r\n", redacted_error);
    while (!uart_tx_idle()) {
    }
  }

  // Escalate via Ibex fatal alert, disable keymgr_dpe, and wipe OTBN DMEM
  // before requesting a chip reset so live secrets cannot persist if a fault
  // skips the reset write.
  abs_mmio_write32(dt_rv_core_ibex_primary_reg_block(kDtRvCoreIbex) +
                       RV_CORE_IBEX_SW_FATAL_ERR_REG_OFFSET,
                   0);
  OT_DISCARD(sc_keymgr_dpe_disable());
  if (sc_otbn_busy_wait_for_done() == kErrorOk) {
    OT_DISCARD(sc_otbn_dmem_sec_wipe());
  }

  // Request a chip reset directly rather than via `rstmgr_reset()` (which loops
  // forever in `wfi`) so `HARDENED_TRAP()` remains reachable on fault.
  const uint32_t rstmgr_base = dt_rstmgr_primary_reg_block(kDtRstmgr);
  while (true) {
    abs_mmio_write32(rstmgr_base + RSTMGR_RESET_REQ_REG_OFFSET,
                     kMultiBitBool4True);
    HARDENED_TRAP();
  }
}

/**
 * Checks if the keymgr_dpe is enabled by the OTP
 *
 * TODO(#30811): Read DISABLE_KEYMGR_DPE field to jump the CreatorRootKey
 * generation in the ROM section.
 *
 * @return kHardenedBoolTrue if the keymgr_dpe is enabled, kHardenedBoolFalse
 * otherwise.
 */
OT_WARN_UNUSED_RESULT
static hardened_bool_t imm_section_keymgr_dpe_enabled(void) {
  // TODO(#30811): Read DISABLE_KEYMGR_DPE field to jump the CreatorRootKey
  // generation in the ROM section.
  return kHardenedBoolTrue;
}

/**
 * Returns whether the SECRET2 OTP partition has been locked.
 */
OT_WARN_UNUSED_RESULT
static hardened_bool_t imm_section_secret2_locked(void) {
  uint32_t base = dt_otp_ctrl_primary_reg_block(kDtOtpCtrl);
  uint32_t digest_lo =
      sec_mmio_read32(base + OTP_CTRL_SECRET2_DIGEST_0_REG_OFFSET);
  uint32_t digest_hi =
      sec_mmio_read32(base + OTP_CTRL_SECRET2_DIGEST_1_REG_OFFSET);
  if (launder32(digest_lo) == 0 && launder32(digest_hi) == 0) {
    return kHardenedBoolFalse;
  }
  HARDENED_CHECK_NE(digest_lo | digest_hi, 0);
  return kHardenedBoolTrue;
}

OT_WARN_UNUSED_RESULT
static rom_error_t imm_section_start(void) {
  // Unconditionally zero the 48-byte RAM handoff header before any early
  // return or degraded-boot branch so stale SRAM across warm resets can never
  // appear valid to mutable ROM_EXT.
  memset(&imm_cdi0_handoff, 0, offsetof(imm_cdi0_handoff_t, cert));

  // Check the ePMP state.
  HARDENED_RETURN_IF_ERROR(epmp_state_check());
  // Check sec_mmio expectations.
  // We don't check the counters since we don't want to tie ROM_EXT to a
  // specific ROM version.
  sec_mmio_check_values(rnd_uint32());

  // Initialize Immutable ROM EXT.
  sec_mmio_next_stage_init();
  HARDENED_RETURN_IF_ERROR(imm_section_epmp_reconfigure());

  // Establish our identity.
  const manifest_t *rom_ext = rom_ext_manifest();

  // Lockdown the attestation seed to readonly as soon as possible to prevent
  // key tampering and exfiltration.
  nvm_ctrl_cert_info_page_creator_cfg(kNvmInfoPageAttestationKeySeeds);
  nvm_ctrl_cert_info_page_owner_restrict(kNvmInfoPageAttestationKeySeeds);
  nvm_ctrl_info_cfg_lock(kNvmInfoPageAttestationKeySeeds);

  // Pet the watchdog before entering keymgr_dpe and OTBN DICE operations.
  watchdog_pet();

  // TODO(#30811): Read DISABLE_KEYMGR_DPE field to jump the CreatorRootKey
  // generation in the ROM section.
  hardened_bool_t keymgr_dpe_enabled = imm_section_keymgr_dpe_enabled();
  hardened_bool_t secret2_locked = imm_section_secret2_locked();
  if (launder32(keymgr_dpe_enabled) == kHardenedBoolTrue) {
    HARDENED_CHECK_EQ(keymgr_dpe_enabled, kHardenedBoolTrue);

    // Without a locked SECRET2 partition the hardware does not release the
    // creator root key, which results in a fatal error if the keymgr dpe
    // invokes any derivation operation. Thus leave the keymgr_dpe in reset and
    // let the next stage run.
    if (launder32(secret2_locked) == kHardenedBoolTrue) {
      HARDENED_CHECK_EQ(secret2_locked, kHardenedBoolTrue);

      // Take the entropy complex out of the boot-time mode configured by
      // `rom_start.S`: OTBN needs EDN1 for the key generation below.
      HARDENED_RETURN_IF_ERROR(dice_chain_entropy_complex_init());

      // Generate the certificate related to UDS
      HARDENED_RETURN_IF_ERROR(dice_chain_attestation_creator_keygen());

      // Sideload sealing key to KMAC hw keyslot.
      HARDENED_RETURN_IF_ERROR(ownership_seal_init());

      HARDENED_RETURN_IF_ERROR(dice_chain_init());
      HARDENED_RETURN_IF_ERROR(dice_chain_immutable_section_check());

      // Derive the attestation and sealing CreatorIntKey from the
      // CreatorRootKey
      HARDENED_RETURN_IF_ERROR(dice_chain_attestation_creator_int(rom_ext));

      // Derive the attestation and sealing OwnerIntKey from the CreatorIntKey
      HARDENED_RETURN_IF_ERROR(dice_chain_attestation_owner_int(
          &boot_measurements.rom_ext, rom_ext));
    } else {
      HARDENED_CHECK_EQ(secret2_locked, kHardenedBoolFalse);
      // TODO(#30830): Gracefully handle if secret2 is not locked. This option
      // should not brick the ROM code.
    }
  } else {
    HARDENED_CHECK_EQ(keymgr_dpe_enabled, kHardenedBoolFalse);
    // TODO(#30811): Fallback solution: Only generate the attestation
    // CreatorRootKey here
    // 1. Start the entropy complex
    // 2. load the UDS
    // 3. Generate the attestation Creator Root Key
    // 4. Generate the attestation Creator Int Key
    // 5. Generate the attestation Owner Int Key
    // 6. Generate the sealing Creator Int Key (Base: either att. Creator Root
    // Key or UDS)
    // 7. Generate the sealing Owner Int Key
  }

  // Make mutable part executable.
  HARDENED_RETURN_IF_ERROR(imm_section_epmp_mutable_rx(rom_ext));

  return kErrorOk;
}

void imm_section_main(void) {
  rom_error_t error = imm_section_start();

  // Handle errors via the exec-env-independent fault path rather than relying
  // on Mask ROM's exception handler after ePMP reconfiguration.
  if (launder32(error) != kErrorOk) {
    imm_section_fault_handler(error);
  }
  HARDENED_CHECK_EQ(error, kErrorOk);

  coverage_report();
  coverage_invalidate();

  // Go back to ROM / Mutable ROM_EXT.
  return;
}
