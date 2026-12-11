// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/silicon_creator/rom_ext/imm_section/imm_section.h"

#include <assert.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdnoreturn.h>

#include "hw/top/dt/keymgr_dpe.h"    // Generated.
#include "hw/top/dt/lc_ctrl.h"       // Generated.
#include "hw/top/dt/otbn.h"          // Generated.
#include "hw/top/dt/otp_ctrl.h"      // Generated.
#include "hw/top/dt/rstmgr.h"        // Generated.
#include "hw/top/dt/rv_core_ibex.h"  // Generated.
#include "hw/top/dt/sram_ctrl.h"     // Generated.
#include "hw/top/dt/uart.h"          // Generated.
#include "sw/device/lib/arch/device.h"
#include "sw/device/lib/base/abs_mmio.h"
#include "sw/device/lib/base/bitfield.h"
#include "sw/device/lib/base/csr.h"
#include "sw/device/lib/base/hardened.h"
#include "sw/device/lib/base/macros.h"
#include "sw/device/lib/base/memory.h"
#include "sw/device/lib/base/multibits.h"
#include "sw/device/lib/base/stdasm.h"
#include "sw/device/lib/coverage/api.h"
#include "sw/device/silicon_creator/lib/base/boot_measurements.h"
#include "sw/device/silicon_creator/lib/base/imm_cdi0_handoff.h"
#include "sw/device/silicon_creator/lib/base/sec_mmio.h"
#include "sw/device/silicon_creator/lib/cert/dice_chain.h"
#include "sw/device/silicon_creator/lib/drivers/otbn.h"
#include "sw/device/silicon_creator/lib/drivers/retention_sram.h"
#include "sw/device/silicon_creator/lib/drivers/rnd.h"
#include "sw/device/silicon_creator/lib/drivers/watchdog.h"
#include "sw/device/silicon_creator/lib/epmp_defs.h"
#include "sw/device/silicon_creator/lib/epmp_state.h"
#include "sw/device/silicon_creator/lib/error.h"
#include "sw/device/silicon_creator/lib/manifest.h"
#include "sw/device/silicon_creator/lib/nvm_ctrl.h"
#include "sw/device/silicon_creator/lib/ownership/ownership_key.h"
#include "sw/device/silicon_creator/rom_ext/imm_section/imm_section_epmp.h"
#include "sw/device/silicon_creator/rom_ext/rom_ext_manifest.h"

#include "hw/top/keymgr_dpe_regs.h"    // Generated.
#include "hw/top/lc_ctrl_regs.h"       // Generated.
#include "hw/top/otbn_regs.h"          // Generated.
#include "hw/top/otp_ctrl_regs.h"      // Generated.
#include "hw/top/rstmgr_regs.h"        // Generated.
#include "hw/top/rv_core_ibex_regs.h"  // Generated.
#include "hw/top/sram_ctrl_regs.h"     // Generated.
#include "hw/top/uart_regs.h"          // Generated.

enum {
  // Sparse OTP encodings for `OWNER_SW_CFG_ROM_ERROR_REPORTING` (matching
  // `shutdown_error_redact_t` in `sw/device/silicon_creator/lib/shutdown.h`,
  // duplicated locally so `IMM_ROM_EXT` does not depend on `shutdown.c` or
  // exec-env-specific `kClockFreqCpuHz` / `kUartBaudrate` / `kBuildInfo`).
  kImmErrorRedactNone = 0xe2290aa5,
  kImmErrorRedactError = 0x3367d3d4,
  kImmErrorRedactModule = 0x1e791123,
  kImmErrorRedactAll = 0x48eb4bd9,
  // Fixed `"BFV:<8 hex>\r\n"` frame length.
  kImmErrorMsgLen = 14,
  // Fixed worst-case cycle bound (silicon 100 MHz / 115200 baud) for draining
  // the full UART TX FIFO without referencing exec-env-varying clock globals.
  kImmUartTxWaitCycles = (uint32_t)CALCULATE_UART_TX_FIFO_CPU_CYCLES(
      115200ULL, 100ULL * 1000 * 1000, UART_PARAM_TX_FIFO_DEPTH),
};

/**
 * Redacts `reason` according to the current life cycle state and
 * `OWNER_SW_CFG_ROM_ERROR_REPORTING` OTP policy, failing closed to
 * `kErrorUnknown` (including on a faulted `kErrorOk` entry).
 */
OT_ALWAYS_INLINE
OT_WARN_UNUSED_RESULT
static uint32_t imm_section_redact_error(rom_error_t reason) {
  if (launder32(reason) == kErrorOk) {
    return kErrorUnknown;
  }

  const uint32_t lc_ctrl_base = dt_lc_ctrl_primary_reg_block(kDtLcCtrl);
  uint32_t raw_state = bitfield_field32_read(
      abs_mmio_read32(lc_ctrl_base + LC_CTRL_LC_STATE_REG_OFFSET),
      LC_CTRL_LC_STATE_STATE_FIELD);

  uint32_t severity = kImmErrorRedactAll;
  switch (launder32(raw_state)) {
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

  uint32_t redacted = kErrorUnknown;
  switch (launder32(severity)) {
    case kImmErrorRedactNone:
      HARDENED_CHECK_EQ(severity, kImmErrorRedactNone);
      redacted = (uint32_t)reason;
      break;
    case kImmErrorRedactError:
      HARDENED_CHECK_EQ(severity, kImmErrorRedactError);
      redacted =
          bitfield_field32_write((uint32_t)reason, ROM_ERROR_FIELD_ERROR, 0);
      break;
    case kImmErrorRedactModule:
      HARDENED_CHECK_EQ(severity, kImmErrorRedactModule);
      redacted =
          bitfield_field32_write((uint32_t)reason, ROM_ERROR_FIELD_ERROR, 0);
      redacted = bitfield_field32_write(redacted, ROM_ERROR_FIELD_MODULE, 0);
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
 * Waits with a fixed `mcycle` cap until UART0 reports `STATUS.TXIDLE`.
 */
OT_ALWAYS_INLINE
static void imm_section_uart_tx_wait(uint32_t uart_base) {
#ifdef OT_PLATFORM_RV32
  CSR_WRITE(CSR_REG_MCYCLE, 0);
  uint32_t mcycle;
  bool tx_idle;
  do {
    tx_idle =
        bitfield_bit32_read(abs_mmio_read32(uart_base + UART_STATUS_REG_OFFSET),
                            UART_STATUS_TXIDLE_BIT);
    CSR_READ(CSR_REG_MCYCLE, &mcycle);
  } while (mcycle < kImmUartTxWaitCycles && !tx_idle);
#else
  (void)uart_base;
#endif
}

/**
 * Writes `"BFV:<8 hex>\r\n"` directly into UART0's TX FIFO with bounded waits.
 */
OT_ALWAYS_INLINE
static void imm_section_uart_print_bfv(uint32_t uart_base, uint32_t val) {
  static_assert(kImmErrorMsgLen <= UART_PARAM_TX_FIFO_DEPTH,
                "BFV frame must fit in UART TX FIFO.");
  imm_section_uart_tx_wait(uart_base);
  abs_mmio_write32(uart_base + UART_FIFO_CTRL_REG_OFFSET,
                   bitfield_bit32_write(0, UART_FIFO_CTRL_TXRST_BIT, true));
  abs_mmio_write32(uart_base + UART_WDATA_REG_OFFSET, 'B');
  abs_mmio_write32(uart_base + UART_WDATA_REG_OFFSET, 'F');
  abs_mmio_write32(uart_base + UART_WDATA_REG_OFFSET, 'V');
  abs_mmio_write32(uart_base + UART_WDATA_REG_OFFSET, ':');
  for (size_t i = 0; i < launder32(8); ++i) {
    uint32_t nibble = bitfield_field32_read(
        val, (bitfield_field32_t){.mask = 0xf, .index = (7 - i) * 4});
    uint32_t ch = nibble < 10 ? ('0' + nibble) : ('a' + (nibble - 10));
    abs_mmio_write32(uart_base + UART_WDATA_REG_OFFSET, ch);
  }
  abs_mmio_write32(uart_base + UART_WDATA_REG_OFFSET, '\r');
  abs_mmio_write32(uart_base + UART_WDATA_REG_OFFSET, '\n');
  imm_section_uart_tx_wait(uart_base);
}

/**
 * Exec-env-independent fault handler for immutable ROM_EXT.
 *
 * Redacts `error` and stores it in retention SRAM, triggers non-blocking OTBN
 * DMEM and direct-MMIO `keymgr_dpe` teardowns (before escalation so an idle
 * OTBN still rotates its DMEM key and sticky `keymgr_dpe` errors cannot skip
 * teardown), prints a bounded-wait `BFV:<hex>\r\n` frame on UART0 when both
 * `UART_CTRL.TX` and `UART_CTRL.NCO` are non-zero, raises Ibex's fatal alert,
 * disables and locks main SRAM execution, requests main SRAM scrambling-key
 * renewal and redundant chip resets, collapses ePMP with `MSECCFG.RLB` clear
 * over the `.shutdown` halt-maze, and halts.
 */
#ifdef OT_PLATFORM_RV32
__attribute__((section(".shutdown")))
#endif
OT_NOINLINE static noreturn void imm_section_fault_handler(rom_error_t error) {
  uint32_t redacted_error = imm_section_redact_error(error);
  retention_sram_get()->creator.last_shutdown_reason =
      (rom_error_t)redacted_error;

  // Trigger non-blocking OTBN DMEM scrambling-key wipe unconditionally before
  // raising fatal escalation (`otbn.sv` ignores `CmdSecWipeDmem` outside
  // `StatusIdle && !locking`, and invalidates `dmem_key_q` on the next cycle
  // without waiting on `otp_ctrl_kdi`/EDN0).
  abs_mmio_write32(dt_otbn_primary_reg_block(kDtOtbn) + OTBN_CMD_REG_OFFSET,
                   kScOtbnCmdSecWipeDmem);

  // Non-blocking direct-MMIO `keymgr_dpe` teardown gated solely on
  // `CFG_REGWEN` so sticky `ERR_CODE` / `DONE_ERROR` bits cannot skip clearing
  // sideloads or disabling slots, and a stuck `WIP` operation cannot stall
  // containment.
  const uint32_t keymgr_base = dt_keymgr_dpe_primary_reg_block(kDtKeymgrDpe);
  if (bitfield_bit32_read(
          abs_mmio_read32(keymgr_base + KEYMGR_DPE_CFG_REGWEN_REG_OFFSET),
          KEYMGR_DPE_CFG_REGWEN_EN_BIT)) {
    abs_mmio_write32(keymgr_base + KEYMGR_DPE_SIDELOAD_CLEAR_REG_OFFSET,
                     UINT32_MAX);
    uint32_t working_state = bitfield_field32_read(
        abs_mmio_read32(keymgr_base + KEYMGR_DPE_WORKING_STATE_REG_OFFSET),
        KEYMGR_DPE_WORKING_STATE_STATE_FIELD);
    if (working_state == KEYMGR_DPE_WORKING_STATE_STATE_VALUE_AVAILABLE) {
      // Discard one read to clear any staged shadowed-write phase bit.
      OT_DISCARD(abs_mmio_read32(keymgr_base +
                                 KEYMGR_DPE_CONTROL_SHADOWED_REG_OFFSET));
      uint32_t ctrl = bitfield_field32_write(
          0, KEYMGR_DPE_CONTROL_SHADOWED_OPERATION_FIELD,
          KEYMGR_DPE_CONTROL_SHADOWED_OPERATION_VALUE_DISABLE);
      ctrl = bitfield_field32_write(
          ctrl, KEYMGR_DPE_CONTROL_SHADOWED_DEST_SEL_FIELD,
          KEYMGR_DPE_CONTROL_SHADOWED_DEST_SEL_VALUE_NONE);
      ctrl = bitfield_bit32_write(
          ctrl, KEYMGR_DPE_CONTROL_SHADOWED_SW_BINDING_ONLY_BIT, true);
      abs_mmio_write32_shadowed(
          keymgr_base + KEYMGR_DPE_CONTROL_SHADOWED_REG_OFFSET, ctrl);
      abs_mmio_write32(keymgr_base + KEYMGR_DPE_START_REG_OFFSET,
                       1u << KEYMGR_DPE_START_EN_BIT);
    }
  }

  const uint32_t uart_base = dt_uart_primary_reg_block(kDtUart0);
  uint32_t uart_ctrl = abs_mmio_read32(uart_base + UART_CTRL_REG_OFFSET);
  if (bitfield_bit32_read(uart_ctrl, UART_CTRL_TX_BIT) &&
      bitfield_field32_read(uart_ctrl, UART_CTRL_NCO_FIELD) != 0) {
    imm_section_uart_print_bfv(uart_base, redacted_error);
  }

  abs_mmio_write32(dt_rv_core_ibex_primary_reg_block(kDtRvCoreIbex) +
                       RV_CORE_IBEX_SW_FATAL_ERR_REG_OFFSET,
                   kMultiBitBool4True);

  // Disable main SRAM execution and lock the control register (note: use the
  // register offset `SRAM_CTRL_EXEC_REG_OFFSET`, not the field LSB).
  const uint32_t sram_ctrl_base =
      dt_sram_ctrl_primary_reg_block(kDtSramCtrlMain);
  const uint32_t rstmgr_base = dt_rstmgr_primary_reg_block(kDtRstmgr);
  abs_mmio_write32(sram_ctrl_base + SRAM_CTRL_EXEC_REG_OFFSET,
                   kMultiBitBool4False);
  abs_mmio_write32(sram_ctrl_base + SRAM_CTRL_EXEC_REGWEN_REG_OFFSET, 0);

  // Switch to inline assembly with no stack accesses because main SRAM is about
  // to be invalidated and ePMP collapsed to this halt-maze (mirrors
  // `shutdown_hang()` in `shutdown.c`).
#ifdef OT_PLATFORM_RV32
  asm volatile(
      ".balign 4\n"
      ".L_imm_shutdown_hang_asm_start:\n"
      "sw %[kSramRenewKey], %[kSramCtrlCtrlReg](%[kSramCtrlBase])\n"
      "sw %[kMultiBitBool4True], %[kRstmgrResetReqReg](%[kRstmgrBase])\n"
      "sw %[kMultiBitBool4True], %[kRstmgrResetReqReg](%[kRstmgrBase])\n"
      "la   t0, .L_imm_shutdown_hang_asm_start\n"
      "srli t0, t0, 2\n"
      "csrw pmpaddr0, t0\n"
      "la   t0, .L_imm_shutdown_hang_asm_end\n"
      "srli t0, t0, 2\n"
      "csrw pmpaddr1, t0\n"
      "csrw pmpaddr2, %[kNapotEntireAddressSpace]\n"
      "csrw pmpcfg0, %[kPmpCfg0]\n"
      "csrw pmpcfg1, zero\n"
      "csrw pmpcfg2, zero\n"
      "csrw pmpcfg3, zero\n"
      "csrw %[kMSecCfgReg], %[kMSecCfgVal]\n"
      "wfi; wfi; wfi; wfi; j .L_imm_shutdown_hang_asm_start\n"
      "wfi; wfi; j .L_imm_shutdown_hang_asm_start\n"
      "wfi; j .L_imm_shutdown_hang_asm_start\n"
      ".balign 4\n"
      ".L_imm_shutdown_hang_asm_end:\n"
      :
      : [kSramRenewKey] "r"(1u << SRAM_CTRL_CTRL_RENEW_SCR_KEY_BIT),
        [kSramCtrlCtrlReg] "I"(SRAM_CTRL_CTRL_REG_OFFSET),
        [kSramCtrlBase] "r"(sram_ctrl_base),
        [kMultiBitBool4True] "r"(kMultiBitBool4True),
        [kRstmgrResetReqReg] "I"(RSTMGR_RESET_REQ_REG_OFFSET),
        [kRstmgrBase] "r"(rstmgr_base),
        [kNapotEntireAddressSpace] "r"(0x7fffffff),
        [kPmpCfg0] "r"((EPMP_CFG_A_TOR | EPMP_CFG_LRX) << 8 |
                       (EPMP_CFG_A_NAPOT | EPMP_CFG_L) << 16),
        [kMSecCfgReg] "I"(EPMP_MSECCFG), [kMSecCfgVal] "r"(EPMP_MSECCFG_MMWP)
      : "t0", "memory");
#else
  (void)rstmgr_base;
#endif
  OT_UNREACHABLE();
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
    HARDENED_CHECK_EQ(digest_lo, 0);
    HARDENED_CHECK_EQ(digest_hi, 0);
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
  HARDENED_CHECK_EQ(launder32(imm_cdi0_handoff.magic), 0);
  HARDENED_CHECK_EQ(launder32(imm_cdi0_handoff.flags), 0);
  HARDENED_CHECK_EQ(launder32(imm_cdi0_handoff.cert_len), 0);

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

  // Without a locked SECRET2 partition the hardware does not release the
  // creator root key, which results in a fatal error if the keymgr dpe
  // invokes any derivation operation. Thus leave the keymgr_dpe in reset and
  // let the next stage run.
  hardened_bool_t secret2_locked = imm_section_secret2_locked();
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
    HARDENED_RETURN_IF_ERROR(
        dice_chain_attestation_owner_int(&boot_measurements.rom_ext, rom_ext));
  } else {
    HARDENED_CHECK_EQ(secret2_locked, kHardenedBoolFalse);
    // TODO(#30830): Gracefully handle if secret2 is not locked. This option
    // should not brick the ROM_EXT code.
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
