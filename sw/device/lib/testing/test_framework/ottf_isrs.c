// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/lib/testing/test_framework/ottf_isrs.h"

#include "hw/top/dt/sram_ctrl.h"
#include "sw/device/lib/arch/device.h"
#include "sw/device/lib/base/csr.h"
#include "sw/device/lib/base/macros.h"
#include "sw/device/lib/dif/dif_rv_plic.h"
#include "sw/device/lib/runtime/hart.h"
#include "sw/device/lib/runtime/ibex.h"
#include "sw/device/lib/runtime/log.h"
#include "sw/device/lib/runtime/print.h"
#include "sw/device/lib/testing/test_framework/check.h"

#if OPENTITAN_HAS_ALERT_HANDLER
#include "sw/device/lib/testing/test_framework/ottf_alerts.h"
#endif  // OPENTITAN_HAS_ALERT_HANDLER

dif_rv_plic_t ottf_plic;

// Fault reasons from
// https://riscv.org/wp-content/uploads/2017/05/riscv-privileged-v1.10.pdf
static const char *exception_reason[] = {
    "Instruction Misaligned",
    "Instruction Access",
    "Illegal Instruction",
    "Breakpoint",
    "Load Address Misaligned",
    "Load Access Fault",
    "Store Address Misaligned",
    "Store Access Fault",
    "U-mode Ecall",
    "S-mode Ecall",
    "Reserved",
    "M-mode Ecall",
    "Instruction Page Fault",
    "Load Page Fault",
    "Reserved",
    "Store Page Fault",
    "Reserved",
    "Reserved",
    "Reserved",
    "Reserved",
    "Reserved",
    "Reserved",
    "Reserved",
    "Reserved",
    "Reserved",
    "Reserved",
    "Reserved",
    "Reserved",
    "Reserved",
    "Reserved",
    "Reserved",
    "Reserved",
};

static const char *exc_frame[kOttfTrapframeRegs] = {
    "  ra", "  t0", "  t1", "  t2", "  s0", "  s1", "  a0",
    "  a1", "  a2", "  a3", "  a4", "  a5", "  a6", "  a7",
    "  s2", "  s3", "  s4", "  s5", "  s6", "  s7", "  s8",
    "  s9", " s10", " s11", "  t3", "  t4", "  t5", "  t6",
};

static void exc_frame_print(ottf_trapframe_t *exc_info) {
  if (exc_info) {
    base_printf("===== Exception Frame @ %08x =====\n", exc_info);
    base_printf(" mepc=%08x", exc_info->mepc);
    for (size_t i = 0; i < kOttfTrapframeRegs; ++i) {
      if (i % 4 == 0) {
        base_printf("\n");
      }
      base_printf(" %4s=%08x", exc_frame[i], exc_info->u.regs[i]);
    }
    base_printf("\n");
    base_printf(" msts=%08x", exc_info->mstatus);
    uint32_t *sp = (uint32_t *)((char *)exc_info + sizeof(ottf_trapframe_t));
    base_printf("\n");
    uint32_t ram_base_addr =
        dt_sram_ctrl_memory_base(kDtSramCtrlMain, kDtSramCtrlMemoryRam);
    uint32_t *ram_start = (uint32_t *)ram_base_addr;
    uint32_t ram_size =
        dt_sram_ctrl_memory_size(kDtSramCtrlMain, kDtSramCtrlMemoryRam);
    uint32_t *ram_end = (uint32_t *)(ram_base_addr + ram_size);

    extern const char _text_start[], _text_end[];
    const uint32_t text_start = (uint32_t)_text_start;
    const uint32_t text_end = (uint32_t)_text_end;
    base_printf("===== Call Stack =====\n");
    for (; sp >= ram_start && sp < ram_end; ++sp) {
      uint32_t val = *sp;
      if (val >= text_start && val < text_end) {
        base_printf("    %08x\n", val);
      }
    }
  }
}

void ottf_generic_fault_print(ottf_trapframe_t *exc_info, const char *reason,
                              uint32_t mcause) {
  exc_frame_print(exc_info);
  LOG_ERROR("FAULT: %s. MCAUSE=%08x MEPC=%08x MTVAL=%08x", reason, mcause,
            ibex_mepc_read(), ibex_mtval_read());
}

static void generic_fault_handler(ottf_trapframe_t *exc_info) {
  uint32_t mcause = ibex_mcause_read();
  ottf_generic_fault_print(exc_info, exception_reason[mcause & kIbexExcMax],
                           mcause);
  abort();
}

/**
 * The weak `pxCurrentTCB` symbol below enable the OTTF ISRs to be used without
 * the OTTF itself. This enables us to maintain one set of default ISRs for
 * testing, while also enabling writing tests that do not make use of the OTTF.
 * See the `crt_test` in `sw/device/tests/crt_test.c` for an example.
 */
OT_WEAK
void *pxCurrentTCB = NULL;

OT_WEAK
void ottf_exception_handler(ottf_trapframe_t *exc_info) {
  uint32_t mcause = ibex_mcause_read();

  switch ((ibex_exc_t)(mcause & kIbexExcMax)) {
    case kIbexExcInstrMisaligned:
      ottf_instr_misaligned_fault_handler(exc_info);
      break;
    case kIbexExcInstrAccessFault:
      ottf_instr_access_fault_handler(exc_info);
      break;
    case kIbexExcIllegalInstrFault:
      ottf_illegal_instr_fault_handler(exc_info);
      break;
    case kIbexExcBreakpoint:
      ottf_breakpoint_handler(exc_info);
      break;
    case kIbexExcLoadAccessFault:
      ottf_load_store_fault_handler(exc_info);
      break;
    case kIbexExcStoreAccessFault:
      ottf_load_store_fault_handler(exc_info);
      break;
    case kIbexExcMachineECall:
      ottf_machine_ecall_handler(exc_info);
      break;
    case kIbexExcUserECall:
      ottf_user_ecall_handler(exc_info);
      break;
    default:
      generic_fault_handler(exc_info);
  }
}

OT_WEAK
OT_ALIAS("generic_fault_handler")
void ottf_instr_misaligned_fault_handler(ottf_trapframe_t *exc_info);

OT_WEAK
OT_ALIAS("generic_fault_handler")
void ottf_instr_access_fault_handler(ottf_trapframe_t *exc_info);

OT_WEAK
OT_ALIAS("generic_fault_handler")
void ottf_illegal_instr_fault_handler(ottf_trapframe_t *exc_info);

OT_WEAK
OT_ALIAS("generic_fault_handler")
void ottf_breakpoint_handler(ottf_trapframe_t *exc_info);

OT_WEAK
OT_ALIAS("generic_fault_handler")
void ottf_load_store_fault_handler(ottf_trapframe_t *exc_info);

OT_WEAK
OT_ALIAS("generic_fault_handler")
void ottf_machine_ecall_handler(ottf_trapframe_t *exc_info);

OT_WEAK
OT_ALIAS("generic_fault_handler")
void ottf_user_ecall_handler(ottf_trapframe_t *exc_info);

OT_WEAK
void ottf_software_isr(ottf_trapframe_t *exc_info) {
  ottf_generic_fault_print(exc_info, "Software IRQ", ibex_mcause_read());
  abort();
}

OT_WEAK
void ottf_timer_isr(ottf_trapframe_t *exc_info) {
  ottf_generic_fault_print(exc_info, "Timer IRQ", ibex_mcause_read());
  abort();
}

OT_WEAK
bool ottf_console_flow_control_isr(ottf_trapframe_t *exc_info) { return false; }

OT_WEAK
void ottf_external_isr(ottf_trapframe_t *exc_info) {
  const uint32_t kPlicTarget = 0;
  dif_rv_plic_irq_id_t plic_irq_id;
  CHECK_DIF_OK(dif_rv_plic_irq_claim(&ottf_plic, kPlicTarget, &plic_irq_id));

  dt_instance_id_t devid = dt_plic_id_to_instance_id(plic_irq_id);
  // See if the test code wants to handle it.
  bool handled = ottf_handle_irq(exc_info, devid, plic_irq_id);
  // If not, see if that interrupt corresponds to an OTTF console IRQ.
  // We must skip flow control in DV-sim as the console is not initialized.
  if (handled || (kDeviceType != kDeviceSimDV &&
                  ottf_console_flow_control_isr(exc_info))) {
    // Complete the IRQ at PLIC.
    CHECK_DIF_OK(
        dif_rv_plic_irq_complete(&ottf_plic, kPlicTarget, plic_irq_id));
    return;
#if OPENTITAN_HAS_ALERT_HANDLER
  } else if (ottf_alerts_should_handle_irq(devid, plic_irq_id)) {
    ottf_alert_isr(exc_info);
    // Complete the IRQ at PLIC.
    CHECK_DIF_OK(
        dif_rv_plic_irq_complete(&ottf_plic, kPlicTarget, plic_irq_id));
    return;
#endif  // OPENTITAN_HAS_ALERT_HANDLER
  }

  LOG_ERROR("unhandled IRQ: plic_id=%d, instance ID=%d", plic_irq_id, devid);
  ottf_generic_fault_print(exc_info, "External IRQ", ibex_mcause_read());
  abort();
}

static void generic_internal_irq_handler(ottf_trapframe_t *exc_info) {
  exc_frame_print(exc_info);
  LOG_ERROR("FAULT: Internal IRQ. MNCAUSE=%08x MNEPC=%08x MNVAL=%08x",
            ibex_mncause_read(), ibex_mnepc_read(), ibex_mnval_read());
  abort();
}

OT_WEAK
bool ottf_handle_irq(ottf_trapframe_t *exc_info, dt_instance_id_t devid,
                     dif_rv_plic_irq_id_t plic_id) {
  OT_DISCARD(exc_info);
  OT_DISCARD(devid);
  OT_DISCARD(plic_id);
  return false;
}

OT_WEAK
OT_ALIAS("generic_internal_irq_handler")
void ottf_external_nmi_handler(ottf_trapframe_t *exc_info);

OT_WEAK
OT_ALIAS("generic_internal_irq_handler")
void ottf_load_integrity_error_handler(ottf_trapframe_t *exc_info);

OT_WEAK
void ottf_internal_isr(ottf_trapframe_t *exc_info) {
  uint32_t mncause = ibex_mncause_read();
  switch ((ibex_internal_irq_t)(mncause)) {
    case kIbexInternalIrqLoadInteg:
      ottf_load_integrity_error_handler(exc_info);
      break;
    case kIbexInternalIrqNmi:
      ottf_external_nmi_handler(exc_info);
      break;
    default:
      generic_internal_irq_handler(exc_info);
  }
}
