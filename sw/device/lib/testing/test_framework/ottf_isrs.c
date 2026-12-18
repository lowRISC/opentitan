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

enum {
  kInterrupt = (1u << 31),
};

/**
 * Names for `mcause` values. Unlisted values are printed as "Unknown".
 *
 * Exceptions from
 * https://riscv.org/wp-content/uploads/2017/05/riscv-privileged-v1.10.pdf;
 * interrupts (MSB set) as raised by Ibex.
 */
static const struct {
  uint32_t mcause;
  const char *name;
} trap_causes[] = {
    // Exceptions.
    {0, "Instruction Misaligned"},
    {1, "Instruction Access"},
    {2, "Illegal Instruction"},
    {3, "Breakpoint"},
    {4, "Load Address Misaligned"},
    {5, "Load Access Fault"},
    {6, "Store Address Misaligned"},
    {7, "Store Access Fault"},
    {8, "U-mode Ecall"},
    {9, "S-mode Ecall"},
    {11, "M-mode Ecall"},
    {12, "Instruction Page Fault"},
    {13, "Load Page Fault"},
    {15, "Store Page Fault"},
#if defined(__CHERIOT__)
    {28, "CHERI Fault"},
#endif  // defined(__CHERIOT__)
    // Interrupts.
    {kInterrupt | 3, "Machine Software IRQ"},
    {kInterrupt | 7, "Machine Timer IRQ"},
    {kInterrupt | 11, "Machine External IRQ"},
    {kIbexInternalIrqNmi, "NMI"},
    {kIbexInternalIrqLoadInteg, "Load Integrity Error"},
};

static const char *mcause_lookup(uint32_t mcause) {
  for (size_t i = 0; i < ARRAYSIZE(trap_causes); ++i) {
    if (trap_causes[i].mcause == mcause) {
      return trap_causes[i].name;
    }
  }
  return "Unknown";
}

#if defined(__CHERIOT__)
static const char *exception_reason_cheriot[] = {
    "None",
    "Bounds Violation",
    "Tag Violation",
    "Seal Violation",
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
    "PERMIT_EXECUTE Violation",
    "PERMIT_LOAD Violation",
    "PERMIT_STORE Violation",
    "Reserved",
    "PERMIT_STORE_CAPABILITY Violation",
    "Reserved",
    "Reserved",
    "PERMIT_ACCESS_SYSTEM_REGISTERS Violation",
    "Reserved",
    "Reserved",
    "Reserved",
    "Reserved",
    "Reserved",
    "Reserved",
    "Reserved",
};
#endif  // defined(__CHERIOT__)

static const char *exc_frame[kOttfTrapframeRegs] = {
#if defined(__CHERIOT__)
    " cra", " ct0", " ct1", " ct2", " cs0", " cs1", " ca0", " ca1",
    " ca2", " ca3", " ca4", " ca5",
#else
    "  ra", "  t0", "  t1", "  t2", "  s0", "  s1",
    "  a0", "  a1", "  a2", "  a3", "  a4", "  a5",
#endif  // defined(__CHERIOT__)
#if !defined(__CHERIOT__)
    "  a6", "  a7", "  s2", "  s3", "  s4", "  s5", "  s6", "  s7",
    "  s8", "  s9", " s10", " s11", "  t3", "  t4", "  t5", "  t6",
#endif  // !defined(__CHERIOT__)
};

static const char *gpr_names[32] = {
#if defined(__CHERIOT__)
    "czero", "cra", "csp", "cgp", "ctp", "ct0", "ct1", "ct2",
    "cs0",   "cs1", "ca0", "ca1", "ca2", "ca3", "ca4", "ca5",
    "n/a",   "n/a", "n/a", "n/a", "n/a", "n/a", "n/a", "n/a",
    "n/a",   "n/a", "n/a", "n/a", "n/a", "n/a", "n/a", "n/a",
#else
    "zero", "ra", "sp", "gp", "tp",  "t0",  "t1", "t2", "s0", "s1", "a0",
    "a1",   "a2", "a3", "a4", "a5",  "a6",  "a7", "s2", "s3", "s4", "s5",
    "s6",   "s7", "s8", "s9", "s10", "s11", "t3", "t4", "t5", "t6",
#endif  // defined(__CHERIOT__)
};

#if defined(__CHERIOT__)
static const char *scr_names[32] = {
    "pcc", "n/a", "n/a", "n/a", "n/a",  "n/a",  "n/a",       "n/a",
    "n/a", "n/a", "n/a", "n/a", "n/a",  "n/a",  "n/a",       "n/a",
    "n/a", "n/a", "n/a", "n/a", "n/a",  "n/a",  "n/a",       "n/a",
    "n/a", "n/a", "n/a", "n/a", "mtcc", "mtdc", "mscratchc", "mepcc",
};
#endif  // defined(__CHERIOT__)

static void print_trapframe(ottf_trapframe_t *exc_info) {
#if defined(__CHERIOT__)
  base_printf("  mepc=%!p", exc_info->mepc);
  for (size_t i = 0; i < kOttfTrapframeRegs; i++) {
    base_printf("\n");
    base_printf("  %4s=%!p", exc_frame[i], exc_info->u.regs[i]);
  }
#else
  base_printf("  mepc=%08x", exc_info->mepc);
  for (size_t i = 0; i < kOttfTrapframeRegs; i++) {
    if (i % 4 == 0) {
      base_printf("\n");
    }
    base_printf("  %4s=%08x", exc_frame[i], exc_info->u.regs[i]);
  }
#endif  // defined(__CHERIOT__)
  base_printf("\n");
  base_printf("  msts=%08x\n", exc_info->mstatus);
}

static void print_trap_cause(uint32_t mcause, uint32_t mtval) {
  base_printf(" cause=%08x (%s)\n", mcause, mcause_lookup(mcause));
  base_printf(" mtval=%08x", mtval);
#if defined(__CHERIOT__)
  if (mcause == 0x1c) {
    uint32_t tval_cause = mtval & 0x1f;
    uint32_t tval_cap_idx = (mtval >> 5) & 0x1f;
    bool mtval_s = (mtval >> 10) & 0x1;
    base_printf(" (%s on %s %s)", exception_reason_cheriot[tval_cause],
                mtval_s ? "SCR" : "GPR",
                mtval_s ? scr_names[tval_cap_idx] : gpr_names[tval_cap_idx]);
  }
#endif  // defined(__CHERIOT__)
  base_printf("\n");
}

void ottf_generic_fault_print(ottf_trapframe_t *exc_info, uint32_t mcause) {
  uint32_t mtval = ibex_mtval_read();
  uintptr_t mepc = ibex_mepc_read();
  if (exc_info) {
    base_printf("===== Exception Frame @ %p =====\n", exc_info);
    print_trapframe(exc_info);
    print_trap_cause(mcause, mtval);

#if !defined(__CHERIOT__)
    uint32_t *sp = (uint32_t *)((char *)exc_info + sizeof(ottf_trapframe_t));
    uint32_t ram_base_addr =
        dt_sram_ctrl_memory_base(kDtSramCtrlMain, kDtSramCtrlMemoryRam);
    uint32_t *ram_start = OT_ADDR_TO_PTR(uint32_t *, ram_base_addr);
    uint32_t ram_size =
        dt_sram_ctrl_memory_size(kDtSramCtrlMain, kDtSramCtrlMemoryRam);
    uint32_t *ram_end = OT_ADDR_TO_PTR(uint32_t *, ram_base_addr + ram_size);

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
#endif  // !defined(__CHERIOT__)
  }
  LOG_ERROR("FAULT: %s. MCAUSE=%08x MEPC=%08x MTVAL=%08x",
            mcause_lookup(mcause), mcause, (uint32_t)OT_PTR_TO_ADDR(mepc),
            mtval);
}

static void generic_fault_handler(ottf_trapframe_t *exc_info) {
  uint32_t mcause = ibex_mcause_read();
  ottf_generic_fault_print(exc_info, mcause);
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
  ottf_generic_fault_print(exc_info, ibex_mcause_read());
  abort();
}

OT_WEAK
void ottf_timer_isr(ottf_trapframe_t *exc_info) {
  ottf_generic_fault_print(exc_info, ibex_mcause_read());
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
  ottf_generic_fault_print(exc_info, ibex_mcause_read());
  abort();
}

static void generic_internal_irq_handler(ottf_trapframe_t *exc_info) {
  ottf_generic_fault_print(exc_info, ibex_mcause_read());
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
  uint32_t mcause = ibex_mcause_read();
  switch ((ibex_internal_irq_t)(mcause)) {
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
