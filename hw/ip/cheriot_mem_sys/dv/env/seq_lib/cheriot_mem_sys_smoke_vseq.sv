// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// A valid one-capability sweep must be rejected in ePMP mode.
class cheriot_mem_sys_smoke_vseq extends cheriot_mem_sys_base_vseq;
  `uvm_object_utils(cheriot_mem_sys_smoke_vseq)
  `uvm_object_new

  task body();
    bit [31:0] base = cfg.tagged_regions.main_sram_base;
    csr_rd_check(.ptr(ral.tbre_regwen), .compare_value(1));
    csr_rd_check(.ptr(ral.tbre_status), .compare_value(0));
    csr_rd_check(.ptr(ral.tbre_epoch), .compare_value(0));

    csr_wr(.ptr(ral.intr_enable), .value(1));
    csr_wr(.ptr(ral.tbre_base_addr_shadowed), .value(base));
    csr_wr(.ptr(ral.tbre_num_caps_shadowed), .value(1));
    // A zero count or an address outside tagged memory would also reject the start.
    csr_rd_check(.ptr(ral.tbre_base_addr_shadowed), .compare_value(base));
    csr_rd_check(.ptr(ral.tbre_num_caps_shadowed), .compare_value(1));
    csr_wr(.ptr(ral.tbre_start), .value(1));
    csr_rd_check(.ptr(ral.tbre_status),
                 .compare_value(1 << ral.tbre_status.start_err.get_lsb_pos()));
    csr_rd_check(.ptr(ral.tbre_regwen), .compare_value(1));
    csr_rd_check(.ptr(ral.tbre_epoch), .compare_value(0));
    check_interrupts(.interrupts(1), .check_set(0));

    csr_wr(.ptr(ral.tbre_status), .value(1 << ral.tbre_status.start_err.get_lsb_pos()));
    csr_rd_check(.ptr(ral.tbre_status), .compare_value(0));
  endtask
endclass
