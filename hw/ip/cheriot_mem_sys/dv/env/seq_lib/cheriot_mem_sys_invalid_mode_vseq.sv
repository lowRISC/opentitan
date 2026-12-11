// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// Check the documented strict decode while comparison is active. Reset between encodings
// so a fatal alert from an earlier case cannot satisfy a later case.
class cheriot_mem_sys_invalid_mode_vseq extends cheriot_mem_sys_feature_vseq;
  `uvm_object_utils(cheriot_mem_sys_invalid_mode_vseq)
  `uvm_object_new

  virtual task body();
    prim_mubi_pkg::mubi4_t encodings[$];
    bit [31:0] addresses[4] = '{MainSramBase + 'h100, NvmBase + 'h100, UntaggedBase, DataErrBase};
    tlul_pkg::tl_a_op_e ops[3] = '{tlul_pkg::Get, tlul_pkg::PutFullData, tlul_pkg::PutPartialData};
    for (int unsigned i = 0; i < 16; i++) begin
      prim_mubi_pkg::mubi4_t mode = prim_mubi_pkg::mubi4_t'(i);
      if (prim_mubi_pkg::mubi4_test_invalid(mode)) encodings.push_back(mode);
    end
    encodings.shuffle();
    foreach (encodings[m]) begin
      tl_seq_item rsp;
      // Finish the legal switch and establish tags before applying one faulty input.
      bit [31:0] w0, w1;
      bit tag;
      cheriot_on();
      make_kind_cap(MainSramBase, CapMemRw, 0, w0, w1);
      core_store_cap(addresses[0], w0, w1, 1);
      wait_quiet();
      core_load_cap(addresses[0], tag);
      `DV_CHECK_EQ_FATAL(tag, 1, "tagged SRAM precondition")
      wait_quiet();
      @(negedge cfg.m_core_agent_cfg.vif.clk);
      cfg.m_core_agent_cfg.vif.cheriot_ena = encodings[m];
      foreach (addresses[r]) foreach (ops[o]) begin
        for (int t = 0; t <= int'(ops[o] != tlul_pkg::PutPartialData); t++) begin
          cheriot_mem_sys_core_item it = core_item(ops[o], addresses[r],
              .tag(1'(t)), .data(32'h55aa_55aa));
          core_access(it);
          if (ops[o] == tlul_pkg::Get) `DV_CHECK_EQ(it.rtag, 0, "invalid mode returned a tag")
        end
      end
      bitmap_access(CorePort, tlul_pkg::Get, MetaRevbmBase, .rsp(rsp));
      `DV_CHECK_EQ(rsp.d_error, 1)
      tbre_sweep(MainSramBase, 1);
      csr_rd_check(.ptr(ral.tbre_status), .compare_value(1 << ral.tbre_status.start_err.get_lsb_pos()));
      do_reset(.restore_mode(0));
    end
  endtask
endclass
