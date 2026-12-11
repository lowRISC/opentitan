// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
//
// In ePMP, the public ports must not access metadata or return a capability tag.
class cheriot_mem_sys_mode_gating_vseq extends cheriot_mem_sys_feature_vseq;
  `uvm_object_utils(cheriot_mem_sys_mode_gating_vseq)
  `uvm_object_new

  virtual task body();
    bit [31:0]   w0, w1;
    bit          t, e;
    tl_seq_item  rsp;
    // Plain core accesses pass directly to the external host in ePMP. The driver matches
    // the response by its source ID and the independent scoreboard checks the transaction.
    for (int id_bit = 5; id_bit < top_pkg::TL_AIW; id_bit++) begin
      cheriot_mem_sys_core_item it = core_item(tlul_pkg::Get, UntaggedBase);
      it.use_fixed_source = 1;
      it.source = top_pkg::TL_AIW'(1 << id_bit);
      core_access(it);
      `DV_CHECK_EQ(it.err, 0)
    end
    make_cap(MainSramBase, 0, PermsMemRw, w0, w1);
    begin
      for (int unsigned i = 0; i < 8; i++) core_load_cap(MainSramBase + 8 * i, t);
      core_store_cap(MainSramBase + 8 * 8, w0, w1, 1'b1);  // sets no tag
      core_store(MainSramBase + 8, 2, 32'h1, e);           // clears no tag
      for (int i = 0; i < 2; i++) begin
        bitmap_port_e port = bitmap_port_e'(i);
        bitmap_access(port, tlul_pkg::Get, MetaRevbmBase, .rsp(rsp));
        `DV_CHECK_EQ(rsp.d_error, 1'b1, $sformatf("ePMP bitmap read on %s", port.name()))
        bitmap_access(port, tlul_pkg::PutFullData, MetaRevbmBase + 4, .data(32'h1), .rsp(rsp));
        `DV_CHECK_EQ(rsp.d_error, 1'b1, $sformatf("ePMP bitmap write on %s", port.name()))
      end
      tbre_sweep(MainSramBase, 16);                        // ignored
      wait_quiet();
      wait_cycles(50);
    end
  endtask
endclass
