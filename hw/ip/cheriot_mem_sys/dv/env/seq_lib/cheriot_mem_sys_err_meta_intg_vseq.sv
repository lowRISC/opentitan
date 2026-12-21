// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
//
// A response integrity or data integrity fault on a meta SRAM response to the RMW filter raises
// fatal_fault, on a tag lookup and on a tag fill (theory_of_operation.md, "RMW Filter" and "Error
// Handling").
class cheriot_mem_sys_err_meta_intg_vseq extends cheriot_mem_sys_feature_vseq;
  `uvm_object_utils(cheriot_mem_sys_err_meta_intg_vseq)
  `uvm_object_new

  virtual task body();
    bit [31:0]  g, ta, d;
    bit         t, e;
    tl_seq_item rsp;
    cheriot_on();
    for (int unsigned c = 0; c < 4; c++) begin
      g  = MainSramBase + 32'h600 + 8 * c;
      ta = tag_word_addr(g);
      setup_tagged(g, 1'b1);
      m_meta_seq.inject((c % 2) ? InjDataIntg : InjRspIntg, ta, ta + 4, InjReads);
      if (c < 2) core_load(g, 2, 1'b1, d, t, e);                                  // a lookup
      else       core_access(core_item(tlul_pkg::PutFullData, g + 4, 2, 32'h0));  // a fill
      wait_quiet();
      do_reset();
    end
    // An integrity fault on a response to the software bitmap window: the subsystem passes it to
    // the requester; whether it also raises fatal_fault, the documents do not say (the reference
    // model allows it).
    bitmap_access(WindowPort, tlul_pkg::PutFullData, MetaRevbmBase, .data(32'h12345678), .mask('1),
                  .rsp(rsp));
    for (int unsigned c = 0; c < 3; c++) begin
      inj_kind_e kind = c == 0 ? InjErr : c == 1 ? InjRspIntg : InjDataIntg;
      m_meta_seq.inject(kind, MetaRevbmBase, MetaRevbmBase + 4, InjReads);
      bitmap_access(WindowPort, tlul_pkg::Get, MetaRevbmBase, .mask('1), .rsp(rsp));
      // Failed writes must leave the old word intact; a corrupted acknowledgement's integrity
      // does not refuse a write. The following read checks the reference model's state too.
      m_meta_seq.inject(kind, MetaRevbmBase, MetaRevbmBase + 4, InjWrites);
      bitmap_access(WindowPort, tlul_pkg::PutFullData, MetaRevbmBase, .data(32'habcd0000 + c),
                    .mask('1), .rsp(rsp));
      bitmap_access(WindowPort, tlul_pkg::Get, MetaRevbmBase, .mask('1), .rsp(rsp));
    end
    do_reset();
  endtask

endclass
