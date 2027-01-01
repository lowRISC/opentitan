// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
//
// A capability store whose NVM read-back has a bad response integrity: d_error towards the core,
// tag unchanged, and fatal_fault (theory_of_operation.md, "Error Handling"). The tag is cleared
// first or set by a matching store, so a store that changes it is seen. The scoreboard predicts
// both answers, the tag and the alert from the NVM answer's integrity, so a missing alert fails
// there too. The clean and the failed-read stores are in nvm_cap_store.
class cheriot_mem_sys_nvm_rsp_intg_vseq extends cheriot_mem_sys_nvm_cap_store_vseq;
  `uvm_object_utils(cheriot_mem_sys_nvm_rsp_intg_vseq)
  `uvm_object_new

  rand bit prior_tag;  // the tag before the corrupted store

  virtual task body();
    bit [31:0]                g = NvmBase + 32'h100;
    bit [31:0]                w0, w1;
    bit                       t, e0, e1;
    string                    gaps;
    int unsigned              n0, a0;
    cheriot_mem_sys_core_item it;
    cheriot_on();
    make_cap(MainSramBase, 0, PermsMemRw, w0, w1);
    nvm_program(g, w0, w1);
    // A plain store is refused and clears the tag.
    it = core_item(tlul_pkg::PutFullData, g + 4, 2, w1);
    core_access(it);
    core_load_cap_ok(g, t);
    `DV_CHECK_EQ(t, 1'b0, "a plain store must clear the tag")
    if (prior_tag) begin
      nvm_cap_store_wait(g, w0, w1, e0, e1);
      core_load_cap_ok(g, t);
      `DV_CHECK_EQ({e0, e1, t}, 3'b001, "a matching store must set the tag")
    end
    n0 = m_cored_h_seq.n_inj_applied;
    a0 = cfg.run.fatal_alerts_seen;
    m_cored_h_seq.inject(InjRspIntg, g, g + 4, InjReads);
    nvm_cap_store_wait(g, w0, w1, e0, e1);
    `DV_CHECK_EQ(m_cored_h_seq.n_inj_applied - n0, 1, "W0's NVM read must be corrupted once")
    core_load_cap_ok(g, t);
    fork begin : wait_alert
      fork
        wait (cfg.run.fatal_alerts_seen > a0);
        wait_cycles(2000);  // the scoreboard's alert window
      join_any
      disable fork;
    end join
    if (!e0) gaps = {gaps, " W0 answered without d_error;"};
    if (!e1) gaps = {gaps, " W1 answered without d_error;"};
    if (t != prior_tag) gaps = {gaps, $sformatf(" the tag changed to %0d;", t)};
    if (cfg.run.fatal_alerts_seen == a0) gaps = {gaps, " no fatal_fault alert;"};
    // Every outcome is checked before the gap is reported.
    if (gaps != "") begin
      `uvm_error("CMS_KNOWN_GAP_NVM_RSP_INTG",
                 {"capability store with a bad NVM response integrity:", gaps})
    end
    // fatal_fault repeats until a reset: without one the run cannot end.
    do_reset();
  endtask
endclass
