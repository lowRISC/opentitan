// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
//
// Bitmap writes during sealing/non-sealing sweeps, core stores around the
// external lower-word read, and a shared tag-word fault with INTR_ENABLE set.
// No requester is selected from internal arbitration; error, tag and sweep
// alternatives remain set-valued in the independent reference model.
class cheriot_mem_sys_ambiguous_overlaps_vseq extends cheriot_mem_sys_feature_vseq;
  `uvm_object_utils(cheriot_mem_sys_ambiguous_overlaps_vseq)
  `uvm_object_new

  virtual task body();
    bit [31:0] g = MainSramBase + 32'h900;
    bit [31:0] w0, w1;
    // A bitmap write and an active sweep overlap an external meta fault. The
    // model retains either bitmap value; a later reset clears the fault latch,
    // not SRAM or the model's uncertainty about that write.
    cheriot_on();
    revbm_write(0, 0);
    make_kind_cap(MainSramBase, CapMemRw, 0, w0, w1);
    core_store_cap(g, w0, w1, 1);
    wait_quiet();
    set_rsp_delay(m_tbre_h_seq, 50, 50);
    set_rsp_delay(m_meta_seq, 30, 30);
    tbre_sweep(g, 1, 0);
    m_meta_seq.inject(InjErr, MetaRevbmBase, MetaRevbmBase + 4, InjAny);
    revbm_write(0, 1);
    tbre_wait_idle();
    do_reset();
    restore_rsp_delay(m_meta_seq);
    for (int sealing = 0; sealing < 2; sealing++) begin
      // Observe W0 presented, W0 accepted, or W1 accepted on the external port.
      for (int window = 0; window < 3; window++) begin
        cheriot_on();
        make_kind_cap(MainSramBase, sealing ? CapSealing : CapMemRw, 0, w0, w1);
        core_store_cap(g, w0, w1, 1);
        wait_quiet();
        set_rsp_delay(m_tbre_h_seq, 50, 50);
        set_a_ready_delay(cfg.m_tbre_h_agent_cfg, window ? 50 : 1000, window ? 50 : 1000);
        fork
          tbre_sweep(g, 1, 0);
          begin
            // Observer armed before START, since the first read may precede its ack.
            do @(cfg.m_tbre_h_agent_cfg.vif.mon_cb);
            while (!(cfg.m_tbre_h_agent_cfg.vif.mon_cb.h2d.a_valid &&
                     cfg.m_tbre_h_agent_cfg.vif.mon_cb.h2d.a_address == g + (window == 2 ? 4 : 0) &&
                     (window == 0 || cfg.m_tbre_h_agent_cfg.vif.mon_cb.d2h.a_ready)));
            core_access(core_item(tlul_pkg::PutFullData, g + 4, .data(w1), .tag(1)));
          end
        join
        tbre_wait_idle();
        wait_quiet();
        do_reset();
      end
    end
    // An aligned core lookup and the sweep can both be candidates for this
    // externally injected meta fault. INTR_ENABLE must not narrow that choice.
    begin
      cheriot_mem_sys_core_item it;
      int before_injections;
      cheriot_on();
      setup_tagged(g, 1);
      csr_wr(.ptr(ral.intr_enable), .value(1));
      wait_quiet();
      set_rsp_delay(m_meta_seq, 50, 50);
      set_rsp_delay(m_cored_h_seq, 50, 50);
      before_injections = m_meta_seq.n_inj_applied;
      m_meta_seq.inject(InjErr, tag_word_addr(g), tag_word_addr(g) + 4, InjReads);
      tbre_sweep(g, 1, 0);
      it = core_item(tlul_pkg::Get, g, .tag(1));
      core_issue(it);
      tbre_wait_idle();
      wait (it.done);
      `DV_CHECK_EQ(m_meta_seq.n_inj_applied, before_injections + 1)
      wait_quiet();
      do_reset();
    end
  endtask
endclass
