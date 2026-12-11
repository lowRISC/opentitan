// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
//
// The scoreboard compares what the monitors observe with what the reference model expects
// (cheriot_mem_sys_ref_model, when cfg.en_cmodel is set):
// - every response on the core data port, the two bitmap ports and the `regs` port (register
//   reads): the error, the data in the bits the model is sure of, and the tag;
// - the core response opcode/size and integrity, preserving incoming faults;
// - fatal_fault: each alert the model expects must come, and no other;
// - the interrupt pin, at each register read;
// - the meta SRAM, word by word, whenever the bench is quiet after it changed, and at the end.
// It also checks what needs no model:
// - the meta SRAM is accessed only in CHERIoT mode;
// - the revocation engine reads only during a sweep;
// - a tag write-back changes its word, and none follows a failed read of it.
//
// It keeps the register model (RAL) up to date from the `regs` port; without the reference model
// (the common CIP tests) the RAL checks the register reads and alerts are checked the CIP way.
`uvm_analysis_imp_decl(_mode_sb)
`uvm_analysis_imp_decl(_core_req_sb)
`uvm_analysis_imp_decl(_tbre_h_req)
`uvm_analysis_imp_decl(_meta_req)
`uvm_analysis_imp_decl(_meta_rsp_sb)
`uvm_analysis_imp_decl(_activity)
`uvm_analysis_imp_decl(_model_cov)

class cheriot_mem_sys_feature_scoreboard extends cheriot_mem_sys_scoreboard;
  `uvm_component_utils(cheriot_mem_sys_feature_scoreboard)

  // The reference model (null without it).
  cheriot_mem_sys_ref_model ref_model;

  // ---- Observed, from the monitors ----
  uvm_tlm_analysis_fifo #(cheriot_mem_sys_core_item) core_fifo;
  uvm_tlm_analysis_fifo #(tl_seq_item)               revbm_fifo;
  uvm_tlm_analysis_fifo #(tl_seq_item)               corerevbm_fifo;
  uvm_tlm_analysis_fifo #(tl_seq_item)               regs_fifo;
  uvm_analysis_imp_mode_sb #(prim_mubi_pkg::mubi4_t, cheriot_mem_sys_feature_scoreboard)  mode_imp;
  uvm_analysis_imp_core_req_sb #(cheriot_mem_sys_core_item, cheriot_mem_sys_feature_scoreboard)
      core_req_imp;
  uvm_analysis_imp_tbre_h_req #(tl_seq_item, cheriot_mem_sys_feature_scoreboard) tbre_h_req_imp;
  uvm_analysis_imp_meta_req #(tl_seq_item, cheriot_mem_sys_feature_scoreboard)   meta_req_imp;
  uvm_analysis_imp_meta_rsp_sb #(tl_seq_item, cheriot_mem_sys_feature_scoreboard) meta_rsp_imp;
  // Any item on any other port: the bench is not quiet.
  uvm_analysis_imp_activity #(tl_seq_item, cheriot_mem_sys_feature_scoreboard)   activity_imp;
  // The TL-UL monitors (set by the environment), for the requests still waiting for an answer.
  tl_monitor regs_monitor;
  tl_monitor tl_monitors[$];

  // The reference model's coverage samples (write_model_cov), and where the engine's reads were.
  uvm_analysis_imp_model_cov #(cheriot_mem_sys_cov_item, cheriot_mem_sys_feature_scoreboard)
      model_cov_imp;
  protected bit cov_lower_seen[bit [31:0]], cov_upper_seen[bit [31:0]];
  protected bit [31:0] cov_last_tbre;
  protected bit cov_have_tbre;

  // The reference model's coverage samples. A store during a sweep (SweepRace) is completed here
  // with where the engine's reads were, which only this component sees (write_tbre_h_req), and is
  // also sampled as a snoop-window sample.
  function void write_model_cov(cheriot_mem_sys_cov_item c);
    if (!cfg.en_cov) return;
    if (c.kind == cheriot_mem_sys_cov_item::TbreStart && c.st_outcome == StartAccepted) begin
      cov_lower_seen.delete();
      cov_upper_seen.delete();
      cov_have_tbre = 0;
    end
    if (c.kind == cheriot_mem_sys_cov_item::SweepRace && c.r_kind != RaceOutside) begin
      bit [31:0] granule = c.addr & ~32'h7;
      if (cov_have_tbre && tag_word_addr(c.addr) == tag_word_addr(cov_last_tbre)) begin
        c.r_kind = RaceSameWord;
      end
      if (c.w_rev == TriYes) c.r_kind = RaceRevokedCap;
      // W0's read may already be presented before the ports show its handshake, so the earliest
      // window the ports can tell is "around" it.
      if (cov_upper_seen.exists(granule))      c.w_window = WindowLate;
      else if (cov_lower_seen.exists(granule)) c.w_window = WindowBetween;
      else                                     c.w_window = WindowAround;
      cov.sample_model(c.copy_as(cheriot_mem_sys_cov_item::SweepSnoop));
    end
    cov.sample_model(c);
  endfunction

  // ---- Expected, from the reference model ----
  uvm_tlm_analysis_fifo #(cheriot_mem_sys_rsp_exp)   core_exp_fifo;
  uvm_tlm_analysis_fifo #(cheriot_mem_sys_rsp_exp)   revbm_exp_fifo;
  uvm_tlm_analysis_fifo #(cheriot_mem_sys_rsp_exp)   corerevbm_exp_fifo;
  uvm_tlm_analysis_fifo #(cheriot_mem_sys_rsp_exp)   csr_exp_fifo;
  uvm_tlm_analysis_fifo #(cheriot_mem_sys_alert_exp) alert_exp_fifo;

  // An expected alert must come, and an observed one be expected, within this many cycles.
  localparam int unsigned AlertWindow = 2000;
  // A latched fatal alert repeats at least this often.
  localparam int unsigned FatalRepeat = 1000;
  // The bench is quiet after this many cycles without an item on any port.
  localparam int unsigned QuietCycles = 20;

  protected prim_mubi_pkg::mubi4_t mode = prim_mubi_pkg::MuBi4False;
  protected longint unsigned       cycle, last_activity;
  protected int unsigned           core_in_flight;
  protected bit                    meta_changed;
  // The meta SRAM as its writes leave it, and the tag words whose read failed (their
  // read-modify-write is aborted).
  protected bit [31:0]             meta_image[bit [31:0]];
  protected bit                    aborted_words[bit [31:0]];
  // The tag words whose last read had a broken integrity, and the write-backs of them seen, which
  // are reported, not judged (write_meta_rsp_sb).
  protected bit                    intg_fault_words[bit [31:0]];
  protected int unsigned           n_unjudged_write_backs;
  // Alerts: the fatal one latched, ALERT_TEST alerts and observed alerts waiting for their match
  // (the cycle each arrived), an optional one allowed.
  protected bit                    fatal_expected, fatal_seen;
  protected longint unsigned       fatal_since, last_alert;
  protected longint unsigned       alert_tests_q[$], unmatched_alerts_q[$];
  protected bit                    alert_optional;
  // The cycle the last ALERT_TEST write was accepted: an alert from then or earlier is not its.
  protected longint unsigned       last_alert_test_write;

  // Compared accesses, and the responses taken from the monitors (seen): a response whose
  // prediction never comes is seen but not compared, which check_phase reports.
  protected int unsigned n_core, n_bitmap, n_csr, n_meta_words, n_mismatch;
  protected int unsigned n_core_seen, n_bitmap_seen, n_csr_seen;
  // The C model test's must-fail twin: compared reads so far, and whether its flip happened.
  protected int unsigned n_reads;
  protected bit          corrupted;

  `uvm_component_new

  function void build_phase(uvm_phase phase);
    super.build_phase(phase);
    core_fifo          = new("core_fifo", this);
    revbm_fifo         = new("revbm_fifo", this);
    corerevbm_fifo     = new("corerevbm_fifo", this);
    regs_fifo          = new("regs_fifo", this);
    mode_imp           = new("mode_imp", this);
    core_req_imp       = new("core_req_imp", this);
    tbre_h_req_imp     = new("tbre_h_req_imp", this);
    meta_req_imp       = new("meta_req_imp", this);
    meta_rsp_imp       = new("meta_rsp_imp", this);
    activity_imp       = new("activity_imp", this);
    model_cov_imp = new("model_cov_imp", this);
    core_exp_fifo      = new("core_exp_fifo", this);
    revbm_exp_fifo     = new("revbm_exp_fifo", this);
    corerevbm_exp_fifo = new("corerevbm_exp_fifo", this);
    csr_exp_fifo       = new("csr_exp_fifo", this);
    alert_exp_fifo     = new("alert_exp_fifo", this);
    // With the reference model, it is the alerts' checker.
    if (cfg.en_cmodel) do_alert_check = 1'b0;
  endfunction

  task run_phase(uvm_phase phase);
    super.run_phase(phase);
    fork
      count_cycles();
      forever begin
        cheriot_mem_sys_core_item act;
        core_fifo.get(act);
        if (cfg.en_cov) cov.core_access_cg.sample(act, region_of(act.addr));
        if (core_in_flight > 0) core_in_flight--;
        if (ref_model != null) begin
          n_core_seen++;
          compare_core(act);
        end
      end
      forever begin
        tl_seq_item act;
        revbm_fifo.get(act);
        if (cfg.en_cov) cov.bitmap_access_cg.sample(1'b0, act);
        if (ref_model != null) begin
          n_bitmap_seen++;
          compare_bitmap(act, revbm_exp_fifo);
        end
      end
      forever begin
        tl_seq_item act;
        corerevbm_fifo.get(act);
        if (cfg.en_cov) cov.bitmap_access_cg.sample(1'b1, act);
        if (ref_model != null) begin
          n_bitmap_seen++;
          compare_bitmap(act, corerevbm_exp_fifo);
        end
      end
      forever begin
        tl_seq_item act;
        regs_fifo.get(act);
        if (ref_model != null && !act.d_error && !act.is_write()) begin
          n_csr_seen++;
          compare_csr(act);
        end
      end
      forever begin
        cheriot_mem_sys_alert_exp exp;
        alert_exp_fifo.get(exp);
        expect_alert(exp.kind);
      end
    join_none
  endtask

  // ---- Responses ----

  protected task compare_core(cheriot_mem_sys_core_item act);
    cheriot_mem_sys_rsp_exp exp;
    bit [31:0] rdata = act.rdata;
    bit        rtag  = act.rtag;
    core_exp_fifo.get(exp);
    n_core++;
    if (act.d_opcode != (act.is_write() ? tlul_pkg::AccessAck : tlul_pkg::AccessAckData) ||
        act.d_size != act.size) mismatch("core response opcode or size does not match its request");
    check_syndromes(exp, act.d_opcode, act.d_size, act.err, act.rdata, act.d_user);
    compare_forward(act, exp);
    corrupt_core_read(act, exp, rdata, rtag);
    if (rdata != act.rdata) compare(exp, act.err, act.rdata);
    compare(exp, act.err, rdata, .injected_data(rdata != act.rdata));
    if (rtag != act.rtag && !exp.rtag_set[act.rtag])
      mismatch("core response tag was incorrect before checker injection");
    if (!act.err && !exp.rtag_set[rtag]) begin
      mismatch($sformatf("%s: tag %0d, expected %s", exp.what, rtag,
                         exp.rtag_set == 2'b01 ? "0" : exp.rtag_set == 2'b10 ? "1" : "0 or 1"),
               rtag != act.rtag);
    end
  endtask

  // The forwarded request's routing fields, at the given address, against the prediction.
  protected function bit fwd_routing_ok(tl_seq_item fwd, bit [31:0] addr,
                                        cheriot_mem_sys_rsp_exp exp);
    tlul_pkg::tl_a_user_t user = fwd.a_user;
    return fwd.a_opcode == exp.fwd_opcode && addr == exp.fwd_addr && fwd.a_size == exp.fwd_size &&
           fwd.a_mask == exp.fwd_mask && fwd.a_source == exp.fwd_source &&
           user.instr_type == exp.fwd_instr_type;
  endfunction

  // The request forwarded to the crossbar for a core access. CorruptForward then checks the
  // checker's copy of a forwarded write moved to the next word, as a wrong address that nothing
  // reads back would be, through the same comparison.
  protected function void compare_forward(cheriot_mem_sys_core_item act,
                                          cheriot_mem_sys_rsp_exp exp);
    tl_seq_item           fwd  = exp.fwd;
    tlul_pkg::tl_a_op_e   op   = tlul_pkg::tl_a_op_e'(fwd.a_opcode);
    tlul_pkg::tl_a_user_t user = fwd.a_user;
    if (!fwd_routing_ok(fwd, fwd.a_addr, exp)) begin
      mismatch($sformatf({"%s: forwarded as %s 0x%08x size %0d mask %h source %0d instr_type %h, ",
                          "expected %s 0x%08x source %0d instr_type %h"}, exp.what, op.name(),
                         fwd.a_addr, fwd.a_size, fwd.a_mask, fwd.a_source, user.instr_type,
                         exp.fwd_opcode.name(), exp.fwd_addr, exp.fwd_source, exp.fwd_instr_type));
    end else if (act.is_write() && cfg.corrupt_check(CorruptForward) &&
                 !fwd_routing_ok(fwd, fwd.a_addr ^ 32'h4, exp)) begin
      mismatch($sformatf("%s: forwarded to 0x%08x, expected 0x%08x", exp.what,
                         fwd.a_addr ^ 32'h4, exp.fwd_addr), 1'b1);
    end
    if ((fwd.a_data & exp.fwd_data_care) != (exp.fwd_data & exp.fwd_data_care)) begin
      mismatch($sformatf("%s: forwarded data 0x%08x, expected 0x%08x (bits 0x%08x)", exp.what,
                         fwd.a_data, exp.fwd_data, exp.fwd_data_care));
    end
    if (tl_a_cmd_intg_ok(fwd) != exp.fwd_cmd_intg_ok) begin
      mismatch($sformatf("%s: forwarded command integrity %s", exp.what,
                         exp.fwd_cmd_intg_ok ? "broken" : "repaired"));
    end
    if (exp.fwd_data_care != 0 &&
        (user.data_intg == tlul_pkg::get_data_intg(fwd.a_data)) != exp.fwd_data_intg_ok) begin
      mismatch($sformatf("%s: forwarded data integrity %s", exp.what,
                         exp.fwd_data_intg_ok ? "broken" : "repaired"));
    end
  endfunction

  protected task compare_bitmap(tl_seq_item act,
                                uvm_tlm_analysis_fifo #(cheriot_mem_sys_rsp_exp) exp_fifo);
    cheriot_mem_sys_rsp_exp exp;
    bit        err  = act.d_error;
    bit [31:0] data = act.d_data;
    exp_fifo.get(exp);
    n_bitmap++;
    if (act.d_opcode != (act.is_write() ? tlul_pkg::AccessAck : tlul_pkg::AccessAckData) ||
        act.d_size != act.a_size) mismatch("bitmap response opcode or size does not match request");
    check_syndromes(exp, tlul_pkg::tl_d_op_e'(act.d_opcode), act.d_size, act.d_error, act.d_data,
                    act.d_user);
    corrupt_bitmap_response(act, exp, err, data);
    if (err != act.d_error || data != act.d_data) compare(exp, act.d_error, act.d_data);
    compare(exp, err, data, .injected_err(err != act.d_error), .injected_data(data != act.d_data));
  endtask

  protected task compare_csr(tl_seq_item act);
    cheriot_mem_sys_rsp_exp exp;
    bit [31:0] data = act.d_data;
    csr_exp_fifo.get(exp);
    n_csr++;
    if (csr_at(act.a_addr) == ral.tbre_epoch && cfg.corrupt_check(CorruptEpoch)) data ^= 2;
    if (data != act.d_data) compare(exp, 1'b0, act.d_data);
    compare(exp, 1'b0, data, .injected_data(data != act.d_data));
  endtask

  // The response's integrity syndromes must be the ones the model expects (zero when intact). With
  // intg_optional, an intact response is allowed as well.
  protected function void check_syndromes(cheriot_mem_sys_rsp_exp exp, tlul_pkg::tl_d_op_e opcode,
                                          bit [1:0] size, bit error, bit [31:0] data,
                                          tlul_pkg::tl_d_user_t user);
    bit [tlul_pkg::D2HRspIntgWidth-1:0] rsp_syn;
    bit [tlul_pkg::DataIntgWidth-1:0]   data_syn;
    d_intg_syndromes(opcode, size, error, data, user, rsp_syn, data_syn);
    if (rsp_syn != exp.rsp_intg_syndrome && !(exp.intg_optional && rsp_syn == 0)) begin
      mismatch($sformatf("%s: response integrity syndrome changed", exp.what));
    end
    if (data_syn != exp.data_intg_syndrome && !(exp.intg_optional && data_syn == 0)) begin
      mismatch($sformatf("%s: data integrity syndrome changed", exp.what));
    end
  endfunction

  protected function void compare(cheriot_mem_sys_rsp_exp exp, bit err, bit [31:0] rdata,
                                  bit injected_err = 0, bit injected_data = 0);
    if (exp.relation_error != "") mismatch({exp.what, ": ", exp.relation_error});
    if (exp.err_care && err != exp.err) begin
      mismatch($sformatf("%s: d_error %0d, expected %0d", exp.what, err, exp.err), injected_err);
    end else if (!err && (rdata & exp.rdata_care) != (exp.rdata & exp.rdata_care)) begin
      mismatch($sformatf("%s: data 0x%08x, expected 0x%08x (bits 0x%08x)", exp.what, rdata,
                         exp.rdata, exp.rdata_care), injected_data);
    end
  endfunction

  protected function void mismatch(string msg, bit injected = 0);
    if (injected) begin
      `uvm_error("CMS_EXPECTED_MISMATCH", msg)
    end else begin
      n_mismatch++;
      `uvm_error(`gfn, msg)
    end
  endfunction

  // The register at a `regs` port address, as process_tl_access finds it (null if unmapped).
  protected function uvm_reg csr_at(bit [31:0] addr);
    return ral.default_map.get_reg_by_offset(ral.get_word_aligned_addr(addr));
  endfunction

  // ---- Must-fail twins: the planted checker faults (cheriot_mem_sys_env_cfg) ----
  // Each changes the observed value just before its comparison, so that comparison must fail.

  // A core read: CorruptData flips a compared data bit, CorruptLoadTag / CorruptStickyTag (W1
  // reads only) the tag. The C model test's twin (+cheriot_mem_sys_cmodel_corrupt=<n>) flips a
  // compared data bit of the n-th compared read that has data to compare.
  protected function void corrupt_core_read(cheriot_mem_sys_core_item act,
                                            cheriot_mem_sys_rsp_exp exp,
                                            inout bit [31:0] rdata, inout bit rtag);
    if (cfg.cmodel_corrupt != 0 && act.opcode == tlul_pkg::Get && !act.err) begin
      n_reads++;
      if (!corrupted && n_reads >= cfg.cmodel_corrupt && exp.rdata_care != 0 &&
          !(exp.err_care && exp.err)) begin
        rdata    ^= lowest_set_bit(exp.rdata_care);
        corrupted = 1'b1;
        cfg.corrupt_applied = 1'b1;
        `uvm_info(`gfn, $sformatf("read %0d at 0x%08x compared with bit 0x%08x flipped", n_reads,
                                  act.addr, lowest_set_bit(exp.rdata_care)), UVM_LOW)
      end
    end
    if (act.is_write() || act.err) return;
    if (exp.rdata_care != 0 && cfg.corrupt_check(CorruptData)) begin
      rdata ^= lowest_set_bit(exp.rdata_care);
    end
    if (exp.rtag_set != 2'b11 &&
        (cfg.corrupt_check(CorruptLoadTag) || (act.addr[2] && cfg.corrupt_check(CorruptStickyTag))))
      rtag = !rtag;
  endfunction

  // A bitmap response: CorruptErr flips d_error, CorruptRevbm a compared data bit of a read.
  protected function void corrupt_bitmap_response(tl_seq_item act, cheriot_mem_sys_rsp_exp exp,
                                                  inout bit err, inout bit [31:0] data);
    if (cfg.corrupt_check(CorruptErr)) err = !err;
    if (!act.is_write() && !err && exp.rdata_care != 0 && cfg.corrupt_check(CorruptRevbm)) begin
      data ^= lowest_set_bit(exp.rdata_care);
    end
  endfunction

  // ---- Alerts ----

  protected function void expect_alert(alert_exp_e kind);
    case (kind)
      AlertExpFatal: begin
        fatal_expected = 1'b1;
        fatal_since    = cycle;
        // An alert that came first, from the fault the model has just learnt of
        if (unmatched_alerts_q.size() > 0) begin
          unmatched_alerts_q.delete();
          fatal_seen = 1'b1;
          last_alert = cycle;
        end
      end
      AlertExpTest: begin
        // Only an alert that came after this ALERT_TEST write was accepted can be its alert (the
        // alert takes cycles to come). An older one stays unmatched: a fault the model has not
        // judged yet may explain it, else its window expires and it is reported.
        int idx[$];
        idx = unmatched_alerts_q.find_first_index(c) with (c > last_alert_test_write);
        if (idx.size() > 0) unmatched_alerts_q.delete(idx[0]);
        else alert_tests_q.push_back(cycle);
      end
      default: alert_optional = 1'b1;
    endcase
  endfunction

  virtual function void on_alert(string alert_name, alert_agent_pkg::alert_seq_item item);
    if (alert_name == "fatal_fault") cfg.run.fatal_alerts_seen++;
    if (ref_model == null) begin
      super.on_alert(alert_name, item);
      return;
    end
    if (alert_name != "fatal_fault") begin
      mismatch($sformatf("unexpected %s alert", alert_name));
      return;
    end
    last_alert = cycle;
    if (alert_tests_q.size() > 0) void'(alert_tests_q.pop_front());
    else if (fatal_expected) fatal_seen = 1'b1;
    else if (!alert_optional) unmatched_alerts_q.push_back(cycle);
  endfunction

  // Every cycle: the deadlines of the expected and the unmatched alerts, and the quiet points.
  protected task count_cycles();
    int unsigned invalid_enable_cycles = 0;
    forever begin
      @(cfg.clk_rst_vif.cbn);
      cycle++;
      // CIP interrupt coverage uses the RAL's expected state and the external pin.
      // Run for common CIP tests too, where there is no C reference model.
      if (cfg.en_cov && !cfg.under_reset) begin
        bit [31:0] intr_en = cfg.ral.intr_enable.get_mirrored_value();
        bit [31:0] intr_state = cfg.ral.intr_state.get_mirrored_value();
        cov.intr_cg.sample(0, intr_en[0], intr_state[0]);
        cov.intr_pins_cg.sample(0, cfg.intr_vif.pins[0]);
      end
      // A persistently invalid public enable with comparison active must raise fatal_fault.
      // Allow the documented three-cycle maximum lockstep alignment window.
      if (!cfg.under_reset && cfg.m_core_agent_cfg.vif.rst_n &&
          cfg.m_core_agent_cfg.vif.cheriot_ena_cmp == prim_mubi_pkg::MuBi4True &&
          prim_mubi_pkg::mubi4_test_invalid(cfg.m_core_agent_cfg.vif.cheriot_ena)) begin
        if (invalid_enable_cycles < 4) invalid_enable_cycles++;
      end else invalid_enable_cycles = 0;
      if (ref_model == null || cfg.under_reset) continue;
      if (invalid_enable_cycles == 4 && !fatal_expected) expect_alert(AlertExpFatal);
      if (alert_tests_q.size() > 0 && cycle - alert_tests_q[0] > AlertWindow) begin
        void'(alert_tests_q.pop_front());
        mismatch("an ALERT_TEST write raised no fatal_fault alert");
      end
      if (unmatched_alerts_q.size() > 0 && cycle - unmatched_alerts_q[0] > AlertWindow) begin
        void'(unmatched_alerts_q.pop_front());
        mismatch("fatal_fault alert that nothing raised");
      end
      if (fatal_expected && !fatal_seen && cycle - fatal_since > AlertWindow) begin
        fatal_seen = 1'b1;  // reported once
        mismatch("a fault the documents say raises fatal_fault raised none");
      end
      if (fatal_expected && fatal_seen && cycle - last_alert > FatalRepeat) begin
        last_alert = cycle;
        mismatch("fatal_fault is not latched: it stopped before the reset");
      end
      if (meta_changed && core_in_flight == 0 && !tl_pending() &&
          cycle - last_activity >= QuietCycles && !ref_model.sweep_active()) begin
        meta_changed = 1'b0;
        compare_meta("at a quiet point");
      end
    end
  endtask

  // ---- What needs no model ----

  function void write_mode_sb(prim_mubi_pkg::mubi4_t m);
    mode = m;
  endfunction

  function void write_core_req_sb(cheriot_mem_sys_core_item it);
    core_in_flight++;
    last_activity = cycle;
  endfunction

  function void write_activity(tl_seq_item it);
    last_activity = cycle;
  endfunction

  function void write_meta_req(tl_seq_item it);
    last_activity = cycle;
    if (mode != prim_mubi_pkg::MuBi4True) begin
      `uvm_error(`gfn, $sformatf("meta SRAM accessed at 0x%08x with cheriot_ena_i 0x%0h",
                                 it.a_addr, mode))
    end
  endfunction

  // The revocation engine reads only during a sweep. A register write takes effect when it is
  // accepted, but the model learns of it from the answer, which the bench may hold back for as
  // long as it likes: so a read while the model is idle is judged once every TBRE_START write
  // accepted by then has been answered and the model has taken it (one cycle on). One cycle of
  // grace also covers a read seen in the same cycle as the start write's acceptance.
  function void write_tbre_h_req(tl_seq_item it);
    last_activity = cycle;
    if (cfg.en_cov) begin
      cov_have_tbre = 1;
      cov_last_tbre = it.a_addr;
      if (it.a_addr[2]) cov_upper_seen[it.a_addr & ~32'h7] = 1;
      else cov_lower_seen[it.a_addr & ~32'h7] = 1;
    end
    if (ref_model == null || ref_model.sweep_active()) return;
    fork
      begin
        bit [31:0] addr = it.a_addr;
        cfg.clk_rst_vif.wait_clks(1);
        while (start_write_pending() && !cfg.under_reset) cfg.clk_rst_vif.wait_clks(1);
        cfg.clk_rst_vif.wait_clks(1);
        if (!cfg.under_reset && !ref_model.sweep_active()) begin
          `uvm_error(`gfn, $sformatf("the revocation engine read 0x%08x outside a sweep", addr))
        end
      end
    join_none
  endfunction

  // A write to TBRE_START with START set, accepted on the `regs` port and not answered yet.
  protected function bit start_write_pending();
    if (regs_monitor == null) return 1'b0;
    foreach (regs_monitor.pending_a_req[s]) begin
      tl_seq_item req = regs_monitor.pending_a_req[s];
      if (req.is_write() && csr_at(req.a_addr) == ral.tbre_start && req.a_data[0]) return 1'b1;
    end
    return 1'b0;
  endfunction

  // A request on one of the TL-UL ports still waiting for its answer.
  protected function bit tl_pending();
    foreach (tl_monitors[i]) if (tl_monitors[i].pending_a_req.size() != 0) return 1'b1;
    return 1'b0;
  endfunction

  // A tag word's write-back: it changes the word, and none follows a read of it answered with
  // d_error ("Error Handling": "Device error on the tag path: Read-modify-write aborted").
  // After a read answered with a broken integrity (no d_error) the documents give only the
  // fatal_fault alert; they do not say whether the write-back must be dropped too. Until they do,
  // such a write-back is reported, not judged.
  function void write_meta_rsp_sb(tl_seq_item it);
    bit [31:0] word = {it.a_addr[31:2], 2'b00};
    bit        tag  = it.a_addr >= MetaNvmTagBase;
    last_activity = cycle;
    if (!it.is_write()) begin
      if (tag) begin
        if (it.d_error) aborted_words[word] = 1'b1;
        else            aborted_words.delete(word);
        if (!it.d_error && !tl_d_intg_ok(it)) intg_fault_words[word] = 1'b1;
        else                                  intg_fault_words.delete(word);
      end
      return;
    end
    if (tag && aborted_words.exists(word)) begin
      `uvm_error(`gfn, $sformatf("tag word 0x%08x written back after its read failed", word))
    end
    if (tag && intg_fault_words.exists(word)) begin
      n_unjudged_write_backs++;
      `uvm_info(`gfn, $sformatf({"tag word 0x%08x written back after its read had a broken ",
                                 "integrity (not judged: the documents are silent)"}, word),
                UVM_LOW)
    end
    if (tag && meta_image.exists(word) && meta_image[word] == it.a_data &&
        it.a_mask == 4'hf) begin
      `uvm_error(`gfn, $sformatf("tag word 0x%08x written back unchanged (0x%08x)", word,
                                 it.a_data))
    end
    if (!it.d_error) begin
      meta_image[word] = it.a_data;
      meta_changed = 1'b1;
    end
  endfunction

  // ---- The meta SRAM ----

  protected function void compare_meta(string why);
    bit [31:0] value, care, actual, observed;
    int unsigned n;
    for (int unsigned off = 0; off < ref_model.meta_bytes(); off += 4) begin
      ref_model.meta_word(off, value, care);
      actual = cfg.meta_mem.read(MetaBase + off);
      observed = actual;
      corrupt_meta_word(off, care, actual);
      if (observed != actual && ((observed ^ value) & care) != 0)
        mismatch("metadata word was incorrect before checker injection");
      n_meta_words++;
      if ((actual & care) != (value & care) && n++ < 8) begin
        mismatch($sformatf("meta SRAM %s: word 0x%04x is 0x%08x, expected 0x%08x (bits 0x%08x)",
                           why, off, actual, value, care), actual != observed);
      end
    end
  endfunction

  // A must-fail twin's planted fault on a compared tag word: CorruptSweep once a sweep has ended,
  // CorruptRace once the race test's race has happened.
  protected function void corrupt_meta_word(bit [31:0] off, bit [31:0] care,
                                            inout bit [31:0] actual);
    if (care == 0 || MetaBase + off < MetaNvmTagBase) return;
    if ((ref_model.completed_sweeps != 0 && cfg.corrupt_check(CorruptSweep)) ||
        (cfg.run.race_complete && cfg.corrupt_check(CorruptRace))) begin
      actual ^= lowest_set_bit(care);
    end
  endfunction

  // ---- The `regs` port and the register model ----

  virtual task process_tl_access(tl_seq_item item, tl_channels_e channel, string ral_name);
    uvm_reg csr = cfg.ral_models[ral_name].default_map.get_reg_by_offset(
        cfg.ral_models[ral_name].get_word_aligned_addr(item.a_addr));
    if (csr == null) return;
    if (channel == AddrChannel && item.is_write()) begin
      void'(csr.predict(.value(item.a_data), .kind(UVM_PREDICT_WRITE), .be(item.a_mask)));
      if (csr == cfg.ral.alert_test) last_alert_test_write = cycle;
      // INTR_TEST is write-only: predict its effect on the sticky state, rather
      // than deriving expected state from the observed interrupt pin.
      if (csr == cfg.ral.intr_test && item.a_mask[0]) begin
        bit [31:0] intr_en = cfg.ral.intr_enable.get_mirrored_value();
        bit [31:0] intr_state = cfg.ral.intr_state.get_mirrored_value();
        intr_state[0] |= item.a_data[0];
        void'(cfg.ral.intr_state.predict(.value(intr_state), .kind(UVM_PREDICT_DIRECT)));
        if (cfg.en_cov)
          cov.intr_test_cg.sample(0, item.a_data[0], intr_en[0], intr_state[0]);
      end
    end
    if (channel == DataChannel && !item.is_write()) begin
      void'(csr.predict(.value(item.d_data), .kind(UVM_PREDICT_READ)));
    end
  endtask

  virtual function void do_read_check(dv_base_reg dv_reg, tl_seq_item item);
    // With the reference model, the scoreboard compares every register read with it.
    if (ref_model != null) return;
    // The revocation engine changes these; only the reference model predicts them.
    if (dv_reg.get_name() inside {"intr_state", "tbre_regwen", "tbre_status", "tbre_epoch"}) return;
    super.do_read_check(dv_reg, item);
  endfunction

  // A reset of the subsystem: the alerts it latched and the accesses in flight are gone.
  virtual function void reset(string kind = "HARD");
    super.reset(kind);
    cov_lower_seen.delete();
    cov_upper_seen.delete();
    cov_have_tbre = 0;
    core_fifo.flush();
    revbm_fifo.flush();
    corerevbm_fifo.flush();
    regs_fifo.flush();
    core_exp_fifo.flush();
    revbm_exp_fifo.flush();
    corerevbm_exp_fifo.flush();
    csr_exp_fifo.flush();
    if (ref_model != null) begin
      if (fatal_expected && !fatal_seen) mismatch("a fault raised no fatal_fault before the reset");
      if (alert_tests_q.size() > 0) mismatch("an ALERT_TEST alert did not come before the reset");
      // An alert nothing explains is judged now: its 2000-cycle window would outlast the reset.
      if (unmatched_alerts_q.size() > 0) begin
        mismatch("fatal_fault alert that nothing raised (before the reset)");
      end
      // Completed external responses must be compared before reset. Pending TBRE reads
      // are cancelled by the agent reset; an interrupted sweep retains either tag outcome.
      check_counts("before the reset");
      n_core_seen   = n_core;
      n_bitmap_seen = n_bitmap;
      n_csr_seen    = n_csr;
    end
    core_in_flight = 0;
    aborted_words.delete();
    intg_fault_words.delete();
    fatal_expected = 1'b0;
    fatal_seen     = 1'b0;
    alert_optional = 1'b0;
    alert_tests_q.delete();
    unmatched_alerts_q.delete();
  endfunction

  function void check_phase(uvm_phase phase);
    super.check_phase(phase);
    if (cfg.corrupt_kind != CorruptNone && !cfg.corrupt_applied) begin
      `uvm_error("CMS_CORRUPT_INACTIVE",
                 "requested checker corruption never reached its comparison")
    end

    if (ref_model == null) return;
    compare_meta("at the end of the test");
    if (alert_tests_q.size() > 0) mismatch("an ALERT_TEST alert did not come");
    if (unmatched_alerts_q.size() > 0) mismatch("fatal_fault alert that nothing raised");
    if (fatal_expected && !fatal_seen) mismatch("a fault raised no fatal_fault");
    if (!core_exp_fifo.is_empty() || !core_fifo.is_empty()) begin
      mismatch("core accesses left uncompared at the end of the test");
    end
    // A missing forwarded transfer leaves its core response without a prediction (check_counts).
    if (ref_model.unpaired_host_answers() != 0) begin
      mismatch($sformatf("%0d crossbar transfers on the core's host port without a core access",
                         ref_model.unpaired_host_answers()));
    end
    if (ref_model.unanswered_core_accesses() != 0) begin
      mismatch($sformatf("%0d core accesses taken but never answered",
                         ref_model.unanswered_core_accesses()));
    end
    if (!revbm_exp_fifo.is_empty() || !revbm_fifo.is_empty() ||
        !corerevbm_exp_fifo.is_empty() || !corerevbm_fifo.is_empty()) begin
      mismatch("bitmap accesses left uncompared at the end of the test");
    end
    if (!csr_exp_fifo.is_empty() || !regs_fifo.is_empty()) begin
      mismatch("register reads left uncompared at the end of the test");
    end
    check_counts("at the end of the test");
  endfunction

  // Every response taken from a monitor was compared: one still waiting for its prediction is not.
  protected function void check_counts(string when);
    if (n_core_seen != n_core) begin
      mismatch($sformatf("%0d core responses without a prediction %s", n_core_seen - n_core, when));
    end
    if (n_bitmap_seen != n_bitmap) begin
      mismatch($sformatf("%0d bitmap responses without a prediction %s", n_bitmap_seen - n_bitmap,
                         when));
    end
    if (n_csr_seen != n_csr) begin
      mismatch($sformatf("%0d register reads without a prediction %s", n_csr_seen - n_csr, when));
    end
  endfunction

  function void report_phase(uvm_phase phase);
    super.report_phase(phase);
    if (cfg.negative_test() && cfg.corrupt_applied && cfg.corrupt_detected == 0)
      `uvm_error("CMS_NEGCHECK", "the corrupted comparison was not detected")
    if (ref_model == null) return;
    `uvm_info(`gfn, $sformatf({"compared with the reference model: %0d core, %0d bitmap and %0d ",
                              "register accesses, %0d meta SRAM words; %0d mismatches%s"}, n_core,
                              n_bitmap, n_csr, n_meta_words, n_mismatch,
                              corrupted ? " (one read compared corrupted)" : ""), UVM_LOW)
    if (n_unjudged_write_backs != 0) begin
      `uvm_info(`gfn, $sformatf({"%0d tag write-backs after a read with a broken integrity, not ",
                                 "judged"}, n_unjudged_write_backs), UVM_LOW)
    end
    if (cfg.cmodel_corrupt != 0 && !corrupted) begin
      `uvm_error(`gfn, $sformatf("the corruption at read %0d never happened (%0d reads)",
                                 cfg.cmodel_corrupt, n_reads))
    end
  endfunction

endclass
