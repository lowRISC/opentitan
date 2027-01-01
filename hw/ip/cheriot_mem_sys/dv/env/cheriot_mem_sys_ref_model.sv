// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
//
// The reference model: the C model of the subsystem (dv/cmodel/cms_core.h, written from the
// design documents) behind cms_cmodel_pkg, fed by the monitors. For every access on the core data
// port, the two bitmap ports and the `regs` port it sends the scoreboard the response the
// documents allow, and it sends the alerts it expects. It learns that a sweep has ended from a
// register read, as software does.
//
// What the subsystem receives on its host side is stimulus, which the model takes from the device
// agents' monitors: the crossbar's answer to each core access (one per access, in order), and the
// faults on the responses to the revocation engine and from the meta SRAM. A meta SRAM fault is
// attributed to every request that may have caused it (the outstanding external requests and the
// sweep); when there is more than one, each keeps every outcome the documents allow.
`uvm_analysis_imp_decl(_core_present)
`uvm_analysis_imp_decl(_core_req)
`uvm_analysis_imp_decl(_core_rsp)
`uvm_analysis_imp_decl(_mode)
`uvm_analysis_imp_decl(_backdoor)
`uvm_analysis_imp_decl(_cored_h_rsp)
`uvm_analysis_imp_decl(_tbre_h_rsp)
`uvm_analysis_imp_decl(_meta_rsp)
`uvm_analysis_imp_decl(_csr_req)
`uvm_analysis_imp_decl(_window_req)
`uvm_analysis_imp_decl(_core_window_req)

class cheriot_mem_sys_ref_model extends uvm_component;
  `uvm_component_utils(cheriot_mem_sys_ref_model)

  cheriot_mem_sys_env_cfg cfg;

  // ---- From the monitors ----
  uvm_analysis_imp_core_present #(cheriot_mem_sys_core_item, cheriot_mem_sys_ref_model)
      core_present_imp;
  uvm_analysis_imp_core_req #(cheriot_mem_sys_core_item, cheriot_mem_sys_ref_model) core_req_imp;
  uvm_analysis_imp_core_rsp #(cheriot_mem_sys_core_item, cheriot_mem_sys_ref_model) core_rsp_imp;
  uvm_analysis_imp_mode #(prim_mubi_pkg::mubi4_t, cheriot_mem_sys_ref_model)        mode_imp;
  uvm_analysis_imp_backdoor #(cheriot_mem_sys_backdoor_item, cheriot_mem_sys_ref_model)
      backdoor_imp;
  uvm_analysis_imp_cored_h_rsp #(tl_seq_item, cheriot_mem_sys_ref_model)     cored_h_rsp_imp;
  uvm_analysis_imp_tbre_h_rsp #(tl_seq_item, cheriot_mem_sys_ref_model)      tbre_h_rsp_imp;
  uvm_analysis_imp_meta_rsp #(tl_seq_item, cheriot_mem_sys_ref_model)        meta_rsp_imp;
  uvm_analysis_imp_csr_req #(tl_seq_item, cheriot_mem_sys_ref_model)         csr_req_imp;
  uvm_analysis_imp_window_req #(tl_seq_item, cheriot_mem_sys_ref_model)      window_req_imp;
  uvm_analysis_imp_core_window_req #(tl_seq_item, cheriot_mem_sys_ref_model) core_window_req_imp;
  // Completed accesses, predicted in the order they complete
  uvm_tlm_analysis_fifo #(cheriot_mem_sys_core_item) core_fifo;
  uvm_tlm_analysis_fifo #(tl_seq_item)               revbm_fifo;
  uvm_tlm_analysis_fifo #(tl_seq_item)               corerevbm_fifo;
  uvm_tlm_analysis_fifo #(tl_seq_item)               regs_fifo;

  // ---- To the scoreboard ----
  uvm_analysis_port #(cheriot_mem_sys_rsp_exp)   core_exp_port;
  uvm_analysis_port #(cheriot_mem_sys_rsp_exp)   revbm_exp_port;
  uvm_analysis_port #(cheriot_mem_sys_rsp_exp)   corerevbm_exp_port;
  uvm_analysis_port #(cheriot_mem_sys_rsp_exp)   csr_exp_port;
  uvm_analysis_port #(cheriot_mem_sys_alert_exp) alert_exp_port;
  uvm_analysis_port #(cheriot_mem_sys_cov_item)  coverage_port;

  // Sweeps the model has seen end (the scoreboard's CorruptSweep waits for the first).
  int unsigned completed_sweeps;

  // ---- State ----
  protected chandle                model;
  protected prim_mubi_pkg::mubi4_t mode = prim_mubi_pkg::MuBi4False;

  // A core access from its presentation to its response, and the meta SRAM faults that may be
  // its tag lookup's.
  typedef struct {
    cheriot_mem_sys_core_item req;
    bit                       meta_err;   // answered with d_error
    bit                       meta_intg;  // answered with a broken integrity
    bit                       ambiguous;  // the fault may be another request's as well
  } pending_core_t;
  // By presentation number; core_ids gives the numbers waiting per source ID, oldest first. The
  // number tells apart two uses of one source ID that meet in the same cycle.
  protected pending_core_t core_pending[int unsigned];
  protected int unsigned   core_ids[bit [top_pkg::TL_AIW-1:0]][$];
  protected int unsigned   n_core_present;
  // The crossbar's responses (with their integrity), one per core access, in order.
  protected tl_seq_item    host_rsp_q[$];
  // The core accesses taken and not yet answered, in order: host answer i belongs to entry i.
  protected cheriot_mem_sys_core_item core_taken_q[$];

  // A legal bitmap-window access from its request to its response, and the meta SRAM fault that
  // may be its own. Keyed {port, source}.
  typedef struct {
    tl_seq_item req;
    tl_seq_item fault;      // null if none
    bit         ambiguous;  // the fault may be another request's as well
  } pending_window_t;
  protected pending_window_t window_pending[bit [top_pkg::TL_AIW:0]];

  // Meta SRAM responses, attributed once every monitor has published the clock edge.
  protected tl_seq_item meta_inputs[$];
  // TBRE_START writes applied at their request, by source (their response is checked later).
  protected bit         early_start[bit [top_pkg::TL_AIW-1:0]];
  // The interrupt pin as each register read took its value, by source: the pin is registered, so
  // it shows the read's INTR_STATE & INTR_ENABLE in the cycle after the request.
  protected bit [top_pkg::TL_AIW-1:0] pin_wait_q[$];
  protected logic       read_pin[bit [top_pkg::TL_AIW-1:0]];

  // The alerts already sent to the scoreboard.
  protected bit fatal_sent;
  protected int alert_tests_sent;
  // The TRVK fault test's declared fault has been told to the model once (an optional alert).
  protected bit fault_declared;

  // The WTRC's capability sequence after a capability store's W1 is taken, which the model,
  // seeing only completed accesses, follows from the port handshakes: CapW1 until the crossbar
  // answers W1's NVM read, then CapTagWr until W1 is answered. Every core access is answered once
  // on the crossbar port, in order, so W1's NVM answer is the crossbar answer with W1's number.
  typedef enum bit [1:0] {WtrcOpen, WtrcW1, WtrcTagWr} wtrc_e;
  protected wtrc_e       wtrc = WtrcOpen;
  protected int unsigned n_core_taken, n_host_answers, w1_number;

  // The revocation engine's requests answered since the running sweep started: how often each word
  // of the sweep was read (full-word Get), and how many requests were anything else. The model
  // accepts a register read showing the engine idle only once every word of the sweep was read and
  // answered once, and nothing else was requested.
  protected int unsigned sweep_words_read[bit [31:0]];
  protected int unsigned sweep_stray_reads;

  // Coverage only: what ended the running sweep.
  protected bit cov_read_denied, cov_other_fault;

  `uvm_component_new

  function void build_phase(uvm_phase phase);
    super.build_phase(phase);
    core_present_imp    = new("core_present_imp", this);
    core_req_imp        = new("core_req_imp", this);
    core_rsp_imp        = new("core_rsp_imp", this);
    mode_imp            = new("mode_imp", this);
    backdoor_imp        = new("backdoor_imp", this);
    cored_h_rsp_imp     = new("cored_h_rsp_imp", this);
    tbre_h_rsp_imp      = new("tbre_h_rsp_imp", this);
    meta_rsp_imp        = new("meta_rsp_imp", this);
    window_req_imp      = new("window_req_imp", this);
    core_window_req_imp = new("core_window_req_imp", this);
    csr_req_imp         = new("csr_req_imp", this);
    core_fifo           = new("core_fifo", this);
    revbm_fifo          = new("revbm_fifo", this);
    corerevbm_fifo      = new("corerevbm_fifo", this);
    regs_fifo           = new("regs_fifo", this);
    core_exp_port       = new("core_exp_port", this);
    revbm_exp_port      = new("revbm_exp_port", this);
    corerevbm_exp_port  = new("corerevbm_exp_port", this);
    csr_exp_port        = new("csr_exp_port", this);
    alert_exp_port      = new("alert_exp_port", this);
    coverage_port       = new("coverage_port", this);
`ifdef CHERIOT_MEM_SYS_CMS_MAP
    model = cms_cmodel_pkg::cms_new(1);
`else
    model = cms_cmodel_pkg::cms_new(0);
`endif
  endfunction

  task run_phase(uvm_phase phase);
    fork
      track_reset();
      forever begin
        @(cfg.clk_rst_vif.cbn);
        uvm_wait_for_nba_region();
        process_meta_inputs();
        if (cfg.run.trvk_fault_arm && sweep_active()) begin
          cms_cmodel_pkg::cms_sweep_dont_care(model, cfg.run.trvk_fault_addr);
          if (!fault_declared) send_alert(AlertExpOptional);
          fault_declared = 1;
        end
      end
      forever begin
        cheriot_mem_sys_core_item it;
        core_fifo.get(it);
        // Let every monitor publish this clock edge first: a meta SRAM response can come in the
        // same cycle as the core response it belongs to.
        uvm_wait_for_nba_region();
        predict_core(it);
      end
      forever begin
        tl_seq_item it;
        revbm_fifo.get(it);
        uvm_wait_for_nba_region();
        predict_bitmap(it, WindowPort);
      end
      forever begin
        tl_seq_item it;
        corerevbm_fifo.get(it);
        uvm_wait_for_nba_region();
        predict_bitmap(it, CorePort);
      end
      forever begin
        @(cfg.clk_rst_vif.cbn);
        while (pin_wait_q.size()) begin
          bit [top_pkg::TL_AIW-1:0] source = pin_wait_q.pop_front();
          read_pin[source] = cfg.intr_vif.pins[0];
        end
      end
      forever begin
        tl_seq_item it;
        regs_fifo.get(it);
        // As above: the engine's last response may be published in the same clock edge.
        uvm_wait_for_nba_region();
        predict_csr(it);
      end
    join
  endtask

  // ---- Queries of the scoreboard ----

  function bit sweep_active();
    return cms_cmodel_pkg::cms_sweep_active(model) != 0;
  endfunction

  function int unsigned meta_bytes();
    return cms_cmodel_pkg::cms_meta_top(model);
  endfunction

  // A meta SRAM word as the model expects it, and the bits it is sure of.
  function void meta_word(bit [31:0] off, output bit [31:0] value, output bit [31:0] care);
    cms_cmodel_pkg::cms_meta_word(model, off, value, care);
  endfunction

  // ---- Inputs observed by the monitors ----

  function void write_mode(prim_mubi_pkg::mubi4_t m);
    mode = m;
  endfunction

  function void write_backdoor(cheriot_mem_sys_backdoor_item it);
    cms_cmodel_pkg::cms_backdoor_data(model, it.addr, it.data);
  endfunction

  // A request presented on the core data port, before it is taken. The tag and data paths may
  // act on a request before it is accepted, so it is tracked from its first presentation. In CapW1
  // any request is out of the capability sequence "as soon as it is presented"; in CapTagWr a W0 or
  // W1 is (theory_of_operation.md "WTRC", "Out of sequence"). Either raises fatal_fault ("Error
  // Handling"). Ibex presents neither.
  function void write_core_present(cheriot_mem_sys_core_item it);
    pending_core_t p;
    n_core_present++;
    p.req = it;
    core_pending[n_core_present] = p;
    core_ids[it.source].push_back(n_core_present);
    if (wtrc == WtrcW1 || (wtrc == WtrcTagWr && nvm_cap_store(it))) begin
      `uvm_info(`gfn, $sformatf("%s 0x%08x presented while a capability store's W1 is %s: %s",
                                it.opcode.name(), it.addr,
                                wtrc == WtrcW1 ? "taken (CapW1)" : "writing its tag (CapTagWr)",
                                "out of sequence"), UVM_MEDIUM)
      cms_cmodel_pkg::cms_raise_fatal(model);
      send_alerts();
    end
  endfunction

  function void write_core_req(cheriot_mem_sys_core_item it);
    n_core_taken++;
    core_taken_q.push_back(it);
    if (nvm_cap_store(it) && it.addr[2]) begin
      wtrc      = WtrcW1;
      w1_number = n_core_taken;
    end
  endfunction

  function void write_core_rsp(cheriot_mem_sys_core_item it);
    if (nvm_cap_store(it) && it.addr[2]) wtrc = WtrcOpen;  // W1's answer closes the capability
  endfunction

  // A capability store to the NVM: a write in strict CHERIoT mode to the NVM with the tag set.
  protected function bit nvm_cap_store(cheriot_mem_sys_core_item it);
    return it.opcode != tlul_pkg::Get && it.ena == prim_mubi_pkg::MuBi4True && in_nvm(it.addr) &&
           it.tag;
  endfunction

  function void write_cored_h_rsp(tl_seq_item it);
    host_rsp_q.push_back(it);
    n_host_answers++;
    if (wtrc == WtrcW1 && n_host_answers >= w1_number) wtrc = WtrcTagWr;  // W1's NVM read answered
  endfunction

  // A response to the revocation engine: an error response leaves the capability alone and fails
  // the sweep; an integrity fault does too, and raises fatal_fault.
  function void write_tbre_h_rsp(tl_seq_item it);
    // A sweep read is a full-word Get of a word of the sweep (the engine never writes memory:
    // theory_of_operation.md "Revocation Engine"); anything else counts as stray.
    if (sweep_active()) begin
      if (it.a_opcode == tlul_pkg::Get && it.a_size == 2 && it.a_mask == 4'hf &&
          cms_cmodel_pkg::cms_sweep_reads_word(model, it.a_addr) != 0) begin
        sweep_words_read[it.a_addr]++;
      end else begin
        sweep_stray_reads++;
      end
    end
    if (!it.d_error && tl_d_intg_ok(it)) return;
    if (it.d_error) cov_read_denied = 1;
    if (!tl_d_intg_ok(it)) cov_other_fault = 1;
    cms_cmodel_pkg::cms_sweep_read_error(model, it.a_addr);
    if (!it.d_error) cms_cmodel_pkg::cms_raise_fatal(model);
    send_alerts();
  endfunction

  // A bitmap-window request the subsystem forwards to the meta SRAM (only these can meet a fault).
  protected function bit bitmap_request_legal(tl_seq_item it);
    return mode == prim_mubi_pkg::MuBi4True && it.a_addr >= MetaBase &&
           it.a_addr < MetaNvmTagBase && it.a_addr[1:0] == 0 && it.a_size == 2 &&
           it.a_mask == 4'hf && it.a_opcode inside {tlul_pkg::Get, tlul_pkg::PutFullData};
  endfunction

  function void write_window_req(tl_seq_item it);
    add_window_request(WindowPort, it);
  endfunction

  function void write_core_window_req(tl_seq_item it);
    add_window_request(CorePort, it);
  endfunction

  protected function void add_window_request(bitmap_port_e port, tl_seq_item it);
    pending_window_t p;
    if (!bitmap_request_legal(it)) return;
    p.req = it;
    window_pending[{port, it.a_source}] = p;
  endfunction

  // A meta SRAM response (stimulus: the bench's memory answers the subsystem). Attributed at the
  // next clock edge, once every request monitor has published this one.
  function void write_meta_rsp(tl_seq_item it);
    meta_inputs.push_back(it);
  endfunction

  protected function void process_meta_inputs();
    while (meta_inputs.size() > 0) attribute_meta_fault(meta_inputs.pop_front());
  endfunction

  // A faulty meta SRAM response is attributed to every request that may have read that word: the
  // running sweep, core accesses looking up a tag there, bitmap-window accesses to it.
  protected function void attribute_meta_fault(tl_seq_item it);
    bit [31:0]   word = word_of(it.a_addr);
    bit [31:0]   off  = word - MetaBase;
    bit          sweep_candidate;
    int unsigned core_matches[$];
    bit [top_pkg::TL_AIW:0] window_matches[$];
    bit          ambiguous;
    if (!it.d_error && tl_d_intg_ok(it)) return;

    sweep_candidate = cms_cmodel_pkg::cms_sweep_may_access_meta(model, off) != 0;
    foreach (core_pending[n]) begin
      bit [31:0] tag_word;
      if (looks_up_tag(core_pending[n].req, tag_word) && tag_word == word) begin
        core_matches.push_back(n);
      end
    end
    foreach (window_pending[k]) begin
      if (word_of(window_pending[k].req.a_addr) == word) window_matches.push_back(k);
    end
    ambiguous = int'(sweep_candidate) + core_matches.size() + window_matches.size() > 1;
    if (ambiguous) begin
      `uvm_info(`gfn, $sformatf("meta SRAM fault at 0x%08x has %0d possible requesters", word,
                                int'(sweep_candidate) + core_matches.size() +
                                window_matches.size()), UVM_LOW)
    end

    foreach (core_matches[i]) begin
      core_pending[core_matches[i]].meta_err  |= it.d_error;
      core_pending[core_matches[i]].meta_intg |= !tl_d_intg_ok(it);
      core_pending[core_matches[i]].ambiguous |= ambiguous;
    end
    foreach (window_matches[i]) begin
      window_pending[window_matches[i]].fault     = it;
      window_pending[window_matches[i]].ambiguous |= ambiguous;
    end
    if (sweep_candidate) begin
      cov_other_fault = 1;
      cms_cmodel_pkg::cms_sweep_meta_fault(model, off, int'(ambiguous));
    end
    // A fault on a tag lookup or a sweep's read must alert; the documents set no alert for a
    // bitmap-window access.
    if (window_matches.size() == 0 && (sweep_candidate || core_matches.size() > 0)) begin
      cms_cmodel_pkg::cms_raise_fatal(model);
    end else begin
      send_alert(AlertExpOptional);
    end
    send_alerts();
  endfunction

  // ---- The C model's view of a core access (cms_cmodel_pkg::cms_core_req_t) ----

  // A capability store to the NVM takes the integrity of the NVM's answer as well (the WTRC checks
  // it: theory_of_operation.md "Error Handling").
  protected function cms_cmodel_pkg::cms_core_req_t model_req(cheriot_mem_sys_core_item it,
                                                              tl_seq_item host_rsp, int meta_err);
    cms_cmodel_pkg::cms_core_req_t r;
    r.op            = int'(it.opcode);
    r.addr          = it.addr;
    r.size          = int'(it.size);
    r.mask          = int'(it.mask);
    r.data          = it.data;
    r.tag           = int'(it.tag);
    r.ena           = int'(it.ena);
    r.host_err      = int'(host_rsp.d_error);
    r.meta_err      = meta_err;
    r.bad_integrity = int'(it.bad_cmd_intg || it.bad_data_intg ||
                           (nvm_cap_store(it) && !tl_d_intg_ok(host_rsp)));
    return r;
  endfunction

  // ---- Predictions ----

  protected task predict_core(cheriot_mem_sys_core_item it);
    cheriot_mem_sys_rsp_exp exp = cheriot_mem_sys_rsp_exp::type_id::create("exp");
    tl_seq_item      host_rsp;
    pending_core_t   p;
    cms_cmodel_pkg::cms_core_req_t r;
    int unsigned     id;
    int              err, rtag_set;

    if (!core_ids.exists(it.source) || core_ids[it.source].size() == 0)
      `uvm_fatal(`gfn, "completed core request was not observed on the external port")
    id = core_ids[it.source].pop_front();
    if (core_ids[it.source].size() == 0) core_ids.delete(it.source);
    wait (host_rsp_q.size() > 0);
    process_meta_inputs();
    host_rsp = host_rsp_q.pop_front();
    void'(core_taken_q.pop_front());
    if (core_pending.exists(id)) begin
      p = core_pending[id];
      core_pending.delete(id);
    end

    // The tag filter passes the crossbar's response on; a meta error sets d_error and adjusts the
    // response integrity by the linear difference (theory_of_operation.md "Tag Filter"), so the
    // integrity syndromes are kept. A capability store to the NVM is answered by the WTRC itself.
    if (!nvm_cap_store(it)) begin
      d_intg_syndromes(tlul_pkg::tl_d_op_e'(host_rsp.d_opcode), host_rsp.d_size, host_rsp.d_error,
                       host_rsp.d_data, host_rsp.d_user, exp.rsp_intg_syndrome,
                       exp.data_intg_syndrome);
    end

    predict_forward(it, host_rsp, exp);

    // A fault that may be another request's: predict the access without it, then allow the error
    // and either tag.
    r = model_req(it, host_rsp, p.ambiguous ? 0 : int'(p.meta_err));
    cms_cmodel_pkg::predict_core_req(model, r, err, exp.rdata, exp.rdata_care, rtag_set);
    exp.err      = err[0];
    exp.rtag_set = rtag_set[1:0];
    if (p.ambiguous) begin
      if (!err) exp.err_care = 1'b0;
      if (!it.is_write()) exp.rtag_set = 2'b11;
    end
    exp.what = $sformatf("core %s 0x%08x size %0d mask %h data %08x tag %0d mode %h",
                         it.opcode.name(), it.addr, it.size, it.mask, it.data, it.tag, it.ena);
    if (!p.ambiguous && cms_cmodel_pkg::core_req_tag_relation_bad(model, r, it.err, it.rtag)) begin
      exp.relation_error = cms_cmodel_pkg::cms_last_messages();
    end
    if (cfg.en_cov) cover_core(it);
    core_exp_port.write(exp);

    r.meta_err = p.ambiguous ? 2 : int'(p.meta_err);
    cms_cmodel_pkg::update_core_req(model, r);
    // The documents do not say whether a tag word read back with a broken integrity (no d_error)
    // is still written back by the RMW filter. Until they do, the model leaves that tag open, so
    // the end-of-test comparison allows either value. d_error aborts the write-back as documented.
    if (p.meta_intg && !p.meta_err && it.is_write()) cms_cmodel_pkg::cms_open_tag(model, it.addr);
    send_alerts();
  endtask

  // The request forwarded to the crossbar for a core access: the core's request unchanged, except
  // that a capability store to the NVM becomes a Get of the same word with recomputed command
  // integrity (theory_of_operation.md "WTRC").
  protected function void predict_forward(cheriot_mem_sys_core_item it, tl_seq_item fwd,
                                          cheriot_mem_sys_rsp_exp exp);
    bit cap_store = nvm_cap_store(it);
    exp.fwd              = fwd;
    exp.fwd_opcode       = cap_store ? tlul_pkg::Get : it.opcode;
    exp.fwd_addr         = it.addr;
    exp.fwd_size         = it.size;
    exp.fwd_mask         = it.mask;
    exp.fwd_source       = it.source;
    exp.fwd_instr_type   = it.instr_type;
    exp.fwd_data         = it.data;
    exp.fwd_data_care    = exp.fwd_opcode == tlul_pkg::Get ? '0 : lanes_bits(it.mask);
    exp.fwd_cmd_intg_ok  = cap_store || !it.bad_cmd_intg;
    exp.fwd_data_intg_ok = !it.bad_data_intg;
  endfunction

  // Host answers paired with no core access (none may be left at the end of the test).
  function int unsigned unpaired_host_answers();
    return host_rsp_q.size();
  endfunction

  // Core accesses taken since the reset that were never answered.
  function int unsigned unanswered_core_accesses();
    return core_taken_q.size();
  endfunction

  protected function void predict_bitmap(tl_seq_item it, bitmap_port_e port);
    cheriot_mem_sys_rsp_exp exp = cheriot_mem_sys_rsp_exp::type_id::create("exp");
    bit [top_pkg::TL_AIW:0] key = {port, it.a_source};
    bit [31:0]       off = it.a_addr - MetaBase;
    pending_window_t p;
    int              err;
    process_meta_inputs();
    if (window_pending.exists(key)) begin
      p = window_pending[key];
      window_pending.delete(key);
    end
    cms_cmodel_pkg::cms_predict_bitmap(model, int'(it.a_opcode), off, int'(it.a_size),
                                       int'(it.a_mask), int'(mode), err, exp.rdata,
                                       exp.rdata_care);
    exp.err  = err[0];
    exp.what = $sformatf("%s %s 0x%08x", port == CorePort ? "corerevbm" : "revbm",
                         tlul_pkg::tl_a_op_e'(it.a_opcode), it.a_addr);
    // The bitmap window passes the meta SRAM's response on ("Memory map", "Error Handling"): an
    // injected fault keeps its error and integrity syndromes, and data without d_error must still
    // match the model's memory.
    if (p.fault != null) begin
      if (p.ambiguous) begin
        if (p.fault.d_error && !exp.err) exp.err_care = 1'b0;
        exp.intg_optional = 1'b1;
      end else begin
        exp.err |= p.fault.d_error;
      end
      d_intg_syndromes(tlul_pkg::tl_d_op_e'(p.fault.d_opcode), p.fault.d_size, p.fault.d_error,
                       p.fault.d_data, p.fault.d_user, exp.rsp_intg_syndrome,
                       exp.data_intg_syndrome);
    end
    if (cfg.en_cov) cover_bitmap(it, port);
    if (port == CorePort) corerevbm_exp_port.write(exp);
    else                  revbm_exp_port.write(exp);
    // A refused write did not reach memory. An integrity fault on an otherwise successful
    // acknowledgement does not undo the write (unlike a device error).
    if (p.fault != null && p.ambiguous && !exp.err_care && it.is_write()) begin
      cms_cmodel_pkg::cms_open_bitmap_write(model, off, it.a_data);
    end else if (!exp.err) begin
      cms_cmodel_pkg::cms_update_bitmap(model, int'(it.a_opcode), off, int'(it.a_size),
                                        int'(it.a_mask), it.a_data, int'(mode));
    end
  endfunction

  // A write to TBRE_START starts the engine when it is accepted (theory_of_operation.md
  // "Revocation Engine"). Its bus response may come after the sweep's first memory fault, so the
  // start is applied at the request, here, when its command integrity is good; START is bit 0, so
  // only a write that enables byte 0 starts. predict_csr then only checks its response.
  function void write_csr_req(tl_seq_item it);
    if (!it.is_write()) pin_wait_q.push_back(it.a_source);
    if (it.is_write() && (it.a_addr & ~32'h3) == cfg.ral.tbre_start.get_address() &&
        tl_a_intg_ok(it)) begin
      bit was_active = sweep_active();
      cms_cmodel_pkg::cms_set_mode(model, int'(mode));
      if (cfg.en_cov) cover_start(it.a_mask[0] && it.a_data[0]);
      cms_cmodel_pkg::cms_update_csr_write(model, int'(cfg.ral.tbre_start.get_offset()),
                                           it.a_mask[0] ? (it.a_data & 32'h1) : 0);
      if (!was_active && sweep_active()) begin
        sweep_words_read.delete();
        sweep_stray_reads = 0;
      end
      early_start[it.a_source] = 1'b1;
    end
  endfunction

  // A register access. A refused one (unmapped or bad command integrity) is not a register
  // access; a command integrity fault raises fatal_fault.
  protected function void predict_csr(tl_seq_item it);
    cheriot_mem_sys_rsp_exp exp;
    bit [31:0] off = {it.a_addr[5:2], 2'b00};
    if (!tl_a_intg_ok(it)) begin
      cms_cmodel_pkg::cms_raise_fatal(model);
      send_alerts();
    end
    if (it.is_write() && (it.a_addr & ~32'h3) == cfg.ral.tbre_start.get_address() &&
        early_start.exists(it.a_source)) begin
      early_start.delete(it.a_source);
      if (it.d_error) `uvm_error(`gfn, "valid TBRE_START write was refused")
      return;
    end
    if (it.d_error) return;
    cms_cmodel_pkg::cms_set_mode(model, int'(mode));
    if (it.is_write()) begin
      cms_cmodel_pkg::cms_update_csr_write(model, off, it.a_data);
      send_alerts();
      return;
    end
    process_meta_inputs();
    exp = cheriot_mem_sys_rsp_exp::type_id::create("exp");
    // The model has no clock: it learns that a sweep has ended from a register read showing the
    // engine idle, as software does. That read is only right once the engine has read both words
    // of every capability of the sweep, each once, and had the reads answered.
    if (sweep_active() && read_shows_idle(off, it.d_data)) begin
      exp.relation_error = check_sweep_reads();
      if (cfg.en_cov) cover_sweep_end();
    end
    begin
      bit was_active = sweep_active();
      cms_cmodel_pkg::cms_sync_sweep_end(model, off, it.d_data);
      if (was_active && !sweep_active()) completed_sweeps++;
    end
    cms_cmodel_pkg::cms_predict_csr_read(model, off, exp.rdata, exp.rdata_care);
    if (!cms_cmodel_pkg::cms_csr_read_allowed(model, off, it.d_data)) begin
      if (exp.relation_error != "") exp.relation_error = {exp.relation_error, "; "};
      exp.relation_error = {exp.relation_error,
                            "register value outside the model's allowed outcomes"};
    end
    // The accepted read's own effect, after its check: it cancels a staged shadowed write.
    cms_cmodel_pkg::cms_update_csr_read(model, off, it.d_data);
    check_read_pin(it.a_source, off, exp);
    exp.what = $sformatf("register read 0x%02x", off);
    csr_exp_port.write(exp);
  endfunction

  // The interrupt pin sampled for a register read: known, and allowed by a history, which it
  // then narrows like a read of INTR_STATE.
  protected function void check_read_pin(bit [top_pkg::TL_AIW-1:0] source,
                                         int unsigned off,
                                         cheriot_mem_sys_rsp_exp exp);
    string err;
    logic  pin = read_pin.exists(source) ? read_pin[source] : 1'bx;
    read_pin.delete(source);
    if ($isunknown(pin)) err = "intr_tbre_done_o unknown at the read";
    else if (!cms_cmodel_pkg::cms_observe_intr_pin(model, off, int'(pin))) begin
      err = $sformatf("intr_tbre_done_o %0d at the read outside the model's histories", pin);
    end
    if (err == "") return;
    if (exp.relation_error != "") exp.relation_error = {exp.relation_error, "; "};
    exp.relation_error = {exp.relation_error, err};
  endfunction

  // The engine's reads at the end of a sweep: empty if right, else what is wrong.
  protected function string check_sweep_reads();
    int unsigned words = cms_cmodel_pkg::cms_sweep_reads(model);
    int unsigned once, repeated;
    foreach (sweep_words_read[w]) begin
      if (sweep_words_read[w] == 1) once++;
      else                          repeated++;
    end
    if (once == words && repeated == 0 && sweep_stray_reads == 0) return "";
    return $sformatf({"the engine shows idle having read %0d of the sweep's %0d words once, ",
                      "%0d more than once, and made %0d other requests (other words, or not ",
                      "full-word reads)"}, once, words, repeated, sweep_stray_reads);
  endfunction

  // A register read that shows the engine idle: TBRE_STATUS.busy or TBRE_EPOCH bit 0 clear, or
  // TBRE_REGWEN set.
  protected function bit read_shows_idle(bit [31:0] off, bit [31:0] data);
    if (off == cfg.ral.tbre_status.get_offset() || off == cfg.ral.tbre_epoch.get_offset()) begin
      return !data[0];
    end
    return off == cfg.ral.tbre_regwen.get_offset() && data[0];
  endfunction

  `include "cheriot_mem_sys_ref_cov.svh"

  // ---- Helpers ----

  // Whether a core access looks up a tag, and the meta SRAM word of that tag.
  protected function bit looks_up_tag(cheriot_mem_sys_core_item it, output bit [31:0] word);
    word = tag_word_addr(it.addr);
    if (it.ena != prim_mubi_pkg::MuBi4True ||
        !((it.addr >= MainSramBase && it.addr < MainSramTop) || in_nvm(it.addr))) return 1'b0;
    if (it.opcode == tlul_pkg::Get) return it.tag && it.addr[2:0] == 0;
    // A capability store to the NVM checks W0 without a lookup; only a verified W1 writes a tag.
    return !nvm_cap_store(it) || it.addr[2];
  endfunction

  protected function bit [31:0] word_of(bit [31:0] addr);
    return {addr[31:2], 2'b00};
  endfunction

  // The alerts the model expects that have not been sent yet.
  protected function void send_alerts();
    bit fatal = cms_cmodel_pkg::cms_fatal_expected(model) != 0;
    int tests = cms_cmodel_pkg::cms_alert_tests(model);
    if (fatal && !fatal_sent) send_alert(AlertExpFatal);
    fatal_sent = fatal;
    repeat (tests - alert_tests_sent) send_alert(AlertExpTest);
    alert_tests_sent = tests;
  endfunction

  protected function void send_alert(alert_exp_e kind);
    cheriot_mem_sys_alert_exp exp = cheriot_mem_sys_alert_exp::type_id::create("exp");
    exp.kind = kind;
    alert_exp_port.write(exp);
  endfunction

  // A reset may cancel a taken access whose answer was not passed on yet, but each crossbar answer
  // left over must still be the forwarded request of the open access in its place.
  protected function void check_answers_at_reset();
    foreach (host_rsp_q[i]) begin
      tl_seq_item a = host_rsp_q[i];
      if (i >= core_taken_q.size()) begin
        `uvm_error(`gfn, $sformatf("crossbar answer %0d 0x%08x before the reset, no access open",
                                   a.a_source, a.a_addr))
      end else if (a.a_source != core_taken_q[i].source ||
                   word_of(a.a_addr) != word_of(core_taken_q[i].addr)) begin
        `uvm_error(`gfn, $sformatf("crossbar answer %0d 0x%08x before the reset, open %0d 0x%08x",
                                   a.a_source, a.a_addr, core_taken_q[i].source,
                                   core_taken_q[i].addr))
      end
    end
  endfunction

  // A reset of the subsystem: its registers and sweep go back, the memories stay.
  protected task track_reset();
    forever begin
      @(negedge cfg.clk_rst_vif.rst_n);
      check_answers_at_reset();
      core_fifo.flush();
      revbm_fifo.flush();
      corerevbm_fifo.flush();
      regs_fifo.flush();
      host_rsp_q.delete();
      core_pending.delete();
      core_ids.delete();
      n_core_present = 0;
      window_pending.delete();
      meta_inputs.delete();
      early_start.delete();
      pin_wait_q.delete();
      read_pin.delete();
      cms_cmodel_pkg::cms_dut_reset(model);
      fatal_sent     = 1'b0;
      fault_declared = 1'b0;
      wtrc           = WtrcOpen;
      n_core_taken   = 0;
      core_taken_q.delete();
      n_host_answers = 0;
      sweep_words_read.delete();
      sweep_stray_reads = 0;
    end
  endtask

endclass
