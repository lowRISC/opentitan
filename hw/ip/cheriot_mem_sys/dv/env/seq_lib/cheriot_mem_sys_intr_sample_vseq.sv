// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// Only the selected contradiction is caught; all other reports remain visible.
class intr_pin_report_catcher extends uvm_report_catcher;
  bit armed;
  int seen;
  string expected_message;
  function new(string name); super.new(name); endfunction
  virtual function action_e catch();
    if (armed && seen == 0 && get_severity() == UVM_ERROR &&
        get_message() == expected_message) begin
      seen++;
      $display("INTR_PIN_EXPECTED %s", get_message());
      return CAUGHT;
    end
    return THROW;
  endfunction
endclass

// Exercise the real register monitor, predictor and scoreboard while a response
// is stalled across completion. Values come from the programmed sweep and the
// public register/interrupt interfaces (Revocation Engine and Interrupts docs).
class cheriot_mem_sys_intr_sample_vseq extends cheriot_mem_sys_feature_vseq;
  `uvm_object_utils(cheriot_mem_sys_intr_sample_vseq)
  `uvm_object_new

  virtual task body();
    bit [31:0] word0, word1, data;
    bit [31:0] address = MainSramBase + 'h700;
    tl_seq_item response;
    intr_pin_report_catcher catcher = new("intr_pin_catcher");
    bit accepted, completed, crossed;
    int stall_cycles, fault;
    uvm_hdl_data_t bad_pin;
    string ready_path = "tb.tl_if.h2d_int.d_ready";
    string pin_path = "tb.interrupts[0]";
    void'($value$plusargs("intr_pin_fault=%d", fault));
    if (!(fault inside {[0:3]})) `uvm_fatal("INTR_PIN", "fault must be 0 through 3")
    catcher.expected_message = fault <= 1 ?
        "register read 0x00: intr_tbre_done_o 1 at the read outside the model's histories" :
        "register read 0x00: intr_tbre_done_o unknown at the read";
    case (fault)
      2: bad_pin = 'x;
      3: bad_pin = 'z;
      default: bad_pin = 1;
    endcase
    uvm_report_cb::add(null, catcher);
    cheriot_on();
    revbm_set_base(MainSramBase, 1);
    make_kind_cap(MainSramBase, CapMemRw, 0, word0, word1);
    core_store_cap(address, word0, word1, 1);
    wait_quiet();
    csr_wr(.ptr(ral.intr_state), .value(1));
    csr_wr(.ptr(ral.intr_enable), .value(1));
    // Make a public read before the sweep, without response backpressure.
    cfg.m_tl_agent_cfg.d_ready_delay_min = 0;
    cfg.m_tl_agent_cfg.d_ready_delay_max = 0;
    csr_rd(.ptr(ral.intr_state), .value(data));
    `DV_CHECK_EQ_FATAL(data, 0, "initial interrupt must be clear")
    if (cfg.intr_vif.pins[0] !== 1'b0) `uvm_fatal("INTR_PIN", "initial pin not clear")

    // Both memory channels are deliberately slower than the register request.
    // Their production sequences still return every accepted request normally.
    set_rsp_delay(m_tbre_h_seq, 50, 50);
    set_rsp_delay(m_meta_seq, 50, 50);
    tbre_sweep(address, 1, 0);
    // This is protocol backpressure at the bench driver, not a DUT data fault.
    // Force just the ready field; preserve all other request fields and agents.
    @(negedge cfg.clk_rst_vif.clk);
    `DV_CHECK_EQ_FATAL(uvm_hdl_force(ready_path, 0), 1, "drive register response stall")
    cfg.m_tl_agent_cfg.host_can_stall_rsp_when_a_valid_high = 1;
    fork
      begin
        // Observe the same public A handshake as the production register monitor.
        for (int n = 0; n < 100; n++) begin
          @(posedge cfg.clk_rst_vif.clk);
          if (cfg.m_tl_agent_cfg.vif.h2d.a_valid && cfg.m_tl_agent_cfg.vif.d2h.a_ready &&
              cfg.m_tl_agent_cfg.vif.h2d.a_opcode == tlul_pkg::Get &&
              cfg.m_tl_agent_cfg.vif.h2d.a_address == ral.intr_state.get_address()) begin
            accepted = 1;
            break;
          end
        end
        if (!accepted) `uvm_fatal("INTR_PIN", "register read not accepted within 100 clocks")
        #1ps;
        if (cfg.intr_vif.pins[0] !== 1'b0) `uvm_fatal("INTR_PIN", "read missed active sweep")
        $display("INTR_PIN_READ_ACCEPTED source=1 pin=0 fault=%0d", fault);
        if (fault) begin
          catcher.armed = 1;
          `DV_CHECK_EQ_FATAL(uvm_hdl_force(pin_path, bad_pin), 1, "inject one wrong read-time pin")
          #1ps;
          if (cfg.intr_vif.pins[0] !== bad_pin[0])
            `uvm_fatal("INTR_PIN", "selected four-state fault did not reach the public pin")
          $display("INTR_PIN_INJECTED fault=%0d public_pin=%b", fault, cfg.intr_vif.pins[0]);
        end
        // The predictor captures the pin on this negative edge, before D can
        // complete. Release the sole injected fault before real completion.
        @(negedge cfg.clk_rst_vif.clk);
        #1ps;
        if (fault) `DV_CHECK_EQ_FATAL(uvm_hdl_release(pin_path), 1, "release wrong pin")
        for (int n = 0; n < 2000; n++) begin
          @(negedge cfg.clk_rst_vif.clk);
          if (cfg.m_tl_agent_cfg.vif.d2h.d_valid && !cfg.m_tl_agent_cfg.vif.h2d.d_ready) begin
            stall_cycles++;
            if (cfg.m_tl_agent_cfg.vif.d2h.d_data !== 0)
              `uvm_fatal("INTR_PIN", "stalled register response changed its original value")
            if (cfg.intr_vif.pins[0] === 1'b1) begin crossed = 1; break; end
          end
        end
        if (!crossed || stall_cycles < 4)
          `uvm_fatal("INTR_PIN", "response stall did not span a real interrupt completion")
        $display("INTR_PIN_CROSSED stalled=%0d original_data=0 current_pin=1", stall_cycles);
        `DV_CHECK_EQ_FATAL(uvm_hdl_release(ready_path), 1, "release response backpressure")
      end
      begin
        tl_host_access(p_sequencer.tl_sequencer_h, tlul_pkg::Get,
                       ral.intr_state.get_address(), 2, 0, 15, 0, response, 1);
        completed = 1;
      end
    join
    `DV_CHECK_EQ_FATAL(completed, 1)
    `DV_CHECK_EQ_FATAL(response.d_error, 0)
    `DV_CHECK_EQ_FATAL(response.d_data, 0, "response retains its pre-completion value")
    wait_quiet();
    wait_cycles(4);
    `DV_CHECK_EQ_FATAL(catcher.seen, int'(fault != 0), "exact read-time pin control verdict")
    catcher.armed = 0;
    csr_rd(.ptr(ral.intr_state), .value(data));
    `DV_CHECK_EQ_FATAL(data, 1, "subsequent public read sees the completed sweep")
    csr_wr(.ptr(ral.intr_state), .value(1));
    wait_intr_pin(0, 4, "cleanup W1C");
    restore_rsp_delay(m_tbre_h_seq);
    restore_rsp_delay(m_meta_seq);
    tbre_wait_idle();
    wait_quiet();
    uvm_report_cb::delete(null, catcher);
    $display("INTR_PIN_PASS fault=%0d expected=%0d cleanup=1", fault, catcher.seen);
  endtask
endclass

// Exercise accepted-read ownership through a queued CSR write and through reset.
// tlul_adapter_reg accepts one request at a time: a queued clear or mask remains
// presented until the old response drains. Check that ordering on the public bus.
class cheriot_mem_sys_intr_order_vseq extends cheriot_mem_sys_feature_vseq;
  `uvm_object_utils(cheriot_mem_sys_intr_order_vseq)
  `uvm_object_new

  string ready_path = "tb.tl_if.h2d_int.d_ready";
  string pin_path = "tb.interrupts[0]";

  protected task hold_response();
    @(negedge cfg.clk_rst_vif.clk);
    `DV_CHECK_EQ_FATAL(uvm_hdl_force(ready_path, 0), 1)
  endtask

  protected task release_response();
    `DV_CHECK_EQ_FATAL(uvm_hdl_release(ready_path), 1)
  endtask

  protected task accept_read(int unsigned source);
    bit accepted;
    for (int n = 0; n < 100; n++) begin
      @(posedge cfg.clk_rst_vif.clk);
      if (cfg.m_tl_agent_cfg.vif.h2d.a_valid && cfg.m_tl_agent_cfg.vif.d2h.a_ready &&
          cfg.m_tl_agent_cfg.vif.h2d.a_opcode == tlul_pkg::Get &&
          cfg.m_tl_agent_cfg.vif.h2d.a_source == source &&
          cfg.m_tl_agent_cfg.vif.h2d.a_address == ral.intr_state.get_address()) begin
        accepted = 1;
        break;
      end
    end
    `DV_CHECK_EQ_FATAL(accepted, 1, "bounded public INTR_STATE acceptance")
    #1ps;
  endtask

  protected task set_event();
    csr_wr(.ptr(ral.intr_state), .value(1));
    csr_wr(.ptr(ral.intr_enable), .value(1));
    csr_wr(.ptr(ral.intr_test), .value(1));
    wait_intr_pin(1, 4, "known public event");
  endtask

  protected task queued_write(bit mask_write);
    tl_seq_item read_rsp, write_rsp;
    bit read_accepted, original_answered, write_accepted;
    int unsigned queued_cycles;
    bit [31:0] data;
    bit [31:0] write_addr = mask_write ? ral.intr_enable.get_address() :
                                                       ral.intr_state.get_address();
    set_event();
    hold_response();
    fork
      tl_host_access(p_sequencer.tl_sequencer_h, tlul_pkg::Get,
                     ral.intr_state.get_address(), 2, 0, 15, 0, read_rsp, 1);
      begin
        wait (read_accepted);
        tl_host_access(p_sequencer.tl_sequencer_h, tlul_pkg::PutFullData,
                       write_addr, 2, mask_write ? 0 : 1, 15, 0, write_rsp, 2);
      end
      begin
        accept_read(1);
        read_accepted = 1;
        if (cfg.intr_vif.pins[0] !== 1'b1)
          `uvm_fatal("INTR_ORDER", "known event absent at original read")
        for (int n = 0; n < 100; n++) begin
          @(negedge cfg.clk_rst_vif.clk);
          if (cfg.m_tl_agent_cfg.vif.h2d.a_valid &&
              cfg.m_tl_agent_cfg.vif.h2d.a_source == 2) begin
            if (cfg.m_tl_agent_cfg.vif.h2d.a_address != write_addr ||
                cfg.m_tl_agent_cfg.vif.h2d.a_data != (mask_write ? 0 : 1) ||
                cfg.m_tl_agent_cfg.vif.d2h.a_ready !== 1'b0 ||
                cfg.m_tl_agent_cfg.vif.d2h.d_valid !== 1'b1 ||
                cfg.m_tl_agent_cfg.vif.d2h.d_data !== 32'h1 ||
                cfg.intr_vif.pins[0] !== 1'b1)
              `uvm_fatal("INTR_ORDER", "queued write or original response violated ordering")
            queued_cycles++;
            if (queued_cycles == 4) break;
          end
        end
        `DV_CHECK_EQ_FATAL(queued_cycles, 4, "write presented during original response stall")
        release_response();
        for (int n = 0; n < 100; n++) begin
          @(posedge cfg.clk_rst_vif.clk);
          if (cfg.m_tl_agent_cfg.vif.d2h.d_valid &&
              cfg.m_tl_agent_cfg.vif.h2d.d_ready &&
              cfg.m_tl_agent_cfg.vif.d2h.d_source == 1) original_answered = 1;
          if (cfg.m_tl_agent_cfg.vif.h2d.a_valid &&
              cfg.m_tl_agent_cfg.vif.d2h.a_ready &&
              cfg.m_tl_agent_cfg.vif.h2d.a_source == 2) begin
            `DV_CHECK_EQ_FATAL(original_answered, 1, "original read drains before queued write")
            write_accepted = 1;
            break;
          end
        end
        `DV_CHECK_EQ_FATAL(write_accepted, 1, "bounded queued write acceptance")
      end
    join
    `DV_CHECK_EQ_FATAL(read_rsp.rsp_completed, 1)
    `DV_CHECK_EQ_FATAL(read_rsp.d_error, 0)
    `DV_CHECK_EQ_FATAL(read_rsp.d_data, 1, "original response retains known event")
    `DV_CHECK_EQ_FATAL(write_rsp.rsp_completed, 1)
    `DV_CHECK_EQ_FATAL(write_rsp.d_error, 0)
    wait_quiet();
    wait_intr_pin(0, 4, "queued mask or clear");
    csr_rd(.ptr(ral.intr_state), .value(data));
    `DV_CHECK_EQ_FATAL(data, mask_write ? 1 : 0, "public state after queued write")
    csr_wr(.ptr(ral.intr_enable), .value(1));
    if (mask_write) wait_intr_pin(1, 4, "unmask preserves sticky event");
    csr_wr(.ptr(ral.intr_state), .value(1));
    wait_intr_pin(0, 4, "queued-case cleanup");
    $display("INTR_ORDER_QUEUED kind=%s stalled=4 original=1 state=%0d cleanup=1",
             mask_write ? "mask" : "clear", mask_write ? 1 : 0);
  endtask

  protected task reset_reuse(bit fault);
    tl_seq_item old_rsp, new_rsp;
    bit reset_seen, new_accepted;
    int unsigned stalled;
    intr_pin_report_catcher catcher = new("intr_epoch_catcher");
    set_event();
    hold_response();
    fork
      tl_host_access(p_sequencer.tl_sequencer_h, tlul_pkg::Get,
                     ral.intr_state.get_address(), 2, 0, 15, 0, old_rsp, 1);
      begin
        accept_read(1);
        for (int n = 0; n < 100; n++) begin
          @(negedge cfg.clk_rst_vif.clk);
          if (cfg.m_tl_agent_cfg.vif.d2h.d_valid) begin
            if (cfg.m_tl_agent_cfg.vif.h2d.d_ready !== 1'b0 ||
                cfg.m_tl_agent_cfg.vif.d2h.d_data !== 32'h1 ||
                cfg.intr_vif.pins[0] !== 1'b1)
              `uvm_fatal("INTR_ORDER", "old epoch response not held at known one")
            stalled++;
            if (stalled == 4) break;
          end
        end
        `DV_CHECK_EQ_FATAL(stalled, 4)
        fork
          begin
            @(negedge cfg.clk_rst_vif.rst_n);
            reset_seen = 1;
            #1ps;
            release_response();
          end
          do_reset(0);
        join
      end
    join
    `DV_CHECK_EQ_FATAL(reset_seen, 1)
    `DV_CHECK_EQ_FATAL(old_rsp.rsp_completed, 0, "reset cancels old accepted read")
    wait_quiet();
    wait_intr_pin(0, 4, "reset clears public event and mask");
    catcher.expected_message =
        "register read 0x00: intr_tbre_done_o 1 at the read outside the model's histories";
    uvm_report_cb::add(null, catcher);
    fork
      tl_host_access(p_sequencer.tl_sequencer_h, tlul_pkg::Get,
                     ral.intr_state.get_address(), 2, 0, 15, 0, new_rsp, 1);
      begin
        accept_read(1);
        new_accepted = 1;
        if (cfg.intr_vif.pins[0] !== 1'b0)
          `uvm_fatal("INTR_ORDER", "new epoch pin did not reset")
        if (fault) begin
          catcher.armed = 1;
          `DV_CHECK_EQ_FATAL(uvm_hdl_force(pin_path, 1), 1)
          #1ps;
          if (cfg.intr_vif.pins[0] !== 1'b1)
            `uvm_fatal("INTR_ORDER", "control did not reach new epoch public pin")
        end
        @(negedge cfg.clk_rst_vif.clk);
        #1ps;
        if (fault) `DV_CHECK_EQ_FATAL(uvm_hdl_release(pin_path), 1)
      end
    join
    wait_quiet();
    wait_cycles(4);
    `DV_CHECK_EQ_FATAL(new_accepted, 1)
    `DV_CHECK_EQ_FATAL(new_rsp.rsp_completed, 1)
    `DV_CHECK_EQ_FATAL(new_rsp.d_error, 0)
    `DV_CHECK_EQ_FATAL(new_rsp.d_data, 0, "same source observes reset state")
    `DV_CHECK_EQ_FATAL(catcher.seen, int'(fault), "exact new-epoch contradiction")
    catcher.armed = 0;
    uvm_report_cb::delete(null, catcher);
    $display("INTR_ORDER_EPOCH old_source=1 old_data=1 cancelled=1 new_source=1 new_data=0 fault=%0d expected=%0d cleanup=1",
             fault, catcher.seen);
  endtask

  virtual task body();
    int fault;
    int old_outstanding = cfg.m_tl_agent_cfg.max_outstanding_req;
    bit old_can_stall = cfg.m_tl_agent_cfg.host_can_stall_rsp_when_a_valid_high;
    void'($value$plusargs("intr_order_fault=%d", fault));
    if (!(fault inside {0, 1})) `uvm_fatal("INTR_ORDER", "fault must be 0 or 1")
    cfg.m_tl_agent_cfg.max_outstanding_req = 2;
    cfg.m_tl_agent_cfg.host_can_stall_rsp_when_a_valid_high = 1;
    cfg.m_tl_agent_cfg.d_ready_delay_min = 0;
    cfg.m_tl_agent_cfg.d_ready_delay_max = 0;
    cheriot_on();
    queued_write(0);
    queued_write(1);
    reset_reuse(fault);
    cfg.m_tl_agent_cfg.max_outstanding_req = old_outstanding;
    cfg.m_tl_agent_cfg.host_can_stall_rsp_when_a_valid_high = old_can_stall;
    wait_quiet();
    $display("INTR_ORDER_PASS fault=%0d cleanup=1", fault);
  endtask
endclass

// Place a W1C on the completion edge of a real one-capability sweep, then
// check the adjacent edge as well. All observations are of the public ports.
class cheriot_mem_sys_intr_collision_vseq extends cheriot_mem_sys_intr_order_vseq;
  `uvm_object_utils(cheriot_mem_sys_intr_collision_vseq)
  `uvm_object_new

  protected task clear_on_completion(bit late);
    bit [31:0] addr = MainSramBase + 'h700;
    bit [31:0] w0, w1, data, initial_epoch;
    bit accepted, found;
    tl_seq_item read_rsp, write_rsp;
    make_kind_cap(MainSramBase, CapMemRw, 0, w0, w1);
    core_store_cap(addr, w0, w1, 1);
    wait_quiet();
    csr_wr(.ptr(ral.intr_state), .value(1));
    csr_wr(.ptr(ral.intr_enable), .value(1));
    csr_rd(.ptr(ral.intr_state), .value(data));
    `DV_CHECK_EQ_FATAL(data, 0)
    csr_rd(.ptr(ral.tbre_epoch), .value(initial_epoch));
    `DV_CHECK_EQ_FATAL(initial_epoch[0], 0)
    tbre_sweep(addr, 1, 0);
    hold_response();
    fork
      tl_host_access(p_sequencer.tl_sequencer_h, tlul_pkg::Get,
                     ral.intr_state.get_address(), 2, 0, 15, 0, read_rsp, 1);
      begin
        wait (accepted);
        tl_host_access(p_sequencer.tl_sequencer_h, tlul_pkg::PutFullData,
                       ral.intr_state.get_address(), 2, 1, 15, 0, write_rsp, 2);
      end
      begin
        accept_read(1);
        accepted = 1;
        // Only the revoked tag generates a meta write. Its successful
        // AccessAck drains the final inflight word through the bypass path.
        // At D+1 active falls relative to its delayed copy and INTR_STATE
        // samples the event. The wired interrupt has one further flop.
        for (int n = 0; n < 2000; n++) begin
          @(negedge cfg.clk_rst_vif.clk);
          if (cfg.intr_vif.pins[0] !== 1'b0)
            `uvm_fatal("INTR_EDGE", "interrupt before the tag write completed")
          if (cfg.m_meta_agent_cfg.vif.d2h.d_valid &&
              cfg.m_meta_agent_cfg.vif.h2d.d_ready &&
              cfg.m_meta_agent_cfg.vif.d2h.d_opcode == tlul_pkg::AccessAck) begin
            found = 1;
            break;
          end
        end
        `DV_CHECK_EQ_FATAL(found, 1, "no meta write acknowledgement")
        `DV_CHECK_EQ_FATAL(cfg.m_meta_agent_cfg.vif.d2h.d_error, 0)
        if (late) @(negedge cfg.clk_rst_vif.clk);
        // At D (or D+1) drain the held read. The register adapter permits
        // the queued clear to handshake on the very next rising edge.
        `DV_CHECK_EQ_FATAL(uvm_hdl_force(ready_path, 1), 1)
        @(posedge cfg.clk_rst_vif.clk);
        `DV_CHECK_EQ_FATAL(cfg.m_tl_agent_cfg.vif.d2h.d_valid, 1)
        `DV_CHECK_EQ_FATAL(cfg.m_tl_agent_cfg.vif.d2h.d_source, 1)
        `DV_CHECK_EQ_FATAL(cfg.m_tl_agent_cfg.vif.h2d.d_ready, 1)
        `DV_CHECK_EQ_FATAL(cfg.m_tl_agent_cfg.vif.h2d.a_valid, 1)
        `DV_CHECK_EQ_FATAL(cfg.m_tl_agent_cfg.vif.d2h.a_ready, 0)
        @(negedge cfg.clk_rst_vif.clk);
        release_response();
        @(posedge cfg.clk_rst_vif.clk);
        `DV_CHECK_EQ_FATAL(cfg.m_tl_agent_cfg.vif.h2d.a_valid, 1)
        `DV_CHECK_EQ_FATAL(cfg.m_tl_agent_cfg.vif.d2h.a_ready, 1)
        `DV_CHECK_EQ_FATAL(cfg.m_tl_agent_cfg.vif.h2d.a_source, 2)
        `DV_CHECK_EQ_FATAL(cfg.m_tl_agent_cfg.vif.h2d.a_opcode, tlul_pkg::PutFullData)
        `DV_CHECK_EQ_FATAL(cfg.m_tl_agent_cfg.vif.h2d.a_data, 1)
        `DV_CHECK_EQ_FATAL(cfg.m_tl_agent_cfg.vif.h2d.a_address, ral.intr_state.get_address())
        `DV_CHECK_EQ_FATAL(cfg.intr_vif.pins[0], 0)
        @(negedge cfg.clk_rst_vif.clk);
        `DV_CHECK_EQ_FATAL(cfg.intr_vif.pins[0], late, "only the delayed clear permits a pulse")
        @(negedge cfg.clk_rst_vif.clk);
        `DV_CHECK_EQ_FATAL(cfg.intr_vif.pins[0], 0, "clear must win at collision")
      end
    join
    `DV_CHECK_EQ_FATAL(read_rsp.rsp_completed, 1)
    `DV_CHECK_EQ_FATAL(read_rsp.d_error, 0)
    `DV_CHECK_EQ_FATAL(read_rsp.d_data, 0)
    `DV_CHECK_EQ_FATAL(write_rsp.rsp_completed, 1)
    `DV_CHECK_EQ_FATAL(write_rsp.d_error, 0)
    tbre_wait_idle(8);
    csr_rd(.ptr(ral.tbre_epoch), .value(data));
    `DV_CHECK_EQ_FATAL(data, initial_epoch + 2, "exactly one successful real sweep")
    csr_rd(.ptr(ral.intr_state), .value(data));
    `DV_CHECK_EQ_FATAL(data, 0)
    csr_wr(.ptr(ral.intr_enable), .value(0));
    wait_quiet();
    $display("INTR_EDGE_PASS late=%0d epoch_delta=2 state=0 pulse=%0d cleanup=1", late, late);
  endtask

  virtual task body();
    int outstanding = cfg.m_tl_agent_cfg.max_outstanding_req;
    int delay_min = cfg.m_tl_agent_cfg.d_ready_delay_min;
    int delay_max = cfg.m_tl_agent_cfg.d_ready_delay_max;
    bit stall = cfg.m_tl_agent_cfg.host_can_stall_rsp_when_a_valid_high;
    cfg.m_tl_agent_cfg.max_outstanding_req = 2;
    cfg.m_tl_agent_cfg.host_can_stall_rsp_when_a_valid_high = 1;
    cfg.m_tl_agent_cfg.d_ready_delay_min = 0;
    cfg.m_tl_agent_cfg.d_ready_delay_max = 0;
    cheriot_on();
    revbm_set_base(MainSramBase, 1);
    set_rsp_delay(m_tbre_h_seq, 50, 50);
    set_rsp_delay(m_meta_seq, 50, 50);
    clear_on_completion(1);
    clear_on_completion(0);
    restore_rsp_delay(m_tbre_h_seq);
    restore_rsp_delay(m_meta_seq);
    revbm_set_base(MainSramBase, 0);
    cfg.m_tl_agent_cfg.max_outstanding_req = outstanding;
    cfg.m_tl_agent_cfg.d_ready_delay_min = delay_min;
    cfg.m_tl_agent_cfg.d_ready_delay_max = delay_max;
    cfg.m_tl_agent_cfg.host_can_stall_rsp_when_a_valid_high = stall;
    wait_quiet();
    $display("INTR_EDGE_DONE");
  endtask
endclass
