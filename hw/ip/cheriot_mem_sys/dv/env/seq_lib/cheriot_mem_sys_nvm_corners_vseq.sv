// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
//
// NVM comparison failures, repeated W0/W1, partial W0/W1 and wrong-granule W1,
// with a clear tag or a tag made ambiguous by a bitmap write during a sweep.
// Only the WTRC core-stimulus assertions are disabled around malformed stores.
// The reference model retains every documented tag outcome of the overlap.
class cheriot_mem_sys_nvm_corners_vseq extends cheriot_mem_sys_feature_vseq;
  `uvm_object_utils(cheriot_mem_sys_nvm_corners_vseq)
  `uvm_object_new

  virtual task body();
    bit [31:0] w0, w1;
    bit e0, e1, tag;
    for (int ambiguous = 0; ambiguous < 2; ambiguous++) begin
      for (int scenario = 0; scenario < 6; scenario++) begin
        bit [31:0] g = NvmBase + 32'h400 + 16 * scenario;
        cheriot_on();
        make_kind_cap(MainSramBase, CapMemRw, 0, w0, w1);
        revbm_set_base(MainSramBase, 0);
        nvm_program(g, w0, w1);
        nvm_program(g + 8, w0, w1);
        if (ambiguous) begin
          nvm_cap_store_wait(g, w0, w1, e0, e1);
          wait_quiet();
          set_rsp_delay(m_tbre_h_seq, 50, 50);
          tbre_sweep(g, 1, 0);
          revbm_set_base(MainSramBase, 1);
          tbre_wait_idle();
          restore_rsp_delay(m_tbre_h_seq);
        end
        if (scenario inside {0, 1, 2, 5}) wtrc_assertions(0);
        case (scenario)
          0: begin
            core_access(core_item(tlul_pkg::PutPartialData, g, .data(w0), .tag(1), .mask(4'b0111)));
            core_access(core_item(tlul_pkg::PutFullData, g + 4, .data(w1), .tag(1)));
          end
          1: begin
            core_access(core_item(tlul_pkg::PutFullData, g, .data(w0), .tag(1)));
            core_access(core_item(tlul_pkg::PutPartialData, g + 4, .data(w1), .tag(1),
                                  .mask(4'b0111)));
          end
          2: begin
            core_access(core_item(tlul_pkg::PutFullData, g, .data(w0), .tag(1)));
            core_access(core_item(tlul_pkg::PutFullData, g, .data(w0), .tag(1)));
            core_access(core_item(tlul_pkg::PutFullData, g + 4, .data(w1), .tag(1)));
          end
          3: nvm_cap_store_wait(g, w0 ^ 1, w1, e0, e1);
          4: nvm_cap_store_wait(g, w0, w1 ^ 1, e0, e1);
          5: begin
            core_access(core_item(tlul_pkg::PutFullData, g, .data(w0), .tag(1)));
            core_access(core_item(tlul_pkg::PutFullData, g + 12, .data(w1), .tag(1)));
          end
        endcase
        wait_quiet();
        if (scenario inside {0, 1, 2, 5}) wtrc_assertions(1);
        core_load_cap(g, tag);
        core_load_cap(g + 8, tag);
        do_reset();
      end
    end
    partial_store_with_tag_set();
    repeated_w1_while_response_held();
  endtask

  // Establish the prior tag through a complete, successful public transaction.
  protected task partial_store_with_tag_set();
    bit [31:0] g = NvmBase + 'h480;
    bit [31:0] w0, w1;
    bit e0, e1, tag;
    cheriot_on();
    make_kind_cap(MainSramBase, CapMemRw, 0, w0, w1);
    nvm_program(g, w0, w1);
    nvm_cap_store_wait(g, w0, w1, e0, e1);
    `DV_CHECK_EQ_FATAL({e0, e1}, 2'b00)
    core_load_cap(g, tag);
    `DV_CHECK_EQ_FATAL(tag, 1, "NVM precondition: tag set")
    wtrc_assertions(0);
    core_access(core_item(tlul_pkg::PutPartialData, g, .data(w0), .tag(1), .mask(4'b0111)));
    core_access(core_item(tlul_pkg::PutFullData, g + 4, .data(w1), .tag(1)));
    wait_quiet();
    wtrc_assertions(1);
    core_load_cap(g, tag);
    `DV_CHECK_EQ(tag, 1, "a failed NVM comparison must preserve the previous tag")
    do_reset();
  endtask

  // A completed tag write offers W1's response, but the core has not accepted
  // it yet. Presenting another W1 is out of sequence. Schedule solely from
  // that external held response; do not inspect the WTRC state machine.
  protected task repeated_w1_while_response_held();
    bit [31:0] g = NvmBase + 32'h800;
    bit [31:0] w0, w1;
    bit tag;
    cheriot_mem_sys_core_item repeated_word;
    cheriot_on();
    revbm_set_base(MainSramBase, 0);
    make_kind_cap(MainSramBase, CapMemRw, 0, w0, w1);
    nvm_program(g, w0, w1);
    core_access(core_item(tlul_pkg::PutFullData, g, .data(w0), .tag(1)));
    cfg.m_core_agent_cfg.hold_d_ready = 1;
    core_issue(core_item(tlul_pkg::PutFullData, g + 4, .data(w1), .tag(1)));
    do @(cfg.m_core_agent_cfg.vif.mon_cb);
    while (!cfg.m_core_agent_cfg.vif.mon_cb.d2h.d_valid);
    wtrc_assertions(0);
    repeated_word = core_item(tlul_pkg::PutFullData, g + 4, .data(w1), .tag(1));
    core_issue(repeated_word);
    wait (repeated_word.presented);
    wait_cycles(8);
    cfg.m_core_agent_cfg.hold_d_ready = 0;
    wait_quiet();
    wtrc_assertions(1);
    core_load_cap(g, tag);
    do_reset();
  endtask
endclass
