// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

`uvm_analysis_imp_decl(_doe_intr)
`uvm_analysis_imp_decl(_read_exp)
`uvm_analysis_imp_decl(_sram_exp)
`uvm_analysis_imp_decl(_unspecified)

class mbx_scoreboard extends cip_base_scoreboard #(
    .CFG_T(mbx_env_cfg),
    .RAL_T(mbx_core_reg_block),
    .COV_T(mbx_env_cov)
  );
  `uvm_component_utils(mbx_scoreboard)

  // Reference model of the mailbox, whose predictions the scoreboard compares with the DUT
  mbx_predictor m_predictor;

  // Current DOE interrupt enable configuration, as reported through the doe_intr_en_o port.
  local bit m_doe_intr_enabled;

  // Current DOE interrupt state, as reported through the doe_intr_o port.
  local bit m_doe_intr_state;

  // An import for changes to DOE interrupt signals seen by the doe_intr_monitor
  uvm_analysis_imp_doe_intr #(uvm_sequence_item, mbx_scoreboard) m_doe_intr_imp;

  // What the predictor expects of each register or window read and of each SRAM access
  uvm_analysis_imp_read_exp #(mbx_read_exp_t, mbx_scoreboard) m_read_exp_imp;
  uvm_analysis_imp_sram_exp #(mbx_sram_exp_t, mbx_scoreboard) m_sram_exp_imp;

  // The events whose outcome the specification does not give, which the predictor cannot follow
  uvm_analysis_imp_unspecified #(string, mbx_scoreboard) m_unspecified_imp;

  // Standard SV/UVM methods
  extern function new(string name, uvm_component parent);
  extern function void build_phase(uvm_phase phase);
  extern function void connect_phase(uvm_phase phase);
  extern task run_phase(uvm_phase phase);
  extern function void check_phase(uvm_phase phase);

  // Class specific methods

  // Compare a register or window read with the read data that the predictor expects
  extern function void write_read_exp(mbx_read_exp_t exp);

  // Compare an access of the mailbox to the SRAM with what the predictor expects
  extern function void write_sram_exp(mbx_sram_exp_t exp);

  // Report an event whose outcome the specification does not give as an error, so that it stays
  // visible until the specification settles it
  extern function void write_unspecified(string msg);

  // Compare the core interrupt pins with INTR_STATE and INTR_ENABLE on every clock edge. The pins
  // are registered, so after the edge at time t they show the state and enables from before the
  // events of that edge.
  extern local task check_core_intr_pins_when_enabled();

  // Run check_core_intr_pins_when_enabled while the scoreboard is enabled and out of reset
  extern local task check_core_intr_pins();

  // Take an item from the DOE interrupt monitor, a change of doe_intr_en_o or of doe_intr_o
  extern function void write_doe_intr(uvm_sequence_item item);

  // The monitor reports each change of doe_intr_en_o and doe_intr_o at the clock edge that samples
  // it, and check_doe_intr_pins compares the latest values with the model.
  extern local function void on_doe_intr_cfg_item(doe_intr_config_seq_item item);

  // Record the latest value of doe_intr_o
  extern local function void on_doe_intr_item(doe_intr_seq_item item);

  // Compare doe_intr_o and doe_intr_en_o with the model on every clock edge. The falling edge comes
  // after every monitor item and register event of the rising edge, so the latest items show the
  // pins as sampled on that rising edge and the model excludes the events at it.
  extern local task check_doe_intr_pins_when_enabled();

  // Run check_doe_intr_pins_when_enabled while the scoreboard is enabled and out of reset
  extern local task check_doe_intr_pins();

  // The predictor takes the TL-UL traffic of both register interfaces from the monitors, so the
  // accesses that cip_base_scoreboard hands over need nothing more
  extern virtual task process_tl_access(tl_seq_item item, tl_channels_e channel, string ral_name);

  // Return the model to its state after a reset
  extern virtual function void reset(string kind = "HARD");

  // Report what an end-of-test check found, as an error when en_scb_eot_chk is set, and otherwise
  // only log it in a message that names the knob
  extern local function void report_eot(string msg);
endclass : mbx_scoreboard


function mbx_scoreboard::new(string name, uvm_component parent);
  super.new(name, parent);
endfunction : new

function void mbx_scoreboard::build_phase(uvm_phase phase);
  super.build_phase(phase);

  m_predictor     = mbx_predictor::type_id::create("m_predictor", this);
  m_predictor.cfg = cfg;

  m_doe_intr_imp    = new("m_doe_intr_imp", this);
  m_read_exp_imp    = new("m_read_exp_imp", this);
  m_sram_exp_imp    = new("m_sram_exp_imp", this);
  m_unspecified_imp = new("m_unspecified_imp", this);
endfunction : build_phase

function void mbx_scoreboard::connect_phase(uvm_phase phase);
  super.connect_phase(phase);
  m_predictor.m_read_exp_port.connect(m_read_exp_imp);
  m_predictor.m_sram_exp_port.connect(m_sram_exp_imp);
  m_predictor.m_unspecified_port.connect(m_unspecified_imp);
endfunction : connect_phase

function void mbx_scoreboard::write_read_exp(mbx_read_exp_t exp);
  uvm_reg_field     fields[$];
  // The expected bits outside the fields, with x on the field bits
  logic [top_pkg::TL_DW-1:0] other_bits = exp.d_data;

  if (!cfg.get_en_scb_model()) begin
    return;
  end
  if (exp.csr == null) begin
    if ((exp.item.d_data ==? exp.d_data) !== 1'b1) begin
      `uvm_error(`gfn, $sformatf("%0s read as 0x%0h, expected 0x%0h", exp.name, exp.item.d_data,
                                 exp.d_data))
    end
    return;
  end

  exp.csr.get_fields(fields);
  foreach (fields[i]) begin
    int unsigned               lsb    = fields[i].get_lsb_pos();
    int unsigned               n_bits = fields[i].get_n_bits();
    logic [top_pkg::TL_DW-1:0] mask   = (1 << n_bits) - 1;
    logic [top_pkg::TL_DW-1:0] exp_f  = (exp.d_data >> lsb) & mask;
    logic [top_pkg::TL_DW-1:0] act_f  = (exp.item.d_data >> lsb) & mask;

    if ((act_f ==? exp_f) !== 1'b1) begin
      `uvm_error(`gfn, $sformatf("%0s.%0s read as 0x%0h, expected 0x%0h", exp.name.toupper(),
                                 fields[i].get_name().toupper(), act_f, exp_f))
    end
    for (int unsigned b = lsb; b < lsb + n_bits; b++) begin
      other_bits[b] = 1'bx;
    end
  end
  if ((exp.item.d_data ==? other_bits) !== 1'b1) begin
    `uvm_error(`gfn, $sformatf("%0s read as 0x%0h, expected 0x%0h outside its fields",
                               exp.name.toupper(), exp.item.d_data, other_bits))
  end
endfunction : write_read_exp

function void mbx_scoreboard::write_sram_exp(mbx_sram_exp_t exp);
  bit in_range = exp.item.a_addr >= exp.range_base && exp.item.a_addr <= exp.range_limit;

  if (!cfg.get_en_scb_model()) begin
    return;
  end
  if (exp.channel == AddrChannel) begin
    // Check for integrity error on Address
    void'(exp.item.is_a_chan_intg_ok(.throw_error(1)));

    // Check the transaction is full 4B access
    `DV_CHECK_EQ(((exp.item.a_size == 2) && (exp.item.a_mask == '1)), 1,
       $sformatf("Incorrect a_size(%0d) or a_mask('b%0b)", exp.item.a_size, exp.item.a_mask))

    if (exp.item.is_write()) begin
      `DV_CHECK_EQ(in_range, 1,
        $sformatf("Address('h%0h) doesn't match any of inbound mailbox address ranges",
        exp.item.a_addr))
      `DV_CHECK_EQ(exp.valid, 1, "No write data in WDATA register")
      `DV_CHECK_EQ(exp.item.a_addr, exp.addr, "Incorrect address seen on the write to SRAM")
      if (exp.valid) begin
        `DV_CHECK_EQ(exp.item.a_data, exp.data,
                     "Bus data doesn't match with data written to WDATA")
      end
    end else begin
      `DV_CHECK_EQ(in_range, 1,
        $sformatf("Address('h%0h) out of outbound mailbox address ranges", exp.item.a_addr))
      `DV_CHECK_EQ(exp.valid, 1, "Illegal read from memory when obdwcnt is 0")
      `DV_CHECK_EQ(exp.item.a_addr, exp.addr, "Incorrect address seen on the read to SRAM")
    end
  end
endfunction : write_sram_exp

function void mbx_scoreboard::write_unspecified(string msg);
  if (cfg.get_en_scb_model()) begin
    `uvm_error(`gfn, msg)
  end
endfunction : write_unspecified

task mbx_scoreboard::check_core_intr_pins_when_enabled();
  forever begin
    realtime sample_time;

    @(posedge cfg.clk_rst_vif.clk);
    sample_time = $realtime;
    @(negedge cfg.clk_rst_vif.clk);
    for (int i = 0; i <= MbxCoreError; i++) begin
      mbx_core_intr_e intr = mbx_core_intr_e'(i);
      bit exp = m_predictor.core_intr_pin_exp(intr, sample_time);

      if (exp !== cfg.intr_vif.pins[i]) begin
        `uvm_error("core_intr",
                   $sformatf({"Interrupt %0s had an unexpected value at %0t. Seen: %0b; ",
                              "expected: %0b."},
                             intr.name(), sample_time, cfg.intr_vif.pins[i], exp))
      end
    end
  end
endtask : check_core_intr_pins_when_enabled

task mbx_scoreboard::check_core_intr_pins();
  forever begin
    cfg.wait_en_scb_model(1);
    wait (cfg.clk_rst_vif.rst_n);
    fork : isolation_fork begin
      fork
        begin : wait_for_disable
          cfg.wait_en_scb_model(0);
        end : wait_for_disable
        begin : wait_for_reset
          wait (!cfg.clk_rst_vif.rst_n);
        end : wait_for_reset
        begin : check_pins
          check_core_intr_pins_when_enabled();
        end : check_pins
      join_any
      disable fork;
    end join : isolation_fork
  end
endtask : check_core_intr_pins

function void mbx_scoreboard::write_doe_intr(uvm_sequence_item item);
  doe_intr_config_seq_item cfg_item;
  doe_intr_seq_item        intr_item;

  if ($cast(cfg_item, item)) begin
    on_doe_intr_cfg_item(cfg_item);
  end else if ($cast(intr_item, item)) begin
    on_doe_intr_item(intr_item);
  end else begin
    `uvm_fatal("bad_item_type", "write_doe_intr called with an unsupported item type.")
  end
endfunction : write_doe_intr

function void mbx_scoreboard::on_doe_intr_cfg_item(doe_intr_config_seq_item item);
  m_doe_intr_enabled = item.m_enabled;
endfunction : on_doe_intr_cfg_item

function void mbx_scoreboard::on_doe_intr_item(doe_intr_seq_item item);
  m_doe_intr_state = item.m_state;
endfunction : on_doe_intr_item

task mbx_scoreboard::check_doe_intr_pins_when_enabled();
  forever begin
    realtime sample_time;
    bit      exp_intr;
    bit      exp_intr_en;

    @(posedge cfg.clk_rst_vif.clk);
    sample_time = $realtime;
    @(negedge cfg.clk_rst_vif.clk);
    // doe_intr_o follows DOE_INTR_STATUS whatever DOE_INTR_EN says (theory of operation)
    exp_intr    = m_predictor.doe_intr_exp(sample_time);
    exp_intr_en = m_predictor.doe_en_exp(sample_time)[0];
    if (m_doe_intr_state != exp_intr) begin
      `uvm_error("doe_intr",
                 $sformatf("doe_intr_o had an unexpected value at %0t. Seen: %0b; expected: %0b.",
                           sample_time, m_doe_intr_state, exp_intr))
    end
    if (m_doe_intr_enabled != exp_intr_en) begin
      `uvm_error("doe_intr_en",
                 $sformatf({"doe_intr_en_o had an unexpected value at %0t. Seen: %0b; ",
                            "expected: %0b."}, sample_time, m_doe_intr_enabled, exp_intr_en))
    end
  end
endtask : check_doe_intr_pins_when_enabled

task mbx_scoreboard::check_doe_intr_pins();
  forever begin
    cfg.wait_en_scb_model(1);
    wait (cfg.clk_rst_vif.rst_n);
    fork : isolation_fork begin
      fork
        begin : wait_for_disable
          cfg.wait_en_scb_model(0);
        end : wait_for_disable
        begin : wait_for_reset
          wait (!cfg.clk_rst_vif.rst_n);
        end : wait_for_reset
        begin : check_pins
          check_doe_intr_pins_when_enabled();
        end : check_pins
      join_any
      disable fork;
    end join : isolation_fork
  end
endtask : check_doe_intr_pins

task mbx_scoreboard::run_phase(uvm_phase phase);
  super.run_phase(phase);
  fork
    check_doe_intr_pins();
    check_core_intr_pins();
  join
endtask : run_phase

task mbx_scoreboard::process_tl_access(tl_seq_item item, tl_channels_e channel, string ral_name);
endtask : process_tl_access

function void mbx_scoreboard::reset(string kind = "HARD");
  super.reset(kind);
  m_predictor.reset(kind);
  m_doe_intr_state = 1'b0;
  m_doe_intr_enabled = 1'b0;
endfunction : reset

function void mbx_scoreboard::check_phase(uvm_phase phase);
  super.check_phase(phase);
  // A transfer left unfinished at the end of the test
  if (m_predictor.ib_words_pending() > 0) begin
    report_eot($sformatf("%0d request DWORDs have not reached the SRAM",
                         m_predictor.ib_words_pending()));
  end
  if (m_predictor.ob_words_pending() > 0) begin
    report_eot($sformatf("The requester has not acknowledged %0d response DWORDs",
                         m_predictor.ob_words_pending()));
  end
  if (m_predictor.ib_ready_irq_pending()) begin
    report_eot("mbx_ready is still due for the request presented with GO");
  end
endfunction : check_phase

function void mbx_scoreboard::report_eot(string msg);
  if (cfg.en_scb_eot_chk) begin
    `uvm_error("eot_chk", msg)
  end else begin
    `uvm_info("eot_chk", {msg, ". Not an error, since en_scb_eot_chk is clear."}, UVM_LOW)
  end
endfunction : report_eot
