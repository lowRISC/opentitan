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

  bit exp_mbx_core_irq;
  bit exp_mbx_core_irq_q[$];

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

  // Check the mbx_ready pin against the model on every change of the interrupt pins
  extern virtual task monitor_core_interrupt();

  // Check the mbx_ready pin against each change queued in exp_mbx_core_irq_q
  extern virtual task monitor_exp_core_interrupts();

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

  // Hand an access on a register interface to the predictor
  extern virtual task process_tl_access(tl_seq_item item, tl_channels_e channel, string ral_name);

  // Return the model to its state after a reset
  extern virtual function void reset(string kind = "HARD");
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

  // Create analysis FIFOs to receive items from the SRAM tl_agent monitor.
  tl_a_chan_fifos["tl_sram_a_chan"] = new("tl_sram_a_chan", this);
  tl_d_chan_fifos["tl_sram_d_chan"] = new("tl_sram_d_chan", this);
  tl_dir_fifos["tl_sram_dir"] = new("tl_sram_dir", this);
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
    end
  end else begin
    `DV_CHECK_EQ(in_range, 1,
      $sformatf("Address('h%0h) out of outbound mailbox address ranges", exp.item.a_addr))
    `DV_CHECK_EQ(exp.valid, 1, "Illegal read from memory when obdwcnt is 0")
    `DV_CHECK_EQ(exp.item.a_addr, exp.addr, "Incorrect address seen on the read to SRAM")
  end
endfunction : write_sram_exp

function void mbx_scoreboard::write_unspecified(string msg);
  `uvm_error("doe_intr_unspecified", msg)
endfunction : write_unspecified


task mbx_scoreboard::monitor_core_interrupt();
  `uvm_info(`gfn, "monitor_core_interrupt -- Start", UVM_DEBUG)
  // `DV_CHECK_CASE_EQ(exp_mbx_core_irq, cfg.intr_vif.pins, "Default state of interrupt pin is 0")
  forever begin
    @(cfg.intr_vif.pins);
    `uvm_info(`gfn, $sformatf("Change in interrupt pin('b%b)", cfg.intr_vif.pins), UVM_LOW)
    `DV_CHECK_CASE_EQ(exp_mbx_core_irq, cfg.intr_vif.pins[MbxCoreReady],
                      "Exp. interrupt doesn't match actual")
  end
  `uvm_info(`gfn, "monitor_core_interrupt -- End", UVM_DEBUG)
endtask : monitor_core_interrupt

task mbx_scoreboard::monitor_exp_core_interrupts();
  `uvm_info(`gfn, "monitor_exp_core_interrupts -- Start", UVM_DEBUG)
  fork
   forever begin
     bit exp_irq;

     wait (exp_mbx_core_irq_q.size() != 0);
     exp_irq = exp_mbx_core_irq_q.pop_front();
     if (exp_irq == 1) begin
       cfg.clk_rst_vif.wait_n_clks(2);
       `DV_CHECK_EQ(exp_irq, cfg.intr_vif.pins[MbxCoreReady],
                    "Expecting interrupt pin to go high")
     end
     if (exp_irq == 0) begin
       // TODO: Earlier it was set to '1', updating it to larger value for the RTL change
       // to go, reduce it once the RTL is fixed.
       cfg.clk_rst_vif.wait_n_clks(5);
       `DV_CHECK_EQ(exp_irq, cfg.intr_vif.pins[MbxCoreReady], "Expecting interrupt pin to go low")
     end
   end
  join_none
  wait fork;
  `uvm_info(`gfn, "monitor_exp_core_interrupts -- End", UVM_DEBUG)
endtask : monitor_exp_core_interrupts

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
    wait (cfg.en_scb && cfg.clk_rst_vif.rst_n);
    fork : isolation_fork begin
      fork
        begin : wait_for_disable
          wait (!(cfg.en_scb && cfg.clk_rst_vif.rst_n));
        end : wait_for_disable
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
  // We need a process to monitor the TL-UL traffic on the SRAM port.
  //
  // TODO: Since we expect combinational responses and therefore the A/D items arrive
  // unsequenced, we should probably change this to be simply two independent processes at some
  // point, and neither process need concern itself with the `dir_fifo`.
  fork
    begin
      uvm_tlm_analysis_fifo#(tl_seq_item) a_chan_fifo = tl_a_chan_fifos["tl_sram_a_chan"];
      uvm_tlm_analysis_fifo#(tl_seq_item) d_chan_fifo = tl_d_chan_fifos["tl_sram_d_chan"];
      uvm_tlm_analysis_fifo#(tl_channels_e) dir_fifo  = tl_dir_fifos["tl_sram_dir"];

      forever begin
        tl_seq_item   item;
        tl_channels_e dir;

        dir_fifo.get(dir);
        case (dir)
          AddrChannel: begin
            `DV_CHECK_FATAL(a_chan_fifo.try_get(item),
                            "dir_fifo pointed at A channel, but a_chan_fifo empty")
          end
          DataChannel: begin
            `DV_CHECK_FATAL(d_chan_fifo.try_get(item),
                            "dir_fifo pointed at D channel, but d_chan_fifo empty")
          end
          default: `dv_fatal($sformatf("Invalid direction %p from tl_agent monitor", dir))
        endcase
        m_predictor.process_tl_mbx_mem_access(item, dir);
      end
    end
    check_doe_intr_pins();
    // TODO: Re-enable interrupt checking once scoreboard is fully functional
    //  monitor_core_interrupt();
    //  monitor_exp_core_interrupts();
  join
endtask : run_phase

task mbx_scoreboard::process_tl_access(tl_seq_item item, tl_channels_e channel, string ral_name);
  case (ral_name)
    RAL_T::type_name:     m_predictor.process_tl_mbx_core_access(item, channel);
    cfg.mbx_soc_ral_name: m_predictor.process_tl_mbx_soc_access(item, channel);
    default: `uvm_fatal(`gfn, $sformatf("Invalid RAL: %0s", ral_name))
  endcase
endtask : process_tl_access

function void mbx_scoreboard::reset(string kind = "HARD");
  super.reset(kind);
  m_predictor.reset(kind);
  exp_mbx_core_irq = 0;
  m_doe_intr_state = 1'b0;
  m_doe_intr_enabled = 1'b0;
endfunction : reset

function void mbx_scoreboard::check_phase(uvm_phase phase);
  super.check_phase(phase);
  // post test checks - ensure that all local fifos and queues are empty
  if (m_predictor.ib_words_pending() > 0) begin
    `uvm_error(`gfn, $sformatf("m_ib_data_q is not empty(%0d)", m_predictor.ib_words_pending()))
  end
  if (m_predictor.ob_words_pending() > 0) begin
    `uvm_error(`gfn, $sformatf("m_ob_data_q is not empty(%0d)", m_predictor.ob_words_pending()))
  end
  if(exp_mbx_core_irq_q.size() > 0) begin
    `uvm_error(`gfn, $sformatf("exp_mbx_core_irq_q is not empty(%0d)", exp_mbx_core_irq_q.size()))
  end
endfunction : check_phase
