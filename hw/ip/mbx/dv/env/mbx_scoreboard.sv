// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

`uvm_analysis_imp_decl(_doe_intr)

class mbx_scoreboard extends cip_base_scoreboard #(
    .CFG_T(mbx_env_cfg),
    .RAL_T(mbx_core_reg_block),
    .COV_T(mbx_env_cov)
  );
  `uvm_component_utils(mbx_scoreboard)

  // Expected Inbound write and Outbound read addresses.
  bit [top_pkg::TL_AW-1:0] m_ibmbx_ptr;
  bit [top_pkg::TL_AW-1:0] m_obmbx_ptr;
  // Expected destination address for WDATA write.
  bit [top_pkg::TL_AW-1:0] m_ib_wdata_ptr;
  // Count of Outbound response words.
  bit [10:0] m_obdwcnt;

  bit exp_mbx_core_irq;
  bit exp_mbx_core_irq_q[$];

  // Expected status; these indications are visible on both register interfaces.
  bit m_mbx_busy = 1'b0;
  bit m_mbx_ready = 1'b0;
  bit m_mbx_error = 1'b0;
  bit m_mbx_abort = 1'b0;
  bit m_mbx_async_msg = 1'b0;

  // local queues to hold incoming packets pending comparison
  bit m_ibmbx_start = 1'b1;
  bit [top_pkg::TL_DW-1:0] m_ib_data_q[$]; // Inbound data (request to RoT).
  bit [top_pkg::TL_DW-1:0] m_ob_data_q[$]; // Outbound data (response from RoT).

  // Time step in which the last request word was accepted from WDATA
  local realtime m_ib_wdata_time;

  // A request word that the mailbox had already started writing to the SRAM when an error, an
  // abort or a FW reset stopped the request, with the time it stopped and whether a FW reset
  // stopped it. The write still happens unless a FW reset drops it before the SRAM accepts it.
  local bit                      m_ib_inflight_valid;
  local realtime                 m_ib_inflight_time;
  local bit                      m_ib_inflight_fw_reset;
  local bit [top_pkg::TL_DW-1:0] m_ib_inflight_data;

  // SRAM reads with no response yet, and how many of them a FW reset has made stale. The mailbox
  // ignores the response to a stale read. When the SRAM responds in the same cycle as it accepts a
  // read, the monitor reports the response first, so the count of outstanding reads drops below
  // zero until the read itself is reported.
  local int          m_sram_rd_outstanding;
  local int unsigned m_sram_rd_stale;

  // Time steps of the latest FW reset and of the latest SRAM response that the model did not
  // ignore. The mailbox drops a response that arrives in the cycle of a FW reset, and the core and
  // SRAM monitors may report the reset and the response in either order, so whichever of the two
  // is processed second drops the response.
  local realtime m_fw_reset_time;
  local realtime m_sram_rsp_time;

  // The word RDATA held before m_rdata_time, the latest time step in which it changed. A read
  // accepted in that time step still returns that word.
  local bit [top_pkg::TL_DW-1:0] m_rdata_before;
  local realtime                 m_rdata_time;

  // The word each outstanding RDATA read should return, taken when its address was accepted and
  // indexed by a_source
  local bit [top_pkg::TL_DW-1:0] m_rdata_rd_exp[int unsigned];

  // Current DOE interrupt enable configuration, as reported through the doe_intr_en_o port.
  local bit m_doe_intr_enabled;

  // Current DOE interrupt state, as reported through the doe_intr_o port.
  local bit m_doe_intr_state;

  // The events that change SOC_STATUS.DOE_INTR_STATUS, which doe_intr_o follows. The spec does
  // not say what a clear and a set on the same clock edge give, or whether the mailbox becoming
  // ready on the edge of a SoC abort raises the interrupt, so doe_intr_event flags both as errors.
  typedef enum {
    DoeIntrSet,       // An error or an asynchronous message
    DoeIntrReady,     // The outbound mailbox became ready
    DoeIntrSysAbort,  // The SoC requested an abort
    DoeIntrClear      // A W1C write or an abort acknowledgement
  } doe_intr_event_e;

  // Model of DOE_INTR_STATUS. The events of one time step are kept apart, because a register read
  // or a sample of doe_intr_o in that time step still sees the value from before them.
  local realtime m_doe_intr_step_time;
  local bit      m_doe_intr_before_step;
  local bit      m_doe_intr_step_events[doe_intr_event_e];

  // Time step of the latest SoC abort, and whether the outbound mailbox was idle before it. The SoC
  // and SRAM monitors report an abort and a response of the same clock edge in either order, so a
  // first response word in that time step records DoeIntrReady whichever of the two comes first.
  local realtime m_sys_abort_time;
  local bit      m_sys_abort_from_idle;

  // Model of {SOC_CONTROL.DOE_ASYNC_MSG_EN, SOC_CONTROL.DOE_INTR_EN}, with the value they had
  // before the latest write, at m_doe_en_time
  local realtime  m_doe_en_time;
  local bit [1:0] m_doe_en_before;
  local bit [1:0] m_doe_en;

  // What each outstanding read of STATUS or SOC_STATUS should return when its address was
  // accepted, indexed by a_source: {DOE_ASYNC_MSG_EN, DOE_INTR_EN, DOE_INTR_STATUS} for STATUS and
  // DOE_INTR_STATUS for SOC_STATUS
  local bit [2:0] m_core_status_rd_exp[int unsigned];
  local bit       m_soc_status_rd_exp[int unsigned];

  // System RAL model; keep a local handle for cleaner/easier access.
  mbx_soc_reg_block m_mbx_soc_ral;

  // An import for changes to DOE interrupt signals seen by the doe_intr_monitor
  uvm_analysis_imp_doe_intr #(uvm_sequence_item, mbx_scoreboard) m_doe_intr_imp;

  // Standard SV/UVM methods
  extern function new(string name, uvm_component parent);
  extern function void build_phase(uvm_phase phase);
  extern task run_phase(uvm_phase phase);
  extern function void check_phase(uvm_phase phase);

  // Class specific methods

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

  // Record an event that changes DOE_INTR_STATUS, starting a new time step if time has moved on
  extern local function void doe_intr_event(doe_intr_event_e ev);

  // Withdraw a DoeIntrReady event of the current time step, raised by an SRAM response that the
  // mailbox then dropped
  extern local function void doe_intr_withdraw_ready();

  // DOE_INTR_STATUS after the events of the latest time step
  extern local function bit doe_intr_after_step();

  // DOE_INTR_STATUS as seen by a register read or a sample of doe_intr_o at time t, which excludes
  // any event at t
  extern local function bit doe_intr_exp(realtime t = $realtime);

  // Record a write to the DOE enables in SOC_CONTROL
  extern local function void doe_en_write(bit [1:0] value);

  // The DOE enables as seen by a register read, the asynchronous message logic or a sample of
  // doe_intr_en_o at time t, which excludes any write at t
  extern local function bit [1:0] doe_en_exp(realtime t = $realtime);

  // Compare doe_intr_o and doe_intr_en_o with the model on every clock edge. The falling edge comes
  // after every monitor item and register event of the rising edge, so the latest items show the
  // pins as sampled on that rising edge and the model excludes the events at it.
  extern local task check_doe_intr_pins_when_enabled();

  // Run check_doe_intr_pins_when_enabled while the scoreboard is enabled and out of reset
  extern local task check_doe_intr_pins();

  // Note that m_ob_data_q, and so the word RDATA holds, is about to change
  extern local function void rdata_change();

  // The word that a read of RDATA accepted now returns
  extern local function bit [top_pkg::TL_DW-1:0] rdata_exp();

  // Mailbox becoming Idle. This can occur for a number of reasons:
  // - clearing an abort request.
  // - raising an error condition.
  // - transfer of response completed.
  // fw_reset marks a FW reset or abort acknowledgement, which also drops pending SRAM requests.
  extern function void mbx_deactivate(bit fw_reset = 1'b0);

  // Model TL-UL register accesses. There are two TL-UL register interfaces:
  // - Root of Trust side (a.k.a. `core`)
  // - System On Chip side
  extern virtual task process_tl_access(tl_seq_item item, tl_channels_e channel, string ral_name);

  // Model register accesses on the RoT ('core') TL-UL bus.
  extern virtual function void process_tl_mbx_core_access(tl_seq_item item, tl_channels_e channel);

  // Model register accesses on the SoC TL-UL bus.
  extern virtual function void process_tl_mbx_soc_access(tl_seq_item item, tl_channels_e channel);

  // Model the accesses that the mailbox makes to the SRAM on its host port
  extern virtual function void process_tl_mbx_mem_access(tl_seq_item item, tl_channels_e channel);

  // Return the model to its state after a reset
  extern virtual function void reset(string kind = "HARD");
endclass : mbx_scoreboard


function mbx_scoreboard::new(string name, uvm_component parent);
  super.new(name, parent);
endfunction : new

function void mbx_scoreboard::build_phase(uvm_phase phase);
  super.build_phase(phase);

  // Create analysis FIFOs to receive items from the SRAM tl_agent monitor.
  tl_a_chan_fifos["tl_sram_a_chan"] = new("tl_sram_a_chan", this);
  tl_d_chan_fifos["tl_sram_d_chan"] = new("tl_sram_d_chan", this);
  tl_dir_fifos["tl_sram_dir"] = new("tl_sram_dir", this);

  m_doe_intr_imp = new("m_doe_intr_imp", this);
endfunction : build_phase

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

function void mbx_scoreboard::doe_intr_event(doe_intr_event_e ev);
  if (m_doe_intr_step_time != $realtime) begin
    m_doe_intr_before_step = doe_intr_after_step();
    m_doe_intr_step_events.delete();
    m_doe_intr_step_time = $realtime;
  end
  m_doe_intr_step_events[ev] = 1'b1;
  if (m_doe_intr_step_events.exists(DoeIntrClear) &&
      (m_doe_intr_step_events.exists(DoeIntrSet) ||
       m_doe_intr_step_events.exists(DoeIntrReady))) begin
    `uvm_error("doe_intr_unspecified",
               $sformatf({"DOE_INTR_STATUS was cleared and set on the same clock edge at %0t. ",
                          "The spec does not say which wins."}, $realtime))
  end
  if (m_doe_intr_step_events.exists(DoeIntrSysAbort) &&
      m_doe_intr_step_events.exists(DoeIntrReady)) begin
    `uvm_error("doe_intr_unspecified",
               $sformatf({"The outbound mailbox became ready on the same clock edge as a SoC ",
                          "abort at %0t. The spec does not say whether that raises the DOE ",
                          "interrupt."}, $realtime))
  end
endfunction : doe_intr_event

function void mbx_scoreboard::doe_intr_withdraw_ready();
  if (m_doe_intr_step_time == $realtime) begin
    m_doe_intr_step_events.delete(DoeIntrReady);
  end
endfunction : doe_intr_withdraw_ready

function bit mbx_scoreboard::doe_intr_after_step();
  if (m_doe_intr_step_events.exists(DoeIntrClear)) begin
    return 1'b0;
  end
  return m_doe_intr_before_step || m_doe_intr_step_events.exists(DoeIntrSet) ||
         (m_doe_intr_step_events.exists(DoeIntrReady) &&
          !m_doe_intr_step_events.exists(DoeIntrSysAbort));
endfunction : doe_intr_after_step

function bit mbx_scoreboard::doe_intr_exp(realtime t = $realtime);
  return (t <= m_doe_intr_step_time) ? m_doe_intr_before_step : doe_intr_after_step();
endfunction : doe_intr_exp

function void mbx_scoreboard::doe_en_write(bit [1:0] value);
  // The SoC port accepts at most one write per clock edge
  if (m_doe_en_time == $realtime) begin
    `uvm_fatal("doe_en_write", $sformatf("Two SOC_CONTROL writes at %0t", $realtime))
  end
  m_doe_en_before = m_doe_en;
  m_doe_en_time = $realtime;
  m_doe_en = value;
endfunction : doe_en_write

function bit [1:0] mbx_scoreboard::doe_en_exp(realtime t = $realtime);
  return (t <= m_doe_en_time) ? m_doe_en_before : m_doe_en;
endfunction : doe_en_exp

task mbx_scoreboard::check_doe_intr_pins_when_enabled();
  forever begin
    realtime sample_time;
    bit      exp_intr;
    bit      exp_intr_en;

    @(posedge cfg.clk_rst_vif.clk);
    sample_time = $realtime;
    @(negedge cfg.clk_rst_vif.clk);
    exp_intr    = doe_intr_exp(sample_time);
    exp_intr_en = doe_en_exp(sample_time)[0];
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
  `downcast(m_mbx_soc_ral, cfg.ral_models[cfg.mbx_soc_ral_name])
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
        process_tl_mbx_mem_access(item, dir);
      end
    end
    check_doe_intr_pins();
    // TODO: Re-enable interrupt checking once scoreboard is fully functional
    //  monitor_core_interrupt();
    //  monitor_exp_core_interrupts();
  join
endtask : run_phase

function void mbx_scoreboard::rdata_change();
  if (m_rdata_time != $realtime) begin
    m_rdata_before = (m_ob_data_q.size() > 0) ? m_ob_data_q[0] : '0;
    m_rdata_time = $realtime;
  end
endfunction : rdata_change

function bit [top_pkg::TL_DW-1:0] mbx_scoreboard::rdata_exp();
  if (m_rdata_time == $realtime) begin
    return m_rdata_before;
  end
  return (m_ob_data_q.size() > 0) ? m_ob_data_q[0] : '0;
endfunction : rdata_exp

function void mbx_scoreboard::mbx_deactivate(bit fw_reset = 1'b0);
  if (m_ib_data_q.size() && m_ib_wdata_time < $realtime) begin
    // A word was accepted from WDATA before this time step, so it is on its way to the SRAM
    m_ib_inflight_valid    = 1'b1;
    m_ib_inflight_data     = m_ib_data_q[$];
    m_ib_inflight_time     = $realtime;
    m_ib_inflight_fw_reset = fw_reset;
  end else if (m_ib_inflight_valid && fw_reset) begin
    // An error or a SoC abort stopped the request earlier, with a word on its way to the SRAM.
    // This FW reset drops that write unless the SRAM accepts it in the same time step.
    m_ib_inflight_time     = $realtime;
    m_ib_inflight_fw_reset = 1'b1;
  end
  m_mbx_busy    = 1'b0;
  m_mbx_ready   = 1'b0;
  m_mbx_error   = 1'b0;
  m_mbx_abort   = 1'b0;
  m_ibmbx_start = 1'b1;
  rdata_change();
  m_ib_data_q.delete();
  m_ob_data_q.delete();
endfunction : mbx_deactivate

task mbx_scoreboard::process_tl_access(tl_seq_item item, tl_channels_e channel, string ral_name);
  case (ral_name)
    RAL_T::type_name:     process_tl_mbx_core_access(item, channel);
    cfg.mbx_soc_ral_name: process_tl_mbx_soc_access(item, channel);
    default: `uvm_fatal(`gfn, $sformatf("Invalid RAL: %0s", ral_name))
  endcase
endtask : process_tl_access

function void mbx_scoreboard::process_tl_mbx_core_access(tl_seq_item item, tl_channels_e channel);
  uvm_reg csr;
  bit     write           = item.is_write();
  uvm_reg_addr_t csr_addr = cfg.ral_models[RAL_T::type_name].get_word_aligned_addr(
                            item.a_addr);
  bit addr_phase_read   = (!write && channel == AddrChannel);
  bit addr_phase_write  = (write && channel == AddrChannel);
  bit data_phase_read   = (!write && channel == DataChannel);

  `uvm_info(`gfn, "process_tl_mbx_core_access -- Start", UVM_DEBUG)
  csr = cfg.ral_models[RAL_T::type_name].default_map.get_reg_by_offset(csr_addr);

  // The read data is taken when the address is accepted
  if ((csr != null) && addr_phase_read && csr.get_name() == "status") begin
    m_core_status_rd_exp[item.a_source] = {doe_en_exp(), doe_intr_exp()};
  end

  if (csr && addr_phase_write) begin
    `uvm_info(`gfn, $sformatf("Core register '%s' write 0x%x", csr.get_name(), item.a_data),
              UVM_MEDIUM)

    // `ADDRESS_RANGE_REGWEN` controls writing to the address-related registers on the RoT side,
    // but if the register write is not gated by that, then perform the update immediately.
    if (prim_mubi_pkg::MuBi4True == `gmv(ral.address_range_regwen) ||
        !ral.address_range_regwen.locks_reg_or_fld(csr)) begin
      void'(csr.predict(.value(item.a_data), .kind(UVM_PREDICT_WRITE), .be(item.a_mask)));
    end

    case (csr.get_name())
      "intr_test": begin
        uvm_reg_data_t intr_enable = `gmv(ral.intr_enable);
        `uvm_info(`gfn, $sformatf("intr_test write 0x%x with enables 0x%0x", item.a_data,
                                  intr_enable), UVM_HIGH)
        // Sample tested interrupts.
        if (cfg.en_cov) begin
          uvm_reg_data_t intr_state = `gmv(ral.intr_state);
          foreach (item.a_data[i]) begin
            cov.intr_test_cg.sample(i, item.a_data[i], intr_enable[i], intr_state[i]);
          end
        end
      end

      "control": begin
        if (get_field_val(ral.control.abort, item.a_data)) begin
          // Clearing Abort condition; this also serves as a RoT firmware 'panic' akin to a sw
          // reset of the DUT.
          if (m_sram_rsp_time == $realtime) begin
            // The model already took an SRAM response of this cycle, which the mailbox drops
            m_obmbx_ptr -= 4;
            m_obdwcnt++;
            doe_intr_withdraw_ready();
          end
          mbx_deactivate(.fw_reset(1'b1));
          doe_intr_event(DoeIntrClear);
          m_fw_reset_time = $realtime;
          m_sram_rd_stale = (m_sram_rd_outstanding > 0) ? m_sram_rd_outstanding : 0;
        end
        // Setting of error condition.
        if (get_field_val(ral.control.error, item.a_data)) begin
          mbx_deactivate();
          m_mbx_error = 1'b1;
          m_ibmbx_start = 1'b1;
          doe_intr_event(DoeIntrSet);
        end
        // Raise asynchronous message notification.
        if (get_field_val(ral.control.sys_async_msg, item.a_data)) begin
          m_mbx_async_msg = 1'b1;
          // An asynchronous message raises the interrupt only while SoC firmware enables it
          if (doe_en_exp()[1]) begin
            doe_intr_event(DoeIntrSet);
          end
        end
        if (cfg.en_cov) begin
          // Collect coverage on stimulation of CONTROL bits.
          cov.rot_control_cg.sample(.abort(get_field_val(ral.control.abort, item.a_data)),
                                    .error(get_field_val(ral.control.error, item.a_data)),
                                    .sys_async_msg(get_field_val(ral.control.sys_async_msg,
                                                                 item.a_data)));
        end
      end

      "outbound_object_size": begin
        m_obdwcnt = get_field_val(ral.outbound_object_size.cnt, item.a_data);
        `uvm_info(`gfn, $sformatf("Updating m_obdwcnt to %0d", m_obdwcnt), UVM_LOW)
        if (cfg.en_cov) cov.object_size_cg.sample(m_obdwcnt);
      end

      // These registers do not require any further modeling.
      "alert_test",
      "intr_state",
      "intr_enable",
      "status",
      "address_range_regwen",
      "address_range_valid",
      "inbound_base_address",
      "inbound_limit_address",
      "inbound_write_ptr",
      "outbound_read_ptr",
      "outbound_base_address",
      "outbound_limit_address",
      "doe_intr_msg_addr",
      "doe_intr_msg_data":; // Do nothing

      default: `dv_fatal($sformatf("Core register '%s' write not modeled", csr.get_name()))
    endcase
  end else if (csr && data_phase_read) begin
    bit do_read_check = 1'b1;

    case (csr.get_name())
      "inbound_write_ptr": begin
        // Update prediction based upon observed traffic to SRAM.
        void'(ral.inbound_write_ptr.predict(.value(m_ibmbx_ptr), .kind(UVM_PREDICT_READ)));
      end
      "outbound_read_ptr": begin
        // Update prediction based upon observed traffic from SRAM.
        void'(ral.outbound_read_ptr.predict(.value(m_obmbx_ptr), .kind(UVM_PREDICT_READ)));
      end
      "outbound_object_size": begin
        // Update prediction based upon observed traffic from SRAM.
        void'(ral.outbound_object_size.predict(.value(m_obdwcnt), .kind(UVM_PREDICT_READ)));
      end

      "status": begin
        // Our expectation of the `busy` indicator.
        void'(ral.status.busy.predict(.value(m_mbx_busy), .kind(UVM_PREDICT_READ)));
        // The other fields are aliases of the SoC-side DOE status and enables
        if (m_core_status_rd_exp.exists(item.d_source)) begin
          bit [2:0] exp = m_core_status_rd_exp[item.d_source];

          `DV_CHECK_EQ(get_field_val(ral.status.sys_intr_state, item.d_data), exp[0])
          `DV_CHECK_EQ(get_field_val(ral.status.sys_intr_enable, item.d_data), exp[1])
          `DV_CHECK_EQ(get_field_val(ral.status.sys_async_enable, item.d_data), exp[2])
          m_core_status_rd_exp.delete(item.d_source);
        end
        if (cfg.en_cov) begin
          // Collect coverage for the observed DUT status indicators.
          cov.rot_status_cg.sample(
            .busy(get_field_val(ral.status.busy, item.d_data)),
            .sys_intr_state(get_field_val(ral.status.sys_intr_state, item.d_data)),
            .sys_intr_enable(get_field_val(ral.status.sys_intr_enable, item.d_data)),
            .sys_async_enable(get_field_val(ral.status.sys_async_enable, item.d_data)));
        end
        // TODO: the scoreboard cannot check busy yet
        do_read_check = 1'b0;
      end

      "intr_state": begin
        // TODO: Presently the scoreboard is not up to the task of predicting interrupts.
        do_read_check = 1'b0;

        if (cfg.en_cov) begin
          uvm_reg_data_t intr_enable = `gmv(ral.intr_enable);
          uvm_reg_data_t intr_state = item.d_data;
          foreach (item.d_data[i]) begin
            cov.intr_cg.sample(i, intr_enable[i], intr_state[i]);
            cov.intr_pins_cg.sample(i, cfg.intr_vif.pins[i]);
          end
        end
      end

      // These registers do not require any further modeling.
      "alert_test",
      "intr_enable",
      "intr_test",
      "control",
      "address_range_regwen",
      "address_range_valid",
      "inbound_base_address",
      "inbound_limit_address",
      "outbound_base_address",
      "outbound_limit_address":; // Do nothing

      // These registers are aliases of the SoC-side registers; they form a Read Only channel
      // from the SoC side. They have no direct input on the DUT internals or its ports, but are
      // instead intended to be used by firmware via another channel.
      "doe_intr_msg_addr": begin
        uvm_reg_data_t addr = item.d_data;
        // We cannot readily predict this value with accurate timing.
        do_read_check = 1'b0;
        if (cfg.en_cov) begin
          // Collect coverage to be sure that we have seen each of the bits in each of its two
          // possible states.
          foreach (addr[i]) cov.doe_intr_msg_addr_cg.sample(i, addr[i]);
        end
      end
      "doe_intr_msg_data": begin
        uvm_reg_data_t data = item.d_data;
        // We cannot readily predict this value with accurate timing.
        do_read_check = 1'b0;
        if (cfg.en_cov) begin
          foreach (data[i]) cov.doe_intr_msg_data_cg.sample(i, data[i]);
        end
      end
      default: `dv_fatal($sformatf("Core register '%s' read not modeled", csr.get_name()))
    endcase

    if (do_read_check) begin
      // Check read data returned by DUT against the mirrored value.
      `DV_CHECK_EQ(item.d_data, `gmv(csr),
                   $sformatf("Core register '%s' does not have expected value", csr.get_name()))
    end
    void'(csr.predict(.value(item.d_data), .kind(UVM_PREDICT_READ)));
  end

  `uvm_info(`gfn, "process_tl_mbx_core_access -- End", UVM_DEBUG)
endfunction : process_tl_mbx_core_access

function void mbx_scoreboard::process_tl_mbx_soc_access(tl_seq_item item, tl_channels_e channel);
  uvm_reg csr;
  bit     write           = item.is_write();
  uvm_reg_addr_t csr_addr = m_mbx_soc_ral.get_word_aligned_addr(item.a_addr);
  bit addr_phase_read   = (!write && channel == AddrChannel);
  bit addr_phase_write  = (write && channel == AddrChannel);
  bit data_phase_read   = (!write && channel == DataChannel);

  `uvm_info(`gfn, "process_tl_mbx_soc_access -- Start", UVM_DEBUG)
  csr = m_mbx_soc_ral.default_map.get_reg_by_offset(csr_addr);

  // The read data is taken when the address is accepted
  if ((csr != null) && addr_phase_read && csr.get_name() == "soc_status") begin
    m_soc_status_rd_exp[item.a_source] = doe_intr_exp();
  end
  if (!csr && addr_phase_read) begin
    uvm_mem mem = m_mbx_soc_ral.default_map.get_mem_by_offset(csr_addr);

    if (mem != null && mem.get_name() == "rdata") begin
      m_rdata_rd_exp[item.a_source] = rdata_exp();
    end
  end

  // Note: WDATA and RDATA memory windows exist on the SoC TL-UL interface, and these are not
  //       regular CSRs, so `csr` will be null.

  if (addr_phase_write) begin
    if (csr) begin
      `uvm_info(`gfn, $sformatf("SoC register '%s' write 0x%x", csr.get_name(), item.a_data),
                UVM_MEDIUM)

      // If incoming access is a write to a valid CSR, then make updates right away.
      void'(csr.predict(.value(item.a_data), .kind(UVM_PREDICT_WRITE), .be(item.a_mask)));

      case (csr.get_name())
        "soc_control": begin
          // Abort requests.
          if (get_field_val(m_mbx_soc_ral.soc_control.abort, item.a_data)) begin
            m_sys_abort_time      = $realtime;
            m_sys_abort_from_idle = !m_mbx_ready && !m_mbx_error && !m_mbx_abort;
            mbx_deactivate();
            m_mbx_abort = 1'b1;
            doe_intr_event(DoeIntrSysAbort);
          end
          doe_en_write(
              {1'(get_field_val(m_mbx_soc_ral.soc_control.doe_async_msg_en, item.a_data)),
               1'(get_field_val(m_mbx_soc_ral.soc_control.doe_intr_en, item.a_data))});
          // Go bit notifies the RoT side that there is a message available.
          if (get_field_val(m_mbx_soc_ral.soc_control.go, item.a_data)) begin
            // Note that the Inbound mailbox (SoC -> RoT) is already active at this point and
            // will have written (most of) the request into the mailbox SRAM.
            m_mbx_busy = 1'b1;
            // Set the initial expectation of the Outbox read pointer.
            m_obmbx_ptr = `gmv(ral.outbound_base_address);

            if (cfg.en_cov) begin
              cov.mem_range_cg.sample(`gmv(ral.inbound_base_address),
                                      `gmv(ral.outbound_base_address));
            end
          end
          if (cfg.en_cov) begin
            // Collect coverage on stimulation of SOC_CONTROL bits.
            cov.soc_control_cg.sample(
              .abort(get_field_val(m_mbx_soc_ral.soc_control.abort, item.a_data)),
              .doe_intr_en(get_field_val(m_mbx_soc_ral.soc_control.doe_intr_en, item.a_data)),
              .doe_async_msg_en(get_field_val(m_mbx_soc_ral.soc_control.doe_async_msg_en,
                                              item.a_data)),
              .go(get_field_val(m_mbx_soc_ral.soc_control.go, item.a_data)));
          end
        end

        "soc_status": begin
          if (get_field_val(m_mbx_soc_ral.soc_status.doe_intr_status, item.a_data)) begin
            doe_intr_event(DoeIntrClear);
          end
        end

        // These registers do not require any further modeling.
        "soc_doe_intr_msg_addr",
        "soc_doe_intr_msg_data":; // Do nothing

        default: `dv_fatal($sformatf("SoC register '%s' write not modeled", csr.get_name()))
      endcase
    end else begin
      // DUT has two memory windows on the SoC TL-UL:
      // - WDATA transfers the request from the SoC to the RoT.
      // - RDATA retrieves the response from the RoT.
      uvm_mem mem = m_mbx_soc_ral.default_map.get_mem_by_offset(csr_addr);
      case (mem.get_name())
        "wdata": begin
          `uvm_info(`gfn, $sformatf("WDATA write of 0x%0x (Inbox [0x%0x,0x%0x] wdata_ptr 0x%0x",
                                    item.a_data, `gmv(ral.inbound_base_address),
                                    `gmv(ral.inbound_limit_address), m_ib_wdata_ptr),
                    UVM_MEDIUM)
          // Set the initial expectation of the Inbox write pointer.
          if (m_ibmbx_start) begin
            m_ibmbx_start = 1'b0;
            // Any write left from the previous request has happened or been dropped by now
            m_ib_inflight_valid = 1'b0;
            // Expected address for memory traffic.
            m_ibmbx_ptr = `gmv(ral.inbound_base_address);
            // Expected address at which WDATA would be written, if deemed valid.
            m_ib_wdata_ptr = m_ibmbx_ptr;
          end
          if (m_ib_wdata_ptr <= `gmv(ral.inbound_limit_address)) begin
            // Append this data word to the request.
            m_ib_data_q.push_back(item.a_data);
            m_ib_wdata_time = $realtime;
            m_ib_wdata_ptr += 4;
          end else begin
            // Raise an Inbound mailbox overflow error. Once the mailbox is in error or aborting,
            // further writes raise nothing. A WDATA write reaches the inbound mailbox through a
            // register, so the error follows one clock edge later.
            if (!m_mbx_error && !m_mbx_abort) begin
              fork
                begin
                  cfg.clk_rst_vif.wait_clks(1);
                  if (cfg.clk_rst_vif.rst_n) begin
                    doe_intr_event(DoeIntrSet);
                  end
                end
              join_none
            end
            m_mbx_error = 1'b1;
          end
        end
        "rdata": begin
          // Writing to RDATA pops the most recent data word from the Outbox.
          if (m_ob_data_q.size() > 0) begin
            `uvm_info(`gfn, "RDATA write, popping DWORD", UVM_MEDIUM)
            rdata_change();
            void'(m_ob_data_q.pop_front());
          end
          // Update our expectation of whether the mailbox is busy. The response is complete once
          // its last word has been fetched from the SRAM and acknowledged; the queue also runs
          // empty between words.
          if (!m_ob_data_q.size() && m_obdwcnt == 0) begin
            m_mbx_busy = 1'b0;
            m_mbx_ready = 1'b0;
            // Starting a new request on the Inbound side.
            m_ibmbx_start = 1'b1;
          end
        end
        default: `dv_fatal($sformatf("SoC memory '%s' write not handled", mem.get_name()))
      endcase
    end
  end else if (data_phase_read) begin
    if (csr) begin
      bit do_read_check = 1'b1;

      case (csr.get_name())
        "soc_status": begin
          void'(m_mbx_soc_ral.soc_status.busy.predict(.value(m_mbx_busy),
                                                      .kind(UVM_PREDICT_READ)));
          if (m_soc_status_rd_exp.exists(item.d_source)) begin
            `DV_CHECK_EQ(get_field_val(m_mbx_soc_ral.soc_status.doe_intr_status, item.d_data),
                         m_soc_status_rd_exp[item.d_source])
            m_soc_status_rd_exp.delete(item.d_source);
          end
          void'(m_mbx_soc_ral.soc_status.error.predict(.value(m_mbx_error),
                                                       .kind(UVM_PREDICT_READ)));
          void'(m_mbx_soc_ral.soc_status.doe_async_msg_status.predict(.value(m_mbx_async_msg),
                                                                      .kind(UVM_PREDICT_READ)));
          void'(m_mbx_soc_ral.soc_status.ready.predict(.value(m_mbx_ready),
                                                       .kind(UVM_PREDICT_READ)));
          if (cfg.en_cov) begin
            // Collect coverage for the observed DUT status indicators.
            cov.soc_status_cg.sample(
              .busy(get_field_val(m_mbx_soc_ral.soc_status.busy, item.d_data)),
              .doe_intr_status(get_field_val(m_mbx_soc_ral.soc_status.doe_intr_status,
                                             item.d_data)),
              .error(get_field_val(m_mbx_soc_ral.soc_status.error, item.d_data)),
              .doe_async_msg_status(get_field_val(m_mbx_soc_ral.soc_status.doe_async_msg_status,
                                                  item.d_data)),
              .ready(get_field_val(m_mbx_soc_ral.soc_status.ready, item.d_data)));
          end
          // TODO: the scoreboard cannot check busy, error, doe_async_msg_status and ready yet
          do_read_check = 1'b0;
        end

        // These registers do not require any further modeling.
        "soc_control",
        "soc_doe_intr_msg_addr",
        "soc_doe_intr_msg_data":; // Do nothing

        default: `dv_fatal($sformatf("SoC register '%s' read not modeled", csr.get_name()))
      endcase

      if (do_read_check) begin
        // Check read data returned by DUT against the mirrored value.
        `DV_CHECK_EQ(item.d_data, `gmv(csr),
                     $sformatf("SoC register '%s' does not have expected value", csr.get_name()))
      end
      void'(csr.predict(.value(item.d_data), .kind(UVM_PREDICT_READ)));
    end else begin
      // DUT has two memory windows on the SoC TL-UL:
      // - WDATA transfers the request from the SoC to the RoT.
      // - RDATA retrieves the response from the RoT.
      uvm_mem mem = m_mbx_soc_ral.default_map.get_mem_by_offset(csr_addr);
      case (mem.get_name())
        "wdata": begin // Reading WDATA shall always return zero.
          `uvm_info(`gfn, $sformatf("WDATA read of 0x%0x", item.a_data), UVM_MEDIUM)
          `DV_CHECK_EQ(item.d_data, 0, "Read of WDATA returned non-zero value")
        end
        "rdata": begin
          uvm_reg_data_t exp_data = 0;

          if (m_rdata_rd_exp.exists(item.d_source)) begin
            exp_data = m_rdata_rd_exp[item.d_source];
            m_rdata_rd_exp.delete(item.d_source);
          end
          `DV_CHECK_EQ(item.d_data, exp_data, "RDATA read data mismatched")
        end
        default: `dv_fatal($sformatf("SoC memory '%s' read not handled", mem.get_name()))
      endcase
    end
  end
  `uvm_info(`gfn, "process_tl_mbx_soc_access -- End", UVM_DEBUG)
endfunction : process_tl_mbx_soc_access

function void mbx_scoreboard::process_tl_mbx_mem_access(tl_seq_item item, tl_channels_e channel);
  bit write             = item.is_write();
  bit addr_phase_read   = (!write && channel == AddrChannel);
  bit addr_phase_write  = (write && channel == AddrChannel);
  bit data_phase_read   = (!write && channel == DataChannel);
  bit data_phase_write  = (write && channel == DataChannel);

  if (!cfg.en_scb) begin
    return;
  end

  `uvm_info(`gfn, "process_tl_mbx_mem_access -- Start", UVM_DEBUG)
  if (addr_phase_read || addr_phase_write) begin
    // Check for integrity error on Address
    void'(item.is_a_chan_intg_ok(.throw_error(1)));

    // Check the transaction is full 4B access
    `DV_CHECK_EQ(((item.a_size == 2) && (item.a_mask == '1)), 1,
       $sformatf("Incorrect a_size(%0d) or a_mask('b%0b)", item.a_size, item.a_mask))

    if (addr_phase_read) begin
      m_sram_rd_outstanding++;
      // A FW reset in the same cycle also makes this read stale, unless its response came first
      if (m_fw_reset_time == $realtime && m_sram_rd_outstanding > 0) begin
        m_sram_rd_stale++;
      end
    end

    // Check the addresses are generated between the configured limits only
    if (addr_phase_write) begin
      bit is_addr_match;

      // Check if address is within IB Mailbox SRAM range
      is_addr_match = (item.a_addr >= ral.inbound_base_address.get()) &&
                      (item.a_addr <= ral.inbound_limit_address.get());
      `DV_CHECK_EQ(is_addr_match, 1,
        $sformatf("Address('h%0h) doesn't match any of inbound mailbox address ranges",
        item.a_addr))

      // Check if the SRAM write is expected or not
      if (!m_ib_data_q.size() && m_ib_inflight_valid &&
          (!m_ib_inflight_fw_reset || m_ib_inflight_time == $realtime)) begin
        m_ib_data_q.push_back(m_ib_inflight_data);
        m_ib_inflight_valid = 1'b0;
      end
      `DV_CHECK_NE(m_ib_data_q.size(), 0, "No write data in WDATA register")

      // Check if the SRAM write address is correct.
      `DV_CHECK_EQ(item.a_addr, m_ibmbx_ptr, "Incorrect address seen on the write to SRAM")
      m_ibmbx_ptr += 4;

      // Check if the data written matches with the data written to WDATA.
      `DV_CHECK_EQ(item.a_data, m_ib_data_q[0],
        "Bus data doesn't match with data written to WDATA")
      void'(m_ib_data_q.pop_front());
    end
  end else if (data_phase_read) begin
    bit is_addr_match;

    m_sram_rd_outstanding--;
    if (m_sram_rd_stale) begin
      m_sram_rd_stale--;
      `uvm_info(`gfn, "Ignoring the response to an SRAM read made before a FW reset", UVM_MEDIUM)
      return;
    end
    // The mailbox also drops a response that arrives in the cycle of a FW reset
    if (m_fw_reset_time == $realtime) begin
      `uvm_info(`gfn, "Ignoring an SRAM response in the cycle of a FW reset", UVM_MEDIUM)
      return;
    end

    // Check if address is within OB Mailbox SRAM range
    is_addr_match = (item.a_addr >= ral.outbound_base_address.get()) &&
                    (item.a_addr <= ral.outbound_limit_address.get());
    `DV_CHECK_EQ(is_addr_match, 1,
      $sformatf("Address('h%0h) out of outbound mailbox address ranges",  item.a_addr))

    // No read should occur when obdwcnt is '0'
    `DV_CHECK_NE(m_obdwcnt, 0, "Illegal read from memory when obdwcnt is 0")

    // Check if the SRAM read address is correct.
    `DV_CHECK_EQ(item.a_addr, m_obmbx_ptr, "Incorrect address seen on the read to SRAM")

    // An error or an abort that arrived while the read was under way leaves the outbound
    // mailbox not ready, so the word must not reach RDATA
    if (!m_mbx_error && !m_mbx_abort) begin
      `uvm_info(`gfn, $sformatf("Added data 'h%0h to m_ob_data_q", item.d_data), UVM_LOW)
      rdata_change();
      m_ob_data_q.push_back(item.d_data);

      // The first word of a response makes the outbound mailbox ready
      if (!m_mbx_ready) begin
        doe_intr_event(DoeIntrReady);
      end
      m_mbx_ready = 1'b1;
    end else if (m_mbx_abort && m_sys_abort_time == $realtime && m_sys_abort_from_idle) begin
      // A SoC abort on the same clock edge overrules the first word of a response, and
      // doe_intr_event flags the pair whether the abort was processed before or after this word
      doe_intr_event(DoeIntrReady);
    end

    // Update Outbound reader state.
    m_obmbx_ptr += 4;
    m_obdwcnt--;
    m_sram_rsp_time = $realtime;
  end
  `uvm_info(`gfn, "process_tl_mbx_mem_access -- End", UVM_DEBUG)
endfunction : process_tl_mbx_mem_access

function void mbx_scoreboard::reset(string kind = "HARD");
  super.reset(kind);
  // reset local fifos queues and variables
  m_ib_data_q.delete();
  m_ob_data_q.delete();
  m_ibmbx_ptr = 0;
  m_obmbx_ptr = 0;
  m_obdwcnt = 0;
  m_mbx_busy = 1'b0;
  m_mbx_error = 1'b0;
  m_mbx_ready = 1'b0;
  m_mbx_abort = 1'b0;
  m_mbx_async_msg = 1'b0;
  m_ibmbx_start = 1'b1;
  exp_mbx_core_irq = 0;
  // A reset clears DOE_INTR_STATUS, the enables and the pins
  m_doe_intr_step_time = $realtime;
  m_doe_intr_before_step = 1'b0;
  m_doe_intr_step_events.delete();
  m_sys_abort_from_idle = 1'b0;
  m_doe_en_before = '0;
  m_doe_en = '0;
  m_core_status_rd_exp.delete();
  m_soc_status_rd_exp.delete();
  m_doe_intr_state = 1'b0;
  m_doe_intr_enabled = 1'b0;
  m_ib_inflight_valid = 1'b0;
  m_sram_rd_outstanding = 0;
  m_sram_rd_stale = 0;
  m_rdata_before = '0;
  m_rdata_time = $realtime;
  m_rdata_rd_exp.delete();
endfunction : reset

function void mbx_scoreboard::check_phase(uvm_phase phase);
  super.check_phase(phase);
  // post test checks - ensure that all local fifos and queues are empty
  if(m_ib_data_q.size() > 0) begin
    `uvm_error(`gfn, $sformatf("m_ib_data_q is not empty(%0d)", m_ib_data_q.size()))
  end
  if(m_ob_data_q.size() > 0) begin
    `uvm_error(`gfn, $sformatf("m_ob_data_q is not empty(%0d)", m_ob_data_q.size()))
  end
  if(exp_mbx_core_irq_q.size() > 0) begin
    `uvm_error(`gfn, $sformatf("exp_mbx_core_irq_q is not empty(%0d)", exp_mbx_core_irq_q.size()))
  end
endfunction : check_phase
