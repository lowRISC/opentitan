// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

`uvm_analysis_imp_decl(_core_a_chan)
`uvm_analysis_imp_decl(_core_d_chan)
`uvm_analysis_imp_decl(_soc_a_chan)
`uvm_analysis_imp_decl(_soc_d_chan)
`uvm_analysis_imp_decl(_sram_a_chan)
`uvm_analysis_imp_decl(_sram_d_chan)

// Reference model of the mailbox. It takes the traffic of the three TL-UL ports from their
// monitors, predicts the register models of both register interfaces, including the fields that
// hardware changes, and publishes what it expects of each register read and SRAM access for the
// scoreboard to compare.
class mbx_predictor extends uvm_component;
  `uvm_component_utils(mbx_predictor)

  // The environment configuration, which the scoreboard hands over
  mbx_env_cfg cfg;

  // The register models of the core and SoC interfaces
  mbx_core_reg_block ral;
  mbx_soc_reg_block  m_mbx_soc_ral;

  // The A and D channel items of the core, SoC and SRAM ports
  uvm_analysis_imp_core_a_chan #(tl_seq_item, mbx_predictor) m_core_a_chan_imp;
  uvm_analysis_imp_core_d_chan #(tl_seq_item, mbx_predictor) m_core_d_chan_imp;
  uvm_analysis_imp_soc_a_chan  #(tl_seq_item, mbx_predictor) m_soc_a_chan_imp;
  uvm_analysis_imp_soc_d_chan  #(tl_seq_item, mbx_predictor) m_soc_d_chan_imp;
  uvm_analysis_imp_sram_a_chan #(tl_seq_item, mbx_predictor) m_sram_a_chan_imp;
  uvm_analysis_imp_sram_d_chan #(tl_seq_item, mbx_predictor) m_sram_d_chan_imp;

  // What the predictor expects of each register or window read and of each SRAM access
  uvm_analysis_port #(mbx_read_exp_t) m_read_exp_port;
  uvm_analysis_port #(mbx_sram_exp_t) m_sram_exp_port;

  // Each register access that the model takes, for the coverage model
  uvm_analysis_port #(mbx_reg_access_t) m_reg_access_port;

  // A description of each event that the model cannot predict, since the specification does not
  // give its outcome or does not allow it, for the scoreboard to report
  uvm_analysis_port #(string) m_unspecified_port;

  // Expected Inbound write and Outbound read addresses.
  bit [top_pkg::TL_AW-1:0] m_ibmbx_ptr;
  bit [top_pkg::TL_AW-1:0] m_obmbx_ptr;
  // Expected destination address for WDATA write.
  bit [top_pkg::TL_AW-1:0] m_ib_wdata_ptr;
  // Count of Outbound response words.
  bit [10:0] m_obdwcnt;

  // The two pointers and the count as they were before m_ptrs_time, the latest time step in which
  // one of them changed. A register read or an SRAM read accepted in that time step sees them.
  local bit [top_pkg::TL_AW-1:0] m_ibmbx_ptr_before;
  local bit [top_pkg::TL_AW-1:0] m_obmbx_ptr_before;
  local bit [10:0]               m_obdwcnt_before;
  local realtime                 m_ptrs_time;

  // State of the mailbox that the data checks follow: an object is ready to read, an error or a SoC
  // abort has stopped the transfer, and the requester has presented the request with GO.
  bit       m_mbx_ready = 1'b0;
  bit       m_mbx_error = 1'b0;
  bit       m_mbx_abort = 1'b0;
  local bit m_ib_presented;
  // The firmware has declared the address ranges valid
  local bit m_range_valid;
  // The request was presented with GO while some of its DWORDs were still on their way to the
  // SRAM. The mailbox raises mbx_ready on the clock edge after the SRAM acknowledges the last of
  // them, so that the firmware finds the whole request in memory.
  local bit m_ib_ready_irq_pending;
  // Time step in which the model raised mbx_ready for a request whose last write the SRAM had
  // acknowledged. An abort, an error or a FW reset on that clock edge takes priority, and since the
  // monitors report the events of one edge in any order, it withdraws the interrupt again.
  local realtime m_ib_ready_irq_time = -1;
  // Time step of the latest GO that presented a request
  local realtime m_go_time = -1;
  // Time step of the latest SoC abort. A FW reset on the same clock edge takes priority over the
  // abort, and the abort over an error or an asynchronous message.
  local realtime m_sys_abort_time = -1;
  // Time step of the latest error, SoC abort or FW reset that stopped the transfer, and whether
  // the mailbox then held the last DWORD of a response, ready to be acknowledged
  local realtime m_deactivate_time = -1;
  local bit      m_deact_final_word;
  // Time step and value of the latest INTR_TEST write, and of the latest W1C write of INTR_STATE.
  // The bits that they set or clear stay so when an event of the same clock edge is withdrawn.
  local realtime             m_intr_test_time = -1;
  local bit [MbxCoreError:0] m_intr_test_bits;
  local realtime             m_intr_w1c_time  = -1;
  local bit [MbxCoreError:0] m_intr_w1c_bits;
  // Time step of the latest OUTBOUND_OBJECT_SIZE write, which wins over a read grant of the same
  // clock edge
  local realtime m_obsize_write_time = -1;
  // SOC_DOE_INTR_MSG_ADDR and SOC_DOE_INTR_MSG_DATA before m_doe_msg_time, the latest time step in
  // which the SoC wrote one of them. DOE_INTR_MSG_ADDR and DOE_INTR_MSG_DATA show them.
  local bit [top_pkg::TL_DW-1:0] m_doe_msg_addr_before;
  local bit [top_pkg::TL_DW-1:0] m_doe_msg_data_before;
  local realtime                 m_doe_msg_time = -1;
  // Time step in which the first word of a response made the outbound mailbox ready. An RDATA
  // write on that clock edge still sees READY clear and has no effect.
  local realtime m_ob_ready_time = -1;
  // SRAM writes with no response yet, and the time step of the latest write response. When the
  // SRAM responds in the same cycle as it accepts a write, the monitor reports the response first,
  // so the count drops below zero until the write itself is reported.
  local int      m_sram_wr_outstanding;
  local realtime m_sram_wr_rsp_time;
  // Time step of the latest SRAM read response, including the ones that the mailbox drops. The
  // mailbox counts its outstanding reads and writes together.
  local realtime m_sram_rd_rsp_time;

  // A status field or an interrupt bit as a register read or an output sees it. When two events of
  // one clock edge disagree on its value, the set wins if set_wins, the clear otherwise, unless one
  // of them overrules the other events of that clock edge and writes with field_force. A W1C
  // write of an interrupt bit wins over its event, since reggen gives software the precedence on an
  // RW1C register. The programmer's guide lists what each other event does on the clock edge of a
  // FW reset, an error or a SoC abort.
  typedef struct {
    realtime t;          // Time step of the latest event that wrote the field
    bit      old_value;  // Value before that time step
    bit      new_value;  // Value after it
    bit      set_wins;   // A set wins over a clear on the same clock edge
  } timed_field_t;

  // SOC_STATUS fields. STATUS.BUSY on the RoT side shows the same busy bit.
  local timed_field_t m_busy;
  local timed_field_t m_ready;
  local timed_field_t m_error;
  local timed_field_t m_async_msg;

  // CONTROL.ABORT, which reads 1 from a SoC abort until the firmware acknowledges it
  local timed_field_t m_abort_latch;

  // Whether OUTBOUND_READ_PTR holds a defined value, from the first SRAM read of a response until
  // the transfer ends, and the time step of the latest start or end of a request or a response.
  // Between transfers the specification leaves both pointers undefined, so a read of them is not
  // checked. A read accepted in a time step where a transfer starts or ends sees the pointer as it
  // was before. INBOUND_WRITE_PTR is defined from the first DWORD of a request until it ends. A
  // SoC abort, a FW reset or an error ends both (programmer's guide). The size write that starts a
  // response loads OUTBOUND_READ_PTR (OUTBOUND_READ_PTR). The specification does not say on which
  // clock edge, so the model takes the first SRAM read of the response as its start.
  local bit      m_ob_ptr_defined;
  local realtime m_ptr_def_time = -1;
  // Whether each pointer was defined before m_ptr_def_time
  local bit m_ib_ptr_def_before;
  local bit m_ob_ptr_def_before;

  // INTR_STATE and INTR_ENABLE on the RoT side, indexed by mbx_core_intr_e
  local timed_field_t m_intr_state[MbxCoreError + 1];
  local timed_field_t m_intr_enable[MbxCoreError + 1];

  // The next WDATA word starts a new request
  bit m_ibmbx_start = 1'b1;
  bit [top_pkg::TL_DW-1:0] m_ib_data_q[$]; // Inbound data (request to RoT).
  bit [top_pkg::TL_DW-1:0] m_ob_data_q[$]; // Outbound data (response from RoT).

  // Time step in which the last request word was accepted from WDATA
  local realtime m_ib_wdata_time;

  // The latest write to WDATA and its time step, whether or not the request took the word
  local bit [top_pkg::TL_DW-1:0] m_last_wdata;
  local realtime                 m_last_wdata_time;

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

  // The word RDATA held before m_rdata_time, the latest time step in which it changed, and whether
  // it held one. A read accepted in that time step still returns that word.
  local bit [top_pkg::TL_DW-1:0] m_rdata_before;
  local bit                      m_rdata_before_valid;
  local realtime                 m_rdata_time;

  // The word each outstanding RDATA read should return, taken when its address was accepted and
  // indexed by a_source
  local logic [top_pkg::TL_DW-1:0] m_rdata_rd_exp[int unsigned];

  // The outstanding RDATA reads accepted with READY set before the next DWORD came back from the
  // SRAM, indexed by a_source, with the first DWORD that came back since, x until then. Such a
  // read returns that DWORD (RDATA).
  local logic [top_pkg::TL_DW-1:0] m_rdata_rd_next[int unsigned];

  // The events that change SOC_STATUS.DOE_INTR_STATUS, which doe_intr_o follows. A clear wins over
  // a set on the same clock edge (SOC_STATUS.DOE_INTR_STATUS).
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

  // The same for the status fields and interrupt bits that timed_field_t models: BUSY for STATUS,
  // {READY, ASYNC_MSG_STATUS, ERROR, BUSY} for SOC_STATUS and the INTR_STATE bits
  local bit                  m_core_busy_rd_exp[int unsigned];
  local bit [3:0]            m_soc_fields_rd_exp[int unsigned];
  local bit [MbxCoreError:0] m_intr_state_rd_exp[int unsigned];
  // {ERROR, ABORT} for CONTROL
  local bit [1:0] m_control_rd_exp[int unsigned];
  // INBOUND_WRITE_PTR or OUTBOUND_READ_PTR, with x while the pointer is undefined
  local logic [top_pkg::TL_DW-1:0] m_ptr_rd_exp[int unsigned];

  // The mirrored value of each outstanding register read on the core and SoC interfaces when its
  // address was accepted, indexed by a_source
  local uvm_reg_data_t m_core_rd_exp[int unsigned];
  local uvm_reg_data_t m_soc_rd_exp[int unsigned];

  // Standard SV/UVM methods
  extern function new(string name, uvm_component parent);
  extern function void build_phase(uvm_phase phase);
  extern task run_phase(uvm_phase phase);

  // Class specific methods

  // Take an A or D channel item from the monitor of the core, SoC or SRAM port
  extern function void write_core_a_chan(tl_seq_item item);
  extern function void write_core_d_chan(tl_seq_item item);
  extern function void write_soc_a_chan(tl_seq_item item);
  extern function void write_soc_d_chan(tl_seq_item item);
  extern function void write_sram_a_chan(tl_seq_item item);
  extern function void write_sram_d_chan(tl_seq_item item);

  // Whether the model takes an access on a register interface. The mailbox does not act on an
  // access that is a TL-UL error.
  extern local function bit takes_reg_access(tl_seq_item item, dv_base_reg_block block);

  // The value of a core interrupt pin that a sample at time t sees, which excludes any event at t
  extern function bit core_intr_pin_exp(mbx_core_intr_e intr, realtime t);

  // DOE_INTR_STATUS as seen by a register read or a sample of doe_intr_o at time t, which excludes
  // any event at t
  extern function bit doe_intr_exp(realtime t = $realtime);

  // The DOE enables as seen by a register read, the asynchronous message logic or a sample of
  // doe_intr_en_o at time t, which excludes any write at t
  extern function bit [1:0] doe_en_exp(realtime t = $realtime);

  // The request DWORDs that have not reached the SRAM, including one that an error or a SoC abort
  // left on its way there, and the response DWORDs that the requester has not acknowledged
  extern function int unsigned ib_words_pending();
  extern function int unsigned ob_words_pending();

  // Whether mbx_ready is due for a request presented with GO, once its DWORDs reach the SRAM
  extern function bit ib_ready_irq_pending();

  // Write a field as an event of the current time step does
  extern local function void field_write(ref timed_field_t f, input bit value);

  // Write a field as an event that overrules the other events of the current time step does, such
  // as a FW reset or a SoC abort
  extern local function void field_force(ref timed_field_t f, input bit value);

  // The value of a field that a read accepted at time t sees, which excludes any event at t
  extern local function bit field_exp(const ref timed_field_t f, input realtime t = $realtime);

  // Undo the event of the current time step that wrote a field
  extern local function void field_withdraw(ref timed_field_t f);

  // Set a field to value at reset, with no earlier value to see
  extern local function void field_reset(ref timed_field_t f, input bit value);

  // Bring the mirrored value of the fields that hardware changes in step with the model, in the
  // registers that no access is using
  extern local function void sync_mirrors();

  // Whether the predictor may predict the fields of a register: no access is in flight on it, and
  // no sequence has set a field to a value that it has not written yet. A sequence calls
  // csr_update() in the time step of its set(), which takes the value to write at once.
  extern local function bit mirror_free(uvm_reg csr);

  // Predict a field to the value of the model, if its mirror differs
  extern local function void sync_field(uvm_reg_field fld, uvm_reg_data_t value);

  // Clear the write-only fields of an expected register value, which read as 0
  extern local function void clear_wo_fields(ref uvm_reg_data_t exp, input uvm_reg csr);

  // Set a one-bit field of an expected register value
  extern local function void set_field_exp(ref logic [top_pkg::TL_DW-1:0] exp,
                                           input uvm_reg_field fld, input logic value);

  // Record an event that raises a core interrupt
  extern local function void core_intr_event(mbx_core_intr_e intr);

  // Withdraw an event of the current time step that raised a core interrupt. The clears and the
  // INTR_TEST sets of the same clock edge still apply.
  extern local function void core_intr_withdraw(mbx_core_intr_e intr);

  // Whether INBOUND_WRITE_PTR holds a defined value: a request has started and not ended
  extern local function bit ib_ptr_defined();

  // Note that a request or a response is about to start or end
  extern local function void ptr_def_change();

  // Whether a read of INBOUND_WRITE_PTR or OUTBOUND_READ_PTR accepted now sees a defined value
  extern local function bit ib_ptr_def_exp();
  extern local function bit ob_ptr_def_exp();

  // Note that m_ibmbx_ptr, m_obmbx_ptr or m_obdwcnt is about to change
  extern local function void ptrs_change();

  // INBOUND_WRITE_PTR, OUTBOUND_READ_PTR and OUTBOUND_OBJECT_SIZE as a register read or an SRAM
  // read accepted now sees them
  extern local function bit [top_pkg::TL_AW-1:0] ib_ptr_exp();
  extern local function bit [top_pkg::TL_AW-1:0] ob_ptr_exp();
  extern local function bit [10:0] ob_size_exp();

  // Whether every DWORD of the request so far has been written to the SRAM and every SRAM access
  // answered, with the last response on an earlier clock edge. After GO, the mailbox raises
  // mbx_ready only once no SRAM access is outstanding (theory of operation).
  extern local function bit ib_all_written();

  // Raise mbx_ready on the next clock edge for a pending request whose writes have all been
  // acknowledged
  extern local function void ib_ready_irq_when_written();

  // A SoC abort sets BUSY until the firmware acknowledges it, clears READY, ERROR and the
  // asynchronous message status, and raises mbx_abort (raise_irq) unless an abort already waits for
  // its acknowledgement (SOC_CONTROL.ABORT). A firmware error or asynchronous message on the same
  // clock edge has no effect, and sets neither its status nor DOE_INTR_STATUS.
  extern local function void sys_abort_fields(bit raise_irq);

  // An error sets ERROR, clears READY and leaves BUSY as it was, and a GO on the same clock edge is
  // ignored (programmer's guide)
  extern local function void error_fields();

  // A firmware-initiated reset ends the handling of a SoC abort and leaves the mailbox idle with
  // the address ranges as they were, whatever else happens on the same clock edge. BUSY stays set
  // only while the address ranges are not valid, and READY, ERROR, the asynchronous message status
  // and INTR_STATE clear (programmer's guide).
  extern local function void fw_reset_fields();

  // Start a request with word, which the SoC wrote to WDATA in the current time step. Used by an
  // event of the RoT side that lets the mailbox take a word of the same clock edge.
  extern local function void start_request(bit [top_pkg::TL_DW-1:0] word);

  // Record an event that changes DOE_INTR_STATUS, starting a new time step if time has moved on
  extern local function void doe_intr_event(doe_intr_event_e ev);

  // Withdraw the ev events of the current time step: a DoeIntrReady raised by an SRAM response that
  // the mailbox then dropped, or a DoeIntrSet that a SoC abort of the same clock edge drops
  extern local function void doe_intr_withdraw(doe_intr_event_e ev);

  // DOE_INTR_STATUS after the events of the latest time step
  extern local function bit doe_intr_after_step();

  // Record a write to the DOE enables in SOC_CONTROL
  extern local function void doe_en_write(bit [1:0] value);

  // Note that m_ob_data_q, and so the word RDATA holds, is about to change
  extern local function void rdata_change();

  // The word that a read of RDATA accepted now returns, and whether RDATA holds one
  extern local function bit [top_pkg::TL_DW-1:0] rdata_exp();
  extern local function bit rdata_valid_exp();

  // Mailbox becoming Idle. This can occur for a number of reasons:
  // - clearing an abort request.
  // - raising an error condition.
  // - transfer of response completed.
  // fw_reset marks a FW reset or abort acknowledgement, which also drops pending SRAM requests.
  extern function void mbx_deactivate(bit fw_reset = 1'b0);

  // Model register accesses on the RoT ('core') TL-UL bus.
  extern virtual function void process_tl_mbx_core_access(tl_seq_item item, tl_channels_e channel);

  // Model register accesses on the SoC TL-UL bus.
  extern virtual function void process_tl_mbx_soc_access(tl_seq_item item, tl_channels_e channel);

  // Model the accesses that the mailbox makes to the SRAM on its host port
  extern virtual function void process_tl_mbx_mem_access(tl_seq_item item, tl_channels_e channel);

  // Return the model to its state after a reset
  extern virtual function void reset(string kind = "HARD");
endclass : mbx_predictor


function mbx_predictor::new(string name, uvm_component parent);
  super.new(name, parent);
endfunction : new

function void mbx_predictor::build_phase(uvm_phase phase);
  super.build_phase(phase);
  ral = cfg.ral;
  `downcast(m_mbx_soc_ral, cfg.ral_models[cfg.mbx_soc_ral_name])

  m_core_a_chan_imp  = new("m_core_a_chan_imp", this);
  m_core_d_chan_imp  = new("m_core_d_chan_imp", this);
  m_soc_a_chan_imp   = new("m_soc_a_chan_imp", this);
  m_soc_d_chan_imp   = new("m_soc_d_chan_imp", this);
  m_sram_a_chan_imp  = new("m_sram_a_chan_imp", this);
  m_sram_d_chan_imp  = new("m_sram_d_chan_imp", this);
  m_read_exp_port    = new("m_read_exp_port", this);
  m_sram_exp_port    = new("m_sram_exp_port", this);
  m_reg_access_port  = new("m_reg_access_port", this);
  m_unspecified_port = new("m_unspecified_port", this);

  // A set of BUSY, ERROR or the asynchronous message status wins over a clear on the same clock
  // edge, while a clear of READY or of an interrupt bit wins over a set. A FW reset or a SoC abort
  // forces the clear of ERROR and of the asynchronous message status with field_force, and a FW
  // reset forces BUSY too (timed_field_t).
  m_busy.set_wins      = 1'b1;
  m_error.set_wins     = 1'b1;
  m_async_msg.set_wins = 1'b1;
endfunction : build_phase

task mbx_predictor::run_phase(uvm_phase phase);
  super.run_phase(phase);
  // The register model follows the model once every event of a clock edge is in. A register that
  // an access is using, which predict() must not change, follows on a later clock edge.
  forever begin
    @(negedge cfg.clk_rst_vif.clk);
    if (cfg.clk_rst_vif.rst_n) begin
      sync_mirrors();
    end
  end
endtask : run_phase

function void mbx_predictor::write_core_a_chan(tl_seq_item item);
  if (takes_reg_access(item, ral)) begin
    process_tl_mbx_core_access(item, AddrChannel);
  end
endfunction : write_core_a_chan

function void mbx_predictor::write_core_d_chan(tl_seq_item item);
  if (takes_reg_access(item, ral)) begin
    process_tl_mbx_core_access(item, DataChannel);
  end
endfunction : write_core_d_chan

function void mbx_predictor::write_soc_a_chan(tl_seq_item item);
  if (takes_reg_access(item, m_mbx_soc_ral)) begin
    process_tl_mbx_soc_access(item, AddrChannel);
  end
endfunction : write_soc_a_chan

function void mbx_predictor::write_soc_d_chan(tl_seq_item item);
  if (takes_reg_access(item, m_mbx_soc_ral)) begin
    process_tl_mbx_soc_access(item, DataChannel);
  end
endfunction : write_soc_d_chan

function void mbx_predictor::write_sram_a_chan(tl_seq_item item);
  process_tl_mbx_mem_access(item, AddrChannel);
endfunction : write_sram_a_chan

function void mbx_predictor::write_sram_d_chan(tl_seq_item item);
  process_tl_mbx_mem_access(item, DataChannel);
endfunction : write_sram_d_chan

function bit mbx_predictor::takes_reg_access(tl_seq_item item, dv_base_reg_block block);
  // cip_base_scoreboard::predict_tl_err finds the same errors, and also treats every access as one
  // while tl_mem_access_gated is set
  return !(is_tl_access_err(item, block) || cfg.tl_mem_access_gated);
endfunction : takes_reg_access

function bit mbx_predictor::core_intr_pin_exp(mbx_core_intr_e intr, realtime t);
  return field_exp(m_intr_state[intr], t) & field_exp(m_intr_enable[intr], t);
endfunction : core_intr_pin_exp

function bit mbx_predictor::doe_intr_exp(realtime t = $realtime);
  return (t <= m_doe_intr_step_time) ? m_doe_intr_before_step : doe_intr_after_step();
endfunction : doe_intr_exp

function bit [1:0] mbx_predictor::doe_en_exp(realtime t = $realtime);
  return (t <= m_doe_en_time) ? m_doe_en_before : m_doe_en;
endfunction : doe_en_exp

function int unsigned mbx_predictor::ib_words_pending();
  return m_ib_data_q.size() + (m_ib_inflight_valid && !m_ib_inflight_fw_reset);
endfunction : ib_words_pending

function int unsigned mbx_predictor::ob_words_pending();
  return m_ob_data_q.size();
endfunction : ob_words_pending

function bit mbx_predictor::ib_ready_irq_pending();
  return m_ib_ready_irq_pending;
endfunction : ib_ready_irq_pending

function void mbx_predictor::field_write(ref timed_field_t f, input bit value);
  if (f.t != $realtime) begin
    f.old_value = f.new_value;
    f.t         = $realtime;
    f.new_value = value;
  end else if (f.new_value != value) begin
    f.new_value = f.set_wins;
  end
endfunction : field_write

function void mbx_predictor::field_force(ref timed_field_t f, input bit value);
  if (f.t != $realtime) begin
    f.old_value = f.new_value;
    f.t         = $realtime;
  end
  f.new_value = value;
endfunction : field_force

function bit mbx_predictor::field_exp(const ref timed_field_t f, input realtime t = $realtime);
  return (t <= f.t) ? f.old_value : f.new_value;
endfunction : field_exp

function void mbx_predictor::field_withdraw(ref timed_field_t f);
  if (f.t == $realtime) begin
    f.new_value = f.old_value;
  end
endfunction : field_withdraw

function void mbx_predictor::field_reset(ref timed_field_t f, input bit value);
  f.t         = $realtime;
  f.old_value = value;
  f.new_value = value;
endfunction : field_reset

function void mbx_predictor::sync_mirrors();
  bit doe_intr = doe_intr_after_step();

  if (mirror_free(m_mbx_soc_ral.soc_status)) begin
    sync_field(m_mbx_soc_ral.soc_status.busy, m_busy.new_value);
    sync_field(m_mbx_soc_ral.soc_status.doe_intr_status, doe_intr);
    sync_field(m_mbx_soc_ral.soc_status.error, m_error.new_value);
    sync_field(m_mbx_soc_ral.soc_status.doe_async_msg_status, m_async_msg.new_value);
    sync_field(m_mbx_soc_ral.soc_status.ready, m_ready.new_value);
  end
  if (mirror_free(ral.status)) begin
    sync_field(ral.status.busy, m_busy.new_value);
    sync_field(ral.status.sys_intr_state, doe_intr);
    sync_field(ral.status.sys_intr_enable, m_doe_en[0]);
    sync_field(ral.status.sys_async_enable, m_doe_en[1]);
  end
  if (mirror_free(ral.intr_state)) begin
    sync_field(ral.intr_state.mbx_ready, m_intr_state[MbxCoreReady].new_value);
    sync_field(ral.intr_state.mbx_abort, m_intr_state[MbxCoreAbort].new_value);
    sync_field(ral.intr_state.mbx_error, m_intr_state[MbxCoreError].new_value);
  end
  if (mirror_free(ral.control)) begin
    sync_field(ral.control.abort, m_abort_latch.new_value);
    sync_field(ral.control.error, m_error.new_value);
  end
  if (mirror_free(ral.outbound_object_size)) begin
    sync_field(ral.outbound_object_size.cnt, m_obdwcnt);
  end
  if (mirror_free(ral.inbound_write_ptr)) begin
    sync_field(ral.inbound_write_ptr.inbound_write_ptr, m_ibmbx_ptr[top_pkg::TL_AW-1:2]);
  end
  if (mirror_free(ral.outbound_read_ptr)) begin
    sync_field(ral.outbound_read_ptr.outbound_read_ptr, m_obmbx_ptr[top_pkg::TL_AW-1:2]);
  end
  if (mirror_free(ral.doe_intr_msg_addr)) begin
    sync_field(ral.doe_intr_msg_addr.doe_intr_msg_addr, `gmv(m_mbx_soc_ral.soc_doe_intr_msg_addr));
  end
  if (mirror_free(ral.doe_intr_msg_data)) begin
    sync_field(ral.doe_intr_msg_data.doe_intr_msg_data, `gmv(m_mbx_soc_ral.soc_doe_intr_msg_data));
  end
endfunction : sync_mirrors

function bit mbx_predictor::mirror_free(uvm_reg csr);
  uvm_reg_field fields[$];

  if (csr.is_busy()) begin
    return 1'b0;
  end
  csr.get_fields(fields);
  foreach (fields[i]) begin
    if (fields[i].get() != fields[i].get_mirrored_value()) begin
      return 1'b0;
    end
  end
  return 1'b1;
endfunction : mirror_free

function void mbx_predictor::sync_field(uvm_reg_field fld, uvm_reg_data_t value);
  if (fld.get_mirrored_value() != value) begin
    void'(fld.predict(.value(value), .kind(UVM_PREDICT_DIRECT)));
  end
endfunction : sync_field

function void mbx_predictor::clear_wo_fields(ref uvm_reg_data_t exp, input uvm_reg csr);
  uvm_reg_field fields[$];

  csr.get_fields(fields);
  foreach (fields[i]) begin
    if (fields[i].get_access() == "WO") begin
      for (int unsigned b = 0; b < fields[i].get_n_bits(); b++) begin
        exp[fields[i].get_lsb_pos() + b] = 1'b0;
      end
    end
  end
endfunction : clear_wo_fields

function void mbx_predictor::set_field_exp(ref logic [top_pkg::TL_DW-1:0] exp,
                                           input uvm_reg_field fld, input logic value);
  exp[fld.get_lsb_pos()] = value;
endfunction : set_field_exp

function void mbx_predictor::core_intr_event(mbx_core_intr_e intr);
  field_write(m_intr_state[intr], 1'b1);
endfunction : core_intr_event

function void mbx_predictor::core_intr_withdraw(mbx_core_intr_e intr);
  if (m_intr_state[intr].t == $realtime) begin
    bit value = m_intr_state[intr].old_value;

    if ((m_intr_w1c_time == $realtime && m_intr_w1c_bits[intr]) ||
        m_fw_reset_time == $realtime) begin
      value = 1'b0;
    end
    if (m_intr_test_time == $realtime && m_intr_test_bits[intr]) begin
      value = 1'b1;
    end
    m_intr_state[intr].new_value = value;
  end
endfunction : core_intr_withdraw

function bit mbx_predictor::ib_ptr_defined();
  return !m_ibmbx_start && !m_mbx_error && !m_mbx_abort;
endfunction : ib_ptr_defined

function void mbx_predictor::ptr_def_change();
  if (m_ptr_def_time != $realtime) begin
    m_ib_ptr_def_before = ib_ptr_defined();
    m_ob_ptr_def_before = m_ob_ptr_defined;
    m_ptr_def_time      = $realtime;
  end
endfunction : ptr_def_change

function bit mbx_predictor::ib_ptr_def_exp();
  return (m_ptr_def_time == $realtime) ? m_ib_ptr_def_before : ib_ptr_defined();
endfunction : ib_ptr_def_exp

function bit mbx_predictor::ob_ptr_def_exp();
  return (m_ptr_def_time == $realtime) ? m_ob_ptr_def_before : m_ob_ptr_defined;
endfunction : ob_ptr_def_exp

function void mbx_predictor::ptrs_change();
  if (m_ptrs_time != $realtime) begin
    m_ibmbx_ptr_before = m_ibmbx_ptr;
    m_obmbx_ptr_before = m_obmbx_ptr;
    m_obdwcnt_before   = m_obdwcnt;
    m_ptrs_time        = $realtime;
  end
endfunction : ptrs_change

function bit [top_pkg::TL_AW-1:0] mbx_predictor::ib_ptr_exp();
  return (m_ptrs_time == $realtime) ? m_ibmbx_ptr_before : m_ibmbx_ptr;
endfunction : ib_ptr_exp

function bit [top_pkg::TL_AW-1:0] mbx_predictor::ob_ptr_exp();
  return (m_ptrs_time == $realtime) ? m_obmbx_ptr_before : m_obmbx_ptr;
endfunction : ob_ptr_exp

function bit [10:0] mbx_predictor::ob_size_exp();
  return (m_ptrs_time == $realtime) ? m_obdwcnt_before : m_obdwcnt;
endfunction : ob_size_exp

function bit mbx_predictor::ib_all_written();
  return m_ib_data_q.size() == 0 && m_sram_wr_outstanding <= 0 && m_sram_rd_outstanding <= 0 &&
         m_sram_wr_rsp_time != $realtime && m_sram_rd_rsp_time != $realtime;
endfunction : ib_all_written

function void mbx_predictor::ib_ready_irq_when_written();
  if (!m_ib_ready_irq_pending || m_ib_data_q.size() != 0 || m_sram_wr_outstanding > 0 ||
      m_sram_rd_outstanding > 0) begin
    return;
  end
  m_ib_ready_irq_pending = 1'b0;
  fork
    begin : raise_ready_irq
      cfg.clk_rst_vif.wait_clks(1);
      // A FW reset, a SoC abort, an error or a reset in the meantime withdraws the request, and
      // an SRAM access granted on the clock edge of the last response delays mbx_ready again
      if (cfg.clk_rst_vif.rst_n && m_ib_presented) begin
        if (m_ib_data_q.size() == 0 && m_sram_wr_outstanding <= 0 &&
            m_sram_rd_outstanding <= 0) begin
          core_intr_event(MbxCoreReady);
          m_ib_ready_irq_time = $realtime;
        end else begin
          m_ib_ready_irq_pending = 1'b1;
        end
      end
    end : raise_ready_irq
  join_none
endfunction : ib_ready_irq_when_written

function void mbx_predictor::sys_abort_fields(bit raise_irq);
  field_write(m_busy, 1'b1);
  field_force(m_error, 1'b0);
  field_write(m_ready, 1'b0);
  field_force(m_async_msg, 1'b0);
  field_write(m_abort_latch, 1'b1);
  doe_intr_withdraw(DoeIntrSet);
  if (raise_irq) begin
    core_intr_event(MbxCoreAbort);
  end
endfunction : sys_abort_fields

function void mbx_predictor::error_fields();
  field_write(m_error, 1'b1);
  field_write(m_ready, 1'b0);
  if (m_go_time == $realtime) begin
    field_withdraw(m_busy);
  end
endfunction : error_fields

function void mbx_predictor::fw_reset_fields();
  field_force(m_busy, !m_range_valid);
  field_write(m_ready, 1'b0);
  field_force(m_error, 1'b0);
  field_force(m_async_msg, 1'b0);
  field_write(m_abort_latch, 1'b0);
  foreach (m_intr_state[i]) begin
    field_write(m_intr_state[i], 1'b0);
  end
endfunction : fw_reset_fields

function void mbx_predictor::start_request(bit [top_pkg::TL_DW-1:0] word);
  ptr_def_change();
  ptrs_change();
  m_ibmbx_start   = 1'b0;
  m_ibmbx_ptr     = `gmv(ral.inbound_base_address);
  m_ib_wdata_ptr  = m_ibmbx_ptr + 4;
  m_ib_wdata_time = $realtime;
  m_ib_data_q.push_back(word);
endfunction : start_request

function void mbx_predictor::doe_intr_event(doe_intr_event_e ev);
  if (m_doe_intr_step_time != $realtime) begin
    m_doe_intr_before_step = doe_intr_after_step();
    m_doe_intr_step_events.delete();
    m_doe_intr_step_time   = $realtime;
  end
  m_doe_intr_step_events[ev] = 1'b1;
endfunction : doe_intr_event

function void mbx_predictor::doe_intr_withdraw(doe_intr_event_e ev);
  if (m_doe_intr_step_time == $realtime) begin
    m_doe_intr_step_events.delete(ev);
  end
endfunction : doe_intr_withdraw

function bit mbx_predictor::doe_intr_after_step();
  // A clear, by a W1C or a FW reset, wins over a set (SOC_STATUS.DOE_INTR_STATUS, programmer's
  // guide)
  if (m_doe_intr_step_events.exists(DoeIntrClear)) begin
    return 1'b0;
  end
  // A first DWORD of a response that returns on the clock edge of a SoC abort does not set
  // DOE_INTR_STATUS (programmer's guide)
  return m_doe_intr_before_step || m_doe_intr_step_events.exists(DoeIntrSet) ||
         (m_doe_intr_step_events.exists(DoeIntrReady) &&
          !m_doe_intr_step_events.exists(DoeIntrSysAbort));
endfunction : doe_intr_after_step

function void mbx_predictor::doe_en_write(bit [1:0] value);
  // The SoC port accepts at most one write per clock edge
  if (m_doe_en_time == $realtime) begin
    `uvm_fatal("doe_en_write", $sformatf("Two SOC_CONTROL writes at %0t", $realtime))
  end
  m_doe_en_before = m_doe_en;
  m_doe_en_time   = $realtime;
  m_doe_en        = value;
endfunction : doe_en_write

function void mbx_predictor::rdata_change();
  if (m_rdata_time != $realtime) begin
    m_rdata_before       = (m_ob_data_q.size() > 0) ? m_ob_data_q[0] : '0;
    m_rdata_before_valid = m_ob_data_q.size() > 0;
    m_rdata_time         = $realtime;
  end
endfunction : rdata_change

function bit [top_pkg::TL_DW-1:0] mbx_predictor::rdata_exp();
  if (m_rdata_time == $realtime) begin
    return m_rdata_before;
  end
  return (m_ob_data_q.size() > 0) ? m_ob_data_q[0] : '0;
endfunction : rdata_exp

function bit mbx_predictor::rdata_valid_exp();
  return (m_rdata_time == $realtime) ? m_rdata_before_valid : m_ob_data_q.size() > 0;
endfunction : rdata_valid_exp

function void mbx_predictor::mbx_deactivate(bit fw_reset = 1'b0);
  if (m_deactivate_time != $realtime) begin
    m_deact_final_word = m_mbx_ready && m_ob_ready_time != $realtime && m_ob_data_q.size() == 1;
  end
  m_deactivate_time = $realtime;
  ptr_def_change();
  m_ob_ptr_defined  = 1'b0;
  if (m_ib_ready_irq_time == $realtime) begin
    core_intr_withdraw(MbxCoreReady);
    m_ib_ready_irq_time = -1;
  end
  // A FW reset drops a request word on its way to the SRAM unless the bus has accepted it
  // (programmer's guide), while an error or a SoC abort still sends it to the SRAM (theory of
  // operation).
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
  m_ib_presented         = 1'b0;
  m_ib_ready_irq_pending = 1'b0;
  m_mbx_ready            = 1'b0;
  m_mbx_error            = 1'b0;
  m_mbx_abort            = 1'b0;
  m_ibmbx_start          = 1'b1;
  rdata_change();
  m_ib_data_q.delete();
  m_ob_data_q.delete();
endfunction : mbx_deactivate

function void mbx_predictor::process_tl_mbx_core_access(tl_seq_item item, tl_channels_e channel);
  uvm_reg        csr;
  bit            write            = item.is_write();
  uvm_reg_addr_t csr_addr         = ral.get_word_aligned_addr(item.a_addr);
  bit            addr_phase_read  = (!write && channel == AddrChannel);
  bit            addr_phase_write = (write && channel == AddrChannel);
  bit            data_phase_read  = (!write && channel == DataChannel);

  `uvm_info(`gfn, "process_tl_mbx_core_access -- Start", UVM_DEBUG)
  csr = ral.default_map.get_reg_by_offset(csr_addr);

  // The read data is taken when the address is accepted. A field that hardware changes takes the
  // value of the model, which the mirror catches up with on the falling edge.
  if ((csr != null) && addr_phase_read) begin
    uvm_reg_data_t exp = `gmv(csr);

    case (csr.get_name())
      "inbound_write_ptr": begin
        m_ptr_rd_exp[item.a_source] = ib_ptr_def_exp() ? ib_ptr_exp() : 'x;
      end
      "outbound_read_ptr": begin
        m_ptr_rd_exp[item.a_source] = ob_ptr_def_exp() ? ob_ptr_exp() : 'x;
      end
      "outbound_object_size": begin
        exp = ob_size_exp();
      end
      "control": begin
        m_control_rd_exp[item.a_source] = {field_exp(m_error), field_exp(m_abort_latch)};
      end
      "doe_intr_msg_addr": begin
        exp = (m_doe_msg_time == $realtime) ? m_doe_msg_addr_before :
                                              `gmv(m_mbx_soc_ral.soc_doe_intr_msg_addr);
      end
      "doe_intr_msg_data": begin
        exp = (m_doe_msg_time == $realtime) ? m_doe_msg_data_before :
                                              `gmv(m_mbx_soc_ral.soc_doe_intr_msg_data);
      end
      default: ;
    endcase
    m_core_rd_exp[item.a_source] = exp;
  end
  if ((csr != null) && addr_phase_read && csr.get_name() == "status") begin
    m_core_status_rd_exp[item.a_source] = {doe_en_exp(), doe_intr_exp()};
    m_core_busy_rd_exp[item.a_source]   = field_exp(m_busy);
  end
  if ((csr != null) && addr_phase_read && csr.get_name() == "intr_state") begin
    bit [MbxCoreError:0] exp;

    foreach (m_intr_state[i]) begin
      exp[i] = field_exp(m_intr_state[i]);
    end
    m_intr_state_rd_exp[item.a_source] = exp;
  end

  if (csr && addr_phase_write) begin
    // `ADDRESS_RANGE_REGWEN` locks the address-related registers on the RoT side,
    // ADDRESS_RANGE_VALID included, and a write to a locked register has no effect
    bit locked = prim_mubi_pkg::MuBi4True != `gmv(ral.address_range_regwen) &&
                 ral.address_range_regwen.locks_reg_or_fld(csr);

    `uvm_info(`gfn, $sformatf("Core register '%s' write 0x%x", csr.get_name(), item.a_data),
              UVM_MEDIUM)

    if (!locked) begin
      void'(csr.predict(.value(item.a_data), .kind(UVM_PREDICT_WRITE), .be(item.a_mask)));
    end

    case (csr.get_name())
      "intr_test": begin
        uvm_reg_data_t intr_enable = `gmv(ral.intr_enable);

        m_intr_test_time = $realtime;
        m_intr_test_bits = item.a_mask[0] ? item.a_data[MbxCoreError:0] : '0;
        `uvm_info(`gfn, $sformatf("intr_test write 0x%x with enables 0x%0x", item.a_data,
                                  intr_enable), UVM_HIGH)
        // Each bit written with 1 raises its interrupt
        if (item.a_mask[0]) begin
          foreach (m_intr_state[i]) begin
            if (item.a_data[i]) begin
              core_intr_event(mbx_core_intr_e'(i));
            end
          end
        end
      end

      "intr_state": begin
        m_intr_w1c_time = $realtime;
        m_intr_w1c_bits = item.a_mask[0] ? item.a_data[MbxCoreError:0] : '0;
        // Each bit written with 1 clears its interrupt
        if (item.a_mask[0]) begin
          foreach (m_intr_state[i]) begin
            if (item.a_data[i]) begin
              field_write(m_intr_state[i], 1'b0);
            end
          end
        end
      end

      "intr_enable": begin
        if (item.a_mask[0]) begin
          foreach (m_intr_enable[i]) begin
            field_write(m_intr_enable[i], item.a_data[i]);
          end
        end
      end

      "address_range_valid": begin
        bit valid = get_field_val(ral.address_range_valid.range_valid, item.a_data);

        // BUSY reads 1 while the ranges are not valid, and declaring them valid clears it. The
        // write reaches the mailbox through a registered qe, so BUSY follows one clock edge later.
        // BUSY stays set while a SoC abort waits for its acknowledgement (programmer's guide).
        // A write during a transfer is undefined, and there the model follows the RTL: BUSY changes
        // in the same way and the transfer goes on.
        if (!locked) begin
          // The outcome of a WDATA write accepted on the clock edge that declares the ranges valid
          // is implementation-defined (WDATA). The model follows the RTL, where the write starts a
          // request. If its item came first, the model dropped the word and takes it here.
          if (valid && !m_range_valid && m_last_wdata_time == $realtime && m_ibmbx_start &&
              !m_mbx_error && !m_mbx_abort) begin
            // Any write left from the previous request has happened or been dropped by now
            m_ib_inflight_valid = 1'b0;
            start_request(m_last_wdata);
          end
          fork
            begin : range_valid_busy
              cfg.clk_rst_vif.wait_clks(1);
              if (cfg.clk_rst_vif.rst_n && !(valid && m_mbx_abort)) begin
                field_write(m_busy, !valid);
              end
            end : range_valid_busy
          join_none
          m_range_valid = valid;
        end
      end

      "control": begin
        bit fw_reset  = get_field_val(ral.control.abort, item.a_data);
        bit fw_error  = get_field_val(ral.control.error, item.a_data);
        bit async_msg = get_field_val(ral.control.sys_async_msg, item.a_data);
        // A FW reset in this write drops its error and asynchronous message (programmer's guide),
        // and so does a SoC abort on the same clock edge (SOC_CONTROL.ABORT)
        bit dropped   = fw_reset || m_sys_abort_time == $realtime;

        if (fw_reset) begin
          // A WDATA write accepted on the same clock edge is taken after the FW reset, whether or
          // not the request it was meant for still took words, and starts a new request if the
          // address ranges are valid (programmer's guide)
          bit                      restart_word = m_last_wdata_time == $realtime && m_range_valid;
          bit [top_pkg::TL_DW-1:0] word         = m_last_wdata;

          // Clearing Abort condition; this also serves as a RoT firmware 'panic' akin to a sw
          // reset of the DUT. The reset drops the SRAM read responses still due, including one in
          // this cycle, and clears DOE_INTR_STATUS and OUTBOUND_OBJECT_SIZE (programmer's guide).
          if (m_sram_rsp_time == $realtime) begin
            // The model already took an SRAM response of this cycle, which the mailbox drops
            doe_intr_withdraw(DoeIntrReady);
            if (m_ob_ready_time == $realtime) begin
              field_withdraw(m_ready);
            end
          end
          mbx_deactivate(.fw_reset(1'b1));
          doe_intr_event(DoeIntrClear);
          m_fw_reset_time = $realtime;
          m_sram_rd_stale = (m_sram_rd_outstanding > 0) ? m_sram_rd_outstanding : 0;
          fw_reset_fields();
          ptrs_change();
          m_obdwcnt       = 0;
          if (restart_word) begin
            start_request(word);
          end
        end
        // Setting of error condition. A FW error leaves a SoC abort waiting for its
        // acknowledgement, which alone ends the abort (theory of operation).
        if (fw_error && !dropped) begin
          if (!m_mbx_abort) begin
            mbx_deactivate();
            m_mbx_error   = 1'b1;
            m_ibmbx_start = 1'b1;
          end
          // Every write of ERROR is an interrupt event, also when ERROR is already set
          // (SOC_STATUS.ERROR)
          doe_intr_event(DoeIntrSet);
          // A firmware error does not raise mbx_error, only an Inbox overflow does (CONTROL.ERROR)
          error_fields();
        end
        if (!async_msg) begin
          // A CONTROL write with SYS_ASYNC_MSG clear withdraws the message, whatever the enable
          // (CONTROL.SYS_ASYNC_MSG)
          field_write(m_async_msg, 1'b0);
        end else if (doe_en_exp()[1] && !dropped) begin
          // An asynchronous message raises the status and the interrupt only while SoC firmware
          // enables it (CONTROL.SYS_ASYNC_MSG), also when the status is already set
          // (SOC_STATUS.DOE_ASYNC_MSG_STATUS)
          doe_intr_event(DoeIntrSet);
          field_write(m_async_msg, 1'b1);
        end
      end

      "outbound_object_size": begin
        ptrs_change();
        m_obdwcnt           = get_field_val(ral.outbound_object_size.cnt, item.a_data);
        m_obsize_write_time = $realtime;
        `uvm_info(`gfn, $sformatf("Updating m_obdwcnt to %0d", m_obdwcnt), UVM_LOW)
        // A nonzero size starts a response, which loads the Outbox read pointer with
        // OUTBOUND_BASE_ADDRESS (OUTBOUND_READ_PTR). The write reaches the mailbox through
        // registers, so the model loads the pointer after this clock edge, before the first read
        // of the response. A size of 0 starts no transfer, nor does a write while the address
        // ranges are not valid, in error or while a SoC abort waits for its acknowledgement. The
        // firmware must not write the size during a response (OUTBOUND_OBJECT_SIZE).
        fork
          begin : obsize_load_ptr
            cfg.clk_rst_vif.wait_clks(1);
            if (cfg.clk_rst_vif.rst_n && m_obdwcnt != 0 && m_range_valid && !m_mbx_ready &&
                !m_mbx_error && !m_mbx_abort) begin
              ptrs_change();
              m_obmbx_ptr = `gmv(ral.outbound_base_address);
            end
          end : obsize_load_ptr
        join_none
      end

      // These registers do not require any further modeling.
      "alert_test",
      "status",
      "address_range_regwen",
      "inbound_base_address",
      "inbound_limit_address",
      "inbound_write_ptr",
      "outbound_read_ptr",
      "outbound_base_address",
      "outbound_limit_address",
      "doe_intr_msg_addr",
      "doe_intr_msg_data":; // Do nothing

      default: `uvm_fatal(`gfn, $sformatf("Core register '%s' write not modeled", csr.get_name()))
    endcase
    if (csr.get_name() == "intr_test") begin
      // The coverage takes INTR_STATE as the write leaves it, with the other events of its clock
      // edge, so the access goes out once the edge is over
      fork
        begin : publish_intr_test
          @(negedge cfg.clk_rst_vif.clk);
          if (cfg.clk_rst_vif.rst_n) begin
            bit [MbxCoreError:0] intr_state;

            foreach (m_intr_state[i]) begin
              intr_state[i] = m_intr_state[i].new_value;
            end
            m_reg_access_port.write('{item: item, csr: csr, presented: 1'b0,
                                      intr_state: intr_state});
          end
        end : publish_intr_test
      join_none
    end else begin
      m_reg_access_port.write('{item: item, csr: csr, presented: 1'b0, intr_state: '0});
    end
  end else if (csr && data_phase_read) begin
    // The read data the model expects, with x on the bits that it does not check
    logic [top_pkg::TL_DW-1:0] exp_data      = 'x;
    bit                        do_read_check = 1'b1;

    case (csr.get_name())
      "control": begin
        // ABORT reads 1 while a SoC abort waits for the firmware, ERROR shows SOC_STATUS.ERROR
        if (m_control_rd_exp.exists(item.d_source)) begin
          exp_data = '0;
          set_field_exp(exp_data, ral.control.abort, m_control_rd_exp[item.d_source][0]);
          set_field_exp(exp_data, ral.control.error, m_control_rd_exp[item.d_source][1]);
          m_control_rd_exp.delete(item.d_source);
        end
        // The expectations above cover every field
        do_read_check = 1'b0;
      end

      "inbound_write_ptr",
      "outbound_read_ptr": begin
        if (m_ptr_rd_exp.exists(item.d_source)) begin
          exp_data = m_ptr_rd_exp[item.d_source];
          m_ptr_rd_exp.delete(item.d_source);
        end else begin
          `uvm_error(`gfn, $sformatf("No expectation taken when the address of the %s read was %s",
                                     csr.get_name(), "accepted"))
        end
        // The expectation above covers the register
        do_read_check = 1'b0;
      end

      "status": begin
        // The fields are aliases of the SoC-side busy bit, DOE status and enables
        if (m_core_status_rd_exp.exists(item.d_source)) begin
          bit [2:0] exp = m_core_status_rd_exp[item.d_source];

          set_field_exp(exp_data, ral.status.sys_intr_state, exp[0]);
          set_field_exp(exp_data, ral.status.sys_intr_enable, exp[1]);
          set_field_exp(exp_data, ral.status.sys_async_enable, exp[2]);
          m_core_status_rd_exp.delete(item.d_source);
        end
        if (m_core_busy_rd_exp.exists(item.d_source)) begin
          set_field_exp(exp_data, ral.status.busy, m_core_busy_rd_exp[item.d_source]);
          m_core_busy_rd_exp.delete(item.d_source);
        end
        // The expectations above cover every field
        do_read_check = 1'b0;
      end

      "intr_state": begin
        if (m_intr_state_rd_exp.exists(item.d_source)) begin
          foreach (m_intr_state[i]) begin
            exp_data[i] = m_intr_state_rd_exp[item.d_source][i];
          end
          m_intr_state_rd_exp.delete(item.d_source);
        end
        // The expectations above cover every field
        do_read_check = 1'b0;
      end

      // These registers do not require any further modeling.
      "alert_test",
      "intr_enable",
      "intr_test",
      "outbound_object_size",
      "address_range_regwen",
      "address_range_valid",
      "inbound_base_address",
      "inbound_limit_address",
      "outbound_base_address",
      "outbound_limit_address":; // Do nothing

      // These registers are aliases of the SoC-side registers; they form a Read Only channel
      // from the SoC side. They have no direct input on the DUT internals or its ports, but are
      // instead intended to be used by firmware via another channel. Their value is taken when
      // the address is accepted.
      "doe_intr_msg_addr",
      "doe_intr_msg_data":;
      default: `uvm_fatal(`gfn, $sformatf("Core register '%s' read not modeled", csr.get_name()))
    endcase

    if (!m_core_rd_exp.exists(item.d_source)) begin
      `uvm_error(`gfn, $sformatf("No expectation taken when the address of the %s read was %s",
                                 csr.get_name(), "accepted"))
    end else if (do_read_check) begin
      // The read returns the mirrored value when its address was accepted, and 0 in its write-only
      // fields
      uvm_reg_data_t mirrored = m_core_rd_exp[item.d_source];

      clear_wo_fields(mirrored, csr);
      exp_data = mirrored;
    end
    m_core_rd_exp.delete(item.d_source);
    m_read_exp_port.write('{item: item, csr: csr, name: csr.get_name(), d_data: exp_data});
    m_reg_access_port.write('{item: item, csr: csr, presented: 1'b0, intr_state: '0});
  end

  `uvm_info(`gfn, "process_tl_mbx_core_access -- End", UVM_DEBUG)
endfunction : process_tl_mbx_core_access

function void mbx_predictor::process_tl_mbx_soc_access(tl_seq_item item, tl_channels_e channel);
  uvm_reg        csr;
  bit            write            = item.is_write();
  uvm_reg_addr_t csr_addr         = m_mbx_soc_ral.get_word_aligned_addr(item.a_addr);
  bit            addr_phase_read  = (!write && channel == AddrChannel);
  bit            addr_phase_write = (write && channel == AddrChannel);
  bit            data_phase_read  = (!write && channel == DataChannel);

  `uvm_info(`gfn, "process_tl_mbx_soc_access -- Start", UVM_DEBUG)
  csr = m_mbx_soc_ral.default_map.get_reg_by_offset(csr_addr);

  // The read data is taken when the address is accepted
  if ((csr != null) && addr_phase_read) begin
    m_soc_rd_exp[item.a_source] = `gmv(csr);
  end
  if ((csr != null) && addr_phase_read && csr.get_name() == "soc_status") begin
    m_soc_status_rd_exp[item.a_source] = doe_intr_exp();
    m_soc_fields_rd_exp[item.a_source] = {field_exp(m_ready), field_exp(m_async_msg),
                                          field_exp(m_error), field_exp(m_busy)};
  end
  if (!csr && addr_phase_read) begin
    uvm_mem mem = m_mbx_soc_ral.default_map.get_mem_by_offset(csr_addr);

    if (mem != null && mem.get_name() == "rdata") begin
      // With READY set, a read returns the current DWORD, and right after an acknowledgement the
      // next one (RDATA). A read accepted before that DWORD came back from the SRAM takes the word
      // that the model receives next.
      if (field_exp(m_ready) && !rdata_valid_exp() && m_sram_rd_outstanding <= 0 &&
          ob_ptr_exp() > `gmv(ral.outbound_limit_address)) begin
        // No read is on its way and the mailbox reads nothing beyond the Outbox. Each further read
        // returns the DWORD at OUTBOUND_LIMIT_ADDRESS again (programmer's guide), which no test
        // reaches yet, so the read is not checked.
        m_rdata_rd_exp[item.a_source] = 'x;
      end else if (field_exp(m_ready) && !rdata_valid_exp()) begin
        // The DWORD may already have come back in this time step
        m_rdata_rd_next[item.a_source] = (m_ob_data_q.size() > 0) ? m_ob_data_q[0] : 'x;
      end else begin
        m_rdata_rd_exp[item.a_source] = rdata_exp();
      end
    end
  end

  // Note: WDATA and RDATA memory windows exist on the SoC TL-UL interface, and these are not
  //       regular CSRs, so `csr` will be null.

  if (addr_phase_write) begin
    if (csr) begin
      // The write sets GO and presents a request
      bit presented;

      `uvm_info(`gfn, $sformatf("SoC register '%s' write 0x%x", csr.get_name(), item.a_data),
                UVM_MEDIUM)

      // A core read of a DOE message alias on this clock edge still sees the old value
      if ((csr.get_name() == "soc_doe_intr_msg_addr" ||
           csr.get_name() == "soc_doe_intr_msg_data") && m_doe_msg_time != $realtime) begin
        m_doe_msg_addr_before = `gmv(m_mbx_soc_ral.soc_doe_intr_msg_addr);
        m_doe_msg_data_before = `gmv(m_mbx_soc_ral.soc_doe_intr_msg_data);
        m_doe_msg_time        = $realtime;
      end

      // If incoming access is a write to a valid CSR, then make updates right away.
      void'(csr.predict(.value(item.a_data), .kind(UVM_PREDICT_WRITE), .be(item.a_mask)));

      case (csr.get_name())
        "soc_control": begin
          // Abort requests.
          if (get_field_val(m_mbx_soc_ral.soc_control.abort, item.a_data)) begin
            // A FW reset on the same clock edge takes priority, and the abort is lost (programmer's
            // guide)
            bit overruled = m_fw_reset_time == $realtime;
            bit was_abort = m_mbx_abort;

            m_sys_abort_time = $realtime;
            doe_intr_event(DoeIntrSysAbort);
            if (!overruled) begin
              mbx_deactivate();
              m_mbx_abort = 1'b1;
              sys_abort_fields(.raise_irq(!was_abort));
            end
          end
          doe_en_write(
              {1'(get_field_val(m_mbx_soc_ral.soc_control.doe_async_msg_en, item.a_data)),
               1'(get_field_val(m_mbx_soc_ral.soc_control.doe_intr_en, item.a_data))});
          // Go bit notifies the RoT side that there is a message available.
          if (get_field_val(m_mbx_soc_ral.soc_control.go, item.a_data)) begin
            // GO presents the request, which sets BUSY and raises mbx_ready once all its DWORDs
            // are in the SRAM. GO is ignored before any DWORD of a request, while BUSY is set
            // (SOC_CONTROL.GO), in error, and on the clock edge of a FW reset, which leaves the
            // mailbox idle (programmer's guide).
            if (m_fw_reset_time != $realtime && !m_ibmbx_start && !m_ib_presented &&
                !m_mbx_error && !m_mbx_abort) begin
              m_ib_presented = 1'b1;
              presented      = 1'b1;
              m_go_time      = $realtime;
              field_write(m_busy, 1'b1);
              if (ib_all_written()) begin
                core_intr_event(MbxCoreReady);
                m_ib_ready_irq_time = $realtime;
              end else begin
                m_ib_ready_irq_pending = 1'b1;
                ib_ready_irq_when_written();
              end
            end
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

        default: begin
          `uvm_fatal(`gfn, $sformatf("SoC register '%s' write not modeled", csr.get_name()))
        end
      endcase
      m_reg_access_port.write('{item: item, csr: csr, presented: presented, intr_state: '0});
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
          m_last_wdata      = item.a_data;
          m_last_wdata_time = $realtime;
          // A word written while BUSY is set is discarded (WDATA), BUSY being set once the request
          // is presented, during an abort and while the address ranges are not valid. A word
          // written in error is discarded too (programmer's guide).
          if (m_ib_presented || m_mbx_error || m_mbx_abort ||
              (m_ibmbx_start && !m_range_valid)) begin
            `uvm_info(`gfn, "The mailbox drops the WDATA word", UVM_MEDIUM)
            return;
          end
          // The first word starts a request at INBOUND_BASE_ADDRESS (programmer's guide)
          if (m_ibmbx_start) begin
            ptr_def_change();
            m_ibmbx_start = 1'b0;
            // Any write left from the previous request has happened or been dropped by now
            m_ib_inflight_valid = 1'b0;
            // Expected address for memory traffic.
            ptrs_change();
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
            // Raise an Inbound mailbox overflow error. A WDATA write reaches the inbound mailbox
            // through a register, so the error follows one clock edge later. A FW reset on the
            // clock edge of the error drops it and mbx_error (programmer's guide). The SoC port
            // holds a SOC_CONTROL write until the WDATA write is answered, so no SoC abort falls on
            // that clock edge. An error or a FW reset on the clock edge of the WDATA write comes
            // first, and the write then sets no error (programmer's guide).
            realtime wdata_time = $realtime;

            fork
              begin
                cfg.clk_rst_vif.wait_clks(1);
                if (cfg.clk_rst_vif.rst_n && m_deactivate_time != wdata_time) begin
                  core_intr_event(MbxCoreError);
                  if (m_fw_reset_time != $realtime) begin
                    doe_intr_event(DoeIntrSet);
                    error_fields();
                  end
                end
              end
            join_none
            ptr_def_change();
            m_mbx_error = 1'b1;
          end
        end
        "rdata": begin
          // A write while READY is clear has no effect, including one on the clock edge that
          // brings the first word of the object
          bit ready = m_mbx_ready && m_ob_ready_time != $realtime;

          // Writing to RDATA pops the most recent data word from the Outbox.
          if (ready && m_ob_data_q.size() > 0) begin
            `uvm_info(`gfn, "RDATA write, popping DWORD", UVM_MEDIUM)
            rdata_change();
            void'(m_ob_data_q.pop_front());
          end
          // The write that acknowledges the final DWORD of the object clears BUSY and READY. The
          // object is complete once its last word has been fetched from the SRAM and
          // acknowledged. The queue also runs empty between words. The count is the one before
          // this clock edge, since the read that this write starts is granted on the same edge.
          if (ready && !m_ob_data_q.size() && ob_size_exp() == 0) begin
            ptr_def_change();
            m_mbx_ready      = 1'b0;
            m_ib_presented   = 1'b0;
            m_ob_ptr_defined = 1'b0;
            // BUSY stays set if the address ranges are not valid, which only an undefined write of
            // ADDRESS_RANGE_VALID during the transfer can cause, and the model follows the RTL
            field_write(m_busy, !m_range_valid);
            field_write(m_ready, 1'b0);
            // Starting a new request on the Inbound side.
            m_ibmbx_start = 1'b1;
          end else if (!ready && m_deactivate_time == $realtime && m_deact_final_word &&
                       ob_size_exp() == 0) begin
            // An error or a FW reset on this clock edge, which the model took first, does not stop
            // the final acknowledgement from clearing BUSY (programmer's guide)
            field_write(m_busy, !m_range_valid);
          end
        end
        default: `uvm_fatal(`gfn, $sformatf("SoC memory '%s' write not handled", mem.get_name()))
      endcase
    end
  end else if (data_phase_read) begin
    if (csr) begin
      // The read data the model expects, with x on the bits that it does not check
      logic [top_pkg::TL_DW-1:0] exp_data      = 'x;
      bit                        do_read_check = 1'b1;

      case (csr.get_name())
        "soc_status": begin
          if (m_soc_status_rd_exp.exists(item.d_source)) begin
            set_field_exp(exp_data, m_mbx_soc_ral.soc_status.doe_intr_status,
                          m_soc_status_rd_exp[item.d_source]);
            m_soc_status_rd_exp.delete(item.d_source);
          end
          if (m_soc_fields_rd_exp.exists(item.d_source)) begin
            bit [3:0] exp = m_soc_fields_rd_exp[item.d_source];

            set_field_exp(exp_data, m_mbx_soc_ral.soc_status.busy, exp[0]);
            set_field_exp(exp_data, m_mbx_soc_ral.soc_status.error, exp[1]);
            set_field_exp(exp_data, m_mbx_soc_ral.soc_status.doe_async_msg_status, exp[2]);
            set_field_exp(exp_data, m_mbx_soc_ral.soc_status.ready, exp[3]);
            m_soc_fields_rd_exp.delete(item.d_source);
          end
          // The expectations above cover every field
          do_read_check = 1'b0;
        end

        // These registers do not require any further modeling.
        "soc_control",
        "soc_doe_intr_msg_addr",
        "soc_doe_intr_msg_data":; // Do nothing

        default: begin
          `uvm_fatal(`gfn, $sformatf("SoC register '%s' read not modeled", csr.get_name()))
        end
      endcase

      if (!m_soc_rd_exp.exists(item.d_source)) begin
        `uvm_error(`gfn, $sformatf("No expectation taken when the address of the %s read was %s",
                                   csr.get_name(), "accepted"))
      end else if (do_read_check) begin
        // The read returns the mirrored value when its address was accepted, and 0 in its
        // write-only fields
        uvm_reg_data_t mirrored = m_soc_rd_exp[item.d_source];

        clear_wo_fields(mirrored, csr);
        exp_data = mirrored;
      end
      m_soc_rd_exp.delete(item.d_source);
      m_read_exp_port.write('{item: item, csr: csr, name: csr.get_name(), d_data: exp_data});
      m_reg_access_port.write('{item: item, csr: csr, presented: 1'b0, intr_state: '0});
    end else begin
      // DUT has two memory windows on the SoC TL-UL:
      // - WDATA transfers the request from the SoC to the RoT.
      // - RDATA retrieves the response from the RoT.
      uvm_mem mem = m_mbx_soc_ral.default_map.get_mem_by_offset(csr_addr);
      case (mem.get_name())
        "wdata": begin // Reading WDATA shall always return zero.
          `uvm_info(`gfn, $sformatf("WDATA read of 0x%0x", item.a_data), UVM_MEDIUM)
          m_read_exp_port.write('{item: item, csr: null, name: "WDATA", d_data: '0});
        end
        "rdata": begin
          logic [top_pkg::TL_DW-1:0] exp_data = 'x;

          if (m_rdata_rd_exp.exists(item.d_source)) begin
            exp_data = m_rdata_rd_exp[item.d_source];
            m_rdata_rd_exp.delete(item.d_source);
          end else if (m_rdata_rd_next.exists(item.d_source)) begin
            exp_data = m_rdata_rd_next[item.d_source];
            m_rdata_rd_next.delete(item.d_source);
            if ($isunknown(exp_data)) begin
              m_unspecified_port.write(
                  $sformatf({"RDATA read at %0t with READY set before the next DWORD came from ",
                             "the SRAM. The spec says the read returns it."}, $realtime));
            end
          end else begin
            `uvm_error(`gfn, "No expectation taken when the address of the RDATA read was accepted")
          end
          m_read_exp_port.write('{item: item, csr: null, name: "RDATA", d_data: exp_data});
        end
        default: `uvm_fatal(`gfn, $sformatf("SoC memory '%s' read not handled", mem.get_name()))
      endcase
    end
  end
  `uvm_info(`gfn, "process_tl_mbx_soc_access -- End", UVM_DEBUG)
endfunction : process_tl_mbx_soc_access

function void mbx_predictor::process_tl_mbx_mem_access(tl_seq_item item, tl_channels_e channel);
  bit write            = item.is_write();
  bit addr_phase_read  = (!write && channel == AddrChannel);
  bit addr_phase_write = (write && channel == AddrChannel);
  bit data_phase_read  = (!write && channel == DataChannel);
  bit data_phase_write = (write && channel == DataChannel);

  `uvm_info(`gfn, "process_tl_mbx_mem_access -- Start", UVM_DEBUG)
  if (addr_phase_read || addr_phase_write) begin
    mbx_sram_exp_t exp = '{item: item, channel: channel, default: '0};

    // The mailbox raises mbx_ready only once no SRAM access is under way, so an access granted on
    // the clock edge that raised it withdraws it until the access is answered (theory of
    // operation).
    if (m_ib_ready_irq_time == $realtime && m_ib_presented) begin
      core_intr_withdraw(MbxCoreReady);
      m_ib_ready_irq_time    = -1;
      m_ib_ready_irq_pending = 1'b1;
    end
    if (addr_phase_read) begin
      m_sram_rd_outstanding++;
      // A FW reset in the same cycle also makes this read stale, unless its response came first
      if (m_fw_reset_time == $realtime && m_sram_rd_outstanding > 0) begin
        m_sram_rd_stale++;
      end
      // The read is expected at the Outbox read pointer while response DWORDs remain to be read,
      // and never beyond OUTBOUND_LIMIT_ADDRESS (programmer's guide)
      exp.valid       = ob_size_exp() != 0;
      exp.addr        = ob_ptr_exp();
      exp.range_base  = `gmv(ral.outbound_base_address);
      exp.range_limit = `gmv(ral.outbound_limit_address);
    end

    if (addr_phase_write) begin
      // The write is expected if a DWORD of the request is on its way to the SRAM
      if (!m_ib_data_q.size() && m_ib_inflight_valid &&
          (!m_ib_inflight_fw_reset || m_ib_inflight_time == $realtime)) begin
        m_ib_data_q.push_back(m_ib_inflight_data);
        m_ib_inflight_valid = 1'b0;
      end
      exp.valid       = m_ib_data_q.size() != 0;
      exp.addr        = m_ibmbx_ptr;
      exp.data        = exp.valid ? m_ib_data_q[0] : '0;
      exp.range_base  = `gmv(ral.inbound_base_address);
      exp.range_limit = `gmv(ral.inbound_limit_address);
    end
    m_sram_exp_port.write(exp);

    if (addr_phase_read) begin
      // The grant of the read advances the pointer and decrements the count, unless a FW reset
      // clears the count or the firmware writes it on the same clock edge, since reggen gives
      // software the precedence on an RW register (OUTBOUND_OBJECT_SIZE). OUTBOUND_READ_PTR thus
      // runs one DWORD ahead of RDATA (theory of operation).
      // The first read of a response starts its transfer, unless an error, an abort or a FW
      // reset on the same clock edge ends it
      if (!m_ob_ptr_defined && ob_size_exp() != 0 && m_deactivate_time != $realtime) begin
        ptr_def_change();
        m_ob_ptr_defined = 1'b1;
      end
      ptrs_change();
      m_obmbx_ptr += 4;
      if (m_fw_reset_time != $realtime && m_obsize_write_time != $realtime) begin
        m_obdwcnt--;
      end
    end
    if (addr_phase_write) begin
      ptrs_change();
      m_ibmbx_ptr += 4;
      void'(m_ib_data_q.pop_front());

      m_sram_wr_outstanding++;
      ib_ready_irq_when_written();
    end
  end else if (data_phase_write) begin
    m_sram_wr_outstanding--;
    m_sram_wr_rsp_time = $realtime;
    ib_ready_irq_when_written();
  end else if (data_phase_read) begin
    m_sram_rd_outstanding--;
    m_sram_rd_rsp_time = $realtime;
    ib_ready_irq_when_written();
    // The SRAM agent answers in order, so the stale responses are the next ones to come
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

    // An error or an abort that arrived while the read was under way leaves the outbound
    // mailbox not ready, so the word must not reach RDATA. An error response from the SRAM raises
    // recov_fault and the word still goes to the Outbox (programmer's guide). No test drives SRAM
    // errors yet, so the model does not predict the alert.
    if (!m_mbx_error && !m_mbx_abort) begin
      `uvm_info(`gfn, $sformatf("Added data 'h%0h to m_ob_data_q", item.d_data), UVM_LOW)
      rdata_change();
      m_ob_data_q.push_back(item.d_data);
      // A read that waits for the next DWORD returns this one
      foreach (m_rdata_rd_next[src]) begin
        if ($isunknown(m_rdata_rd_next[src])) begin
          m_rdata_rd_next[src] = item.d_data;
        end
      end

      // The first word of a response makes the outbound mailbox ready
      if (!m_mbx_ready) begin
        doe_intr_event(DoeIntrReady);
        field_write(m_ready, 1'b1);
        m_ob_ready_time = $realtime;
      end
      m_mbx_ready = 1'b1;
    end

    m_sram_rsp_time = $realtime;
  end
  `uvm_info(`gfn, "process_tl_mbx_mem_access -- End", UVM_DEBUG)
endfunction : process_tl_mbx_mem_access

function void mbx_predictor::reset(string kind = "HARD");
  // reset local fifos queues and variables
  m_ib_data_q.delete();
  m_ob_data_q.delete();
  m_ibmbx_ptr            = 0;
  m_obmbx_ptr            = 0;
  m_obdwcnt              = 0;
  m_ibmbx_ptr_before     = 0;
  m_obmbx_ptr_before     = 0;
  m_obdwcnt_before       = 0;
  m_ptrs_time            = $realtime;
  m_mbx_error            = 1'b0;
  m_mbx_ready            = 1'b0;
  m_mbx_abort            = 1'b0;
  m_ibmbx_start          = 1'b1;
  m_ib_presented         = 1'b0;
  m_ib_ready_irq_pending = 1'b0;
  m_sram_wr_outstanding  = 0;
  m_range_valid          = 1'b0;
  // BUSY reads 1 until the firmware declares the address ranges valid
  field_reset(m_busy, 1'b1);
  field_reset(m_ready, 1'b0);
  field_reset(m_error, 1'b0);
  field_reset(m_async_msg, 1'b0);
  field_reset(m_abort_latch, 1'b0);
  m_ob_ptr_defined    = 1'b0;
  m_ptr_def_time      = -1;
  m_ib_ptr_def_before = 1'b0;
  m_ob_ptr_def_before = 1'b0;
  foreach (m_intr_state[i]) begin
    field_reset(m_intr_state[i], 1'b0);
    field_reset(m_intr_enable[i], 1'b0);
  end
  m_core_busy_rd_exp.delete();
  m_soc_fields_rd_exp.delete();
  m_intr_state_rd_exp.delete();
  m_control_rd_exp.delete();
  m_ptr_rd_exp.delete();
  m_core_rd_exp.delete();
  m_soc_rd_exp.delete();
  m_doe_msg_addr_before = '0;
  m_doe_msg_data_before = '0;
  // A reset clears DOE_INTR_STATUS, the enables and the pins
  m_doe_intr_step_time   = $realtime;
  m_doe_intr_before_step = 1'b0;
  m_doe_intr_step_events.delete();
  m_doe_en_before        = '0;
  m_doe_en               = '0;
  m_core_status_rd_exp.delete();
  m_soc_status_rd_exp.delete();
  m_ib_inflight_valid    = 1'b0;
  m_sram_rd_outstanding  = 0;
  m_sram_rd_stale        = 0;
  m_rdata_before         = '0;
  m_rdata_before_valid   = 1'b0;
  m_rdata_time           = $realtime;
  m_rdata_rd_exp.delete();
  m_rdata_rd_next.delete();
endfunction : reset
