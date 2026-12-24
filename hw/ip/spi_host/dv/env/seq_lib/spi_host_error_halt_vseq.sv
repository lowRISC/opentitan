// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// Cause each type of error and check that the block halts until software recovers from it.
//
// Every valid command is a dummy segment, which generates COMMAND.LEN + 1 SCK pulses. The number of
// pulses therefore shows which commands have run.
class spi_host_error_halt_vseq extends spi_host_base_vseq;
  `uvm_object_utils(spi_host_error_halt_vseq)

  // The range of COMMAND.LEN for a dummy segment. The segment must still be running after the
  // register accesses that cause an error, even with the fastest SCK.
  localparam int unsigned MinSegmentLen = 500;
  localparam int unsigned MaxSegmentLen = 600;

  // The most SCK pulses to wait for before causing an error
  localparam int unsigned MaxPulsesBeforeError = 50;

  // The value of clk_cycle in spi_if after the last software reset
  local int unsigned start_pulse;

  // The number of SCK pulses that the commands sent since the last software reset should generate
  local int unsigned exp_pulses;

  // After CMDBUSY, up to four segments must finish before the command queue is empty. That is about
  // 5000 half cycles of SCK, which last 4 ms with a 5 MHz clock and CLKDIV = 3. csr_spinwait times
  // out after 10 ms.
  constraint clkdiv_c {
    spi_config_regs.clkdiv <= 3;
  }

  // TODO(#31532): The documentation and the RTL disagree about whether a disabled error halts the
  // block, so keep every error enabled.
  constraint error_enable_c {
    error_enable == '1;
  }

  function new(string name = "");
    super.new(name);
  endfunction : new

  virtual task body();
    uvm_reg_field error_flds[$];

    program_spi_host_regs();
    ral.error_status.get_fields(error_flds);
    error_flds.shuffle();
    foreach (error_flds[i]) begin
      check_recoveries(error_flds[i], .busy(1'b1));
      // The command queue is never full when the block is idle, so CMDBUSY can't happen then.
      if (error_flds[i] != ral.error_status.cmdbusy) check_recoveries(error_flds[i], .busy(1'b0));
    end
  endtask : body

  // Run check_error_halt with each way to recover from the error.
  //
  // TODO(#31532): The specification doesn't say whether an invalid command runs once its error is
  // cleared, so always drop it with a software reset.
  local task check_recoveries(uvm_reg_field error_fld, bit busy);
    if (!is_invalid_cmd(error_fld)) check_error_halt(error_fld, busy, .sw_rst(1'b0));
    check_error_halt(error_fld, busy, .sw_rst(1'b1));
  endtask : check_recoveries

  // Return true if the error that sets error_fld is caused by an invalid command.
  local function bit is_invalid_cmd(uvm_reg_field error_fld);
    return error_fld inside {ral.error_status.cmdinval, ral.error_status.csidinval};
  endfunction : is_invalid_cmd

  // Cause the error that sets error_fld in ERROR_STATUS, check that the block halts, then recover
  // and check that commands run again.
  //
  // If busy is set, the error happens while a segment is running and another command is queued.
  // Otherwise it happens while the block is idle, and a command is written after it.
  //
  // If sw_rst is set, trigger a software reset before clearing the error.
  local task check_error_halt(uvm_reg_field error_fld, bit busy, bit sw_rst);
    virtual spi_if vif = cfg.m_spi_agent_cfg.vif;
    string error_name = error_fld.get_name();
    int unsigned exp_cmdqd = (error_fld == ral.error_status.cmdbusy) ? SPI_HOST_CMD_DEPTH : 1;
    int unsigned max_cmdqd = is_invalid_cmd(error_fld) ? exp_cmdqd + 1 : exp_cmdqd;
    bit [3:0] cmdqd;

    `uvm_info(`gfn,
              $sformatf("Checking the halt on %0s with busy = %0b, sw_rst = %0b",
                        error_name, busy, sw_rst),
              UVM_LOW)
    sw_reset();
    if (error_fld == ral.error_status.overflow) fill_tx_fifo();
    if (busy) begin
      int unsigned pulses_before_error = $urandom_range(1, MaxPulsesBeforeError);
      repeat (2) send_dummy_segment();
      `DV_WAIT(vif.clk_cycle - start_pulse >= pulses_before_error,
               "Timeout waiting for the first segment to run")
    end

    cause_error(error_name);
    csr_rd_check(.ptr(ral.error_status), .compare_value(1 << error_fld.get_lsb_pos()));

    fork : isolation_fork begin
      fork check_no_activity(error_name); join_none
      if (!busy) send_dummy_segment();
      // Wait for longer than a command needs to get from the queue to its first SCK pulse.
      cfg.clk_rst_vif.wait_clks((spi_config_regs.csnidle + spi_config_regs.csnlead + 10) *
                                (spi_config_regs.clkdiv + 1));
      disable fork;
    end join

    // TODO(#31532): The specification doesn't say whether the queue keeps an invalid command, so
    // allow either.
    csr_rd(.ptr(ral.status.cmdqd), .value(cmdqd));
    if (cmdqd < exp_cmdqd || cmdqd > max_cmdqd) begin
      `uvm_error("wrong_cmdqd_during_halt",
                 $sformatf("STATUS.CMDQD is %0d with ERROR_STATUS.%0s set and %0d commands waiting",
                           cmdqd, error_name, exp_cmdqd))
    end

    if (sw_rst) sw_reset();
    csr_wr(.ptr(error_fld), .value(1'b1));
    if (sw_rst) send_dummy_segment();

    csr_spinwait(.ptr(ral.status.cmdqd), .exp_data(0));
    csr_spinwait(.ptr(ral.status.active), .exp_data(1'b0));
    if (vif.clk_cycle - start_pulse != exp_pulses) begin
      `uvm_error("wrong_pulse_count_after_recovery",
                 $sformatf("%0d SCK pulses after recovery from %0s with sw_rst = %0b, expected %0d",
                           vif.clk_cycle - start_pulse, error_name, sw_rst, exp_pulses))
    end
  endtask : check_error_halt

  // Wait for CSB or SCK to change, then report an error.
  local task check_no_activity(string error_name);
    virtual spi_if vif = cfg.m_spi_agent_cfg.vif;
    @(vif.csb or vif.sck);
    `uvm_error("not_halted",
               $sformatf("CSB or SCK changed with ERROR_STATUS.%0s set. CSB = %0b, SCK = %0b.",
                         error_name, vif.csb, vif.sck))
  endtask : check_no_activity

  // Make the accesses that set the given field of ERROR_STATUS. For overflow, the TX FIFO must
  // already be full. For cmdbusy, one segment must be running and another must be in the queue.
  local task cause_error(string error_name);
    spi_host_command_t cmd = dummy_segment();

    case (error_name)
      "cmdbusy": begin
        // Fill the queue, then write another command.
        repeat (SPI_HOST_CMD_DEPTH - 1) send_dummy_segment();
        program_command_reg(cmd);
      end
      "overflow": write_txdata('1);
      "underflow": begin
        bit [7:0] data[$];
        access_data_fifo(data, RxFifo, .fifo_avail_chk(1'b0));
      end
      "cmdinval": begin
        cmd.mode = spi_mode_e'($urandom_range(Dual, RsvdSpd));
        // The reserved speed is invalid with any direction. The others are only invalid with Bidir.
        if (cmd.mode != RsvdSpd) cmd.direction = Bidir;
        program_command_reg(cmd);
      end
      "csidinval": begin
        csr_wr(.ptr(ral.csid), .value(SPI_HOST_NUM_CS));
        program_command_reg(cmd);
        program_csid_reg();
      end
      "accessinval": begin
        // The unsupported masks that tl_seq_item allows
        bit [TL_DBW-1:0] masks[] = '{4'b0000, 4'b0111, 4'b1110};
        write_txdata(masks[$urandom_range(0, masks.size() - 1)]);
      end
      default: `uvm_fatal("unknown_error", $sformatf("Unknown error: %0s", error_name))
    endcase
  endtask : cause_error

  // Write to TXDATA until the TX FIFO is full. Dummy segments don't use the data.
  local task fill_tx_fifo();
    bit txfull;
    `DV_SPINWAIT(
      while (!txfull) begin
        write_txdata('1);
        csr_rd(.ptr(ral.status.txfull), .value(txfull));
      end,
      "Timeout waiting for the TX FIFO to fill")
  endtask : fill_tx_fifo

  // Write a random word to TXDATA with the given byte mask.
  local task write_txdata(bit [TL_DBW-1:0] mask);
    bit [TL_DW-1:0] data = $urandom();
    tl_access(.addr(SPI_HOST_TXDATA_OFFSET), .write(1'b1), .data(data), .mask(mask),
              .blocking(1'b1));
  endtask : write_txdata

  // Drop all commands and FIFO contents, and start a new count of SCK pulses.
  local task sw_reset();
    program_spi_host_sw_reset();
    start_pulse = cfg.m_spi_agent_cfg.vif.clk_cycle;
    exp_pulses = 0;
  endtask : sw_reset

  // Write a command that the block should accept.
  local task send_dummy_segment();
    spi_host_command_t cmd = dummy_segment();
    exp_pulses += cmd.len + 1;
    program_command_reg(cmd);
  endtask : send_dummy_segment

  // Return a command for a dummy segment with a random length.
  local function spi_host_command_t dummy_segment();
    spi_host_command_t cmd;
    cmd.direction = None;
    cmd.mode = Standard;
    cmd.csaat = 1'b0;
    cmd.len = $urandom_range(MinSegmentLen, MaxSegmentLen);
    return cmd;
  endfunction : dummy_segment
endclass : spi_host_error_halt_vseq
