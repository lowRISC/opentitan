// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// This test checks the TX_STRETCH_CTRL feature. (CSR.CTRL.TX_STRETCH_CTRL_EN)
//
// This test stimulates read transfers from the Agent after filling the TXFIFO
// with data. It then awaits the tx_stretch interrupt to be asserted, and checks
// that 'TARGET_EVENTS.TX_PENDING' is set. It then clears the pending state to
// allow the transfer to complete, and upon completion checks the pending
// interrupt has not been asserted again.
// We also check that once TX_PENDING is set, SCL remains low until the bit is
// cleared.
// The first transaction starts with a write that leaves two free entries in the
// ACQFIFO, so the DUT stretches the address byte of the following read. That
// read must set TX_PENDING too.
//
//
// I2C bus devices configured as: (DUT/Agent == Target/Controller)
// This testcase is interrupt driven, so the plusarg +use_intr_handler=1 is needed.
//
class i2c_target_tx_stretch_ctrl_vseq extends i2c_target_runtime_base_vseq;
  `uvm_object_utils(i2c_target_tx_stretch_ctrl_vseq)
  `uvm_object_new

  uint tx_stretch_intr_poscnt;
  uint tx_stretch_intr_negcnt;

  uint transfer_cnt = 0;
  uint tx_pending_cnt;

  // Set while the first transaction fills the ACQFIFO. The ACQFIFO and tx_stretch handlers then
  // do nothing.
  bit hold_acq;

  // Constrain the acqfifo watermark threshold to zero, so we can use the
  // interrupt handler for this irq to prevent stretching due to the acqfifo
  // level exceeding 1 for reads.
  constraint acq_thresh_c {acq_thresh == 0;}

  virtual task pre_start();
    super.pre_start();

    seq_runtime_us = 1_000;

    // Only read transactions.
    cfg.wr_pct = 0;

    // Constrain the stimulus generation to disallow transfers without any data.
    // i.e. transfers where the DUT NACKs the address byte.
    // TX_PENDING will not be set in this case, and the interrupt-based checking
    // done below will fail in this case.
    cfg.min_xfer_len = 3;

    // Disable ACK-Control mode
    cfg.ack_ctrl_en = 0;

    // Use a basic Agent sequence that drives all items it is passed.
    i2c_base_seq::type_id::set_type_override(i2c_target_base_seq::get_type());
  endtask: pre_start

  // Augment the base-class initialization to enable our feature under test.
  virtual task initialization();
    super.initialization();

    // Enable the feature we're testing here.
    ral.ctrl.tx_stretch_ctrl_en.set(1'b1);
    csr_update(ral.ctrl);
  endtask: initialization

  virtual task body();
    fork begin: iso_fork
      // Along with the target_runtime vseq body, spawn two processes that assist with checking in
      // this test. These will be killed when the body method concludes at the end of the test.
      fork
        super.body();
        count_edge_intr(TxStretch, tx_stretch_intr_poscnt, tx_stretch_intr_negcnt);
        forever begin
          // TP: Ensure that the target holds SCL low and does not continue the transfer until the
          //     TARGET_EVENTS.TX_PENDING bit has cleared.
          // Filling the ACQFIFO can take longer than the default timeout.
          csr_spinwait(.ptr(ral.target_events.tx_pending), .exp_data(1'b1), .backdoor(1),
                       .timeout_ns(cfg.long_spinwait_timeout_ns));
          tx_pending_cnt++;
          `DV_CHECK_EQ(cfg.m_i2c_agent_cfg.vif.scl_io, 1'b0,
                       "Target-mode not holding SCL low while TX_PENDING.")
          fork begin: iso_fork2
            fork
              begin
                wait(cfg.m_i2c_agent_cfg.vif.scl_io !== 1'b0);
                `uvm_fatal(`gfn, "SCL was released while TX_PENDING was set!")
              end
              begin
                csr_spinwait(.ptr(ral.target_events.tx_pending), .exp_data(1'b0), .backdoor(1));
              end
            join_any
            disable fork;
          end: iso_fork2 join
        end
      join_any
      disable fork;
    end: iso_fork join
  endtask: body

  // This hook is called at the start of each new stimulus iteration.
  //
  virtual task setup_hook();
    // Cleanup for next iteration.
    tx_stretch_intr_poscnt = 0;
    tx_stretch_intr_negcnt = 0;
    transfer_cnt = 0;
    tx_pending_cnt = 0;
  endtask

  // Put a write in front of the reads of the first transaction. It leaves two free ACQFIFO
  // entries, so the DUT stretches the address byte of the first read.
  virtual function i2c_transaction create_txn();
    i2c_transaction txn = super.create_txn();
    if (stim_cnt == 0) begin
      i2c_item xfer;
      `uvm_create_obj(i2c_item, xfer)
      xfer.addr = target_addr0;
      xfer.addr_ack = i2c_pkg::ACK;
      xfer.dir = i2c_pkg::WRITE;
      xfer.bus_op = BusOpWrite;
      // One ACQFIFO entry for the START and address byte, then one per data byte.
      xfer.num_data = I2C_ACQ_FIFO_DEPTH - 3;
      repeat (xfer.num_data) begin
        xfer.data_q.push_back($urandom);
        xfer.data_ack_q.push_back(i2c_pkg::ACK);
      end
      xfer.start = 1;
      xfer.rstart_back = 1;
      txn[0].start = 0;
      txn[0].rstart_front = 1;
      txn.push_front(xfer);
    end
    return txn;
  endfunction

  virtual task start_of_stim_hook();
    if (stim_cnt == 0) begin
      // Hold the ACQFIFO until the DUT stretches SCL, which first happens on the read's address.
      // Then empty it, which leaves only the read's address entry.
      hold_acq = 1;
      fork begin
        int stretch_clks = 0;
        while (stretch_clks < 2) begin
          cfg.clk_rst_vif.wait_clks(1);
          stretch_clks = (cfg.m_i2c_agent_cfg.vif.scl_o === 1'b1 &&
                          cfg.m_i2c_agent_cfg.vif.scl_i === 1'b0) ? stretch_clks + 1 : 0;
        end
        empty_acqfifo();
        hold_acq = 0;
      end join_none
    end
    // Write all rdata for the next read transaction to the TXFIFO
    while (read_rcvd_q.size() > 0) write_tx_fifo();
  endtask: start_of_stim_hook

  virtual task end_of_stim_hook();
    // Allow the interrupt handlers to wrap-up before the next
    // round of stimulus.
    #10us;
  endtask: end_of_stim_hook

  // Interrupt handler for the "cmd_complete" interrupt
  // (This overrides the parent class impl.)
  virtual task proc_intr_cmdcomplete();
    `uvm_info(`gfn, "proc_intr_cmdcomplete()", UVM_MEDIUM)

    if (hold_acq) begin
      // The write that fills the ACQFIFO has ended, it is not counted.
      clear_interrupt(CmdComplete, 0);
      return;
    end

    transfer_cnt++;

    // We should have only had a single stretching event per transfer.
    `DV_CHECK_EQ(tx_stretch_intr_poscnt, transfer_cnt,
                 "tx_stretch interrupt didn't trigger correctly.")
    `DV_CHECK_EQ(tx_stretch_intr_negcnt, transfer_cnt,
                 "tx_stretch interrupt didn't trigger correctly.")
    `DV_CHECK_EQ(tx_pending_cnt, transfer_cnt, "TX_PENDING was not set for every read.")

    // Simply acknowledge and clear this 'event'-type interrupt.
    clear_interrupt(CmdComplete, 0);
  endtask: proc_intr_cmdcomplete

  // Interrupt handler for the "tx_stretch" interrupt
  //
  // Desc:
  //   This test is directed such that we should be seeing stretching
  //   due to TX_STRETCH_CTRL_EN being set.
  //
  virtual task proc_intr_txstretch();
    `uvm_info(`gfn, "proc_intr_txstretch()", UVM_MEDIUM)
    if (hold_acq) return;

    // Check we have stretched due to the stretch_ctrl.
    csr_rd_check(.ptr(ral.target_events.tx_pending), .compare_value(1));

    `DV_CHECK_EQ(cfg.m_i2c_agent_cfg.vif.scl_io, 1'b0,
                 "Target-mode not holding SCL low while TX_PENDING.")
    `DV_CHECK_EQ(tx_stretch_intr_poscnt, transfer_cnt + 1,
                 "tx_stretch interrupt didn't trigger correctly.")
    `DV_CHECK_EQ(tx_stretch_intr_negcnt, transfer_cnt,
                 "tx_stretch interrupt deasserted when not expected.")

    // Clear the tx_pending bit to allow the transfer to proceed.
    ral.target_events.tx_pending.set(1'b1);
    csr_update(ral.target_events);

  endtask: proc_intr_txstretch

  // Interrupt handler for the 'acq_stretch' interrupt.
  //
  // Desc:
  //   This test configures the ACQFIFO watermark to zero, so this interrupt
  //   will be asserted every time a new entry to the fifo is pushed.
  //   As we wish to test tx-stretching due to the TX_STRETCH_CTRL feature, use
  //   this handler to prevent the ACQFIFO from filling past 1 entry, which
  //   would also cause the DUT to tx-stretch during read transactions.
  //
  virtual task proc_intr_acqthreshold();
    `uvm_info(`gfn, "proc_intr_acqthreshold()", UVM_MEDIUM)
    if (hold_acq) return;
    begin
      bit acq_fifo_empty;
      read_acq_fifo(.read_one(1), .acq_fifo_empty(acq_fifo_empty));
    end
  endtask: proc_intr_acqthreshold

  virtual task proc_intr_acqstretch();
    if (!hold_acq) super.proc_intr_acqstretch();
  endtask: proc_intr_acqstretch

endclass: i2c_target_tx_stretch_ctrl_vseq
