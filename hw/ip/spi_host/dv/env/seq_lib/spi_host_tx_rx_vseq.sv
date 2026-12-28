// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// this sequence has the tasks that combine basic tasks
// from base_vseq into more elaborate actions
// such as build a full spi transaction (which is consist of cmd/addr/dummy/data segments
// or transmit a transaction which is setting up the dut, program fifo and enable transmit
// for each individual segment.
//
// these task can be easily leveraged to build more complex sequences
//

class spi_host_tx_rx_vseq extends spi_host_base_vseq;
  `uvm_object_utils(spi_host_tx_rx_vseq)
  `uvm_object_new

  // This lock can be used to control access to the DUT TL-interface between testbench tasks.
  semaphore spi_host_atomic = new(1);

  int unsigned num_wr, num_rd; // Keeps score of the reads/writes sent
  bit          spi_host_txn_sent;

  virtual task start_spi_host_trans(int num_transactions, bit wait_ready = 1'b1);
    spi_host_status_t status;
    `uvm_info(`gfn, $sformatf("%m: start_spi_host_trans (num_transactions=%0d, bit wait_ready=%0d)",
                              num_transactions, wait_ready), UVM_DEBUG)
    program_spi_host_regs();
    if (wait_ready) begin
      wait_ready_for_command();
    end
    csr_rd(.ptr(ral.status), .value(status));

    num_wr = 0;
    num_rd = 0;
    for (int n = 0; n < num_transactions; n++) begin
      generate_transaction();
      send_trans(transaction, wait_ready);
      if (wait_ready)
        wait_ready_for_command();
    end
  endtask

  // Read CSR.RXFIFO until spi_host is inactive and the fifo is empty.
  // Wait until the TL-bus is inactive, then read status/intr_state for scb checking.
  virtual task read_rx_fifo();
    bit [7:0] read_q[$];
    spi_host_status_t status;

    // Wait until not-empty before entering the forever loop.
    csr_spinwait(.ptr(ral.status.rxempty), .exp_data(1'b0), .backdoor(1));
    forever begin : read_rxfifo_until_empty_and_inactive
      do begin
        // Add some delay here so other tb tasks can use the bus while we spin.
        #($urandom_range(500, 1000) * 1ns)
        csr_rd(.ptr(ral.status), .value(status));
        // Read again if only 1 entry, in case we call 'access_data_fifo' at a time the Q is empty
        // To avoid deadlock and timeout
        if (status.rx_qd == 1)
          csr_rd(.ptr(ral.status), .value(status), .backdoor(1));
        for (int i = 0; i < status.rx_qd; i++) begin
          `uvm_info(`gfn, $sformatf("Calling 'access_data_fifo' since status.rx_qd = 0x%0x > 0",
                                    status.rx_qd), UVM_DEBUG)
          access_data_fifo(read_q, RxFifo);
        end
      end while (status.rx_qd > 0);
      if (!status.active && status.rxempty && (status.rx_qd == 0)) begin
        break;
      end
    end : read_rxfifo_until_empty_and_inactive

    // Wait for all accesses to complete
    wait_no_outstanding_access();

    // Read out status/intr_state CSRs (ignore the data)
    // This lets the scoreboard check the values.
    check_status_and_clear_intrs();

  endtask

  // Generate the TL-writes needed for the DUT to send all segments of a "spi_transaction_item" transaction.
  virtual task send_trans(spi_transaction_item trans, bit wait_ready = 1'b1);
    spi_segment_item segment;
    while (trans.segments.size() > 0) begin
      if (wait_ready)
        wait_ready_for_command();

      // lock fifo to this seq
      spi_host_atomic.get(1);
      segment = trans.segments.pop_back();
      `uvm_info(`gfn, $sformatf("Last segment: %s",segment.convert2string()), UVM_DEBUG)
      // Populate TXIFIO with write-data (if required)
      if (segment.command_reg.direction inside {TxOnly, Bidir}) begin
        access_data_fifo(segment.spi_data, TxFifo);
      end

      case(segment.command_reg.direction)
        TxOnly: num_wr++;
        RxOnly: num_rd++;
        Bidir: begin
          num_rd++;
          num_wr++;
        end
        default: ;
      endcase // case (segment.command_reg.direction)

      // As soon as the COMMAND reg is populated, the DUT will begin the transaction.
      program_command_reg(segment.command_reg);
      spi_host_atomic.put(1);
    end
  endtask : send_trans

  // Write dummy-data into TxFifo.
  virtual task txfifo_fill();
    spi_segment_item segment = spi_segment_item::type_id::create("segment");
    spi_host_atomic.get(1);
    access_data_fifo(segment.spi_data, TxFifo);
    spi_host_atomic.put(1);
  endtask : txfifo_fill

  virtual task generate_transaction();
    transaction_init();
    `DV_CHECK_RANDOMIZE_FATAL(transaction)
    `uvm_info(`gfn, $sformatf("transaction = %s",transaction.convert2string()), UVM_DEBUG)
  endtask

  // Check that fld (in STATUS) has the value state_value. Then check the spi_event interrupt, first
  // with only the matching event enabled (it should follow fld) and then with no events enabled (it
  // should be low). This leaves EVENT_ENABLE at 0.
  //
  // The value of fld must not change while the task is running.
  task check_event(uvm_reg_field fld, bit state_value);
    bit [TL_DW-1:0] spi_event_mask = 1 << ral.intr_state.spi_event.get_lsb_pos();
    uvm_reg_field   enable_fld;
    bit             intr_value;

    if (fld == ral.status.active) begin
      // The event for STATUS.ACTIVE is IDLE, which happens when ACTIVE is low.
      enable_fld = ral.event_enable.idle;
      intr_value = !state_value;
    end else begin
      enable_fld = ral.event_enable.get_field_by_name(fld.get_name());
      intr_value = state_value;
    end

    csr_rd_check(.ptr(fld), .compare_value(state_value));

    // The interrupt pin is registered, so wait a cycle after each write before checking it.
    csr_wr(.ptr(ral.event_enable), .value(1 << enable_fld.get_lsb_pos()));
    cfg.clk_rst_vif.wait_clks(1);
    check_interrupts(spi_event_mask, intr_value);

    csr_wr(.ptr(ral.event_enable), .value(0));
    cfg.clk_rst_vif.wait_clks(1);
    check_interrupts(spi_event_mask, 0);
  endtask

  task check_error(uvm_reg_field fld, bit value);
    bit [TL_DW-1:0] error_mask = 1 << ral.intr_state.error.get_lsb_pos();
    uvm_reg_field enable_fld = ral.error_enable.get_field_by_name(fld.get_name);
    csr_rd_check(.ptr(fld), .compare_value(value));
    if ((enable_fld != null) && enable_fld.get()) begin
      bit enable = `gmv(enable_fld);
      check_interrupts(error_mask, value & enable);
    end else begin
      check_interrupts(error_mask, 0);
    end
  endtask
endclass : spi_host_tx_rx_vseq
