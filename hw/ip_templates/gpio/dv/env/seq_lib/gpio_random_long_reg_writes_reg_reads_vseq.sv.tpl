// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// class : ${module_instance_name}_random_long_reg_writes_reg_reads_vseq
// This gpio random test sequence performs random no. of iteration such that
// each iteration will do either of the following operations:
//   (i) drives random gpio input data values
//  (ii) writes any of gpio registers except for CTRL_EN_INPUT_FILTER register
// (iii) reads any of gpio registers
class ${module_instance_name}_random_long_reg_writes_reg_reads_vseq extends ${module_instance_name}_base_vseq;

  `uvm_object_utils(${module_instance_name}_random_long_reg_writes_reg_reads_vseq)
  `uvm_object_new

  // Sticky flag set by the reset watcher forked in body(): unlike
  // stop_transaction_generators() / !rst_n, which are only true during the
  // (2-10 clock) rand_reset pulse, this stays set once a reset is seen, so a
  // register access that was in flight when the pulse fired (and completes
  // after the pulse, when rst_n and the stop flags are already clear again)
  // can still tell a reset happened.
  bit reset_seen = 1'b0;

  task body();
    // gpio pins_if pins_o value to drive
    bit [NUM_GPIOS-1:0] gpio_i;
    // gpio pins_if pins_oe value to drive
    bit [NUM_GPIOS-1:0] gpio_i_oen;
    `uvm_info(`gfn, $sformatf("num_trans = %0d", num_trans), UVM_HIGH)

    // Arm a sticky reset watcher: a single-shot background process that sets
    // reset_seen on the next negedge of rst_n (see the member comment above).
    reset_seen = 1'b0;
    fork
      begin
        @(negedge cfg.clk_rst_vif.rst_n);
        reset_seen = 1'b1;
      end
    join_none

    // Wait for minimum 1 clock cycle initially to avoid reading of data_in
    // immediately as the first iteration after reset, while data_in prediction
    // is still being processed
    cfg.clk_rst_vif.wait_clks_or_rst(1);
    // Skip if a reset is ongoing or was seen (see reset_seen above)...
    if (reset_seen || !cfg.clk_rst_vif.rst_n) begin
      disable fork; // kill the reset watcher
      return;
    end

    for (uint tr_num = 0; tr_num < num_trans; tr_num++) begin
      string msg_id = {`gfn, $sformatf(" Transaction-%0d", tr_num)};
      uint num_reg_op;
      `DV_CHECK_MEMBER_RANDOMIZE_FATAL(delay)
      `DV_CHECK_STD_RANDOMIZE_WITH_FATAL(num_reg_op, num_reg_op inside {[25:50]};)

      // If a previous batch aborted on reset, return at once instead of
      // waiting out the delay: the vseq_done check fires ~45 cycles after the
      // reset is issued, so there is no time to spare.
      if (reset_seen || !cfg.clk_rst_vif.rst_n) begin
        disable fork; // kill the reset watcher
        return;
      end

      cfg.clk_rst_vif.wait_clks_or_rst(delay);
      // Skip if a reset is ongoing or was seen (see reset_seen above)...
      if (reset_seen || !cfg.clk_rst_vif.rst_n) begin
        disable fork; // kill the reset watcher
        return;
      end

      randcase
        // drive new gpio data in
        1: begin
          `DV_CHECK_STD_RANDOMIZE_FATAL(gpio_i)
          `uvm_info(msg_id, $sformatf("drive random value 0x%0h on gpio_i", gpio_i), UVM_HIGH)

          // drive gpio_vif after setting all output enables to 0's
          drive_gpio_in(gpio_i);
          // Wait for one clock cycle for us to read data_in reg reliably
          cfg.clk_rst_vif.wait_clks_or_rst(1);
        end
        // long reg write
        1: begin
          undrive_gpio_in();
          repeat (num_reg_op) gpio_reg_wr();
        end
        // long reg read
        1: begin
          repeat (num_reg_op) gpio_reg_rd();
        end
      endcase

    end // end for

    disable fork; // kill the reset watcher
  endtask : body

  // Task: gpio_reg_wr
  task gpio_reg_wr();
    bit [NUM_GPIOS-1:0] csr_wr_value;
    `DV_CHECK_STD_RANDOMIZE_FATAL(csr_wr_value)

    // Abort the batch promptly if a reset is intended or ongoing: body() checks for reset
    // only once per outer iteration, but a batch is 25-50 register ops, and the rand_reset
    // vseq fatals if this sequence has not finished shortly after the reset is issued
    // (cip_base_vseq.sv:1270). Checking here gives per-access granularity.
    // reset_seen is the sticky flag set by the watcher in body(): it stays set after a
    // short (2-10 clock) rand_reset pulse that a register access in flight would
    // otherwise miss entirely (the access completes after the pulse, when rst_n and the
    // stop flags are already clear again). The signal/flag checks cover a reset that is
    // still in progress.
    if (reset_seen || cfg.stop_transaction_generators() || !cfg.clk_rst_vif.rst_n) return;

    randcase
      1: begin
        // Writing to DATA_IN reg
        csr_wr(.ptr(ral.data_in), .value(csr_wr_value));
      end
      1: begin
        csr_wr(.ptr(ral.direct_out), .value(csr_wr_value));
      end
      1: begin
        csr_wr(.ptr(ral.masked_out_lower), .value(csr_wr_value));
      end
      1: begin
        csr_wr(.ptr(ral.masked_out_upper), .value(csr_wr_value));
      end
      1: begin
        undrive_gpio_in();
        csr_wr(.ptr(ral.direct_oe), .value(csr_wr_value));
      end
      1: begin
        csr_wr(.ptr(ral.masked_oe_lower), .value(csr_wr_value));
      end
      1: begin
        csr_wr(.ptr(ral.masked_oe_upper), .value(csr_wr_value));
      end
      1: begin
        csr_wr(.ptr(ral.intr_enable), .value(csr_wr_value));
      end
      1: begin
        csr_wr(.ptr(ral.intr_test), .value(csr_wr_value));
        `uvm_info(`gfn, "Writing to intr_test", UVM_NONE)
      end
      1: begin
        csr_wr(.ptr(ral.intr_state), .value(csr_wr_value));
      end
      1: begin
        csr_wr(.ptr(ral.intr_ctrl_en_falling), .value(csr_wr_value));
      end
      1: begin
        csr_wr(.ptr(ral.intr_ctrl_en_rising), .value(csr_wr_value));
      end
      1: begin
        csr_wr(.ptr(ral.intr_ctrl_en_lvllow), .value(csr_wr_value));
      end
      1: begin
        csr_wr(.ptr(ral.intr_ctrl_en_lvlhigh), .value(csr_wr_value));
      end
    endcase
  endtask : gpio_reg_wr

  // Task: gpio_reg_rd
  task gpio_reg_rd();
    bit [TL_DW-1:0] csr_rd_value;

    // See gpio_reg_wr() above: abort the batch promptly on reset (reset_seen is sticky).
    if (reset_seen || cfg.stop_transaction_generators() || !cfg.clk_rst_vif.rst_n) return;

    randcase
      5: begin
        csr_rd(.ptr(ral.data_in), .value(csr_rd_value));
        `uvm_info(`gfn, "Reading data_in", UVM_HIGH)
      end
      1: begin
        csr_rd(.ptr(ral.direct_out), .value(csr_rd_value));
        `uvm_info(`gfn, "Reading direct_out", UVM_HIGH)
      end
      1: begin
        csr_rd(.ptr(ral.masked_out_lower), .value(csr_rd_value));
        `uvm_info(`gfn, "Reading masked_out_lower", UVM_HIGH)
      end
      1: begin
        csr_rd(.ptr(ral.masked_out_upper), .value(csr_rd_value));
        `uvm_info(`gfn, "Reading masked_out_upper", UVM_HIGH)
      end
      1: begin
        csr_rd(.ptr(ral.direct_oe), .value(csr_rd_value));
        `uvm_info(`gfn, "Reading direct_oe", UVM_HIGH)
      end
      1: begin
        csr_rd(.ptr(ral.masked_oe_lower), .value(csr_rd_value));
        `uvm_info(`gfn, "Reading masked_oe_lower", UVM_HIGH)
      end
      1: begin
        csr_rd(.ptr(ral.masked_oe_upper), .value(csr_rd_value));
        `uvm_info(`gfn, "Reading masked_oe_upper", UVM_HIGH)
      end
      1: begin
        csr_rd(.ptr(ral.intr_enable), .value(csr_rd_value));
        `uvm_info(`gfn, "Reading intr_enable", UVM_HIGH)
      end
      1: begin
        csr_rd(.ptr(ral.intr_test), .value(csr_rd_value));
        `uvm_info(`gfn, "Reading intr_test", UVM_NONE)
      end
      5: begin
        csr_rd(.ptr(ral.intr_state), .value(csr_rd_value));
        `uvm_info(`gfn, "Reading intr_state", UVM_HIGH)
      end
      1: begin
        csr_rd(.ptr(ral.intr_ctrl_en_falling), .value(csr_rd_value));
        `uvm_info(`gfn, "Reading intr_ctrl_en_falling", UVM_HIGH)
      end
      1: begin
        csr_rd(.ptr(ral.intr_ctrl_en_rising), .value(csr_rd_value));
        `uvm_info(`gfn, "Reading intr_ctrl_en_rising", UVM_HIGH)
      end
      1: begin
        csr_rd(.ptr(ral.intr_ctrl_en_lvllow), .value(csr_rd_value));
        `uvm_info(`gfn, "Reading intr_ctrl_en_lvllow", UVM_HIGH)
      end
      1: begin
        csr_rd(.ptr(ral.intr_ctrl_en_lvlhigh), .value(csr_rd_value));
        `uvm_info(`gfn, "Reading intr_ctrl_en_lvlhigh", UVM_HIGH)
      end
      1: begin
        csr_rd(.ptr(ral.ctrl_en_input_filter), .value(csr_rd_value));
        `uvm_info(`gfn, "Reading ctrl_en_input_filter", UVM_HIGH)
      end
    endcase
  endtask : gpio_reg_rd

endclass : ${module_instance_name}_random_long_reg_writes_reg_reads_vseq
