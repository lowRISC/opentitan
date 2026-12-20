// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

class chip_sw_spi_host_tx_rx_vseq extends chip_sw_base_vseq;
  `uvm_object_utils(chip_sw_spi_host_tx_rx_vseq)

  `uvm_object_new

  rand int spi_host_idx;
  // Firmware transfers once per CSID in [first_csid, first_csid + num_csids).
  local int first_csid;
  local int num_csids;
  // Count only transactions whose CSB assertion and release were both observed.
  local int completed_csids;

  constraint spi_host_idx_c {
    spi_host_idx inside {[0:NUM_SPI_HOSTS-1]};
  }

  task pre_start();
    // The host has already been randomized. Allow a directed run to override it.
    void'($value$plusargs("spi_host_idx=%0d", spi_host_idx));
    `DV_CHECK_FATAL(spi_host_idx inside {[0:NUM_SPI_HOSTS-1]})
    if ($value$plusargs("spi_host_csid=%0d", first_csid)) begin
      `DV_CHECK_FATAL(first_csid inside {[0:NUM_SPI_HOST_CSBS-1]})
      num_csids = 1;
    end else begin
      first_csid = 0;
      num_csids = NUM_SPI_HOST_CSBS;
    end

    // The device driver uses the CSID observed by the SPI monitor for each response.
    // The pin checker independently predicts the expected CSID from the sweep order.
    cfg.m_spi_device_agent_cfgs[spi_host_idx].csb_sel_in_cfg = 0;

    // Echo each four-byte word during the next word, preserving byte order.
    cfg.m_spi_device_agent_cfgs[spi_host_idx].num_bytes_per_trans_in_mon = 4;
    cfg.m_spi_device_agent_cfgs[spi_host_idx].byte_order = '0;
    super.pre_start();
  endtask

  virtual task cpu_init();
    // sw_symbol_backdoor_overwrite takes an array as the input
    bit [7:0] spi_host_idx_data[] = {spi_host_idx[7:0]};
    bit [7:0] first_csid_data[] = {first_csid[7:0]};
    bit [7:0] num_csids_data[] = {num_csids[7:0]};

    super.cpu_init();
    sw_symbol_backdoor_overwrite("kSPIHostIdx", spi_host_idx_data);
    sw_symbol_backdoor_overwrite("kSPIHostFirstCsid", first_csid_data);
    sw_symbol_backdoor_overwrite("kSPIHostNumCsids", num_csids_data);
  endtask

  // Each three-segment transaction must assert exactly the expected CSB until release.
  local task check_chip_selects();
    spi_agent_cfg agent_cfg = cfg.m_spi_device_agent_cfgs[spi_host_idx];
    forever begin
      bit [spi_agent_pkg::CSB_WIDTH-1:0] expected_csb = '1;
      wait (agent_cfg.vif.csb !== '1);
      `DV_CHECK_FATAL(completed_csids < num_csids, "Unexpected extra SPI transaction")
      expected_csb[first_csid + completed_csids] = 0;
      `DV_CHECK_EQ_FATAL(agent_cfg.vif.csb, expected_csb)
      @(agent_cfg.vif.csb);
      `DV_CHECK_EQ_FATAL(agent_cfg.vif.csb, '1)
      completed_csids++;
    end
  endtask

  virtual task body();
    spi_device_seq device_seq = spi_device_seq::type_id::create("device_seq");
    super.body();
    cfg.chip_vif.enable_spi_device(.inst_num(spi_host_idx), .enable(1));
    `DV_WAIT(cfg.sw_logger_vif.printed_log == "spi host configuration complete",
             "Timed out waiting for SPI host configuration.")

    completed_csids = 0;
    // Both the responder and the checker run indefinitely. Keep them active until
    // software finishes or times out. Isolate the fork from other testbench threads.
    fork
      begin
        fork
          device_seq.start(p_sequencer.spi_device_sequencer_hs[spi_host_idx]);
          check_chip_selects();
        join_none
        super.wait_for_sw_test_done();
        device_seq.kill();
        disable fork;
      end
    join
    `DV_CHECK_EQ(completed_csids, num_csids, "Incomplete SPI chip select sweep")
  endtask

  // The base sequence normally waits here from post_start(). On Darjeeling,
  // alert checks run first and can outlast the transfer. Start the responder
  // and wait for software in body() instead, so there is no second wait here.
  virtual task wait_for_sw_test_done();
  endtask
endclass : chip_sw_spi_host_tx_rx_vseq
