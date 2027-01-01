// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// Scenarios 5 and 6 start at the mask ROM, before a dispatcher could
// receive a command. Both use the same public RMA configuration. Slot A
// holds the signed test or its bad-signature fixture. Slot B is empty.
class chip_sw_eg2_boot_outcome_vseq extends chip_sw_rom_e2e_base_vseq;
  `uvm_object_utils(chip_sw_eg2_boot_outcome_vseq)
  `uvm_object_new

  virtual task body();
    int unsigned id;
    bit started;
    bit finished;
    bit rejected;
    string expected;
    string received;
    time deadline;
    bit corrupted;
    uvm_report_server reports = uvm_report_server::get_server();
    if (!$value$plusargs("eg2_param_scenario=%d", id) || !(id inside {5, 6})) begin
      `uvm_fatal(`gfn, "Expected boot scenario 5 or 6")
    end
    rejected = id == 6;
    corrupted = str_utils_pkg::str_has_substr(cfg.sw_images[SwTypeTestSlotA], "corrupted");
    `DV_CHECK_EQ_FATAL(corrupted, rejected, "Wrong slot A fixture")

    // Latch even a short-lived transition into the test. Checking only
    // the final status could miss execution followed by a reset.
    fork : monitor_status
      begin
        forever begin
          @(cfg.sw_test_status_vif.sw_test_status);
          case (cfg.sw_test_status_vif.sw_test_status)
            SwTestStatusInTest: started = 1;
            SwTestStatusPassed, SwTestStatusFailed: finished = 1;
            default: ;
          endcase
        end
      end
    join_none
    super.body();
    connect_rom_uart_agent();
    deadline = $time + cfg.sw_test_timeout_ns * 1ns;
    expected = {ROM_BANNER, "\r\n"};
    if (rejected) begin
      expected = {expected, "BFV:", ROM_BFV_BAD_ECDSA_SIGNATURE, "\r\nLCV:", ROM_LCV_RMA, "\r\n"};
    end
    // Consume every byte once. A later matching fault must not hide an
    // earlier or different shutdown reason.
    for (int i = 0; i < expected.len(); i++) begin
      byte data;
      while (uart_tx_data_q.size() == 0 && $time < deadline) #1us;
      `DV_CHECK_FATAL(uart_tx_data_q.size() != 0, "Missing ROM UART output")
      data = uart_tx_data_q.pop_front();
      received = {received, data};
      `DV_CHECK_EQ_FATAL(data, expected[i], $sformatf("ROM output through byte %0d: %s", i, received))
    end
    if (rejected) begin
      #500us;
      `DV_CHECK_FATAL(!started && !finished, "Rejected test executed")
    end else begin
      while (!finished && $time < deadline) #1us;
      `DV_CHECK_FATAL(started && finished, "Signed test did not start and finish")
      `DV_CHECK_EQ_FATAL(cfg.sw_test_status_vif.sw_test_status, SwTestStatusPassed)
    end
    disable monitor_status;
    disconnect_rom_uart_agent();
    if (cfg.en_cov && !reports.get_severity_count(UVM_ERROR) &&
        !reports.get_severity_count(UVM_FATAL)) begin
      eg2_scenario_result result = eg2_scenario_result::type_id::create("boot_result");
      result.id = eg2_scenario_command::scenario_e'(id);
      result.otp_image = OtpTypeLcStRma;
      result.terminal_boot = 1;
      p_sequencer.scenario_ap.write(result);
    end
    // Only the expected shutdown needs the ROM test's reset and finish.
    // The positive run retains the normal firmware verdict.
    if (rejected) rom_e2e_test_boot_fault_success();
  endtask
endclass
