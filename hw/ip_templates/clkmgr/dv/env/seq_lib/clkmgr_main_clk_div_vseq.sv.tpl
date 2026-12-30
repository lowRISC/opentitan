// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// Tests the software controlled division of the main clock.
class clkmgr_main_clk_div_vseq extends clkmgr_base_vseq;
  `uvm_object_utils(clkmgr_main_clk_div_vseq)

  `uvm_object_new

  // This is measured in aon clocks.
  // It covers the synchronizers and at least one full measurement.
  localparam int MeasurementCycles = 8;

  constraint all_clk_en_c {
% for src in sorted(src_clks.values(), key=lambda s: s['name']):
  % if not src['aon']:
    ${src['name']}_ip_clk_en == 1;
  % endif
% endfor
  }

  // The expected count of the main clock for a divider value.
  protected function int expected_count(bit div);
    return div ? ((ExpectedCounts[ClkMesrMain] + 1) / 2) - 1 : ExpectedCounts[ClkMesrMain];
  endfunction

  protected task enable_main_measurement(bit div);
    int expected = expected_count(div);
    enable_frequency_measurement(ClkMesrMain, expected - 2, expected + 2);
  endtask

  // Set the divider value and wait until it is in use.
  protected task set_div(bit div);
    csr_wr(.ptr(ral.main_clk_div), .value(div ? MuBi4True : MuBi4False));
    cfg.clk_rst_vif.wait_clks(2);
  endtask

  // Compare the number of cycles of the divided clock with that of the undivided clock.
  protected task check_ratio(bit div);
    int count = 0;
    int exp_count = div ? 50 : 100;
    fork
      begin : isolation_fork
        fork
          forever begin
            @(posedge cfg.clkmgr_vif.clocks_o.clk_main_powerup);
            count++;
          end
        join_none
        cfg.main_clk_rst_vif.wait_clks(100);
        disable fork;
      end
    join
    `DV_CHECK(count inside {[exp_count - 1 : exp_count + 1]}, $sformatf(
              "Got %0d divided clock cycles for div=%0d", count, div))
  endtask

  protected task check_measure_err(bit exp_err);
    clkmgr_recov_err_t recov_err;
    logic [ClkMesrSize-1:0] exp_measures = '0;
    exp_measures[ClkMesrMain] = exp_err;
    cfg.aon_clk_rst_vif.wait_clks(MeasurementCycles);
    // The measurement must be running. Otherwise the absence of an error proves nothing.
    `DV_CHECK_EQ(cfg.clkmgr_vif.main_meas_running, 1'b1)
    csr_rd(.ptr(ral.recov_err_code), .value(recov_err));
    `DV_CHECK_EQ(recov_err.measures, exp_measures)
    `DV_CHECK_EQ(recov_err.timeouts, '0)
    `DV_CHECK_EQ(recov_err.shadow_update, '0)
  endtask

  // The measurement must be off for a few aon clock cycles before it is enabled again.
  protected task disable_main_measurement();
    disable_frequency_measurement(ClkMesrMain);
    cfg.aon_clk_rst_vif.wait_clks(MeasurementCycles);
  endtask

  protected task prepare();
    // The number of alerts depends on synchronizers, so this test uses the alert count instead.
    cfg.scoreboard.do_alert_check = 0;
    // Run the aon clock at its real frequency, so that the expected counts apply.
    cfg.aon_clk_rst_vif.set_freq_khz(AonClkHz / 1_000);
    control_ip_clocks();
    cfg.aon_clk_rst_vif.wait_clks(2);
  endtask

  task body();
    prepare();
    csr_rd_check(.ptr(ral.main_clk_div), .compare_value(MuBi4False));
    check_ratio(0);

    for (int i = 0; i < 2 * num_trans; ++i) begin
      bit div = ~i[0];
      disable_main_measurement();
      set_div(div);
      check_ratio(div);
      enable_main_measurement(div);
      check_measure_err(.exp_err(0));
    end

    // Once it is locked, the divider value must not change.
    disable_main_measurement();
    set_div(1);
    csr_wr(.ptr(ral.main_clk_div_regwen), .value(0));
    set_div(0);
    csr_rd_check(.ptr(ral.main_clk_div), .compare_value(MuBi4True));
    check_ratio(1);

    // Neither the switches nor the write to the locked register cause a fatal error.
    csr_rd_check(.ptr(ral.fatal_err_code), .compare_value(0));

    // A reset that is not a power-on reset turns the divider off and releases the lock.
    dut_init("WARM");
    csr_rd_check(.ptr(ral.main_clk_div_regwen), .compare_value(1));
    csr_rd_check(.ptr(ral.main_clk_div), .compare_value(MuBi4False));
    check_ratio(0);
    csr_rd_check(.ptr(ral.fatal_err_code), .compare_value(0));
  endtask

endclass
