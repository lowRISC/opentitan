// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
//
// Assumptions, clock checks and covers of the clkmgr formal testbench for top_earlgrey.

`include "prim_assert.sv"

module clkmgr_assert_fpv
  import clkmgr_pkg::*;
(
  input clk_i,
  input rst_ni,
  input aon_clk_i,
  input prim_mubi_pkg::mubi4_t scanmode_i,
  input main_pd_aon_clk_en_i,
  input pwrmgr_pkg::pwr_clk_req_t pwr_i,
  input pwrmgr_pkg::pwr_clk_rsp_t pwr_o,
  input clkmgr_out_primary_t clocks_o,
  input clkmgr_out_secondary_t clocks_secondary_o,
  input prim_alert_pkg::alert_rx_t [clkmgr_reg_pkg::NumAlerts-1:0] alert_rx_i,
  input prim_alert_pkg::alert_tx_t [clkmgr_reg_pkg::NumAlerts-1:0] alert_tx_o
);

  // Scan mode is off outside factory test.
  `ASSUME(ScanmodeOff_M, scanmode_i == prim_mubi_pkg::MuBi4False)

  // The always on clock to the Main power domain keeps running. V2 adds a power down model.
  `ASSUME(MainPdAonClkEnOn_M, main_pd_aon_clk_en_i)

  // pwrmgr changes a root enable only after the status has followed the last change, one
  // assumption per root clock.
  `ASSUME(StatusAnswers_PwrmgrWaitsForStatusMain_M,
          !$stable(pwr_i.main_ip_clk_en) |-> $past(pwr_o.main_status == pwr_i.main_ip_clk_en),
          clk_i, !rst_ni)
  `ASSUME(StatusAnswers_PwrmgrWaitsForStatusIo_M,
          !$stable(pwr_i.io_ip_clk_en) |-> $past(pwr_o.io_status == pwr_i.io_ip_clk_en),
          clk_i, !rst_ni)
  `ASSUME(StatusAnswers_PwrmgrWaitsForStatusUsb_M,
          !$stable(pwr_i.usb_ip_clk_en) |-> $past(pwr_o.usb_status == pwr_i.usb_ip_clk_en),
          clk_i, !rst_ni)

  // The free running always on clocks equal the always on clock, and the undivided power up clocks
  // equal their source. Each check has a High copy on the falling edge for the high phase.
  `ASSERT(PathFreeRunning_AonClocksRun_A,
          clocks_secondary_o.clk_aon_powerup == aon_clk_i &&
          clocks_secondary_o.clk_aon_secure == aon_clk_i &&
          clocks_secondary_o.clk_aon_peri == aon_clk_i &&
          clocks_secondary_o.clk_aon_timers == aon_clk_i,
          clk_i, !rst_ni)
  `ASSERT(PathFreeRunning_AonClocksRunHigh_A,
          clocks_secondary_o.clk_aon_powerup == aon_clk_i &&
          clocks_secondary_o.clk_aon_secure == aon_clk_i &&
          clocks_secondary_o.clk_aon_peri == aon_clk_i &&
          clocks_secondary_o.clk_aon_timers == aon_clk_i,
          !clk_i, !rst_ni)
  `ASSERT(PathFreeRunning_PowerupClocksRun_A,
          clocks_o.clk_main_powerup == clk_i &&
          clocks_o.clk_io_powerup == clk_i &&
          clocks_o.clk_usb_powerup == clk_i,
          clk_i, !rst_ni)
  `ASSERT(PathFreeRunning_PowerupClocksRunHigh_A,
          clocks_o.clk_main_powerup == clk_i &&
          clocks_o.clk_io_powerup == clk_i &&
          clocks_o.clk_usb_powerup == clk_i,
          !clk_i, !rst_ni)

  // While main_pd_aon_clk_en is 1, the gated always on clocks equal the always on clock.
  `ASSERT(PathAonGate_RunsWhileOn_A,
          clocks_o.clk_aon_gated_powerup == aon_clk_i &&
          clocks_o.clk_aon_gated_peri == aon_clk_i,
          clk_i, !rst_ni)
  `ASSERT(PathAonGate_RunsWhileOnHigh_A,
          clocks_o.clk_aon_gated_powerup == aon_clk_i &&
          clocks_o.clk_aon_gated_peri == aon_clk_i,
          !clk_i, !rst_ni)

  // Each clock that the secondary partition passes on equals the primary's.
  `ASSERT(Hookup_SecondaryClocksMatch_A,
          clocks_secondary_o.clk_io_div4_powerup == clocks_o.clk_io_div4_powerup &&
          clocks_secondary_o.clk_io_div4_infra == clocks_o.clk_io_div4_infra &&
          clocks_secondary_o.clk_io_div4_secure == clocks_o.clk_io_div4_secure &&
          clocks_secondary_o.clk_io_div4_timers == clocks_o.clk_io_div4_timers &&
          clocks_secondary_o.clk_io_div4_peri == clocks_o.clk_io_div4_peri,
          clk_i, !rst_ni)
  `ASSERT(Hookup_SecondaryClocksMatchHigh_A,
          clocks_secondary_o.clk_io_div4_powerup == clocks_o.clk_io_div4_powerup &&
          clocks_secondary_o.clk_io_div4_infra == clocks_o.clk_io_div4_infra &&
          clocks_secondary_o.clk_io_div4_secure == clocks_o.clk_io_div4_secure &&
          clocks_secondary_o.clk_io_div4_timers == clocks_o.clk_io_div4_timers &&
          clocks_secondary_o.clk_io_div4_peri == clocks_o.clk_io_div4_peri,
          !clk_i, !rst_ni)

  // Each alert is differential once the alert handler's pairs have been differential for four
  // cycles, which lets the alert init handshake finish.
  for (genvar i = 0; i < clkmgr_reg_pkg::NumAlerts; i++) begin : g_alert_tx
    `ASSERT(Alerts_TxDifferential_A,
            ((alert_rx_i[i].ack_p ^ alert_rx_i[i].ack_n) &&
             (alert_rx_i[i].ping_p ^ alert_rx_i[i].ping_n)) [*4] |->
            alert_tx_o[i].alert_p ^ alert_tx_o[i].alert_n,
            clk_i, !rst_ni)
  end

  // Each primary output clock rises.
  `COVER(ClkIoDiv4PowerupRises_C, 1'b1, clocks_o.clk_io_div4_powerup, !rst_ni)
  `COVER(ClkAonGatedPowerupRises_C, 1'b1, clocks_o.clk_aon_gated_powerup, !rst_ni)
  `COVER(ClkMainPowerupRises_C, 1'b1, clocks_o.clk_main_powerup, !rst_ni)
  `COVER(ClkIoPowerupRises_C, 1'b1, clocks_o.clk_io_powerup, !rst_ni)
  `COVER(ClkUsbPowerupRises_C, 1'b1, clocks_o.clk_usb_powerup, !rst_ni)
  `COVER(ClkAonGatedPeriRises_C, 1'b1, clocks_o.clk_aon_gated_peri, !rst_ni)
  `COVER(ClkMainAesRises_C, 1'b1, clocks_o.clk_main_aes, !rst_ni)
  `COVER(ClkMainHmacRises_C, 1'b1, clocks_o.clk_main_hmac, !rst_ni)
  `COVER(ClkMainKmacRises_C, 1'b1, clocks_o.clk_main_kmac, !rst_ni)
  `COVER(ClkMainOtbnRises_C, 1'b1, clocks_o.clk_main_otbn, !rst_ni)
  `COVER(ClkIoDiv4InfraRises_C, 1'b1, clocks_o.clk_io_div4_infra, !rst_ni)
  `COVER(ClkMainInfraRises_C, 1'b1, clocks_o.clk_main_infra, !rst_ni)
  `COVER(ClkUsbInfraRises_C, 1'b1, clocks_o.clk_usb_infra, !rst_ni)
  `COVER(ClkIoInfraRises_C, 1'b1, clocks_o.clk_io_infra, !rst_ni)
  `COVER(ClkIoDiv4SecureRises_C, 1'b1, clocks_o.clk_io_div4_secure, !rst_ni)
  `COVER(ClkMainSecureRises_C, 1'b1, clocks_o.clk_main_secure, !rst_ni)
  `COVER(ClkIoDiv4TimersRises_C, 1'b1, clocks_o.clk_io_div4_timers, !rst_ni)
  `COVER(ClkIoDiv4PeriRises_C, 1'b1, clocks_o.clk_io_div4_peri, !rst_ni)
  `COVER(ClkIoPeriRises_C, 1'b1, clocks_o.clk_io_peri, !rst_ni)
  `COVER(ClkUsbPeriRises_C, 1'b1, clocks_o.clk_usb_peri, !rst_ni)
  `COVER(ClkIoSpiHost1Rises_C, 1'b1, clocks_o.clk_io_spi_host1, !rst_ni)

  // Each secondary output clock rises.
  `COVER(SecondaryClkIoDiv4PowerupRises_C, 1'b1, clocks_secondary_o.clk_io_div4_powerup, !rst_ni)
  `COVER(SecondaryClkAonPowerupRises_C, 1'b1, clocks_secondary_o.clk_aon_powerup, !rst_ni)
  `COVER(SecondaryClkAonSecureRises_C, 1'b1, clocks_secondary_o.clk_aon_secure, !rst_ni)
  `COVER(SecondaryClkAonPeriRises_C, 1'b1, clocks_secondary_o.clk_aon_peri, !rst_ni)
  `COVER(SecondaryClkAonTimersRises_C, 1'b1, clocks_secondary_o.clk_aon_timers, !rst_ni)
  `COVER(SecondaryClkIoDiv4InfraRises_C, 1'b1, clocks_secondary_o.clk_io_div4_infra, !rst_ni)
  `COVER(SecondaryClkIoDiv4SecureRises_C, 1'b1, clocks_secondary_o.clk_io_div4_secure, !rst_ni)
  `COVER(SecondaryClkIoDiv4TimersRises_C, 1'b1, clocks_secondary_o.clk_io_div4_timers, !rst_ni)
  `COVER(SecondaryClkIoDiv4PeriRises_C, 1'b1, clocks_secondary_o.clk_io_div4_peri, !rst_ni)

endmodule : clkmgr_assert_fpv
