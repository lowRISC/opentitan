// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
//
// Secondary partition of the split clock manager.
//
// The secondary partition hosts only the always-on clocks, with their root buffers and the
// feed-through buffers of the typed clocks that come from them. It never gates them for the
// always-on power domain. It gates only the copy that it gives the primary partition, around the
// clamp of the power domain that the primary partition serves. It has no registers and no state,
// and the always-on clocks keep running while that power domain is down.
//
// The always-on source clocks and their resets enter the block here.

`include "prim_assert.sv"

module clkmgr_part_secondary
  import clkmgr_pkg::*;
(
  // The always-on source clock, the only source of this partition, and its reset
  input clk_aon_i,
  input rst_aon_ni,

  // Power manager interface. The power manager is in the same power domain as this partition.
  input pwrmgr_pkg::pwr_clk_req_t pwr_i,
  output pwrmgr_pkg::pwr_clk_rsp_t pwr_o,
  // The always-on clock may enter the power domain that the primary partition serves.
  input main_pd_aon_clk_en_i,
  // The scan mode. It enters this partition only, and goes on to the primary partition in
  // intraip_s2p_o.
  input prim_mubi_pkg::mubi4_t scanmode_i,


  // clock output interface
  output clkmgr_out_secondary_t clocks_secondary_o,

  // inter-partition signalling
  output intraip_s2p_t intraip_s2p_o,
  input intraip_p2s_t intraip_p2s_i
);

  import prim_mubi_pkg::MuBi4False;
  import prim_mubi_pkg::mubi4_test_true_strict;

  // The scan mode goes on to the primary partition.
  assign intraip_s2p_o.scanmode = scanmode_i;

  // The primary partition uses the power manager's requests and answers them.
  assign intraip_s2p_o.main_ip_clk_en = pwr_i.main_ip_clk_en;
  assign pwr_o.main_status = intraip_p2s_i.main_status;
  assign intraip_s2p_o.io_ip_clk_en = pwr_i.io_ip_clk_en;
  assign pwr_o.io_status = intraip_p2s_i.io_status;
  assign intraip_s2p_o.usb_ip_clk_en = pwr_i.usb_ip_clk_en;
  assign pwr_o.usb_status = intraip_p2s_i.usb_status;

  // Hookup point for OCC's on root clocks.
  logic clk_aon;
  prim_clock_buf #(
    .NoFpgaBuf(1'b1)
  ) u_clk_aon_buf (
    .clk_i(clk_aon_i),
    .clk_o(clk_aon)
  );

  // The primary partition takes the buffered clock of this source from here. The source clock
  // comes with its reset, as the clocking of the IP declares them in pairs. The assertions
  // below, and those in the scan mode synchroniser, use this reset. The primary partition has its
  // own port for it, for the clock measurement.
  // This gate controls the always-on clock of the primary partition. The clock runs only while the
  // power domain of the primary partition has power and its isolation is off. The power manager
  // opens the gate one cycle after it releases the clamp, and closes the gate one cycle before the
  // clamp asserts. Thus the gate is open while any clock or reset of that domain is active. The
  // slow FSM's terminal state is the one exception. There the gate closes in the same cycle as the
  // clamp. The enable changes on this clock. Thus the primary partition and its modules see a
  // continuous clock.
  // In scan mode the gate is open, so the scan flow controls this clock.
  // Declared as size 1 packed array to avoid FPV warning.
  prim_mubi_pkg::mubi4_t [0:0] aon_main_pd_scanmode;
  prim_mubi4_sync #(
    .NumCopies(1),
    .AsyncOn(0)
  ) u_aon_main_pd_scanmode_sync (
    .clk_i(clk_aon),
    .rst_ni(rst_aon_ni),
    .mubi_i(scanmode_i),
    .mubi_o(aon_main_pd_scanmode)
  );

  prim_clock_gating #(
    .NoFpgaGate(1'b1)
  ) u_clk_aon_main_pd_cg (
    .clk_i(clk_aon),
    .en_i(main_pd_aon_clk_en_i),
    .test_en_i(mubi4_test_true_strict(aon_main_pd_scanmode[0])),
    .clk_o(intraip_s2p_o.clk_aon)
  );

  ////////////////////////////////////////////////////
  // Feed-through clocks sourced from the always-on clocks
  ////////////////////////////////////////////////////
  prim_clock_buf u_clk_aon_powerup_buf (
    .clk_i(clk_aon),
    .clk_o(clocks_secondary_o.clk_aon_powerup)
  );

  prim_clock_buf u_clk_aon_secure_buf (
    .clk_i(clk_aon),
    .clk_o(clocks_secondary_o.clk_aon_secure)
  );

  prim_clock_buf u_clk_aon_peri_buf (
    .clk_i(clk_aon),
    .clk_o(clocks_secondary_o.clk_aon_peri)
  );

  prim_clock_buf u_clk_aon_timers_buf (
    .clk_i(clk_aon),
    .clk_o(clocks_secondary_o.clk_aon_timers)
  );

  // The clock gating indications of the feed-through clocks that the primary partition does not
  // buffer itself. A feed-through clock is never gated, so the indication is MuBi4False. The
  // primary partition outputs the indications.
  assign intraip_s2p_o.cg_en_aon_powerup = MuBi4False;
  assign intraip_s2p_o.cg_en_aon_secure = MuBi4False;
  assign intraip_s2p_o.cg_en_aon_peri = MuBi4False;
  assign intraip_s2p_o.cg_en_aon_timers = MuBi4False;

  ////////////////////////////////////////////////////
  // Clocks the primary partition generates for this power domain
  ////////////////////////////////////////////////////
  prim_clock_buf u_clk_io_div4_powerup_buf (
    .clk_i(intraip_p2s_i.clk_io_div4),
    .clk_o(clocks_secondary_o.clk_io_div4_powerup)
  );
  assign clocks_secondary_o.clk_io_div4_infra = intraip_p2s_i.clk_io_div4_root;
  assign clocks_secondary_o.clk_io_div4_secure = intraip_p2s_i.clk_io_div4_root;
  assign clocks_secondary_o.clk_io_div4_timers = intraip_p2s_i.clk_io_div4_root;
  assign clocks_secondary_o.clk_io_div4_peri = intraip_p2s_i.clk_io_div4_peri;

  ////////////////////////////////////////////////////
  // Assertions
  ////////////////////////////////////////////////////
  // The secondary partition has no clk_i or rst_ni. Its assertions use the clock and reset of its
  // first source.
  `ASSERT_KNOWN(ClocksKnownO_A, clocks_secondary_o, clk_aon_i, !rst_aon_ni)
  `ASSERT_KNOWN(PwrMgrKnownO_A, pwr_o, clk_aon_i, !rst_aon_ni)
  `ASSERT_KNOWN(IntraipKnownO_A, intraip_s2p_o, clk_aon_i, !rst_aon_ni)
endmodule // clkmgr_part_secondary
