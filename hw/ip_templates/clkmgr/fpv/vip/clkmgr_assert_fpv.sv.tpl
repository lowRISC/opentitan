// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
//
// Assumptions, clock checks and covers of the clkmgr formal testbench for top_${topname}.
<%
from ipgen.clkmgr_gen import get_all_srcs
from ipgen.manager_split import clkmgr_out_clks


def camel(name):
  return ''.join(part.capitalize() for part in name.split('_'))


all_srcs = get_all_srcs(src_clks, derived_clks)
out_primary = clkmgr_out_clks(typed_clocks, 'primary')
ft_clks = typed_clocks['ft_clks']


def out(clk):
  return ('clocks_o.' if clk in out_primary else 'clocks_secondary_o.') + clk


def all_equal(clks, src):
  return ' &&\n          '.join('%s == %s' % (out(clk), src) for clk in clks)


# The free-running always-on clocks leave from the secondary partition. The power-up clocks of the
# root sources are not divided, and the testbench drives every root source from the formal clock.
aon_clks = [clk for clk, sig in ft_clks.items() if all_srcs[sig['src_name']]['aon']
            and 'secondary' in sig.get('out_partitions', ['secondary'])]
powerup_clks = [clk for clk, sig in ft_clks.items() if not all_srcs[sig['src_name']]['aon']
                and sig['src_name'] not in derived_clks]
# The always-on clocks gated into the Main power domain leave from the primary partition.
aon_gated_clks = [clk for clk, sig in ft_clks.items() if all_srcs[sig['src_name']]['aon']
                  and 'secondary' not in sig.get('out_partitions', ['secondary'])]
# The clocks that both partitions output: the secondary partition passes on the primary's.
out_secondary = clkmgr_out_clks(typed_clocks, 'secondary')
shared_clks = [clk for clk in out_secondary if clk in out_primary]
# The source clocks with a root clock gate, which pwrmgr turns on and off.
root_srcs = [name for name, src in src_clks.items() if not src['aon']]
%>\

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
% for src in root_srcs:
  `ASSUME(StatusAnswers_PwrmgrWaitsForStatus${camel(src)}_M,
          !$stable(pwr_i.${src}_ip_clk_en) |-> $past(pwr_o.${src}_status == pwr_i.${src}_ip_clk_en),
          clk_i, !rst_ni)
% endfor

  // The free running always on clocks equal the always on clock, and the undivided power up clocks
  // equal their source. Each check has a High copy on the falling edge for the high phase.
  `ASSERT(PathFreeRunning_AonClocksRun_A,
          ${all_equal(aon_clks, 'aon_clk_i')},
          clk_i, !rst_ni)
  `ASSERT(PathFreeRunning_AonClocksRunHigh_A,
          ${all_equal(aon_clks, 'aon_clk_i')},
          !clk_i, !rst_ni)
  `ASSERT(PathFreeRunning_PowerupClocksRun_A,
          ${all_equal(powerup_clks, 'clk_i')},
          clk_i, !rst_ni)
  `ASSERT(PathFreeRunning_PowerupClocksRunHigh_A,
          ${all_equal(powerup_clks, 'clk_i')},
          !clk_i, !rst_ni)
% if aon_gated_clks:

  // While main_pd_aon_clk_en is 1, the gated always on clocks equal the always on clock.
  `ASSERT(PathAonGate_RunsWhileOn_A,
          ${all_equal(aon_gated_clks, 'aon_clk_i')},
          clk_i, !rst_ni)
  `ASSERT(PathAonGate_RunsWhileOnHigh_A,
          ${all_equal(aon_gated_clks, 'aon_clk_i')},
          !clk_i, !rst_ni)
% endif
% if shared_clks:

  // Each clock that the secondary partition passes on equals the primary's.
  `ASSERT(Hookup_SecondaryClocksMatch_A,
          ${' &&\n          '.join('clocks_secondary_o.%s == clocks_o.%s' % (clk, clk) for clk in shared_clks)},
          clk_i, !rst_ni)
  `ASSERT(Hookup_SecondaryClocksMatchHigh_A,
          ${' &&\n          '.join('clocks_secondary_o.%s == clocks_o.%s' % (clk, clk) for clk in shared_clks)},
          !clk_i, !rst_ni)
% endif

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
% for clk in out_primary:
  `COVER(${camel(clk)}Rises_C, 1'b1, clocks_o.${clk}, !rst_ni)
% endfor

  // Each secondary output clock rises.
% for clk in clkmgr_out_clks(typed_clocks, 'secondary'):
  `COVER(Secondary${camel(clk)}Rises_C, 1'b1, clocks_secondary_o.${clk}, !rst_ni)
% endfor

endmodule : clkmgr_assert_fpv
