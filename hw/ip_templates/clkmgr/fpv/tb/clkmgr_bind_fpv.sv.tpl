// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
//
// Binds of the clkmgr formal testbench for top_${topname}.
<%
import textwrap
from ipgen.clkmgr_gen import get_rg_srcs
from ipgen.manager_split import clkmgr_out_clks, clkmgr_split_srcs
_, aon_src = clkmgr_split_srcs(src_clks)
aon = aon_src['name']
rg_srcs = get_rg_srcs(typed_clocks)
# A generated clock is a field of clocks_o if the primary partition's power domain uses it, and a
# local net otherwise, the same as in the RTL.
out_clks = clkmgr_out_clks(typed_clocks, 'primary')
def gen_dst(k):
    return f"clocks_o.{k}" if k in out_clks else f"{k}_gen"
# The block DV's clock-control checks that this testbench binds, for the comment above them.
dv_checks = (['the root enables against the status to pwrmgr', 'the software gates',
              'the clock gating indications'] + (['the division'] if derived_clks else []) +
             (['the external clock'] if ext_clk_bypass else []))
dv_list = ', '.join(dv_checks[:-1]) + ' and ' + dv_checks[-1]
dv_comment = textwrap.fill(
    'The block DV clock control checks from dv/sva, bound as dv/sva/clkmgr_bind.sv binds them. '
    'They check %s. The always on cg_en check is left out, as it only checks the initial value.'
    % dv_list,
    width=100, initial_indent='// ', subsequent_indent='// ', break_long_words=False,
    break_on_hyphens=False)
%>\

// The testbench's own assumptions, checks and covers.
bind clkmgr_tb clkmgr_assert_fpv tb_i (
  .clk_i, .rst_ni, .aon_clk_i(clk_${aon}), .scanmode_i, .main_pd_aon_clk_en_i, .pwr_i, .pwr_o,
  .clocks_o, .clocks_secondary_o, .alert_rx_i, .alert_tx_o
);

// TLUL protocol checks on the register interface. Requests are assumed and answers are checked.
bind clkmgr_part_primary tlul_assert #(.EndpointType("Device")) tlul_assert_device (
  .clk_i, .rst_ni, .h2d(tl_i), .d2h(tl_o)
);

// CSR checks generated from data/clkmgr.hjson.
bind clkmgr_part_primary clkmgr_csr_assert_fpv csr_assert_i (
  .clk_i, .rst_ni, .h2d(tl_i), .d2h(tl_o)
);

${dv_comment}
//
// Not bound in V1, because they rely on how the DV sequences drive the inputs.
% if typed_clocks['hint_clks']:
// - clkmgr_trans_sva_if, left to the V2 testpoint path_hint_gate.
% endif
% if ext_clk_bypass:
// - clkmgr_lost_calib_regwen_sva_if and clkmgr_lost_calib_ctrl_en_sva_if, left to the V2
//   testpoint calib_loss.
% endif
% for src_clk in src_clks.values():
  % if not src_clk['aon']:
<% is_usb = 1 if src_clk['name'] == 'usb' else 0 %>\
bind clkmgr_part_primary clkmgr_pwrmgr_sva_if #(.IS_USB(${is_usb})) clkmgr_pwrmgr_${src_clk['name']}_sva_if (
  .clk_i,
  .rst_ni,
  .clk_en(intraip_s2p_i.${src_clk['name']}_ip_clk_en),
  .status(intraip_p2s_o.${src_clk['name']}_status)
);

  % endif
% endfor
% for sw_clk, attr in typed_clocks['sw_clks'].items():
<%
  src_clk = derived_clks[attr['src_name']]['src'] if attr['src_name'] in derived_clks else src_clks[attr['src_name']]
%>\
bind clkmgr_part_primary clkmgr_gated_clock_sva_if clkmgr_${sw_clk.removeprefix('clk_')}_sva_if (
  .clk(${gen_dst(f"clk_{attr['src_name']}_powerup")}),
  .rst_n(rst_${attr['src_name']}_ni),
  .ip_clk_en(intraip_s2p_i.${src_clk['name']}_ip_clk_en),
  .sw_clk_en(${sw_clk}_sw_en),
  .scanmode(intraip_s2p_i.scanmode == prim_mubi_pkg::MuBi4True),
  .gated_clk(${gen_dst(sw_clk)})
);

% endfor
// The same gated clock check on each clock with only a root gate. The block DV does not bind these.
% for rg_clk, attr in sorted(typed_clocks['rg_clks'].items(), key=lambda p: p[0]):
<%
  src_clk = derived_clks[attr['src_name']]['src'] if attr['src_name'] in derived_clks else src_clks[attr['src_name']]
%>\
bind clkmgr_part_primary clkmgr_gated_clock_sva_if clkmgr_${rg_clk.removeprefix('clk_')}_root_sva_if (
  .clk(${gen_dst(f"clk_{attr['src_name']}_powerup")}),
  .rst_n(rst_${attr['src_name']}_ni),
  .ip_clk_en(intraip_s2p_i.${src_clk['name']}_ip_clk_en),
  .sw_clk_en(1'b1),
  .scanmode(intraip_s2p_i.scanmode == prim_mubi_pkg::MuBi4True),
  .gated_clk(${gen_dst(rg_clk)})
);

% endfor
% if ext_clk_bypass:
bind clkmgr_part_primary clkmgr_extclk_sva_if clkmgr_extclk_sva_if (
  .clk_i,
  .rst_ni,
  .extclk_ctrl_sel(extclk_ctrl_sel),
  .extclk_ctrl_hi_speed_sel(extclk_ctrl_hi_speed_sel),
  .lc_hw_debug_en_i,
  .lc_clk_byp_req_i,
  .io_clk_byp_req_o,
  .all_clk_byp_req_o,
  .hi_speed_sel_o
);

% endif
% for name, dc in derived_clks.items():
bind clkmgr_part_primary clkmgr_div_sva_if #(
  .DIV(${dc['div']})
) clkmgr_div${dc['div']}_sva_if (
  .clk(${gen_dst(f"clk_{dc['src']['name']}_powerup")}),
  .rst_n(rst_ni),
  .maybe_divided_clk(${gen_dst(f"clk_{dc['name']}_powerup")}),
  .div_step_down_req_i(div_step_down_req_i == prim_mubi_pkg::MuBi4True),
  .scanmode(intraip_s2p_i.scanmode == prim_mubi_pkg::MuBi4True)
);

% endfor
% for clk, sig in sorted(typed_clocks['rg_clks'].items(), key=lambda p: p[0]):
<% suffix = clk.split('clk_')[-1] %>\
bind clkmgr_part_primary clkmgr_cg_en_sva_if clkmgr_cg_${suffix} (
  .clk(clk_${sig['src_name']}),
  .rst_n(rst_${sig['src_name']}_ni),
  .ip_clk_en(clk_${sig['src_name']}_en),
  .sw_clk_en(1'b1),
  .scanmode(prim_mubi_pkg::MuBi4False),
  .cg_en(cg_en_o.${suffix} == prim_mubi_pkg::MuBi4True)
);

% endfor
% for clk, sig in typed_clocks['sw_clks'].items():
<% suffix = clk.split('clk_')[-1] %>\
bind clkmgr_part_primary clkmgr_cg_en_sva_if clkmgr_cg_${suffix} (
  .clk(clk_${sig['src_name']}),
  .rst_n(rst_${sig['src_name']}_ni),
  .ip_clk_en(clk_${sig['src_name']}_en),
  .sw_clk_en(${clk}_sw_en),
  .scanmode(prim_mubi_pkg::MuBi4False),
  .cg_en(cg_en_o.${suffix} == prim_mubi_pkg::MuBi4True)
);

% endfor
% for clk, sig in typed_clocks['hint_clks'].items():
<% suffix = clk.split('clk_')[-1] %>\
bind clkmgr_part_primary clkmgr_cg_en_sva_if clkmgr_cg_${suffix} (
  .clk(clk_${sig['src_name']}_i),
  .rst_n(rst_${sig['src_name']}_ni),
  .ip_clk_en(clk_${sig['src_name']}_en),
  .sw_clk_en(u_${clk}_trans.sw_hint_synced || !u_${clk}_trans.idle_valid),
  .scanmode(prim_mubi_pkg::MuBi4False),
  .cg_en(cg_en_o.${suffix} == prim_mubi_pkg::MuBi4True)
);
  % if not loop.last:

  % endif
% endfor
