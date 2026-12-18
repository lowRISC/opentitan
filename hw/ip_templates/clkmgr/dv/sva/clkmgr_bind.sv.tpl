// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
<%
from ipgen.clkmgr_gen import get_rg_srcs
from ipgen.manager_split import clkmgr_out_clks
rg_srcs = get_rg_srcs(typed_clocks)
# A generated clock is a field of clocks_o if the primary partition's power domain uses it, and a
# local net otherwise, the same as in the RTL.
out_clks = clkmgr_out_clks(typed_clocks, 'primary')
def gen_dst(k):
    return f"clocks_o.{k}" if k in out_clks else f"{k}_gen"
%>\

module clkmgr_bind;

  // Everything that these assertions check is in the primary partition of the clkmgr. So the
  // assertions bind to clkmgr_part_primary, wherever a top or the block-level testbench
  // instantiates it. They see the power manager's requests and the statuses in the intra-IP
  // structs, and the clocks it outputs (clocks_o).
`ifndef GATE_LEVEL
  bind clkmgr_part_primary tlul_assert #(
    .EndpointType("Device")
  ) tlul_assert_device (.clk_i, .rst_ni, .h2d(tl_i), .d2h(tl_o));

  // In top-level testbench, do not bind the csr_assert_fpv to reduce simulation time.
`ifndef TOP_LEVEL_DV
  bind clkmgr_part_primary clkmgr_csr_assert_fpv clkmgr_csr_assert (
    .clk_i,
    .rst_ni,
    .h2d(tl_i),
    .d2h(tl_o)
  );
`endif

% for src_clk in src_clks.values():
  % if src_clk['name'] != 'aon':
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
  // Assertions for transactional clocks.
% for clk, sig in typed_clocks['hint_clks'].items():
  bind clkmgr_part_primary clkmgr_trans_sva_if clkmgr_${sig['endpoint_ip']}_trans_sva_if (
  % if main_clk_div and sig['src_name'] == 'main':
    // The clock after the software controlled divider.
    .clk(clk_main),
  % else:
    .clk(clk_${sig['src_name']}_i),
  % endif
    .rst_n(rst_${sig['src_name']}_ni),
    // A single hint makes each hint register a single field.
% if len(typed_clocks['hint_clks']) > 1:
    .hint(reg2hw.clk_hints.${clk}_hint.q),
% else:
    .hint(reg2hw.clk_hints.q),
% endif
    .idle(idle_i[clkmgr_pkg::${hint_names[clk]}] == prim_mubi_pkg::MuBi4True),
    .scanmode(intraip_s2p_i.scanmode == prim_mubi_pkg::MuBi4True),
% if len(typed_clocks['hint_clks']) > 1:
    .status(hw2reg.clk_hints_status.${clk}_val.d),
% else:
    .status(hw2reg.clk_hints_status.d),
% endif
    .trans_clk(${gen_dst(clk)})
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
% if main_clk_div:
  bind clkmgr_sw_div clkmgr_sw_div_sva_if clkmgr_sw_div_sva_if (
    .clk(clk_i),
    .rst_n(rst_ni),
    .div(gen_copies[0].div_q),
    .div_invalid(div_invalid),
    .divided_clk(clk_o),
    .scanmode(scanmode_i == prim_mubi_pkg::MuBi4True)
  );

% endif
  // AON clock gating enables.
% for clk in sorted(typed_clocks['ft_clks']):
<% suffix = clk.split('clk_')[-1] %>\
  bind clkmgr_part_primary clkmgr_aon_cg_en_sva_if clkmgr_aon_cg_${suffix} (
    .cg_en(cg_en_o.${suffix} == prim_mubi_pkg::MuBi4True)
  );

% endfor
  // Non-AON clock gating enables with no software control.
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
  // Software controlled gating enables.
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

%endfor
  // Hint controlled gating enables.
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

 % endfor
% if ext_clk_bypass:
  // Calibration assertions.
  bind clkmgr_part_primary clkmgr_lost_calib_regwen_sva_if clkmgr_lost_calib_regwen_sva_if (
    .clk(clk_i),
    .rst_n(rst_ni),
    .calib_rdy(calib_rdy_i),
    .meas_ctrl_regwen(u_reg.measure_ctrl_regwen_qs)
  );

% for src in rg_srcs:
  bind clkmgr_part_primary clkmgr_lost_calib_ctrl_en_sva_if
    clkmgr_lost_calib_${src}_ctrl_en_sva_if (
    .clk(clk_i),
    .rst_n(rst_ni),
    .calib_rdy(calib_rdy_i),
    .meas_ctrl_en(u_reg.${src}_meas_ctrl_en_qs)
  );

% endfor
  bind clkmgr_part_primary clkmgr_sec_cm_checker_assert #(
    .NumDivClks(${len(derived_clks)})
  ) clkmgr_sec_cm_checker_assert (
    .clk_i,
    .rst_ni,
    .all_clk_byp_req_o,
    .lc_hw_debug_en_i,
    .lc_clk_byp_req_i,
    .lc_clk_byp_ack_o,
    .io_clk_byp_req_o,
    // internal signal is picked due to inconsistent t->f, f->t delay
    .io_clk_byp_ack(u_clkmgr_byp.io_clk_byp_ack),
    // internal signal is picked due to inconsistent input to signal delay
    .step_down_acks_sync(u_clkmgr_byp.step_down_acks_sync),
    .extclk_ctrl_sel(extclk_ctrl_sel)
  );
% endif

`endif
endmodule : clkmgr_bind
