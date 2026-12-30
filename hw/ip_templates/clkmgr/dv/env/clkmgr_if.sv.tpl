// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
<%
from ipgen.clkmgr_gen import (get_all_srcs, get_hint_targets, get_rg_srcs,
                               get_sw_clk_keys)
from collections import OrderedDict
from ipgen.manager_split import clkmgr_out_clks
from topgen.lib import Name
rg_srcs = get_rg_srcs(typed_clocks)
hint_targets = get_hint_targets(typed_clocks)
sw_clk_keys = get_sw_clk_keys(typed_clocks)
all_clocks = OrderedDict({clk: None for clk in typed_clocks['ft_clks'].keys()})
all_clocks.update({clk: None for clk in typed_clocks['hint_clks'].keys()})
all_clocks.update({clk: None for clk in typed_clocks['rg_clks'].keys()})
all_clocks.update({clk: None for clk in typed_clocks['sw_clks'].keys()})
primary_out = clkmgr_out_clks(typed_clocks, 'primary')
%>\
//
// clkmgr interface.

interface clkmgr_if (
  input logic clk,
  input logic rst_n,
% for src in sorted(src_clks.values(), key=lambda s: s['name']):
<% sep = "" if loop.last else "," %>\
  input logic rst_${src['name']}_n${sep}
% endfor
);
  import uvm_pkg::*;
  import clkmgr_env_pkg::*;

  // The ports to the dut side.

  localparam int LcTxTWidth = $bits(lc_ctrl_pkg::lc_tx_t);

  // Encodes the transactional units that are idle.
  mubi_hintables_t idle_i;

  // pwrmgr req contains ip_clk_en, set to enable the gated clocks.
  pwrmgr_pkg::pwr_clk_req_t pwr_i;

  // outputs clk_status: transitions to 1 if all clocks are enabled, and
  // to 0 when all are disabled.
  pwrmgr_pkg::pwr_clk_rsp_t pwr_o;

  // scanmode_i == MuBi4True defeats all clock gating.
  prim_mubi_pkg::mubi4_t scanmode_i;

  // The power manager's enable of the gated copy of the always-on clock, which the secondary
  // partition gives the primary partition. Nothing powers the primary partition's domain down here,
  // so it starts open, as the power manager keeps it while that domain is up.
  logic main_pd_aon_clk_en = 1'b1;

% if ext_clk_bypass:
  // Life cycle enables clock bypass functionality.
  lc_ctrl_pkg::lc_tx_t lc_hw_debug_en_i;

  // Life cycle clock bypass request and clkmgr ack.
  lc_ctrl_pkg::lc_tx_t lc_clk_byp_req;
  lc_ctrl_pkg::lc_tx_t lc_clk_byp_ack;
  // clkmgr clock bypass request for io clocks and ast ack: triggered by lc_clk_byp_req.
  prim_mubi_pkg::mubi4_t io_clk_byp_req;
  prim_mubi_pkg::mubi4_t io_clk_byp_ack;
  // clkmgr clock bypass request for all clocks and ast ack: triggered by software.
  prim_mubi_pkg::mubi4_t all_clk_byp_req;
  prim_mubi_pkg::mubi4_t all_clk_byp_ack;

  prim_mubi_pkg::mubi4_t div_step_down_req;
  prim_mubi_pkg::mubi4_t calib_rdy;
  prim_mubi_pkg::mubi4_t hi_speed_sel;

% endif
  prim_mubi_pkg::mubi4_t jitter_en_o;

  // The clocks that the two partitions output, from the testbench.
  clkmgr_pkg::clkmgr_out_primary_t clocks_primary;
  clkmgr_pkg::clkmgr_out_secondary_t clocks_secondary;

  // Every clock of the clock manager, as the single power-domain clock manager output them. Each
  // clock comes from a partition that outputs it, the primary if both do.
  typedef struct packed {
% for clk in all_clocks:
    logic ${clk};
% endfor
  } clkmgr_out_t;
  clkmgr_out_t clocks_o;
% for clk in all_clocks:
  assign clocks_o.${clk} = ${'clocks_primary' if clk in primary_out else 'clocks_secondary'}.${clk};
% endfor

  // Internal DUT signals.
  // ICEBOX(lowrisc/opentitan#18379): This is a core env component (i.e. reusable entity) that
  // makes hierarchical references into the DUT. A better strategy would be to bind this interface
  // to the DUT in tb.sv and use relative paths instead.
`ifndef CLKMGR_HIER
  // The registers and the measurements are in the primary partition of the clkmgr.
  `define CLKMGR_HIER tb.dut_primary
`endif

  // The CSR values from the testbench side.
  clk_enables_t clk_enables_csr;
  always_comb
    clk_enables_csr = '{
% for clk_name in list(reversed(typed_clocks['sw_clks'])):
<% sep = "" if loop.last else "," %>\
    % if len(typed_clocks['sw_clks']) == 1:
      ${clk_name.removeprefix('clk_')}_en: `CLKMGR_HIER.reg2hw.clk_enables.q${sep}
    % else:
      ${clk_name.removeprefix('clk_')}_en: `CLKMGR_HIER.reg2hw.clk_enables.${clk_name}_en.q${sep}
    % endif
% endfor
    };

  clk_hints_t clk_hints_csr;
  always_comb
    clk_hints_csr = '{
% for target in list(reversed(hint_targets)):
<% sep = '' if loop.last else ',' %>\
    ${target}: `CLKMGR_HIER.reg2hw.clk_hints.clk_main_${target}_hint.q${sep}
% endfor
  };

  clk_hints_t clk_hints_status_csr;
  always_comb
    clk_hints_status_csr = '{
% for target in list(reversed(hint_targets)):
<% sep = '' if loop.last else ',' %>\
                             ${target}: `CLKMGR_HIER.u_reg.clk_hints_status_clk_main_${target}_val_qs${sep}
% endfor
                             };
% if ext_clk_bypass:

  prim_mubi_pkg::mubi4_t extclk_ctrl_csr_sel;
  always_comb begin
    extclk_ctrl_csr_sel = prim_mubi_pkg::mubi4_t'(`CLKMGR_HIER.reg2hw.extclk_ctrl.sel.q);
  end

  prim_mubi_pkg::mubi4_t extclk_ctrl_csr_step_down;
  always_comb begin
    extclk_ctrl_csr_step_down = prim_mubi_pkg::mubi4_t'(
        `CLKMGR_HIER.reg2hw.extclk_ctrl.hi_speed_sel.q);
  end

% endif
  prim_mubi_pkg::mubi4_t jitter_enable_csr;
  always_comb begin
    jitter_enable_csr = prim_mubi_pkg::mubi4_t'(`CLKMGR_HIER.reg2hw.jitter_enable.q);
  end

% for src in rg_srcs:
  freq_measurement_t ${src}_freq_measurement;
  logic ${src}_timeout_err;
  always @(posedge `CLKMGR_HIER.u_${src}_meas.u_meas.clk_i) begin
    if (`CLKMGR_HIER.u_${src}_meas.u_meas.valid_o) begin
<% spc = " " * (len("      ") + len(src) + len("_freq_measurement = '{")) %>\
      ${src}_freq_measurement = '{valid: `CLKMGR_HIER.u_${src}_meas.u_meas.valid_o,
${spc}slow: `CLKMGR_HIER.u_${src}_meas.u_meas.slow_o,
${spc}fast: `CLKMGR_HIER.u_${src}_meas.u_meas.fast_o};
      `uvm_info("clkmgr_if", $sformatf(
                "Sampled coverage for ClkMesr${Name.to_camel_case(src)} as %p", ${src}_freq_measurement), UVM_HIGH)
    end
  end
  always_comb ${src}_timeout_err = `CLKMGR_HIER.u_${src}_meas.timeout_err_o;

% endfor
% if main_clk_div:

  // The measurement of the main clock is counting.
  logic main_meas_running;
  always_comb main_meas_running = `CLKMGR_HIER.u_main_meas.u_meas.cnt_en;
% endif

  function automatic void update_idle(mubi_hintables_t value);
    idle_i = value;
  endfunction

% for src in sorted(src_clks.values(), key=lambda s: s['name']):
  % if not src['aon']:
  function automatic void update_${src['name']}_ip_clk_en(bit value);
    pwr_i.${src['name']}_ip_clk_en = value;
  endfunction

  % endif
% endfor
  function automatic void update_scanmode(prim_mubi_pkg::mubi4_t value);
    scanmode_i = value;
  endfunction

% if ext_clk_bypass:
  function automatic void update_calib_rdy(prim_mubi_pkg::mubi4_t value);
    calib_rdy = value;
  endfunction

  function automatic void update_lc_debug_en(lc_ctrl_pkg::lc_tx_t value);
    lc_hw_debug_en_i = value;
  endfunction

  function automatic void update_lc_clk_byp_req(lc_ctrl_pkg::lc_tx_t value);
    lc_clk_byp_req = value;
  endfunction

  function automatic void update_all_clk_byp_ack(prim_mubi_pkg::mubi4_t value);
    `uvm_info("clkmgr_if", $sformatf("In clkmgr_if update_all_clk_byp_ack with %b", value),
              UVM_MEDIUM)
    all_clk_byp_ack = value;
  endfunction

  function automatic void update_div_step_down_req(prim_mubi_pkg::mubi4_t value);
    `uvm_info("clkmgr_if", $sformatf("In clkmgr_if update_div_step_down_req with %b", value),
              UVM_MEDIUM)
    div_step_down_req = value;
  endfunction

  function automatic void update_io_clk_byp_ack(prim_mubi_pkg::mubi4_t value);
    io_clk_byp_ack = value;
  endfunction

% endif
  function automatic void force_high_starting_count(clk_mesr_e clk);
    `uvm_info("clkmgr_if", $sformatf("Forcing count of %0s to all 1.", clk.name()), UVM_MEDIUM)
    case (clk)
% for src in rg_srcs:
      ClkMesr${Name.to_camel_case(src)}: `CLKMGR_HIER.u_${src}_meas.u_meas.cnt = '1;
% endfor
      default: ;
    endcase
  endfunction

% if main_clk_div:
  // Inject a fault into one of the two copies of the main clock divider.
  // The clock gate is transparent while the clock is low, so this starts with a falling edge.
% for copy in range(2):
  task automatic inject_main_clk_div_copy${copy}_fault(main_clk_div_fault_e fault);
    if (fault == MainClkDivFlipValue) begin
      @(negedge `CLKMGR_HIER.clk_main_undiv);
      `CLKMGR_HIER.u_main_sw_div.gen_copies[${copy}].div_q =
          ~`CLKMGR_HIER.u_main_sw_div.gen_copies[${copy}].div_q;
    end else begin
      // Wait for a cycle where the fault makes a difference.
      do @(negedge `CLKMGR_HIER.clk_main_undiv);
      while (`CLKMGR_HIER.u_main_sw_div.gen_copies[${copy}].clk_en !=
             (fault == MainClkDivSkipCycle));
      if (fault == MainClkDivSkipCycle) begin
        force `CLKMGR_HIER.u_main_sw_div.gen_copies[${copy}].clk_en = 1'b0;
      end else begin
        force `CLKMGR_HIER.u_main_sw_div.gen_copies[${copy}].clk_en = 1'b1;
      end
      @(negedge `CLKMGR_HIER.clk_main_undiv);
      release `CLKMGR_HIER.u_main_sw_div.gen_copies[${copy}].clk_en;
    end
  endtask

% endfor
  task automatic inject_main_clk_div_copy_fault(int copy, main_clk_div_fault_e fault);
    if (copy == 0) inject_main_clk_div_copy0_fault(fault);
    else inject_main_clk_div_copy1_fault(fault);
  endtask

  // Flip bits of the divider value that both copies of the main clock divider receive.
  logic [3:0] main_clk_div_forced;
  task automatic force_main_clk_div_value(logic [3:0] mask);
    main_clk_div_forced = `CLKMGR_HIER.u_main_sw_div.div_i ^ mask;
    force `CLKMGR_HIER.u_main_sw_div.div_i = prim_mubi_pkg::mubi4_t'(main_clk_div_forced);
  endtask

  task automatic release_main_clk_div_value();
    release `CLKMGR_HIER.u_main_sw_div.div_i;
  endtask

  // Turn the assertions for the pulses of the divided main clock on or off.
  function automatic void control_main_clk_div_assert(bit enable);
    if (enable) begin
      $asserton(0, `CLKMGR_HIER.u_main_sw_div.clkmgr_sw_div_sva_if);
    end else begin
      $assertoff(0, `CLKMGR_HIER.u_main_sw_div.clkmgr_sw_div_sva_if);
    end
  endfunction

% endif
  task automatic init(mubi_hintables_t idle, prim_mubi_pkg::mubi4_t scanmode,
    % if ext_clk_bypass:
                      lc_ctrl_pkg::lc_tx_t lc_debug_en = lc_ctrl_pkg::Off,
                      lc_ctrl_pkg::lc_tx_t lc_clk_byp_req = lc_ctrl_pkg::Off,
    % endif
                      prim_mubi_pkg::mubi4_t calib_rdy = prim_mubi_pkg::MuBi4True);
    `uvm_info("clkmgr_if", "In clkmgr_if init", UVM_MEDIUM)
  % if ext_clk_bypass:
    update_calib_rdy(calib_rdy);
  % endif
    update_idle(idle);
  % if ext_clk_bypass:
    update_lc_clk_byp_req(lc_clk_byp_req);
    update_lc_debug_en(lc_debug_en);
  % endif
    update_scanmode(scanmode);
  % if ext_clk_bypass:
    update_all_clk_byp_ack(prim_mubi_pkg::MuBi4False);
  % endif
  endtask

  // Pipeline signals that go through synchronizers with the target clock domain's clock.
  // thus the PIPELINE_DEPTH is 2.

  // Use clocking blocks clocked by the target clock domain's clock to transfer relevant
  // control signals back to the scoreboard.
  localparam int PIPELINE_DEPTH = 2;

  // Pipelines and clocking blocks for peripheral clocks.

%for sw_clk, clk in typed_clocks['sw_clks'].items():
<%
  clk_name = sw_clk_keys[sw_clk]
  src_name = clk['src_name']
  if src_name in derived_clks:
    root_name = derived_clks[src_name]['src']['name']
  else:
    root_name = src_name
%>\
  logic [PIPELINE_DEPTH-1:0] clk_enable_${clk_name}_ffs;
  logic [PIPELINE_DEPTH-1:0] ip_clk_en_${clk_name}_ffs;
  always @(posedge clocks_o.clk_${src_name}_powerup or negedge rst_${root_name}_n) begin
    if (rst_${root_name}_n) begin
      clk_enable_${clk_name}_ffs <= {
        clk_enable_${clk_name}_ffs[PIPELINE_DEPTH-2:0], clk_enables_csr.${sw_clk.removeprefix('clk_')}_en
      };
      ip_clk_en_${clk_name}_ffs <= {
        ip_clk_en_${clk_name}_ffs[PIPELINE_DEPTH-2:0], pwr_i.${root_name}_ip_clk_en
      };
    end else begin
      clk_enable_${clk_name}_ffs <= '0;
      ip_clk_en_${clk_name}_ffs  <= '0;
    end
  end
  clocking peri_${clk_name}_cb @(posedge clocks_o.clk_${src_name}_powerup or negedge rst_${root_name}_n);
    input ip_clk_en = ip_clk_en_${clk_name}_ffs[PIPELINE_DEPTH-1];
    input clk_enable = clk_enable_${clk_name}_ffs[PIPELINE_DEPTH-1];
  endclocking

% endfor
  // Pipelining and clocking block for transactional unit clocks.
  logic [PIPELINE_DEPTH-1:0][NUM_TRANS-1:0] clk_hints_ffs;
  logic [PIPELINE_DEPTH-1:0]                trans_clk_en_ffs;
  always @(posedge clocks_o.clk_main_powerup or negedge rst_main_n) begin
    if (rst_main_n) begin
      clk_hints_ffs <= {clk_hints_ffs[PIPELINE_DEPTH-2:0], clk_hints_csr};
      trans_clk_en_ffs <= {trans_clk_en_ffs[PIPELINE_DEPTH-2:0], pwr_i.main_ip_clk_en};
    end else begin
      clk_hints_ffs <= '0;
      trans_clk_en_ffs <= '0;
    end
  end
  clocking trans_cb @(posedge clocks_o.clk_main_powerup or negedge rst_main_n);
    input ip_clk_en = trans_clk_en_ffs[PIPELINE_DEPTH-1];
    input clk_hints = clk_hints_ffs[PIPELINE_DEPTH-1];
    input idle_i;
  endclocking

% if ext_clk_bypass:
  // Pipelining and clocking block for external clock bypass. The divisor control is
  // triggered by an ast ack, which goes through synchronizers.
  logic step_down_ff;
  always @(posedge clk) begin
    if (rst_n) begin
      step_down_ff <= io_clk_byp_ack == prim_mubi_pkg::MuBi4True;
    end else begin
      step_down_ff <= 1'b0;
    end
  end

% endif
  clocking clk_cb @(posedge clk);
  % if ext_clk_bypass:
    input calib_rdy;
    input extclk_ctrl_csr_sel;
    input extclk_ctrl_csr_step_down;
    input lc_hw_debug_en_i;
    input io_clk_byp_req;
    input lc_clk_byp_req;
    input step_down = step_down_ff;
  % endif
    input jitter_enable_csr;
  endclocking

endinterface
