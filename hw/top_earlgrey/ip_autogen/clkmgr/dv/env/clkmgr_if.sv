// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
//
// clkmgr interface.

interface clkmgr_if (
  input logic clk,
  input logic rst_n,
  input logic rst_aon_n,
  input logic rst_io_n,
  input logic rst_main_n,
  input logic rst_usb_n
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

  prim_mubi_pkg::mubi4_t jitter_en_o;

  // The clocks that the two partitions output, from the testbench.
  clkmgr_pkg::clkmgr_out_primary_t clocks_primary;
  clkmgr_pkg::clkmgr_out_secondary_t clocks_secondary;

  // Every clock of the clock manager, as the single power-domain clock manager output them. Each
  // clock comes from a partition that outputs it, the primary if both do.
  typedef struct packed {
    logic clk_io_div4_powerup;
    logic clk_aon_powerup;
    logic clk_aon_gated_powerup;
    logic clk_main_powerup;
    logic clk_io_powerup;
    logic clk_usb_powerup;
    logic clk_aon_secure;
    logic clk_aon_gated_peri;
    logic clk_aon_peri;
    logic clk_aon_timers;
    logic clk_main_aes;
    logic clk_main_hmac;
    logic clk_main_kmac;
    logic clk_main_otbn;
    logic clk_io_div4_infra;
    logic clk_main_infra;
    logic clk_usb_infra;
    logic clk_io_infra;
    logic clk_io_div4_secure;
    logic clk_main_secure;
    logic clk_io_div4_timers;
    logic clk_io_div4_peri;
    logic clk_io_peri;
    logic clk_usb_peri;
    logic clk_io_spi_host1;
  } clkmgr_out_t;
  clkmgr_out_t clocks_o;
  assign clocks_o.clk_io_div4_powerup = clocks_primary.clk_io_div4_powerup;
  assign clocks_o.clk_aon_powerup = clocks_secondary.clk_aon_powerup;
  assign clocks_o.clk_aon_gated_powerup = clocks_primary.clk_aon_gated_powerup;
  assign clocks_o.clk_main_powerup = clocks_primary.clk_main_powerup;
  assign clocks_o.clk_io_powerup = clocks_primary.clk_io_powerup;
  assign clocks_o.clk_usb_powerup = clocks_primary.clk_usb_powerup;
  assign clocks_o.clk_aon_secure = clocks_secondary.clk_aon_secure;
  assign clocks_o.clk_aon_gated_peri = clocks_primary.clk_aon_gated_peri;
  assign clocks_o.clk_aon_peri = clocks_secondary.clk_aon_peri;
  assign clocks_o.clk_aon_timers = clocks_secondary.clk_aon_timers;
  assign clocks_o.clk_main_aes = clocks_primary.clk_main_aes;
  assign clocks_o.clk_main_hmac = clocks_primary.clk_main_hmac;
  assign clocks_o.clk_main_kmac = clocks_primary.clk_main_kmac;
  assign clocks_o.clk_main_otbn = clocks_primary.clk_main_otbn;
  assign clocks_o.clk_io_div4_infra = clocks_primary.clk_io_div4_infra;
  assign clocks_o.clk_main_infra = clocks_primary.clk_main_infra;
  assign clocks_o.clk_usb_infra = clocks_primary.clk_usb_infra;
  assign clocks_o.clk_io_infra = clocks_primary.clk_io_infra;
  assign clocks_o.clk_io_div4_secure = clocks_primary.clk_io_div4_secure;
  assign clocks_o.clk_main_secure = clocks_primary.clk_main_secure;
  assign clocks_o.clk_io_div4_timers = clocks_primary.clk_io_div4_timers;
  assign clocks_o.clk_io_div4_peri = clocks_primary.clk_io_div4_peri;
  assign clocks_o.clk_io_peri = clocks_primary.clk_io_peri;
  assign clocks_o.clk_usb_peri = clocks_primary.clk_usb_peri;
  assign clocks_o.clk_io_spi_host1 = clocks_primary.clk_io_spi_host1;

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
      io_spi_host1_en: `CLKMGR_HIER.reg2hw.clk_enables.clk_io_spi_host1_en.q,
      usb_peri_en: `CLKMGR_HIER.reg2hw.clk_enables.clk_usb_peri_en.q,
      io_peri_en: `CLKMGR_HIER.reg2hw.clk_enables.clk_io_peri_en.q,
      io_div4_peri_en: `CLKMGR_HIER.reg2hw.clk_enables.clk_io_div4_peri_en.q
    };

  clk_hints_t clk_hints_csr;
  always_comb
    clk_hints_csr = '{
    otbn: `CLKMGR_HIER.reg2hw.clk_hints.clk_main_otbn_hint.q,
    kmac: `CLKMGR_HIER.reg2hw.clk_hints.clk_main_kmac_hint.q,
    hmac: `CLKMGR_HIER.reg2hw.clk_hints.clk_main_hmac_hint.q,
    aes: `CLKMGR_HIER.reg2hw.clk_hints.clk_main_aes_hint.q
  };

  clk_hints_t clk_hints_status_csr;
  always_comb
    clk_hints_status_csr = '{
                             otbn: `CLKMGR_HIER.u_reg.clk_hints_status_clk_main_otbn_val_qs,
                             kmac: `CLKMGR_HIER.u_reg.clk_hints_status_clk_main_kmac_val_qs,
                             hmac: `CLKMGR_HIER.u_reg.clk_hints_status_clk_main_hmac_val_qs,
                             aes: `CLKMGR_HIER.u_reg.clk_hints_status_clk_main_aes_val_qs
                             };

  prim_mubi_pkg::mubi4_t extclk_ctrl_csr_sel;
  always_comb begin
    extclk_ctrl_csr_sel = prim_mubi_pkg::mubi4_t'(`CLKMGR_HIER.reg2hw.extclk_ctrl.sel.q);
  end

  prim_mubi_pkg::mubi4_t extclk_ctrl_csr_step_down;
  always_comb begin
    extclk_ctrl_csr_step_down = prim_mubi_pkg::mubi4_t'(
        `CLKMGR_HIER.reg2hw.extclk_ctrl.hi_speed_sel.q);
  end

  prim_mubi_pkg::mubi4_t jitter_enable_csr;
  always_comb begin
    jitter_enable_csr = prim_mubi_pkg::mubi4_t'(`CLKMGR_HIER.reg2hw.jitter_enable.q);
  end

  freq_measurement_t io_freq_measurement;
  logic io_timeout_err;
  always @(posedge `CLKMGR_HIER.u_io_meas.u_meas.clk_i) begin
    if (`CLKMGR_HIER.u_io_meas.u_meas.valid_o) begin
      io_freq_measurement = '{valid: `CLKMGR_HIER.u_io_meas.u_meas.valid_o,
                              slow: `CLKMGR_HIER.u_io_meas.u_meas.slow_o,
                              fast: `CLKMGR_HIER.u_io_meas.u_meas.fast_o};
      `uvm_info("clkmgr_if", $sformatf(
                "Sampled coverage for ClkMesrIo as %p", io_freq_measurement), UVM_HIGH)
    end
  end
  always_comb io_timeout_err = `CLKMGR_HIER.u_io_meas.timeout_err_o;

  freq_measurement_t io_div4_freq_measurement;
  logic io_div4_timeout_err;
  always @(posedge `CLKMGR_HIER.u_io_div4_meas.u_meas.clk_i) begin
    if (`CLKMGR_HIER.u_io_div4_meas.u_meas.valid_o) begin
      io_div4_freq_measurement = '{valid: `CLKMGR_HIER.u_io_div4_meas.u_meas.valid_o,
                                   slow: `CLKMGR_HIER.u_io_div4_meas.u_meas.slow_o,
                                   fast: `CLKMGR_HIER.u_io_div4_meas.u_meas.fast_o};
      `uvm_info("clkmgr_if", $sformatf(
                "Sampled coverage for ClkMesrIoDiv4 as %p", io_div4_freq_measurement), UVM_HIGH)
    end
  end
  always_comb io_div4_timeout_err = `CLKMGR_HIER.u_io_div4_meas.timeout_err_o;

  freq_measurement_t main_freq_measurement;
  logic main_timeout_err;
  always @(posedge `CLKMGR_HIER.u_main_meas.u_meas.clk_i) begin
    if (`CLKMGR_HIER.u_main_meas.u_meas.valid_o) begin
      main_freq_measurement = '{valid: `CLKMGR_HIER.u_main_meas.u_meas.valid_o,
                                slow: `CLKMGR_HIER.u_main_meas.u_meas.slow_o,
                                fast: `CLKMGR_HIER.u_main_meas.u_meas.fast_o};
      `uvm_info("clkmgr_if", $sformatf(
                "Sampled coverage for ClkMesrMain as %p", main_freq_measurement), UVM_HIGH)
    end
  end
  always_comb main_timeout_err = `CLKMGR_HIER.u_main_meas.timeout_err_o;

  freq_measurement_t usb_freq_measurement;
  logic usb_timeout_err;
  always @(posedge `CLKMGR_HIER.u_usb_meas.u_meas.clk_i) begin
    if (`CLKMGR_HIER.u_usb_meas.u_meas.valid_o) begin
      usb_freq_measurement = '{valid: `CLKMGR_HIER.u_usb_meas.u_meas.valid_o,
                               slow: `CLKMGR_HIER.u_usb_meas.u_meas.slow_o,
                               fast: `CLKMGR_HIER.u_usb_meas.u_meas.fast_o};
      `uvm_info("clkmgr_if", $sformatf(
                "Sampled coverage for ClkMesrUsb as %p", usb_freq_measurement), UVM_HIGH)
    end
  end
  always_comb usb_timeout_err = `CLKMGR_HIER.u_usb_meas.timeout_err_o;


  // The measurement of the main clock is counting.
  logic main_meas_running;
  always_comb main_meas_running = `CLKMGR_HIER.u_main_meas.u_meas.cnt_en;

  function automatic void update_idle(mubi_hintables_t value);
    idle_i = value;
  endfunction

  function automatic void update_io_ip_clk_en(bit value);
    pwr_i.io_ip_clk_en = value;
  endfunction

  function automatic void update_main_ip_clk_en(bit value);
    pwr_i.main_ip_clk_en = value;
  endfunction

  function automatic void update_usb_ip_clk_en(bit value);
    pwr_i.usb_ip_clk_en = value;
  endfunction

  function automatic void update_scanmode(prim_mubi_pkg::mubi4_t value);
    scanmode_i = value;
  endfunction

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

  function automatic void force_high_starting_count(clk_mesr_e clk);
    `uvm_info("clkmgr_if", $sformatf("Forcing count of %0s to all 1.", clk.name()), UVM_MEDIUM)
    case (clk)
      ClkMesrIo: `CLKMGR_HIER.u_io_meas.u_meas.cnt = '1;
      ClkMesrIoDiv4: `CLKMGR_HIER.u_io_div4_meas.u_meas.cnt = '1;
      ClkMesrMain: `CLKMGR_HIER.u_main_meas.u_meas.cnt = '1;
      ClkMesrUsb: `CLKMGR_HIER.u_usb_meas.u_meas.cnt = '1;
      default: ;
    endcase
  endfunction

  // Inject a fault into one of the two copies of the main clock divider.
  // The clock gate is transparent while the clock is low, so this starts with a falling edge.
  task automatic inject_main_clk_div_copy0_fault(main_clk_div_fault_e fault);
    if (fault == MainClkDivFlipValue) begin
      @(negedge `CLKMGR_HIER.clk_main_undiv);
      `CLKMGR_HIER.u_main_sw_div.gen_copies[0].div_q =
          ~`CLKMGR_HIER.u_main_sw_div.gen_copies[0].div_q;
    end else begin
      // Wait for a cycle where the fault makes a difference.
      do @(negedge `CLKMGR_HIER.clk_main_undiv);
      while (`CLKMGR_HIER.u_main_sw_div.gen_copies[0].clk_en !=
             (fault == MainClkDivSkipCycle));
      if (fault == MainClkDivSkipCycle) begin
        force `CLKMGR_HIER.u_main_sw_div.gen_copies[0].clk_en = 1'b0;
      end else begin
        force `CLKMGR_HIER.u_main_sw_div.gen_copies[0].clk_en = 1'b1;
      end
      @(negedge `CLKMGR_HIER.clk_main_undiv);
      release `CLKMGR_HIER.u_main_sw_div.gen_copies[0].clk_en;
    end
  endtask

  task automatic inject_main_clk_div_copy1_fault(main_clk_div_fault_e fault);
    if (fault == MainClkDivFlipValue) begin
      @(negedge `CLKMGR_HIER.clk_main_undiv);
      `CLKMGR_HIER.u_main_sw_div.gen_copies[1].div_q =
          ~`CLKMGR_HIER.u_main_sw_div.gen_copies[1].div_q;
    end else begin
      // Wait for a cycle where the fault makes a difference.
      do @(negedge `CLKMGR_HIER.clk_main_undiv);
      while (`CLKMGR_HIER.u_main_sw_div.gen_copies[1].clk_en !=
             (fault == MainClkDivSkipCycle));
      if (fault == MainClkDivSkipCycle) begin
        force `CLKMGR_HIER.u_main_sw_div.gen_copies[1].clk_en = 1'b0;
      end else begin
        force `CLKMGR_HIER.u_main_sw_div.gen_copies[1].clk_en = 1'b1;
      end
      @(negedge `CLKMGR_HIER.clk_main_undiv);
      release `CLKMGR_HIER.u_main_sw_div.gen_copies[1].clk_en;
    end
  endtask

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

  task automatic init(mubi_hintables_t idle, prim_mubi_pkg::mubi4_t scanmode,
                      lc_ctrl_pkg::lc_tx_t lc_debug_en = lc_ctrl_pkg::Off,
                      lc_ctrl_pkg::lc_tx_t lc_clk_byp_req = lc_ctrl_pkg::Off,
                      prim_mubi_pkg::mubi4_t calib_rdy = prim_mubi_pkg::MuBi4True);
    `uvm_info("clkmgr_if", "In clkmgr_if init", UVM_MEDIUM)
    update_calib_rdy(calib_rdy);
    update_idle(idle);
    update_lc_clk_byp_req(lc_clk_byp_req);
    update_lc_debug_en(lc_debug_en);
    update_scanmode(scanmode);
    update_all_clk_byp_ack(prim_mubi_pkg::MuBi4False);
  endtask

  // Pipeline signals that go through synchronizers with the target clock domain's clock.
  // thus the PIPELINE_DEPTH is 2.

  // Use clocking blocks clocked by the target clock domain's clock to transfer relevant
  // control signals back to the scoreboard.
  localparam int PIPELINE_DEPTH = 2;

  // Pipelines and clocking blocks for peripheral clocks.

  logic [PIPELINE_DEPTH-1:0] clk_enable_io_div4_ffs;
  logic [PIPELINE_DEPTH-1:0] ip_clk_en_io_div4_ffs;
  always @(posedge clocks_o.clk_io_div4_powerup or negedge rst_io_n) begin
    if (rst_io_n) begin
      clk_enable_io_div4_ffs <= {
        clk_enable_io_div4_ffs[PIPELINE_DEPTH-2:0], clk_enables_csr.io_div4_peri_en
      };
      ip_clk_en_io_div4_ffs <= {
        ip_clk_en_io_div4_ffs[PIPELINE_DEPTH-2:0], pwr_i.io_ip_clk_en
      };
    end else begin
      clk_enable_io_div4_ffs <= '0;
      ip_clk_en_io_div4_ffs  <= '0;
    end
  end
  clocking peri_io_div4_cb @(posedge clocks_o.clk_io_div4_powerup or negedge rst_io_n);
    input ip_clk_en = ip_clk_en_io_div4_ffs[PIPELINE_DEPTH-1];
    input clk_enable = clk_enable_io_div4_ffs[PIPELINE_DEPTH-1];
  endclocking

  logic [PIPELINE_DEPTH-1:0] clk_enable_io_peri_ffs;
  logic [PIPELINE_DEPTH-1:0] ip_clk_en_io_peri_ffs;
  always @(posedge clocks_o.clk_io_powerup or negedge rst_io_n) begin
    if (rst_io_n) begin
      clk_enable_io_peri_ffs <= {
        clk_enable_io_peri_ffs[PIPELINE_DEPTH-2:0], clk_enables_csr.io_peri_en
      };
      ip_clk_en_io_peri_ffs <= {
        ip_clk_en_io_peri_ffs[PIPELINE_DEPTH-2:0], pwr_i.io_ip_clk_en
      };
    end else begin
      clk_enable_io_peri_ffs <= '0;
      ip_clk_en_io_peri_ffs  <= '0;
    end
  end
  clocking peri_io_peri_cb @(posedge clocks_o.clk_io_powerup or negedge rst_io_n);
    input ip_clk_en = ip_clk_en_io_peri_ffs[PIPELINE_DEPTH-1];
    input clk_enable = clk_enable_io_peri_ffs[PIPELINE_DEPTH-1];
  endclocking

  logic [PIPELINE_DEPTH-1:0] clk_enable_usb_ffs;
  logic [PIPELINE_DEPTH-1:0] ip_clk_en_usb_ffs;
  always @(posedge clocks_o.clk_usb_powerup or negedge rst_usb_n) begin
    if (rst_usb_n) begin
      clk_enable_usb_ffs <= {
        clk_enable_usb_ffs[PIPELINE_DEPTH-2:0], clk_enables_csr.usb_peri_en
      };
      ip_clk_en_usb_ffs <= {
        ip_clk_en_usb_ffs[PIPELINE_DEPTH-2:0], pwr_i.usb_ip_clk_en
      };
    end else begin
      clk_enable_usb_ffs <= '0;
      ip_clk_en_usb_ffs  <= '0;
    end
  end
  clocking peri_usb_cb @(posedge clocks_o.clk_usb_powerup or negedge rst_usb_n);
    input ip_clk_en = ip_clk_en_usb_ffs[PIPELINE_DEPTH-1];
    input clk_enable = clk_enable_usb_ffs[PIPELINE_DEPTH-1];
  endclocking

  logic [PIPELINE_DEPTH-1:0] clk_enable_io_spi_host1_ffs;
  logic [PIPELINE_DEPTH-1:0] ip_clk_en_io_spi_host1_ffs;
  always @(posedge clocks_o.clk_io_powerup or negedge rst_io_n) begin
    if (rst_io_n) begin
      clk_enable_io_spi_host1_ffs <= {
        clk_enable_io_spi_host1_ffs[PIPELINE_DEPTH-2:0], clk_enables_csr.io_spi_host1_en
      };
      ip_clk_en_io_spi_host1_ffs <= {
        ip_clk_en_io_spi_host1_ffs[PIPELINE_DEPTH-2:0], pwr_i.io_ip_clk_en
      };
    end else begin
      clk_enable_io_spi_host1_ffs <= '0;
      ip_clk_en_io_spi_host1_ffs  <= '0;
    end
  end
  clocking peri_io_spi_host1_cb @(posedge clocks_o.clk_io_powerup or negedge rst_io_n);
    input ip_clk_en = ip_clk_en_io_spi_host1_ffs[PIPELINE_DEPTH-1];
    input clk_enable = clk_enable_io_spi_host1_ffs[PIPELINE_DEPTH-1];
  endclocking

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

  clocking clk_cb @(posedge clk);
    input calib_rdy;
    input extclk_ctrl_csr_sel;
    input extclk_ctrl_csr_step_down;
    input lc_hw_debug_en_i;
    input io_clk_byp_req;
    input lc_clk_byp_req;
    input step_down = step_down_ff;
    input jitter_enable_csr;
  endclocking

endinterface
