// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// Simple Verilator-compatible testbench for the I3C core; mostly directed testing, but with some
// randomisation of timing.
//
// - Script-driven basic testing of the I3C core.
// - Commands are as described below:
//   - Target of commands:
//   T:<TO|TC><n>                                    - Select instance 'n' of OT/Caliptra DUT;
//                                                     may prefix other commands on the same line.
//   - Register access:
//   W:<reg|offset>:<mask>:<data>                    - Write register.
//   R:<reg|offset>                                  - Read register.
//   - Data transfer commands:
//   - The following 5 commands use 'F' to denote 'Fixed address', as opposed to ascending, because
//     the buffers and queues within the IP are accessed as FIFOs.
//   L[F]:<reg|offset>:<filename>[:<off>[:<len>]]    - Load registers/memory from file.
//   S[F]:<reg|offset>:<len>:<filename>              - Save registers/memory to file.
//   D[F]:<reg|offset>:<len>:<filename>              - Dump registers textually to file.
//   V[F]:<reg|offset>:<len>:<filename>              - Verify registers/memory against file.
//   - Checking of register/memory contents.
//   C:<reg|offset>:<expected value>                 - Check register against expectation.
//   U[F]:<interval>:<reg|offset>:<mask>:<exp value> - Wait with timeout until register test passes.
//   X:fff:0:0                                       - Terminate simulation.
//   #<interval>                                     - Delay for a _decimal_ number of cycles/time.
//   =<var>:<expr>                                   - Assignment.
//   .<ident>                                        - Create a label.
//   I:<expr>                                        - Conditional execution ('if').
//   E                                               - 'Else' clause of conditional execution.
//   F                                               - End of conditional execution.
//   J:<target>                                      - Jump to target label.
//   B:<expr>:<target>                               - Conditional branch to target label.
//   $<task>(<args>)                                 - System task, e.g. $display(expr) or $time
//                                                     (see `sys_task_names`).
//   `I:<filename>                                   - Include another script file; this allows a
//                                                     limited form of reusable subroutine.
//
// - Expressions are written in Polish Notation, e.g., `=a:/b,+c,d` expresses `a = b/(c+d)`.
// - Lines starting with '/' are ignored as comments; note that parsing and executing each line,
//   even a comment, consumes a single cycle of simulation time.
// - The parser makes only very limited efforts at catching and reporting syntax errors; it's a
//   development tool, so it is probably best to mimic command usage in an existing script.
// - Full-length command names may be used instead (see `cmd_names`).
//
// Set the frequency of the IP block, in Hz, with `I3C_CLK_FREQ`.
//
// This test bench may also be used to test operation with the CHIPS Alliance Caliptra I3C Target
// by defining `INC_CALIPTRA`.

`ifndef VERILATOR
// Clocks and resets are generated within the test bench itself.
`define STANDALONE
`endif

module tb(
`ifndef STANDALONE
  input clk_i,
  input rst_ni,

  input clk_aon_i,
  input rst_aon_ni

`ifdef INC_CALIPTRA
  input clk_cal_i,
  input rst_cal_ni,
`endif
`endif
);

// Top-level integration for OT EG2 changes all of the signals, constraining operation to a single
// bus which is shared by the Controller and the Target; the IP core is more flexible.
`define TL_INTEG_NAMING
// Required for use with earlier versions of topgen.
// `define OLD_TOPGEN_PINS
// The reset detector connection used different port names previously.
// `define OLD_RSTDET_NAMING

`ifdef STANDALONE
  logic clk_i;
  logic rst_ni;

  logic clk_aon_i;
  logic rst_aon_ni;
`endif

  // Module name of the I3C top level.
`ifdef TL_INTEG_NAMING
  `define TOP_MODULE i3c_part_primary
`else
  `define TOP_MODULE i3c
`endif
  // Controller Request generation, for access to the timing parameters.
  `define CTRL_REQ_GEN tb.dut[0].u_core.u_controller.u_ctrl_fsm.u_req_gen

  import i3c_consts_pkg::*;
  import i3c_io_pkg::*;
  import i3c_pkg::*;
  import i3c_reg_pkg::*;
  import i3c_timing_pkg::*;

  // Behavioural utilities to help with initial bring up.
  `include "../env/i3c_utils.svh"

  // Clock frequency of the IP block.
  // - the IP aims to support maximum I3C performance at clock frequencies from 50MHz to 1.5GHz.
  // - its 'natural' operating frequency is 50MHz, but EG2 is likely to use 96MHz.
  // - the design has a lower functional limit of 32MHz (exclusive) but only at a reduced data rate.
  `ifdef I3C_CLK_FREQ
  localparam int unsigned ClkFreq = I3C_CLK_FREQ;
  `else
  // localparam int unsigned ClkFreq = 33_000_000;
  localparam int unsigned ClkFreq = 50_000_000;
  // localparam int unsigned ClkFreq = 96_000_000;
  // localparam int unsigned ClkFreq = 100_000_000;
  // localparam int unsigned ClkFreq = 1_500_000_000;
  `endif

  // Number of instances of the I3C IP block (DUT).
  localparam int unsigned NumDUTs = 2;

  // Number of instances of the Caliptra I3C IP block.
  localparam int unsigned NumCals = 2;

  // Total number of devices on the bus.
  localparam int unsigned NumDevices = NumDUTs + NumCals;

  // Width, in bits, of a quantity required to represent a device number.
  localparam int unsigned CfgSelW = $clog2(NumDevices + 1);

  // Connect the Controller and Target together on a single I3C bus?
  localparam bit SingleBus = 1;

  // Total number of Virtual Targets in the DUT.
  localparam int unsigned NumTargets = 2;

  // Number of SDA lines; presently, because HDR-BT is not supported, this must be 1.
  localparam int unsigned NumSDALanes = 1;

  // Properties of TL-UL interface.
  localparam int unsigned AW  = top_pkg::TL_AW;
  localparam int unsigned DW  = top_pkg::TL_DW;
  localparam int unsigned DBW = top_pkg::TL_DBW;

  // Simulation lifetime.
  logic [31:0] cnt;
  initial begin
    // TODO: It would be great if we could vary this outside the simulation but we can only
    // pass a parameter into the `i3c` modules, so the following, for example, doesn't work.
    //
    // int unsigned clkMHz = 50;
    // if ($value$plusargs("clkfreq=%d", clkMHz)) begin
    //   ClkFreq = clkMHz * 1000_000;
    //   clk_period = (1000_000_000 / ClkFreq) * 1000;
    // end

    $display("I3C simulation starting.\nLogging to sim.fst");
    $display(" IP block frequency: %0dMHz\n", (ClkFreq + 500_000) / 1_000_000);

`ifndef VERILATOR
    @(posedge rst_ni);
    $display("SDR0 default timing parameters:");
    show_timing(`CTRL_REQ_GEN.tmhw_sdr0);
    $display("SDR1 default timing parameters:");
    show_timing(`CTRL_REQ_GEN.tmhw_sdr1);
    $display("SDR2 default timing parameters:");
    show_timing(`CTRL_REQ_GEN.tmhw_sdr2);
    $display("SDR3 default timing parameters:");
    show_timing(`CTRL_REQ_GEN.tmhw_sdr3);
    $display("SDR4 default timing parameters:");
    show_timing(`CTRL_REQ_GEN.tmhw_sdr4);
    $display("FM+ default timing parameters:");
    show_timing(`CTRL_REQ_GEN.tmhw_fmp);
    $display("FM default timing parameters:");
    show_timing(`CTRL_REQ_GEN.tmhw_fm);
    $display("OD default timing parameters:");
    show_timing(`CTRL_REQ_GEN.tmhw_od);
    $display("OD1 default timing parameters:");
    show_timing(`CTRL_REQ_GEN.tmhw_od1);
`endif
    $display("TCAS/2-1:  %d", `CTRL_REQ_GEN.hw_tcas_d2);
    $display("TCBP/2-1:  %d", `CTRL_REQ_GEN.hw_tcbp_d2);
  end
  always_ff @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni) cnt <= '0;
    else begin
      cnt <= cnt + 'b1;
      if (cnt[31]) $finish;
    end
  end

  `ifdef STANDALONE
  // Main clock to the IP block (50MHz).
  localparam int unsigned rst_period = 100 * 1000;
  localparam int unsigned clk_period = (1000_000_000 / ClkFreq) * 1000;
  initial begin
    clk_i = 1'b1;
    rst_ni = 1'b0;
    #rst_period rst_ni = 1'b1;
  end
  always #(clk_period/2) clk_i = !clk_i;

  // Always On clock (200kHz).
  localparam int unsigned aon_rst_period = 1000 * 1000;
  localparam int unsigned aon_clk_period = 5 * 1000 * 1000;
  initial begin
    clk_aon_i = 1'b1;
    rst_aon_ni = 1'b0;
    #aon_rst_period rst_aon_ni = 1'b1;
  end
  always #(aon_clk_period/2) clk_aon_i = !clk_aon_i;
  `endif

  // Symbol types.
  // TODO: Presently only unsigned integer variables are supported; this may need to change at some
  //       point; the following is just a sketch.
  typedef enum {
    SymType_UInt,
    SymType_String
  } sym_type_e;
  // Symbol value.
  // - for now the overhead of using a 'struct' rather than a 'union' should be minor.
  typedef struct {
    sym_type_e   stype;
    int unsigned n;
    string       s;
  } sym_value_t;

  // Symbol values, indexed by name.
  // - these are primarily register offsets but they may be general variables.
  int unsigned sym_table[string];
  // Caliptra I3C symbol values, indexed by name.
  // - these are separated from the DUT's registers because of name collisions, especially since
  //   both use HCI register naming.
  int unsigned sym_table_cal[string];
  // Message data to be sent over the I3C bus.
  logic [7:0] msg_data[$];
  bit msg_bits[$];

  tlul_pkg::tl_h2d_t i3c_tl_h2d[NumDUTs], cal_tl_h2d[NumCals], tl_h2d;
  tlul_pkg::tl_d2h_t i3c_tl_d2h[NumDUTs], cal_tl_d2h[NumCals], tl_d2h;

  // Interrupts.
  // - HCI-global interrupts, asserted when any HCI interrupt is asserted.
  logic intr_hci[NumDUTs];
  // - Target-global interrupts, asserted when any Target-side interrupt is asserted.
  logic intr_targ[NumDUTs];

  // Wake up requests.
  logic wake_up[NumDUTs];
  // Peripheral reset requests.
  logic target_reset[NumDUTs];
  // Whole Target/Chip reset requests.
  logic chip_reset[NumDUTs];

  // Use a single PHY if the Controller and Target are on a single bus?
  wire single_phy = SingleBus & 1'b1;

  // Enable signals for the Target Reset Detectors.
  logic rstdet_enable[NumDUTs];
  // Target Reset Detector requests/responses.
  i3c_rstdet_req_t rstdet_req[NumDUTs];
  i3c_rstdet_rsp_t rstdet_rsp[NumDUTs];

  // DFT-related signals.
  wire scan_clk = 1'b0;
  prim_mubi_pkg::mubi4_t scanmode;
  assign scanmode = prim_mubi_pkg::MuBi4False;

  prim_alert_pkg::alert_rx_t alert_rx;
  prim_alert_pkg::alert_tx_t alert_tx[NumDUTs];
  assign alert_rx = '0;

  prim_ram_1p_pkg::ram_1p_cfg_req_t ram_cfg;
  assign ram_cfg = '0;

  // Driver signals from the Caliptra I3C Target.
  logic cal_scl[NumCals];
  logic cal_sda[NumCals];

`ifdef TL_INTEG_NAMING
  // This deployment forces the Controller and Target sides of each DUT onto a single bus; the IP
  // core is more flexible and may deploy them on separate buses.
  logic cio_scl_en[NumDUTs], cio_scl[NumDUTs];
  logic [NumSDALanes-1:0] cio_sda_en[NumDUTs];
  logic [NumSDALanes-1:0] cio_sda[NumDUTs];

  logic cio_scl_hk_en[NumDUTs];
  logic cio_sda_hk_en[NumDUTs];
  logic cio_ctrl_scl_pu_en[NumDUTs];
  logic cio_ctrl_sda_pu_en[NumDUTs];

  // Actual I3C bus signals.
  // - single bus because I suspect that we're going to have to tie the DUTs together to be able
  //   to talk Controller to Target with this schema.
  wire scl;
  wire [NumSDALanes-1:0] sda;

  // OpenTitan Earl Grey 2-style I/O drivers; proper I3C PP and OD drivers are not used.
  i3c_ot_drv #(.NumSDALanes(NumSDALanes)) u_ot_drv[NumDUTs] (
    .scl_hk_en_i(cio_scl_hk_en),
    .sda_hk_en_i(cio_sda_hk_en),
    .scl_pu_en_i(cio_ctrl_scl_pu_en),
    .sda_pu_en_i(cio_ctrl_sda_pu_en),

    .scl_i      (cio_scl),
    .scl_en_i   (cio_scl_en),
    .sda_i      (cio_sda),
    .sda_en_i   (cio_sda_en),

    .scl_io     (scl),
    .sda_io     (sda)
  );

  // Connection to the reset detector(s).
  wire targ_scl = scl;
  wire targ_sda = sda[0];
`else
  // I3C buses.
  wire ctrl_scl, targ_scl;
  wire [NumSDALanes-1:0] ctrl_sda, targ_sda;

  // I3C Controller driver signals.
  logic cio_ctrl_scl[NumDUTs];
  logic cio_ctrl_scl_pp_en[NumDUTs];
  logic cio_ctrl_sda_pp_en[NumDUTs];
  logic cio_ctrl_sda_od_en[NumDUTs];
  logic [NumSDALanes-1:0] cio_ctrl_sda[NumDUTs];

  // Pullup enables.
  logic cio_ctrl_scl_pu_en[NumDUTs];
  logic cio_ctrl_sda_pu_en[NumDUTs];

  // High-keeper enables.
  logic cio_scl_hk_en[NumDUTs];
  logic cio_sda_hk_en[NumDUTs];

  // I3C Target driver signals.
  logic cio_targ_scl[NumDUTs];
  logic cio_targ_scl_pp_en[NumDUTs];
  logic cio_targ_sda_pp_en[NumDUTs];
  logic cio_targ_sda_od_en[NumDUTs];
  logic [NumSDALanes-1:0] cio_targ_sda[NumDUTs];
  // Presently the target does not drive SCL because HDR-BT mode is not supported.
  assign cio_targ_scl_pp_en = '{default: '0};

  // Controller-side driver signals.
  i3c_ctrl_bus_drv_t cio_ctrl_drv[NumDUTs];
  // Observed bus signals on the Controller side.
  i3c_ctrl_bus_obs_t cio_ctrl_obs[NumDUTs];
  // Target-side driver signals.
  i3c_targ_bus_drv_t cio_targ_drv[NumDUTs];
  // Observed bus signals on the Target side.
  i3c_targ_bus_obs_t cio_targ_obs[NumDUTs];

  // Driver style-independent signals.
  for (genvar d = 0; d < NumDUTs; d++) begin : gen_cio_signals
    assign cio_ctrl_obs[d].scl = ctrl_scl;
    assign {cio_ctrl_scl[d], cio_ctrl_scl_pp_en[d]} = {cio_ctrl_drv[d].scl, cio_ctrl_drv[d].scl_en};
    assign cio_ctrl_obs[d].sda = ctrl_sda;
    assign {cio_targ_obs[d].scl, cio_targ_obs[d].sda} = {targ_scl, targ_sda};
  end

  if (DrvSeparatedEn) begin
    for (genvar d = 0; d < NumDUTs; d++) begin : gen_cio_sep_signals
      assign {cio_ctrl_sda[d], cio_ctrl_sda_pp_en[d], cio_ctrl_sda_od_en[d]} =
             {cio_ctrl_drv[d].sda[0], cio_ctrl_drv[d].sda_pp_en, cio_ctrl_drv[d].sda_od_en};
      assign {cio_targ_sda[d], cio_targ_sda_pp_en[d], cio_targ_sda_od_en[d]} =
             {cio_targ_drv[d].sda[0], cio_targ_drv[d].sda_pp_en, cio_targ_drv[d].sda_od_en};
    end
  end else begin
    for (genvar d = 0; d < NumDUTs; d++) begin : gen_cio_nosep_signals
      // Convert Virtual Open Drain signaling into the requirements of the `i3c_phy` model.
      //
      // Notes: this implementation does not properly support multiple SDA lanes.
      //        it will only work if the Controller and the Target are on a shared bus, because
      //        the Target must be able to steal information about the pullup enable/disable state.
      assign {cio_ctrl_sda[d], cio_ctrl_sda_pp_en[d], cio_ctrl_sda_od_en[d]} =
             {cio_ctrl_drv[d].sda[0],
              cio_ctrl_drv[d].sda_en[0] & (cio_ctrl_drv[d].sda[0] | !cio_ctrl_sda_pu_en[d]),
              cio_ctrl_drv[d].sda_en[0] & !cio_ctrl_drv[d].sda[0] &  cio_ctrl_sda_pu_en[d]};
      assign {cio_targ_sda[d], cio_targ_sda_pp_en[d], cio_targ_sda_od_en[d]} =
             {cio_targ_drv[d].sda[0],
              // Stealing pullup enable/disable state from the Controller here.
              cio_targ_drv[d].sda_en[0] & (cio_targ_drv[d].sda[0] | !cio_ctrl_sda_pu_en[d]),
              cio_targ_drv[d].sda_en[0] & !cio_targ_drv[d].sda[0] &  cio_ctrl_sda_pu_en[d]};
    end
  end
`endif

  // Device Under Test.
  `TOP_MODULE #(
    .ClkFreq          (ClkFreq),
    .NumTargets       (NumTargets),
    .CompManufacturer (32'h5a60face),  // Test values.
    .CompVersion      (32'he5510),
    .CompType         (32'h719e),
    .HalfCycleScl     (1'b1),  // Include half-cycle SCL extension?
    .TargetExt        (1'b1)   // Include Target Extension hardware.
  ) dut[NumDUTs] (
    // IP block clock and reset.
    .clk_i                (clk_i),
    .rst_ni               (rst_ni),

    // Always ON domain clock and reset.
    .clk_aon_i            (clk_aon_i),
    .rst_aon_ni           (rst_aon_ni),

    // Register interface.
    .tl_i                 (i3c_tl_h2d),
    .tl_o                 (i3c_tl_d2h),

    // Alerts.
    .alert_rx_i           (alert_rx),
    .alert_tx_o           (alert_tx),

    // RACL interface.
    .racl_policies_i      (top_racl_pkg::RACL_POLICY_VEC_DEFAULT),
    .racl_error_o         (),

`ifdef TL_INTEG_NAMING
    .cio_scl_i            (scl),
    .cio_scl_o            (cio_scl),
    .cio_scl_en_o         (cio_scl_en),

    .cio_sda_i            (sda),
    .cio_sda_o            (cio_sda),
    .cio_sda_en_o         (cio_sda_en),

    // Pullup enables for open drain intervals.
    .ctrl_scl_pu_en_o     (cio_ctrl_scl_pu_en),
    .cio_ctrl_sda_pu_o    (),
    .cio_ctrl_sda_pu_en_o (cio_ctrl_sda_pu_en),

    .scl_hk_en_o          (cio_scl_hk_en),
    .sda_hk_en_o          (cio_sda_hk_en),
`else
    // I3C Controller I/O signaling.
    .cio_ctrl_bus_drv_o   (cio_ctrl_drv),
    .cio_ctrl_bus_obs_i   (cio_ctrl_obs),

    // Pullup enables for open drain intervals.
    .cio_ctrl_scl_pu_en_o (cio_ctrl_scl_pu_en),
    .cio_ctrl_sda_pu_en_o (cio_ctrl_sda_pu_en),

    // High-keeper enables.
    .cio_scl_hk_en_o      (cio_scl_hk_en),
    .cio_sda_hk_en_o      (cio_sda_hk_en),

    // I3C Target I/O signaling.
    .cio_targ_bus_obs_i   (cio_targ_obs),
    .cio_targ_bus_drv_o   (cio_targ_drv),
`endif
    // Target Reset Detector request/response.
    .rstdet_enable_o      (rstdet_enable),
`ifdef OLD_RSTDET_NAMING
    .rstdet_req_o         (rstdet_req),
    .rstdet_rsp_i         (rstdet_rsp),
`else
    .rstdet_o             (rstdet_req),
    .rstdet_i             (rstdet_rsp),
`endif

    // Interrupts.
    // - HCI-global interrupt, asserted when any HCI interrupt is asserted.
    .intr_hci_o           (intr_hci),
    // - Target-global interrupt, asserted when any Target-side interrupt is asserted.
    .intr_targ_o          (intr_targ),

    // DFT-related controls.
    .ram_cfg_i            (ram_cfg),
    .ram_cfg_o            (),
    .dat_cfg_i            (ram_cfg),
    .dat_cfg_o            (),
    .dct_cfg_i            (ram_cfg),
    .dct_cfg_o            (),
    .mbist_en_i           (1'b0),
    .scan_clk_i           (scan_clk),
    .scan_rst_ni          (1'b1),
    .scanmode_i           (scanmode)

`ifdef OLD_TOPGEN_PINS
    ,
    .cio_ctrl_bus_drv_en_o(),
    .cio_targ_bus_drv_en_o()
`endif
  );

  // Detector for I3C Target Reset pattern; this module is expected to exist outside of the I3C
  // IP block in a low power `Always On` domain.
  i3c_reset_detector u_reset_det[NumDUTs] (
    // No free-running clock from the IP block core for most of this logic; it is driven by the
    // Controller-supplied SCL and SDA. However, the output signals are presented to logic in the
    // AON domain, so we need the clock for CDC.
    .clk_aon_i      (clk_aon_i),
    .rst_aon_ni     (rst_aon_ni),

    // Input buffer enables.
    .enable_i       (rstdet_enable),

    // Request from the IP block.
    .req_i          (rstdet_req),
    // Response to the IP block.
    .rsp_o          (rstdet_rsp),

    // I3C Target I/O signals being monitored.
    .scl_i          (targ_scl),
    .sda_i          (targ_sda),

    // Control signals in response to Target Reset Pattern.
    .wake_up_o      (wake_up),
    .target_reset_o (target_reset),
    .chip_reset_o   (chip_reset),

    // DFT-related signals.
    .scan_clk_i     (scan_clk),
    .scanmode_i     (scanmode)
  );

`ifndef TL_INTEG_NAMING
  // Control signals to the I3C Controller PHY, which may be the only PHY.
  // This supports two modes of operation:
  // - Primary Controller (only; cannot become Secondary) with Target on the same bus.
  // - Primary/Secondary Controller, capable of switching roles.
  logic prim_phy_sda_pp_en[NumDUTs];
  logic prim_phy_sda_od_en[NumDUTs];
  logic prim_phy_ctrl_sda[NumDUTs];
  logic prim_phy_targ_sda[NumDUTs];
  logic prim_phy_sda[NumDUTs];
  always_comb begin
    for (int unsigned d = 0; d < NumDUTs; d++) begin
      prim_phy_sda_pp_en[d] = cio_ctrl_sda_pp_en[d] | (single_phy & cio_targ_sda_pp_en[d]);
      prim_phy_sda_od_en[d] = cio_ctrl_sda_od_en[d] | (single_phy & cio_targ_sda_od_en[d]);
      // Each party has the capacity to drive the data line into the PHY low.
      prim_phy_ctrl_sda[d]  = cio_ctrl_sda_pp_en[d] ? cio_ctrl_sda[d]
                                                    : !(cio_ctrl_sda_od_en[d] & !cio_ctrl_sda[d]);
      prim_phy_targ_sda[d]  = cio_targ_sda_pp_en[d] ? cio_targ_sda[d]
                                                    : !(cio_targ_sda_od_en[d] & !cio_targ_sda[d]);
      // Data line is high only if both parties agree that it shall be high.
      prim_phy_sda[d]       = prim_phy_ctrl_sda[d] & (prim_phy_targ_sda[d] | !single_phy);
    end
  end

  // I3C Controller driver; anticipated to be outside of the i3c IP block itself.
  i3c_phy #(
    .NumSDALanes  (NumSDALanes)
  ) u_ctrl_phy[NumDUTs] (
    // Pull-up enables.
    .scl_pu_en_i  (cio_ctrl_scl_pu_en),
    .sda_pu_en_i  (cio_ctrl_sda_pu_en),

    // SCL driver enables.
    .scl_pp_en_i  (cio_ctrl_scl_pp_en),
    // SCL signal from IP block.
    .scl_i        (cio_ctrl_scl),

    // SDA driver enables.
    .sda_pp_en_i  (prim_phy_sda_pp_en),
    .sda_od_en_i  (prim_phy_sda_od_en),
    // SDA signal from IP block.
    .sda_i        (prim_phy_sda),

    // I3C I/O signals.
    .scl_io       (ctrl_scl),
    .sda_io       (ctrl_sda)
  );

  // I3C Target driver; anticipated to be outside of the i3c IP block itself,
  // if present.
  // - This secondary PHY would be used in the event that the IP block is deployed as separated
  //   controller and target on two different I3C buses. In this case the Controller must remain
  //   as the Primary Controller and cannot hand over the bus to another controller.
  wire sec_phy_sda_pp_en = cio_targ_sda_pp_en[0] & !single_phy;
  wire sec_phy_sda_od_en = cio_targ_sda_od_en[0] & !single_phy;

  i3c_phy #(
    .NumSDALanes  (NumSDALanes)
  ) u_targ_phy[NumDUTs] (
    // Target does not drive pull-ups.
    .scl_pu_en_i  (1'b0),
    .sda_pu_en_i  (1'b0),

    // Target does not drive SCL line (no support for HDR-BT mode).
    .scl_pp_en_i  (1'b0),
    .scl_i        (1'b1),

    // SDA driver enables.
    .sda_pp_en_i  (sec_phy_sda_pp_en),
    .sda_od_en_i  (sec_phy_sda_od_en),
    // SDA signal from IP block.
    .sda_i        (cio_targ_sda),

    // I3C I/O signals.
    .scl_io       (targ_scl),
    .sda_io       (targ_sda)
  );

  // Optionally tie the I3C Controller(s) and Target(s) together on a single bus.
  // TODO: This is not optional at present.
  assign targ_scl = ctrl_scl;
  assign targ_sda = ctrl_sda;

  // I3C high-keepers.
  // - expected to be external to the device, but if not then there must be some means of disabling
  //   them in the event that they are insufficient for the physical bus properties.
  // TODO: High-keepers are supplied by the first I3C Controller presently.
  `ifdef VERILATOR
  assign ctrl_scl =  cio_ctrl_scl_pp_en[0] ? 1'bZ : cio_scl_hk_en[0];
  assign ctrl_sda = (cio_ctrl_sda_pp_en[0] | cio_ctrl_sda_od_en[0]) ? 1'bZ : cio_sda_hk_en[0];
  `else
  assign (weak0, weak1) ctrl_scl = cio_scl_hk_en[0] ? 1'b1 : 1'bZ;
  assign (weak0, weak1) ctrl_sda = cio_sda_hk_en[0] ? 1'b1 : 1'bZ;
  `endif

  // Utility function to test whether two devices have conflicting driver states.
  // TODO: Overlap is permitted, and called 'handoff', and we probably need to model that
  //       too.
  function automatic logic driver_conflict(logic pp_en_a, od_en_a, level_a,   // First device.
                                           logic pp_en_b, od_en_b, level_b);  // Second device.
    return |{pp_en_a & pp_en_b,  // TODO: Not permitted at all, except Controller Role Handoff?
             pp_en_a & od_en_a,  // First device is fighting itself.
             pp_en_b & od_en_b,
             pp_en_a & level_a & od_en_b & !level_b,
             pp_en_b & level_b & od_en_a & !level_a};
  endfunction

  // Driver signals from the Caliptra I3C Target.
  logic cal_scl_pp_en[NumCals];
  logic cal_sda_pp_en[NumCals], cal_sda_od_en[NumCals];

  // Driver state, for Controller or Target.
  typedef struct {
    logic pp_en;
    logic od_en;
    logic val;
  } drv_state_t;

  // Collect the driver state for inspection.
  localparam int unsigned NumDrivers = 2 * NumDUTs + NumCals;
  drv_state_t drv_scl[NumDrivers];
  drv_state_t drv_sda[NumDrivers];
  always_comb begin
    // There are 'NumDUTs' OT I3C Controllers...
    for (int unsigned oc = 0; oc < NumDUTs; oc++) begin
      drv_scl[oc].pp_en = cio_ctrl_scl_pp_en[oc];
      drv_scl[oc].od_en = 1'b0;
      drv_scl[oc].val   = cio_ctrl_scl[oc];
      drv_sda[oc].pp_en = cio_ctrl_sda_pp_en[oc];
      drv_sda[oc].od_en = cio_ctrl_sda_od_en[oc];
      drv_sda[oc].val   = cio_ctrl_sda[oc][0];
    end
    // - 'NumDUTs' OT I3C Targets.
    for (int unsigned ot = 0; ot < NumDUTs; ot++) begin
      drv_scl[NumDUTs+ot].pp_en = cio_targ_scl_pp_en[ot];
      drv_scl[NumDUTs+ot].od_en = 1'b0;
      drv_scl[NumDUTs+ot].val   = cio_targ_scl[ot];
      drv_sda[NumDUTs+ot].pp_en = cio_targ_sda_pp_en[ot];
      drv_sda[NumDUTs+ot].od_en = cio_targ_sda_od_en[ot];
      drv_sda[NumDUTs+ot].val   = cio_targ_sda[ot][0];
    end
    for (int unsigned ca = 0; ca < NumCals; ca++) begin
      drv_scl[2*NumDUTs+ca].pp_en = cal_scl_pp_en[ca];
      drv_scl[2*NumDUTs+ca].od_en = 1'b0;
      drv_scl[2*NumDUTs+ca].val   = cal_scl[ca];
      drv_sda[2*NumDUTs+ca].pp_en = cal_sda_pp_en[ca];
      drv_sda[2*NumDUTs+ca].od_en = cal_sda_od_en[ca];
      drv_sda[2*NumDUTs+ca].val   = cal_sda[ca];
    end
  end

  // Potential for electrical fire on the I3C; driver contention.
  // - 'NumCals' Caliptra I3C Targets.
  localparam int unsigned FireCount = (NumDrivers * (NumDrivers - 1)) / 2;
  logic [FireCount-1:0] fire_scl;
  logic [FireCount-1:0] fire_sda;
  always_comb begin : fire_checking
    int unsigned p;
    // Avoid checking each driver against itself, because that would yield a spurious conflict;
    // `driver_conflict` does catch a device that is fighting itself by enabling PP and OD drivers
    // simultaneously.
    p = 0;
    for (int unsigned s = 1; s < NumDrivers; s++) begin
      for (int unsigned d = 0; d < s; d++) begin
        // $display("p %d : s %d d %d : s %d %d %d : d %d %d %d", p, s, d,
        //          drv_sda[s].pp_en, drv_sda[s].od_en, drv_sda[s].val,
        //          drv_sda[d].pp_en, drv_sda[d].od_en, drv_sda[d].val);
        fire_scl[p] = driver_conflict(drv_scl[s].pp_en, drv_scl[s].od_en, drv_scl[s].val,
                                      drv_scl[d].pp_en, drv_scl[d].od_en, drv_scl[d].val);
        fire_sda[p] = driver_conflict(drv_sda[s].pp_en, drv_sda[s].od_en, drv_sda[s].val,
                                      drv_sda[d].pp_en, drv_sda[d].od_en, drv_sda[d].val);
        // $display(" -> fire scl %d sda %d", fire_scl[p], fire_sda[p]);
        p++;
      end
    end
  end
  wire fire = |{fire_scl, fire_sda} ? 1'bX : 1'b0;  // X is more visible.
`endif

  // TODO: Move the following into an interface/module?
  // Host->device TL-UL with no integrity.
  tlul_pkg::tl_h2d_t tl_h2d_int;
  // Debug/diagnostic logging of script commands.
  bit logging = 1'b0;
  // Log file descriptor.
  int log_fd;
  // Stack of configuration files, for nested inclusion.
  typedef struct {
    int fd;
    int unsigned lineno;
    string filename;
  } cfg_file_t;
  cfg_file_t cfg_files[$];
  // Program the configuration registers.
  logic               cfg_prog;
  logic [CfgSelW-1:0] cfg_sel;
  tlul_pkg::tl_a_op_e cfg_opcode;
  logic [AW-1:0]      cfg_addr;
  logic [DBW-1:0]     cfg_wmask;
  logic [DW-1:0]      cfg_wdata;
  logic [AW-1:0]      cfg_addr_inc;
  always_comb begin
    tl_h2d_int = '0;
    // A channel carries write request.
    tl_h2d_int.a_valid   = cfg_prog;
    tl_h2d_int.a_opcode  = cfg_opcode;
    tl_h2d_int.a_param   = '0;
    tl_h2d_int.a_address = cfg_addr;
    tl_h2d_int.a_source  = '0;
    tl_h2d_int.a_size    = 'h2;
    tl_h2d_int.a_mask    = (cfg_opcode == tlul_pkg::Get) ? {DBW{1'b1}} : cfg_wmask;
    tl_h2d_int.a_data    = cfg_wdata;
    tl_h2d_int.a_user.instr_type = prim_mubi_pkg::MuBi4False;
    // D channel always accepts response immediately.
    tl_h2d_int.d_ready   = 1'b1;
  end

  tlul_cmd_intg_gen u_intg_gen(
    .tl_i (tl_h2d_int),
    .tl_o (tl_h2d)
  );

  // TL-UL traffic may be directed at a number of I3C implementations.
  //
  // Note: There is no requirement to overlap TL-UL communications with the blocks; they should be
  // temporally well-separated by the use of strategic delays in the test bench scripting.
  tlul_pkg::tl_h2d_t dev_tl_h2d[NumDevices];
  tlul_pkg::tl_d2h_t dev_tl_d2h[NumDevices];
  tlul_socket_1n #(
    .N            (NumDevices),
    .ExplicitErrs (1'b1)
  ) u_tl_socket (
    .clk_i        (clk_i),
    .rst_ni       (rst_ni),
    .tl_h_i       (tl_h2d),
    .tl_h_o       (tl_d2h),
    .tl_d_o       (dev_tl_h2d),
    .tl_d_i       (dev_tl_d2h),
    .dev_select_i (cfg_sel)
  );

  always_comb begin
    for (int unsigned d = 0; d < NumDUTs; d++) begin
      i3c_tl_h2d[d] = dev_tl_h2d[d];
      dev_tl_d2h[d] = i3c_tl_d2h[d];
    end
    for (int unsigned d = 0; d < NumCals; d++) begin
      cal_tl_h2d[d] = dev_tl_h2d[NumDUTs + d];
      dev_tl_d2h[NumDUTs + d] = cal_tl_d2h[d];
    end
  end

  // Log the final result of this simulation
  // - 's' is the text of the verdict, with no preceding or trailing newline.
  function automatic void log_result(string s, bit finish = 1'b1);
    $display("\n");
    $display(s);
    $display("\n");
    if (log_fd) begin
      $fwrite(log_fd, "%s\n", s);
    end
    if (finish) begin
      $fclose(cfg_files[0].fd);
      $fclose(log_fd);
      $finish;
    end
  endfunction

  // Report a script line as an unknown command and terminate.
  function automatic void unknown_command(string cmd);
    string s;
    s = $sformatf("FATAL ERROR: Unrecognised script command '%s'", cmd);
    log_result(s);
  endfunction

  // Open the given configuration file.
  function automatic void config_open(string filename);
    cfg_file_t cfg;
    cfg.fd = $fopen(filename, "r");
    if (~|cfg.fd) begin
      string s;
      s = $sformatf("FATAL ERROR: Unable to open config file '%s'", filename);
      log_result(s);
    end
    cfg.filename = filename;
    // Line number is incremented before reading a line from the file.
    cfg.lineno   = 0;
    cfg_files.push_front(cfg);
  endfunction

  // Open configuration file.
  initial begin
    string log_filename;
    string cfg_filename;
    void'($value$plusargs("log=%s", log_filename));
    void'($value$plusargs("cfg=%s", cfg_filename));
    if (!cfg_filename.len()) begin : load_cfg
      int test;
      void'($value$plusargs("test=%d", test));
      // Choose a sensible default if no configuration/test specified.
      if (!test) test = 10;
      unique case (test)
           1: cfg_filename = "cfg_slow";
           2: cfg_filename = "cfg_hci";
           3: cfg_filename = "cfg_dxt";
           4: cfg_filename = "cfg_reg_dump";
           5: cfg_filename = "cfg_swbuf";
           6: cfg_filename = "cfg_buffers";
           7: cfg_filename = "cfg_hci_rx";
           8: cfg_filename = "cfg_nein";
           9: cfg_filename = "cfg_extcaps";
          10: cfg_filename = "cfg_sdr_w";
          11: cfg_filename = "cfg_sdr_r";
          12: cfg_filename = "cfg_ddr_w";
          13: cfg_filename = "cfg_ddr_r";
          14: cfg_filename = "cfg_setaasa";
          15: cfg_filename = "cfg_setdasa";
          16: cfg_filename = "cfg_entdaa";
          17: cfg_filename = "cfg_send_ibi";
          18: cfg_filename = "cfg_parser";
          19: cfg_filename = "cfg_dual_ctrl";
          20: cfg_filename = "cfg_dir_drive";
          21: cfg_filename = "cfg_targ_reset";
          22: cfg_filename = "cfg_stream_sdr";
          23: cfg_filename = "cfg_crc5_ddr_w";
          24: cfg_filename = "cfg_crc5_ddr_r";
        // The following tests are dependent on the Caliptra I3C Target.
        1000: cfg_filename = "cfg_cal";
        1001: cfg_filename = "cfg_ddr_w_cal";
        1002: cfg_filename = "cfg_ddr_r_cal";
        1003: cfg_filename = "cfg_setaasa_cal";
        1004: cfg_filename = "cfg_entdaa_cal";
        default: begin
          string s;
          s = $sformatf("FATAL ERROR: Unrecognised test number (%d)", test);
          log_result(s);
        end
      endcase
      if (test >= 1000) cfg_filename = {"caliptra/", cfg_filename};
      cfg_filename = {"scripts/", cfg_filename};
    end
    $display("Reading config file '%s'", cfg_filename);
    if (log_filename.len()) begin
      log_fd = $fopen(log_filename, "a+");
      if (log_fd) begin
        $fwrite(log_fd, "%s : ", cfg_filename);
      end else begin
        $display("\nWARNING: Unable to open log file '%s'\n", log_filename);
        $finish;
      end
    end
    config_open(cfg_filename);
  end

  // Load data into the supplied queue.
  function automatic int load_file(ref logic [7:0] data[$], input string filename,
                                   input int offset = 0, input int len = -1);
    localparam int EOF = -1;
    int msg;
    int ch;
    msg = $fopen(filename, "rb");
    if (~|msg) begin
      string s;
      s = $sformatf("FATAL ERROR: Unable to read data file '%s'", filename);
      log_result(s);
    end else begin
      void'($fseek(msg, offset, 0));
      do begin
        ch = $fgetc(msg);
        if (ch != EOF) begin
          // $display("%x", ch);
          data.push_back(ch[7:0]);
          len -= (len > 0);
        end
      end while (ch != EOF && len != 0);
      $fclose(msg);
      // $display("data size %d", data.size());
      return 0;
    end
    return -1;
  endfunction

  // Load data into the supplied queue, and on the premise that it is a message to be transmitted
  // in HDR-DDR mode, calculate the parity and CRC-5 values on the payload.
  function automatic int load_ddr_file(ref logic [7:0] data[$], input string filename,
                                       // TODO: Pass in the initial value of parity, CRC-5 etc.
                                       input int ldoff = 0, input int ldlen = -1);
    int rc = load_file(data, filename, ldoff, ldlen);
    if (!rc && 0) begin
      // This is development code to calculate each pair of Parity bits, as well as the CRC-5
      // value for the entire DDR message. This is to check it manually against the RTL-generated
      // values in both the Controller and the Target.
      //
      // TODO: Perhaps the caller should specify the Command Word?
      bit [15:0] cmd_word = 32'h2143;
      bit [1:0] parity_hdr = 2'b01;
      bit [4:0] crc5 = 5'h1f;
      bit cmd_bits[$];
      bit msg_bits[$];

      // Compute the Parity Adjustment bit of the Command Word.
      for (int i = 15; i > 0; i--) cmd_bits.push_back(cmd_word[i]);
      cmd_bits.push_back(1'b0);
      parity_hdr = update_parity(cmd_bits, parity_hdr);
      void'(cmd_bits.pop_back());
      cmd_bits.push_back(!parity_hdr[0]);
      // Report the Parity bits of the Command Word.
      parity_hdr = update_parity(cmd_bits, 2'b01);
      $display("Command Word HDR-DDR Parity: 0b%b", parity_hdr);
      // CRC-5 includes the payload of the Command Word too.
      crc5 = update_crc5(cmd_bits, crc5);
      $display("CRC-5 after cmd 0x%x", crc5);

      for (int unsigned idx = 0; idx < data.size(); idx += 2) begin
        // HDR-DDR parity is computed on each 16-bit Data Word individually.
        bit [15:0] dw = {data[idx], data[idx+1]};
        // SDR parity is computed on each byte independently.
        bit parity_sdr0, parity_sdr1;
        bit [1:0] parity_hdr;
        msg_bits.delete();
        for (int i = 15; i >= 8; i--) msg_bits.push_back(dw[i]);
        parity_hdr = update_parity(msg_bits, 2'b01);
        parity_sdr0 = ^parity_hdr;
        crc5 = update_crc5(msg_bits, crc5);
        msg_bits.delete();
        for (int i = 7; i >= 0; i--) msg_bits.push_back(dw[i]);
        parity_hdr = update_parity(msg_bits, parity_hdr);
        parity_sdr1 = ^update_parity(msg_bits, 2'b01);
        crc5 = update_crc5(msg_bits, crc5);
        $display("Data Word: 0x%x", dw);
        $display("HDR-DDR Parity: 0b%b", parity_hdr);
        $display("SDR Parity: 0b%b,0b%b", parity_sdr0, parity_sdr1);
        $display("CRC-5 updated to: 0x%x", crc5);
      end
      $display("HDR-DDR CRC-5: 0x%x", crc5);
    end
    return rc;
  endfunction

  // Save data from the supplied queue to a file.
  function automatic int save_file(ref logic [7:0] data[$], input string filename,
                                   int unsigned offset = 0);
    int msg;
    msg = $fopen(filename, (offset > 0) ? "rb+" : "wb");
    if (~|msg) begin
      $display("WARNING: Unable to save message data file '%s'", filename);
    end else begin
      void'($fseek(msg, offset, 0));
      for (int unsigned i = 0; i < data.size(); i++) begin
        $fwrite(msg, "%c", data[i]);
      end
      $fclose(msg);
    end
  endfunction

  // Return a symbolic register name or hexadecimal value for the given address offset.
  function string get_reg_name(input int unsigned offset, bit caliptra = 1'b0);
    string s;
    if (caliptra) begin
      foreach (sym_table_cal[i]) begin
        if (sym_table_cal[i] == offset) return i;
      end
    end else begin
      foreach (sym_table[i]) begin
        if (sym_table[i] == offset) return i;
      end
    end
    s.hextoa(offset);
    return {"0x", s};
  endfunction

  // Produce a symbol register dump of the I3C IP block or the Caliptra I3C Target.
  function automatic void dump_regs(int unsigned offset, ref logic [7:0] data[$],
                                    input string filename, bit caliptra = 1'b0);
    int regs;
    regs = $fopen(filename, "wb");
    if (~|regs) begin
    end else begin
      for (int unsigned i = 0; i < data.size(); i += 4) begin
        logic [31:0] reg_data = {data[i+3], data[i+2], data[i+1], data[i]};
        $fwrite(regs, "%s: %08x\n", get_reg_name(offset, caliptra), reg_data);
        offset += 4;
      end
      $fclose(regs);
    end
  endfunction

  // ASCII characters used in the script parsing.
  localparam byte Char_LF = 10;
  localparam byte Char_Bang = 33;
  localparam byte Char_DQuote = 34;
  localparam byte Char_Hash = 35;
  localparam byte Char_Dollar = 36;
  localparam byte Char_Ampersand = 38;
  localparam byte Char_SQuote = 39;
  localparam byte Char_OP = 40;
  localparam byte Char_CP = 41;
  localparam byte Char_Asterisk = 42;
  localparam byte Char_Plus = 43;
  localparam byte Char_Comma = 44;
  localparam byte Char_Minus = 45;
  localparam byte Char_Period = 46;
  localparam byte Char_Slash = 47;
  localparam byte Char_0 = 48;
  localparam byte Char_1 = 49;
  localparam byte Char_9 = 57;
  localparam byte Char_Colon = 58;
  localparam byte Char_SemiColon = 59;
  localparam byte Char_LT = 60;
  localparam byte Char_EQ = 61;
  localparam byte Char_GT = 62;
  localparam byte Char_Query = 63;
  localparam byte Char_A = 65;
  localparam byte Char_B = 66;
  localparam byte Char_C = 67;
  localparam byte Char_D = 68;
  localparam byte Char_E = 69;
  localparam byte Char_F = 70;
  localparam byte Char_G = 71;
  localparam byte Char_I = 73;
  localparam byte Char_J = 74;
  localparam byte Char_L = 76;
  localparam byte Char_N = 78;
  localparam byte Char_O = 79;
  localparam byte Char_R = 82;
  localparam byte Char_S = 83;
  localparam byte Char_T = 84;
  localparam byte Char_U = 85;
  localparam byte Char_V = 86;
  localparam byte Char_W = 87;
  localparam byte Char_X = 88;
  localparam byte Char_Z = 90;
  localparam byte Char_Caret = 94;
  localparam byte Char_Under = 95;
  localparam byte Char_BackTick = 96;
  localparam byte Char_a = 97;
  localparam byte Char_b = 98;
  localparam byte Char_c = 99;
  localparam byte Char_d = 100;
  localparam byte Char_e = 101;
  localparam byte Char_f = 102;
  localparam byte Char_h = 104;
  localparam byte Char_i = 105;
  localparam byte Char_j = 106;
  localparam byte Char_l = 108;
  localparam byte Char_m = 109;
  localparam byte Char_n = 110;
  localparam byte Char_o = 111;
  localparam byte Char_r = 114;
  localparam byte Char_s = 115;
  localparam byte Char_t = 116;
  localparam byte Char_u = 117;
  localparam byte Char_v = 118;
  localparam byte Char_w = 119;
  localparam byte Char_x = 120;
  localparam byte Char_z = 122;
  localparam byte Char_Bar = 124;

  function automatic bit [3:0] hexdig(byte ch);
    return (ch >= Char_0 && ch <= Char_9) ? 4'(ch - Char_0) : 4'((ch & ~8'h20) + 8'd10 - Char_A);
  endfunction

  function automatic bit isxdigit(byte ch);
    return |{ch >= Char_A && ch <= Char_F,
             ch >= Char_a && ch <= Char_f,
             ch >= Char_0 && ch <= Char_9};
  endfunction

  function automatic int isdigit(byte ch);
    return (ch >= Char_0 && ch <= Char_9);
  endfunction

  function automatic int isalpha(byte ch);
    return ((ch >= Char_A && ch <= Char_Z) || (ch >= Char_a && ch <= Char_z));
  endfunction

  function automatic int isalnum(byte ch);
    return (isdigit(ch) || isalpha(ch));
  endfunction

  function automatic int isidentch(byte ch);
    return (isalnum(ch) || ch inside {Char_Period, Char_Under});
  endfunction

  function automatic int isinitident(byte ch);
    return (isalpha(ch) || ch inside {Char_Dollar, Char_Under});
  endfunction

  function automatic int isfilech(byte ch);
    return !(ch inside {Char_Comma, Char_Colon, Char_LF});
  endfunction

  // Create/update a symbol with the given value.
  function automatic void set_sym_value(ref string name, input int unsigned val,
                                        bit caliptra = 1'b0);
    // $display("Setting '%s' to %d", name, val);
    if (caliptra) sym_table_cal[name] = val;
    else sym_table[name] = val;
  endfunction

  // Add a small set of default symbols into the specified table.
  function automatic void add_default_syms(bit caliptra = 1'b0);
    string s;
    // All OpenTitan DUTs.
    for (int unsigned d = 0; d < NumDUTs; d++) begin
      s = string'({Char_T, Char_O, Char_0 + d});
      set_sym_value(s, d, caliptra);
      s = string'({Char_t, Char_o, Char_0 + d});
      set_sym_value(s, d, caliptra);
    end
    // All Caliptra devices.
    for (int unsigned d = 0; d < NumCals; d++) begin
      s = string'({Char_T, Char_C, Char_0 + d});
      set_sym_value(s, NumDUTs + d, caliptra);
      s = string'({Char_t, Char_c, Char_0 + d});
      set_sym_value(s, NumDUTs + d, caliptra);
    end
  endfunction

  // Load the symbolic names of the registers from the `i3c_reg_pkg` file to make the configuration
  // scripts less fragile, or the `I3CCSR.sv` file from Caliptra land.
  function automatic void load_reg_names(string filename, bit caliptra = 1'b0);
    int fd;
    fd = $fopen(filename, "r");
    if (~|fd) begin
      $display("WARNING: Unable to load register names from '%s'", filename);
    end else begin
      int unsigned patt_len;
      string pattern;
      int lineno = 0;
      string str;
      $display("Loading register names from '%s'", filename);
      if (caliptra) begin
        // Caliptra SystemRDL definitions use a single decoded address strobe that this is then
        // further-qualified as a read or a write, but there's no explicit _OFFSET definition.
        pattern = "        decoded_reg_strb.";
      end else begin
        // OpenTitan registers are somewhat easier to locate because they have an explicit _OFFSET
        // macro definition.
        pattern = "  parameter logic [BlockAw-1:0] I3C_";
      end
      patt_len = pattern.len();
      while (!$feof(fd)) begin
        int len = $fgets(str, fd);
        if (len <= 0) break;
        lineno++;
        if (len >= patt_len && 0 == pattern.compare(str.substr(0, patt_len - 1))) begin
          int unsigned offset;
          string name;
          bit ok;
          // $display("Line %d: %s", lineno, str);
          if (caliptra) begin
            ok = (2 == $sscanf(str,
                         "        decoded_reg_strb.%s = cpuif_req_masked & (cpuif_addr == 12'h%x);",
                               name, offset));
          end else begin
            int unsigned nlen;
            ok = (2 == $sscanf(str, "  parameter logic [BlockAw-1:0] I3C_%s = 13'h %x;",
                               name, offset));
            nlen = name.len();
            if (nlen > 7 && "_OFFSET" == name.substr(nlen - 7, nlen - 1)) begin
              name = name.substr(0, nlen - 8);
            end
          end
          if (ok) begin
            // $display("Reg: '%s' at offset 0x%x", name, offset);
            if (caliptra) sym_table_cal[name] = offset;
            else sym_table[name] = offset;
          end
        end
      end
      $fclose(fd);
    end
  endfunction

  // Remove up to 'n' characters from the start of a string.
  function automatic string chomp_str(int unsigned n, string str);
    return str.substr(n, str.len() - 1);
  endfunction

  function automatic bit get_sym_name(ref string s, output string name);
    if (s.len() && isinitident(s[0])) begin
      int unsigned len = 1;
      while (len < s.len() && isidentch(s[len])) len++;
      name = s.substr(0, len - 1);
      s = chomp_str(len, s);
      return 1'b1;
    end
    return 1'b0;
  endfunction

  function automatic bit get_filename(ref string s, output string filename);
    if (s.len() && isfilech(s[0])) begin
      int unsigned len = 1;
      while (len < s.len() && isfilech(s[len])) len++;
      filename = s.substr(0, len - 1);
      s = chomp_str(len, s);
      return 1'b1;
    end
    return 1'b0;
  endfunction

  function automatic bit caliptra_dev(bit [CfgSelW-1:0] sel);
    // Caliptra devices follow the OT ones.
    return (sel >= NumDUTs);
  endfunction

  // Look up the string as a symbol and return its value, shortening the supplied string.
  function automatic int unsigned get_sym_value(ref string s, input bit caliptra = 1'b0);
    int unsigned n = 0;
    if (s.len()) begin
      unique case (s[0])
        Char_LF, Char_Colon: /* Do nothing */;
        default: begin
          string name;
          if (get_sym_name(s, name)) begin
            bit exists = caliptra ? sym_table_cal.exists(name) : sym_table.exists(name);
            if (exists) begin
              n = caliptra ? sym_table_cal[name] : sym_table[name];
              // $display("Looked up name '%s' -> 0x%x", name, n);
            end else begin
              // The name has been removed from the string at this point, but it does not exist in
              // the name table; attempt to interpret it as a hexadecimal value.
              if (isxdigit(name[0])) n = get_hex(name);
              else begin
                string s;
                s = $sformatf("FATAL ERROR: Symbol '%s' does not exist.", name);
                log_result(s);
              end
            end
          end
        end
      endcase
    end
    // Return the symbol value.
    // $display("n: 0x%x", n);
    return n;
  endfunction

  typedef enum {
    SysFn_Invalid,
    SysFn_Time,
    SysFn_URW,
    SysFn_URH,
    SysFn_URB,
    SysFn_URR
  } sys_fn_e;

  // Parse and return a binary literal, shortening the supplied string.
  function automatic int unsigned get_bin(ref string s);
    int unsigned idx = 0;
    int unsigned n = 0;
    while (s[idx] inside {Char_0, Char_1, Char_Under}) begin
      if (s[idx] != Char_Under) n = (n << 1) + (s[idx] == Char_1);
      idx++;
    end
    s = chomp_str(idx, s);
    return n;
  endfunction

  // Parse and return a decimal literal, shortening the supplied string.
  function automatic int unsigned get_dec(ref string s);
    int unsigned idx = 0;
    int unsigned n = 0;
    while (isdigit(s[idx]) || s[idx] == Char_Under) begin
      if (s[idx] != Char_Under) n = (n * 10) + (s[idx] - Char_0);
      idx++;
    end
    s = chomp_str(idx, s);
    return n;
  endfunction

  // Parse and return a hexadecimal literal, shortening the supplied string.
  function automatic int unsigned get_hex(ref string s);
    int unsigned idx = 0;
    int unsigned n = 0;
    while (isxdigit(s[idx]) || s[idx] == Char_Under) begin
      if (s[idx] != Char_Under) n = {n[27:0], hexdig(s[idx])};
      idx++;
    end
    s = chomp_str(idx, s);
    return n;
  endfunction

  // Evaluate and return an unsigned integer from the given string, shortening the string.
  function automatic int unsigned get_uint(ref string str, input bit hex_default = 1'b0);
    int unsigned val = 0;
    if (str.len) begin
      unique case (str[0])
        Char_Bang,
        Char_Ampersand,
        Char_Bar,
        Char_Caret,
        Char_Plus,
        Char_Minus,
        Char_Asterisk,
        Char_Slash,
        Char_LT,
        Char_EQ,
        Char_GT: begin
          byte dup = 1'b0, ext = 1'b0;
          byte op = str[0];
          if (str[1] == op) begin
            str = chomp_str(2, str);
            dup = 1'b1;
          end else if (Char_Bang == op && str[1] == Char_EQ) begin
            str = chomp_str(2, str);
            ext = 1'b1;
          end else begin
            str = chomp_str(1, str);
          end
          val = get_uint(str, hex_default);
          if (str.len() && str[0] inside {Char_Comma, Char_Colon}) begin
            int unsigned b;
            str = chomp_str(1, str);
            b = get_uint(str, hex_default);
            case (op)
              Char_Bang:      val = ext ? (val != b) : !val;
              Char_Ampersand: val &= b;
              Char_Bar:       val |= b;
              Char_Caret:     val ^= b;
              Char_Plus:      val += b;
              Char_Minus:     val -= b;
              Char_Asterisk:  val *= b;
              Char_Slash:     val /= b;
              Char_LT:        val = dup ? (val << b) : (val < b);
              Char_GT:        val = dup ? (val >> b) : (val > b);
              default:        val = (val == b);
            endcase
          end
        end
        default: begin
          string ident;
          if (get_sym_name(str, ident)) begin
            sys_fn_e fn = sys_fn_match(ident);
            case (fn)
              SysFn_URW: val = $urandom;
              SysFn_URH: val = $urandom & 'hffff;
              SysFn_URB: val = $urandom & 'hff;
              SysFn_URR: begin
                int unsigned min, max;
                if (str[0] == Char_OP) str = chomp_str(1, str);
                min = get_uint(str, hex_default);
                if (str[0] == Char_Colon) str = chomp_str(1, str);
                max = get_uint(str, hex_default);
                if (str[0] == Char_CP) str = chomp_str(1, str);
                val = $urandom_range(max, min);
              end
              SysFn_Time: val = $time;
              default: begin
                val = get_sym_value(ident, caliptra_dev(cfg_sel));
              end
            endcase
          end else if ((str[0] == Char_0 && str[1] == Char_x) ||
                       (str[0] == Char_SQuote && str[1] == Char_h)) begin
            str = chomp_str(2, str);
            val = get_hex(str);
          end else if (str[0] == Char_SQuote && str[1] == Char_b) begin
            str = chomp_str(2, str);
            val = get_bin(str);
          end else if (str[0] == Char_SQuote && str[1] == Char_d) begin
            str = chomp_str(2, str);
            val = get_dec(str);
          end else if (hex_default && isxdigit(str[0])) begin
            val = get_hex(str);
          end else if (isdigit(str[0])) begin
            val = get_dec(str);
          end
        end
      endcase
    end
    return val;
  endfunction

  // Evaluate and return a cycle count from the given string, shortening the string.
  // To be independent of the clock frequency, the unsigned decimal number may be followed by
  // one of the following suffixes rather than specifying a raw cycle count:
  //   ms - milliseconds.
  //   us - microseconds.
  //   ns - nanoseconds.
  function automatic int unsigned get_interval(ref string str);
    int unsigned n = get_uint(str);
    if (str.len >= 2 && str[1] == Char_s) begin
      unique case (str[0])
        Char_m: begin
          n = (n * ((ClkFreq + 999) / 1000));
          str = chomp_str(2, str);
        end
        Char_u: begin
          n = ((n * ((ClkFreq + 999) / 1000)) + 999) / 1000;
          str = chomp_str(2, str);
        end
        Char_n: begin
          n = ((n * ((ClkFreq + 999) / 1000)) + 999_999) / 1000_000;
          str = chomp_str(2, str);
        end
        default: begin end
      endcase
    end
    return n;
  endfunction

  // Parse and return a string literal.
  // - the initial double quote is assumed to be present and already tested.
  function automatic string get_string(ref string str);
    int unsigned idx;
    string s;
    idx = 1;
    while (idx < str.len() && str[idx] != Char_DQuote) idx++;
    s = str.substr(1, idx - 1);
    str = chomp_str(idx + (str[idx] == Char_DQuote), str);
    return s;
  endfunction

  typedef struct {
    string name_full;
    byte   name_char;
  } cmd_desc_t;

  // Full command names, as alternatives to the single-letter forms.
  cmd_desc_t cmd_names[] = '{
    '{ name_full: "target", name_char: Char_t },
    '{ name_full: "write",  name_char: Char_w },
    '{ name_full: "read",   name_char: Char_r },
    '{ name_full: "load",   name_char: Char_l },
    '{ name_full: "save",   name_char: Char_s },
    '{ name_full: "dump",   name_char: Char_d },
    '{ name_full: "verify", name_char: Char_v },
    '{ name_full: "check",  name_char: Char_c },
    '{ name_full: "until",  name_char: Char_u },
    '{ name_full: "exit",   name_char: Char_x },
    '{ name_full: "if",     name_char: Char_i },
    '{ name_full: "else",   name_char: Char_e },
    '{ name_full: "endif",  name_char: Char_f },
    '{ name_full: "jump",   name_char: Char_j },
    '{ name_full: "branch", name_char: Char_b }
  };

  // If the head of the string matches ones of the above command names, replace it with the
  // single-letter equivalent command.
  function automatic int unsigned tokenise_command(ref string s);
    if (s.len() < 2 || s[1] != Char_Colon) begin
      for (int unsigned idx = 0; idx < cmd_names.size(); idx++) begin
        int unsigned len = cmd_names[idx].name_full.len();
        if (s.len() >= len && s.substr(0, len - 1) == cmd_names[idx].name_full) begin
          s = {cmd_names[idx].name_char, s.substr(len, s.len() - 1)};
          break;
        end
      end
    end
    return s.len();
  endfunction

  typedef struct {
    string   name;
    sys_fn_e id;
  } sys_fn_desc_t;

  sys_fn_desc_t sys_fn_names[] = '{
    '{ name: "$time", id: SysFn_Time },
    '{ name: "$urw",  id: SysFn_URW  },
    '{ name: "$urh",  id: SysFn_URH  },
    '{ name: "$urb",  id: SysFn_URB  },
    '{ name: "$urr",  id: SysFn_URR  }
  };

  function automatic sys_fn_e sys_fn_match(ref string s);
    for (int unsigned idx = 0; idx < sys_fn_names.size(); idx++) begin
      int unsigned len;
      len = sys_fn_names[idx].name.len();
      if (s.len >= len && s.substr(0, len - 1) == sys_fn_names[idx].name) begin
        s = chomp_str(len, s);
        return sys_fn_names[idx].id;
      end
    end
    return SysFn_Invalid;
  endfunction

  typedef enum {
    SysTask_Invalid,
    SysTask_DisplayH,
    SysTask_Display,
    SysTask_Time
  } sys_task_e;

  typedef struct {
    string     name;
    sys_task_e id;
  } sys_task_desc_t;

  sys_task_desc_t sys_task_names[] = '{
    '{ name: "$displayh", id: SysTask_DisplayH },
    '{ name: "$display",  id: SysTask_Display  },
    '{ name: "$time",     id: SysTask_Time     }
  };

  function automatic sys_task_e sys_task_match(ref string s);
    for (int unsigned idx = 0; idx < sys_task_names.size(); idx++) begin
      int unsigned len;
      len = sys_task_names[idx].name.len();
      if (s.len >= len && s.substr(0, len - 1) == sys_task_names[idx].name) begin
        s = chomp_str(len, s);
        return sys_task_names[idx].id;
      end
    end
    return SysTask_Invalid;
  endfunction

  // Conditional execution.
  bit skipping;
  // Collection and textual reporting of DAT/DCT entries when they are saved to a file.
  int unsigned dxt_idx, dxt_widx;
  logic [127:0] dxt_entry;
  int unsigned save_offset;
  string save_filename;
  logic [AW-1:0] dump_offset;
  typedef enum {
    ReadRsn_Report,  // Just reading and reporting the value.
    ReadRsn_Check,   // Immediate check against expectation.
    ReadRsn_Wait,    // Masked check against expectation, with timeout.
    ReadRsn_Assign   // Assign register value to variable.
  } read_rsn_e;
  typedef struct {
    read_rsn_e     reason;
    logic [DW-1:0] exp_data;
    string         ident;
  } exp_read_t;
  exp_read_t exp_reads[$];
  int unsigned save_len_req;
  int unsigned save_len;
  logic [31:0] delay;
  logic [31:0] rand_delay;
  logic rand_toggle;
  // Introduce pseudo-random delays between the commands executed.
  bit rand_delays = 1'b0;
  // Mask and value used in 'wait (U)ntil' handling.
  logic [DW-1:0] umask;
  logic [DW-1:0] uval;
  logic verifying;
  logic proceed;
  logic matched;
  logic loading;
  logic waiting;
  logic dumping;
  logic saving;

  initial begin
`ifdef INC_CALIPTRA
    string cal_regs;
    $display("Caliptra I3C Target included");
    void'($value$plusargs("cal_rtl=%s", cal_regs));
    cal_regs = {cal_regs, "/src/csr/I3CCSR.sv"};
    load_reg_names(cal_regs, 1'b1);
    add_default_syms(1'b1);
`endif
    load_reg_names("../../rtl/i3c_reg_pkg.sv");
    add_default_syms(1'b0);
    $display("Symbol tables initialised.\n");
  end

  // Advance the configuration logic; parses test script and performs the following operations:
  // - write to register/memory.
  // - read from register/memory.
  // - checked read from register/memory.
  // - delay for a specified number of cycles.
  // - load file contents into register/memory.
  // - save register/memory contents to file.
  always_ff @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni) begin
      cfg_addr_inc  <= 'h4;
      cfg_prog      <= 1'b0;
      cfg_sel       <= 2'b00;
      delay         <= '0;
      loading       <= 1'b0;
      proceed       <= 1'b1;
      dumping       <= 1'b0;
      waiting       <= 1'b0;
      verifying     <= 1'b0;
      saving        <= 1'b0;
      save_len      <= '0;
      rand_toggle   <= 1'b0;
      rand_delay    <= '0;
    end else begin
      if (proceed || (tl_h2d.a_valid & tl_d2h.a_ready)) begin
        // Note: this introduces some randomised delays _between_ operations but not within them,
        // e.g. loading and saving were built to run as fast as possible and the logic will not cope
        // with inter-transaction delays at present.
        if (rand_delays && proceed && rand_toggle) begin
          // Introduce randomised delays between the TL-UL transactions.
          if (|rand_delay) rand_delay <= rand_delay - 'b1;
          else rand_toggle <= 1'b0;
        end else begin
          rand_toggle <= rand_delays & ~|delay;  // Randomly elongating delay cycles can be costly.
          if (rand_delays) begin
            localparam int unsigned RandDelayMax = 'h10;
            localparam int unsigned RandDelayMin = 'h0;
            rand_delay <= $urandom_range(RandDelayMax, RandDelayMin);
          end
          if (loading) begin
            if (0 != msg_data.size()) begin : load_data
              // Alas we cannot drive 'X'-valued bytes through the TL-UL components even though we
              // want to check that the data is not used, because it triggers a lot of noisy
              // assertions.
              logic [top_pkg::TL_DW-1:0] d;
              d[7:0]   = msg_data.pop_front();
              d[15:8]  = msg_data.size() ? msg_data.pop_front() : 8'b0;
              d[23:16] = msg_data.size() ? msg_data.pop_front() : 8'b0;
              d[31:24] = msg_data.size() ? msg_data.pop_front() : 8'b0;
              // $display("Loading %x %x", d, cfg_addr + 4);
              // Issue write request.
              cfg_prog    <= 1'b1;
              cfg_addr    <= cfg_addr + cfg_addr_inc;
              cfg_opcode  <= tlul_pkg::PutFullData;
              cfg_wmask   <= '1;
              cfg_wdata   <= d;
              proceed     <= 1'b0;
            end else begin
              cfg_prog    <= 1'b0;
              loading     <= 1'b0;
              proceed     <= 1'b1;
            end
          end else if (saving | verifying) begin
            if (save_len_req != 0) begin
              // Issue read request; returned read data is collected later.
              cfg_prog      <= 1'b1;
              cfg_opcode    <= tlul_pkg::Get;
              cfg_addr      <= cfg_addr + cfg_addr_inc;
              cfg_wmask     <= '1;
              cfg_wdata     <= '0;
              save_len_req  <= save_len_req - 4;
              proceed       <= 1'b0;
            end else begin
              // Do not deassert `saving` until we have received all responses.
              cfg_prog    <= 1'b0;
              proceed     <= 1'b1;
            end
          end else if (waiting) begin
            if (matched) begin
              // Cease issuing new read requests, but do not deassert `waiting` until we have
              // received all the in-flight responses.
              cfg_prog    <= 1'b0;
              proceed     <= 1'b1;
            end else if (|delay) begin
              exp_read_t exp;
              exp.reason    = ReadRsn_Wait;
              exp.exp_data  = uval;
              exp_reads.push_back(exp);
              // Issue read request; returned read data is checked later.
              cfg_prog      <= 1'b1;
              cfg_opcode    <= tlul_pkg::Get;
              cfg_addr      <= cfg_addr + cfg_addr_inc;
              cfg_wmask     <= '1;
              cfg_wdata     <= '0;
              proceed       <= 1'b0;
              delay         <= delay - 'b1;
            end else begin
              string s;
              s = $sformatf("ERROR: Condition '([0x%x] & 0x%x) == 0x%x' was not met within timeout",
                            cfg_addr, umask, uval);
              log_result(s);
            end
          end else begin : read_config
            if (~|delay) begin
              string str;
              int len;
              if (cfg_files.size() > 0) begin
                // Iterate until we find a line that is not blank; consume no clock cycles.
                do begin
                  cfg_files[0].lineno++;
                  len = $fgets(str, cfg_files[0].fd);
                  if (logging) begin
                    // Indented logging of the script lines.
                    $display("  %0d: %s", cfg_files[0].lineno, str.substr(0, str.len() - 2));
                  end
                  // Commands may have a prefix, in order to avoid consuming a clock cycle before
                  // executing the command.
                  if (len > 0) begin
                    // Tokenise a command, if present; this allows longer command names for improved
                    // readability, whilst keeping the existing single-letter commands.
                    len = tokenise_command(str);
                    unique case (str[0])
                      // All commands may be prefixed with `T:<device>`, allowing the target of a
                      // write or read, for example, to be specified.
                      Char_T, Char_t: begin
                        // Select the target of all TL-UL traffic.
                        int unsigned t;
                        // T:<target>
                        str = chomp_str(2, str);
                        // Read the target device; the symbols 'O<n>' and 'C<n>' are predefined.
                        t = get_uint(str);
                        $display("TL-UL traffic directed at %0d", t);
                        if (str[0] == Char_Colon) str = chomp_str(1, str);
                        len = tokenise_command(str);
                        // This takes effect in the _next_ clock cycle, but that's correct for the
                        // register read/write traffic; the `cfg_` variables should not be used
                        // here.
                        cfg_sel <= t;
                        end
                      // Drop through, assume no prefix.
                      default: begin end
                    endcase
                  end
                end while (len > 0 && str[0] == Char_LF);
              end else len = 0;  // No implicit termination, activity may be ongoing.
              // Default, since many of the script commands do not involve TL-UL traffic.
              proceed <= 1'b1;
              cfg_prog <= 1'b0;
              if (len > 0 && (!skipping || str[0] inside {Char_E, Char_e, Char_F, Char_f})) begin
                unique case (str[0])
                  Char_LF: begin
                    // Ignore blank lines, and any line with just a 'prefix'.
                  end
                  Char_Period: begin
                    string name;
                    str = chomp_str(1, str);
                    if (get_sym_name(str, name)) begin
                      int unsigned line_offset;
                      line_offset = $ftell(cfg_files[0].fd);
                      // Labels are always in the default symbol table.
                      sym_table[name] = line_offset;
                      // $display("Created symbol '%s' at file offset 0x%x", name, line_offset);
                    end
                  end
                  // Time delay
                  Char_Hash: begin : read_delay
                    int unsigned cycles;
                    str = chomp_str(1, str);
                    cycles = get_interval(str);
                    $display("Delaying for %d cycle(s)", cycles);
                    delay <= cycles;
                  end
                  // System tasks
                  Char_Dollar: begin
                    sys_task_e st;
                    st = sys_task_match(str);
                    unique case (st)
                      SysTask_Display: begin
                        int unsigned d;
                        str = chomp_str(1, str);
                        if (str[0] == Char_DQuote) begin
                          string msg;
                          msg = get_string(str);
                          $display(msg);
                        end else begin
                          d = get_uint(str);
                          $display("%d", d);
                        end
                        str = chomp_str(1, str);
                      end
                      SysTask_DisplayH: begin
                        int unsigned d;
                        str = chomp_str(1, str);
                        d = get_uint(str);
                        str = chomp_str(1, str);
                        $display("0x%x", d);
                      end
                      SysTask_Time: $display("%t", $time);
                      default: begin
                        string s;
                        s = $sformatf("FATAL ERROR: System task '%s' not recognised.", str);
                        log_result(s);
                      end
                    endcase
                  end
                  // Comments
                  Char_Slash: $display(str.substr(0, str.len() - 2));
                  Char_BackTick: begin
                    str = chomp_str(1, str);
                    unique case (str[0])
                      // Script file inclusion.
                      Char_I, Char_i: begin
                        str = chomp_str(2, str);
                        str = str.substr(0, str.len() - 2);
                        $display("Including file '%s'", str);
                        config_open(str);
                      end
                      default: unknown_command(str);
                    endcase
                  end
                  // Assignment
                  Char_EQ: begin
                    string name;
                    str = chomp_str(1, str);
                    if (get_sym_name(str, name)) begin
                      int unsigned d;
                      str = chomp_str(1, str);
                      d = get_uint(str);
                      set_sym_value(name, d);
                    end
                  end
                  // Conditional branching to label.
                  Char_B, Char_b: begin
                    int unsigned d;
                    string name;
                    str = chomp_str(2, str);
                    d = get_uint(str);
                    str = chomp_str(1, str);
                    if (d && get_sym_name(str, name)) begin
                      // $display("C.branching to '%s'", name);
                      void'($fseek(cfg_files[0].fd, sym_table[name], 0));
                    end
                  end
                  // Jump to label.
                  Char_J, Char_j: begin
                    string name;
                    str = chomp_str(2, str);
                    if (get_sym_name(str, name)) begin
                      // $display("Jumping to '%s'", name);
                      void'($fseek(cfg_files[0].fd, sym_table[name], 0));
                    end
                  end
                  // Conditional execution.
                  Char_I, Char_i: begin
                    int unsigned d;
                    str = chomp_str(2, str);
                    d = get_uint(str);
                    skipping = !d;
                  end
                  Char_E, Char_e: skipping = !skipping;
                  Char_F, Char_f: skipping = 1'b0;
                  // Load file, optionally to a single, fixed address (e.g. FIFO).
                  Char_L, Char_l: begin
                    int unsigned ldoff;
                    int unsigned addr;
                    int ldlen;
                    string filename;
                    bit fifo;
                    fifo = (str[1] inside {Char_F, Char_f});
                    if (fifo) begin
                      str = chomp_str(1, str);
                      cfg_addr_inc <= 32'h0;
                    end else begin
                      cfg_addr_inc <= 32'h4;
                    end
                    str = chomp_str(2, str);
                    addr = get_uint(str, .hex_default(1'b1));
                    str = chomp_str(1, str);
                    void'(get_filename(str, filename));
                    // By default we load the entire file.
                    ldoff = 0;
                    ldlen = -1;
                    if (str[0] == Char_Colon) begin
                      str = chomp_str(1, str);
                      ldoff = get_uint(str, .hex_default(1'b1));
                      if (str[0] == Char_Colon && str[1] != Char_Minus) begin
                        str = chomp_str(1, str);
                        ldlen = get_uint(str, .hex_default(1'b1));
                      end
                    end
                    $display("Loading file '%s' at 0x%x", filename, addr);
                    if (ldoff > 0 || ldlen >= 0) begin
                      $display(" - 0x%x byte(s) from offset 0x%x", ldlen, ldoff);
                    end
                    void'(load_ddr_file(msg_data, filename, ldoff, ldlen));
                    // When loading, the address is incremented before use if it's varying.
                    cfg_addr <= addr - (fifo ? 'h0 : 'h4);
                    loading <= (msg_data.size() != 0);
                    proceed <= 1'b1;
                  end
                  // Dump registers to file, or
                  // Save file, or
                  // Verify against file.
                  Char_D, Char_d, Char_S, Char_s, Char_V, Char_v: begin : dsv_file
                    int unsigned addr;
                    int unsigned len;
                    bit check;
                    bit fifo;
                    bit dump;
                    check = (str[0] inside {Char_V, Char_v});
                    dump  = (str[0] inside {Char_D, Char_d});
                    fifo  = (str[1] inside {Char_F, Char_f});
                    if (fifo) begin
                      str = chomp_str(1, str);
                      cfg_addr_inc <= 32'h0;
                    end else begin
                      cfg_addr_inc <= 32'h4;
                    end
                    str = chomp_str(2, str);
                    addr = get_uint(str, .hex_default(1'b1));
                    str = chomp_str(1, str);
                    len = get_uint(str, .hex_default(1'b1));
                    str = chomp_str(1, str);
                    void'(get_filename(str, save_filename));
                    // By default we save/verify an entire file.
                    save_offset = 0;
                    if (str[0] == Char_Colon) begin
                      str = chomp_str(1, str);
                      save_offset = get_uint(str, .hex_default(1'b1));
                    end
                    if (check) begin : check_file
                      logic [7:0] chk_bytes[$];
                      int unsigned idx;
                      logic [31:0] dw;
                      $display("Verifying %x byte(s) against file '%s'", len, save_filename);
                      chk_bytes.delete();
                      void'(load_file(chk_bytes, save_filename, save_offset, len));
                      dw = '0;
                      // We need to reformat the bytes into words for checking logic because the
                      // TL-UL access reads words.
                      idx = 0;
                      while (idx < chk_bytes.size()) begin
                        case (idx[1:0])
                          2'b00:   dw[7:0]   = chk_bytes[idx];
                          2'b01:   dw[15:8]  = chk_bytes[idx];
                          2'b10:   dw[23:16] = chk_bytes[idx];
                          default: dw[31:24] = chk_bytes[idx];
                        endcase
                        // Does this complete a word?
                        if ((idx >= chk_bytes.size() - 1) || &idx[1:0]) begin
                          exp_read_t exp;
                          exp.reason    = ReadRsn_Check;
                          exp.exp_data  = dw;
                          exp_reads.push_back(exp);
                          dw = '0;
                        end
                        idx++;
                      end
                    end else if (dump) begin
                      $display("Dumping %x byte(s) of registers to file '%s'", len, save_filename);
                    end else $display("Saving file '%s' of %x byte(s)", save_filename, len);
                    save_len_req <= len;
                    save_len    <= len - 4;  // Used before decrement.
                    // When saving, the address is incremented before use, except for FIFOs.
                    cfg_addr    <= addr - (fifo ? 'h0 : 'h4);
                    verifying   <= (len != 0) &  check;
                    saving      <= (len != 0) & !check;
                    dump_offset <= addr;
                    dumping     <= dump;
                    proceed     <= 1'b1;
                    dxt_idx     <= '0;
                    dxt_widx    <= '0;
                  end
                  // Terminate simulation.
                  Char_X, Char_x: begin
                    $display("=== Terminating at end of configuration script ===\n");
                    log_result("PASS");
                  end
                  // Register read, write and check operations.
                  default: begin : reg_op
                    int unsigned addr, wmask, wdata;
                    tlul_pkg::tl_a_op_e opcode;
                    string name;
                    case (str[0])
                      // Check register value.
                      Char_C, Char_c: begin
                        exp_read_t exp;
                        str = chomp_str(2, str);
                        addr = get_uint(str, .hex_default(1'b1));
                        str = chomp_str(1, str);
                        exp.exp_data = get_uint(str, .hex_default(1'b1));
                        exp.reason = ReadRsn_Check;
                        exp_reads.push_back(exp);
                        opcode = tlul_pkg::Get;
                      end
                      // Read register.
                      Char_R, Char_r: begin
                        exp_read_t exp;
                        str = chomp_str(2, str);
                        addr = get_uint(str, .hex_default(1'b1));
                        // We must retain an expectation of read data, even though the value is of
                        // no consequence beyond reporting, to avoid interfering with
                        // saving/checking.
                        if (str.len() > 2 && (str[0] == Char_Colon && str[1] == Char_EQ)) begin
                          str = chomp_str(2, str);
                          exp.reason = ReadRsn_Assign;
                          exp.ident  = str.substr(0, str.len() - 2);
                        end else exp.reason = ReadRsn_Report;
                        exp_reads.push_back(exp);
                        opcode = tlul_pkg::Get;
                      end
                      // delay Until register has the expected value.
                      Char_U, Char_u: begin
                        int unsigned mask, val;
                        int unsigned cycles;
                        exp_read_t exp;
                        if (str[1] == Char_F || str[1] == Char_f) begin
                          str = chomp_str(3, str);
                          cfg_addr_inc <= 32'h0;
                        end else begin
                          str = chomp_str(2, str);
                          cfg_addr_inc <= 32'h4;
                        end
                        // At most this many cycles may elapse.
                        cycles = get_interval(str);
                        if (str[0] == Char_Colon) str = chomp_str(1, str);
                        // Repeatedly read from this register...
                        addr = get_uint(str, .hex_default(1'b1));
                        // ...until the masked value matches the expectation.
                        str = chomp_str(1, str);
                        mask = get_uint(str, .hex_default(1'b1));
                        str = chomp_str(1, str);
                        val = get_uint(str, .hex_default(1'b1));
                        $display("Waiting whilst ([0x%x] & 0x%x) != 0x%x)", addr, mask, val);
                        $display(" - up to %0d cycle(s)", cycles);
                        exp.reason    = ReadRsn_Wait;
                        exp.exp_data  = val;
                        exp_reads.push_back(exp);
                        // Retain the values for use in checking the read data.
                        umask   <= mask;
                        uval    <= val;
                        delay   <= cycles;
                        matched <= 1'b0;
                        waiting <= 1'b1;
                        opcode = tlul_pkg::Get;
                      end
                      // Write register.
                      Char_W, Char_w: begin
                        str = chomp_str(2, str);
                        addr = get_uint(str, .hex_default(1'b1));
                        str = chomp_str(1, str);
                        wmask = get_uint(str, .hex_default(1'b1));
                        str = chomp_str(1, str);
                        wdata = get_uint(str, .hex_default(1'b1));
                        opcode = &wmask[top_pkg::TL_DBW-1:0] ? tlul_pkg::PutFullData
                                                             : tlul_pkg::PutPartialData;
                      end
                      default: unknown_command(str);
                    endcase
                    case (opcode)
                      tlul_pkg::PutFullData: $display("Write [%x]:%x", addr, wdata);
                      tlul_pkg::PutPartialData: $display("Write [%x]:%x,%x", addr, wmask, wdata);
                      default: $display("Read [%x]", addr);
                    endcase
                    cfg_prog    <= 1'b1;
                    cfg_addr    <= addr;
                    cfg_opcode  <= tlul_pkg::tl_a_op_e'(opcode);
                    cfg_wmask   <= wmask[top_pkg::TL_DBW-1:0];
                    cfg_wdata   <= wdata;
                    // We must wait until the transfer has completed.
                    proceed     <= 1'b0;
                  end
                endcase
              end else if (len <= 0 || $feof(cfg_files[0].fd)) begin
                $fclose(cfg_files[0].fd);
                void'(cfg_files.pop_front());
                if (!cfg_files.size()) begin
                  // All done.
                  cfg_prog <= 1'b0;
                end
              end else begin
                // All done.
                cfg_prog <= 1'b0;
                proceed  <= (len > 0);
              end
            end else delay <= delay - 1'b1;
          end
        end
      end
      // Catch and report any errors; we're not expecting the DUT to return errors unless we're
      // blindly dumping the entire register space.
      if (&{!dumping, tl_d2h.d_valid, tl_h2d.d_ready, tl_d2h.d_error}) begin
        log_result("FATAL ERROR: DUT returned TL-UL error");
      end
      // Returned data from the DUT.
      if (&{tl_d2h.d_valid, tl_h2d.d_ready, tl_d2h.d_opcode == tlul_pkg::AccessAckData}) begin
        if (saving) begin
          // Under-construction DAT or DCT entry.
          // TODO: `cfg_addr` will have advanced in general; perhaps we need a local address counter
          // for tracking the returned data?
          if (((cfg_addr & ~(i3c_reg_pkg::I3C_DAT_SIZE-1)) == i3c_reg_pkg::I3C_DAT_OFFSET ||
              ((cfg_addr & ~(i3c_reg_pkg::I3C_DCT_SIZE-1)) == i3c_reg_pkg::I3C_DCT_OFFSET)) &&
              ~|cfg_sel) begin
            dxt_entry[(32*dxt_widx) +: 32] = tl_d2h.d_data;
            if ((cfg_addr & ~(i3c_reg_pkg::I3C_DAT_SIZE-1)) == i3c_reg_pkg::I3C_DAT_OFFSET) begin
              if (dxt_widx == 'h1) begin
                report_dat_entry(dxt_idx, i3c_hci_pkg::i3c_dat_entry_t'(dxt_entry[63:0]));
                dxt_idx   <= dxt_idx + 'b1;
                dxt_widx  <= '0;
              end else dxt_widx <= dxt_widx + 'b1;
            end else if (dxt_widx == 'h3) begin
              report_dct_entry(dxt_idx, i3c_hci_pkg::i3c_dct_entry_t'(dxt_entry));
              dxt_idx   <= dxt_idx + 'b1;
              dxt_widx  <= '0;
            end else dxt_widx <= dxt_widx + 'b1;
          end
          msg_data.push_back(tl_d2h.d_data[7:0]);
          msg_data.push_back(tl_d2h.d_data[15:8]);
          msg_data.push_back(tl_d2h.d_data[23:16]);
          msg_data.push_back(tl_d2h.d_data[31:24]);
          // Have we yet captured enough data?
          if (~|save_len) begin
            if (dumping) begin
              dump_regs(dump_offset, msg_data, save_filename, cfg_sel);
            end else begin
              void'(save_file(msg_data, save_filename, save_offset));
            end
            $display("File '%s' saved", save_filename);
            msg_data.delete();
            saving <= 1'b0;
          end begin
            save_len <= save_len - 4;
          end
        end else if (0 != exp_reads.size() && exp_reads[0].reason != ReadRsn_Report) begin : chk_rd
          // Checking the read data against an expectation.
          logic [DW-1:0] exp_val, act_val;
          exp_read_t exp;
          exp = exp_reads.pop_front();
          exp_val = exp.exp_data;
          act_val = tl_d2h.d_data;
          case (exp.reason)
            ReadRsn_Assign: begin
              // Assign the read data to a symbol.
              string ident;
              ident = exp.ident;
              set_sym_value(ident, act_val);
            end
            ReadRsn_Check:  begin
              $display("CHECK: 0x%x against expectation 0x%x", act_val, exp_val);
              if (act_val !== exp_val) begin
                string s;
                s = $sformatf("ERROR: Actual value 0x%x did not match expected value 0x%x",
                              act_val, exp_val);
                log_result(s);
              end
              if (~|exp_reads.size()) verifying <= 1'b0;
            end
            ReadRsn_Wait: begin
              if ((act_val & umask) == exp_val) begin
                $display(" => condition met");
                // Once we have a match we must cease issuing new read requests and await all
                // responses before proceeding.
                if (0 != exp_reads.size()) matched <= 1'b1;
                else begin
                  waiting <= 1'b0;
                  delay   <= '0;
                end
              end else if (matched) begin
                $display("still waiting...had met %d", matched);
                $display("%x %x %d", act_val, exp_val, exp_reads.size());
                $finish;
              end
            end
            default: begin
              string s;
              s = $sformatf("FATAL ERROR: No rhyme or reason %p", exp.reason);
              log_result(s);
            end
          endcase
        end else begin : report_read
          if (exp_reads.size()) begin
            // Discard the expectation.
            void'(exp_reads.pop_front());
          end
          $display(" => 0x%x", tl_d2h.d_data);
        end
      end
    end
  end

  `ifdef INC_CALIPTRA
    `include "caliptra/caliptra_i3c.sv"
  `else
    // When the Caliptra I3C Target is excluded, deactivate its signals.
    // TODO: Perhaps we should have error responders here?
    always_comb begin
      for (int unsigned c = 0; c < NumCals; c++) begin
        cal_tl_d2h[c] = '0;
        `ifndef TL_INTEG_NAMING
          // Ensure the driver enables are defined, but leave the SCL/SDA outputs themselves
          // undriven.
          cal_scl_pp_en[c] = 1'b0;
          cal_sda_pp_en[c] = 1'b0;
          cal_sda_od_en[c] = 1'b0;
        `endif
      end
    end
  `endif

endmodule
