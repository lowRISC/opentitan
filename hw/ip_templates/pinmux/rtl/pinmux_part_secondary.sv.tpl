// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

<%!
  from ipgen.pinmux_gen import PART_SECONDARY, mio_in_muxed_in, mio_pad_muxed_in
%>\
// The secondary partition of pinmux. This partition can be powered off in deep sleep, so it only
// contains muxing logic for signals only used/driven by peripherals which are in the same domain.

`include "prim_assert.sv"

module pinmux_part_secondary
  import pinmux_pkg::*;
  import pinmux_reg_pkg::*;
% if enable_boundary_scan_bypass:
  import prim_pad_wrapper_pkg::*;
#(
  // Target-specific pinmux configuration passed down from the
  // target-specific top-level.
  parameter target_cfg_t TargetCfg = DefaultTargetCfg
)
% endif
(
% if not enable_boundary_scan_bypass:
  // clk and rst are only used by assertions.
% endif
  input clk_i,
  input rst_ni,

  // Muxed Peripheral side
  input  logic [NMioPeriphOut-1:0] periph_to_mio_i,
  input  logic [NMioPeriphOut-1:0] periph_to_mio_oe_i,
  output logic [NMioPeriphIn-1:0]  mio_to_periph_o,

  // Dedicated Peripheral side
  input  logic [NDioPads-1:0] periph_to_dio_i,
  input  logic [NDioPads-1:0] periph_to_dio_oe_i,
  output logic [NDioPads-1:0] dio_to_periph_o,

% if enable_boundary_scan_bypass:
  // LC qualifier for boundary scan bypass
  // SEC_CM: LC_BOUNDARY_SCAN_EN.INTERSIG.MUBI
  input  lc_ctrl_pkg::lc_tx_t lc_boundary_scan_en_i,

% endif
  // Intra-IP connections
  input  p2s_t p2s_i,
  output s2p_t s2p_o
);

  /////////////////////
  // MIO Input Muxes //
  /////////////////////
  // The MIO input muxes for peripherals residing in the same domain as this partition. We however
  // stack and loop over all peripherals for convenient indexing but just tie-off irrelevant
  // mio_to_periph_o signals. All raw input signals come directly from the primary partition. See
  // the primary partition for a more detailed explanation.

  // Stack input and default signals for convenient indexing below. Possible defaults are
  // constant 0 or 1. Make sure mux is aligned to a power of 2 to avoid Xes.
  logic [AlignedMioInMuxSize-1:0] mio_mux;
  assign mio_mux = AlignedMioInMuxSize'({p2s_i.mio_in, 1'b1, 1'b0});

  for (genvar k = 0; k < NMioPeriphIn; k++) begin : gen_mio_periph_in
    if (MioPeriphInselPartition[k] == MuxPartSecondary ||
        MioPeriphInselPartition[k] == MuxPartBoth) begin : gen_mio_in_mux
      // This peripheral is handled by this pinmux partition. Apply the pinmux matrix and
      // instantiate the mux. Illegal selections are masked to constant 0.
      logic [AlignedMioInMuxSize-1:0] mio_mux_legal;
      assign mio_mux_legal = mio_mux & AlignedMioInMuxSize'(MioPeriphInselLegal[k]);

      // The actual mux. Index using configured insel.
      assign mio_to_periph_o[k] = mio_mux_legal[p2s_i.reg2hw.mio_periph_insel[k].q];
    end else begin : gen_no_mio_in_mux
      // This peripheral is not managed by this partition. Its signal will not be used in this
      // domain. Tie it off here.
      assign mio_to_periph_o[k] = '0;

      logic unused_mio_periph_insel;
      assign unused_mio_periph_insel = ^p2s_i.reg2hw.mio_periph_insel[k];
    end
  end
% if not any(mio_in_muxed_in(mio_periph_ins, PART_SECONDARY)):

  // No MIO peripheral input is muxed in this partition.
  logic unused_mio_mux_all;
  assign unused_mio_mux_all = ^mio_mux;
% endif

  //////////////////////
  // MIO Output Muxes //
  //////////////////////
  // The MIO output muxes generate a vector with the result for each pad. However, we only provide
  // valid values for pads fully muxed in this partition. The other pads are tied-off. The primary
  // partition will mux between the two 'muxing' results.
  logic [AlignedMioOutMuxSize-1:0] periph_data, periph_oe;
  logic [NMioPads-1:0] periph_data_muxed, periph_oe_muxed;

  // We expect that the periph_to_mio[_oe]_i are tied off for peripherals not managed by this
  // partition.
  assign periph_data = AlignedMioOutMuxSize'({periph_to_mio_i,     1'b0, 1'b1, 1'b0});
  assign periph_oe   = AlignedMioOutMuxSize'({periph_to_mio_oe_i,  1'b0, 1'b1, 1'b1});

  for (genvar k = 0; k < NMioPads; k++) begin : gen_mio_out
    if (!MioPadMuxedInPrimary[k]) begin : gen_mio_out_mux
      // Apply the pinmux matrix. Illegal selections are masked implicitly to high-Z (data and
      // enable are 0).
      logic [AlignedMioOutMuxSize-1:0] periph_data_legal, periph_oe_legal;
      assign periph_data_legal = periph_data & AlignedMioOutMuxSize'(MioOutselLegal[k]);
      assign periph_oe_legal   = periph_oe   & AlignedMioOutMuxSize'(MioOutselLegal[k]);

      // Mux the peripheral source based on the configured index.
      assign periph_data_muxed[k] = periph_data_legal[p2s_i.reg2hw.mio_outsel[k].q];
      assign periph_oe_muxed[k]   = periph_oe_legal[p2s_i.reg2hw.mio_outsel[k].q];
    end else begin : gen_no_mio_out_mux
      // This output is managed by the other partition, so we tie it off to default values.
      assign periph_data_muxed[k] = '0;
      assign periph_oe_muxed[k]   = '0;

      logic unused_mio_outsel;
      assign unused_mio_outsel = ^p2s_i.reg2hw.mio_outsel[k];
    end
  end
% if not any(mio_pad_muxed_in(n_mio_pads, mio_periph_outs, PART_SECONDARY)):

  // No MIO pad is muxed in this partition.
  logic unused_periph_out;
  assign unused_periph_out = ^{periph_data, periph_oe};
% endif

  // Forward the raw inputs and result to the other partition.
  assign s2p_o.periph_data = periph_to_mio_i;
  assign s2p_o.periph_oe   = periph_to_mio_oe_i;
  assign s2p_o.pad_data    = periph_data_muxed;
  assign s2p_o.pad_oe      = periph_oe_muxed;

  /////////////////////
  // DIO connections //
  /////////////////////
  // Inputs are just forwarded from the pads via the other partition.
  // Outputs are forwarded to the other partition.
  assign dio_to_periph_o        = p2s_i.dio_to_periph;
  assign s2p_o.periph_to_dio    = periph_to_dio_i;
  assign s2p_o.periph_to_dio_oe = periph_to_dio_oe_i;

% if enable_boundary_scan_bypass:
  ///////////////////////////////
  // DFT: Boundary scan bypass //
  ///////////////////////////////
  // Instantiate buffers so DFT can hook up the signals. In open-source we tie-off the signals and
  // disable the bypass. The enables are additionally gated such that the bypass can only be
  // enabled in life cycle states with DFT enabled.
  // Integration note:
  // The enable signals must be isolated to zero and the reset values driving the enable signals
  // must also be zero. The pwrmgr releases the clamp before the MAIN resets are released. So the
  // DFT-inserted drivers must be reset to 0 by the MAIN reset, or they can drive the pads at
  // power-up or wakeup.
  lc_ctrl_pkg::lc_tx_t [0:0] lc_boundary_scan_en;
  prim_lc_sync #(
    .NumCopies(1)
  ) u_prim_lc_sync_boundary_scan_en (
    .clk_i,
    .rst_ni,
    .lc_en_i(lc_boundary_scan_en_i),
    .lc_en_o(lc_boundary_scan_en)
  );

  logic bs_bypass_en;
  assign bs_bypass_en = lc_ctrl_pkg::lc_tx_test_true_strict(lc_boundary_scan_en[0]);

  logic      [NumIOs-1:0] bs_bypass_en_gated;
  logic      [NumIOs-1:0] bs_bypass_out_buf;
  logic      [NumIOs-1:0] bs_bypass_oe_buf;
  pad_attr_t [NumIOs-1:0] bs_bypass_attr_buf;

  for (genvar io = 0; io < NumIOs; io++) begin : gen_bs_bypass_buf
    pad_attr_t attr_raw;
    pad_attr_t warl_mask;

    prim_and2 #(
      .Width(1)
    ) u_prim_and2_bs_bypass_en (
      .in0_i(1'b0), // DFT hook
      .in1_i(bs_bypass_en),
      .out_o(bs_bypass_en_gated[io])
    );

    prim_buf #(
      .Width(1)
    ) u_prim_buf_bs_bypass_out (
      .in_i(1'b0), // DFT hook
      .out_o(bs_bypass_out_buf[io])
    );

    prim_buf #(
      .Width(1)
    ) u_prim_buf_bs_bypass_oe (
      .in_i(1'b0), // DFT hook
      .out_o(bs_bypass_oe_buf[io])
    );

    prim_buf #(
      .Width($bits(pad_attr_t))
    ) u_prim_buf_bs_bypass_attr (
      .in_i('0), // DFT hook
      .out_o(attr_raw)
    );

    if (io < NMioPads) begin : gen_mio_warl
      prim_pad_attr #(
        .PadType(TargetCfg.mio_pad_type[io])
      ) u_prim_pad_attr (
        .attr_warl_o(warl_mask)
      );
    end else begin : gen_dio_warl
      prim_pad_attr #(
        .PadType(TargetCfg.dio_pad_type[io - NMioPads])
      ) u_prim_pad_attr (
        .attr_warl_o(warl_mask)
      );
    end

    // Filter out unused pad attributes before the PD boundary.
    assign bs_bypass_attr_buf[io] = attr_raw & warl_mask;
  end

  assign s2p_o.bs_bypass_en   = bs_bypass_en_gated;
  assign s2p_o.bs_bypass_out  = bs_bypass_out_buf;
  assign s2p_o.bs_bypass_oe   = bs_bypass_oe_buf;
  assign s2p_o.bs_bypass_attr = bs_bypass_attr_buf;

% endif
  ///////////////////////////
  // Unused reg2hw signals //
  ///////////////////////////
  logic unused_reg2hw;
  assign unused_reg2hw = ^{
% if enable_rram_tap:
    p2s_i.reg2hw.rram_jtag_sel,
% endif
    p2s_i.reg2hw.alert_test,
    p2s_i.reg2hw.mio_pad_attr,
    p2s_i.reg2hw.dio_pad_attr,
    p2s_i.reg2hw.mio_pad_sleep_status,
    p2s_i.reg2hw.mio_pad_sleep_en,
    p2s_i.reg2hw.mio_pad_sleep_mode,
    p2s_i.reg2hw.dio_pad_sleep_status,
    p2s_i.reg2hw.dio_pad_sleep_en,
    p2s_i.reg2hw.dio_pad_sleep_mode,
    p2s_i.reg2hw.wkup_detector_en,
    p2s_i.reg2hw.wkup_detector,
    p2s_i.reg2hw.wkup_detector_cnt_th,
    p2s_i.reg2hw.wkup_detector_padsel,
    p2s_i.reg2hw.wkup_cause
  };
% if not enable_boundary_scan_bypass:

  logic unused_clk;
  logic unused_rst_n;
  assign unused_clk   = clk_i;
  assign unused_rst_n = rst_ni;
% endif

  ////////////////
  // Assertions //
  ////////////////

  // mio_to_periph_o and dio_to_periph_o are muxed pad signals, which simulation can drive to X.
  // So we cannot enforce known values for these.
  `ASSERT_KNOWN(S2pPeriphOeKnownO_A, s2p_o.periph_oe)
  `ASSERT_KNOWN(S2pPadOeKnownO_A, s2p_o.pad_oe)
  `ASSERT_KNOWN(S2pPeriphToDioOeKnownO_A, s2p_o.periph_to_dio_oe)
% if enable_boundary_scan_bypass:
  `ASSERT_KNOWN(S2pBsBypassEnKnownO_A, s2p_o.bs_bypass_en)
  `ASSERT_KNOWN(S2pBsBypassOutKnownO_A, s2p_o.bs_bypass_out)
  `ASSERT_KNOWN(S2pBsBypassOeKnownO_A, s2p_o.bs_bypass_oe)
  `ASSERT_KNOWN(S2pBsBypassAttrKnownO_A, s2p_o.bs_bypass_attr)
% endif

endmodule
