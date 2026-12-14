// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// The primary partition of the pinmux. This is intended to be instantiated in AON.
//
// This partition contains all retention logic, strap sampling and JTAG muxing.
// It also contains the muxing logic which must always be active. It also handles which partition
// provides the final muxing output values (all pad outputs are either muxed here or in the
// secondary partition).

`include "prim_assert.sv"

module pinmux_part_primary
  import pinmux_pkg::*;
  import pinmux_reg_pkg::*;
  import prim_pad_wrapper_pkg::*;
#(
  // Taget-specific pinmux configuration passed down from the
  // target-specific top-level.
  parameter target_cfg_t TargetCfg = DefaultTargetCfg,
  parameter logic [NumAlerts-1:0] AlertAsyncOn = {NumAlerts{1'b1}},
  // Number of cycles a differential skew is tolerated on the alert signal
  parameter int unsigned AlertSkewCycles = 1
) (
  input                            clk_i,
  input                            rst_ni,
  // Scan enable
  input  prim_mubi_pkg::mubi4_t    scanmode_i,
  // Slow always-on clock
  input                            clk_aon_i,
  input                            rst_aon_ni,
  // Wakeup request, running on clk_aon_i
  output logic                     pin_wkup_req_o,
  // Sleep enable and strap sample enable
  // from pwrmgr, running on clk_i
  input                            sleep_en_i,
  // Bus Interface (device)
  input  tlul_pkg::tl_h2d_t        tl_i,
  output tlul_pkg::tl_d2h_t        tl_o,
  // Alerts
  input  prim_alert_pkg::alert_rx_t [NumAlerts-1:0] alert_rx_i,
  output prim_alert_pkg::alert_tx_t [NumAlerts-1:0] alert_tx_o,
  // Muxed Peripheral side
  input        [NMioPeriphOut-1:0] periph_to_mio_i,
  input        [NMioPeriphOut-1:0] periph_to_mio_oe_i,
  output logic [NMioPeriphIn-1:0]  mio_to_periph_o,
  // Dedicated Peripheral side
  input        [NDioPads-1:0]      periph_to_dio_i,
  input        [NDioPads-1:0]      periph_to_dio_oe_i,
  output logic [NDioPads-1:0]      dio_to_periph_o,
  // Pad side
  // MIOs
  output prim_pad_wrapper_pkg::pad_attr_t [NMioPads-1:0] mio_attr_o,
  output logic                            [NMioPads-1:0] mio_out_o,
  output logic                            [NMioPads-1:0] mio_oe_o,
  input                                   [NMioPads-1:0] mio_in_i,
  // DIOs
  output prim_pad_wrapper_pkg::pad_attr_t [NDioPads-1:0] dio_attr_o,
  output logic                            [NDioPads-1:0] dio_out_o,
  output logic                            [NDioPads-1:0] dio_oe_o,
  input                                   [NDioPads-1:0] dio_in_i,
  // Intra-IP connections
  output p2s_t p2s_o,
  input  s2p_t s2p_i
);

  //////////////////////////////////
  // Regfile Breakout and Mapping //
  //////////////////////////////////

  logic [NumAlerts-1:0] alert_test, alerts;
  pinmux_reg2hw_t reg2hw;
  pinmux_hw2reg_t hw2reg;

  pinmux_reg_top u_reg (
    .clk_i,
    .rst_ni,
    .clk_aon_i,
    .rst_aon_ni,
    .tl_i,
    .tl_o,
    .reg2hw,
    .hw2reg,
    // SEC_CM: BUS.INTEGRITY
    .intg_err_o(alerts[0])
  );

  // Forward reg2hw to secondary partition for muxing.
  assign p2s_o.reg2hw = reg2hw;

  ////////////
  // Alerts //
  ////////////

  assign alert_test = {
    reg2hw.alert_test.q &
    reg2hw.alert_test.qe
  };

  for (genvar i = 0; i < NumAlerts; i++) begin : gen_alert_tx
    prim_alert_sender #(
      .AsyncOn(AlertAsyncOn[i]),
      .SkewCycles(AlertSkewCycles),
      .IsFatal(1'b1)
    ) u_prim_alert_sender (
      .clk_i,
      .rst_ni,
      .alert_test_i  ( alert_test[i] ),
      .alert_req_i   ( alerts[0]     ),
      .alert_ack_o   (               ),
      .alert_state_o (               ),
      .alert_rx_i    ( alert_rx_i[i] ),
      .alert_tx_o    ( alert_tx_o[i] )
    );
  end

  /////////////////////////////
  // Pad attribute registers //
  /////////////////////////////

  prim_pad_wrapper_pkg::pad_attr_t [NDioPads-1:0] dio_pad_attr_q;
  prim_pad_wrapper_pkg::pad_attr_t [NMioPads-1:0] mio_pad_attr_q;

  always_ff @(posedge clk_i or negedge rst_ni) begin : p_regs
    if (!rst_ni) begin
      dio_pad_attr_q <= DioPadAttrResval;
      mio_pad_attr_q <= MioPadAttrResval;
    end else begin
      // dedicated pads
      for (int kk = 0; kk < NDioPads; kk++) begin
        if (reg2hw.dio_pad_attr[kk].drive_strength.qe) begin
          dio_pad_attr_q[kk].drive_strength <= reg2hw.dio_pad_attr[kk].drive_strength.q;
        end
        if (reg2hw.dio_pad_attr[kk].slew_rate.qe) begin
          dio_pad_attr_q[kk].slew_rate      <= reg2hw.dio_pad_attr[kk].slew_rate.q;
        end
        if (reg2hw.dio_pad_attr[kk].input_disable.qe) begin
          dio_pad_attr_q[kk].input_disable  <= reg2hw.dio_pad_attr[kk].input_disable.q;
        end
        if (reg2hw.dio_pad_attr[kk].od_en.qe) begin
          dio_pad_attr_q[kk].od_en          <= reg2hw.dio_pad_attr[kk].od_en.q;
        end
        if (reg2hw.dio_pad_attr[kk].schmitt_en.qe) begin
          dio_pad_attr_q[kk].schmitt_en     <= reg2hw.dio_pad_attr[kk].schmitt_en.q;
        end
        if (reg2hw.dio_pad_attr[kk].keeper_en.qe) begin
          dio_pad_attr_q[kk].keep_en        <= reg2hw.dio_pad_attr[kk].keeper_en.q;
        end
        if (reg2hw.dio_pad_attr[kk].pull_select.qe) begin
          dio_pad_attr_q[kk].pull_select    <= reg2hw.dio_pad_attr[kk].pull_select.q;
        end
        if (reg2hw.dio_pad_attr[kk].pull_en.qe) begin
          dio_pad_attr_q[kk].pull_en        <= reg2hw.dio_pad_attr[kk].pull_en.q;
        end
        if (reg2hw.dio_pad_attr[kk].virtual_od_en.qe) begin
          dio_pad_attr_q[kk].virt_od_en     <= reg2hw.dio_pad_attr[kk].virtual_od_en.q;
        end
        if (reg2hw.dio_pad_attr[kk].invert.qe) begin
          dio_pad_attr_q[kk].invert         <= reg2hw.dio_pad_attr[kk].invert.q;
        end
      end
      // muxed pads
      for (int kk = 0; kk < NMioPads; kk++) begin
        if (reg2hw.mio_pad_attr[kk].drive_strength.qe) begin
          mio_pad_attr_q[kk].drive_strength <= reg2hw.mio_pad_attr[kk].drive_strength.q;
        end
        if (reg2hw.mio_pad_attr[kk].slew_rate.qe) begin
          mio_pad_attr_q[kk].slew_rate      <= reg2hw.mio_pad_attr[kk].slew_rate.q;
        end
        if (reg2hw.mio_pad_attr[kk].input_disable.qe) begin
          mio_pad_attr_q[kk].input_disable  <= reg2hw.mio_pad_attr[kk].input_disable.q;
        end
        if (reg2hw.mio_pad_attr[kk].od_en.qe) begin
          mio_pad_attr_q[kk].od_en          <= reg2hw.mio_pad_attr[kk].od_en.q;
        end
        if (reg2hw.mio_pad_attr[kk].schmitt_en.qe) begin
          mio_pad_attr_q[kk].schmitt_en     <= reg2hw.mio_pad_attr[kk].schmitt_en.q;
        end
        if (reg2hw.mio_pad_attr[kk].keeper_en.qe) begin
          mio_pad_attr_q[kk].keep_en        <= reg2hw.mio_pad_attr[kk].keeper_en.q;
        end
        if (reg2hw.mio_pad_attr[kk].pull_select.qe) begin
          mio_pad_attr_q[kk].pull_select    <= reg2hw.mio_pad_attr[kk].pull_select.q;
        end
        if (reg2hw.mio_pad_attr[kk].pull_en.qe) begin
          mio_pad_attr_q[kk].pull_en        <= reg2hw.mio_pad_attr[kk].pull_en.q;
        end
        if (reg2hw.mio_pad_attr[kk].virtual_od_en.qe) begin
          mio_pad_attr_q[kk].virt_od_en     <= reg2hw.mio_pad_attr[kk].virtual_od_en.q;
        end
        if (reg2hw.mio_pad_attr[kk].invert.qe) begin
          mio_pad_attr_q[kk].invert         <= reg2hw.mio_pad_attr[kk].invert.q;
        end
      end
    end
  end

  ////////////////////////
  // Connect attributes //
  ////////////////////////

  pad_attr_t [NDioPads-1:0] dio_attr;
  for (genvar k = 0; k < NDioPads; k++) begin : gen_dio_attr
    pad_attr_t warl_mask;

    prim_pad_attr #(
      .PadType(TargetCfg.dio_pad_type[k])
    ) u_prim_pad_attr (
      .attr_warl_o(warl_mask)
    );

    assign dio_attr[k]                             = dio_pad_attr_q[k] & warl_mask;
    assign hw2reg.dio_pad_attr[k].drive_strength.d = dio_attr[k].drive_strength;
    assign hw2reg.dio_pad_attr[k].slew_rate.d      = dio_attr[k].slew_rate;
    assign hw2reg.dio_pad_attr[k].input_disable.d  = dio_attr[k].input_disable;
    assign hw2reg.dio_pad_attr[k].od_en.d          = dio_attr[k].od_en;
    assign hw2reg.dio_pad_attr[k].schmitt_en.d     = dio_attr[k].schmitt_en;
    assign hw2reg.dio_pad_attr[k].keeper_en.d      = dio_attr[k].keep_en;
    assign hw2reg.dio_pad_attr[k].pull_select.d    = dio_attr[k].pull_select;
    assign hw2reg.dio_pad_attr[k].pull_en.d        = dio_attr[k].pull_en;
    assign hw2reg.dio_pad_attr[k].virtual_od_en.d  = dio_attr[k].virt_od_en;
    assign hw2reg.dio_pad_attr[k].invert.d         = dio_attr[k].invert;
  end

  pad_attr_t [NMioPads-1:0] mio_attr;
  for (genvar k = 0; k < NMioPads; k++) begin : gen_mio_attr
    pad_attr_t warl_mask;

    prim_pad_attr #(
      .PadType(TargetCfg.mio_pad_type[k])
    ) u_prim_pad_attr (
      .attr_warl_o(warl_mask)
    );

    assign mio_attr[k]                             = mio_pad_attr_q[k] & warl_mask;
    assign hw2reg.mio_pad_attr[k].drive_strength.d = mio_attr[k].drive_strength;
    assign hw2reg.mio_pad_attr[k].slew_rate.d      = mio_attr[k].slew_rate;
    assign hw2reg.mio_pad_attr[k].input_disable.d  = mio_attr[k].input_disable;
    assign hw2reg.mio_pad_attr[k].od_en.d          = mio_attr[k].od_en;
    assign hw2reg.mio_pad_attr[k].schmitt_en.d     = mio_attr[k].schmitt_en;
    assign hw2reg.mio_pad_attr[k].keeper_en.d      = mio_attr[k].keep_en;
    assign hw2reg.mio_pad_attr[k].pull_select.d    = mio_attr[k].pull_select;
    assign hw2reg.mio_pad_attr[k].pull_en.d        = mio_attr[k].pull_en;
    assign hw2reg.mio_pad_attr[k].virtual_od_en.d  = mio_attr[k].virt_od_en;
    assign hw2reg.mio_pad_attr[k].invert.d         = mio_attr[k].invert;
  end

  // Local versions of the input signals
  logic [NMioPads-1:0] mio_out, mio_oe, mio_in;
  logic [NDioPads-1:0] dio_out, dio_oe, dio_in;

  // Just pass through these signals.
  assign { dio_out_o,  mio_out_o  } = { dio_out,  mio_out  };
  assign { dio_oe_o ,  mio_oe_o   } = { dio_oe,   mio_oe   };
  assign { dio_in,     mio_in     } = { dio_in_i, mio_in_i };
  assign { dio_attr_o, mio_attr_o } = { dio_attr, mio_attr };

  /////////////////////////
  // Retention Registers //
  /////////////////////////

  logic sleep_en_q, sleep_trig;

  logic [NMioPads-1:0] mio_sleep_trig;
  logic [NMioPads-1:0] mio_out_retreg_d, mio_oe_retreg_d;
  logic [NMioPads-1:0] mio_out_retreg_q, mio_oe_retreg_q;

  logic [NDioPads-1:0] dio_sleep_trig;
  logic [NDioPads-1:0] dio_out_retreg_d, dio_oe_retreg_d;
  logic [NDioPads-1:0] dio_out_retreg_q, dio_oe_retreg_q;

  // Sleep entry trigger
  assign sleep_trig = sleep_en_i & ~sleep_en_q;

  always_ff @(posedge clk_i or negedge rst_ni) begin : p_sleep
    if (!rst_ni) begin
      sleep_en_q       <= 1'b0;
      mio_out_retreg_q <= '0;
      mio_oe_retreg_q  <= '0;
      dio_out_retreg_q <= '0;
      dio_oe_retreg_q  <= '0;
    end else begin
      sleep_en_q <= sleep_en_i;

      // MIOs
      for (int k = 0; k < NMioPads; k++) begin
        if (mio_sleep_trig[k]) begin
          mio_out_retreg_q[k] <= mio_out_retreg_d[k];
          mio_oe_retreg_q[k]  <= mio_oe_retreg_d[k];
        end
      end

      // DIOs
      for (int k = 0; k < NDioPads; k++) begin
        if (dio_sleep_trig[k]) begin
          dio_out_retreg_q[k] <= dio_out_retreg_d[k];
          dio_oe_retreg_q[k]  <= dio_oe_retreg_d[k];
        end
      end
    end
  end

  /////////////////////
  // MIO Input Muxes //
  /////////////////////
  // For each peripheral input mux the possible options. Only instantiate a multiplexer for
  // peripheral inputs which are in the domain of the primary partition (the left 2 muxs of the
  // image below). We however stack and loop over all peripherals for convenient indexing but just
  // tie-off irrelevant mio_to_periph_o signals. These signals should be ignored when distributing
  // the muxing results to the IPs. The secondary pinmux partition will handle these. We also rely
  // on synthesis to optimize away the unused mio_in signals. (The trailing x on the INSEL muxs is
  // to prevent the template rendering from removing the line breaks).
  //
  // Primary partition (domain A)           ' Secondary partition (domain B)
  //         +---------+  +---------+       '         +---------+  +---------+
  //         | Peri 00 |  | Peri 01 |  ...  '         | Peri 10 |  | Peri 11 |  ...
  //         +---------+  +---------+       '         +---------+  +---------+
  //              |            |            '              |            |
  //           /-----\      /-----\         '           /-----\      /-----\                     x
  // INSEL -->/-------\    /-------\        ' INSEL -->/-------\    /-------\                    x
  //           | | | |      | | | |         '           | | | |      | | | |
  //           =======================++======================================= ...
  //                                  ||    '
  // All MIO input signals as one     ||    '''''''''''''''''''''''''''''''''''''''''
  // vector (mio_in). Goes to both -> ||             ^-- partition / domain boundary
  // partitions for convenient        ||
  // indexing.                        ||
  //                     +--------------------------+
  //                     | JTAG mux, strap sampling |
  //                     | wakeup logic             |
  //                     +--------------------------+
  //                       ^  ^  ^             ^  ^
  //                       |  |  |     ...     |  |
  //       +---------------+  |  +---+         |  +-----------------+
  //       |            +-----+      |         +-------+            |
  //       |            |            |                 |            |
  //  +---------+  +---------+  +---------+       +---------+  +---------+
  //  | Pad 000 |  | Pad 001 |  | Pad 003 |  ...  | Pad 049 |  | Pad 050 |
  //  +---------+  +---------+  +---------+       +---------+  +---------+

  // Stack input and default signals for convenient indexing below. Possible defaults are
  // constant 0 or 1. Make sure mux is aligned to a power of 2 to avoid Xes.
  logic [AlignedMioInMuxSize-1:0] mio_mux;
  assign mio_mux = AlignedMioInMuxSize'({mio_in, 1'b1, 1'b0});

  // Forward all input signals to the other partition for the other muxing part.
  assign p2s_o.mio_in = mio_in;

  for (genvar k = 0; k < NMioPeriphIn; k++) begin : gen_mio_periph_in
    if (MioPeriphInselPartition[k] == MuxPartPrimary ||
        MioPeriphInselPartition[k] == MuxPartBoth) begin : gen_mio_in_mux
      // This peripheral is handled by this pinmux partition. Apply the pinmux matrix and
      // instantiate the mux. Illegal selections are masked to constant 0.
      logic [AlignedMioInMuxSize-1:0] mio_mux_legal;
      assign mio_mux_legal = mio_mux & AlignedMioInMuxSize'(MioPeriphInselLegal[k]);

      // The actual mux. Index using configured insel.
      assign mio_to_periph_o[k] = mio_mux_legal[reg2hw.mio_periph_insel[k].q];
    end else begin : gen_no_mio_in_mux
      // This peripheral is not managed by this partition. Its signal will not be used in this
      // domain. Tie it off here.
      assign mio_to_periph_o[k] = '0;
    end
  end

  //////////////////////
  // MIO Output Muxes //
  //////////////////////
  // The parameter MioPadMuxedInPrimary decides for each pad which partition does the OUTSEL
  // muxing / where the MIO output muxes reside. Topgen generates this parameter depending on the
  // possible input sources of a pad. Usually, all pads are muxed in the primary partition, such
  // that the muxing is also active during deep sleep. If however all sources are in the same
  // domain as the secondary partition, topgen can move the OUTSEL muxing to the secondary
  // partition. In this case this partition has no muxing for this pad and takes the muxing result
  // of the secondary partition.
  // For convenient indexing, when the muxing is in this partition, all output values from
  // peripherals connected to the secondary partition are forwarded to the primary partition. We
  // rely on synthesis to optimize away unused forwarding signals (unused because muxing option is
  // not legal for any OUTSEL mux in this partition). Isolation values should produce a high-Z
  // (data = 0, oe = 0).
  //
  // Primary partition (domain A)   ' Secondary partition (domain B)
  // +---------+  +---------+       '  +---------+  +---------+  +---------+  +---------+
  // | Peri 00 |  | Peri 01 |  ...  '  | Peri 10 |  | Peri 11 |  | Peri 12 |  | Peri 13 |  ...
  // +---------+  +---------+       '  +---------+  +---------+  +---------+  +---------+
  //      |            |            '       |            |            |            |
  //      |        +---+       ++===========x============x============x============x==========
  //      |        |           ||   '       |            |            |            |  ^-- This is
  //      |        |  +--------||   '       |        +---+            |            |  periph_oe_2nd
  //      +-----+  |  |        ||   '       +-----+  |  +-------------+--+   +-----+  (and data)
  //            |  |  |             '             |  |  |                |   |
  //          \---------/           '           \---------/           \---------/
  // OUTSEL -->\ Pad 1 /   ...      '  OUTSEL -->\ Pad 4 /   OUTSEL -->\ Pad 5 /           ...
  //            \-----/             '             \-----/               \-----/
  //               |                '                |                     |
  //   ============x===========++   '   ++===========x=====================x==================
  //   ^                       ||   '   ||
  //   |                       ||   ''''||''''''''''''''''''''''''''''''''''''''''''''''''''''
  //   Full vector w/ tied-off ||       ||                   ^-- partition / domain boundary
  //   values for pads not     vv       vv
  //   managed by this       \-------------/<-- Per pad select which partition does the muxing.
  //   partition.             \-----------/     This is static (MioPadMuxedInPrimary).
  //                                |
  //                                |  <-- Full vector including all pads
  //                                v
  //                          +-----------+
  //                          | JTAG mux, |<-- Pad attributes from CSRs
  //                          | Retention |
  //                          +-----------+
  //                            |   |   |
  //                +-----------+   |   +------+
  //                |               |          |
  //                v               v          v
  //            +-------+       +-------+  +-------+
  //       ...  | Pad 1 |  ...  | Pad 4 |  | Pad 5 |  ...
  //            +-------+       +-------+  +-------+

  // Stack output data/enable and default signals for convenient indexing below.
  // Possible defaults: 0, 1 or 2 (high-Z). Make sure mux is aligned to a power of 2 to avoid Xes.
  logic [AlignedMioOutMuxSize-1:0] periph_data_1st, periph_oe_1st;
  logic [AlignedMioOutMuxSize-1:0] periph_data_2nd, periph_oe_2nd;

  assign periph_data_1st = AlignedMioOutMuxSize'({periph_to_mio_i,    1'b0, 1'b1, 1'b0});
  assign periph_oe_1st   = AlignedMioOutMuxSize'({periph_to_mio_oe_i, 1'b0, 1'b1, 1'b1});
  assign periph_data_2nd = AlignedMioOutMuxSize'({s2p_i.periph_data,  1'b0, 1'b1, 1'b0});
  assign periph_oe_2nd   = AlignedMioOutMuxSize'({s2p_i.periph_oe,    1'b0, 1'b1, 1'b1});

  for (genvar k = 0; k < NMioPads; k++) begin : gen_mio_out
    logic periph_data_muxed, periph_oe_muxed;

    // Either multiplex pad value from peripherals or take already muxed result from other
    // partition.
    if (MioPadMuxedInPrimary[k]) begin : gen_mio_out_mux
      // Combine periph output values first depending on in which domain the source is.
      logic [AlignedMioOutMuxSize-1:0] periph_data, periph_oe;
      for (genvar ii = 0; ii < AlignedMioOutMuxSize; ii++) begin : gen_merge_mio
        // The constants are the same for both sources, so the selection doesn't matter.
        assign periph_data[ii] = MioPeriphOutFromPrimary[ii] ? periph_data_1st[ii] :
                                                               periph_data_2nd[ii];
        assign periph_oe[ii]   = MioPeriphOutFromPrimary[ii] ? periph_oe_1st[ii]   :
                                                               periph_oe_2nd[ii];
      end

      // Apply the pinmux matrix. Illegal selections are masked implicitly to high-Z (data and
      // enable are 0)
      logic [AlignedMioOutMuxSize-1:0] periph_data_legal, periph_oe_legal;
      assign periph_data_legal = periph_data & AlignedMioOutMuxSize'(MioOutselLegal[k]);
      assign periph_oe_legal   = periph_oe   & AlignedMioOutMuxSize'(MioOutselLegal[k]);

      // Mux from the peripheral sources based on the configured index.
      assign periph_data_muxed = periph_data_legal[reg2hw.mio_outsel[k].q];
      assign periph_oe_muxed   = periph_oe_legal[reg2hw.mio_outsel[k].q];

      logic unused_s2p_pad;
      assign unused_s2p_pad = ^{s2p_i.pad_data[k], s2p_i.pad_oe[k]};
    end else begin : gen_no_mio_out_mux
      // This output is managed by the other partition, so we take directly their already muxed
      // result.
      assign periph_data_muxed = s2p_i.pad_data[k];
      assign periph_oe_muxed   = s2p_i.pad_oe[k];
    end

    // Check individual sleep enable status bits and select source
    assign mio_out[k] = reg2hw.mio_pad_sleep_status[k].q ?
                        mio_out_retreg_q[k]              :
                        periph_data_muxed;

    assign mio_oe[k]  = reg2hw.mio_pad_sleep_status[k].q ?
                        mio_oe_retreg_q[k]               :
                        periph_oe_muxed;

    // latch state when going to sleep
    // 0: drive low
    // 1: drive high
    // 2: high-z
    // 3: previous value
    assign mio_out_retreg_d[k] = (reg2hw.mio_pad_sleep_mode[k].q == 0) ? 1'b0 :
                                 (reg2hw.mio_pad_sleep_mode[k].q == 1) ? 1'b1 :
                                 (reg2hw.mio_pad_sleep_mode[k].q == 2) ? 1'b0 : mio_out[k];

    assign mio_oe_retreg_d[k] = (reg2hw.mio_pad_sleep_mode[k].q == 0) ? 1'b1 :
                                (reg2hw.mio_pad_sleep_mode[k].q == 1) ? 1'b1 :
                                (reg2hw.mio_pad_sleep_mode[k].q == 2) ? 1'b0 : mio_oe[k];

    // Activate sleep behavior only if it has been enabled
    assign mio_sleep_trig[k] = reg2hw.mio_pad_sleep_en[k].q & sleep_trig;
    assign hw2reg.mio_pad_sleep_status[k].d = 1'b1;
    assign hw2reg.mio_pad_sleep_status[k].de = mio_sleep_trig[k];
  end

  /////////////////////
  // DIO connections //
  /////////////////////

  // Inputs are just fed through. Only the inputs of the DIOs handled by the secondary partition are
  // forwarded there.
  assign dio_to_periph_o = dio_in;
  assign p2s_o.dio_to_periph = dio_in & ~DioPadSourceInPrimary;

  for (genvar k = 0; k < NDioPads; k++) begin : gen_dio_out
    // Select source domain for output direction
    logic periph_to_dio;
    logic periph_to_dio_oe;

    if (DioPadSourceInPrimary[k]) begin : gen_dio_out_primary
      assign periph_to_dio    = periph_to_dio_i[k];
      assign periph_to_dio_oe = periph_to_dio_oe_i[k];

      logic unused_s2p_dio;
      assign unused_s2p_dio = ^{s2p_i.periph_to_dio[k], s2p_i.periph_to_dio_oe[k]};
    end else begin : gen_dio_out_secondary
      assign periph_to_dio    = s2p_i.periph_to_dio[k];
      assign periph_to_dio_oe = s2p_i.periph_to_dio_oe[k];

      logic unused_periph_to_dio;
      assign unused_periph_to_dio = ^{periph_to_dio_i[k], periph_to_dio_oe_i[k]};
    end

    // Check individual sleep enable status bits
    assign dio_out[k] = reg2hw.dio_pad_sleep_status[k].q ?
                        dio_out_retreg_q[k]              :
                        periph_to_dio;

    assign dio_oe[k]  = reg2hw.dio_pad_sleep_status[k].q ?
                        dio_oe_retreg_q[k]               :
                        periph_to_dio_oe;

    // latch state when going to sleep
    // 0: drive low
    // 1: drive high
    // 2: high-z
    // 3: previous value
    assign dio_out_retreg_d[k] = (reg2hw.dio_pad_sleep_mode[k].q == 0) ? 1'b0 :
                                 (reg2hw.dio_pad_sleep_mode[k].q == 1) ? 1'b1 :
                                 (reg2hw.dio_pad_sleep_mode[k].q == 2) ? 1'b0 : dio_out[k];

    assign dio_oe_retreg_d[k] = (reg2hw.dio_pad_sleep_mode[k].q == 0) ? 1'b1 :
                                (reg2hw.dio_pad_sleep_mode[k].q == 1) ? 1'b1 :
                                (reg2hw.dio_pad_sleep_mode[k].q == 2) ? 1'b0 : dio_oe[k];

    // Activate sleep behavior only if it has been enabled
    assign dio_sleep_trig[k] = reg2hw.dio_pad_sleep_en[k].q & sleep_trig;
    assign hw2reg.dio_pad_sleep_status[k].d = 1'b1;
    assign hw2reg.dio_pad_sleep_status[k].de = dio_sleep_trig[k];
  end

  //////////////////////
  // Wakeup detectors //
  //////////////////////

  // Wakeup detectors should not be connected to the scan clock, so filter
  // those inputs.
  logic [NDioPads-1:0] dio_wkup_no_scan;
  for (genvar k = 0; k < NDioPads; k++) begin : gen_dio_wkup_filter
    if (TargetCfg.dio_scan_role[k] == ScanClock) begin : gen_dio_scan
      always_comb begin
        dio_wkup_no_scan[k] = dio_in_i[k];
        if (prim_mubi_pkg::mubi4_test_true_strict(scanmode_i)) begin
          dio_wkup_no_scan[k] = 1'b0;
        end
      end
    end else begin : gen_no_dio_scan
      assign dio_wkup_no_scan[k] = dio_in_i[k];
    end
  end

  logic [NMioPads-1:0] mio_wkup_no_scan;
  for (genvar k = 0; k < NMioPads; k++) begin : gen_mio_wkup_filter
    if (TargetCfg.mio_scan_role[k] == ScanClock) begin : gen_mio_scan
      always_comb begin
        mio_wkup_no_scan[k] = mio_in_i[k];
        if (prim_mubi_pkg::mubi4_test_true_strict(scanmode_i)) begin
          mio_wkup_no_scan[k] = 1'b0;
        end
      end
    end else begin : gen_no_mio_scan
      assign mio_wkup_no_scan[k] = mio_in_i[k];
    end
  end

  // Wakeup detector taps are not affected by JTAG/strap selection mux. I.e., we always sample the
  // unmuxed inputs that come directly from the pads. The pad select of a wakeup detector indexes
  // either the MIO or the DIO pads, so both muxes are aligned to the larger of the two.
  // Pads that are not a legal wakeup source are masked to constant 0.
  localparam int AlignedWkupMuxSize = (NMioPads + 2 > NDioPads) ? 2**$clog2(NMioPads + 2) :
                                                                  2**$clog2(NDioPads);
  logic [AlignedWkupMuxSize-1:0] dio_wkup_mux;
  logic [AlignedWkupMuxSize-1:0] mio_wkup_mux;
  assign dio_wkup_mux = AlignedWkupMuxSize'(dio_wkup_no_scan & DioWkupPadselLegal);
  // The two constants that are concatenated here make sure tha the selection
  // indices used to index this array are the same as the ones used to index
  // the mio_mux array above, where positions 0 and 1 select constant 0 and
  // 1, respectively.
  assign mio_wkup_mux = AlignedWkupMuxSize'({mio_wkup_no_scan, 1'b1, 1'b0} & MioWkupPadselLegal);

  logic [NWkupDetect-1:0] aon_wkup_req;
  for (genvar k = 0; k < NWkupDetect; k++) begin : gen_wkup_detect
    logic pin_value;
    assign pin_value = (reg2hw.wkup_detector[k].miodio.q)           ?
                       dio_wkup_mux[reg2hw.wkup_detector_padsel[k]] :
                       mio_wkup_mux[reg2hw.wkup_detector_padsel[k]];

    // This module runs on the AON clock entirely
    pinmux_wkup u_pinmux_wkup (
      .clk_i              (clk_aon_i                                     ),
      .rst_ni             (rst_aon_ni                                    ),
      // config signals have already been synced to the AON domain inside the CSR node.
      .wkup_en_i          ( reg2hw.wkup_detector_en[k].q                 ),
      .filter_en_i        ( reg2hw.wkup_detector[k].filter.q             ),
      .wkup_mode_i        ( wkup_mode_e'(reg2hw.wkup_detector[k].mode.q) ),
      .wkup_cnt_th_i      ( reg2hw.wkup_detector_cnt_th[k].q             ),
      .pin_value_i        ( pin_value                                    ),
      // wakeup request pulse on clk_aon, will be synced back to the bus domain insie the CSR node.
      .aon_wkup_pulse_o   ( hw2reg.wkup_cause[k].de                      )
    );

    assign hw2reg.wkup_cause[k].d = 1'b1;

    // This is the latched wakeup request, hence this request signal is level encoded.
    assign aon_wkup_req[k] = reg2hw.wkup_cause[k].q;
  end

  // OR' together all wakeup requests
  assign pin_wkup_req_o = |aon_wkup_req;

  ////////////////
  // Assertions //
  ////////////////

  `ASSERT_KNOWN(TlDValidKnownO_A, tl_o.d_valid)
  `ASSERT_KNOWN(TlAReadyKnownO_A, tl_o.a_ready)
  `ASSERT_KNOWN(AlertsKnown_A, alert_tx_o)
  `ASSERT_KNOWN(MioOeKnownO_A, mio_oe_o)
  `ASSERT_KNOWN(DioOeKnownO_A, dio_oe_o)

  `ASSERT_KNOWN(MioKnownO_A, mio_attr_o)
  `ASSERT_KNOWN(DioKnownO_A, dio_attr_o)

  // p2s_o:
  // - The mio_in and dio_to_periph are the raw pad signals, which can be X depending on how the pad
  //   is forced so we don't require known values.
  // - Not all fields of reg2hw are always known (the q of hwext registers is the TL write data and
  //   only valid with qe), so we check only the fields the secondary partition uses.
  `ASSERT_KNOWN(P2sMioPeriphInselKnownO_A, p2s_o.reg2hw.mio_periph_insel)
  `ASSERT_KNOWN(P2sMioOutselKnownO_A, p2s_o.reg2hw.mio_outsel)

  // running on slow AON clock
  `ASSERT_KNOWN(AonWkupReqKnownO_A, pin_wkup_req_o, clk_aon_i, !rst_aon_ni)

  // The wakeup signal is not latched in the pwrmgr so must be held until acked by software
  `ASSUME(PinmuxWkupStable_A, pin_wkup_req_o |=> pin_wkup_req_o ||
      $fell(|reg2hw.wkup_cause) && !sleep_en_i, clk_aon_i, !rst_aon_ni)

  // Some inputs at the chip-level may be forced to X in chip-level simulations.
  // Therefore, we do not instantiate these assertions.
  // `ASSERT_KNOWN(MioToPeriphKnownO_A, mio_to_periph_o)
  // `ASSERT_KNOWN(DioToPeriphKnownO_A, dio_to_periph_o)

  // The assertions below are not instantiated for a similar reason as the assertions above.
  // I.e., some IPs have pass-through paths, which may lead to X'es propagating
  // from input to output.
  // for (genvar k = 0; k < NMioPads; k++) begin : gen_mio_known_if
  //   `ASSERT_KNOWN_IF(MioOutKnownO_A, mio_out_o[k], mio_oe_o[k])
  // end
  // for (genvar k = 0; k < NDioPads; k++) begin : gen_dio_known_if
  //   `ASSERT_KNOWN_IF(DioOutKnownO_A, dio_out_o[k], dio_oe_o[k])
  // end

  // Check that an integrity error in the register block will cause the alert sender to be told to
  // send an alert. This is equivalent to ASSERT_ERROR_TRIGGER_ALERT_IN (but doesn't set
  // unused_assert_connected, because that signal doesn't exist).
  `ASSERT(FpvSecCmBusIntegrity_A, $rose(u_reg.intg_err) |-> ##[0:1] alerts[0])

  // Alert assertions for reg_we onehot check
  `ASSERT_PRIM_REG_WE_ONEHOT_ERROR_TRIGGER_ALERT(RegWeOnehotCheck_A, u_reg, alert_tx_o[0])

endmodule
