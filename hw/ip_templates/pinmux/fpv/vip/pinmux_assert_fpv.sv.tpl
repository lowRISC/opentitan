// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
//
// Assertions for pinmux.
// Intended to be used with a formal tool.

`include "prim_assert.sv"

module pinmux_assert_fpv
  import pinmux_pkg::*;
  import pinmux_reg_pkg::*;
  import prim_pad_wrapper_pkg::*;
#(
  parameter target_cfg_t TargetCfg = DefaultTargetCfg,
  parameter logic [NumAlerts-1:0] AlertAsyncOn = {NumAlerts{1'b1}},
  parameter bit SecVolatileRawUnlockEn = 0
) (
  input  clk_i,
  input  rst_ni,
  input  rst_sys_ni,
  input prim_mubi_pkg::mubi4_t scanmode_i,
  input  clk_aon_i,
  input  rst_aon_ni,
  input logic pin_wkup_req_o,
% if enable_usb_wakeup:
  input logic usb_wkup_req_o,
% endif
  input  sleep_en_i,
% if enable_strap_sampling:
  input  strap_en_i,
  input  strap_en_override_i,
  input lc_ctrl_pkg::lc_tx_t lc_dft_en_i,
  input lc_ctrl_pkg::lc_tx_t lc_hw_debug_en_i,
  input lc_ctrl_pkg::lc_tx_t lc_check_byp_en_i,
  input lc_ctrl_pkg::lc_tx_t lc_escalate_en_i,
% if enable_rram_tap:
  input lc_ctrl_pkg::lc_tx_t lc_nvm_debug_en_i,
% endif
  input lc_ctrl_pkg::lc_tx_t pinmux_hw_debug_en_o,
  input dft_strap_test_req_t dft_strap_test_o,
  input  dft_hold_tap_sel_i,
  input jtag_pkg::jtag_req_t lc_jtag_o,
  input jtag_pkg::jtag_rsp_t lc_jtag_i,
  input jtag_pkg::jtag_req_t rv_jtag_o,
  input jtag_pkg::jtag_rsp_t rv_jtag_i,
  input jtag_pkg::jtag_req_t dft_jtag_o,
  input jtag_pkg::jtag_rsp_t dft_jtag_i,
% if enable_rram_tap:
  input jtag_pkg::jtag_req_t rram_jtag_o,
  input jtag_pkg::jtag_rsp_t rram_jtag_i,
% endif
% endif
% if enable_usb_wakeup:
  input usbdev_dppullup_en_i,
  input usbdev_dnpullup_en_i,
  input usb_dppullup_en_o,
  input usb_dnpullup_en_o,
  input usbdev_suspend_req_i,
  input usbdev_wake_ack_i,
  input usbdev_bus_not_idle_o,
  input usbdev_bus_reset_o,
  input usbdev_sense_lost_o,
  input usbdev_wake_detect_active_o,
% endif
  input tlul_pkg::tl_h2d_t tl_i,
  input tlul_pkg::tl_d2h_t tl_o,
  input prim_alert_pkg::alert_rx_t[NumAlerts-1:0] alert_rx_i,
  input prim_alert_pkg::alert_tx_t[NumAlerts-1:0] alert_tx_o,
  input [NMioPeriphOut-1:0] periph_to_mio_i,
  input [NMioPeriphOut-1:0] periph_to_mio_oe_i,
  input logic[NMioPeriphIn-1:0] mio_to_periph_o,
  input [NDioPads-1:0] periph_to_dio_i,
  input [NDioPads-1:0] periph_to_dio_oe_i,
  input logic[NDioPads-1:0] dio_to_periph_o,
  input prim_pad_wrapper_pkg::pad_attr_t[NMioPads-1:0] mio_attr_o,
  input logic[NMioPads-1:0] mio_out_o,
  input logic[NMioPads-1:0] mio_oe_o,
  input [NMioPads-1:0] mio_in_i,
  input prim_pad_wrapper_pkg::pad_attr_t[NDioPads-1:0] dio_attr_o,
  input logic[NDioPads-1:0] dio_out_o,
  input logic[NDioPads-1:0] dio_oe_o,
  input [NDioPads-1:0] dio_in_i
);

  ///////////////////////////////
  // Declarations & Parameters //
  ///////////////////////////////

  /////////////////
  // Assumptions //
  /////////////////

  // Symbolic inputs for FPV
  logic [$clog2(pinmux_reg_pkg::NMioPeriphIn)-1:0] periph_sel_i;
  logic [$clog2(pinmux_reg_pkg::NMioPads)-1:0] mio_sel_i;
  logic [$clog2(pinmux_reg_pkg::NDioPads)-1:0] dio_sel_i;
  logic [$clog2(pinmux_reg_pkg::NWkupDetect)-1:0] wkup_sel_i;

  `ASSUME(PeriphSelRange_M, periph_sel_i < pinmux_reg_pkg::NMioPeriphIn)
  `ASSUME(PeriphSelStable_M, ${"##"}1 $stable(periph_sel_i))

  `ASSUME(MioSelRange_M, mio_sel_i < pinmux_reg_pkg::NMioPads && !(mio_sel_i inside
          {TargetCfg.tck_idx, TargetCfg.tms_idx, TargetCfg.trst_idx, TargetCfg.tdi_idx,
           TargetCfg.tdo_idx}))
  `ASSUME(MioSelStable_M, ${"##"}1 $stable(mio_sel_i))

  `ASSUME(DioSelRange_M, dio_sel_i < pinmux_reg_pkg::NDioPads)
  `ASSUME(DioSelStable_M, ${"##"}1 $stable(dio_sel_i))

  `ASSUME(WkupSelRange_M, wkup_sel_i < pinmux_reg_pkg::NWkupDetect)
  `ASSUME(WkupSelStable_M, ${"##"}1 $stable(wkup_sel_i))
% if enable_boundary_scan_bypass:

  // The boundary scan bypass is not verified here, keep it disabled.
  `ASSUME(BsBypassOff_M, pinmux_part_primary.s2p_i.bs_bypass_en == '0)
% endif

  // ------ Input mux assertions ------
  pinmux_reg_pkg::pinmux_reg2hw_mio_periph_insel_mreg_t periph_insel;
  assign periph_insel = pinmux_part_primary.reg2hw.mio_periph_insel[periph_sel_i];

  // Out of range selections are illegal as well.
  logic [2**$bits(periph_insel.q)-1:0] periph_insel_legal_vec;
  assign periph_insel_legal_vec = $bits(periph_insel_legal_vec)'(
                                    MioPeriphInselLegal[periph_sel_i]);
  logic periph_insel_legal;
  assign periph_insel_legal = periph_insel_legal_vec[periph_insel.q];

  `ASSERT(InSel0_A, periph_insel.q == 0 |-> mio_to_periph_o[periph_sel_i] == 1'b0)
  `ASSERT(InSel1_A, periph_insel.q == 1 |-> mio_to_periph_o[periph_sel_i] == 1'b1)
  `ASSERT(InSelN_A, periph_insel.q > 1 && periph_insel_legal &&
          !((periph_insel.q - 2) inside {TargetCfg.tck_idx, TargetCfg.tms_idx, TargetCfg.trst_idx,
                                         TargetCfg.tdi_idx, TargetCfg.tdo_idx}) |->
          mio_to_periph_o[periph_sel_i] == mio_in_i[periph_insel.q - 2])
  `ASSERT(InSelIllegal_A, !periph_insel_legal |-> mio_to_periph_o[periph_sel_i] == 0)

  `ASSERT(MioToPeriph0Backward_A, mio_to_periph_o[periph_sel_i] == 0 |->
          (periph_insel.q == 0) ||
          ((periph_insel.q > 1 && periph_insel_legal &&
           (pinmux_part_primary.u_pinmux_strap_sampling.jtag_en ||
            mio_in_i[periph_insel.q - 2] == 0)) ||
           !periph_insel_legal))

  `ASSERT(MioToPeriph1Backward_A, mio_to_periph_o[periph_sel_i] == 1 |->
          (periph_insel.q == 1) ||
          (periph_insel.q > 1 && periph_insel_legal &&
          (mio_in_i[periph_insel.q - 2] == 1 ||
           pinmux_part_primary.u_pinmux_strap_sampling.jtag_en)))

  `ASSERT(DioInSelN_A, dio_to_periph_o == dio_in_i)

  // ------ Output mux assertions ------
  pinmux_reg_pkg::pinmux_reg2hw_mio_outsel_mreg_t mio_outsel;
  assign mio_outsel = pinmux_part_primary.reg2hw.mio_outsel[mio_sel_i];

  // Out of range selections are illegal as well.
  logic [2**$bits(mio_outsel.q)-1:0] mio_outsel_legal_vec;
  assign mio_outsel_legal_vec = $bits(mio_outsel_legal_vec)'(MioOutselLegal[mio_sel_i]);
  logic mio_outsel_legal;
  assign mio_outsel_legal = mio_outsel_legal_vec[mio_outsel.q];

  pinmux_reg_pkg::pinmux_reg2hw_mio_pad_sleep_status_mreg_t mio_pad_sleep_status;
  assign mio_pad_sleep_status = pinmux_part_primary.reg2hw.mio_pad_sleep_status[mio_sel_i];


  `ASSERT(OutSel0_A, mio_outsel.q == 0 && !mio_pad_sleep_status.q |-> mio_out_o[mio_sel_i] == 1'b0)
  `ASSERT(OutSel1_A, mio_outsel.q == 1 && !mio_pad_sleep_status.q |-> mio_out_o[mio_sel_i] == 1'b1)
  `ASSERT(OutSel2_A, mio_outsel.q == 2 && !mio_pad_sleep_status.q |-> mio_out_o[mio_sel_i] == 1'b0)
  `ASSERT(OutSelN_A, mio_outsel.q > 2 && mio_outsel_legal &&
          !mio_pad_sleep_status.q |-> mio_out_o[mio_sel_i] == periph_to_mio_i[mio_outsel.q - 3])
  `ASSERT(OutSelIllegal_A, !mio_outsel_legal && !mio_pad_sleep_status.q |->
          mio_out_o[mio_sel_i] == 0)

  `ASSERT(MioOut0Backward_A, mio_out_o[mio_sel_i] == 0 |->
          mio_pad_sleep_status.q ||
          mio_outsel.q inside {0, 2} ||
          !mio_outsel_legal ||
          (mio_outsel.q > 2 && mio_outsel_legal &&
           periph_to_mio_i[mio_outsel.q - 3] == 0))

  `ASSERT(MioOut1Backward_A, mio_out_o[mio_sel_i] == 1 |->
          mio_pad_sleep_status.q ||
          mio_outsel.q == 1 ||
          (mio_outsel.q > 2 && mio_outsel_legal &&
           periph_to_mio_i[mio_outsel.q - 3] == 1))

  `ASSERT(OutSelOe0_A, mio_outsel.q == 0 && !mio_pad_sleep_status.q |->
          mio_oe_o[mio_sel_i] == 1'b1)
  `ASSERT(OutSelOe1_A, mio_outsel.q == 1 && !mio_pad_sleep_status.q |->
          mio_oe_o[mio_sel_i] == 1'b1)
  `ASSERT(OutSelOe2_A, mio_outsel.q == 2 && !mio_pad_sleep_status.q |->
          mio_oe_o[mio_sel_i] == 1'b0)
  `ASSERT(OutSelOeN_A, mio_outsel.q > 2 && mio_outsel_legal &&
          !mio_pad_sleep_status.q |-> mio_oe_o[mio_sel_i] == periph_to_mio_oe_i[mio_outsel.q - 3])
  `ASSERT(OutSelOeIllegal_A, !mio_outsel_legal && !mio_pad_sleep_status.q |->
          mio_oe_o[mio_sel_i] == 0)

  `ASSERT(MioOe0Backward_A, mio_oe_o[mio_sel_i] == 0 |->
          mio_pad_sleep_status.q ||
          mio_outsel.q == 2 ||
          !mio_outsel_legal ||
          (mio_outsel.q > 2 && mio_outsel_legal &&
           periph_to_mio_oe_i[mio_outsel.q - 3] == 0))

  `ASSERT(MioOe1Backward_A, mio_oe_o[mio_sel_i] == 1 |->
          mio_pad_sleep_status.q ||
          mio_outsel.q inside {0, 1} ||
          (mio_outsel.q > 2 && mio_outsel_legal &&
           periph_to_mio_oe_i[mio_outsel.q - 3] == 1))

  // ------ Mio sleep behavior assertions ------
  pinmux_reg_pkg::pinmux_reg2hw_mio_pad_sleep_en_mreg_t mio_pad_sleep_en;
  assign mio_pad_sleep_en = pinmux_part_primary.reg2hw.mio_pad_sleep_en[mio_sel_i];
  pinmux_reg_pkg::pinmux_reg2hw_mio_pad_sleep_mode_mreg_t mio_pad_sleep_mode;
  assign mio_pad_sleep_mode = pinmux_part_primary.reg2hw.mio_pad_sleep_mode[mio_sel_i];

  `ASSERT(MioSleepMode0_A, ${"##"}1 mio_pad_sleep_mode.q == 0 && mio_pad_sleep_en.q == 1 &&
          $rose(sleep_en_i)
          // Ensure SW does not write to sleep status register to clear sleep status.
          ${"##"}1 mio_pad_sleep_status.q |->
          mio_out_o[mio_sel_i] == 1'b0)
  `ASSERT(MioSleepMode1_A, ${"##"}1 mio_pad_sleep_mode.q == 1 && mio_pad_sleep_en.q == 1 &&
          $rose(sleep_en_i)
          // Ensure SW does not write to sleep status register to clear sleep status.
          ${"##"}1 mio_pad_sleep_status.q |->
          mio_out_o[mio_sel_i] == 1'b1)
  `ASSERT(MioSleepMode2_A, ${"##"}1 mio_pad_sleep_mode.q == 2 && mio_pad_sleep_en.q == 1 &&
          $rose(sleep_en_i)
          // Ensure SW does not write to sleep status register to clear sleep status.
          ${"##"}1 mio_pad_sleep_status.q |->
          mio_out_o[mio_sel_i] == 1'b0)
  `ASSERT(MioSleepMode3_A, ${"##"}1 mio_pad_sleep_mode.q == 3 && mio_pad_sleep_en.q == 1 &&
          $rose(sleep_en_i)
          // Ensure SW does not write to sleep status register to clear sleep status.
          ${"##"}1 mio_pad_sleep_status.q |->
          $stable(mio_out_o[mio_sel_i]))
  `ASSERT(MioSleepStable_A, ${"##"}1 !$rose(sleep_en_i)
          // Ensure SW does not write to sleep status register to clear sleep status.
          ${"##"}1 mio_pad_sleep_status.q |->
          $stable(mio_out_o[mio_sel_i]))

  `ASSERT(MioOeSleepMode0_A, ${"##"}1 mio_pad_sleep_mode.q == 0 && mio_pad_sleep_en.q == 1 &&
          $rose(sleep_en_i)
          // Ensure SW does not write to sleep status register to clear sleep status.
          ${"##"}1 mio_pad_sleep_status.q && sleep_en_i|->
          mio_oe_o[mio_sel_i] == 1'b1)
  `ASSERT(MioOeSleepMode1_A, ${"##"}1 mio_pad_sleep_mode.q == 1 && mio_pad_sleep_en.q == 1 &&
          $rose(sleep_en_i)
          // Ensure SW does not write to sleep status register to clear sleep status.
          ${"##"}1 mio_pad_sleep_status.q |->
          mio_oe_o[mio_sel_i] == 1'b1)
  `ASSERT(MioOeSleepMode2_A, ${"##"}1 mio_pad_sleep_mode.q == 2 && mio_pad_sleep_en.q == 1 &&
          $rose(sleep_en_i)
          // Ensure SW does not write to sleep status register to clear sleep status.
          ${"##"}1 mio_pad_sleep_status.q |->
          mio_oe_o[mio_sel_i] == 1'b0)
  `ASSERT(MioOeSleepMode3_A, ${"##"}1 mio_pad_sleep_mode.q == 3 && mio_pad_sleep_en.q == 1 &&
          $rose(sleep_en_i)
          // Ensure SW does not write to sleep status register to clear sleep status.
          ${"##"}1 mio_pad_sleep_status.q |->
          $stable(mio_oe_o[mio_sel_i]))
  `ASSERT(MioOeSleepStable_A, ${"##"}1 !$rose(sleep_en_i)
          // Ensure SW does not write to sleep status register to clear sleep status.
          ${"##"}1 mio_pad_sleep_status.q |->
          $stable(mio_oe_o[mio_sel_i]))

  // ------Mio sleep enabled backward assertions ------
  `ASSERT(MioSleep0Backward_A, mio_out_o[mio_sel_i] == 0 |->
          mio_pad_sleep_status.q == 0 ||
          // Sleep mode set to 0 and 2.
          $past(mio_pad_sleep_mode.q) inside {0, 2} ||
          // Previous value is 0 and sleep mode is set to 3.
          ($past(mio_out_o[mio_sel_i]) == 0) &&
           ($past(mio_pad_sleep_mode.q) == 3 ||
            // Previous value is 0 and sleep mode selection is disabled either by sleep_en_i input
            // or sleep_en CSR.
            ($past(!$rose(sleep_en_i) || !mio_pad_sleep_en.q) && mio_pad_sleep_status.q)))

  `ASSERT(MioSleep1Backward_A, mio_out_o[mio_sel_i] == 1 |->
          mio_pad_sleep_status.q == 0 ||
          // Sleep mode set to 1.
          $past(mio_pad_sleep_mode.q) == 1 ||
          // Previous value is 1 and sleep mode is set to 3.
          ($past(mio_out_o[mio_sel_i]) == 1) &&
           ($past(mio_pad_sleep_mode.q) == 3 ||
            // Previous value is 1 and sleep mode selection is disabled either by sleep_en_i input
            // or sleep_en CSR.
            ($past(!$rose(sleep_en_i) || !mio_pad_sleep_en.q) && mio_pad_sleep_status.q)))

  `ASSERT(MioOeSleep0Backward_A, mio_oe_o[mio_sel_i] == 0 |->
          mio_pad_sleep_status.q == 0 ||
          // Sleep mode set to 2.
          $past(mio_pad_sleep_mode.q) == 2 ||
          // Previous value is 0 and sleep mode is set to 3.
          ($past(mio_oe_o[mio_sel_i]) == 0) &&
           ($past(mio_pad_sleep_mode.q) == 3 ||
            // Previous value is 0 and sleep mode selection is disabled either by sleep_en_i input
            // or sleep_en CSR.
            ($past(!$rose(sleep_en_i) || !mio_pad_sleep_en.q) && mio_pad_sleep_status.q)))

  `ASSERT(MioOeSleep1Backward_A, mio_oe_o[mio_sel_i] == 1 |->
          mio_pad_sleep_status.q == 0 ||
          // Sleep mode set to 0 or 1.
          $past(mio_pad_sleep_mode.q) inside {0, 1} ||
          // Previous value is 1 and sleep mode is set to 3.
          ($past(mio_oe_o[mio_sel_i]) == 1) &&
           ($past(mio_pad_sleep_mode.q) == 3 ||
            // Previous value is 1 and sleep mode selection is disabled either by sleep_en_i input
            // or sleep_en CSR.
            ($past(!$rose(sleep_en_i) || !mio_pad_sleep_en.q) && mio_pad_sleep_status.q)))

  // ------ Mio_attr_o ------
  pad_attr_t mio_pad_attr;
  assign mio_pad_attr = pinmux_part_primary.mio_pad_attr_q[mio_sel_i];

  pad_attr_t mio_pad_attr_mask;
  pad_type_e bid_pad_types[5];
  assign bid_pad_types = {BidirStd, BidirStr, BidirTol, DualBidirTol, BidirOd};
  assign mio_pad_attr_mask.invert = TargetCfg.mio_pad_type[mio_sel_i] != AnalogIn0;
  assign mio_pad_attr_mask.virt_od_en = TargetCfg.mio_pad_type[mio_sel_i] inside {bid_pad_types};
  assign mio_pad_attr_mask.pull_en = TargetCfg.mio_pad_type[mio_sel_i] != AnalogIn0;
  assign mio_pad_attr_mask.pull_select = TargetCfg.mio_pad_type[mio_sel_i] != AnalogIn0;
  assign mio_pad_attr_mask.drive_strength[0] =
      TargetCfg.mio_pad_type[mio_sel_i] inside {bid_pad_types};
  assign mio_pad_attr_mask.keep_en = 0;
  assign mio_pad_attr_mask.schmitt_en = 0;
  assign mio_pad_attr_mask.od_en = 0;
  assign mio_pad_attr_mask.input_disable = 1'b1;
  assign mio_pad_attr_mask.slew_rate = '0;
  assign mio_pad_attr_mask.drive_strength[3:1] = '0;

  `ASSERT(MioAttrO_A, mio_attr_o[mio_sel_i] == (mio_pad_attr & mio_pad_attr_mask))

  // When JTAG is enabled, the mio pad addributes should mostly be tied to zero. The only exception
  // is for the tck and trst signals, which should be configured to enable Schmitt triggering.
  `ASSERT(MioJtagAttrO_A,
          pinmux_part_primary.u_pinmux_strap_sampling.jtag_en |->
          mio_attr_o[TargetCfg.tck_idx]  == '{schmitt_en: 1'b1, default: '0} &&
          mio_attr_o[TargetCfg.tms_idx]  == '0 &&
          mio_attr_o[TargetCfg.trst_idx] == '{schmitt_en: 1'b1, default: '0} &&
          mio_attr_o[TargetCfg.tdi_idx]  == '0 &&
          mio_attr_o[TargetCfg.tdo_idx]  == '0)

  // ------ Dio_attr_o ------
  pinmux_reg_pkg::pinmux_reg2hw_dio_pad_attr_mreg_t dio_pad_attr;
  assign dio_pad_attr = pinmux_part_primary.dio_pad_attr_q[dio_sel_i];

  pad_attr_t dio_pad_attr_mask;
  assign dio_pad_attr_mask.invert = TargetCfg.dio_pad_type[dio_sel_i] != AnalogIn0;
  assign dio_pad_attr_mask.virt_od_en = TargetCfg.dio_pad_type[dio_sel_i] inside {bid_pad_types};
  assign dio_pad_attr_mask.pull_en = TargetCfg.dio_pad_type[dio_sel_i] != AnalogIn0;
  assign dio_pad_attr_mask.pull_select = TargetCfg.dio_pad_type[dio_sel_i] != AnalogIn0;
  assign dio_pad_attr_mask.drive_strength[0] =
      TargetCfg.dio_pad_type[dio_sel_i] inside {bid_pad_types};
  assign dio_pad_attr_mask.keep_en     = 0;
  assign dio_pad_attr_mask.schmitt_en = 0;
  assign dio_pad_attr_mask.od_en = 0;
  assign dio_pad_attr_mask.input_disable = 1;
  assign dio_pad_attr_mask.slew_rate = '0;
  assign dio_pad_attr_mask.drive_strength[3:1] = '0;

  `ASSERT(DioAttrO_A, dio_attr_o[dio_sel_i] == (dio_pad_attr & dio_pad_attr_mask))

  // ------ Output dedicated output assertions ------
  pinmux_reg_pkg::pinmux_reg2hw_dio_pad_sleep_status_mreg_t dio_pad_sleep_status;
  assign dio_pad_sleep_status = pinmux_part_primary.reg2hw.dio_pad_sleep_status[dio_sel_i];

  `ASSERT(DOutSelN_A, !dio_pad_sleep_status.q |->
          dio_out_o[dio_sel_i] == periph_to_dio_i[dio_sel_i])

  `ASSERT(DOutSelOeN_A, !dio_pad_sleep_status.q |->
          dio_oe_o[dio_sel_i] == periph_to_dio_oe_i[dio_sel_i])

  // ------ Dio sleep behavior assertions ------
  pinmux_reg_pkg::pinmux_reg2hw_dio_pad_sleep_en_mreg_t dio_pad_sleep_en;
  assign dio_pad_sleep_en = pinmux_part_primary.reg2hw.dio_pad_sleep_en[dio_sel_i];
  pinmux_reg_pkg::pinmux_reg2hw_dio_pad_sleep_mode_mreg_t dio_pad_sleep_mode;
  assign dio_pad_sleep_mode = pinmux_part_primary.reg2hw.dio_pad_sleep_mode[dio_sel_i];

  `ASSERT(DioSleepMode0_A, ${"##"}1 dio_pad_sleep_mode.q == 0 && dio_pad_sleep_en.q == 1 &&
          $rose(sleep_en_i)
          // Ensure SW does not write to sleep status register to clear sleep status.
          ${"##"}1 dio_pad_sleep_status.q |->
          dio_out_o[dio_sel_i] == 1'b0)
  `ASSERT(DioSleepMode1_A, ${"##"}1 dio_pad_sleep_mode.q == 1 && dio_pad_sleep_en.q == 1 &&
          $rose(sleep_en_i)
          // Ensure SW does not write to sleep status register to clear sleep status.
          ${"##"}1 dio_pad_sleep_status.q |->
          dio_out_o[dio_sel_i] == 1'b1)
  `ASSERT(DioSleepMode2_A, ${"##"}1 dio_pad_sleep_mode.q == 2 && dio_pad_sleep_en.q == 1 &&
          $rose(sleep_en_i)
          // Ensure SW does not write to sleep status register to clear sleep status.
          ${"##"}1 dio_pad_sleep_status.q |->
          dio_out_o[dio_sel_i] == 1'b0)
  `ASSERT(DioSleepMode3_A, ${"##"}1 dio_pad_sleep_mode.q == 3 && dio_pad_sleep_en.q == 1 &&
          $rose(sleep_en_i)
          // Ensure SW does not write to sleep status register to clear sleep status.
          ${"##"}1 dio_pad_sleep_status.q |->
          $stable(dio_out_o[dio_sel_i]))
  `ASSERT(DioSleepStable_A, ${"##"}1 !$rose(sleep_en_i)
          // Ensure SW does not write to sleep status register to clear sleep status.
          ${"##"}1 dio_pad_sleep_status.q |->
          $stable(dio_out_o[dio_sel_i]))

  `ASSERT(DioOeSleepMode0_A, ${"##"}1 dio_pad_sleep_mode.q == 0 && dio_pad_sleep_en.q == 1 &&
          $rose(sleep_en_i)
          // Ensure SW does not write to sleep status register to clear sleep status.
          ${"##"}1 dio_pad_sleep_status.q |->
          dio_oe_o[dio_sel_i] == 1'b1)
  `ASSERT(DioOeSleepMode1_A, ${"##"}1 dio_pad_sleep_mode.q == 1 && dio_pad_sleep_en.q == 1 &&
          $rose(sleep_en_i)
          // Ensure SW does not write to sleep status register to clear sleep status.
          ${"##"}1 dio_pad_sleep_status.q |->
          dio_oe_o[dio_sel_i] == 1'b1)
  `ASSERT(DioOeSleepMode2_A, ${"##"}1 dio_pad_sleep_mode.q == 2 && dio_pad_sleep_en.q == 1 &&
          $rose(sleep_en_i)
          // Ensure SW does not write to sleep status register to clear sleep status.
          ${"##"}1 dio_pad_sleep_status.q |->
          dio_oe_o[dio_sel_i] == 1'b0)
  `ASSERT(DioOeSleepMode3_A, ${"##"}1 dio_pad_sleep_mode.q == 3 && dio_pad_sleep_en.q == 1 &&
          $rose(sleep_en_i)
          // Ensure SW does not write to sleep status register to clear sleep status.
          ${"##"}1 dio_pad_sleep_status.q |->
          $stable(dio_oe_o[dio_sel_i]))
  `ASSERT(DioOeSleepStable_A, ${"##"}1 !$rose(sleep_en_i)
          // Ensure SW does not write to sleep status register to clear sleep status.
          ${"##"}1 dio_pad_sleep_status.q |->
          $stable(dio_oe_o[dio_sel_i]))

  // ------Dio backward assertions ------
  `ASSERT(Dio0Backward_A, dio_out_o[dio_sel_i] == 0 |->
          // Input is 0.
          periph_to_dio_i[dio_sel_i] == 0 ||
          // Sleep mode set to 0 and 2.
          $past(dio_pad_sleep_mode.q) inside {0, 2} ||
          // Previous value is 0 and sleep mode is set to 3.
          ($past(dio_out_o[dio_sel_i]) == 0) &&
           ($past(dio_pad_sleep_mode.q) == 3 ||
            // Previous value is 0 and sleep mode selection is disabled either by sleep_en_i input
            // or sleep_en CSR.
            ($past(!$rose(sleep_en_i) || !dio_pad_sleep_en.q) && dio_pad_sleep_status.q)))

  `ASSERT(Dio1Backward_A, dio_out_o[dio_sel_i] == 1 |->
          // input is 1.
          periph_to_dio_i[dio_sel_i] == 1 ||
          // Sleep mode set to 1.
          $past(dio_pad_sleep_mode.q) == 1 ||
          // Previous value is 1 and sleep mode is set to 3.
          ($past(dio_out_o[dio_sel_i]) == 1) &&
           ($past(dio_pad_sleep_mode.q) == 3 ||
            // Previous value is 1 and sleep mode selection is disabled either by sleep_en_i input
            // or sleep_en CSR.
            ($past(!$rose(sleep_en_i) || !dio_pad_sleep_en.q) && dio_pad_sleep_status.q)))

  `ASSERT(DioOe0Backward_A, dio_oe_o[dio_sel_i] == 0 |->
          // Input is 0.
          periph_to_dio_oe_i[dio_sel_i] == 0 ||
          // Sleep mode set to 2.
          $past(dio_pad_sleep_mode.q) == 2 ||
          // Previous value is 0 and sleep mode is set to 3.
          ($past(dio_oe_o[dio_sel_i]) == 0) &&
           ($past(dio_pad_sleep_mode.q) == 3 ||
            // Previous value is 0 and sleep mode selection is disabled either by sleep_en_i input
            // or sleep_en CSR.
            ($past(!$rose(sleep_en_i) || !dio_pad_sleep_en.q) && dio_pad_sleep_status.q)))

  `ASSERT(DioOe1Backward_A, dio_oe_o[dio_sel_i] == 1 |->
          // input is 1.
          periph_to_dio_oe_i[dio_sel_i] == 1 ||
          // Sleep mode set to 0 or 1.
          $past(dio_pad_sleep_mode.q) inside {0, 1} ||
          // Previous value is 1 and sleep mode is set to 3.
          ($past(dio_oe_o[dio_sel_i]) == 1) &&
           ($past(dio_pad_sleep_mode.q) == 3 ||
            // Previous value is 1 and sleep mode selection is disabled either by sleep_en_i input
            // or sleep_en CSR.
            ($past(!$rose(sleep_en_i) || !dio_pad_sleep_en.q) && dio_pad_sleep_status.q)))

  // ------ Wakeup assertions ------
  pinmux_reg2hw_wkup_detector_en_mreg_t wkup_detector_en;
  assign wkup_detector_en = pinmux_part_primary.reg2hw.wkup_detector_en[wkup_sel_i];
  pinmux_reg2hw_wkup_detector_mreg_t wkup_detector;
  assign wkup_detector = pinmux_part_primary.reg2hw.wkup_detector[wkup_sel_i];
  pinmux_reg2hw_wkup_detector_cnt_th_mreg_t wkup_detector_cnt_th;
  assign wkup_detector_cnt_th = pinmux_part_primary.reg2hw.wkup_detector_cnt_th[wkup_sel_i];
  pinmux_reg2hw_wkup_detector_padsel_mreg_t wkup_detector_padsel;
  assign wkup_detector_padsel = pinmux_part_primary.reg2hw.wkup_detector_padsel[wkup_sel_i];
  pinmux_hw2reg_wkup_cause_mreg_t wkup_cause;
  assign wkup_cause = pinmux_part_primary.hw2reg.wkup_cause[wkup_sel_i];
  pinmux_reg2hw_wkup_cause_mreg_t wkup_cause_reg2hw;

  // Variable to gether all wkup causes.
  assign wkup_cause_reg2hw = pinmux_part_primary.reg2hw.wkup_cause[wkup_sel_i];
  logic[pinmux_reg_pkg::NWkupDetect-1:0]  wkup_cause_q;
  for (genvar i = 0; i < pinmux_reg_pkg::NWkupDetect; i++) begin : gen_wkup_cause_q
    assign wkup_cause_q[i] = pinmux_part_primary.reg2hw.wkup_cause[i].q;
  end

  // Retrieve pin value based on Mio and Dio selection.
  logic pin_val;
  assign pin_val = wkup_detector.miodio.q ?
                   (wkup_detector_padsel.q >= pinmux_reg_pkg::NDioPads ? 0 :
                    !DioWkupPadselLegal[wkup_detector_padsel.q] ? 0 :
                    dio_in_i[wkup_detector_padsel.q]) :
                   (wkup_detector_padsel.q >= (pinmux_reg_pkg::NMioPads + 2) ? 0 :
                    !MioWkupPadselLegal[wkup_detector_padsel.q] ? 0 :
                    wkup_detector_padsel == 0 ? 0 :
                    wkup_detector_padsel == 1 ? 1 :
                    mio_in_i[wkup_detector_padsel.q - 2]);

  // Retrieve filterd pin value with a 2 aon_clock synchronizer.
  logic [3:0] filter_vals;
  logic pin_val_sync_1, pin_val_sync_2;

  always_ff @(posedge clk_aon_i or negedge rst_aon_ni) begin
     if (!rst_aon_ni) begin
       pin_val_sync_1 <= 1'b0;
       pin_val_sync_2 <= 1'b0;
      end else begin
        pin_val_sync_1 <= pin_val;
        pin_val_sync_2 <= pin_val_sync_1;
      end
  end

  always_ff @(posedge clk_aon_i or negedge rst_aon_ni) begin
    if (!rst_aon_ni) begin
      filter_vals <= 4'b0;
    end else if (pin_val_sync_2 == filter_vals[0]) begin
      filter_vals <= (filter_vals << 1) | pin_val_sync_2;
    end else begin
      filter_vals <= {filter_vals[3], filter_vals[3], filter_vals[3], pin_val_sync_2};
    end
  end

  logic final_pin_val;
  assign final_pin_val = wkup_detector.filter.q ? filter_vals[3] : pin_val_sync_2;

  // Threshold counters.
  // Adding one more bit for the counters to check overflow case.
  // Issue #11194 documented design will use one counter to count for both low and high threshold.
  bit [WkupCntWidth:0] cnter;
  always_ff @(posedge clk_aon_i or negedge rst_aon_ni) begin
    if (!rst_aon_ni || !wkup_detector_en.q) begin
      cnter <= 0;
    end else if (wkup_detector.mode.q == 3) begin
      if (final_pin_val && (cnter < wkup_detector_cnt_th.q)) begin
        cnter <= cnter + 1;
      end else begin
        cnter <= 0;
      end
    end else if (wkup_detector.mode.q == 4) begin
      if (!final_pin_val && (cnter < wkup_detector_cnt_th.q)) begin
        cnter <= cnter + 1;
      end else begin
        cnter <= 0;
      end
    end else begin
      cnter  <= 0;
    end
  end

  `ASSERT(WkupPosedge_A, wkup_detector_en.q && wkup_detector.mode.q == 0 &&
          $rose(final_pin_val) |-> wkup_cause.de,
          clk_aon_i, !rst_aon_ni)
  `ASSERT(WkupNegedge_A, wkup_detector_en.q && wkup_detector.mode.q == 1 &&
          $fell(final_pin_val) |-> wkup_cause.de,
          clk_aon_i, !rst_aon_ni)
  `ASSERT(WkupEdge_A, wkup_detector_en.q && wkup_detector.mode.q == 2 &&
          ($fell(final_pin_val) || $rose(final_pin_val)) |-> wkup_cause.de,
          clk_aon_i, !rst_aon_ni)
  `ASSERT(WkupTimedHigh_A, (cnter >= wkup_detector_cnt_th.q) && wkup_detector_en.q &&
          wkup_detector.mode.q == 3 |-> wkup_cause.de,
          clk_aon_i, !rst_aon_ni)
  `ASSERT(WkupTimedLow_A, (cnter >= wkup_detector_cnt_th.q) && wkup_detector_en.q &&
          wkup_detector.mode.q == 4 |-> wkup_cause.de,
          clk_aon_i, !rst_aon_ni)

  `ASSERT(WkupCauseQ_A, wkup_cause.de && !u_reg.aon_wkup_cause_we |=>
          wkup_cause_reg2hw.q, clk_aon_i, !rst_aon_ni)

  `ASSERT(AonWkupO_A, |wkup_cause_q <-> pin_wkup_req_o, clk_aon_i, !rst_aon_ni)

  `ASSERT(WkupCause0_A, wkup_cause.de == 0 |->
          (wkup_detector_en.q == 0) ||
          (wkup_detector_en.q == 1 &&
           ((wkup_detector.mode.q == 0 && !$rose(final_pin_val)) ||
            (wkup_detector.mode.q > 4 && !$rose(final_pin_val)) ||
            (wkup_detector.mode.q == 1 && !$fell(final_pin_val)) ||
            (wkup_detector.mode.q == 2 && !$changed(final_pin_val)) ||
            (wkup_detector.mode.q == 3 && (cnter < wkup_detector_cnt_th.q)) ||
            (wkup_detector.mode.q == 4 && (cnter < wkup_detector_cnt_th.q)))),
          clk_aon_i, !rst_aon_ni)

  `ASSERT(WkupCause1_A, wkup_cause.de == 1 |->
          wkup_detector_en.q == 1 &&
           ((wkup_detector.mode.q == 0 && $rose(final_pin_val)) ||
            (wkup_detector.mode.q > 4 && $rose(final_pin_val)) ||
            (wkup_detector.mode.q == 1 && $fell(final_pin_val)) ||
            (wkup_detector.mode.q == 2 && $changed(final_pin_val)) ||
            (wkup_detector.mode.q == 3 && (cnter >= wkup_detector_cnt_th.q)) ||
            (wkup_detector.mode.q == 4 && (cnter >= wkup_detector_cnt_th.q))),
          clk_aon_i, !rst_aon_ni)
% if enable_strap_sampling:

  // ------ JTAG pinmux input assertions ------
  // TMS and TDI are combinationally muxed onto the selected TAP in p_tap_mux, so they pass
  // through in the same cycle the TAP is selected. TCK and TRSTN, in contrast, are gated inside
  // pinmux_jtag_buf by the *registered* per-TAP enable ({lc,rv,dft}_tap_en_q), so they only
  // become live one cycle after the TAP is selected (and are cleared one cycle after it is
  // deselected). The data (TMS/TDI) and clock/reset (TCK/TRSTN) properties are therefore checked
  // separately: the former against the current TAP selection, the latter against the registered
  // enable. TRSTN follows rst_ni in scanmode and the TRSTN pin otherwise; TCK is unaffected by
  // scanmode.

  // -- LC TAP --
  `ASSERT(LcJtagDataO_A, u_pinmux_strap_sampling.tap_strap == pinmux_pkg::LcTapSel |->
          lc_jtag_o.tms == mio_in_i[TargetCfg.tms_idx] &&
          lc_jtag_o.tdi == mio_in_i[TargetCfg.tdi_idx])
  `ASSERT(LcJtagDataODefault_A, u_pinmux_strap_sampling.tap_strap != pinmux_pkg::LcTapSel |->
          lc_jtag_o.tms == 1'b0 && lc_jtag_o.tdi == 1'b0)
  `ASSERT(LcJtagClkRstOWoScanmode_A, u_pinmux_strap_sampling.lc_tap_en_q &&
          !prim_mubi_pkg::mubi4_test_true_strict(scanmode_i) |->
          lc_jtag_o.tck == mio_in_i[TargetCfg.tck_idx] &&
          lc_jtag_o.trst_n == mio_in_i[TargetCfg.trst_idx])
  `ASSERT(LcJtagClkRstOWScanmode_A, u_pinmux_strap_sampling.lc_tap_en_q &&
          prim_mubi_pkg::mubi4_test_true_strict(scanmode_i) |->
          lc_jtag_o.tck == mio_in_i[TargetCfg.tck_idx] &&
          lc_jtag_o.trst_n == rst_ni)
  `ASSERT(LcJtagClkRstODefault_A, !u_pinmux_strap_sampling.lc_tap_en_q |->
          lc_jtag_o.tck == 1'b0 && lc_jtag_o.trst_n == 1'b0)
  // Backward: TMS/TDI may only be live on the selected TAP, TCK/TRSTN only while enabled.
  `ASSERT(LcJtagDataBackward_A, lc_jtag_o.tms || lc_jtag_o.tdi |->
          u_pinmux_strap_sampling.tap_strap == pinmux_pkg::LcTapSel)
  `ASSERT(LcJtagClkRstBackward_A, lc_jtag_o.tck || lc_jtag_o.trst_n |->
          u_pinmux_strap_sampling.lc_tap_en_q)

  // -- RV TAP -- (Lc_hw_debug_en_i signal goes through a two clock cycle synchronizer.)
  `ASSERT(RvJtagDataO_A, u_pinmux_strap_sampling.tap_strap == pinmux_pkg::RvTapSel &&
          u_pinmux_strap_sampling.pinmux_hw_debug_en_q == lc_ctrl_pkg::On |->
          rv_jtag_o.tms == mio_in_i[TargetCfg.tms_idx] &&
          rv_jtag_o.tdi == mio_in_i[TargetCfg.tdi_idx])
  `ASSERT(RvJtagDataODefault_A, u_pinmux_strap_sampling.tap_strap != pinmux_pkg::RvTapSel ||
          u_pinmux_strap_sampling.pinmux_hw_debug_en_q != lc_ctrl_pkg::On |->
          rv_jtag_o.tms == 1'b0 && rv_jtag_o.tdi == 1'b0)
  `ASSERT(RvJtagClkRstOWoScanmode_A, u_pinmux_strap_sampling.rv_tap_en_q &&
          !prim_mubi_pkg::mubi4_test_true_strict(scanmode_i) |->
          rv_jtag_o.tck == mio_in_i[TargetCfg.tck_idx] &&
          rv_jtag_o.trst_n == mio_in_i[TargetCfg.trst_idx])
  `ASSERT(RvJtagClkRstOWScanmode_A, u_pinmux_strap_sampling.rv_tap_en_q &&
          prim_mubi_pkg::mubi4_test_true_strict(scanmode_i) |->
          rv_jtag_o.tck == mio_in_i[TargetCfg.tck_idx] &&
          rv_jtag_o.trst_n == rst_ni)
  `ASSERT(RvJtagClkRstODefault_A, !u_pinmux_strap_sampling.rv_tap_en_q |->
          rv_jtag_o.tck == 1'b0 && rv_jtag_o.trst_n == 1'b0)
  `ASSERT(RvJtagDataBackward_A, rv_jtag_o.tms || rv_jtag_o.tdi |->
          u_pinmux_strap_sampling.tap_strap == pinmux_pkg::RvTapSel &&
          u_pinmux_strap_sampling.pinmux_hw_debug_en_q == lc_ctrl_pkg::On)
  `ASSERT(RvJtagClkRstBackward_A, rv_jtag_o.tck || rv_jtag_o.trst_n |->
          u_pinmux_strap_sampling.rv_tap_en_q)
% if enable_rram_tap:

  // -- RRAM TAP -- (Uses the FuncSel strap value while rram_tap_sel is set.
  // rram_tap_sel combines RRAM_JTAG_SEL and the synchronized lc_nvm_debug_en_i.)
  `ASSERT(RramJtagDataO_A, u_pinmux_strap_sampling.tap_strap == pinmux_pkg::FuncSel &&
          u_pinmux_strap_sampling.rram_tap_sel |->
          rram_jtag_o.tms == mio_in_i[TargetCfg.tms_idx] &&
          rram_jtag_o.tdi == mio_in_i[TargetCfg.tdi_idx])
  `ASSERT(RramJtagDataODefault_A, u_pinmux_strap_sampling.tap_strap != pinmux_pkg::FuncSel ||
          !u_pinmux_strap_sampling.rram_tap_sel |->
          rram_jtag_o.tms == 1'b0 && rram_jtag_o.tdi == 1'b0)
  `ASSERT(RramJtagClkRstOWoScanmode_A, u_pinmux_strap_sampling.rram_tap_en_q &&
          !prim_mubi_pkg::mubi4_test_true_strict(scanmode_i) |->
          rram_jtag_o.tck == mio_in_i[TargetCfg.tck_idx] &&
          rram_jtag_o.trst_n == mio_in_i[TargetCfg.trst_idx])
  `ASSERT(RramJtagClkRstOWScanmode_A, u_pinmux_strap_sampling.rram_tap_en_q &&
          prim_mubi_pkg::mubi4_test_true_strict(scanmode_i) |->
          rram_jtag_o.tck == mio_in_i[TargetCfg.tck_idx] &&
          rram_jtag_o.trst_n == rst_ni)
  `ASSERT(RramJtagClkRstODefault_A, !u_pinmux_strap_sampling.rram_tap_en_q |->
          rram_jtag_o.tck == 1'b0 && rram_jtag_o.trst_n == 1'b0)
  `ASSERT(RramJtagDataBackward_A, rram_jtag_o.tms || rram_jtag_o.tdi |->
          u_pinmux_strap_sampling.tap_strap == pinmux_pkg::FuncSel &&
          u_pinmux_strap_sampling.rram_tap_sel)
  `ASSERT(RramJtagClkRstBackward_A, rram_jtag_o.tck || rram_jtag_o.trst_n |->
          u_pinmux_strap_sampling.rram_tap_en_q)
% endif

  // -- DFT TAP -- (Lc_dft_en_i signal goes through a two clock cycle synchronizer.)
  `ASSERT(DftJtagDataO_A, u_pinmux_strap_sampling.tap_strap == pinmux_pkg::DftTapSel &&
          $past(lc_dft_en_i, 2) == lc_ctrl_pkg::On |->
          dft_jtag_o.tms == mio_in_i[TargetCfg.tms_idx] &&
          dft_jtag_o.tdi == mio_in_i[TargetCfg.tdi_idx])
  `ASSERT(DftJtagDataODefault_A, u_pinmux_strap_sampling.tap_strap != pinmux_pkg::DftTapSel ||
          $past(lc_dft_en_i, 2) != lc_ctrl_pkg::On |->
          dft_jtag_o.tms == 1'b0 && dft_jtag_o.tdi == 1'b0)
  `ASSERT(DftJtagClkRstOWoScanmode_A, u_pinmux_strap_sampling.dft_tap_en_q &&
          !prim_mubi_pkg::mubi4_test_true_strict(scanmode_i) |->
          dft_jtag_o.tck == mio_in_i[TargetCfg.tck_idx] &&
          dft_jtag_o.trst_n == mio_in_i[TargetCfg.trst_idx])
  `ASSERT(DftJtagClkRstOWScanmode_A, u_pinmux_strap_sampling.dft_tap_en_q &&
          prim_mubi_pkg::mubi4_test_true_strict(scanmode_i) |->
          dft_jtag_o.tck == mio_in_i[TargetCfg.tck_idx] &&
          dft_jtag_o.trst_n == rst_ni)
  `ASSERT(DftJtagClkRstODefault_A, !u_pinmux_strap_sampling.dft_tap_en_q |->
          dft_jtag_o.tck == 1'b0 && dft_jtag_o.trst_n == 1'b0)
  `ASSERT(DftJtagDataBackward_A, dft_jtag_o.tms || dft_jtag_o.tdi |->
          u_pinmux_strap_sampling.tap_strap == pinmux_pkg::DftTapSel &&
          $past(lc_dft_en_i, 2) == lc_ctrl_pkg::On)
  `ASSERT(DftJtagClkRstBackward_A, dft_jtag_o.tck || dft_jtag_o.trst_n |->
          u_pinmux_strap_sampling.dft_tap_en_q)

  // Enable-decode correctness: each registered per-TAP enable (which gates TCK/TRSTN inside
  // pinmux_jtag_buf) is high exactly one cycle after that TAP is the selected strap, qualified by
  // the same live debug / DFT gating used in p_tap_mux. This ties the clock/reset gating back to
  // the architectural TAP selection (tap_strap); the *ClkRst* properties above only relate the
  // outputs to the registered enable itself. RV uses pinmux_hw_debug_en_q as the same-cycle proxy
  // for pinmux_hw_debug_en[HwDebugEnTapSel] (an AsyncOn(0) fan-out copy); DFT uses the 2-cycle
  // synchronized lc_dft_en_i, hence $past(..., 3) once the enable flop is included.
  `ASSERT(LcTapEnCorrect_A, u_pinmux_strap_sampling.lc_tap_en_q ==
          $past(u_pinmux_strap_sampling.tap_strap == pinmux_pkg::LcTapSel))
  `ASSERT(RvTapEnCorrect_A, u_pinmux_strap_sampling.rv_tap_en_q ==
          $past((u_pinmux_strap_sampling.tap_strap == pinmux_pkg::RvTapSel) &&
                (u_pinmux_strap_sampling.pinmux_hw_debug_en_q == lc_ctrl_pkg::On)))
% if enable_rram_tap:
  `ASSERT(RramTapEnCorrect_A, u_pinmux_strap_sampling.rram_tap_en_q ==
          $past((u_pinmux_strap_sampling.tap_strap == pinmux_pkg::FuncSel) &&
                u_pinmux_strap_sampling.rram_tap_sel))
% endif
  `ASSERT(DftTapEnCorrect_A, u_pinmux_strap_sampling.dft_tap_en_q ==
          ($past(u_pinmux_strap_sampling.tap_strap == pinmux_pkg::DftTapSel) &&
           ($past(lc_dft_en_i, 3) == lc_ctrl_pkg::On)))

  `ASSERT(TapStrap_A, ${"##"}3 ((!dft_hold_tap_sel_i && $past(lc_dft_en_i, 2) == lc_ctrl_pkg::On) ||
          $past(strap_en_i || SecVolatileRawUnlockEn && $past($rose(strap_en_override_i), 2)) &&
          !dft_hold_tap_sel_i) &&
          u_pinmux_strap_sampling.pinmux_hw_debug_en_q == lc_ctrl_pkg::On |=>
          u_pinmux_strap_sampling.tap_strap ==
          $past({mio_in_i[TargetCfg.tap_strap1_idx], mio_in_i[TargetCfg.tap_strap0_idx]}))

  `ASSERT(TapStrap0_A, ${"##"}3 ((!dft_hold_tap_sel_i && $past(lc_dft_en_i, 2) == lc_ctrl_pkg::On) ||
          $past(strap_en_i || SecVolatileRawUnlockEn && $past($rose(strap_en_override_i), 2)) &&
          !dft_hold_tap_sel_i) |=>
          u_pinmux_strap_sampling.tap_strap[0] == $past(mio_in_i[TargetCfg.tap_strap0_idx]))

  `ASSERT(TapStrapStable_A, ${"##"}4 dft_hold_tap_sel_i && !$past(strap_en_i ||
          SecVolatileRawUnlockEn && $past($rose(strap_en_override_i), 2)) |=>
          $stable(u_pinmux_strap_sampling.tap_strap))

  // ------ JTAG pinmux output assertions ------
  `ASSERT(LcJtagI_A, u_pinmux_strap_sampling.tap_strap == pinmux_pkg::LcTapSel |->
          lc_jtag_i == {mio_out_o[TargetCfg.tdo_idx],
                        mio_oe_o[TargetCfg.tdo_idx]})
  `ASSERT(RvJtagI_A, u_pinmux_strap_sampling.tap_strap == pinmux_pkg::RvTapSel &&
          u_pinmux_strap_sampling.pinmux_hw_debug_en_q == lc_ctrl_pkg::On |->
          rv_jtag_i == {mio_out_o[TargetCfg.tdo_idx],
                        mio_oe_o[TargetCfg.tdo_idx]})
  `ASSERT(DftJtagI_A, u_pinmux_strap_sampling.tap_strap == pinmux_pkg::DftTapSel &&
          $past(lc_dft_en_i, 2) == lc_ctrl_pkg::On |->
          dft_jtag_i == {mio_out_o[TargetCfg.tdo_idx],
                        mio_oe_o[TargetCfg.tdo_idx]})
% if enable_rram_tap:
  `ASSERT(RramJtagI_A, u_pinmux_strap_sampling.tap_strap == pinmux_pkg::FuncSel &&
          u_pinmux_strap_sampling.rram_tap_sel |->
          rram_jtag_i == {mio_out_o[TargetCfg.tdo_idx],
                          mio_oe_o[TargetCfg.tdo_idx]})
% endif

  // ------ DFT strap_test_o assertions ------
  `ASSERT(DftStrapTestO_A, ${"##"}2 strap_en_i || SecVolatileRawUnlockEn &&
          $past($rose(strap_en_override_i), 2) ${"##"}1 $past(lc_dft_en_i, 2) == lc_ctrl_pkg::On &&
          !dft_hold_tap_sel_i |=>
          dft_strap_test_o.valid &&
          dft_strap_test_o.straps == $past({mio_in_i[TargetCfg.dft_strap1_idx],
                                            mio_in_i[TargetCfg.dft_strap0_idx]}))
  `ASSERT(DftStrapTestOValidStable_A, dft_strap_test_o.valid |=> dft_strap_test_o.valid)
  `ASSERT(DftStrapTestOStrapStable_A, dft_strap_test_o.valid |->
          $stable(dft_strap_test_o.straps) ||
          (dft_strap_test_o.straps == $past({mio_in_i[TargetCfg.dft_strap1_idx],
                                             mio_in_i[TargetCfg.dft_strap0_idx]})))

% if enable_usb_wakeup:
% endif
  // ------ Check USB connectivity ------
  // Note the following assertions only work if the testbench blackboxed u_usbdev_aon_wake module.
  `ASSERT(UsbdevDppullupEnI_A, usbdev_dppullup_en_i <->
          u_usbdev_aon_wake.usbdev_dppullup_en_i, clk_aon_i, !rst_aon_ni)

  `ASSERT(UsdevbDnpullupEnI_A, usbdev_dnpullup_en_i <->
          u_usbdev_aon_wake.usbdev_dnpullup_en_i, clk_aon_i, !rst_aon_ni)

  `ASSERT(UsbDppullupEnO_A, ${"##"}1 usb_dppullup_en_o <->
          u_usbdev_aon_wake.usb_dppullup_en_o, clk_aon_i, !rst_aon_ni)

  `ASSERT(UsbDnpullupEnO_A, ${"##"}1 usb_dnpullup_en_o <->
          u_usbdev_aon_wake.usb_dnpullup_en_o, clk_aon_i, !rst_aon_ni)

  `ASSERT(UsbdevSuspendReqI_A, ${"##"}1 usbdev_suspend_req_i <->
          u_usbdev_aon_wake.suspend_req_aon_i, clk_aon_i, !rst_aon_ni)

  `ASSERT(UsbdevWkupAckI_A, usbdev_wake_ack_i <->
          u_usbdev_aon_wake.wake_ack_aon_i, clk_aon_i, !rst_aon_ni)

  `ASSERT(UsbdevBusResetO_A, ${"##"}1 usbdev_bus_reset_o <->
          u_usbdev_aon_wake.bus_reset_aon_o, clk_aon_i, !rst_aon_ni)

  `ASSERT(UsbdevSenseLostO_A, ${"##"}1 usbdev_sense_lost_o <->
          u_usbdev_aon_wake.sense_lost_aon_o, clk_aon_i, !rst_aon_ni)

  `ASSERT(UsbdevWakeDetectActiveO_A, ${"##"}1 usbdev_wake_detect_active_o <->
          u_usbdev_aon_wake.wake_detect_active_aon_o, clk_aon_i, !rst_aon_ni)
% endif

  // Fatal alert related assertions
  `ASSUME(TriggerAfterAlertInit_S, $stable(rst_ni) == 0 |->
          pinmux_part_primary.u_reg.intg_err_o == 0 [*10])
  `ASSERT(TlIntgFatalAlert_A, pinmux_part_primary.u_reg.intg_err_o |->
          (${"##"}[0:7] (alert_tx_o[0].alert_p)) [*2])

  // Since the USB wake module is blackboxed, we have to add an assumption here since the
  // ASSERT_KNOWN assertions embedded in pinmux_part_primary.sv would fail otherwise.
  `ASSUME_FPV(UsbWkupReqKnownO_M,
              !$isunknown(u_usbdev_aon_wake.wake_req_aon_o), clk_aon_i, !rst_aon_ni)
  `ASSUME_FPV(UsbWakeDetectActiveKnownO_M,
              !$isunknown(u_usbdev_aon_wake.wake_detect_active_aon_o), clk_aon_i, !rst_aon_ni)

endmodule : pinmux_assert_fpv
