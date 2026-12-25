// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

`include "prim_assert.sv"

module pinmux_strap_sampling
  import pinmux_pkg::*;
  import pinmux_reg_pkg::*;
  import prim_pad_wrapper_pkg::*;
  import lc_ctrl_pkg::*;
#(
  // Taget-specific pinmux configuration passed down from the
  // target-specific top-level.
  parameter target_cfg_t TargetCfg = DefaultTargetCfg
) (
  input                            clk_i,
  input                            rst_ni,
  input prim_mubi_pkg::mubi4_t     scanmode_i,
  // To padring side
  output pad_attr_t [NumIOs-1:0]   attr_padring_o,
  output logic      [NumIOs-1:0]   out_padring_o,
  output logic      [NumIOs-1:0]   oe_padring_o,
  input  logic      [NumIOs-1:0]   in_padring_i,
  // To core side
  input  pad_attr_t [NumIOs-1:0]   attr_core_i,
  input  logic      [NumIOs-1:0]   out_core_i,
  input  logic      [NumIOs-1:0]   oe_core_i,
  output logic      [NumIOs-1:0]   in_core_o,
  // Used for TAP qualification
  input  logic                     strap_en_i,
  input  lc_tx_t                   lc_dft_en_i,
  input  lc_tx_t                   lc_hw_debug_clr_i,
  input  lc_tx_t                   lc_hw_debug_en_i,
  input  lc_tx_t                   lc_check_byp_en_i,
  input  lc_tx_t                   lc_escalate_en_i,
% if enable_rram_tap:
  input  lc_tx_t                   lc_nvm_debug_en_i,
  // Selects the RRAM TAP on the FuncSel strap value (RRAM_JTAG_SEL register)
  input  prim_mubi_pkg::mubi4_t    rram_jtag_sel_i,
% endif
  output lc_tx_t                   pinmux_hw_debug_en_o,
  // Sampled values for DFT straps
  output dft_strap_test_req_t      dft_strap_test_o,
  // Hold tap strap select
  input                            dft_hold_tap_sel_i,
  // Qualified JTAG signals for TAPs
  output jtag_pkg::jtag_req_t      lc_jtag_o,
  input  jtag_pkg::jtag_rsp_t      lc_jtag_i,
  output jtag_pkg::jtag_req_t      rv_jtag_o,
  input  jtag_pkg::jtag_rsp_t      rv_jtag_i,
  output jtag_pkg::jtag_req_t      dft_jtag_o,
% if enable_rram_tap:
  input  jtag_pkg::jtag_rsp_t      dft_jtag_i,
  output jtag_pkg::jtag_req_t      rram_jtag_o,
  input  jtag_pkg::jtag_rsp_t      rram_jtag_i
% else:
  input  jtag_pkg::jtag_rsp_t      dft_jtag_i
% endif
);


  /////////////////////////////////////
  // Life cycle signal synchronizers //
  /////////////////////////////////////

  prim_mubi_pkg::mubi4_t [0:0] scanmode;

  prim_mubi4_sync #(
    .NumCopies(1),
    .AsyncOn(0) // clock/reset below is only used for SVAs.
  ) u_por_scanmode_sync (
    .clk_i,
    .rst_ni,
    .mubi_i(scanmode_i),
    .mubi_o(scanmode)
  );

  typedef enum logic [1:0] {
    DftEnSample,
    DftEnTapSel,
    DftEnLast
  } lc_dft_en_e;

  lc_tx_t [DftEnLast-1:0] lc_dft_en;
  prim_lc_sync #(
    .NumCopies(int'(DftEnLast))
  ) u_prim_lc_sync_lc_dft_en (
    .clk_i,
    .rst_ni,
    .lc_en_i(lc_dft_en_i),
    .lc_en_o(lc_dft_en)
  );
  lc_tx_t [0:0] lc_hw_debug_clr;
  prim_lc_sync #(
    .NumCopies(1)
  ) u_prim_lc_sync_lc_hw_debug_clr (
    .clk_i,
    .rst_ni,
    .lc_en_i(lc_hw_debug_clr_i),
    .lc_en_o(lc_hw_debug_clr)
  );
  lc_tx_t [0:0] lc_hw_debug_en;
  prim_lc_sync #(
    .NumCopies(1)
  ) u_prim_lc_sync_lc_hw_debug_en (
    .clk_i,
    .rst_ni,
    .lc_en_i(lc_hw_debug_en_i),
    .lc_en_o(lc_hw_debug_en)
  );
  lc_tx_t [0:0] lc_check_byp_en;
  prim_lc_sync #(
    .NumCopies(1)
  ) u_prim_lc_sync_lc_check_byp_en (
    .clk_i,
    .rst_ni,
    .lc_en_i(lc_check_byp_en_i),
    .lc_en_o(lc_check_byp_en)
  );
  lc_tx_t [0:0] lc_escalate_en;
  prim_lc_sync #(
    .NumCopies(1)
  ) u_prim_lc_sync_lc_escalate_en (
    .clk_i,
    .rst_ni,
    .lc_en_i(lc_escalate_en_i),
    .lc_en_o(lc_escalate_en)
  );
% if enable_rram_tap:
  lc_tx_t [0:0] lc_nvm_debug_en;
  prim_lc_sync #(
    .NumCopies(1)
  ) u_prim_lc_sync_lc_nvm_debug_en (
    .clk_i,
    .rst_ni,
    .lc_en_i(lc_nvm_debug_en_i),
    .lc_en_o(lc_nvm_debug_en)
  );
% endif


  /////////////////////////////
  // LC_HW_DEBUG_EN Latching //
  /////////////////////////////

  // In order to keep a RV_DM JTAG debug session alive during NDM reset, we need to memorize the
  // state of lc_hw_debug_en, since OTP/LC will be reset as part of NDM reset (the only parts not
  // reset are in the pwr/rst/clkmgrs, RV_DM and this strap sampling module). We sample the life
  // cycle signal state when the strap sampling pulse is asserted bu the PWRMGR. This pulse is
  // asserted once during boot (and not after an NDM reset).
  //
  // Note that DFT TAP selection is not affected by this since we always consume the life value for
  // lc_dft_en. We also make sure to invalidate the sampled lc_hw_debug_en whenever lc_check_byp_en
  // or lc_escalate_en are not OFF. lc_escalate_en is asserted as part of an escalation, and
  // lc_check_byp_en is asserted whenever a life cycle transition is initiated (it causes the OTP
  // controller to skip background checks on the life cycle partition as it undergoes
  // modification). This makes sure that the sampled value here does not survive a life cycle
  // transition.
  //
  // Finally, note that there is secondary gating on the RV_DM and DFT TAPs that is always consuming
  // live lc_hw_debug_en and lc_dft_en signals for added protection.

  // Convert the strap enable pulse to a mubi signal and mask lc_hw_debug_en with it.
  lc_tx_t lc_strap_en, lc_hw_debug_en_masked;
  assign lc_strap_en = lc_tx_bool_to_lc_tx(strap_en_i);
  assign lc_hw_debug_en_masked = lc_tx_and_hi(lc_strap_en, lc_hw_debug_en[0]);

  // Output ON if
  // - If the strap sampling pulse is asserted and lc_hw_debug_en is ON
  // - If the pinmux_hw_debug_en_q is already set to ON (this is the latching feedback loop)
  // Note: make sure we use a hardened, rectifying OR function since otherwise two non-strict
  // values may produce a strict ON value.
  lc_tx_t hw_debug_en_set, pinmux_hw_debug_en_q;
  prim_lc_or_hardened #(
    .ActVal(On)
  ) u_prim_lc_or_hardened (
    .clk_i,
    .rst_ni,
    .lc_en_a_i(lc_hw_debug_en_masked),
    .lc_en_b_i(pinmux_hw_debug_en_q),
    .lc_en_o  (hw_debug_en_set)
  );

  // Output ON if both lc_check_byp_en and lc_escalate_en are set to OFF.
  lc_tx_t neither_check_byp_nor_escalate;
  assign neither_check_byp_nor_escalate = lc_tx_inv(lc_tx_and_lo(lc_check_byp_en[0],
                                                                 lc_escalate_en[0]));

  // Output ON if the signal above is strictly ON and lc_hw_debug_clr is strictly OFF; otherwise
  // output a non-ON value (which may be different from OFF).
  lc_tx_t hw_debug_en_gating;
  assign hw_debug_en_gating = lc_tx_and_hi(neither_check_byp_nor_escalate,
                                           lc_tx_inv(lc_hw_debug_clr[0]));

  // Gate the hw_debug_en_set signal and feed it into the latching flop.
  lc_tx_t pinmux_hw_debug_en_d;
  assign pinmux_hw_debug_en_d = lc_tx_and_hi(hw_debug_en_set, hw_debug_en_gating);

  prim_lc_sender u_prim_lc_sender_pinmux_hw_debug_en (
    .clk_i,
    .rst_ni,
    .lc_en_i(pinmux_hw_debug_en_d),
    .lc_en_o(pinmux_hw_debug_en_q)
  );

  typedef enum logic [1:0] {
    HwDebugEnSample,
    HwDebugEnTapSel,
    HwDebugEnRvDmOut,
    HwDebugEnLast
  } pinmux_hw_debug_en_e;

  lc_tx_t [HwDebugEnLast-1:0] pinmux_hw_debug_en;
  prim_lc_sync #(
    .NumCopies(int'(HwDebugEnLast)),
    .AsyncOn(0) // no sync needed
  ) u_prim_lc_sync_pinmux_hw_debug_en (
    .clk_i,
    .rst_ni,
    .lc_en_i(pinmux_hw_debug_en_q),
    .lc_en_o(pinmux_hw_debug_en)
  );

% if enable_strap_sampling:
  // SEC_CM: PINMUX_HW_DEBUG_EN.INTERSIG.MUBI
% endif
  // We send this latched version over to the RV_DM in order to gate the JTAG signals and TAP side.
  // Note that the bus side will remain gated with the live lc_hw_debug_en value inside RV_DM.
  assign pinmux_hw_debug_en_o = pinmux_hw_debug_en[HwDebugEnRvDmOut];

  // Check that we can correctly latch upon strap_en_i
  `ASSERT(LcHwDebugEnSet_A,
      (lc_tx_test_true_strict(lc_hw_debug_en[0]) ||
       lc_tx_test_true_strict(pinmux_hw_debug_en_q)) &&
      lc_tx_test_false_strict(lc_hw_debug_clr[0]) &&
      lc_tx_test_false_strict(lc_check_byp_en[0]) &&
      lc_tx_test_false_strict(lc_escalate_en[0]) &&
      strap_en_i
      |=>
      lc_tx_test_true_strict(pinmux_hw_debug_en_q))
  // Check that latching ON can only occur if lc_hw_debug_en_i is set.
  `ASSERT(LcHwDebugEnSetRev0_A,
      lc_tx_test_false_loose(pinmux_hw_debug_en_q) ##1
      lc_tx_test_true_strict(pinmux_hw_debug_en_q)
      |->
      lc_tx_test_true_strict($past(lc_hw_debug_en[0])))
  // Check that latching ON can only occur if strap_en_i is set.
  `ASSERT(LcHwDebugEnSetRev1_A,
      lc_tx_test_false_loose(pinmux_hw_debug_en_q) ##1
      lc_tx_test_true_strict(pinmux_hw_debug_en_q)
      |->
      $past(strap_en_i))
  // Check that any non-OFF value on lc_check_byp_en_i or lc_escalate_en_i or lc_hw_debug_clr_i
  // clears the latched value.
  `ASSERT(LcHwDebugEnClear_A,
      lc_tx_test_true_loose(lc_check_byp_en[0]) ||
      lc_tx_test_true_loose(lc_escalate_en[0]) ||
      lc_tx_test_true_loose(lc_hw_debug_clr[0])
      |=>
      lc_tx_test_false_loose(pinmux_hw_debug_en_q))

  //////////////////////////
  // Strap Sampling Logic //
  //////////////////////////

  logic dft_strap_valid_d, dft_strap_valid_q;
  logic lc_strap_sample_en, rv_strap_sample_en, dft_strap_sample_en;
  logic [NTapStraps-1:0] tap_strap_d, tap_strap_q;
  logic [NDFTStraps-1:0] dft_strap_d, dft_strap_q;

% if enable_strap_sampling:
  // SEC_CM: TAP.MUX.LC_GATED
% endif
  // The LC strap at index 0 has a slightly different
  // enable condition than the DFT strap at index 1.
  assign tap_strap_d[0] = (lc_strap_sample_en) ? in_padring_i[TargetCfg.tap_strap0_idx] :
                                                 tap_strap_q[0];
  assign tap_strap_d[1] = (rv_strap_sample_en) ? in_padring_i[TargetCfg.tap_strap1_idx] :
                                                 tap_strap_q[1];

  // We're always using the DFT strap sample enable for the DFT straps.
  assign dft_strap_d = (dft_strap_sample_en) ? {in_padring_i[TargetCfg.dft_strap1_idx],
                                                in_padring_i[TargetCfg.dft_strap0_idx]} :
                                               dft_strap_q;

  assign dft_strap_valid_d = dft_strap_sample_en | dft_strap_valid_q;
  assign dft_strap_test_o.valid  = dft_strap_valid_q;
  assign dft_strap_test_o.straps = dft_strap_q;


  // During dft enabled states, we continously sample all straps unless
  // told not to do so by external dft logic
  logic tap_sampling_en;
  logic dft_hold_tap_sel;
  // Delay the strap sampling pulse by one cycle so that the pinmux_hw_debug_en above can
  // propagate through the pinmux_hw_debug_en_q flop.
  logic strap_en_q;

  prim_buf #(
    .Width(1)
  ) u_buf_hold_tap (
    .in_i(dft_hold_tap_sel_i),
    .out_o(dft_hold_tap_sel)
  );
  assign tap_sampling_en = lc_tx_test_true_strict(lc_dft_en[DftEnSample]) & ~dft_hold_tap_sel;

  always_comb begin : p_strap_sampling
    lc_strap_sample_en = 1'b0;
    rv_strap_sample_en = 1'b0;
    dft_strap_sample_en = 1'b0;
    // Initial strap sampling pulse from pwrmgr,
    // qualified by life cycle signals.
    // The DFT-mode straps are always sampled only once.
    if (strap_en_q && tap_sampling_en) begin
      dft_strap_sample_en = 1'b1;
    end
    // In DFT-enabled life cycle states we continously
    // sample the TAP straps to be able to switch back and
    // forth between different TAPs.
    if (strap_en_q || tap_sampling_en) begin
      lc_strap_sample_en = 1'b1;
      if (lc_tx_test_true_strict(pinmux_hw_debug_en[HwDebugEnSample])) begin
        rv_strap_sample_en = 1'b1;
      end
    end
  end

  always_ff @(posedge clk_i or negedge rst_ni) begin : p_strap_sample
    if (!rst_ni) begin
      tap_strap_q         <= '0;
      dft_strap_q         <= '0;
      dft_strap_valid_q   <= 1'b0;
      strap_en_q          <= 1'b0;
    end else begin
      tap_strap_q         <= tap_strap_d;
      dft_strap_q         <= dft_strap_d;
      dft_strap_valid_q   <= dft_strap_valid_d;
      strap_en_q          <= strap_en_i;
    end
  end

  ///////////////////////
  // TAP Selection Mux //
  ///////////////////////

  logic jtag_en;
  tap_strap_t tap_strap;
  jtag_pkg::jtag_req_t jtag_req, lc_jtag_req, rv_jtag_req, dft_jtag_req;
  jtag_pkg::jtag_rsp_t jtag_rsp, lc_jtag_rsp, rv_jtag_rsp, dft_jtag_rsp;
% if enable_rram_tap:
  jtag_pkg::jtag_req_t rram_jtag_req;
  jtag_pkg::jtag_rsp_t rram_jtag_rsp;

  // The RRAM TAP uses the FuncSel strap value, which selects no TAP otherwise.
  // It is only selected while RRAM_JTAG_SEL is True and lc_nvm_debug_en is On.
  // The LC, RV and DFT TAPs are not affected, so a test can set RRAM_JTAG_SEL through RV_DM and
  // then switch between the TAPs with the straps alone.
  logic rram_tap_sel;
  assign rram_tap_sel = prim_mubi_pkg::mubi4_test_true_strict(rram_jtag_sel_i) &&
                        lc_tx_test_true_strict(lc_nvm_debug_en[0]);
% endif

  // This muxes the JTAG signals to the correct TAP, based on the
  // sampled straps. Further, the individual JTAG signals are gated
  // using the corresponding life cycle signal.
  assign tap_strap = tap_strap_t'(tap_strap_q);
  `ASSERT_KNOWN(TapStrapKnown_A, tap_strap)

  // lc_tap_en_d/rv_tap_en_d/dft_tap_en_d are decoded from tap_strap in p_tap_mux below (qualified
  // by the live pinmux_hw_debug_en/lc_dft_en signals for the RV_DM and DFT taps) and registered
  // here into lc_tap_en_q/rv_tap_en_q/dft_tap_en_q. The registered, single-bit enables are what
  // actually gate the JTAG request lines further down, so those live lines are never a direct
  // combinational function of the 2-bit tap_strap register. tap_strap_q's two bits are separate
  // flops that are not guaranteed to switch at exactly the same instant post-synthesis, which
  // could otherwise glitch the JTAG request lines through an unintended TAP selection for a cycle.
% if enable_rram_tap:
  // rram_tap_en_d and rram_tap_en_q do the same for the RRAM TAP, qualified by rram_tap_sel.
% endif
  logic lc_tap_en_d,   lc_tap_en_q;
  logic rv_tap_en_d,   rv_tap_en_q;
  logic dft_tap_en_d,  dft_tap_en_q;
% if enable_rram_tap:
  logic rram_tap_en_d, rram_tap_en_q;
% endif

  always_ff @(posedge clk_i or negedge rst_ni) begin : p_tap_sel_reg
    if (!rst_ni) begin
      lc_tap_en_q   <= 1'b0;
      rv_tap_en_q   <= 1'b0;
      dft_tap_en_q  <= 1'b0;
% if enable_rram_tap:
      rram_tap_en_q <= 1'b0;
% endif
    end else begin
      lc_tap_en_q   <= lc_tap_en_d;
      rv_tap_en_q   <= rv_tap_en_d;
      dft_tap_en_q  <= dft_tap_en_d;
% if enable_rram_tap:
      rram_tap_en_q <= rram_tap_en_d;
% endif
    end
  end

  // TCK and TRSTN are shared, ungated wires here: the actual gating with the registered,
  // single-bit tap enables happens inside pinmux_jtag_buf below (en_i), which holds each TAP's
  // clock off and reset asserted when it is not selected.
  assign lc_jtag_req.tck      = jtag_req.tck;
  assign lc_jtag_req.trst_n   = jtag_req.trst_n;
  assign rv_jtag_req.tck      = jtag_req.tck;
  assign rv_jtag_req.trst_n   = jtag_req.trst_n;
  assign dft_jtag_req.tck     = jtag_req.tck;
  assign dft_jtag_req.trst_n  = jtag_req.trst_n;
% if enable_rram_tap:
  assign rram_jtag_req.tck    = jtag_req.tck;
  assign rram_jtag_req.trst_n = jtag_req.trst_n;
% endif

  // Drives the immediate (unregistered) jtag_rsp/jtag_en response mux used for the TDO override
  // and pad tie-offs further below, and in the same case statement decodes the per-TAP request
  // enables (lc_tap_en_d/rv_tap_en_d/dft_tap_en_d) that get registered above. TMS and TDI - the
  // signals that actually determine what the selected TAP does with its data registers - are
  // generated here too, directly following tap_strap like jtag_rsp.
% if enable_rram_tap:
  // The same applies to rram_tap_en_d and the RRAM TAP.
% endif
  always_comb begin : p_tap_mux
    jtag_rsp = '0;
    // This activates the TDO override further below.
    jtag_en  = 1'b0;

    lc_tap_en_d       = 1'b0;
    rv_tap_en_d       = 1'b0;
    dft_tap_en_d      = 1'b0;
    lc_jtag_req.tms   = 1'b0;
    lc_jtag_req.tdi   = 1'b0;
    rv_jtag_req.tms   = 1'b0;
    rv_jtag_req.tdi   = 1'b0;
    dft_jtag_req.tms  = 1'b0;
    dft_jtag_req.tdi  = 1'b0;
% if enable_rram_tap:
    rram_tap_en_d     = 1'b0;
    rram_jtag_req.tms = 1'b0;
    rram_jtag_req.tdi = 1'b0;
% endif

    unique case (tap_strap)
% if enable_rram_tap:
      // RRAM_JTAG_SEL selects the RRAM TAP on the FuncSel strap value.
      FuncSel: begin
        if (rram_tap_sel) begin
          jtag_rsp          = rram_jtag_rsp;
          rram_tap_en_d     = 1'b1;
          jtag_en           = 1'b1;
          rram_jtag_req.tms = jtag_req.tms;
          rram_jtag_req.tdi = jtag_req.tdi;
        end
      end
% endif
      LcTapSel: begin
        jtag_rsp        = lc_jtag_rsp;
        lc_tap_en_d     = 1'b1;
        jtag_en         = 1'b1;
        lc_jtag_req.tms = jtag_req.tms;
        lc_jtag_req.tdi = jtag_req.tdi;
      end
      RvTapSel: begin
        if (lc_tx_test_true_strict(pinmux_hw_debug_en[HwDebugEnTapSel])) begin
          jtag_rsp        = rv_jtag_rsp;
          rv_tap_en_d     = 1'b1;
          jtag_en         = 1'b1;
          rv_jtag_req.tms = jtag_req.tms;
          rv_jtag_req.tdi = jtag_req.tdi;
        end
      end
      DftTapSel: begin
        if (lc_tx_test_true_strict(lc_dft_en[DftEnTapSel])) begin
          jtag_rsp         = dft_jtag_rsp;
          jtag_en          = 1'b1;
          dft_tap_en_d     = 1'b1;
          dft_jtag_req.tms = jtag_req.tms;
          dft_jtag_req.tdi = jtag_req.tdi;
        end
      end
      default: ;
    endcase // tap_strap_t'(tap_strap_q)
  end

  // Insert hand instantiated buffers for
  // these signals to prevent further optimization.
  pinmux_jtag_buf u_pinmux_jtag_buf_lc (
    .en_i(lc_tap_en_q),
    .req_i(lc_jtag_req),
    .req_o(lc_jtag_o),
    .rsp_i(lc_jtag_i),
    .rsp_o(lc_jtag_rsp)
  );
  pinmux_jtag_buf u_pinmux_jtag_buf_rv (
    .en_i(rv_tap_en_q),
    .req_i(rv_jtag_req),
    .req_o(rv_jtag_o),
    .rsp_i(rv_jtag_i),
    .rsp_o(rv_jtag_rsp)
  );
  pinmux_jtag_buf u_pinmux_jtag_buf_dft (
    .en_i(dft_tap_en_q),
    .req_i(dft_jtag_req),
    .req_o(dft_jtag_o),
    .rsp_i(dft_jtag_i),
    .rsp_o(dft_jtag_rsp)
  );
% if enable_rram_tap:
  pinmux_jtag_buf u_pinmux_jtag_buf_rram (
    .en_i(rram_tap_en_q),
    .req_i(rram_jtag_req),
    .req_o(rram_jtag_o),
    .rsp_i(rram_jtag_i),
    .rsp_o(rram_jtag_rsp)
  );
% endif

  //////////////////////
  // TAP Input Muxes  //
  //////////////////////

  // Inputs connections
  assign jtag_req.tck    = in_padring_i[TargetCfg.tck_idx];
  assign jtag_req.tms    = in_padring_i[TargetCfg.tms_idx];
  assign jtag_req.tdi    = in_padring_i[TargetCfg.tdi_idx];

  // Note that this resets the selected TAP controller in
  // scanmode. If the TAP controller needs to be active during
  // reset, this reset bypass needs to be adapted accordingly.
  prim_clock_mux2 #(
    .NoFpgaBufG(1'b1)
  ) u_rst_por_aon_n_mux (
    .clk0_i(in_padring_i[TargetCfg.trst_idx]),
    .clk1_i(rst_ni),
    .sel_i(prim_mubi_pkg::mubi4_test_true_strict(scanmode[0])),
    .clk_o(jtag_req.trst_n)
  );

  // Input tie-off muxes and output overrides
  for (genvar k = 0; k < NumIOs; k++) begin : gen_input_tie_off
    if (k == TargetCfg.tck_idx  ||
        k == TargetCfg.tms_idx  ||
        k == TargetCfg.trst_idx ||
        k == TargetCfg.tdi_idx  ||
        k == TargetCfg.tdo_idx) begin : gen_jtag_signal

      // Tie off inputs.
      assign in_core_o[k] = (jtag_en) ? 1'b0 : in_padring_i[k];

      if (k == TargetCfg.tdo_idx) begin : gen_output_mux
        // Override TDO output.
        assign out_padring_o[k] = (jtag_en) ? jtag_rsp.tdo    : out_core_i[k];
        assign oe_padring_o[k]  = (jtag_en) ? jtag_rsp.tdo_oe : oe_core_i[k];
      end else begin : gen_output_tie_off
        // Make sure these pads are set to high-z.
        assign out_padring_o[k] = (jtag_en) ? 1'b0 : out_core_i[k];
        assign oe_padring_o[k]  = (jtag_en) ? 1'b0 : oe_core_i[k];
      end

      // Also reset all corresponding pad attributes to the default ('0) when JTAG is enabled.
      // This disables functional pad features that may have been set, e.g., pull-up/pull-down.
      // Do enable schmitt trigger on JTAG clock and JTAG reset for better signal integrity.
      if (k == TargetCfg.tck_idx  || k == TargetCfg.trst_idx) begin : gen_schmitt_en
        assign attr_padring_o[k] = (jtag_en) ? '{schmitt_en: 1'b1, default: '0} : attr_core_i[k];
      end else begin : gen_no_schmitt
        assign attr_padring_o[k] = (jtag_en) ? '0 : attr_core_i[k];
      end
    end else begin : gen_other_inputs
      assign attr_padring_o[k] = attr_core_i[k];
      assign in_core_o[k]      = in_padring_i[k];
      assign out_padring_o[k]  = out_core_i[k];
      assign oe_padring_o[k]   = oe_core_i[k];
    end
  end

  ////////////////
  // Assertions //
  ////////////////

  `ASSERT_INIT(tck_idxRange_A,  TargetCfg.tck_idx  >= 0 && TargetCfg.tck_idx  < NumIOs)
  `ASSERT_INIT(tms_idxRange_A,  TargetCfg.tms_idx  >= 0 && TargetCfg.tms_idx  < NumIOs)
  `ASSERT_INIT(trst_idxRange_A, TargetCfg.trst_idx >= 0 && TargetCfg.trst_idx < NumIOs)
  `ASSERT_INIT(tdi_idxRange_A,  TargetCfg.tdi_idx  >= 0 && TargetCfg.tdi_idx  < NumIOs)
  `ASSERT_INIT(tdo_idxRange_A,  TargetCfg.tdo_idx  >= 0 && TargetCfg.tdo_idx  < NumIOs)

  `ASSERT_INIT(tap_strap0_idxRange_A, TargetCfg.tap_strap0_idx >= 0 &&
                                      TargetCfg.tap_strap0_idx < NumIOs)
  `ASSERT_INIT(tap_strap1_idxRange_A, TargetCfg.tap_strap1_idx >= 0 &&
                                      TargetCfg.tap_strap1_idx < NumIOs)
  `ASSERT_INIT(dft_strap0_idxRange_A, TargetCfg.dft_strap0_idx >= 0 &&
                                      TargetCfg.dft_strap0_idx < NumIOs)
  `ASSERT_INIT(dft_strap1_idxRange_A, TargetCfg.dft_strap1_idx >= 0 &&
                                      TargetCfg.dft_strap1_idx < NumIOs)

  `ASSERT(RvTapOff0_A, lc_hw_debug_en_i == Off ##2 strap_en_i && pinmux_hw_debug_en_q == Off
      |=> rv_jtag_o == '0)
  // TCK and TRST_N of the RV_DM TAP are gated with the registered enable rv_tap_en_q: they are off
  // one cycle after the synchronized hw_debug_en is Off. TMS and TDI follow it in the same cycle.
  `ASSERT(RvTapOff1_A, pinmux_hw_debug_en[0] == Off |=> !rv_jtag_o.tck && !rv_jtag_o.trst_n)
  `ASSERT(RvTapOff4_A, pinmux_hw_debug_en[0] == Off |-> !rv_jtag_o.tms && !rv_jtag_o.tdi)
  `ASSERT(DftTapOff0_A, lc_dft_en_i == Off |-> ##2 dft_jtag_o == '0)
% if enable_rram_tap:
  // TCK and TRST_N of the RRAM TAP are gated with the registered enable.
  // They are off one cycle after the synchronized lc_nvm_debug_en is not On, or after
  // RRAM_JTAG_SEL is not True.
  // TMS and TDI follow rram_tap_sel in the same cycle.
  `ASSERT(RramTapOff0_A, !lc_tx_test_true_strict(lc_nvm_debug_en[0]) |=>
      !rram_jtag_o.tck && !rram_jtag_o.trst_n)
  `ASSERT(RramTapOff1_A, !prim_mubi_pkg::mubi4_test_true_strict(rram_jtag_sel_i) |=>
      !rram_jtag_o.tck && !rram_jtag_o.trst_n)
  `ASSERT(RramTapOff2_A, !rram_tap_sel |-> !rram_jtag_o.tms && !rram_jtag_o.tdi)
  // The RRAM TAP is never selected at the same time as another TAP.
  `ASSERT(RramTapExclusive_A, rram_tap_en_q |-> !(lc_tap_en_q || rv_tap_en_q || dft_tap_en_q))
% endif

  // These assumptions are only used in FPV. They will cause failures in simulations.
  `ASSUME_FPV(RvTapOff2_A, lc_hw_debug_en_i == Off ##2 strap_en_i && pinmux_hw_debug_en_q == Off
      |=> rv_jtag_i == '0)
  `ASSUME_FPV(RvTapOff3_A, pinmux_hw_debug_en[0] == Off |-> rv_jtag_i == '0)
  `ASSUME_FPV(DftTapOff1_A, lc_dft_en_i == Off |-> ##2 dft_jtag_i == '0)

endmodule : pinmux_strap_sampling
