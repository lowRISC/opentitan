// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
//
module tb;
  // dep packages
  import uvm_pkg::*;
  import dv_utils_pkg::*;
  import rom_ctrl_env_pkg::*;
  import rom_ctrl_test_pkg::*;
  import rom_ctrl_bkdr_util_pkg::rom_ctrl_bkdr_util;

  // macro includes
  `include "uvm_macros.svh"
  `include "dv_macros.svh"
  // Describes the layout of the ROM memory array of whichever prim_rom implementation is mapped in
  // for this build.
  `include "rom_ctrl_bkdr_util_hier.svh"

  wire                        clk, rst_n;
  bit                         digest_cal_done;
  wire kmac_pkg::app_rsp_t    kmac_data_in;
  wire kmac_pkg::app_req_t    kmac_data_out;
  rom_ctrl_pkg::pwrmgr_data_t pwrmgr_data;
  rom_ctrl_pkg::keymgr_data_t keymgr_data;
  logic                       after_kmac_handshake;
  wire tlul_pkg::tl_h2d_t     rom_tl_h2d, regs_tl_h2d;
  wire tlul_pkg::tl_d2h_t     rom_tl_d2h, regs_tl_d2h;

  // interfaces
  clk_rst_if clk_rst_if(.clk(clk), .rst_n(rst_n));
  clk_rst_if rom_clk_rst_if(.clk(), .rst_n()); // dummy clk_rst_vif for second RAL
  tl_if rom_tl_if (
    .clk  (clk),
    .rst_n(rst_n),
    .h2d  (rom_tl_h2d),
    .d2h  (rom_tl_d2h)
  );
  tl_if regs_tl_if (
    .clk  (clk),
    .rst_n(rst_n),
    .h2d  (regs_tl_h2d),
    .d2h  (regs_tl_d2h)
  );
  kmac_app_if kmac_app_if(.clk_i(clk), .rst_ni(rst_n), .req (kmac_data_out), .rsp (kmac_data_in));

  `DV_ALERT_IF_CONNECT()

  // dut
  rom_ctrl #(
    .RndCnstScrNonce      (RND_CNST_SCR_NONCE),
    .RndCnstScrKey        (RND_CNST_SCR_KEY),
    // ROM size in bytes
    .MemSizeRom           (ROM_SIZE_BYTES)
   ) dut (
    .clk_i                (clk),
    .rst_ni               (rst_n),

    .rom_cfg_i            (prim_rom_pkg::ROM_CFG_REQ_DEFAULT),
    .rom_cfg_o            (),

    .rom_tl_i             (rom_tl_h2d),
    .rom_tl_o             (rom_tl_d2h),

    .regs_tl_i            (regs_tl_h2d),
    .regs_tl_o            (regs_tl_d2h),

    .alert_rx_i           (alert_rx),
    .alert_tx_o           (alert_tx),

    .pwrmgr_data_o        (pwrmgr_data),
    .keymgr_data_o        (keymgr_data),

    .kmac_data_i          (kmac_data_in),
    .kmac_data_o          (kmac_data_out)
  );

  // Bind rom_ctrl_bound_if next to rom_ctrl_if. This is parameterised and able to access more of
  // the internals of the design (without needing to parameterise the environment).
  bind dut
    rom_ctrl_bound_if #(.Bound(1), .SecDisableScrambling(SecDisableScrambling))
    u_bound_if (.clk_i, .rst_ni);

  // Bind a rom_ctrl_fsm_if into the fsm module (allowing DV to get its internal values and
  // parameters)
  bind dut.gen_fsm_scramble_enabled.u_checker_fsm
     rom_ctrl_fsm_bound_if #(.Bound(1), .TopCount(TopCount))
     u_bound_if (.clk_i, .rst_ni);

  // Bind a rom_ctrl_compare_bound_if into the compare module, which will be able to access
  // internal design signals and parameters. It will instantiate a (non-parameterised)
  // rom_ctrl_compare_if inside it, which can be passed to the environment.
  bind dut.gen_fsm_scramble_enabled.u_checker_fsm.u_compare
    rom_ctrl_compare_bound_if #(.Bound(1),
                                .StateWidth($bits(Waiting)), .Waiting (Waiting), .Done (Done),
                                .AW (AW), .LastAddr (LastAddr))
       u_bound_if (
         .clk_i     (clk_i),
         .rst_ni    (rst_ni),
         .addr_q_i  (addr_q),
         .state_q_i (state_q),
         .state_d_i (state_d)
       );

  // Instantiate the memory backdoor util instance.
  //
  // `ROM_CTRL_MEM_HIER` is the `prim_rom` instance, not the memory array: the ROM may be composed
  // of several arrays (one per tile), so depth and width are derived from one tile and scaled by
  // the number of tiles.
  `define ROM_CTRL_MEM_HIER \
    tb.dut.gen_rom_scramble_enabled.u_rom.u_rom.u_prim_rom
  `define ROM_CTRL_MEM_TILE_HIER `ROM_CTRL_MEM_HIER.`ROM_MEM_TILE_PATH

  initial begin
    rom_ctrl_bkdr_util m_rom_ctrl_bkdr_util;
    m_rom_ctrl_bkdr_util = new(.name  ("rom_ctrl_bkdr_util"),
                               .path  (`ROM_MEM_BKDR_PATH(`ROM_CTRL_MEM_HIER)),
                               .depth (`ROM_MEM_NUM_TILES *
                                       $size(`ROM_CTRL_MEM_TILE_HIER)),
                               .n_bits(`ROM_MEM_NUM_TILES *
                                       $bits(`ROM_CTRL_MEM_TILE_HIER)),
                               .err_detection_scheme(mem_bkdr_util_pkg::EccInv_39_32),
                               .key(dut.RndCnstScrKey), .nonce(dut.RndCnstScrNonce),
                               .tiling_path(`ROM_MEM_TILING_PATH),
                               .tiling_suffix_fmt_str(`ROM_MEM_TILING_FMT),
                               .tile_depth($size(`ROM_CTRL_MEM_TILE_HIER)));

    // drive clk and rst_n from clk_if
    clk_rst_if.set_active();
    rom_clk_rst_if.set_active();
    uvm_config_db#(virtual clk_rst_if)::set(null, "*.env", "clk_rst_vif", clk_rst_if);
    uvm_config_db#(virtual clk_rst_if)::set(null,
        "*.env", "clk_rst_vif_rom_ctrl_prim_reg_block", rom_clk_rst_if);
    uvm_config_db#(virtual tl_if)::set(null,
        "*.env.m_tl_agent_rom_ctrl_prim_reg_block*", "vif", rom_tl_if);
    uvm_config_db#(virtual tl_if)::set(null,
        "*.env.m_tl_agent_rom_ctrl_regs_reg_block*", "vif", regs_tl_if);
    uvm_config_db#(rom_ctrl_bkdr_util)::set(null, "*.env", "rom_ctrl_bkdr_util",
        m_rom_ctrl_bkdr_util);
    uvm_config_db#(virtual kmac_app_if)::set(null, "*.env.m_kmac_agent*", "vif", kmac_app_if);
    uvm_config_db#(rom_ctrl_vif)::set(null, "*.env", "rom_ctrl_vif",
                                      dut.u_bound_if.gen_bound.u_rom_ctrl_if);
    uvm_config_db#(virtual rom_ctrl_fsm_if)::set(
        null, "*.env", "rom_ctrl_fsm_vif",
        dut.gen_fsm_scramble_enabled.u_checker_fsm.u_bound_if.gen_bound.u_fsm_if);
    uvm_config_db#(virtual rom_ctrl_compare_if)::set(
        null, "*.env", "rom_ctrl_compare_vif",
        dut.gen_fsm_scramble_enabled.u_checker_fsm.u_compare.u_bound_if.gen_bound.u_compare_if);

    // Pass a flag that tells the environment that we haven't built rom_ctrl without its integrity
    // check FSM.
    uvm_config_db#(bit)::set(null, "*.env", "integrity_check_disabled", 0);

    $timeformat(-12, 0, " ps", 12);
    run_test();
  end
  // Only get one KMAC response
  `ASSERT(JustOneKmacResponse_A,
          kmac_data_in.rsp_valid |=> always !kmac_data_in.rsp_valid, clk, rst_n)
  // Once we signal done to pwrmgr, the done signal stays high and the good signal stays stable.
  `ASSERT(PwrmgrDoneOneWay_A,
          $rose(pwrmgr_data.done == prim_mubi_pkg::MuBi4True) |=> always $stable(pwrmgr_data),
          clk, rst_n)
  // Don't send any KMAC requests once we've had the response
  `ASSERT(KmacNotOutAfterIn_A,
          kmac_data_in.rsp_valid |=> always !kmac_data_out.req_valid,
          clk, rst_n)
  always_comb begin
    if (!rst_n) after_kmac_handshake = 0;
    else if (kmac_data_in.rsp_valid) after_kmac_handshake = 1;
  end
  // We see a response from KMAC before we assert that we're done to pwrmgr
  `ASSERT(KmacResponseBeforePwmgrDone_A,
          pwrmgr_data.done != prim_mubi_pkg::MuBi4False |-> after_kmac_handshake,
          clk, rst_n)
  `undef ROM_CTRL_MEM_TILE_HIER
  `undef ROM_CTRL_MEM_HIER

endmodule
