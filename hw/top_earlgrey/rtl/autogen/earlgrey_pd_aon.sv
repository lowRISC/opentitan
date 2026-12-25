// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
//
// ------------------- W A R N I N G: A U T O - G E N E R A T E D   C O D E !! -------------------//
// PLEASE DO NOT HAND-EDIT THIS FILE. IT HAS BEEN AUTO-GENERATED WITH THE FOLLOWING COMMAND:
//
// util/topgen.py -t hw/top_earlgrey/data/top_earlgrey.hjson
//                -o hw/top_earlgrey/

`include "prim_assert.sv"

module earlgrey_pd_aon #(
  // TODO Manual parameters for pwrmgr
  parameter int AlertHandlerEscNumSeverities = 4,
  parameter int AlertHandlerEscPingCountWidth = 16,
  // Auto-inferred parameters
  // parameters for rstmgr
  parameter bit SecRstmgrCheck = 1'b1,
  parameter int SecRstmgrMaxSyncDelay = 2,
  // parameters for pinmux
  parameter bit SecPinmuxVolatileRawUnlockEn = top_pkg::SecVolatileRawUnlockEn,
  parameter pinmux_pkg::target_cfg_t PinmuxTargetCfg = pinmux_pkg::DefaultTargetCfg,
  // parameters for ast
  parameter int unsigned AstUsbCalibWidth = 20,
  parameter int unsigned AstPad2AstInWidth = 8,
  // parameters for sram_ctrl_ret
  parameter int SramCtrlRetInstSize = 8192,
  parameter int SramCtrlRetNumRamInst = 1,
  parameter bit SramCtrlRetInstrExec = 0,
  parameter int SramCtrlRetNumPrinceRoundsHalf = 3,
  parameter int SramCtrlRetNumAddrScrRounds = 2,
  parameter bit SramCtrlRetEccCorrection = 0,
  parameter bit SecSramCtrlRetZeroInit = 0
) (
  // Inter-module Signal External type
  output logic       ast_rram_power_down_h_o,
  output logic       ast_rram_disable_o,
  input  prim_mubi_pkg::mubi4_t       ast_init_done_i,
  output prim_esc_pkg::esc_rx_t       alert_handler_esc_rx_o,
  input  prim_esc_pkg::esc_tx_t       alert_handler_esc_tx_i,
  output logic       aon_timer_nmi_wdog_timer_bark_o,
  output otp_ctrl_pkg::sram_otp_key_req_t       otp_ctrl_sram_otp_key_req_o,
  input  otp_ctrl_pkg::sram_otp_key_rsp_t       otp_ctrl_sram_otp_key_rsp_i,
  input  pwrmgr_pkg::pwr_nvm_t       pwrmgr_pwr_nvm_i,
  output pwrmgr_pkg::pwr_otp_req_t       pwrmgr_pwr_otp_req_o,
  input  pwrmgr_pkg::pwr_otp_rsp_t       pwrmgr_pwr_otp_rsp_i,
  output lc_ctrl_pkg::pwr_lc_req_t       pwrmgr_pwr_lc_req_o,
  input  lc_ctrl_pkg::pwr_lc_rsp_t       pwrmgr_pwr_lc_rsp_i,
  output lc_ctrl_pkg::lc_tx_t       pwrmgr_fetch_en_o,
  input  rom_ctrl_pkg::pwrmgr_data_t       rom_ctrl_pwrmgr_data_i,
  input  logic       usbdev_usb_dp_pullup_i,
  input  logic       usbdev_usb_dn_pullup_i,
  input  logic       usbdev_usb_aon_suspend_req_i,
  input  logic       usbdev_usb_aon_wake_ack_i,
  output logic       usbdev_usb_aon_bus_not_idle_o,
  output logic       usbdev_usb_aon_bus_reset_o,
  output logic       usbdev_usb_aon_sense_lost_o,
  output logic       pinmux_usbdev_wake_detect_active_o,
  output jtag_pkg::jtag_req_t       pinmux_lc_jtag_req_o,
  input  jtag_pkg::jtag_rsp_t       pinmux_lc_jtag_rsp_i,
  output jtag_pkg::jtag_req_t       pinmux_rv_jtag_req_o,
  input  jtag_pkg::jtag_rsp_t       pinmux_rv_jtag_rsp_i,
  output jtag_pkg::jtag_req_t       pinmux_rram_jtag_req_o,
  input  jtag_pkg::jtag_rsp_t       pinmux_rram_jtag_rsp_i,
  output lc_ctrl_pkg::lc_tx_t       pinmux_pinmux_hw_debug_en_o,
  input  logic       lc_ctrl_strap_en_override_i,
  input  lc_ctrl_pkg::lc_tx_t       lc_ctrl_lc_dft_en_i,
  input  lc_ctrl_pkg::lc_tx_t       lc_ctrl_lc_nvm_debug_en_i,
  input  lc_ctrl_pkg::lc_tx_t       lc_ctrl_lc_hw_debug_clr_i,
  input  lc_ctrl_pkg::lc_tx_t       lc_ctrl_lc_hw_debug_en_i,
  input  lc_ctrl_pkg::lc_tx_t       lc_ctrl_lc_escalate_en_i,
  input  lc_ctrl_pkg::lc_tx_t       lc_ctrl_lc_check_byp_en_i,
  input  rv_core_ibex_pkg::cpu_pwrmgr_t       rv_core_ibex_pwrmgr_i,
  input  logic       rv_dm_ndmreset_req_i,
  input  logic       pwrmgr_wakeups_i,
  input  logic       i3c0_rstdet_enable_i,
  input  i3c_pkg::i3c_rstdet_req_t       i3c0_rstdet_req_i,
  output i3c_pkg::i3c_rstdet_rsp_t       i3c0_rstdet_rsp_o,
  output rstmgr_pkg::intraip_s2p_t       rstmgr_intraip_s2p_o,
  input  rstmgr_pkg::intraip_p2s_t       rstmgr_intraip_p2s_i,
  output clkmgr_pkg::intraip_s2p_t       clkmgr_intraip_s2p_o,
  input  clkmgr_pkg::intraip_p2s_t       clkmgr_intraip_p2s_i,
  output pinmux_pkg::p2s_t       pinmux_p2s_o,
  input  pinmux_pkg::s2p_t       pinmux_s2p_i,
  output ast_intraip_pkg::s2p_t       ast_intraip_s2p_o,
  input  ast_intraip_pkg::p2s_t       ast_intraip_p2s_i,
  input  tlul_pkg::tl_h2d_t       pwrmgr_tl_req_i,
  output tlul_pkg::tl_d2h_t       pwrmgr_tl_rsp_o,
  input  tlul_pkg::tl_h2d_t       pinmux_tl_req_i,
  output tlul_pkg::tl_d2h_t       pinmux_tl_rsp_o,
  input  tlul_pkg::tl_h2d_t       sensor_ctrl_tl_req_i,
  output tlul_pkg::tl_d2h_t       sensor_ctrl_tl_rsp_o,
  input  tlul_pkg::tl_h2d_t       sram_ctrl_ret_regs_tl_req_i,
  output tlul_pkg::tl_d2h_t       sram_ctrl_ret_regs_tl_rsp_o,
  input  tlul_pkg::tl_h2d_t       sram_ctrl_ret_ram_tl_req_i,
  output tlul_pkg::tl_d2h_t       sram_ctrl_ret_ram_tl_rsp_o,
  input  tlul_pkg::tl_h2d_t       aon_timer_tl_req_i,
  output tlul_pkg::tl_d2h_t       aon_timer_tl_rsp_o,
  input  tlul_pkg::tl_h2d_t       sysrst_ctrl_tl_req_i,
  output tlul_pkg::tl_d2h_t       sysrst_ctrl_tl_rsp_o,
  input  tlul_pkg::tl_h2d_t       adc_ctrl_tl_req_i,
  output tlul_pkg::tl_d2h_t       adc_ctrl_tl_rsp_o,
  input  logic       manual_in_por_n_i,
  input  logic       manual_in_pora_n_i,
  output prim_mubi_pkg::mubi4_t       scanmode_o,
  output logic       scan_en_o,
  output logic       scan_rst_n_o,
  output logic [AstUsbCalibWidth-1:0] usb_io_pu_cal_o,
  input  logic [AstPad2AstInWidth-1:0] padmux2ast_i,
  input  ast_pkg::ast_vx_supp_t       ast_vx_supp_i,
  input  ast_pkg::ast_obs_bus_t       ast_obs_i,
  input  ast_pkg::awire_t       ast_adc_a0_a_i,
  input  ast_pkg::awire_t       ast_adc_a1_a_i,
  input  ast_pkg::awire_t       pad2ast_t0_a_i,
  output ast_pkg::awire_t       ast2pad_t1_a_o,
  output ast_pkg::ast_pwst_t       ast_pwst_h_o,
  input  logic       dft_hold_tap_sel_i,
  output logic       usb_dp_pullup_en_o,
  output logic       usb_dn_pullup_en_o,
  output prim_pad_wrapper_pkg::pad_attr_t [3:0] sensor_ctrl_manual_pad_attr_o,

  // Multiplexed I/O
  input  logic [pinmux_reg_pkg::NMioPads-1:0] mio_in_i,
  output logic [pinmux_reg_pkg::NMioPads-1:0] mio_out_o,
  output logic [pinmux_reg_pkg::NMioPads-1:0] mio_oe_o,

  // Dedicated I/O
  input  logic [pinmux_reg_pkg::NDioPads-1:0] dio_in_i,
  output logic [pinmux_reg_pkg::NDioPads-1:0] dio_out_o,
  output logic [pinmux_reg_pkg::NDioPads-1:0] dio_oe_o,

  // Pad attributes to padring
  output prim_pad_wrapper_pkg::pad_attr_t [pinmux_reg_pkg::NMioPads-1:0] mio_attr_o,
  output prim_pad_wrapper_pkg::pad_attr_t [pinmux_reg_pkg::NDioPads-1:0] dio_attr_o,

  // Interrupts to PLIC rv_plic in power domain Main
  output logic [6:0] intr_vector_o,

  // Alerts to power domain Main
  input  prim_alert_pkg::alert_rx_t [7:0] alert_rx_i,
  output prim_alert_pkg::alert_tx_t [7:0] alert_tx_o,



  // Unmanaged external clocks
  input                        clk_ast_ext_i,
  input prim_mubi_pkg::mubi4_t cg_en_ast_ext_i

);

  import top_earlgrey_pkg::*;
  // Compile-time random constants
  import top_earlgrey_rnd_cnst_pkg::*;

  // Local Parameters
  // local parameters for ast
  localparam int unsigned AstAst2PadOutWidth = 8;
  // local parameters for sram_ctrl_ret
  localparam int SramCtrlRetOutstanding = 2;

  // Signals
  logic  [pinmux_reg_pkg::NMioPeriphIn-1:0] mio_to_periph;
  logic [pinmux_reg_pkg::NMioPeriphOut-1:0] periph_to_mio;
  logic [pinmux_reg_pkg::NMioPeriphOut-1:0] periph_to_mio_oe;
  logic      [pinmux_reg_pkg::NDioPads-1:0] dio_to_periph;
  logic      [pinmux_reg_pkg::NDioPads-1:0] periph_to_dio;
  logic      [pinmux_reg_pkg::NDioPads-1:0] periph_to_dio_oe;
  // i3c0
  logic        cio_i3c0_rstdet_scl_p2d;
  logic        cio_i3c0_rstdet_sda_p2d;
  // pwrmgr
  // rstmgr
  // clkmgr
  // sysrst_ctrl
  logic        cio_sysrst_ctrl_ac_present_p2d;
  logic        cio_sysrst_ctrl_key0_in_p2d;
  logic        cio_sysrst_ctrl_key1_in_p2d;
  logic        cio_sysrst_ctrl_key2_in_p2d;
  logic        cio_sysrst_ctrl_pwrb_in_p2d;
  logic        cio_sysrst_ctrl_lid_open_p2d;
  logic        cio_sysrst_ctrl_ec_rst_l_p2d;
  logic        cio_sysrst_ctrl_flash_wp_l_p2d;
  logic        cio_sysrst_ctrl_bat_disable_d2p;
  logic        cio_sysrst_ctrl_bat_disable_en_d2p;
  logic        cio_sysrst_ctrl_key0_out_d2p;
  logic        cio_sysrst_ctrl_key0_out_en_d2p;
  logic        cio_sysrst_ctrl_key1_out_d2p;
  logic        cio_sysrst_ctrl_key1_out_en_d2p;
  logic        cio_sysrst_ctrl_key2_out_d2p;
  logic        cio_sysrst_ctrl_key2_out_en_d2p;
  logic        cio_sysrst_ctrl_pwrb_out_d2p;
  logic        cio_sysrst_ctrl_pwrb_out_en_d2p;
  logic        cio_sysrst_ctrl_z3_wakeup_d2p;
  logic        cio_sysrst_ctrl_z3_wakeup_en_d2p;
  logic        cio_sysrst_ctrl_ec_rst_l_d2p;
  logic        cio_sysrst_ctrl_ec_rst_l_en_d2p;
  logic        cio_sysrst_ctrl_flash_wp_l_d2p;
  logic        cio_sysrst_ctrl_flash_wp_l_en_d2p;
  // adc_ctrl
  // pinmux
  // aon_timer
  // ast
  // sensor_ctrl
  logic [7:0]  cio_sensor_ctrl_ast_debug_out_d2p;
  logic [7:0]  cio_sensor_ctrl_ast_debug_out_en_d2p;
  // sram_ctrl_ret


  // Interrupt source list
  logic intr_pwrmgr_wakeup;
  logic intr_sysrst_ctrl_event_detected;
  logic intr_adc_ctrl_match_pending;
  logic intr_aon_timer_wkup_timer_expired;
  logic intr_aon_timer_wdog_timer_bark;
  logic intr_sensor_ctrl_io_status_change;
  logic intr_sensor_ctrl_ast_status_change;

  // Alert list


  // Define inter-module signals
  ast_pkg::adc_ast_req_t       ast_adc_req;
  ast_pkg::adc_ast_rsp_t       ast_adc_rsp;
  clkmgr_pkg::clkmgr_out_secondary_t       ast_sns_clks;
  rstmgr_pkg::rstmgr_out_secondary_t       ast_sns_rsts;
  logic [AstAst2PadOutWidth-1:0] ast_ast2padmux;
  ast_pkg::ast_status_t       ast_io_pwr_st;
  logic       ast_temp_heat_warn;
  logic       ast_temp_cool_warn;
  pinmux_pkg::dft_strap_test_req_t       pinmux_dft_strap_test;
  ast_pkg::ast_alert_req_t       sensor_ctrl_ast_alert_req;
  ast_pkg::ast_alert_rsp_t       sensor_ctrl_ast_alert_rsp;
  pwrmgr_pkg::pwr_ast_req_t       pwrmgr_pwr_ast_req;
  pwrmgr_pkg::pwr_ast_rsp_t       pwrmgr_pwr_ast_rsp;
  pwrmgr_pkg::pwr_rst_req_t       pwrmgr_pwr_rst_req;
  pwrmgr_pkg::pwr_rst_rsp_t       pwrmgr_pwr_rst_rsp;
  pwrmgr_pkg::pwr_clk_req_t       pwrmgr_pwr_clk_req;
  pwrmgr_pkg::pwr_clk_rsp_t       pwrmgr_pwr_clk_rsp;
  logic       pwrmgr_main_pd_aon_clk_en;
  logic       pwrmgr_strap;
  logic       pwrmgr_low_power;
  prim_mubi_pkg::mubi4_t       rstmgr_sw_rst_req;
  logic [1:0] rstmgr_por_n;
  logic [7:0] pwrmgr_wakeups;
  logic [1:0] pwrmgr_rstreqs;
  clkmgr_pkg::clkmgr_out_secondary_t       clkmgr_clocks_secondary;
  logic       ast_clk_src_aon;
  ast_pkg::ast_mem_cfg_secondary_req_t       ast_mem_cfg_req;
  ast_pkg::ast_mem_cfg_secondary_rsp_t       ast_mem_cfg_rsp;
  prim_ram_1p_pkg::ram_1p_cfg_req_t [SramCtrlRetNumRamInst-1:0] sram_ctrl_ret_ram_cfg_req;
  prim_ram_1p_pkg::ram_1p_cfg_rsp_t [SramCtrlRetNumRamInst-1:0] sram_ctrl_ret_ram_cfg_rsp;
  rstmgr_pkg::rstmgr_out_secondary_t       rstmgr_resets_secondary;
  jtag_pkg::jtag_req_t       pinmux_dft_jtag_req;
  jtag_pkg::jtag_rsp_t       pinmux_dft_jtag_rsp;

  // Create mixed connections to ports
  assign pwrmgr_wakeups[1] = pwrmgr_wakeups_i;



  // Instantiation of IPs
  i3c_part_secondary u_i3c0_part_secondary (
    // Clock and reset connections
    .clk_aon_i(clkmgr_clocks_secondary.clk_aon_peri),
    .rst_aon_ni(rstmgr_resets_secondary.rst_lc_aon_n),


    // CIO inputs
    .cio_rstdet_scl_i   (cio_i3c0_rstdet_scl_p2d),
    .cio_rstdet_sda_i   (cio_i3c0_rstdet_sda_p2d),

    // Inter-module signals
    .rstdet_enable_i(i3c0_rstdet_enable_i),
    .rstdet_i(i3c0_rstdet_req_i),
    .rstdet_o(i3c0_rstdet_rsp_o),
    .rstdet_wkup_req_o(pwrmgr_wakeups[0]),
    .rstdet_target_rst_o()
  );

  pwrmgr #(
    .AlertAsyncOn(alert_handler_reg_pkg::AsyncOn[24]),
    .AlertSkewCycles(top_pkg::AlertSkewCycles),
    .EscNumSeverities(AlertHandlerEscNumSeverities),
    .EscPingCountWidth(AlertHandlerEscPingCountWidth)
  ) u_pwrmgr (
    // Clock and reset connections
    .clk_i(clkmgr_clocks_secondary.clk_io_div4_powerup),
    .clk_slow_i(clkmgr_clocks_secondary.clk_aon_powerup),
    .clk_lc_i(clkmgr_clocks_secondary.clk_io_div4_powerup),
    .clk_esc_i(clkmgr_clocks_secondary.clk_io_div4_secure),
    .rst_ni(rstmgr_resets_secondary.rst_por_io_div4_n),
    .rst_main_ni(rstmgr_resets_secondary.rst_por_aon_n[rstmgr_pkg::DomainMainSel]),
    .rst_lc_ni(rstmgr_resets_secondary.rst_lc_io_div4_n[rstmgr_pkg::DomainAonSel]),
    .rst_esc_ni(rstmgr_resets_secondary.rst_lc_io_div4_n[rstmgr_pkg::DomainMainSel]),
    .rst_slow_ni(rstmgr_resets_secondary.rst_por_aon_n[rstmgr_pkg::DomainAonSel]),

    // Interrupts
    .intr_wakeup_o(intr_pwrmgr_wakeup),

    // alert_handler[24]: fatal_fault
    .alert_tx_o(alert_tx_o[0]),
    .alert_rx_i(alert_rx_i[0]),

    // Inter-module signals
    .pwr_ast_o(pwrmgr_pwr_ast_req),
    .pwr_ast_i(pwrmgr_pwr_ast_rsp),
    .pwr_rst_o(pwrmgr_pwr_rst_req),
    .pwr_rst_i(pwrmgr_pwr_rst_rsp),
    .pwr_clk_o(pwrmgr_pwr_clk_req),
    .pwr_clk_i(pwrmgr_pwr_clk_rsp),
    .pwr_otp_o(pwrmgr_pwr_otp_req_o),
    .pwr_otp_i(pwrmgr_pwr_otp_rsp_i),
    .pwr_lc_o(pwrmgr_pwr_lc_req_o),
    .pwr_lc_i(pwrmgr_pwr_lc_rsp_i),
    .pwr_nvm_i(pwrmgr_pwr_nvm_i),
    .esc_rst_tx_i(alert_handler_esc_tx_i),
    .esc_rst_rx_o(alert_handler_esc_rx_o),
    .pwr_cpu_i(rv_core_ibex_pwrmgr_i),
    .wakeups_i(pwrmgr_wakeups),
    .rstreqs_i(pwrmgr_rstreqs),
    .ndmreset_req_i(rv_dm_ndmreset_req_i),
    .strap_o(pwrmgr_strap),
    .low_power_o(pwrmgr_low_power),
    .main_pd_aon_clk_en_o(pwrmgr_main_pd_aon_clk_en),
    .rom_ctrl_i(rom_ctrl_pwrmgr_data_i),
    .fetch_en_o(pwrmgr_fetch_en_o),
    .lc_dft_en_i(lc_ctrl_lc_dft_en_i),
    .lc_hw_debug_en_i(lc_ctrl_lc_hw_debug_en_i),
    .sw_rst_req_i(rstmgr_sw_rst_req),
    .tl_i(pwrmgr_tl_req_i),
    .tl_o(pwrmgr_tl_rsp_o)
  );

  rstmgr_part_secondary #(
    .SecCheck(SecRstmgrCheck),
    .SecMaxSyncDelay(SecRstmgrMaxSyncDelay)
  ) u_rstmgr_part_secondary (
    // Clock and reset connections
    .clk_aon_i(clkmgr_clocks_secondary.clk_aon_powerup),
    .rst_aon_ni(rstmgr_resets_secondary.rst_por_aon_n[rstmgr_pkg::DomainAonSel]),

    // DFT/scan connections
    .scanmode_i(scanmode_o),
    .scan_rst_ni(scan_rst_n_o),


    // Inter-module signals
    .por_n_i(rstmgr_por_n),
    .pwr_i(pwrmgr_pwr_rst_req),
    .pwr_o(pwrmgr_pwr_rst_rsp),
    .resets_secondary_o(rstmgr_resets_secondary),
    .sw_rst_req_o(rstmgr_sw_rst_req),
    .intraip_s2p_o(rstmgr_intraip_s2p_o),
    .intraip_p2s_i(rstmgr_intraip_p2s_i)
  );

  clkmgr_part_secondary u_clkmgr_part_secondary (
    // Clock and reset connections
    .clk_aon_i(ast_clk_src_aon),
    .rst_aon_ni(rstmgr_resets_secondary.rst_lc_aon_n),

    // DFT/scan connections
    .scanmode_i(scanmode_o),


    // Inter-module signals
    .clocks_secondary_o(clkmgr_clocks_secondary),
    .main_pd_aon_clk_en_i(pwrmgr_main_pd_aon_clk_en),
    .intraip_s2p_o(clkmgr_intraip_s2p_o),
    .intraip_p2s_i(clkmgr_intraip_p2s_i),
    .pwr_i(pwrmgr_pwr_clk_req),
    .pwr_o(pwrmgr_pwr_clk_rsp)
  );

  sysrst_ctrl #(
    .AlertAsyncOn(alert_handler_reg_pkg::AsyncOn[29]),
    .AlertSkewCycles(top_pkg::AlertSkewCycles)
  ) u_sysrst_ctrl (
    // Clock and reset connections
    .clk_i(clkmgr_clocks_secondary.clk_io_div4_secure),
    .clk_aon_i(clkmgr_clocks_secondary.clk_aon_secure),
    .rst_ni(rstmgr_resets_secondary.rst_lc_io_div4_n[rstmgr_pkg::DomainAonSel]),
    .rst_aon_ni(rstmgr_resets_secondary.rst_lc_aon_n),

    // Interrupts
    .intr_event_detected_o(intr_sysrst_ctrl_event_detected),

    // alert_handler[29]: fatal_fault
    .alert_tx_o(alert_tx_o[1]),
    .alert_rx_i(alert_rx_i[1]),

    // CIO inputs
    .cio_ac_present_i    (cio_sysrst_ctrl_ac_present_p2d),
    .cio_key0_in_i       (cio_sysrst_ctrl_key0_in_p2d),
    .cio_key1_in_i       (cio_sysrst_ctrl_key1_in_p2d),
    .cio_key2_in_i       (cio_sysrst_ctrl_key2_in_p2d),
    .cio_pwrb_in_i       (cio_sysrst_ctrl_pwrb_in_p2d),
    .cio_lid_open_i      (cio_sysrst_ctrl_lid_open_p2d),
    .cio_ec_rst_l_i      (cio_sysrst_ctrl_ec_rst_l_p2d),
    .cio_flash_wp_l_i    (cio_sysrst_ctrl_flash_wp_l_p2d),

    // CIO outputs
    .cio_bat_disable_o   (cio_sysrst_ctrl_bat_disable_d2p),
    .cio_bat_disable_en_o(cio_sysrst_ctrl_bat_disable_en_d2p),
    .cio_key0_out_o      (cio_sysrst_ctrl_key0_out_d2p),
    .cio_key0_out_en_o   (cio_sysrst_ctrl_key0_out_en_d2p),
    .cio_key1_out_o      (cio_sysrst_ctrl_key1_out_d2p),
    .cio_key1_out_en_o   (cio_sysrst_ctrl_key1_out_en_d2p),
    .cio_key2_out_o      (cio_sysrst_ctrl_key2_out_d2p),
    .cio_key2_out_en_o   (cio_sysrst_ctrl_key2_out_en_d2p),
    .cio_pwrb_out_o      (cio_sysrst_ctrl_pwrb_out_d2p),
    .cio_pwrb_out_en_o   (cio_sysrst_ctrl_pwrb_out_en_d2p),
    .cio_z3_wakeup_o     (cio_sysrst_ctrl_z3_wakeup_d2p),
    .cio_z3_wakeup_en_o  (cio_sysrst_ctrl_z3_wakeup_en_d2p),
    .cio_ec_rst_l_o      (cio_sysrst_ctrl_ec_rst_l_d2p),
    .cio_ec_rst_l_en_o   (cio_sysrst_ctrl_ec_rst_l_en_d2p),
    .cio_flash_wp_l_o    (cio_sysrst_ctrl_flash_wp_l_d2p),
    .cio_flash_wp_l_en_o (cio_sysrst_ctrl_flash_wp_l_en_d2p),

    // Inter-module signals
    .wkup_req_o(pwrmgr_wakeups[2]),
    .rst_req_o(pwrmgr_rstreqs[0]),
    .tl_i(sysrst_ctrl_tl_req_i),
    .tl_o(sysrst_ctrl_tl_rsp_o)
  );

  adc_ctrl #(
    .AlertAsyncOn(alert_handler_reg_pkg::AsyncOn[30]),
    .AlertSkewCycles(top_pkg::AlertSkewCycles)
  ) u_adc_ctrl (
    // Clock and reset connections
    .clk_i(clkmgr_clocks_secondary.clk_io_div4_peri),
    .clk_aon_i(clkmgr_clocks_secondary.clk_aon_peri),
    .rst_ni(rstmgr_resets_secondary.rst_lc_io_div4_n[rstmgr_pkg::DomainAonSel]),
    .rst_aon_ni(rstmgr_resets_secondary.rst_lc_aon_n),

    // Interrupts
    .intr_match_pending_o(intr_adc_ctrl_match_pending),

    // alert_handler[30]: fatal_fault
    .alert_tx_o(alert_tx_o[2]),
    .alert_rx_i(alert_rx_i[2]),

    // Inter-module signals
    .adc_o(ast_adc_req),
    .adc_i(ast_adc_rsp),
    .wkup_req_o(pwrmgr_wakeups[3]),
    .tl_i(adc_ctrl_tl_req_i),
    .tl_o(adc_ctrl_tl_rsp_o)
  );

  pinmux_part_primary #(
    .AlertAsyncOn(alert_handler_reg_pkg::AsyncOn[31]),
    .AlertSkewCycles(top_pkg::AlertSkewCycles),
    .SecVolatileRawUnlockEn(SecPinmuxVolatileRawUnlockEn),
    .TargetCfg(PinmuxTargetCfg)
  ) u_pinmux_part_primary (
    // Clock and reset connections
    .clk_i(clkmgr_clocks_secondary.clk_io_div4_powerup),
    .clk_aon_i(clkmgr_clocks_secondary.clk_aon_powerup),
    .rst_ni(rstmgr_resets_secondary.rst_lc_io_div4_n[rstmgr_pkg::DomainAonSel]),
    .rst_aon_ni(rstmgr_resets_secondary.rst_lc_aon_n),
    .rst_sys_ni(rstmgr_resets_secondary.rst_sys_io_div4_n),

    // DFT/scan connections
    .scanmode_i(scanmode_o),

    // alert_handler[31]: fatal_fault
    .alert_tx_o(alert_tx_o[3]),
    .alert_rx_i(alert_rx_i[3]),

    // Inter-module signals
    .lc_hw_debug_clr_i(lc_ctrl_lc_hw_debug_clr_i),
    .lc_hw_debug_en_i(lc_ctrl_lc_hw_debug_en_i),
    .lc_dft_en_i(lc_ctrl_lc_dft_en_i),
    .lc_nvm_debug_en_i(lc_ctrl_lc_nvm_debug_en_i),
    .lc_escalate_en_i(lc_ctrl_lc_escalate_en_i),
    .lc_check_byp_en_i(lc_ctrl_lc_check_byp_en_i),
    .pinmux_hw_debug_en_o(pinmux_pinmux_hw_debug_en_o),
    .lc_jtag_o(pinmux_lc_jtag_req_o),
    .lc_jtag_i(pinmux_lc_jtag_rsp_i),
    .rv_jtag_o(pinmux_rv_jtag_req_o),
    .rv_jtag_i(pinmux_rv_jtag_rsp_i),
    .dft_jtag_o(pinmux_dft_jtag_req),
    .dft_jtag_i(pinmux_dft_jtag_rsp),
    .rram_jtag_o(pinmux_rram_jtag_req_o),
    .rram_jtag_i(pinmux_rram_jtag_rsp_i),
    .dft_strap_test_o(pinmux_dft_strap_test),
    .dft_hold_tap_sel_i(dft_hold_tap_sel_i),
    .sleep_en_i(pwrmgr_low_power),
    .strap_en_i(pwrmgr_strap),
    .strap_en_override_i(lc_ctrl_strap_en_override_i),
    .pin_wkup_req_o(pwrmgr_wakeups[4]),
    .usbdev_dppullup_en_i(usbdev_usb_dp_pullup_i),
    .usbdev_dnpullup_en_i(usbdev_usb_dn_pullup_i),
    .usb_dppullup_en_o(usb_dp_pullup_en_o),
    .usb_dnpullup_en_o(usb_dn_pullup_en_o),
    .usb_wkup_req_o(pwrmgr_wakeups[5]),
    .usbdev_suspend_req_i(usbdev_usb_aon_suspend_req_i),
    .usbdev_wake_ack_i(usbdev_usb_aon_wake_ack_i),
    .usbdev_bus_not_idle_o(usbdev_usb_aon_bus_not_idle_o),
    .usbdev_bus_reset_o(usbdev_usb_aon_bus_reset_o),
    .usbdev_sense_lost_o(usbdev_usb_aon_sense_lost_o),
    .usbdev_wake_detect_active_o(pinmux_usbdev_wake_detect_active_o),
    .periph_to_mio_i(periph_to_mio),
    .periph_to_mio_oe_i(periph_to_mio_oe),
    .mio_to_periph_o(mio_to_periph),
    .periph_to_dio_i(periph_to_dio),
    .periph_to_dio_oe_i(periph_to_dio_oe),
    .dio_to_periph_o(dio_to_periph),
    .mio_attr_o(mio_attr_o),
    .mio_out_o(mio_out_o),
    .mio_oe_o(mio_oe_o),
    .mio_in_i(mio_in_i),
    .dio_attr_o(dio_attr_o),
    .dio_out_o(dio_out_o),
    .dio_oe_o(dio_oe_o),
    .dio_in_i(dio_in_i),
    .p2s_o(pinmux_p2s_o),
    .s2p_i(pinmux_s2p_i),
    .tl_i(pinmux_tl_req_i),
    .tl_o(pinmux_tl_rsp_o)
  );

  aon_timer #(
    .AlertAsyncOn(alert_handler_reg_pkg::AsyncOn[32]),
    .AlertSkewCycles(top_pkg::AlertSkewCycles)
  ) u_aon_timer (
    // Clock and reset connections
    .clk_i(clkmgr_clocks_secondary.clk_io_div4_timers),
    .clk_aon_i(clkmgr_clocks_secondary.clk_aon_timers),
    .rst_ni(rstmgr_resets_secondary.rst_lc_io_div4_n[rstmgr_pkg::DomainAonSel]),
    .rst_aon_ni(rstmgr_resets_secondary.rst_lc_aon_n),

    // Interrupts
    .intr_wkup_timer_expired_o(intr_aon_timer_wkup_timer_expired),
    .intr_wdog_timer_bark_o   (intr_aon_timer_wdog_timer_bark),

    // alert_handler[32]: fatal_fault
    .alert_tx_o(alert_tx_o[4]),
    .alert_rx_i(alert_rx_i[4]),

    // Inter-module signals
    .nmi_wdog_timer_bark_o(aon_timer_nmi_wdog_timer_bark_o),
    .wkup_req_o(pwrmgr_wakeups[6]),
    .aon_timer_rst_req_o(pwrmgr_rstreqs[1]),
    .lc_escalate_en_i(lc_ctrl_lc_escalate_en_i),
    .sleep_mode_i(pwrmgr_low_power),
    .racl_policies_i(top_racl_pkg::RACL_POLICY_VEC_DEFAULT),
    .racl_error_o(),
    .tl_i(aon_timer_tl_req_i),
    .tl_o(aon_timer_tl_rsp_o)
  );

  ast_part_secondary #(
    .UsbCalibWidth(AstUsbCalibWidth),
    .Pad2AstInWidth(AstPad2AstInWidth),
    .Ast2PadOutWidth(AstAst2PadOutWidth)
  ) u_ast_part_secondary (
    // Clock and reset connections
    .clk_ast_adc_i(clkmgr_clocks_secondary.clk_aon_peri),
    .clk_ast_alert_i(clkmgr_clocks_secondary.clk_io_div4_secure),
    .clk_ast_ext_i(clk_ast_ext_i),
    .rst_ast_adc_ni(rstmgr_resets_secondary.rst_lc_aon_n),
    .rst_ast_alert_ni(rstmgr_resets_secondary.rst_lc_io_div4_n[rstmgr_pkg::DomainMainSel]),


    // Inter-module signals
    .usb_io_pu_cal_o(usb_io_pu_cal_o),
    .adc_i(ast_adc_req),
    .adc_o(ast_adc_rsp),
    .adc_a0_a_i(ast_adc_a0_a_i),
    .adc_a1_a_i(ast_adc_a1_a_i),
    .pad2ast_t0_a_i(pad2ast_t0_a_i),
    .ast2pad_t1_a_o(ast2pad_t1_a_o),
    .padmux2ast_i(padmux2ast_i),
    .ast2padmux_o(ast_ast2padmux),
    .por_n_i(manual_in_por_n_i),
    .pora_n_i(manual_in_pora_n_i),
    .sns_clks_i(ast_sns_clks),
    .sns_rsts_i(ast_sns_rsts),
    .vx_supp_i(ast_vx_supp_i),
    .ast_pwst_h_o(ast_pwst_h_o),
    .rstmgr_por_n_o(rstmgr_por_n),
    .io_pwr_st_o(ast_io_pwr_st),
    .pwrmgr_i(pwrmgr_pwr_ast_req),
    .pwrmgr_o(pwrmgr_pwr_ast_rsp),
    .rram_power_down_h_o(ast_rram_power_down_h_o),
    .rram_disable_o(ast_rram_disable_o),
    .otp_power_seq_i('0),
    .otp_power_seq_h_o(),
    .clk_src_aon_o(ast_clk_src_aon),
    .alert_o(sensor_ctrl_ast_alert_req),
    .alert_i(sensor_ctrl_ast_alert_rsp),
    .temp_heat_warn_o(ast_temp_heat_warn),
    .temp_cool_warn_o(ast_temp_cool_warn),
    .dft_strap_test_i(pinmux_dft_strap_test),
    .lc_dft_en_i(lc_ctrl_lc_dft_en_i),
    .obs_i(ast_obs_i),
    .obs_ctrl_o(),
    .flash_bist_en_o(),
    .dft_scan_md_o(scanmode_o),
    .scan_shift_en_o(scan_en_o),
    .scan_reset_n_o(scan_rst_n_o),
    .mem_cfg_o(ast_mem_cfg_req),
    .mem_cfg_i(ast_mem_cfg_rsp),
    .intraip_s2p_o(ast_intraip_s2p_o),
    .intraip_p2s_i(ast_intraip_p2s_i)
  );

  sensor_ctrl #(
    .AlertAsyncOn(alert_handler_reg_pkg::AsyncOn[34:33]),
    .AlertSkewCycles(top_pkg::AlertSkewCycles)
  ) u_sensor_ctrl (
    // Clock and reset connections
    .clk_i(clkmgr_clocks_secondary.clk_io_div4_secure),
    .clk_aon_i(clkmgr_clocks_secondary.clk_aon_secure),
    .rst_ni(rstmgr_resets_secondary.rst_lc_io_div4_n[rstmgr_pkg::DomainAonSel]),
    .rst_aon_ni(rstmgr_resets_secondary.rst_lc_aon_n),

    // Interrupts
    .intr_io_status_change_o (intr_sensor_ctrl_io_status_change),
    .intr_ast_status_change_o(intr_sensor_ctrl_ast_status_change),

    // alert_handler[33]: recov_alert
    // alert_handler[34]: fatal_alert
    .alert_tx_o(alert_tx_o[6:5]),
    .alert_rx_i(alert_rx_i[6:5]),

    // CIO outputs
    .cio_ast_debug_out_o   (cio_sensor_ctrl_ast_debug_out_d2p),
    .cio_ast_debug_out_en_o(cio_sensor_ctrl_ast_debug_out_en_d2p),

    // Inter-module signals
    .ast_alert_i(sensor_ctrl_ast_alert_req),
    .ast_alert_o(sensor_ctrl_ast_alert_rsp),
    .ast_status_i(ast_io_pwr_st),
    .ast_init_done_i(ast_init_done_i),
    .temp_heat_warn_i(ast_temp_heat_warn),
    .temp_cool_warn_i(ast_temp_cool_warn),
    .ast2pinmux_i(ast_ast2padmux),
    .wkup_req_o(pwrmgr_wakeups[7]),
    .manual_pad_attr_o(sensor_ctrl_manual_pad_attr_o),
    .tl_i(sensor_ctrl_tl_req_i),
    .tl_o(sensor_ctrl_tl_rsp_o)
  );

  sram_ctrl #(
    .AlertAsyncOn(alert_handler_reg_pkg::AsyncOn[35]),
    .AlertSkewCycles(top_pkg::AlertSkewCycles),
    .RndCnstSramKey(RndCnstSramCtrlRetSramKey),
    .RndCnstSramNonce(RndCnstSramCtrlRetSramNonce),
    .RndCnstLfsrSeed(RndCnstSramCtrlRetLfsrSeed),
    .RndCnstLfsrPerm(RndCnstSramCtrlRetLfsrPerm),
    .MemSizeRam(8192),
    .InstSize(SramCtrlRetInstSize),
    .NumRamInst(SramCtrlRetNumRamInst),
    .InstrExec(SramCtrlRetInstrExec),
    .NumPrinceRoundsHalf(SramCtrlRetNumPrinceRoundsHalf),
    .NumAddrScrRounds(SramCtrlRetNumAddrScrRounds),
    .Outstanding(SramCtrlRetOutstanding),
    .EccCorrection(SramCtrlRetEccCorrection),
    .SecZeroInit(SecSramCtrlRetZeroInit)
  ) u_sram_ctrl_ret (
    // Clock and reset connections
    .clk_i(clkmgr_clocks_secondary.clk_io_div4_infra),
    .clk_otp_i(clkmgr_clocks_secondary.clk_io_div4_infra),
    .rst_ni(rstmgr_resets_secondary.rst_lc_io_div4_n[rstmgr_pkg::DomainAonSel]),
    .rst_otp_ni(rstmgr_resets_secondary.rst_lc_io_div4_n[rstmgr_pkg::DomainAonSel]),

    // alert_handler[35]: fatal_error
    .alert_tx_o(alert_tx_o[7]),
    .alert_rx_i(alert_rx_i[7]),

    // RACL policies
    .racl_policy_sel_ranges_ram_i(top_racl_pkg::RACL_RANGE_T_DEFAULT),

    // Inter-module signals
    .sram_otp_key_o(otp_ctrl_sram_otp_key_req_o),
    .sram_otp_key_i(otp_ctrl_sram_otp_key_rsp_i),
    .ram_cfg_i(sram_ctrl_ret_ram_cfg_req),
    .ram_cfg_o(sram_ctrl_ret_ram_cfg_rsp),
    .lc_escalate_en_i(lc_ctrl_lc_escalate_en_i),
    .lc_hw_debug_en_i(lc_ctrl_pkg::Off),
    .otp_en_sram_ifetch_i(prim_mubi_pkg::MuBi8False),
    .racl_policies_i(top_racl_pkg::RACL_POLICY_VEC_DEFAULT),
    .racl_error_o(),
    .sram_rerror_o(),
    .regs_tl_i(sram_ctrl_ret_regs_tl_req_i),
    .regs_tl_o(sram_ctrl_ret_regs_tl_rsp_o),
    .ram_tl_i(sram_ctrl_ret_ram_tl_req_i),
    .ram_tl_o(sram_ctrl_ret_ram_tl_rsp_o)
  );


  // Interrupt vector to PLIC rv_plic in power domain Main
  assign intr_vector_o = {
    intr_sensor_ctrl_ast_status_change,
    intr_sensor_ctrl_io_status_change,
    intr_aon_timer_wdog_timer_bark,
    intr_aon_timer_wkup_timer_expired,
    intr_adc_ctrl_match_pending,
    intr_sysrst_ctrl_event_detected,
    intr_pwrmgr_wakeup
  };


  // Pinmux connections
  // All muxed inputs
  assign cio_i3c0_rstdet_scl_p2d = mio_to_periph[MioInI3c0Scl];
  assign cio_i3c0_rstdet_sda_p2d = mio_to_periph[MioInI3c0Sda];
  assign cio_sysrst_ctrl_ec_rst_l_p2d = mio_to_periph[MioInSysrstCtrlEcRstL];
  assign cio_sysrst_ctrl_flash_wp_l_p2d = mio_to_periph[MioInSysrstCtrlFlashWpL];
  assign cio_sysrst_ctrl_ac_present_p2d = mio_to_periph[MioInSysrstCtrlAcPresent];
  assign cio_sysrst_ctrl_key0_in_p2d = mio_to_periph[MioInSysrstCtrlKey0In];
  assign cio_sysrst_ctrl_key1_in_p2d = mio_to_periph[MioInSysrstCtrlKey1In];
  assign cio_sysrst_ctrl_key2_in_p2d = mio_to_periph[MioInSysrstCtrlKey2In];
  assign cio_sysrst_ctrl_pwrb_in_p2d = mio_to_periph[MioInSysrstCtrlPwrbIn];
  assign cio_sysrst_ctrl_lid_open_p2d = mio_to_periph[MioInSysrstCtrlLidOpen];
  logic unused_mio_to_periph;
  assign unused_mio_to_periph = ^{
    mio_to_periph[MioInSpiHost0Sd0],
    mio_to_periph[MioInSpiHost0Sd1],
    mio_to_periph[MioInSpiHost0Sd2],
    mio_to_periph[MioInSpiHost0Sd3],
    mio_to_periph[MioInSpiHost1Sd0],
    mio_to_periph[MioInSpiHost1Sd1],
    mio_to_periph[MioInSpiHost1Sd2],
    mio_to_periph[MioInSpiHost1Sd3],
    mio_to_periph[MioInSpiDeviceSd0],
    mio_to_periph[MioInSpiDeviceSd1],
    mio_to_periph[MioInSpiDeviceSd2],
    mio_to_periph[MioInSpiDeviceSd3],
    mio_to_periph[MioInGpio0Gpio0],
    mio_to_periph[MioInGpio0Gpio1],
    mio_to_periph[MioInGpio0Gpio2],
    mio_to_periph[MioInGpio0Gpio3],
    mio_to_periph[MioInGpio0Gpio4],
    mio_to_periph[MioInGpio0Gpio5],
    mio_to_periph[MioInGpio0Gpio6],
    mio_to_periph[MioInGpio0Gpio7],
    mio_to_periph[MioInGpio0Gpio8],
    mio_to_periph[MioInGpio0Gpio9],
    mio_to_periph[MioInGpio0Gpio10],
    mio_to_periph[MioInGpio0Gpio11],
    mio_to_periph[MioInGpio0Gpio12],
    mio_to_periph[MioInGpio0Gpio13],
    mio_to_periph[MioInGpio0Gpio14],
    mio_to_periph[MioInGpio0Gpio15],
    mio_to_periph[MioInGpio0Gpio16],
    mio_to_periph[MioInGpio0Gpio17],
    mio_to_periph[MioInGpio0Gpio18],
    mio_to_periph[MioInGpio0Gpio19],
    mio_to_periph[MioInGpio0Gpio20],
    mio_to_periph[MioInGpio0Gpio21],
    mio_to_periph[MioInGpio0Gpio22],
    mio_to_periph[MioInGpio0Gpio23],
    mio_to_periph[MioInGpio0Gpio24],
    mio_to_periph[MioInGpio0Gpio25],
    mio_to_periph[MioInGpio0Gpio26],
    mio_to_periph[MioInGpio0Gpio27],
    mio_to_periph[MioInGpio0Gpio28],
    mio_to_periph[MioInGpio0Gpio29],
    mio_to_periph[MioInGpio0Gpio30],
    mio_to_periph[MioInGpio0Gpio31],
    mio_to_periph[MioInGpio1Gpio0],
    mio_to_periph[MioInGpio1Gpio1],
    mio_to_periph[MioInGpio1Gpio2],
    mio_to_periph[MioInGpio1Gpio3],
    mio_to_periph[MioInGpio1Gpio4],
    mio_to_periph[MioInGpio1Gpio5],
    mio_to_periph[MioInGpio1Gpio6],
    mio_to_periph[MioInGpio1Gpio7],
    mio_to_periph[MioInGpio1Gpio8],
    mio_to_periph[MioInGpio1Gpio9],
    mio_to_periph[MioInGpio1Gpio10],
    mio_to_periph[MioInGpio1Gpio11],
    mio_to_periph[MioInGpio1Gpio12],
    mio_to_periph[MioInGpio1Gpio13],
    mio_to_periph[MioInGpio1Gpio14],
    mio_to_periph[MioInGpio1Gpio15],
    mio_to_periph[MioInGpio1Gpio16],
    mio_to_periph[MioInGpio1Gpio17],
    mio_to_periph[MioInGpio1Gpio18],
    mio_to_periph[MioInGpio1Gpio19],
    mio_to_periph[MioInGpio1Gpio20],
    mio_to_periph[MioInGpio1Gpio21],
    mio_to_periph[MioInGpio1Gpio22],
    mio_to_periph[MioInGpio1Gpio23],
    mio_to_periph[MioInGpio1Gpio24],
    mio_to_periph[MioInGpio1Gpio25],
    mio_to_periph[MioInGpio1Gpio26],
    mio_to_periph[MioInGpio1Gpio27],
    mio_to_periph[MioInGpio1Gpio28],
    mio_to_periph[MioInGpio1Gpio29],
    mio_to_periph[MioInGpio1Gpio30],
    mio_to_periph[MioInGpio1Gpio31],
    mio_to_periph[MioInI2c0Sda],
    mio_to_periph[MioInI2c0Scl],
    mio_to_periph[MioInI2c1Sda],
    mio_to_periph[MioInI2c1Scl],
    mio_to_periph[MioInI2c2Sda],
    mio_to_periph[MioInI2c2Scl],
    mio_to_periph[MioInI3c1Scl],
    mio_to_periph[MioInI3c1Sda],
    mio_to_periph[MioInUsbdevSense],
    mio_to_periph[MioInSpiDeviceSck],
    mio_to_periph[MioInSpiDeviceCsb],
    mio_to_periph[MioInSpiDeviceTpmCsb],
    mio_to_periph[MioInUart0Rx],
    mio_to_periph[MioInUart1Rx],
    mio_to_periph[MioInUart2Rx],
    mio_to_periph[MioInUart3Rx]
  };

  // All muxed outputs
  assign periph_to_mio[MioOutSpiHost0Sd0] = 1'b0;
  assign periph_to_mio[MioOutSpiHost0Sd1] = 1'b0;
  assign periph_to_mio[MioOutSpiHost0Sd2] = 1'b0;
  assign periph_to_mio[MioOutSpiHost0Sd3] = 1'b0;
  assign periph_to_mio[MioOutSpiHost1Sd0] = 1'b0;
  assign periph_to_mio[MioOutSpiHost1Sd1] = 1'b0;
  assign periph_to_mio[MioOutSpiHost1Sd2] = 1'b0;
  assign periph_to_mio[MioOutSpiHost1Sd3] = 1'b0;
  assign periph_to_mio[MioOutSpiDeviceSd0] = 1'b0;
  assign periph_to_mio[MioOutSpiDeviceSd1] = 1'b0;
  assign periph_to_mio[MioOutSpiDeviceSd2] = 1'b0;
  assign periph_to_mio[MioOutSpiDeviceSd3] = 1'b0;
  assign periph_to_mio[MioOutGpio0Gpio0] = 1'b0;
  assign periph_to_mio[MioOutGpio0Gpio1] = 1'b0;
  assign periph_to_mio[MioOutGpio0Gpio2] = 1'b0;
  assign periph_to_mio[MioOutGpio0Gpio3] = 1'b0;
  assign periph_to_mio[MioOutGpio0Gpio4] = 1'b0;
  assign periph_to_mio[MioOutGpio0Gpio5] = 1'b0;
  assign periph_to_mio[MioOutGpio0Gpio6] = 1'b0;
  assign periph_to_mio[MioOutGpio0Gpio7] = 1'b0;
  assign periph_to_mio[MioOutGpio0Gpio8] = 1'b0;
  assign periph_to_mio[MioOutGpio0Gpio9] = 1'b0;
  assign periph_to_mio[MioOutGpio0Gpio10] = 1'b0;
  assign periph_to_mio[MioOutGpio0Gpio11] = 1'b0;
  assign periph_to_mio[MioOutGpio0Gpio12] = 1'b0;
  assign periph_to_mio[MioOutGpio0Gpio13] = 1'b0;
  assign periph_to_mio[MioOutGpio0Gpio14] = 1'b0;
  assign periph_to_mio[MioOutGpio0Gpio15] = 1'b0;
  assign periph_to_mio[MioOutGpio0Gpio16] = 1'b0;
  assign periph_to_mio[MioOutGpio0Gpio17] = 1'b0;
  assign periph_to_mio[MioOutGpio0Gpio18] = 1'b0;
  assign periph_to_mio[MioOutGpio0Gpio19] = 1'b0;
  assign periph_to_mio[MioOutGpio0Gpio20] = 1'b0;
  assign periph_to_mio[MioOutGpio0Gpio21] = 1'b0;
  assign periph_to_mio[MioOutGpio0Gpio22] = 1'b0;
  assign periph_to_mio[MioOutGpio0Gpio23] = 1'b0;
  assign periph_to_mio[MioOutGpio0Gpio24] = 1'b0;
  assign periph_to_mio[MioOutGpio0Gpio25] = 1'b0;
  assign periph_to_mio[MioOutGpio0Gpio26] = 1'b0;
  assign periph_to_mio[MioOutGpio0Gpio27] = 1'b0;
  assign periph_to_mio[MioOutGpio0Gpio28] = 1'b0;
  assign periph_to_mio[MioOutGpio0Gpio29] = 1'b0;
  assign periph_to_mio[MioOutGpio0Gpio30] = 1'b0;
  assign periph_to_mio[MioOutGpio0Gpio31] = 1'b0;
  assign periph_to_mio[MioOutGpio1Gpio0] = 1'b0;
  assign periph_to_mio[MioOutGpio1Gpio1] = 1'b0;
  assign periph_to_mio[MioOutGpio1Gpio2] = 1'b0;
  assign periph_to_mio[MioOutGpio1Gpio3] = 1'b0;
  assign periph_to_mio[MioOutGpio1Gpio4] = 1'b0;
  assign periph_to_mio[MioOutGpio1Gpio5] = 1'b0;
  assign periph_to_mio[MioOutGpio1Gpio6] = 1'b0;
  assign periph_to_mio[MioOutGpio1Gpio7] = 1'b0;
  assign periph_to_mio[MioOutGpio1Gpio8] = 1'b0;
  assign periph_to_mio[MioOutGpio1Gpio9] = 1'b0;
  assign periph_to_mio[MioOutGpio1Gpio10] = 1'b0;
  assign periph_to_mio[MioOutGpio1Gpio11] = 1'b0;
  assign periph_to_mio[MioOutGpio1Gpio12] = 1'b0;
  assign periph_to_mio[MioOutGpio1Gpio13] = 1'b0;
  assign periph_to_mio[MioOutGpio1Gpio14] = 1'b0;
  assign periph_to_mio[MioOutGpio1Gpio15] = 1'b0;
  assign periph_to_mio[MioOutGpio1Gpio16] = 1'b0;
  assign periph_to_mio[MioOutGpio1Gpio17] = 1'b0;
  assign periph_to_mio[MioOutGpio1Gpio18] = 1'b0;
  assign periph_to_mio[MioOutGpio1Gpio19] = 1'b0;
  assign periph_to_mio[MioOutGpio1Gpio20] = 1'b0;
  assign periph_to_mio[MioOutGpio1Gpio21] = 1'b0;
  assign periph_to_mio[MioOutGpio1Gpio22] = 1'b0;
  assign periph_to_mio[MioOutGpio1Gpio23] = 1'b0;
  assign periph_to_mio[MioOutGpio1Gpio24] = 1'b0;
  assign periph_to_mio[MioOutGpio1Gpio25] = 1'b0;
  assign periph_to_mio[MioOutGpio1Gpio26] = 1'b0;
  assign periph_to_mio[MioOutGpio1Gpio27] = 1'b0;
  assign periph_to_mio[MioOutGpio1Gpio28] = 1'b0;
  assign periph_to_mio[MioOutGpio1Gpio29] = 1'b0;
  assign periph_to_mio[MioOutGpio1Gpio30] = 1'b0;
  assign periph_to_mio[MioOutGpio1Gpio31] = 1'b0;
  assign periph_to_mio[MioOutI2c0Sda] = 1'b0;
  assign periph_to_mio[MioOutI2c0Scl] = 1'b0;
  assign periph_to_mio[MioOutI2c1Sda] = 1'b0;
  assign periph_to_mio[MioOutI2c1Scl] = 1'b0;
  assign periph_to_mio[MioOutI2c2Sda] = 1'b0;
  assign periph_to_mio[MioOutI2c2Scl] = 1'b0;
  assign periph_to_mio[MioOutI3c0Scl] = 1'b0;
  assign periph_to_mio[MioOutI3c0Sda] = 1'b0;
  assign periph_to_mio[MioOutI3c1Scl] = 1'b0;
  assign periph_to_mio[MioOutI3c1Sda] = 1'b0;
  assign periph_to_mio[MioOutSysrstCtrlEcRstL] = cio_sysrst_ctrl_ec_rst_l_d2p;
  assign periph_to_mio[MioOutSysrstCtrlFlashWpL] = cio_sysrst_ctrl_flash_wp_l_d2p;
  assign periph_to_mio[MioOutSpiHost0Sck] = 1'b0;
  assign periph_to_mio[MioOutSpiHost0Csb0] = 1'b0;
  assign periph_to_mio[MioOutSpiHost0Csb1] = 1'b0;
  assign periph_to_mio[MioOutSpiHost0Csb2] = 1'b0;
  assign periph_to_mio[MioOutSpiHost1Sck] = 1'b0;
  assign periph_to_mio[MioOutSpiHost1Csb0] = 1'b0;
  assign periph_to_mio[MioOutSpiHost1Csb1] = 1'b0;
  assign periph_to_mio[MioOutSpiHost1Csb2] = 1'b0;
  assign periph_to_mio[MioOutUart0Tx] = 1'b0;
  assign periph_to_mio[MioOutUart1Tx] = 1'b0;
  assign periph_to_mio[MioOutUart2Tx] = 1'b0;
  assign periph_to_mio[MioOutUart3Tx] = 1'b0;
  assign periph_to_mio[MioOutI3c0CtrlSdaPu] = 1'b0;
  assign periph_to_mio[MioOutI3c1CtrlSdaPu] = 1'b0;
  assign periph_to_mio[MioOutSensorCtrlAstDebugOut0] = cio_sensor_ctrl_ast_debug_out_d2p[0];
  assign periph_to_mio[MioOutSensorCtrlAstDebugOut1] = cio_sensor_ctrl_ast_debug_out_d2p[1];
  assign periph_to_mio[MioOutSensorCtrlAstDebugOut2] = cio_sensor_ctrl_ast_debug_out_d2p[2];
  assign periph_to_mio[MioOutSensorCtrlAstDebugOut3] = cio_sensor_ctrl_ast_debug_out_d2p[3];
  assign periph_to_mio[MioOutSensorCtrlAstDebugOut4] = cio_sensor_ctrl_ast_debug_out_d2p[4];
  assign periph_to_mio[MioOutSensorCtrlAstDebugOut5] = cio_sensor_ctrl_ast_debug_out_d2p[5];
  assign periph_to_mio[MioOutSensorCtrlAstDebugOut6] = cio_sensor_ctrl_ast_debug_out_d2p[6];
  assign periph_to_mio[MioOutSensorCtrlAstDebugOut7] = cio_sensor_ctrl_ast_debug_out_d2p[7];
  assign periph_to_mio[MioOutSysrstCtrlBatDisable] = cio_sysrst_ctrl_bat_disable_d2p;
  assign periph_to_mio[MioOutSysrstCtrlKey0Out] = cio_sysrst_ctrl_key0_out_d2p;
  assign periph_to_mio[MioOutSysrstCtrlKey1Out] = cio_sysrst_ctrl_key1_out_d2p;
  assign periph_to_mio[MioOutSysrstCtrlKey2Out] = cio_sysrst_ctrl_key2_out_d2p;
  assign periph_to_mio[MioOutSysrstCtrlPwrbOut] = cio_sysrst_ctrl_pwrb_out_d2p;
  assign periph_to_mio[MioOutSysrstCtrlZ3Wakeup] = cio_sysrst_ctrl_z3_wakeup_d2p;

  // All muxed output enables
  assign periph_to_mio_oe[MioOutSpiHost0Sd0] = 1'b0;
  assign periph_to_mio_oe[MioOutSpiHost0Sd1] = 1'b0;
  assign periph_to_mio_oe[MioOutSpiHost0Sd2] = 1'b0;
  assign periph_to_mio_oe[MioOutSpiHost0Sd3] = 1'b0;
  assign periph_to_mio_oe[MioOutSpiHost1Sd0] = 1'b0;
  assign periph_to_mio_oe[MioOutSpiHost1Sd1] = 1'b0;
  assign periph_to_mio_oe[MioOutSpiHost1Sd2] = 1'b0;
  assign periph_to_mio_oe[MioOutSpiHost1Sd3] = 1'b0;
  assign periph_to_mio_oe[MioOutSpiDeviceSd0] = 1'b0;
  assign periph_to_mio_oe[MioOutSpiDeviceSd1] = 1'b0;
  assign periph_to_mio_oe[MioOutSpiDeviceSd2] = 1'b0;
  assign periph_to_mio_oe[MioOutSpiDeviceSd3] = 1'b0;
  assign periph_to_mio_oe[MioOutGpio0Gpio0] = 1'b0;
  assign periph_to_mio_oe[MioOutGpio0Gpio1] = 1'b0;
  assign periph_to_mio_oe[MioOutGpio0Gpio2] = 1'b0;
  assign periph_to_mio_oe[MioOutGpio0Gpio3] = 1'b0;
  assign periph_to_mio_oe[MioOutGpio0Gpio4] = 1'b0;
  assign periph_to_mio_oe[MioOutGpio0Gpio5] = 1'b0;
  assign periph_to_mio_oe[MioOutGpio0Gpio6] = 1'b0;
  assign periph_to_mio_oe[MioOutGpio0Gpio7] = 1'b0;
  assign periph_to_mio_oe[MioOutGpio0Gpio8] = 1'b0;
  assign periph_to_mio_oe[MioOutGpio0Gpio9] = 1'b0;
  assign periph_to_mio_oe[MioOutGpio0Gpio10] = 1'b0;
  assign periph_to_mio_oe[MioOutGpio0Gpio11] = 1'b0;
  assign periph_to_mio_oe[MioOutGpio0Gpio12] = 1'b0;
  assign periph_to_mio_oe[MioOutGpio0Gpio13] = 1'b0;
  assign periph_to_mio_oe[MioOutGpio0Gpio14] = 1'b0;
  assign periph_to_mio_oe[MioOutGpio0Gpio15] = 1'b0;
  assign periph_to_mio_oe[MioOutGpio0Gpio16] = 1'b0;
  assign periph_to_mio_oe[MioOutGpio0Gpio17] = 1'b0;
  assign periph_to_mio_oe[MioOutGpio0Gpio18] = 1'b0;
  assign periph_to_mio_oe[MioOutGpio0Gpio19] = 1'b0;
  assign periph_to_mio_oe[MioOutGpio0Gpio20] = 1'b0;
  assign periph_to_mio_oe[MioOutGpio0Gpio21] = 1'b0;
  assign periph_to_mio_oe[MioOutGpio0Gpio22] = 1'b0;
  assign periph_to_mio_oe[MioOutGpio0Gpio23] = 1'b0;
  assign periph_to_mio_oe[MioOutGpio0Gpio24] = 1'b0;
  assign periph_to_mio_oe[MioOutGpio0Gpio25] = 1'b0;
  assign periph_to_mio_oe[MioOutGpio0Gpio26] = 1'b0;
  assign periph_to_mio_oe[MioOutGpio0Gpio27] = 1'b0;
  assign periph_to_mio_oe[MioOutGpio0Gpio28] = 1'b0;
  assign periph_to_mio_oe[MioOutGpio0Gpio29] = 1'b0;
  assign periph_to_mio_oe[MioOutGpio0Gpio30] = 1'b0;
  assign periph_to_mio_oe[MioOutGpio0Gpio31] = 1'b0;
  assign periph_to_mio_oe[MioOutGpio1Gpio0] = 1'b0;
  assign periph_to_mio_oe[MioOutGpio1Gpio1] = 1'b0;
  assign periph_to_mio_oe[MioOutGpio1Gpio2] = 1'b0;
  assign periph_to_mio_oe[MioOutGpio1Gpio3] = 1'b0;
  assign periph_to_mio_oe[MioOutGpio1Gpio4] = 1'b0;
  assign periph_to_mio_oe[MioOutGpio1Gpio5] = 1'b0;
  assign periph_to_mio_oe[MioOutGpio1Gpio6] = 1'b0;
  assign periph_to_mio_oe[MioOutGpio1Gpio7] = 1'b0;
  assign periph_to_mio_oe[MioOutGpio1Gpio8] = 1'b0;
  assign periph_to_mio_oe[MioOutGpio1Gpio9] = 1'b0;
  assign periph_to_mio_oe[MioOutGpio1Gpio10] = 1'b0;
  assign periph_to_mio_oe[MioOutGpio1Gpio11] = 1'b0;
  assign periph_to_mio_oe[MioOutGpio1Gpio12] = 1'b0;
  assign periph_to_mio_oe[MioOutGpio1Gpio13] = 1'b0;
  assign periph_to_mio_oe[MioOutGpio1Gpio14] = 1'b0;
  assign periph_to_mio_oe[MioOutGpio1Gpio15] = 1'b0;
  assign periph_to_mio_oe[MioOutGpio1Gpio16] = 1'b0;
  assign periph_to_mio_oe[MioOutGpio1Gpio17] = 1'b0;
  assign periph_to_mio_oe[MioOutGpio1Gpio18] = 1'b0;
  assign periph_to_mio_oe[MioOutGpio1Gpio19] = 1'b0;
  assign periph_to_mio_oe[MioOutGpio1Gpio20] = 1'b0;
  assign periph_to_mio_oe[MioOutGpio1Gpio21] = 1'b0;
  assign periph_to_mio_oe[MioOutGpio1Gpio22] = 1'b0;
  assign periph_to_mio_oe[MioOutGpio1Gpio23] = 1'b0;
  assign periph_to_mio_oe[MioOutGpio1Gpio24] = 1'b0;
  assign periph_to_mio_oe[MioOutGpio1Gpio25] = 1'b0;
  assign periph_to_mio_oe[MioOutGpio1Gpio26] = 1'b0;
  assign periph_to_mio_oe[MioOutGpio1Gpio27] = 1'b0;
  assign periph_to_mio_oe[MioOutGpio1Gpio28] = 1'b0;
  assign periph_to_mio_oe[MioOutGpio1Gpio29] = 1'b0;
  assign periph_to_mio_oe[MioOutGpio1Gpio30] = 1'b0;
  assign periph_to_mio_oe[MioOutGpio1Gpio31] = 1'b0;
  assign periph_to_mio_oe[MioOutI2c0Sda] = 1'b0;
  assign periph_to_mio_oe[MioOutI2c0Scl] = 1'b0;
  assign periph_to_mio_oe[MioOutI2c1Sda] = 1'b0;
  assign periph_to_mio_oe[MioOutI2c1Scl] = 1'b0;
  assign periph_to_mio_oe[MioOutI2c2Sda] = 1'b0;
  assign periph_to_mio_oe[MioOutI2c2Scl] = 1'b0;
  assign periph_to_mio_oe[MioOutI3c0Scl] = 1'b0;
  assign periph_to_mio_oe[MioOutI3c0Sda] = 1'b0;
  assign periph_to_mio_oe[MioOutI3c1Scl] = 1'b0;
  assign periph_to_mio_oe[MioOutI3c1Sda] = 1'b0;
  assign periph_to_mio_oe[MioOutSysrstCtrlEcRstL] = cio_sysrst_ctrl_ec_rst_l_en_d2p;
  assign periph_to_mio_oe[MioOutSysrstCtrlFlashWpL] = cio_sysrst_ctrl_flash_wp_l_en_d2p;
  assign periph_to_mio_oe[MioOutSpiHost0Sck] = 1'b0;
  assign periph_to_mio_oe[MioOutSpiHost0Csb0] = 1'b0;
  assign periph_to_mio_oe[MioOutSpiHost0Csb1] = 1'b0;
  assign periph_to_mio_oe[MioOutSpiHost0Csb2] = 1'b0;
  assign periph_to_mio_oe[MioOutSpiHost1Sck] = 1'b0;
  assign periph_to_mio_oe[MioOutSpiHost1Csb0] = 1'b0;
  assign periph_to_mio_oe[MioOutSpiHost1Csb1] = 1'b0;
  assign periph_to_mio_oe[MioOutSpiHost1Csb2] = 1'b0;
  assign periph_to_mio_oe[MioOutUart0Tx] = 1'b0;
  assign periph_to_mio_oe[MioOutUart1Tx] = 1'b0;
  assign periph_to_mio_oe[MioOutUart2Tx] = 1'b0;
  assign periph_to_mio_oe[MioOutUart3Tx] = 1'b0;
  assign periph_to_mio_oe[MioOutI3c0CtrlSdaPu] = 1'b0;
  assign periph_to_mio_oe[MioOutI3c1CtrlSdaPu] = 1'b0;
  assign periph_to_mio_oe[MioOutSensorCtrlAstDebugOut0] = cio_sensor_ctrl_ast_debug_out_en_d2p[0];
  assign periph_to_mio_oe[MioOutSensorCtrlAstDebugOut1] = cio_sensor_ctrl_ast_debug_out_en_d2p[1];
  assign periph_to_mio_oe[MioOutSensorCtrlAstDebugOut2] = cio_sensor_ctrl_ast_debug_out_en_d2p[2];
  assign periph_to_mio_oe[MioOutSensorCtrlAstDebugOut3] = cio_sensor_ctrl_ast_debug_out_en_d2p[3];
  assign periph_to_mio_oe[MioOutSensorCtrlAstDebugOut4] = cio_sensor_ctrl_ast_debug_out_en_d2p[4];
  assign periph_to_mio_oe[MioOutSensorCtrlAstDebugOut5] = cio_sensor_ctrl_ast_debug_out_en_d2p[5];
  assign periph_to_mio_oe[MioOutSensorCtrlAstDebugOut6] = cio_sensor_ctrl_ast_debug_out_en_d2p[6];
  assign periph_to_mio_oe[MioOutSensorCtrlAstDebugOut7] = cio_sensor_ctrl_ast_debug_out_en_d2p[7];
  assign periph_to_mio_oe[MioOutSysrstCtrlBatDisable] = cio_sysrst_ctrl_bat_disable_en_d2p;
  assign periph_to_mio_oe[MioOutSysrstCtrlKey0Out] = cio_sysrst_ctrl_key0_out_en_d2p;
  assign periph_to_mio_oe[MioOutSysrstCtrlKey1Out] = cio_sysrst_ctrl_key1_out_en_d2p;
  assign periph_to_mio_oe[MioOutSysrstCtrlKey2Out] = cio_sysrst_ctrl_key2_out_en_d2p;
  assign periph_to_mio_oe[MioOutSysrstCtrlPwrbOut] = cio_sysrst_ctrl_pwrb_out_en_d2p;
  assign periph_to_mio_oe[MioOutSysrstCtrlZ3Wakeup] = cio_sysrst_ctrl_z3_wakeup_en_d2p;

  // All dedicated inputs
  logic [pinmux_reg_pkg::NDioPads-1:0] unused_dio_to_periph;
  assign unused_dio_to_periph = dio_to_periph;

  // All dedicated outputs
  assign periph_to_dio[DioUsbdevUsbDp] = 1'b0;
  assign periph_to_dio[DioUsbdevUsbDn] = 1'b0;

  // All dedicated output enables
  assign periph_to_dio_oe[DioUsbdevUsbDp] = 1'b0;
  assign periph_to_dio_oe[DioUsbdevUsbDn] = 1'b0;

  // Connect the sense inputs of the AST to the clocks and resets of the secondary partitions of the
  // clkmgr and the rstmgr.
  assign ast_sns_clks = clkmgr_clocks_secondary;
  assign ast_sns_rsts = rstmgr_resets_secondary;

  // Tie-off unused clock gate signal
  logic unused_cg_en_ast_ext;
  assign unused_cg_en_ast_ext = ^cg_en_ast_ext_i;

  // Connect local memory configurations
  assign sram_ctrl_ret_ram_cfg_req     = ast_mem_cfg_req.sram_ctrl_ret;
  assign ast_mem_cfg_rsp.sram_ctrl_ret = sram_ctrl_ret_ram_cfg_rsp;

  // Struct breakout module tool-inserted DFT TAP signals
  pinmux_jtag_breakout u_dft_tap_breakout (
    .req_i    (pinmux_dft_jtag_req),
    .rsp_o    (pinmux_dft_jtag_rsp),
    .tck_o    (),
    .trst_no  (),
    .tms_o    (),
    .tdi_o    (),
    .tdo_i    (1'b0),
    .tdo_oe_i (1'b0)
  );

  // Make sure scanmode is never X (including during reset)
  `ASSERT_KNOWN(scanmodeKnown, scanmode_o, ast_clk_src_aon, 0)

endmodule
