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

module earlgrey_pd_main #(
  // Auto-inferred parameters
  // parameters for gpio0
  parameter bit Gpio0GpioAsyncOn = 1,
  parameter bit Gpio0GpioAsHwStrapsEn = 0,
  // parameters for gpio1
  parameter bit Gpio1GpioAsyncOn = 1,
  parameter bit Gpio1GpioAsHwStrapsEn = 0,
  // parameters for spi_device
  parameter spi_device_pkg::sram_type_e SpiDeviceSramType = spi_device_pkg::SramType1r1w,
  // parameters for i2c0
  parameter int I2c0InputDelayCycles = 0,
  // parameters for i2c1
  parameter int I2c1InputDelayCycles = 0,
  // parameters for i2c2
  parameter int I2c2InputDelayCycles = 0,
  // parameters for i3c0
  parameter int unsigned I3c0ClkFreq = 96000000,
  parameter bit I3c0PrimaryCtrl = 1'b1,
  parameter bit I3c0SecondaryCtrl = 1'b0,
  parameter bit I3c0Target = 1'b1,
  parameter int unsigned I3c0NumTargets = 2,
  parameter bit I3c0SWDirectMsgBuf = 1'b1,
  parameter bit I3c0SWDirEnIFetch = 1'b0,
  parameter logic [31:0] I3c0CompManufacturer = i3c_pkg::CompManufacturer,
  parameter logic [31:0] I3c0CompVersion = i3c_pkg::CompVersion,
  parameter logic [31:0] I3c0CompType = i3c_pkg::CompType,
  parameter bit I3c0HalfCycleScl = 1,
  parameter bit I3c0TargetExt = 1'b0,
  // parameters for i3c1
  parameter int unsigned I3c1ClkFreq = 96000000,
  parameter bit I3c1PrimaryCtrl = 1'b1,
  parameter bit I3c1SecondaryCtrl = 1'b0,
  parameter bit I3c1Target = 1'b1,
  parameter int unsigned I3c1NumTargets = 2,
  parameter bit I3c1SWDirectMsgBuf = 1'b1,
  parameter bit I3c1SWDirEnIFetch = 1'b0,
  parameter logic [31:0] I3c1CompManufacturer = i3c_pkg::CompManufacturer,
  parameter logic [31:0] I3c1CompVersion = i3c_pkg::CompVersion,
  parameter logic [31:0] I3c1CompType = i3c_pkg::CompType,
  parameter bit I3c1HalfCycleScl = 1,
  parameter bit I3c1TargetExt = 1'b0,
  // parameters for lc_ctrl
  parameter bit SecLcCtrlVolatileRawUnlockEn = top_pkg::SecVolatileRawUnlockEn,
  parameter bit LcCtrlUseDmiInterface = 0,
  parameter logic [15:0] LcCtrlSiliconCreatorId = 16'h 4001,
  parameter logic [15:0] LcCtrlProductId = 16'h 0010,
  parameter logic [7:0] LcCtrlRevisionId = 8'h 01,
  parameter logic [31:0] LcCtrlIdcodeValue = jtag_id_pkg::LC_CTRL_JTAG_IDCODE,
  // parameters for alert_handler
  parameter int AlertHandlerEscNumSeverities = 4,
  parameter int AlertHandlerEscPingCountWidth = 16,
  // parameters for usbdev
  parameter bit UsbdevStub = 0,
  parameter int UsbdevRcvrWakeTimeUs = 100,
  // parameters for rstmgr
  parameter bit SecRstmgrCheck = 1'b1,
  parameter int SecRstmgrMaxSyncDelay = 2,
  // parameters for pinmux
  parameter pinmux_pkg::target_cfg_t PinmuxTargetCfg = pinmux_pkg::DefaultTargetCfg,
  // parameters for rram_ctrl
  parameter bit SecRramCtrlScrambleEn = 1,
  parameter int RramCtrlWrFifoDepth = 4,
  parameter int RramCtrlRdFifoDepth = 16,
  parameter int RramCtrlRemapStart = otp_ctrl_reg_pkg::Secret0Offset,
  parameter int RramCtrlRemapSize = otp_ctrl_reg_pkg::Secret0Size,
  parameter int RramCtrlLcStart = otp_ctrl_reg_pkg::LifeCycleOffset,
  parameter int RramCtrlLcSize = otp_ctrl_reg_pkg::LifeCycleSize,
  // parameters for rv_dm
  parameter logic [31:0] RvDmIdcodeValue = jtag_id_pkg::RV_DM_JTAG_IDCODE,
  parameter bit RvDmUseDmiInterface = 0,
  parameter bit RvDmCheriotSupport = 1,
  parameter bit SecRvDmVolatileRawUnlockEn = 1'b0,
  parameter logic [tlul_pkg::RsvdWidth-1:0] RvDmTlulHostUserRsvdBits = '0,
  // parameters for aes
  parameter bit AesAESGCMEnable = 0,
  parameter bit SecAesMasking = 1,
  parameter aes_pkg::sbox_impl_e SecAesSBoxImpl = aes_pkg::SBoxImplDom,
  parameter int unsigned SecAesStartTriggerDelay = 0,
  parameter bit SecAesAllowForcingMasks = 1'b0,
  parameter bit SecAesSkipPRNGReseeding = 1'b0,
  // parameters for kmac
  parameter bit KmacEnMasking = 1,
  parameter bit KmacEnFullKmac = 1,
  parameter bit KmacSwKeyMasked = 0,
  parameter int SecKmacCmdDelay = 0,
  parameter bit SecKmacIdleAcceptSwMsg = 0,
  parameter int KmacNumAppIntf = 4,
  parameter kmac_pkg::app_config_t KmacAppCfg[KmacNumAppIntf] =
      '{kmac_pkg::AppCfgKeyMgr, kmac_pkg::AppCfgLcCtrl, kmac_pkg::AppCfgRomCtrl, kmac_pkg::AppCfgOtbn},
  parameter int KmacAppIdxKeyMgr = 0,
  // parameters for otbn
  parameter bit OtbnStub = 0,
  parameter otbn_pkg::regfile_e OtbnRegFile = otbn_pkg::RegFileFF,
  parameter bit SecOtbnFixMaiOpSeq = 0,
  parameter bit SecOtbnFixMacOpSeq = 0,
  parameter bit SecOtbnSkipUrndReseedAtStart = 0,
  parameter bit OtbnFeatStubMai = 0,
  // parameters for keymgr_dpe
  parameter bit KeymgrDpeKmacEnMasking = 1,
  // parameters for csrng
  parameter aes_pkg::sbox_impl_e CsrngSBoxImpl = aes_pkg::SBoxImplCanright,
  // parameters for entropy_src
  parameter int EntropySrcRngBusWidth = 4,
  parameter int EntropySrcRngBusBitSelWidth = 2,
  parameter int EntropySrcHealthTestWindowWidth = 18,
  parameter bit EntropySrcStub = 0,
  // parameters for sram_ctrl_main
  parameter int SramCtrlMainInstSize = 131072,
  parameter int SramCtrlMainNumRamInst = 1,
  parameter bit SramCtrlMainInstrExec = 1,
  parameter int SramCtrlMainNumPrinceRoundsHalf = 2,
  parameter int SramCtrlMainNumAddrScrRounds = 2,
  parameter bit SramCtrlMainEccCorrection = 0,
  parameter bit SecSramCtrlMainZeroInit = 0,
  // parameters for sram_ctrl_sec
  parameter int SramCtrlSecInstSize = 65536,
  parameter int SramCtrlSecNumRamInst = 1,
  parameter bit SramCtrlSecInstrExec = 1,
  parameter int SramCtrlSecNumPrinceRoundsHalf = 2,
  parameter int SramCtrlSecNumAddrScrRounds = 2,
  parameter bit SramCtrlSecEccCorrection = 0,
  parameter bit SecSramCtrlSecZeroInit = 0,
  // parameters for rom_ctrl
  parameter RomCtrlBootRomInitFile = "",
  parameter bit SecRomCtrlDisableScrambling = 1'b0,
  // parameters for rv_core_ibex
  parameter bit RvCoreIbexPMPEnable = 1,
  parameter int unsigned RvCoreIbexPMPGranularity = 0,
  parameter int unsigned RvCoreIbexPMPNumRegions = 16,
  parameter int unsigned RvCoreIbexMHPMCounterNum = 2,
  parameter int unsigned RvCoreIbexMHPMCounterWidth = 32,
  parameter ibex_pkg::pmp_cfg_t RvCoreIbexPMPRstCfg[16] = ibex_pmp_reset_pkg::PmpCfgRst,
  parameter logic [33:0] RvCoreIbexPMPRstAddr[16] = ibex_pmp_reset_pkg::PmpAddrRst,
  parameter ibex_pkg::pmp_mseccfg_t RvCoreIbexPMPRstMsecCfg = ibex_pmp_reset_pkg::PmpMseccfgRst,
  parameter int unsigned RvCoreIbexCheriotRevBitmapAddrWidth =
      $clog2(tl_main_pkg::ADDR_SIZE_CHERIOT_MEM_SYS__REVBM),
  parameter int unsigned RvCoreIbexCheriotRevBitmapBaseAddr =
      tl_main_pkg::ADDR_SPACE_CHERIOT_MEM_SYS__REVBM,
  parameter int unsigned RvCoreIbexCheriotTrvkHeapBaseAddr =
      tl_main_pkg::ADDR_SPACE_SRAM_CTRL_MAIN__RAM,
  parameter bit RvCoreIbexRV32E = 0,
  parameter ibex_pkg::rv32m_e RvCoreIbexRV32M = ibex_pkg::RV32MSingleCycle,
  parameter ibex_pkg::rv32b_e RvCoreIbexRV32B = ibex_pkg::RV32BFull,
  parameter ibex_pkg::rv32zc_e RvCoreIbexRV32ZC = ibex_pkg::RV32ZcaZcbZcmp,
  parameter ibex_pkg::regfile_e RvCoreIbexRegFile = ibex_pkg::RegFileFF,
  parameter bit RvCoreIbexBranchTargetALU = 1,
  parameter bit RvCoreIbexWritebackStage = 1,
  parameter bit RvCoreIbexICache = 1,
  parameter bit RvCoreIbexICacheECC = 1,
  parameter bit RvCoreIbexICacheScramble = 1,
  parameter int unsigned RvCoreIbexICacheNWays = 2,
  parameter bit RvCoreIbexBranchPredictor = 0,
  parameter bit RvCoreIbexDbgTriggerEn = 1,
  parameter int RvCoreIbexDbgHwBreakNum = 4,
  parameter bit RvCoreIbexSecureIbex = 1,
  parameter int unsigned RvCoreIbexDmBaseAddr = tl_main_pkg::ADDR_SPACE_RV_DM__MEM,
  parameter int unsigned RvCoreIbexDmAddrMask = tl_main_pkg::ADDR_MASK_RV_DM__MEM,
  parameter int unsigned RvCoreIbexDmHaltAddr =
      tl_main_pkg::ADDR_SPACE_RV_DM__MEM + dm::HaltAddress[31:0],
  parameter int unsigned RvCoreIbexDmExceptionAddr =
      tl_main_pkg::ADDR_SPACE_RV_DM__MEM + dm::ExceptionAddress[31:0],
  parameter bit RvCoreIbexPipeLine = 0,
  parameter logic [tlul_pkg::RsvdWidth-1:0] RvCoreIbexTlulHostUserRsvdBits = '0,
  parameter logic [31:0] RvCoreIbexCsrMvendorId = '0,
  parameter logic [31:0] RvCoreIbexCsrMimpId = '0,
  // parameters for cheriot_mem_sys
  parameter logic [top_pkg::TL_AW-1:0] CheriotMemSysMainSramBaseAddr =
      tl_main_pkg::ADDR_SPACE_SRAM_CTRL_MAIN__RAM,
  parameter logic [top_pkg::TL_AW-1:0] CheriotMemSysMainSramTopAddr =
      tl_main_pkg::ADDR_SPACE_SRAM_CTRL_SEC__RAM + tl_main_pkg::ADDR_MASK_SRAM_CTRL_SEC__RAM + 1,
  parameter logic [top_pkg::TL_AW-1:0] CheriotMemSysNvmBaseAddr =
      tl_main_pkg::ADDR_SPACE_RRAM_CTRL__HOST,
  parameter logic [top_pkg::TL_AW-1:0] CheriotMemSysNvmTopAddr =
      tl_main_pkg::ADDR_SPACE_RRAM_CTRL__HOST + tl_main_pkg::ADDR_MASK_RRAM_CTRL__HOST + 1,
  parameter logic [top_pkg::TL_AW-1:0] CheriotMemSysMetaSramBaseAddr =
      tl_main_pkg::ADDR_SPACE_CHERIOT_MEM_SYS__REVBM,
  parameter bit SecCheriotMemSysLockstep = 1'b1,
  parameter int unsigned CheriotMemSysLockstepOffset = 1,
  // parameters for sram_ctrl_meta
  parameter int SramCtrlMetaInstSize = 38912,
  parameter int SramCtrlMetaNumRamInst = 1,
  parameter bit SramCtrlMetaInstrExec = 0,
  parameter int SramCtrlMetaNumPrinceRoundsHalf = 2,
  parameter int SramCtrlMetaNumAddrScrRounds = 2,
  parameter bit SramCtrlMetaEccCorrection = 0,
  parameter bit SecSramCtrlMetaZeroInit = 1
) (
  // Raw system clock of the AST as scan clock for the padring
  output logic padring_scan_clk_o,
  // Inter-module Signal External type
  input  logic       ast_rram_power_down_h_i,
  input  logic       ast_rram_disable_i,
  output prim_mubi_pkg::mubi4_t       ast_init_done_o,
  input  prim_esc_pkg::esc_rx_t       alert_handler_esc_rx_i,
  output prim_esc_pkg::esc_tx_t       alert_handler_esc_tx_o,
  input  logic       aon_timer_nmi_wdog_timer_bark_i,
  input  otp_ctrl_pkg::sram_otp_key_req_t       otp_ctrl_sram_otp_key_req_i,
  output otp_ctrl_pkg::sram_otp_key_rsp_t       otp_ctrl_sram_otp_key_rsp_o,
  output pwrmgr_pkg::pwr_nvm_t       pwrmgr_pwr_nvm_o,
  input  pwrmgr_pkg::pwr_otp_req_t       pwrmgr_pwr_otp_req_i,
  output pwrmgr_pkg::pwr_otp_rsp_t       pwrmgr_pwr_otp_rsp_o,
  input  lc_ctrl_pkg::pwr_lc_req_t       pwrmgr_pwr_lc_req_i,
  output lc_ctrl_pkg::pwr_lc_rsp_t       pwrmgr_pwr_lc_rsp_o,
  input  lc_ctrl_pkg::lc_tx_t       pwrmgr_fetch_en_i,
  output rom_ctrl_pkg::pwrmgr_data_t       rom_ctrl_pwrmgr_data_o,
  output logic       usbdev_usb_dp_pullup_o,
  output logic       usbdev_usb_dn_pullup_o,
  output logic       usbdev_usb_aon_suspend_req_o,
  output logic       usbdev_usb_aon_wake_ack_o,
  input  logic       usbdev_usb_aon_bus_not_idle_i,
  input  logic       usbdev_usb_aon_bus_reset_i,
  input  logic       usbdev_usb_aon_sense_lost_i,
  input  logic       pinmux_usbdev_wake_detect_active_i,
  input  jtag_pkg::jtag_req_t       pinmux_lc_jtag_req_i,
  output jtag_pkg::jtag_rsp_t       pinmux_lc_jtag_rsp_o,
  input  jtag_pkg::jtag_req_t       pinmux_rv_jtag_req_i,
  output jtag_pkg::jtag_rsp_t       pinmux_rv_jtag_rsp_o,
  input  jtag_pkg::jtag_req_t       pinmux_rram_jtag_req_i,
  output jtag_pkg::jtag_rsp_t       pinmux_rram_jtag_rsp_o,
  input  lc_ctrl_pkg::lc_tx_t       pinmux_pinmux_hw_debug_en_i,
  output logic       lc_ctrl_strap_en_override_o,
  output lc_ctrl_pkg::lc_tx_t       lc_ctrl_lc_dft_en_o,
  output lc_ctrl_pkg::lc_tx_t       lc_ctrl_lc_nvm_debug_en_o,
  output lc_ctrl_pkg::lc_tx_t       lc_ctrl_lc_hw_debug_clr_o,
  output lc_ctrl_pkg::lc_tx_t       lc_ctrl_lc_hw_debug_en_o,
  output lc_ctrl_pkg::lc_tx_t       lc_ctrl_lc_escalate_en_o,
  output lc_ctrl_pkg::lc_tx_t       lc_ctrl_lc_check_byp_en_o,
  output rv_core_ibex_pkg::cpu_pwrmgr_t       rv_core_ibex_pwrmgr_o,
  output logic       rv_dm_ndmreset_req_o,
  output logic       pwrmgr_wakeups_o,
  output logic       i3c0_rstdet_enable_o,
  output i3c_pkg::i3c_rstdet_req_t       i3c0_rstdet_req_o,
  input  i3c_pkg::i3c_rstdet_rsp_t       i3c0_rstdet_rsp_i,
  input  rstmgr_pkg::intraip_s2p_t       rstmgr_intraip_s2p_i,
  output rstmgr_pkg::intraip_p2s_t       rstmgr_intraip_p2s_o,
  input  clkmgr_pkg::intraip_s2p_t       clkmgr_intraip_s2p_i,
  output clkmgr_pkg::intraip_p2s_t       clkmgr_intraip_p2s_o,
  input  pinmux_pkg::p2s_t       pinmux_p2s_i,
  output pinmux_pkg::s2p_t       pinmux_s2p_o,
  input  ast_intraip_pkg::s2p_t       ast_intraip_s2p_i,
  output ast_intraip_pkg::p2s_t       ast_intraip_p2s_o,
  output tlul_pkg::tl_h2d_t       pwrmgr_tl_req_o,
  input  tlul_pkg::tl_d2h_t       pwrmgr_tl_rsp_i,
  output tlul_pkg::tl_h2d_t       pinmux_tl_req_o,
  input  tlul_pkg::tl_d2h_t       pinmux_tl_rsp_i,
  output tlul_pkg::tl_h2d_t       sensor_ctrl_tl_req_o,
  input  tlul_pkg::tl_d2h_t       sensor_ctrl_tl_rsp_i,
  output tlul_pkg::tl_h2d_t       sram_ctrl_ret_regs_tl_req_o,
  input  tlul_pkg::tl_d2h_t       sram_ctrl_ret_regs_tl_rsp_i,
  output tlul_pkg::tl_h2d_t       sram_ctrl_ret_ram_tl_req_o,
  input  tlul_pkg::tl_d2h_t       sram_ctrl_ret_ram_tl_rsp_i,
  output tlul_pkg::tl_h2d_t       aon_timer_tl_req_o,
  input  tlul_pkg::tl_d2h_t       aon_timer_tl_rsp_i,
  output tlul_pkg::tl_h2d_t       sysrst_ctrl_tl_req_o,
  input  tlul_pkg::tl_d2h_t       sysrst_ctrl_tl_rsp_i,
  output tlul_pkg::tl_h2d_t       adc_ctrl_tl_req_o,
  input  tlul_pkg::tl_d2h_t       adc_ctrl_tl_rsp_i,
  input  ast_pkg::clks_osc_byp_t       clks_osc_byp_i,
  inout         rram_analog_io,
  output logic       rram_analog_pd_en_o,
  input  logic       usbdev_usb_rx_d_i,
  output logic       usbdev_usb_tx_d_o,
  output logic       usbdev_usb_tx_se0_o,
  output logic       usbdev_usb_tx_use_d_se0_o,
  output logic       usbdev_usb_rx_enable_o,

  // Interrupts from power domain Aon
  input  logic [6:0] intr_vector_pd_aon_i,

  // Alerts from power domain Aon
  output prim_alert_pkg::alert_rx_t [7:0] alert_rx_pd_aon_o,
  input  prim_alert_pkg::alert_tx_t [7:0] alert_tx_pd_aon_i,



  // Unmanaged external clocks
  input                        clk_ast_ext_i,
  input prim_mubi_pkg::mubi4_t cg_en_ast_ext_i,

  // Manual DFT signals
  input                        scan_rst_ni, // reset used for test mode
  input                        scan_en_i,
  input prim_mubi_pkg::mubi4_t scanmode_i   // lc_ctrl_pkg::On for Scan
);

  import top_earlgrey_pkg::*;
  // Compile-time random constants
  import top_earlgrey_rnd_cnst_pkg::*;

  // Local Parameters
  // local parameters for lc_ctrl
  localparam int LcCtrlNumRmaAckSigs = 2;
  // local parameters for spi_host0
  localparam int SpiHost0NumCS = 3;
  // local parameters for spi_host1
  localparam int SpiHost1NumCS = 3;
  // local parameters for ast
  localparam int unsigned AstEntropyStreams = 4;
  // local parameters for rram_macro
  localparam int RramMacroTotalDataPages = rram_ctrl_pkg::TotalDataPages;
  localparam int RramMacroDataWidth = rram_ctrl_pkg::DataWidth;
  localparam int RramMacroWordsPerPage = rram_ctrl_pkg::WordsPerPage;
  localparam int RramMacroTotalInfoPages = rram_ctrl_pkg::TotalInfoPages;
  localparam int RramMacroMaxWrWords = rram_ctrl_pkg::MaxWrWords;
  // local parameters for keymgr_dpe
  localparam int KeymgrDpeNumInstHwSlot = 4;
  localparam int KeymgrDpeNumBootStages = 4;
  localparam int KeymgrDpeNumRomDigestInputs = 1;
  localparam keymgr_dpe_pkg::kdf_engine_sel_e KeymgrDpeKdfEngineSel =
      keymgr_dpe_pkg::KdfEngineBoth;
  // local parameters for entropy_src
  localparam int EntropySrcEsFifoDepth = 2;
  localparam int unsigned EntropySrcDistrFifoDepth = 3;
  // local parameters for edn0
  localparam int unsigned Edn0NumEndPoints = 8;
  // local parameters for edn1
  localparam int unsigned Edn1NumEndPoints = 1;
  // local parameters for sram_ctrl_main
  localparam int SramCtrlMainOutstanding = 2;
  // local parameters for sram_ctrl_sec
  localparam int SramCtrlSecOutstanding = 2;
  // local parameters for rom_ctrl
  localparam bit RomCtrlFlopToKmac = 1'b0;
  // local parameters for rv_core_ibex
  localparam bit RvCoreIbexInstructionPipeline = 1'b0;
  // local parameters for sram_ctrl_meta
  localparam int SramCtrlMetaOutstanding = 2;

  // Signals
  logic  [pinmux_reg_pkg::NMioPeriphIn-1:0] mio_to_periph;
  logic [pinmux_reg_pkg::NMioPeriphOut-1:0] periph_to_mio;
  logic [pinmux_reg_pkg::NMioPeriphOut-1:0] periph_to_mio_oe;
  logic      [pinmux_reg_pkg::NDioPads-1:0] dio_to_periph;
  logic      [pinmux_reg_pkg::NDioPads-1:0] periph_to_dio;
  logic      [pinmux_reg_pkg::NDioPads-1:0] periph_to_dio_oe;
  // uart0
  logic        cio_uart0_rx_p2d;
  logic        cio_uart0_tx_d2p;
  logic        cio_uart0_tx_en_d2p;
  // uart1
  logic        cio_uart1_rx_p2d;
  logic        cio_uart1_tx_d2p;
  logic        cio_uart1_tx_en_d2p;
  // uart2
  logic        cio_uart2_rx_p2d;
  logic        cio_uart2_tx_d2p;
  logic        cio_uart2_tx_en_d2p;
  // uart3
  logic        cio_uart3_rx_p2d;
  logic        cio_uart3_tx_d2p;
  logic        cio_uart3_tx_en_d2p;
  // gpio0
  logic [31:0] cio_gpio0_gpio_p2d;
  logic [31:0] cio_gpio0_gpio_d2p;
  logic [31:0] cio_gpio0_gpio_en_d2p;
  // gpio1
  logic [31:0] cio_gpio1_gpio_p2d;
  logic [31:0] cio_gpio1_gpio_d2p;
  logic [31:0] cio_gpio1_gpio_en_d2p;
  // spi_device
  logic        cio_spi_device_sck_p2d;
  logic        cio_spi_device_csb_p2d;
  logic        cio_spi_device_tpm_csb_p2d;
  logic [3:0]  cio_spi_device_sd_p2d;
  logic [3:0]  cio_spi_device_sd_d2p;
  logic [3:0]  cio_spi_device_sd_en_d2p;
  // i2c0
  logic        cio_i2c0_sda_p2d;
  logic        cio_i2c0_scl_p2d;
  logic        cio_i2c0_sda_d2p;
  logic        cio_i2c0_sda_en_d2p;
  logic        cio_i2c0_scl_d2p;
  logic        cio_i2c0_scl_en_d2p;
  // i2c1
  logic        cio_i2c1_sda_p2d;
  logic        cio_i2c1_scl_p2d;
  logic        cio_i2c1_sda_d2p;
  logic        cio_i2c1_sda_en_d2p;
  logic        cio_i2c1_scl_d2p;
  logic        cio_i2c1_scl_en_d2p;
  // i2c2
  logic        cio_i2c2_sda_p2d;
  logic        cio_i2c2_scl_p2d;
  logic        cio_i2c2_sda_d2p;
  logic        cio_i2c2_sda_en_d2p;
  logic        cio_i2c2_scl_d2p;
  logic        cio_i2c2_scl_en_d2p;
  // i3c0
  logic        cio_i3c0_scl_p2d;
  logic        cio_i3c0_sda_p2d;
  logic        cio_i3c0_ctrl_sda_pu_d2p;
  logic        cio_i3c0_ctrl_sda_pu_en_d2p;
  logic        cio_i3c0_scl_d2p;
  logic        cio_i3c0_scl_en_d2p;
  logic        cio_i3c0_sda_d2p;
  logic        cio_i3c0_sda_en_d2p;
  // i3c1
  logic        cio_i3c1_rstdet_scl_p2d;
  logic        cio_i3c1_rstdet_sda_p2d;
  logic        cio_i3c1_scl_p2d;
  logic        cio_i3c1_sda_p2d;
  logic        cio_i3c1_ctrl_sda_pu_d2p;
  logic        cio_i3c1_ctrl_sda_pu_en_d2p;
  logic        cio_i3c1_scl_d2p;
  logic        cio_i3c1_scl_en_d2p;
  logic        cio_i3c1_sda_d2p;
  logic        cio_i3c1_sda_en_d2p;
  // rv_timer
  // otp_ctrl
  // lc_ctrl
  // alert_handler
  // spi_host0
  logic [3:0]  cio_spi_host0_sd_p2d;
  logic        cio_spi_host0_sck_d2p;
  logic        cio_spi_host0_sck_en_d2p;
  logic [2:0]  cio_spi_host0_csb_d2p;
  logic [2:0]  cio_spi_host0_csb_en_d2p;
  logic [3:0]  cio_spi_host0_sd_d2p;
  logic [3:0]  cio_spi_host0_sd_en_d2p;
  // spi_host1
  logic [3:0]  cio_spi_host1_sd_p2d;
  logic        cio_spi_host1_sck_d2p;
  logic        cio_spi_host1_sck_en_d2p;
  logic [2:0]  cio_spi_host1_csb_d2p;
  logic [2:0]  cio_spi_host1_csb_en_d2p;
  logic [3:0]  cio_spi_host1_sd_d2p;
  logic [3:0]  cio_spi_host1_sd_en_d2p;
  // usbdev
  logic        cio_usbdev_sense_p2d;
  logic        cio_usbdev_usb_dp_p2d;
  logic        cio_usbdev_usb_dn_p2d;
  logic        cio_usbdev_usb_dp_d2p;
  logic        cio_usbdev_usb_dp_en_d2p;
  logic        cio_usbdev_usb_dn_d2p;
  logic        cio_usbdev_usb_dn_en_d2p;
  // rstmgr
  // clkmgr
  // pinmux
  // ast
  // rram_ctrl
  // rram_macro
  // rv_dm
  // rv_plic
  // aes
  // hmac
  // kmac
  // otbn
  // keymgr_dpe
  // csrng
  // entropy_src
  // edn0
  // edn1
  // sram_ctrl_main
  // sram_ctrl_sec
  // rom_ctrl
  // rv_core_ibex
  // cheriot_mem_sys
  // sram_ctrl_meta


  logic [221:0] intr_vector;
  // Interrupt source list
  logic intr_uart0_tx_watermark;
  logic intr_uart0_rx_watermark;
  logic intr_uart0_tx_done;
  logic intr_uart0_rx_overflow;
  logic intr_uart0_rx_frame_err;
  logic intr_uart0_rx_break_err;
  logic intr_uart0_rx_timeout;
  logic intr_uart0_rx_parity_err;
  logic intr_uart0_tx_empty;
  logic intr_uart1_tx_watermark;
  logic intr_uart1_rx_watermark;
  logic intr_uart1_tx_done;
  logic intr_uart1_rx_overflow;
  logic intr_uart1_rx_frame_err;
  logic intr_uart1_rx_break_err;
  logic intr_uart1_rx_timeout;
  logic intr_uart1_rx_parity_err;
  logic intr_uart1_tx_empty;
  logic intr_uart2_tx_watermark;
  logic intr_uart2_rx_watermark;
  logic intr_uart2_tx_done;
  logic intr_uart2_rx_overflow;
  logic intr_uart2_rx_frame_err;
  logic intr_uart2_rx_break_err;
  logic intr_uart2_rx_timeout;
  logic intr_uart2_rx_parity_err;
  logic intr_uart2_tx_empty;
  logic intr_uart3_tx_watermark;
  logic intr_uart3_rx_watermark;
  logic intr_uart3_tx_done;
  logic intr_uart3_rx_overflow;
  logic intr_uart3_rx_frame_err;
  logic intr_uart3_rx_break_err;
  logic intr_uart3_rx_timeout;
  logic intr_uart3_rx_parity_err;
  logic intr_uart3_tx_empty;
  logic [31:0] intr_gpio0_gpio;
  logic [31:0] intr_gpio1_gpio;
  logic intr_spi_device_upload_cmdfifo_not_empty;
  logic intr_spi_device_upload_payload_not_empty;
  logic intr_spi_device_upload_payload_overflow;
  logic intr_spi_device_readbuf_watermark;
  logic intr_spi_device_readbuf_flip;
  logic intr_spi_device_tpm_header_not_empty;
  logic intr_spi_device_tpm_rdfifo_cmd_end;
  logic intr_spi_device_tpm_rdfifo_drop;
  logic intr_i2c0_fmt_threshold;
  logic intr_i2c0_rx_threshold;
  logic intr_i2c0_acq_threshold;
  logic intr_i2c0_rx_overflow;
  logic intr_i2c0_controller_halt;
  logic intr_i2c0_scl_interference;
  logic intr_i2c0_sda_interference;
  logic intr_i2c0_stretch_timeout;
  logic intr_i2c0_sda_unstable;
  logic intr_i2c0_cmd_complete;
  logic intr_i2c0_tx_stretch;
  logic intr_i2c0_tx_threshold;
  logic intr_i2c0_acq_stretch;
  logic intr_i2c0_unexp_stop;
  logic intr_i2c0_host_timeout;
  logic intr_i2c1_fmt_threshold;
  logic intr_i2c1_rx_threshold;
  logic intr_i2c1_acq_threshold;
  logic intr_i2c1_rx_overflow;
  logic intr_i2c1_controller_halt;
  logic intr_i2c1_scl_interference;
  logic intr_i2c1_sda_interference;
  logic intr_i2c1_stretch_timeout;
  logic intr_i2c1_sda_unstable;
  logic intr_i2c1_cmd_complete;
  logic intr_i2c1_tx_stretch;
  logic intr_i2c1_tx_threshold;
  logic intr_i2c1_acq_stretch;
  logic intr_i2c1_unexp_stop;
  logic intr_i2c1_host_timeout;
  logic intr_i2c2_fmt_threshold;
  logic intr_i2c2_rx_threshold;
  logic intr_i2c2_acq_threshold;
  logic intr_i2c2_rx_overflow;
  logic intr_i2c2_controller_halt;
  logic intr_i2c2_scl_interference;
  logic intr_i2c2_sda_interference;
  logic intr_i2c2_stretch_timeout;
  logic intr_i2c2_sda_unstable;
  logic intr_i2c2_cmd_complete;
  logic intr_i2c2_tx_stretch;
  logic intr_i2c2_tx_threshold;
  logic intr_i2c2_acq_stretch;
  logic intr_i2c2_unexp_stop;
  logic intr_i2c2_host_timeout;
  logic intr_i3c0_hci;
  logic intr_i3c0_targ;
  logic intr_i3c1_hci;
  logic intr_i3c1_targ;
  logic intr_rv_timer_timer_expired_hart0_timer0;
  logic intr_otp_ctrl_otp_operation_done;
  logic intr_otp_ctrl_otp_error;
  logic intr_alert_handler_classa;
  logic intr_alert_handler_classb;
  logic intr_alert_handler_classc;
  logic intr_alert_handler_classd;
  logic intr_spi_host0_error;
  logic intr_spi_host0_spi_event;
  logic intr_spi_host1_error;
  logic intr_spi_host1_spi_event;
  logic intr_usbdev_pkt_received;
  logic intr_usbdev_pkt_sent;
  logic intr_usbdev_disconnected;
  logic intr_usbdev_host_lost;
  logic intr_usbdev_link_reset;
  logic intr_usbdev_link_suspend;
  logic intr_usbdev_link_resume;
  logic intr_usbdev_av_out_empty;
  logic intr_usbdev_rx_full;
  logic intr_usbdev_av_overflow;
  logic intr_usbdev_link_in_err;
  logic intr_usbdev_rx_crc_err;
  logic intr_usbdev_rx_pid_err;
  logic intr_usbdev_rx_bitstuff_err;
  logic intr_usbdev_frame;
  logic intr_usbdev_powered;
  logic intr_usbdev_link_out_err;
  logic intr_usbdev_av_setup_empty;
  logic intr_rram_ctrl_wr_empty;
  logic intr_rram_ctrl_wr_lvl;
  logic intr_rram_ctrl_rd_full;
  logic intr_rram_ctrl_rd_lvl;
  logic intr_rram_ctrl_op_done;
  logic intr_rram_ctrl_corr1_err;
  logic intr_rram_ctrl_corr2_err;
  logic intr_hmac_hmac_done;
  logic intr_hmac_fifo_empty;
  logic intr_hmac_hmac_err;
  logic intr_kmac_kmac_done;
  logic intr_kmac_fifo_empty;
  logic intr_kmac_kmac_err;
  logic intr_otbn_done;
  logic intr_keymgr_dpe_op_done;
  logic intr_csrng_cs_cmd_req_done;
  logic intr_csrng_cs_entropy_req;
  logic intr_csrng_cs_hw_inst_exc;
  logic intr_csrng_cs_fatal_err;
  logic intr_entropy_src_es_entropy_valid;
  logic intr_entropy_src_es_health_test_failed;
  logic intr_entropy_src_es_observe_fifo_ready;
  logic intr_entropy_src_es_fatal_err;
  logic intr_edn0_edn_cmd_req_done;
  logic intr_edn0_edn_fatal_err;
  logic intr_edn1_edn_cmd_req_done;
  logic intr_edn1_edn_fatal_err;
  logic intr_cheriot_mem_sys_tbre_done;

  // Alert list
  prim_alert_pkg::alert_tx_t [alert_handler_pkg::NAlerts-1:0] alert_tx;
  prim_alert_pkg::alert_rx_t [alert_handler_pkg::NAlerts-1:0] alert_rx;

  // External connections for alert_handler
  assign alert_tx[24] = alert_tx_pd_aon_i[0];
  assign alert_tx[29] = alert_tx_pd_aon_i[1];
  assign alert_tx[30] = alert_tx_pd_aon_i[2];
  assign alert_tx[31] = alert_tx_pd_aon_i[3];
  assign alert_tx[32] = alert_tx_pd_aon_i[4];
  assign alert_tx[33] = alert_tx_pd_aon_i[5];
  assign alert_tx[34] = alert_tx_pd_aon_i[6];
  assign alert_tx[35] = alert_tx_pd_aon_i[7];
  assign alert_rx_pd_aon_o[0] = alert_rx[24];
  assign alert_rx_pd_aon_o[1] = alert_rx[29];
  assign alert_rx_pd_aon_o[2] = alert_rx[30];
  assign alert_rx_pd_aon_o[3] = alert_rx[31];
  assign alert_rx_pd_aon_o[4] = alert_rx[32];
  assign alert_rx_pd_aon_o[5] = alert_rx[33];
  assign alert_rx_pd_aon_o[6] = alert_rx[34];
  assign alert_rx_pd_aon_o[7] = alert_rx[35];

  // Define inter-module signals
  clkmgr_pkg::clkmgr_out_primary_t       ast_sns_clks;
  rstmgr_pkg::rstmgr_out_primary_t       ast_sns_rsts;
  prim_mubi_pkg::mubi4_t       ast_clk_src_sys_jen;
  logic [AstEntropyStreams-1:0] ast_rng_b;
  logic       entropy_src_entropy_src_rng_enable;
  logic       entropy_src_rng_fips;
  logic       ast_rng_val;
  prim_mubi_pkg::mubi4_t       ast_init_done;
  logic       usbdev_usb_ref_pulse;
  logic       usbdev_usb_ref_val;
  prim_mubi_pkg::mubi4_t       clkmgr_all_clk_byp_req;
  prim_mubi_pkg::mubi4_t       clkmgr_all_clk_byp_ack;
  prim_mubi_pkg::mubi4_t       clkmgr_io_clk_byp_req;
  prim_mubi_pkg::mubi4_t       clkmgr_io_clk_byp_ack;
  prim_mubi_pkg::mubi4_t       clkmgr_hi_speed_sel;
  prim_mubi_pkg::mubi4_t       clkmgr_div_step_down_req;
  alert_handler_pkg::alert_crashdump_t       alert_handler_crashdump;
  prim_esc_pkg::esc_rx_t [3:0] alert_handler_esc_rx;
  prim_esc_pkg::esc_tx_t [3:0] alert_handler_esc_tx;
  csrng_pkg::csrng_req_t [1:0] csrng_csrng_cmd_req;
  csrng_pkg::csrng_rsp_t [1:0] csrng_csrng_cmd_rsp;
  entropy_src_pkg::entropy_src_hw_if_req_t       csrng_entropy_src_hw_if_req;
  entropy_src_pkg::entropy_src_hw_if_rsp_t       csrng_entropy_src_hw_if_rsp;
  otp_ctrl_pkg::nvm_otp_key_req_t       rram_ctrl_otp_key_req;
  otp_ctrl_pkg::nvm_otp_key_rsp_t       rram_ctrl_otp_key_rsp;
  lc_ctrl_pkg::lc_nvm_rma_seed_t       lc_ctrl_lc_nvm_rma_seed;
  otp_ctrl_pkg::sram_otp_key_req_t [4:0] otp_ctrl_sram_otp_key_req;
  otp_ctrl_pkg::sram_otp_key_rsp_t [4:0] otp_ctrl_sram_otp_key_rsp;
  rom_ctrl_pkg::keymgr_data_t       rom_ctrl_keymgr_data;
  lc_ctrl_pkg::lc_tx_t       lc_ctrl_lc_nvm_rma_req;
  lc_ctrl_pkg::lc_tx_t [1:0] lc_ctrl_lc_nvm_rma_ack;
  edn_pkg::edn_req_t [Edn0NumEndPoints-1:0] edn0_edn_req;
  edn_pkg::edn_rsp_t [Edn0NumEndPoints-1:0] edn0_edn_rsp;
  edn_pkg::edn_req_t [Edn1NumEndPoints-1:0] edn1_edn_req;
  edn_pkg::edn_rsp_t [Edn1NumEndPoints-1:0] edn1_edn_rsp;
  otp_ctrl_pkg::otbn_otp_key_req_t       otp_ctrl_otbn_otp_key_req;
  otp_ctrl_pkg::otbn_otp_key_rsp_t       otp_ctrl_otbn_otp_key_rsp;
  keymgr_dpe_pkg::keymgr_dpe_creator_root_key_t       otp_ctrl_keymgr_creator_root_key;
  keymgr_dpe_pkg::keymgr_dpe_field_entropy_t       otp_ctrl_keymgr_field_entropy;
  keymgr_dpe_pkg::keymgr_dpe_creator_root_key_t       otp_ctrl_keymgr_secondary_root_key;
  keymgr_dpe_pkg::keymgr_dpe_creator_seed_t       rram_ctrl_keymgr_creator_seed;
  keymgr_dpe_pkg::keymgr_dpe_owner_seed_t       rram_ctrl_keymgr_owner_seed;
  keymgr_dpe_pkg::hw_key_req_t       keymgr_dpe_aes_key;
  keymgr_dpe_pkg::hw_key_req_t       keymgr_dpe_kmac_key;
  keymgr_dpe_pkg::wide_hw_key_req_t       keymgr_dpe_hmac_key;
  keymgr_dpe_pkg::wide_hw_key_req_t       keymgr_dpe_otbn_key;
  kmac_pkg::app_req_t [KmacNumAppIntf-1:0] kmac_app_req;
  kmac_pkg::app_rsp_t [KmacNumAppIntf-1:0] kmac_app_rsp;
  logic       kmac_en_masking;
  prim_mubi_pkg::mubi4_t       kmac_keymgr_sensitive_key;
  kmac_pkg::app_req_t       otbn_keymgr_app_req;
  kmac_pkg::app_rsp_t       otbn_keymgr_app_rsp;
  prim_mubi_pkg::mubi4_t       otbn_keymgr_sensitive_key;
  prim_mubi_pkg::mubi4_t [3:0] clkmgr_idle;
  otp_ctrl_pkg::otp_lc_data_t       otp_ctrl_otp_lc_data;
  otp_ctrl_pkg::lc_otp_program_req_t       lc_ctrl_lc_otp_program_req;
  otp_ctrl_pkg::lc_otp_program_rsp_t       lc_ctrl_lc_otp_program_rsp;
  lc_ctrl_pkg::lc_keymgr_div_t       lc_ctrl_lc_keymgr_div;
  lc_ctrl_pkg::lc_tx_t       lc_ctrl_lc_dft_en;
  lc_ctrl_pkg::lc_tx_t       lc_ctrl_lc_nvm_debug_en;
  lc_ctrl_pkg::lc_tx_t       lc_ctrl_lc_hw_debug_clr;
  lc_ctrl_pkg::lc_tx_t       lc_ctrl_lc_init_done;
  lc_ctrl_pkg::lc_tx_t       lc_ctrl_lc_hw_debug_en;
  lc_ctrl_pkg::lc_tx_t       lc_ctrl_lc_cpu_en;
  lc_ctrl_pkg::lc_tx_t       lc_ctrl_lc_keymgr_en;
  lc_ctrl_pkg::lc_tx_t       lc_ctrl_lc_escalate_en;
  lc_ctrl_pkg::lc_tx_t       lc_ctrl_lc_check_byp_en;
  lc_ctrl_pkg::lc_tx_t       lc_ctrl_lc_clk_byp_req;
  lc_ctrl_pkg::lc_tx_t       lc_ctrl_lc_clk_byp_ack;
  lc_ctrl_pkg::lc_tx_t       lc_ctrl_lc_creator_seed_sw_rw_en;
  lc_ctrl_pkg::lc_tx_t       lc_ctrl_lc_owner_seed_sw_rw_en;
  lc_ctrl_pkg::lc_tx_t       lc_ctrl_lc_iso_part_sw_rd_en;
  lc_ctrl_pkg::lc_tx_t       lc_ctrl_lc_iso_part_sw_wr_en;
  lc_ctrl_pkg::lc_tx_t       lc_ctrl_lc_seed_hw_rd_en;
  lc_ctrl_pkg::lc_tx_t       lc_ctrl_lc_rma_state;
  otp_ctrl_macro_pkg::otp_ctrl_macro_req_t       otp_ctrl_otp_macro_req;
  otp_ctrl_macro_pkg::otp_ctrl_macro_rsp_t       otp_ctrl_otp_macro_rsp;
  logic       rv_plic_msip;
  logic       rv_plic_irq;
  logic       rv_dm_debug_req;
  rv_core_ibex_pkg::cpu_crash_dump_t       rv_core_ibex_crash_dump;
  tlul_pkg::tl_h2d_t       rv_core_ibex_cored_tl_h_req;
  tlul_pkg::tl_d2h_t       rv_core_ibex_cored_tl_h_rsp;
  tlul_pkg::tl_h2d_t       rv_core_ibex_corerevbm_tl_req;
  tlul_pkg::tl_d2h_t       rv_core_ibex_corerevbm_tl_rsp;
  prim_mubi_pkg::mubi4_t       rv_core_ibex_cored_tag_h2d;
  spi_device_pkg::passthrough_req_t       spi_device_passthrough_req;
  spi_device_pkg::passthrough_rsp_t       spi_device_passthrough_rsp;
  rram_ctrl_pkg::rram_macro_req_t       rram_ctrl_rram_macro_req;
  rram_ctrl_pkg::rram_macro_rsp_t       rram_ctrl_rram_macro_rsp;
  tlul_pkg::tl_h2d_t       cheriot_mem_sys_meta_sram_tl_req;
  tlul_pkg::tl_d2h_t       cheriot_mem_sys_meta_sram_tl_rsp;
  prim_mubi_pkg::mubi4_t       cheriot_mem_sys_cored_tag_d2h;
  prim_mubi_pkg::mubi4_t       rv_core_ibex_cheriot_ena;
  prim_mubi_pkg::mubi4_t       rv_core_ibex_cheriot_ena_memsys;
  prim_mubi_pkg::mubi4_t       rv_core_ibex_cheriot_ena_memsys_shadow;
  prim_mubi_pkg::mubi4_t       rv_core_ibex_cheriot_ena_cmp;
  logic       i3c1_rstdet_enable;
  i3c_pkg::i3c_rstdet_req_t       i3c1_rstdet_req;
  i3c_pkg::i3c_rstdet_rsp_t       i3c1_rstdet_rsp;
  tlul_pkg::tl_h2d_t       main_tl_rv_core_ibex__corei_req;
  tlul_pkg::tl_d2h_t       main_tl_rv_core_ibex__corei_rsp;
  tlul_pkg::tl_h2d_t       main_tl_cheriot_mem_sys__cored_req;
  tlul_pkg::tl_d2h_t       main_tl_cheriot_mem_sys__cored_rsp;
  tlul_pkg::tl_h2d_t       main_tl_cheriot_mem_sys__tbre_req;
  tlul_pkg::tl_d2h_t       main_tl_cheriot_mem_sys__tbre_rsp;
  tlul_pkg::tl_h2d_t       main_tl_rv_dm__sba_req;
  tlul_pkg::tl_d2h_t       main_tl_rv_dm__sba_rsp;
  tlul_pkg::tl_h2d_t       rv_dm_regs_tl_d_req;
  tlul_pkg::tl_d2h_t       rv_dm_regs_tl_d_rsp;
  tlul_pkg::tl_h2d_t       rv_dm_mem_tl_d_req;
  tlul_pkg::tl_d2h_t       rv_dm_mem_tl_d_rsp;
  tlul_pkg::tl_h2d_t       rom_ctrl_rom_tl_req;
  tlul_pkg::tl_d2h_t       rom_ctrl_rom_tl_rsp;
  tlul_pkg::tl_h2d_t       rom_ctrl_regs_tl_req;
  tlul_pkg::tl_d2h_t       rom_ctrl_regs_tl_rsp;
  tlul_pkg::tl_h2d_t       main_tl_peri_req;
  tlul_pkg::tl_d2h_t       main_tl_peri_rsp;
  tlul_pkg::tl_h2d_t       spi_host0_tl_req;
  tlul_pkg::tl_d2h_t       spi_host0_tl_rsp;
  tlul_pkg::tl_h2d_t       spi_host1_tl_req;
  tlul_pkg::tl_d2h_t       spi_host1_tl_rsp;
  tlul_pkg::tl_h2d_t       i3c0_tl_req;
  tlul_pkg::tl_d2h_t       i3c0_tl_rsp;
  tlul_pkg::tl_h2d_t       i3c1_tl_req;
  tlul_pkg::tl_d2h_t       i3c1_tl_rsp;
  tlul_pkg::tl_h2d_t       usbdev_tl_req;
  tlul_pkg::tl_d2h_t       usbdev_tl_rsp;
  tlul_pkg::tl_h2d_t       rram_ctrl_core_tl_req;
  tlul_pkg::tl_d2h_t       rram_ctrl_core_tl_rsp;
  tlul_pkg::tl_h2d_t       rram_macro_prim_tl_req;
  tlul_pkg::tl_d2h_t       rram_macro_prim_tl_rsp;
  tlul_pkg::tl_h2d_t       rram_ctrl_host_tl_req;
  tlul_pkg::tl_d2h_t       rram_ctrl_host_tl_rsp;
  tlul_pkg::tl_h2d_t       hmac_tl_req;
  tlul_pkg::tl_d2h_t       hmac_tl_rsp;
  tlul_pkg::tl_h2d_t       kmac_tl_req;
  tlul_pkg::tl_d2h_t       kmac_tl_rsp;
  tlul_pkg::tl_h2d_t       aes_tl_req;
  tlul_pkg::tl_d2h_t       aes_tl_rsp;
  tlul_pkg::tl_h2d_t       entropy_src_tl_req;
  tlul_pkg::tl_d2h_t       entropy_src_tl_rsp;
  tlul_pkg::tl_h2d_t       csrng_tl_req;
  tlul_pkg::tl_d2h_t       csrng_tl_rsp;
  tlul_pkg::tl_h2d_t       edn0_tl_req;
  tlul_pkg::tl_d2h_t       edn0_tl_rsp;
  tlul_pkg::tl_h2d_t       edn1_tl_req;
  tlul_pkg::tl_d2h_t       edn1_tl_rsp;
  tlul_pkg::tl_h2d_t       rv_plic_tl_req;
  tlul_pkg::tl_d2h_t       rv_plic_tl_rsp;
  tlul_pkg::tl_h2d_t       otbn_tl_req;
  tlul_pkg::tl_d2h_t       otbn_tl_rsp;
  tlul_pkg::tl_h2d_t       keymgr_dpe_tl_req;
  tlul_pkg::tl_d2h_t       keymgr_dpe_tl_rsp;
  tlul_pkg::tl_h2d_t       rv_core_ibex_cfg_tl_d_req;
  tlul_pkg::tl_d2h_t       rv_core_ibex_cfg_tl_d_rsp;
  tlul_pkg::tl_h2d_t       sram_ctrl_main_regs_tl_req;
  tlul_pkg::tl_d2h_t       sram_ctrl_main_regs_tl_rsp;
  tlul_pkg::tl_h2d_t       sram_ctrl_main_ram_tl_req;
  tlul_pkg::tl_d2h_t       sram_ctrl_main_ram_tl_rsp;
  tlul_pkg::tl_h2d_t       sram_ctrl_sec_regs_tl_req;
  tlul_pkg::tl_d2h_t       sram_ctrl_sec_regs_tl_rsp;
  tlul_pkg::tl_h2d_t       sram_ctrl_meta_regs_tl_req;
  tlul_pkg::tl_d2h_t       sram_ctrl_meta_regs_tl_rsp;
  tlul_pkg::tl_h2d_t       sram_ctrl_sec_ram_tl_req;
  tlul_pkg::tl_d2h_t       sram_ctrl_sec_ram_tl_rsp;
  tlul_pkg::tl_h2d_t       cheriot_mem_sys_regs_tl_d_req;
  tlul_pkg::tl_d2h_t       cheriot_mem_sys_regs_tl_d_rsp;
  tlul_pkg::tl_h2d_t       cheriot_mem_sys_revbm_tl_d_req;
  tlul_pkg::tl_d2h_t       cheriot_mem_sys_revbm_tl_d_rsp;
  tlul_pkg::tl_h2d_t       uart0_tl_req;
  tlul_pkg::tl_d2h_t       uart0_tl_rsp;
  tlul_pkg::tl_h2d_t       uart1_tl_req;
  tlul_pkg::tl_d2h_t       uart1_tl_rsp;
  tlul_pkg::tl_h2d_t       uart2_tl_req;
  tlul_pkg::tl_d2h_t       uart2_tl_rsp;
  tlul_pkg::tl_h2d_t       uart3_tl_req;
  tlul_pkg::tl_d2h_t       uart3_tl_rsp;
  tlul_pkg::tl_h2d_t       i2c0_tl_req;
  tlul_pkg::tl_d2h_t       i2c0_tl_rsp;
  tlul_pkg::tl_h2d_t       i2c1_tl_req;
  tlul_pkg::tl_d2h_t       i2c1_tl_rsp;
  tlul_pkg::tl_h2d_t       i2c2_tl_req;
  tlul_pkg::tl_d2h_t       i2c2_tl_rsp;
  tlul_pkg::tl_h2d_t       gpio0_tl_req;
  tlul_pkg::tl_d2h_t       gpio0_tl_rsp;
  tlul_pkg::tl_h2d_t       gpio1_tl_req;
  tlul_pkg::tl_d2h_t       gpio1_tl_rsp;
  tlul_pkg::tl_h2d_t       spi_device_tl_req;
  tlul_pkg::tl_d2h_t       spi_device_tl_rsp;
  tlul_pkg::tl_h2d_t       rv_timer_tl_req;
  tlul_pkg::tl_d2h_t       rv_timer_tl_rsp;
  tlul_pkg::tl_h2d_t       rstmgr_tl_req;
  tlul_pkg::tl_d2h_t       rstmgr_tl_rsp;
  tlul_pkg::tl_h2d_t       clkmgr_tl_req;
  tlul_pkg::tl_d2h_t       clkmgr_tl_rsp;
  tlul_pkg::tl_h2d_t       otp_ctrl_core_tl_req;
  tlul_pkg::tl_d2h_t       otp_ctrl_core_tl_rsp;
  tlul_pkg::tl_h2d_t       lc_ctrl_regs_tl_req;
  tlul_pkg::tl_d2h_t       lc_ctrl_regs_tl_rsp;
  tlul_pkg::tl_h2d_t       alert_handler_tl_req;
  tlul_pkg::tl_d2h_t       alert_handler_tl_rsp;
  tlul_pkg::tl_h2d_t       ast_tl_req;
  tlul_pkg::tl_d2h_t       ast_tl_rsp;
  logic       ast_clk_src_sys;
  logic       ast_clk_src_io;
  logic       ast_clk_src_usb;
  clkmgr_pkg::clkmgr_out_primary_t       clkmgr_clocks;
  ast_pkg::clks_osc_byp_t       ast_clk_osc_byp;
  ast_pkg::ast_mem_cfg_primary_req_t       ast_mem_cfg_req;
  ast_pkg::ast_mem_cfg_primary_rsp_t       ast_mem_cfg_rsp;
  prim_ram_1p_pkg::ram_1p_cfg_req_t       otbn_ram_cfg_imem_req;
  prim_ram_1p_pkg::ram_1p_cfg_rsp_t       otbn_ram_cfg_imem_rsp;
  prim_ram_1p_pkg::ram_1p_cfg_req_t       otbn_ram_cfg_dmem_req;
  prim_ram_1p_pkg::ram_1p_cfg_rsp_t       otbn_ram_cfg_dmem_rsp;
  prim_ram_1p_pkg::ram_1p_cfg_req_t       i2c0_ram_cfg_req;
  prim_ram_1p_pkg::ram_1p_cfg_rsp_t       i2c0_ram_cfg_rsp;
  prim_ram_1p_pkg::ram_1p_cfg_req_t       i2c1_ram_cfg_req;
  prim_ram_1p_pkg::ram_1p_cfg_rsp_t       i2c1_ram_cfg_rsp;
  prim_ram_1p_pkg::ram_1p_cfg_req_t       i2c2_ram_cfg_req;
  prim_ram_1p_pkg::ram_1p_cfg_rsp_t       i2c2_ram_cfg_rsp;
  prim_ram_1p_pkg::ram_1p_cfg_req_t       i3c0_ram_cfg_req;
  prim_ram_1p_pkg::ram_1p_cfg_rsp_t       i3c0_ram_cfg_rsp;
  prim_ram_1p_pkg::ram_1p_cfg_req_t       i3c0_dat_cfg_req;
  prim_ram_1p_pkg::ram_1p_cfg_rsp_t       i3c0_dat_cfg_rsp;
  prim_ram_1p_pkg::ram_1p_cfg_req_t       i3c0_dct_cfg_req;
  prim_ram_1p_pkg::ram_1p_cfg_rsp_t       i3c0_dct_cfg_rsp;
  prim_ram_1p_pkg::ram_1p_cfg_req_t       i3c1_ram_cfg_req;
  prim_ram_1p_pkg::ram_1p_cfg_rsp_t       i3c1_ram_cfg_rsp;
  prim_ram_1p_pkg::ram_1p_cfg_req_t       i3c1_dat_cfg_req;
  prim_ram_1p_pkg::ram_1p_cfg_rsp_t       i3c1_dat_cfg_rsp;
  prim_ram_1p_pkg::ram_1p_cfg_req_t       i3c1_dct_cfg_req;
  prim_ram_1p_pkg::ram_1p_cfg_rsp_t       i3c1_dct_cfg_rsp;
  prim_ram_1p_pkg::ram_1p_cfg_req_t       usbdev_ram_cfg_req;
  prim_ram_1p_pkg::ram_1p_cfg_rsp_t       usbdev_ram_cfg_rsp;
  prim_ram_1p_pkg::ram_1p_cfg_req_t [RvCoreIbexICacheNWays-1:0] rv_core_ibex_ram_cfg_icache_tag_req;
  prim_ram_1p_pkg::ram_1p_cfg_rsp_t [RvCoreIbexICacheNWays-1:0] rv_core_ibex_ram_cfg_icache_tag_rsp;
  prim_ram_1p_pkg::ram_1p_cfg_req_t [RvCoreIbexICacheNWays-1:0] rv_core_ibex_ram_cfg_icache_data_req;
  prim_ram_1p_pkg::ram_1p_cfg_rsp_t [RvCoreIbexICacheNWays-1:0] rv_core_ibex_ram_cfg_icache_data_rsp;
  prim_ram_1p_pkg::ram_1p_cfg_req_t [SramCtrlMainNumRamInst-1:0] sram_ctrl_main_ram_cfg_req;
  prim_ram_1p_pkg::ram_1p_cfg_rsp_t [SramCtrlMainNumRamInst-1:0] sram_ctrl_main_ram_cfg_rsp;
  prim_ram_1p_pkg::ram_1p_cfg_req_t [SramCtrlSecNumRamInst-1:0] sram_ctrl_sec_ram_cfg_req;
  prim_ram_1p_pkg::ram_1p_cfg_rsp_t [SramCtrlSecNumRamInst-1:0] sram_ctrl_sec_ram_cfg_rsp;
  prim_ram_1p_pkg::ram_1p_cfg_req_t [SramCtrlMetaNumRamInst-1:0] sram_ctrl_meta_ram_cfg_req;
  prim_ram_1p_pkg::ram_1p_cfg_rsp_t [SramCtrlMetaNumRamInst-1:0] sram_ctrl_meta_ram_cfg_rsp;
  prim_ram_1r1w_pkg::ram_1r1w_cfg_req_t       spi_device_ram_cfg_sys2spi_req;
  prim_ram_1r1w_pkg::ram_1r1w_cfg_rsp_t       spi_device_ram_cfg_sys2spi_rsp;
  prim_ram_1r1w_pkg::ram_1r1w_cfg_req_t       spi_device_ram_cfg_spi2sys_req;
  prim_ram_1r1w_pkg::ram_1r1w_cfg_rsp_t       spi_device_ram_cfg_spi2sys_rsp;
  prim_rom_pkg::rom_cfg_req_t       rom_ctrl_rom_cfg_req;
  prim_rom_pkg::rom_cfg_rsp_t       rom_ctrl_rom_cfg_rsp;
  clkmgr_pkg::clkmgr_cg_en_primary_t       clkmgr_cg_en;
  rstmgr_pkg::rstmgr_out_primary_t       rstmgr_resets;
  rstmgr_pkg::rstmgr_rst_en_primary_t       rstmgr_rst_en;
  logic       rv_core_ibex_irq_timer;
  logic [31:0] rv_core_ibex_hart_id;
  logic [31:0] rv_core_ibex_boot_addr;
  otp_ctrl_part_pkg::otp_broadcast_t       otp_ctrl_otp_broadcast;
  otp_ctrl_pkg::otp_device_id_t       lc_ctrl_otp_device_id;
  otp_ctrl_pkg::otp_manuf_state_t       lc_ctrl_otp_manuf_state;
  keymgr_dpe_pkg::keymgr_dpe_device_id_t       keymgr_dpe_device_id;
  prim_mubi_pkg::mubi8_t       sram_ctrl_main_otp_en_sram_ifetch;
  prim_mubi_pkg::mubi8_t       sram_ctrl_sec_otp_en_sram_ifetch;
  prim_mubi_pkg::mubi8_t       rv_dm_otp_dis_rv_dm_late_debug;

  // Create mixed connections to ports
  assign ast_init_done_o = ast_init_done;
  assign alert_handler_esc_rx[3] = alert_handler_esc_rx_i;
  assign alert_handler_esc_tx_o = alert_handler_esc_tx[3];
  assign otp_ctrl_sram_otp_key_req[2] = otp_ctrl_sram_otp_key_req_i;
  assign otp_ctrl_sram_otp_key_rsp_o = otp_ctrl_sram_otp_key_rsp[2];
  assign lc_ctrl_lc_dft_en_o = lc_ctrl_lc_dft_en;
  assign lc_ctrl_lc_nvm_debug_en_o = lc_ctrl_lc_nvm_debug_en;
  assign lc_ctrl_lc_hw_debug_clr_o = lc_ctrl_lc_hw_debug_clr;
  assign lc_ctrl_lc_hw_debug_en_o = lc_ctrl_lc_hw_debug_en;
  assign lc_ctrl_lc_escalate_en_o = lc_ctrl_lc_escalate_en;
  assign lc_ctrl_lc_check_byp_en_o = lc_ctrl_lc_check_byp_en;
  assign ast_clk_osc_byp = clks_osc_byp_i;


  // OTP HW_CFG* Broadcast signals.
  // TODO(#6713): The actual struct breakout and mapping currently needs to
  // be performed by hand.
  assign sram_ctrl_main_otp_en_sram_ifetch =
      otp_ctrl_otp_broadcast.hw_cfg1_data.en_sram_ifetch;
  assign sram_ctrl_sec_otp_en_sram_ifetch =
      otp_ctrl_otp_broadcast.hw_cfg1_data.en_sram_ifetch;
  assign rv_dm_otp_dis_rv_dm_late_debug =
      otp_ctrl_otp_broadcast.hw_cfg1_data.dis_rv_dm_late_debug;
  assign lc_ctrl_otp_device_id =
      otp_ctrl_otp_broadcast.hw_cfg0_data.device_id;
  assign lc_ctrl_otp_manuf_state =
      otp_ctrl_otp_broadcast.hw_cfg0_data.manuf_state;
  assign keymgr_dpe_device_id =
      otp_ctrl_otp_broadcast.hw_cfg0_data.device_id;

  logic unused_otp_broadcast_bits;
  assign unused_otp_broadcast_bits = ^{
    otp_ctrl_otp_broadcast.valid,
    otp_ctrl_otp_broadcast.hw_cfg0_data.hw_cfg0_digest,
    otp_ctrl_otp_broadcast.hw_cfg1_data.hw_cfg1_digest,
    otp_ctrl_otp_broadcast.hw_cfg1_data.unallocated
  };


  // Ibex-specific assignments
  // TODO: This should be further automated in the future.
  assign rv_core_ibex_irq_timer = intr_rv_timer_timer_expired_hart0_timer0;
  assign rv_core_ibex_hart_id = '0;

  assign rv_core_ibex_boot_addr = tl_main_pkg::ADDR_SPACE_ROM_CTRL__ROM;


  // Alert handler low power groups (LPGs)
  prim_mubi_pkg::mubi4_t [alert_handler_pkg::NLpg-1:0] lpg_cg_en;
  prim_mubi_pkg::mubi4_t [alert_handler_pkg::NLpg-1:0] lpg_rst_en;

  // peri_lc_io_div4_Main
  assign lpg_cg_en[0] = clkmgr_cg_en.io_div4_peri;
  assign lpg_rst_en[0] = rstmgr_rst_en.lc_io_div4[rstmgr_pkg::DomainMainSel];
  // peri_spi_device_Main
  assign lpg_cg_en[1] = clkmgr_cg_en.io_div4_peri;
  assign lpg_rst_en[1] = rstmgr_rst_en.spi_device;
  // peri_i2c0_Main
  assign lpg_cg_en[2] = clkmgr_cg_en.io_div4_peri;
  assign lpg_rst_en[2] = rstmgr_rst_en.i2c0;
  // peri_i2c1_Main
  assign lpg_cg_en[3] = clkmgr_cg_en.io_div4_peri;
  assign lpg_rst_en[3] = rstmgr_rst_en.i2c1;
  // peri_i2c2_Main
  assign lpg_cg_en[4] = clkmgr_cg_en.io_div4_peri;
  assign lpg_rst_en[4] = rstmgr_rst_en.i2c2;
  // peri_i3c0_Main
  assign lpg_cg_en[5] = clkmgr_cg_en.io_peri;
  assign lpg_rst_en[5] = rstmgr_rst_en.i3c0;
  // peri_lc_aon_Aon
  assign lpg_cg_en[6] = clkmgr_cg_en.aon_peri;
  assign lpg_rst_en[6] = rstmgr_rst_en.lc_aon[rstmgr_pkg::DomainAonSel];
  // peri_i3c1_Main
  assign lpg_cg_en[7] = clkmgr_cg_en.io_peri;
  assign lpg_rst_en[7] = rstmgr_rst_en.i3c1;
  // peri_lc_aon_Main
  assign lpg_cg_en[8] = clkmgr_cg_en.aon_gated_peri;
  assign lpg_rst_en[8] = rstmgr_rst_en.lc_aon[rstmgr_pkg::DomainMainSel];
  // timers_lc_io_div4_Main
  assign lpg_cg_en[9] = clkmgr_cg_en.io_div4_timers;
  assign lpg_rst_en[9] = rstmgr_rst_en.lc_io_div4[rstmgr_pkg::DomainMainSel];
  // secure_lc_io_div4_Main
  assign lpg_cg_en[10] = clkmgr_cg_en.io_div4_secure;
  assign lpg_rst_en[10] = rstmgr_rst_en.lc_io_div4[rstmgr_pkg::DomainMainSel];
  // peri_spi_host0_Main
  assign lpg_cg_en[11] = clkmgr_cg_en.io_peri;
  assign lpg_rst_en[11] = rstmgr_rst_en.spi_host0;
  // spi_host1_spi_host1_Main
  assign lpg_cg_en[12] = clkmgr_cg_en.io_spi_host1;
  assign lpg_rst_en[12] = rstmgr_rst_en.spi_host1;
  // peri_usb_Main
  assign lpg_cg_en[13] = clkmgr_cg_en.usb_peri;
  assign lpg_rst_en[13] = rstmgr_rst_en.usb;
  // powerup_por_io_div4_Aon
  assign lpg_cg_en[14] = clkmgr_cg_en.io_div4_powerup;
  assign lpg_rst_en[14] = rstmgr_rst_en.por_io_div4[rstmgr_pkg::DomainAonSel];
  // powerup_lc_io_div4_Main
  assign lpg_cg_en[15] = clkmgr_cg_en.io_div4_powerup;
  assign lpg_rst_en[15] = rstmgr_rst_en.lc_io_div4[rstmgr_pkg::DomainMainSel];
  // powerup_por_aon_Aon
  assign lpg_cg_en[16] = clkmgr_cg_en.aon_powerup;
  assign lpg_rst_en[16] = rstmgr_rst_en.por_aon[rstmgr_pkg::DomainAonSel];
  // secure_lc_io_div4_Aon
  assign lpg_cg_en[17] = clkmgr_cg_en.io_div4_secure;
  assign lpg_rst_en[17] = rstmgr_rst_en.lc_io_div4[rstmgr_pkg::DomainAonSel];
  // peri_lc_io_div4_Aon
  assign lpg_cg_en[18] = clkmgr_cg_en.io_div4_peri;
  assign lpg_rst_en[18] = rstmgr_rst_en.lc_io_div4[rstmgr_pkg::DomainAonSel];
  // powerup_lc_io_div4_Aon
  assign lpg_cg_en[19] = clkmgr_cg_en.io_div4_powerup;
  assign lpg_rst_en[19] = rstmgr_rst_en.lc_io_div4[rstmgr_pkg::DomainAonSel];
  // timers_lc_io_div4_Aon
  assign lpg_cg_en[20] = clkmgr_cg_en.io_div4_timers;
  assign lpg_rst_en[20] = rstmgr_rst_en.lc_io_div4[rstmgr_pkg::DomainAonSel];
  // infra_lc_io_div4_Main
  assign lpg_cg_en[21] = clkmgr_cg_en.io_div4_infra;
  assign lpg_rst_en[21] = rstmgr_rst_en.lc_io_div4[rstmgr_pkg::DomainMainSel];
  // infra_lc_io_div4_Aon
  assign lpg_cg_en[22] = clkmgr_cg_en.io_div4_infra;
  assign lpg_rst_en[22] = rstmgr_rst_en.lc_io_div4[rstmgr_pkg::DomainAonSel];
  // infra_lc_Main
  assign lpg_cg_en[23] = clkmgr_cg_en.main_infra;
  assign lpg_rst_en[23] = rstmgr_rst_en.lc;
  // infra_sys_Main
  assign lpg_cg_en[24] = clkmgr_cg_en.main_infra;
  assign lpg_rst_en[24] = rstmgr_rst_en.sys;
  // secure_lc_Main
  assign lpg_cg_en[25] = clkmgr_cg_en.main_secure;
  assign lpg_rst_en[25] = rstmgr_rst_en.lc;
  // aes_trans_lc_Main
  assign lpg_cg_en[26] = clkmgr_cg_en.main_aes;
  assign lpg_rst_en[26] = rstmgr_rst_en.lc;
  // hmac_trans_lc_Main
  assign lpg_cg_en[27] = clkmgr_cg_en.main_hmac;
  assign lpg_rst_en[27] = rstmgr_rst_en.lc;
  // kmac_trans_lc_Main
  assign lpg_cg_en[28] = clkmgr_cg_en.main_kmac;
  assign lpg_rst_en[28] = rstmgr_rst_en.lc;
  // otbn_trans_lc_Main
  assign lpg_cg_en[29] = clkmgr_cg_en.main_otbn;
  assign lpg_rst_en[29] = rstmgr_rst_en.lc;

// Tie off unused clock- and reset enables
//VCS coverage off
// pragma coverage off
  prim_mubi_pkg::mubi4_t [7:0] unused_cg_en;
  prim_mubi_pkg::mubi4_t [11:0] unused_rst_en;

  assign unused_cg_en[0] = clkmgr_cg_en.aon_gated_powerup;
  assign unused_cg_en[1] = clkmgr_cg_en.aon_secure;
  assign unused_cg_en[2] = clkmgr_cg_en.aon_timers;
  assign unused_cg_en[3] = clkmgr_cg_en.io_infra;
  assign unused_cg_en[4] = clkmgr_cg_en.io_powerup;
  assign unused_cg_en[5] = clkmgr_cg_en.main_powerup;
  assign unused_cg_en[6] = clkmgr_cg_en.usb_infra;
  assign unused_cg_en[7] = clkmgr_cg_en.usb_powerup;

  assign unused_rst_en[0] = rstmgr_rst_en.lc_io;
  assign unused_rst_en[1] = rstmgr_rst_en.lc_io_div4_shadowed[rstmgr_pkg::DomainAonSel];
  assign unused_rst_en[2] = rstmgr_rst_en.lc_io_div4_shadowed[rstmgr_pkg::DomainMainSel];
  assign unused_rst_en[3] = rstmgr_rst_en.lc_shadowed;
  assign unused_rst_en[4] = rstmgr_rst_en.lc_usb;
  assign unused_rst_en[5] = rstmgr_rst_en.por;
  assign unused_rst_en[6] = rstmgr_rst_en.por_aon[rstmgr_pkg::DomainMainSel];
  assign unused_rst_en[7] = rstmgr_rst_en.por_io;
  assign unused_rst_en[8] = rstmgr_rst_en.por_io_div4[rstmgr_pkg::DomainMainSel];
  assign unused_rst_en[9] = rstmgr_rst_en.por_usb;
  assign unused_rst_en[10] = rstmgr_rst_en.sys_io_div4;
  assign unused_rst_en[11] = rstmgr_rst_en.usb_aon;
// pragma coverage on
//VCS coverage on



  // Instantiation of IPs
  uart #(
    .AlertAsyncOn(alert_handler_reg_pkg::AsyncOn[0]),
    .AlertSkewCycles(top_pkg::AlertSkewCycles)
  ) u_uart0 (
    // Clock and reset connections
    .clk_i(clkmgr_clocks.clk_io_div4_peri),
    .rst_ni(rstmgr_resets.rst_lc_io_div4_n),

    // Interrupts
    .intr_tx_watermark_o (intr_uart0_tx_watermark),
    .intr_rx_watermark_o (intr_uart0_rx_watermark),
    .intr_tx_done_o      (intr_uart0_tx_done),
    .intr_rx_overflow_o  (intr_uart0_rx_overflow),
    .intr_rx_frame_err_o (intr_uart0_rx_frame_err),
    .intr_rx_break_err_o (intr_uart0_rx_break_err),
    .intr_rx_timeout_o   (intr_uart0_rx_timeout),
    .intr_rx_parity_err_o(intr_uart0_rx_parity_err),
    .intr_tx_empty_o     (intr_uart0_tx_empty),

    // alert_handler[0]: fatal_fault
    .alert_tx_o(alert_tx[0]),
    .alert_rx_i(alert_rx[0]),

    // CIO inputs
    .cio_rx_i   (cio_uart0_rx_p2d),

    // CIO outputs
    .cio_tx_o   (cio_uart0_tx_d2p),
    .cio_tx_en_o(cio_uart0_tx_en_d2p),

    // Inter-module signals
    .lsio_trigger_o(),
    .racl_policies_i(top_racl_pkg::RACL_POLICY_VEC_DEFAULT),
    .racl_error_o(),
    .tl_i(uart0_tl_req),
    .tl_o(uart0_tl_rsp)
  );

  uart #(
    .AlertAsyncOn(alert_handler_reg_pkg::AsyncOn[1]),
    .AlertSkewCycles(top_pkg::AlertSkewCycles)
  ) u_uart1 (
    // Clock and reset connections
    .clk_i(clkmgr_clocks.clk_io_div4_peri),
    .rst_ni(rstmgr_resets.rst_lc_io_div4_n),

    // Interrupts
    .intr_tx_watermark_o (intr_uart1_tx_watermark),
    .intr_rx_watermark_o (intr_uart1_rx_watermark),
    .intr_tx_done_o      (intr_uart1_tx_done),
    .intr_rx_overflow_o  (intr_uart1_rx_overflow),
    .intr_rx_frame_err_o (intr_uart1_rx_frame_err),
    .intr_rx_break_err_o (intr_uart1_rx_break_err),
    .intr_rx_timeout_o   (intr_uart1_rx_timeout),
    .intr_rx_parity_err_o(intr_uart1_rx_parity_err),
    .intr_tx_empty_o     (intr_uart1_tx_empty),

    // alert_handler[1]: fatal_fault
    .alert_tx_o(alert_tx[1]),
    .alert_rx_i(alert_rx[1]),

    // CIO inputs
    .cio_rx_i   (cio_uart1_rx_p2d),

    // CIO outputs
    .cio_tx_o   (cio_uart1_tx_d2p),
    .cio_tx_en_o(cio_uart1_tx_en_d2p),

    // Inter-module signals
    .lsio_trigger_o(),
    .racl_policies_i(top_racl_pkg::RACL_POLICY_VEC_DEFAULT),
    .racl_error_o(),
    .tl_i(uart1_tl_req),
    .tl_o(uart1_tl_rsp)
  );

  uart #(
    .AlertAsyncOn(alert_handler_reg_pkg::AsyncOn[2]),
    .AlertSkewCycles(top_pkg::AlertSkewCycles)
  ) u_uart2 (
    // Clock and reset connections
    .clk_i(clkmgr_clocks.clk_io_div4_peri),
    .rst_ni(rstmgr_resets.rst_lc_io_div4_n),

    // Interrupts
    .intr_tx_watermark_o (intr_uart2_tx_watermark),
    .intr_rx_watermark_o (intr_uart2_rx_watermark),
    .intr_tx_done_o      (intr_uart2_tx_done),
    .intr_rx_overflow_o  (intr_uart2_rx_overflow),
    .intr_rx_frame_err_o (intr_uart2_rx_frame_err),
    .intr_rx_break_err_o (intr_uart2_rx_break_err),
    .intr_rx_timeout_o   (intr_uart2_rx_timeout),
    .intr_rx_parity_err_o(intr_uart2_rx_parity_err),
    .intr_tx_empty_o     (intr_uart2_tx_empty),

    // alert_handler[2]: fatal_fault
    .alert_tx_o(alert_tx[2]),
    .alert_rx_i(alert_rx[2]),

    // CIO inputs
    .cio_rx_i   (cio_uart2_rx_p2d),

    // CIO outputs
    .cio_tx_o   (cio_uart2_tx_d2p),
    .cio_tx_en_o(cio_uart2_tx_en_d2p),

    // Inter-module signals
    .lsio_trigger_o(),
    .racl_policies_i(top_racl_pkg::RACL_POLICY_VEC_DEFAULT),
    .racl_error_o(),
    .tl_i(uart2_tl_req),
    .tl_o(uart2_tl_rsp)
  );

  uart #(
    .AlertAsyncOn(alert_handler_reg_pkg::AsyncOn[3]),
    .AlertSkewCycles(top_pkg::AlertSkewCycles)
  ) u_uart3 (
    // Clock and reset connections
    .clk_i(clkmgr_clocks.clk_io_div4_peri),
    .rst_ni(rstmgr_resets.rst_lc_io_div4_n),

    // Interrupts
    .intr_tx_watermark_o (intr_uart3_tx_watermark),
    .intr_rx_watermark_o (intr_uart3_rx_watermark),
    .intr_tx_done_o      (intr_uart3_tx_done),
    .intr_rx_overflow_o  (intr_uart3_rx_overflow),
    .intr_rx_frame_err_o (intr_uart3_rx_frame_err),
    .intr_rx_break_err_o (intr_uart3_rx_break_err),
    .intr_rx_timeout_o   (intr_uart3_rx_timeout),
    .intr_rx_parity_err_o(intr_uart3_rx_parity_err),
    .intr_tx_empty_o     (intr_uart3_tx_empty),

    // alert_handler[3]: fatal_fault
    .alert_tx_o(alert_tx[3]),
    .alert_rx_i(alert_rx[3]),

    // CIO inputs
    .cio_rx_i   (cio_uart3_rx_p2d),

    // CIO outputs
    .cio_tx_o   (cio_uart3_tx_d2p),
    .cio_tx_en_o(cio_uart3_tx_en_d2p),

    // Inter-module signals
    .lsio_trigger_o(),
    .racl_policies_i(top_racl_pkg::RACL_POLICY_VEC_DEFAULT),
    .racl_error_o(),
    .tl_i(uart3_tl_req),
    .tl_o(uart3_tl_rsp)
  );

  gpio #(
    .AlertAsyncOn(alert_handler_reg_pkg::AsyncOn[4]),
    .AlertSkewCycles(top_pkg::AlertSkewCycles),
    .GpioAsyncOn(Gpio0GpioAsyncOn),
    .GpioAsHwStrapsEn(Gpio0GpioAsHwStrapsEn)
  ) u_gpio0 (
    // Clock and reset connections
    .clk_i(clkmgr_clocks.clk_io_div4_peri),
    .rst_ni(rstmgr_resets.rst_lc_io_div4_n),

    // Interrupts
    .intr_gpio_o(intr_gpio0_gpio),

    // alert_handler[4]: fatal_fault
    .alert_tx_o(alert_tx[4]),
    .alert_rx_i(alert_rx[4]),

    // CIO inputs
    .cio_gpio_i   (cio_gpio0_gpio_p2d),

    // CIO outputs
    .cio_gpio_o   (cio_gpio0_gpio_d2p),
    .cio_gpio_en_o(cio_gpio0_gpio_en_d2p),

    // Inter-module signals
    .strap_en_i(1'b0),
    .sampled_straps_o(),
    .racl_policies_i(top_racl_pkg::RACL_POLICY_VEC_DEFAULT),
    .racl_error_o(),
    .tl_i(gpio0_tl_req),
    .tl_o(gpio0_tl_rsp)
  );

  gpio #(
    .AlertAsyncOn(alert_handler_reg_pkg::AsyncOn[5]),
    .AlertSkewCycles(top_pkg::AlertSkewCycles),
    .GpioAsyncOn(Gpio1GpioAsyncOn),
    .GpioAsHwStrapsEn(Gpio1GpioAsHwStrapsEn)
  ) u_gpio1 (
    // Clock and reset connections
    .clk_i(clkmgr_clocks.clk_io_div4_peri),
    .rst_ni(rstmgr_resets.rst_lc_io_div4_n),

    // Interrupts
    .intr_gpio_o(intr_gpio1_gpio),

    // alert_handler[5]: fatal_fault
    .alert_tx_o(alert_tx[5]),
    .alert_rx_i(alert_rx[5]),

    // CIO inputs
    .cio_gpio_i   (cio_gpio1_gpio_p2d),

    // CIO outputs
    .cio_gpio_o   (cio_gpio1_gpio_d2p),
    .cio_gpio_en_o(cio_gpio1_gpio_en_d2p),

    // Inter-module signals
    .strap_en_i(1'b0),
    .sampled_straps_o(),
    .racl_policies_i(top_racl_pkg::RACL_POLICY_VEC_DEFAULT),
    .racl_error_o(),
    .tl_i(gpio1_tl_req),
    .tl_o(gpio1_tl_rsp)
  );

  spi_device #(
    .AlertAsyncOn(alert_handler_reg_pkg::AsyncOn[6]),
    .AlertSkewCycles(top_pkg::AlertSkewCycles),
    .SramType(SpiDeviceSramType)
  ) u_spi_device (
    // Clock and reset connections
    .clk_i(clkmgr_clocks.clk_io_div4_peri),
    .scan_clk_i(clkmgr_clocks.clk_io_div4_peri),
    .rst_ni(rstmgr_resets.rst_spi_device_n),

    // DFT/scan connections
    .scanmode_i,
    .scan_rst_ni,

    // Interrupts
    .intr_upload_cmdfifo_not_empty_o(intr_spi_device_upload_cmdfifo_not_empty),
    .intr_upload_payload_not_empty_o(intr_spi_device_upload_payload_not_empty),
    .intr_upload_payload_overflow_o (intr_spi_device_upload_payload_overflow),
    .intr_readbuf_watermark_o       (intr_spi_device_readbuf_watermark),
    .intr_readbuf_flip_o            (intr_spi_device_readbuf_flip),
    .intr_tpm_header_not_empty_o    (intr_spi_device_tpm_header_not_empty),
    .intr_tpm_rdfifo_cmd_end_o      (intr_spi_device_tpm_rdfifo_cmd_end),
    .intr_tpm_rdfifo_drop_o         (intr_spi_device_tpm_rdfifo_drop),

    // alert_handler[6]: fatal_fault
    .alert_tx_o(alert_tx[6]),
    .alert_rx_i(alert_rx[6]),

    // CIO inputs
    .cio_sck_i       (cio_spi_device_sck_p2d),
    .cio_csb_i       (cio_spi_device_csb_p2d),
    .cio_tpm_csb_i   (cio_spi_device_tpm_csb_p2d),
    .cio_sd_i        (cio_spi_device_sd_p2d),

    // CIO outputs
    .cio_sd_o        (cio_spi_device_sd_d2p),
    .cio_sd_en_o     (cio_spi_device_sd_en_d2p),

    // Inter-module signals
    .ram_cfg_sys2spi_i(spi_device_ram_cfg_sys2spi_req),
    .ram_cfg_sys2spi_o(spi_device_ram_cfg_sys2spi_rsp),
    .ram_cfg_spi2sys_i(spi_device_ram_cfg_spi2sys_req),
    .ram_cfg_spi2sys_o(spi_device_ram_cfg_spi2sys_rsp),
    .passthrough_o(spi_device_passthrough_req),
    .passthrough_i(spi_device_passthrough_rsp),
    .mbist_en_i('0),
    .sck_monitor_o(),
    .racl_policies_i(top_racl_pkg::RACL_POLICY_VEC_DEFAULT),
    .racl_error_o(),
    .tl_i(spi_device_tl_req),
    .tl_o(spi_device_tl_rsp)
  );

  i2c #(
    .AlertAsyncOn(alert_handler_reg_pkg::AsyncOn[7]),
    .AlertSkewCycles(top_pkg::AlertSkewCycles),
    .InputDelayCycles(I2c0InputDelayCycles)
  ) u_i2c0 (
    // Clock and reset connections
    .clk_i(clkmgr_clocks.clk_io_div4_peri),
    .rst_ni(rstmgr_resets.rst_i2c0_n),

    // Interrupts
    .intr_fmt_threshold_o   (intr_i2c0_fmt_threshold),
    .intr_rx_threshold_o    (intr_i2c0_rx_threshold),
    .intr_acq_threshold_o   (intr_i2c0_acq_threshold),
    .intr_rx_overflow_o     (intr_i2c0_rx_overflow),
    .intr_controller_halt_o (intr_i2c0_controller_halt),
    .intr_scl_interference_o(intr_i2c0_scl_interference),
    .intr_sda_interference_o(intr_i2c0_sda_interference),
    .intr_stretch_timeout_o (intr_i2c0_stretch_timeout),
    .intr_sda_unstable_o    (intr_i2c0_sda_unstable),
    .intr_cmd_complete_o    (intr_i2c0_cmd_complete),
    .intr_tx_stretch_o      (intr_i2c0_tx_stretch),
    .intr_tx_threshold_o    (intr_i2c0_tx_threshold),
    .intr_acq_stretch_o     (intr_i2c0_acq_stretch),
    .intr_unexp_stop_o      (intr_i2c0_unexp_stop),
    .intr_host_timeout_o    (intr_i2c0_host_timeout),

    // alert_handler[7]: fatal_fault
    .alert_tx_o(alert_tx[7]),
    .alert_rx_i(alert_rx[7]),

    // CIO inputs
    .cio_sda_i   (cio_i2c0_sda_p2d),
    .cio_scl_i   (cio_i2c0_scl_p2d),

    // CIO outputs
    .cio_sda_o   (cio_i2c0_sda_d2p),
    .cio_sda_en_o(cio_i2c0_sda_en_d2p),
    .cio_scl_o   (cio_i2c0_scl_d2p),
    .cio_scl_en_o(cio_i2c0_scl_en_d2p),

    // Inter-module signals
    .ram_cfg_i(i2c0_ram_cfg_req),
    .ram_cfg_o(i2c0_ram_cfg_rsp),
    .lsio_trigger_o(),
    .racl_policies_i(top_racl_pkg::RACL_POLICY_VEC_DEFAULT),
    .racl_error_o(),
    .tl_i(i2c0_tl_req),
    .tl_o(i2c0_tl_rsp)
  );

  i2c #(
    .AlertAsyncOn(alert_handler_reg_pkg::AsyncOn[8]),
    .AlertSkewCycles(top_pkg::AlertSkewCycles),
    .InputDelayCycles(I2c1InputDelayCycles)
  ) u_i2c1 (
    // Clock and reset connections
    .clk_i(clkmgr_clocks.clk_io_div4_peri),
    .rst_ni(rstmgr_resets.rst_i2c1_n),

    // Interrupts
    .intr_fmt_threshold_o   (intr_i2c1_fmt_threshold),
    .intr_rx_threshold_o    (intr_i2c1_rx_threshold),
    .intr_acq_threshold_o   (intr_i2c1_acq_threshold),
    .intr_rx_overflow_o     (intr_i2c1_rx_overflow),
    .intr_controller_halt_o (intr_i2c1_controller_halt),
    .intr_scl_interference_o(intr_i2c1_scl_interference),
    .intr_sda_interference_o(intr_i2c1_sda_interference),
    .intr_stretch_timeout_o (intr_i2c1_stretch_timeout),
    .intr_sda_unstable_o    (intr_i2c1_sda_unstable),
    .intr_cmd_complete_o    (intr_i2c1_cmd_complete),
    .intr_tx_stretch_o      (intr_i2c1_tx_stretch),
    .intr_tx_threshold_o    (intr_i2c1_tx_threshold),
    .intr_acq_stretch_o     (intr_i2c1_acq_stretch),
    .intr_unexp_stop_o      (intr_i2c1_unexp_stop),
    .intr_host_timeout_o    (intr_i2c1_host_timeout),

    // alert_handler[8]: fatal_fault
    .alert_tx_o(alert_tx[8]),
    .alert_rx_i(alert_rx[8]),

    // CIO inputs
    .cio_sda_i   (cio_i2c1_sda_p2d),
    .cio_scl_i   (cio_i2c1_scl_p2d),

    // CIO outputs
    .cio_sda_o   (cio_i2c1_sda_d2p),
    .cio_sda_en_o(cio_i2c1_sda_en_d2p),
    .cio_scl_o   (cio_i2c1_scl_d2p),
    .cio_scl_en_o(cio_i2c1_scl_en_d2p),

    // Inter-module signals
    .ram_cfg_i(i2c1_ram_cfg_req),
    .ram_cfg_o(i2c1_ram_cfg_rsp),
    .lsio_trigger_o(),
    .racl_policies_i(top_racl_pkg::RACL_POLICY_VEC_DEFAULT),
    .racl_error_o(),
    .tl_i(i2c1_tl_req),
    .tl_o(i2c1_tl_rsp)
  );

  i2c #(
    .AlertAsyncOn(alert_handler_reg_pkg::AsyncOn[9]),
    .AlertSkewCycles(top_pkg::AlertSkewCycles),
    .InputDelayCycles(I2c2InputDelayCycles)
  ) u_i2c2 (
    // Clock and reset connections
    .clk_i(clkmgr_clocks.clk_io_div4_peri),
    .rst_ni(rstmgr_resets.rst_i2c2_n),

    // Interrupts
    .intr_fmt_threshold_o   (intr_i2c2_fmt_threshold),
    .intr_rx_threshold_o    (intr_i2c2_rx_threshold),
    .intr_acq_threshold_o   (intr_i2c2_acq_threshold),
    .intr_rx_overflow_o     (intr_i2c2_rx_overflow),
    .intr_controller_halt_o (intr_i2c2_controller_halt),
    .intr_scl_interference_o(intr_i2c2_scl_interference),
    .intr_sda_interference_o(intr_i2c2_sda_interference),
    .intr_stretch_timeout_o (intr_i2c2_stretch_timeout),
    .intr_sda_unstable_o    (intr_i2c2_sda_unstable),
    .intr_cmd_complete_o    (intr_i2c2_cmd_complete),
    .intr_tx_stretch_o      (intr_i2c2_tx_stretch),
    .intr_tx_threshold_o    (intr_i2c2_tx_threshold),
    .intr_acq_stretch_o     (intr_i2c2_acq_stretch),
    .intr_unexp_stop_o      (intr_i2c2_unexp_stop),
    .intr_host_timeout_o    (intr_i2c2_host_timeout),

    // alert_handler[9]: fatal_fault
    .alert_tx_o(alert_tx[9]),
    .alert_rx_i(alert_rx[9]),

    // CIO inputs
    .cio_sda_i   (cio_i2c2_sda_p2d),
    .cio_scl_i   (cio_i2c2_scl_p2d),

    // CIO outputs
    .cio_sda_o   (cio_i2c2_sda_d2p),
    .cio_sda_en_o(cio_i2c2_sda_en_d2p),
    .cio_scl_o   (cio_i2c2_scl_d2p),
    .cio_scl_en_o(cio_i2c2_scl_en_d2p),

    // Inter-module signals
    .ram_cfg_i(i2c2_ram_cfg_req),
    .ram_cfg_o(i2c2_ram_cfg_rsp),
    .lsio_trigger_o(),
    .racl_policies_i(top_racl_pkg::RACL_POLICY_VEC_DEFAULT),
    .racl_error_o(),
    .tl_i(i2c2_tl_req),
    .tl_o(i2c2_tl_rsp)
  );

  i3c_part_primary #(
    .AlertAsyncOn(alert_handler_reg_pkg::AsyncOn[10]),
    .AlertSkewCycles(top_pkg::AlertSkewCycles),
    .ClkFreq(I3c0ClkFreq),
    .PrimaryCtrl(I3c0PrimaryCtrl),
    .SecondaryCtrl(I3c0SecondaryCtrl),
    .Target(I3c0Target),
    .NumTargets(I3c0NumTargets),
    .SWDirectMsgBuf(I3c0SWDirectMsgBuf),
    .SWDirEnIFetch(I3c0SWDirEnIFetch),
    .CompManufacturer(I3c0CompManufacturer),
    .CompVersion(I3c0CompVersion),
    .CompType(I3c0CompType),
    .HalfCycleScl(I3c0HalfCycleScl),
    .TargetExt(I3c0TargetExt)
  ) u_i3c0_part_primary (
    // Clock and reset connections
    .clk_i(clkmgr_clocks.clk_io_peri),
    .clk_aon_i(clkmgr_clocks.clk_aon_gated_peri),
    .scan_clk_i(clkmgr_clocks.clk_io_div4_peri),
    .rst_ni(rstmgr_resets.rst_i3c0_n),
    .rst_aon_ni(rstmgr_resets.rst_lc_aon_n),

    // DFT/scan connections
    .scanmode_i,
    .scan_rst_ni,

    // Interrupts
    .intr_hci_o (intr_i3c0_hci),
    .intr_targ_o(intr_i3c0_targ),

    // alert_handler[10]: fatal_fault
    .alert_tx_o(alert_tx[10]),
    .alert_rx_i(alert_rx[10]),

    // CIO inputs
    .cio_scl_i           (cio_i3c0_scl_p2d),
    .cio_sda_i           (cio_i3c0_sda_p2d),

    // CIO outputs
    .cio_ctrl_sda_pu_o   (cio_i3c0_ctrl_sda_pu_d2p),
    .cio_ctrl_sda_pu_en_o(cio_i3c0_ctrl_sda_pu_en_d2p),
    .cio_scl_o           (cio_i3c0_scl_d2p),
    .cio_scl_en_o        (cio_i3c0_scl_en_d2p),
    .cio_sda_o           (cio_i3c0_sda_d2p),
    .cio_sda_en_o        (cio_i3c0_sda_en_d2p),

    // Inter-module signals
    .rstdet_enable_o(i3c0_rstdet_enable_o),
    .rstdet_o(i3c0_rstdet_req_o),
    .rstdet_i(i3c0_rstdet_rsp_i),
    .mbist_en_i('0),
    .scl_hk_en_o(),
    .sda_hk_en_o(),
    .ctrl_scl_pu_en_o(),
    .ram_cfg_i(i3c0_ram_cfg_req),
    .ram_cfg_o(i3c0_ram_cfg_rsp),
    .dat_cfg_i(i3c0_dat_cfg_req),
    .dat_cfg_o(i3c0_dat_cfg_rsp),
    .dct_cfg_i(i3c0_dct_cfg_req),
    .dct_cfg_o(i3c0_dct_cfg_rsp),
    .racl_policies_i(top_racl_pkg::RACL_POLICY_VEC_DEFAULT),
    .racl_error_o(),
    .tl_i(i3c0_tl_req),
    .tl_o(i3c0_tl_rsp)
  );

  i3c_part_primary #(
    .AlertAsyncOn(alert_handler_reg_pkg::AsyncOn[11]),
    .AlertSkewCycles(top_pkg::AlertSkewCycles),
    .ClkFreq(I3c1ClkFreq),
    .PrimaryCtrl(I3c1PrimaryCtrl),
    .SecondaryCtrl(I3c1SecondaryCtrl),
    .Target(I3c1Target),
    .NumTargets(I3c1NumTargets),
    .SWDirectMsgBuf(I3c1SWDirectMsgBuf),
    .SWDirEnIFetch(I3c1SWDirEnIFetch),
    .CompManufacturer(I3c1CompManufacturer),
    .CompVersion(I3c1CompVersion),
    .CompType(I3c1CompType),
    .HalfCycleScl(I3c1HalfCycleScl),
    .TargetExt(I3c1TargetExt)
  ) u_i3c1_part_primary (
    // Clock and reset connections
    .clk_i(clkmgr_clocks.clk_io_peri),
    .clk_aon_i(clkmgr_clocks.clk_aon_gated_peri),
    .scan_clk_i(clkmgr_clocks.clk_io_div4_peri),
    .rst_ni(rstmgr_resets.rst_i3c1_n),
    .rst_aon_ni(rstmgr_resets.rst_lc_aon_n),

    // DFT/scan connections
    .scanmode_i,
    .scan_rst_ni,

    // Interrupts
    .intr_hci_o (intr_i3c1_hci),
    .intr_targ_o(intr_i3c1_targ),

    // alert_handler[11]: fatal_fault
    .alert_tx_o(alert_tx[11]),
    .alert_rx_i(alert_rx[11]),

    // CIO inputs
    .cio_scl_i           (cio_i3c1_scl_p2d),
    .cio_sda_i           (cio_i3c1_sda_p2d),

    // CIO outputs
    .cio_ctrl_sda_pu_o   (cio_i3c1_ctrl_sda_pu_d2p),
    .cio_ctrl_sda_pu_en_o(cio_i3c1_ctrl_sda_pu_en_d2p),
    .cio_scl_o           (cio_i3c1_scl_d2p),
    .cio_scl_en_o        (cio_i3c1_scl_en_d2p),
    .cio_sda_o           (cio_i3c1_sda_d2p),
    .cio_sda_en_o        (cio_i3c1_sda_en_d2p),

    // Inter-module signals
    .rstdet_enable_o(i3c1_rstdet_enable),
    .rstdet_o(i3c1_rstdet_req),
    .rstdet_i(i3c1_rstdet_rsp),
    .mbist_en_i('0),
    .scl_hk_en_o(),
    .sda_hk_en_o(),
    .ctrl_scl_pu_en_o(),
    .ram_cfg_i(i3c1_ram_cfg_req),
    .ram_cfg_o(i3c1_ram_cfg_rsp),
    .dat_cfg_i(i3c1_dat_cfg_req),
    .dat_cfg_o(i3c1_dat_cfg_rsp),
    .dct_cfg_i(i3c1_dct_cfg_req),
    .dct_cfg_o(i3c1_dct_cfg_rsp),
    .racl_policies_i(top_racl_pkg::RACL_POLICY_VEC_DEFAULT),
    .racl_error_o(),
    .tl_i(i3c1_tl_req),
    .tl_o(i3c1_tl_rsp)
  );

  i3c_part_secondary u_i3c1_part_secondary (
    // Clock and reset connections
    .clk_aon_i(clkmgr_clocks.clk_aon_gated_peri),
    .rst_aon_ni(rstmgr_resets.rst_lc_aon_n),


    // CIO inputs
    .cio_rstdet_scl_i   (cio_i3c1_rstdet_scl_p2d),
    .cio_rstdet_sda_i   (cio_i3c1_rstdet_sda_p2d),

    // Inter-module signals
    .rstdet_enable_i(i3c1_rstdet_enable),
    .rstdet_i(i3c1_rstdet_req),
    .rstdet_o(i3c1_rstdet_rsp),
    .rstdet_wkup_req_o(pwrmgr_wakeups_o),
    .rstdet_target_rst_o()
  );

  rv_timer #(
    .AlertAsyncOn(alert_handler_reg_pkg::AsyncOn[12]),
    .AlertSkewCycles(top_pkg::AlertSkewCycles)
  ) u_rv_timer (
    // Clock and reset connections
    .clk_i(clkmgr_clocks.clk_io_div4_timers),
    .rst_ni(rstmgr_resets.rst_lc_io_div4_n),

    // Interrupts
    .intr_timer_expired_hart0_timer0_o(intr_rv_timer_timer_expired_hart0_timer0),

    // alert_handler[12]: fatal_fault
    .alert_tx_o(alert_tx[12]),
    .alert_rx_i(alert_rx[12]),

    // Inter-module signals
    .racl_policies_i(top_racl_pkg::RACL_POLICY_VEC_DEFAULT),
    .racl_error_o(),
    .tl_i(rv_timer_tl_req),
    .tl_o(rv_timer_tl_rsp)
  );

  otp_ctrl #(
    .AlertAsyncOn(alert_handler_reg_pkg::AsyncOn[17:13]),
    .AlertSkewCycles(top_pkg::AlertSkewCycles),
    .RndCnstLfsrSeed(RndCnstOtpCtrlLfsrSeed),
    .RndCnstLfsrPerm(RndCnstOtpCtrlLfsrPerm),
    .RndCnstScrmblKeyInit(RndCnstOtpCtrlScrmblKeyInit),
    .RndCnstScrmblKey0(RndCnstOtpCtrlScrmblKey0),
    .RndCnstScrmblKey1(RndCnstOtpCtrlScrmblKey1),
    .RndCnstScrmblKey2(RndCnstOtpCtrlScrmblKey2),
    .RndCnstScrmblKey3(RndCnstOtpCtrlScrmblKey3),
    .RndCnstDigestConst0(RndCnstOtpCtrlDigestConst0),
    .RndCnstDigestConst1(RndCnstOtpCtrlDigestConst1),
    .RndCnstDigestConst2(RndCnstOtpCtrlDigestConst2),
    .RndCnstDigestConst3(RndCnstOtpCtrlDigestConst3),
    .RndCnstDigestIV0(RndCnstOtpCtrlDigestIV0),
    .RndCnstDigestIV1(RndCnstOtpCtrlDigestIV1),
    .RndCnstDigestIV2(RndCnstOtpCtrlDigestIV2),
    .RndCnstDigestIV3(RndCnstOtpCtrlDigestIV3),
    .RndCnstPartInvDefault(RndCnstOtpCtrlPartInvDefault)
  ) u_otp_ctrl (
    // Clock and reset connections
    .clk_i(clkmgr_clocks.clk_io_div4_secure),
    .clk_edn_i(clkmgr_clocks.clk_main_secure),
    .rst_ni(rstmgr_resets.rst_lc_io_div4_n),
    .rst_edn_ni(rstmgr_resets.rst_lc_n),

    // Interrupts
    .intr_otp_operation_done_o(intr_otp_ctrl_otp_operation_done),
    .intr_otp_error_o         (intr_otp_ctrl_otp_error),

    // alert_handler[13]: fatal_macro_error
    // alert_handler[14]: fatal_check_error
    // alert_handler[15]: fatal_bus_integ_error
    // alert_handler[16]: fatal_prim_otp_alert
    // alert_handler[17]: recov_prim_otp_alert
    .alert_tx_o(alert_tx[17:13]),
    .alert_rx_i(alert_rx[17:13]),

    // Inter-module signals
    .edn_o(edn0_edn_req[1]),
    .edn_i(edn0_edn_rsp[1]),
    .pwr_otp_i(pwrmgr_pwr_otp_req_i),
    .pwr_otp_o(pwrmgr_pwr_otp_rsp_o),
    .lc_otp_program_i(lc_ctrl_lc_otp_program_req),
    .lc_otp_program_o(lc_ctrl_lc_otp_program_rsp),
    .otp_lc_data_o(otp_ctrl_otp_lc_data),
    .lc_escalate_en_i(lc_ctrl_lc_escalate_en),
    .lc_creator_seed_sw_rw_en_i(lc_ctrl_lc_creator_seed_sw_rw_en),
    .lc_owner_seed_sw_rw_en_i(lc_ctrl_pkg::Off),
    .lc_seed_hw_rd_en_i(lc_ctrl_lc_seed_hw_rd_en),
    .lc_rma_state_i(lc_ctrl_lc_rma_state),
    .lc_check_byp_en_i(lc_ctrl_lc_check_byp_en),
    .keymgr_creator_root_key_o(otp_ctrl_keymgr_creator_root_key),
    .keymgr_creator_seed_o(),
    .keymgr_owner_seed_o(),
    .keymgr_field_entropy_o(otp_ctrl_keymgr_field_entropy),
    .keymgr_secondary_root_key_o(otp_ctrl_keymgr_secondary_root_key),
    .nvm_otp_key_i(rram_ctrl_otp_key_req),
    .nvm_otp_key_o(rram_ctrl_otp_key_rsp),
    .sram_otp_key_i(otp_ctrl_sram_otp_key_req),
    .sram_otp_key_o(otp_ctrl_sram_otp_key_rsp),
    .otbn_otp_key_i(otp_ctrl_otbn_otp_key_req),
    .otbn_otp_key_o(otp_ctrl_otbn_otp_key_rsp),
    .otp_broadcast_o(otp_ctrl_otp_broadcast),
    .otp_macro_o(otp_ctrl_otp_macro_req),
    .otp_macro_i(otp_ctrl_otp_macro_rsp),
    .core_tl_i(otp_ctrl_core_tl_req),
    .core_tl_o(otp_ctrl_core_tl_rsp)
  );

  lc_ctrl #(
    .AlertAsyncOn(alert_handler_reg_pkg::AsyncOn[20:18]),
    .AlertSkewCycles(top_pkg::AlertSkewCycles),
    .SecVolatileRawUnlockEn(SecLcCtrlVolatileRawUnlockEn),
    .UseDmiInterface(LcCtrlUseDmiInterface),
    .RndCnstLcKeymgrDivInvalid(RndCnstLcCtrlLcKeymgrDivInvalid),
    .RndCnstLcKeymgrDivTestUnlocked(RndCnstLcCtrlLcKeymgrDivTestUnlocked),
    .RndCnstLcKeymgrDivDev(RndCnstLcCtrlLcKeymgrDivDev),
    .RndCnstLcKeymgrDivProduction(RndCnstLcCtrlLcKeymgrDivProduction),
    .RndCnstLcKeymgrDivRma(RndCnstLcCtrlLcKeymgrDivRma),
    .RndCnstInvalidTokens(RndCnstLcCtrlInvalidTokens),
    .SiliconCreatorId(LcCtrlSiliconCreatorId),
    .ProductId(LcCtrlProductId),
    .RevisionId(LcCtrlRevisionId),
    .IdcodeValue(LcCtrlIdcodeValue),
    .NumRmaAckSigs(LcCtrlNumRmaAckSigs),
    .EscNumSeverities(AlertHandlerEscNumSeverities),
    .EscPingCountWidth(AlertHandlerEscPingCountWidth)
  ) u_lc_ctrl (
    // Clock and reset connections
    .clk_i(clkmgr_clocks.clk_io_div4_secure),
    .clk_kmac_i(clkmgr_clocks.clk_main_secure),
    .rst_ni(rstmgr_resets.rst_lc_io_div4_n),
    .rst_kmac_ni(rstmgr_resets.rst_lc_n),

    // DFT/scan connections
    .scanmode_i,
    .scan_rst_ni,

    // alert_handler[18]: fatal_prog_error
    // alert_handler[19]: fatal_state_error
    // alert_handler[20]: fatal_bus_integ_error
    .alert_tx_o(alert_tx[20:18]),
    .alert_rx_i(alert_rx[20:18]),

    // Inter-module signals
    .jtag_i(pinmux_lc_jtag_req_i),
    .jtag_o(pinmux_lc_jtag_rsp_o),
    .esc_scrap_state0_tx_i(alert_handler_esc_tx[1]),
    .esc_scrap_state0_rx_o(alert_handler_esc_rx[1]),
    .esc_scrap_state1_tx_i(alert_handler_esc_tx[2]),
    .esc_scrap_state1_rx_o(alert_handler_esc_rx[2]),
    .pwr_lc_i(pwrmgr_pwr_lc_req_i),
    .pwr_lc_o(pwrmgr_pwr_lc_rsp_o),
    .lc_otp_vendor_test_o(),
    .lc_otp_vendor_test_i('0),
    .otp_lc_data_i(otp_ctrl_otp_lc_data),
    .lc_otp_program_o(lc_ctrl_lc_otp_program_req),
    .lc_otp_program_i(lc_ctrl_lc_otp_program_rsp),
    .kmac_data_o(kmac_app_req[1]),
    .kmac_data_i(kmac_app_rsp[1]),
    .lc_init_done_o(lc_ctrl_lc_init_done),
    .lc_raw_test_rma_o(),
    .lc_dft_en_o(lc_ctrl_lc_dft_en),
    .lc_nvm_debug_en_o(lc_ctrl_lc_nvm_debug_en),
    .lc_hw_debug_clr_o(lc_ctrl_lc_hw_debug_clr),
    .lc_hw_debug_en_o(lc_ctrl_lc_hw_debug_en),
    .lc_cpu_en_o(lc_ctrl_lc_cpu_en),
    .lc_keymgr_en_o(lc_ctrl_lc_keymgr_en),
    .lc_escalate_en_o(lc_ctrl_lc_escalate_en),
    .lc_clk_byp_req_o(lc_ctrl_lc_clk_byp_req),
    .lc_clk_byp_ack_i(lc_ctrl_lc_clk_byp_ack),
    .lc_nvm_rma_req_o(lc_ctrl_lc_nvm_rma_req),
    .lc_nvm_rma_ack_i(lc_ctrl_lc_nvm_rma_ack),
    .lc_nvm_rma_seed_o(lc_ctrl_lc_nvm_rma_seed),
    .lc_check_byp_en_o(lc_ctrl_lc_check_byp_en),
    .lc_creator_seed_sw_rw_en_o(lc_ctrl_lc_creator_seed_sw_rw_en),
    .lc_owner_seed_sw_rw_en_o(lc_ctrl_lc_owner_seed_sw_rw_en),
    .lc_iso_part_sw_rd_en_o(lc_ctrl_lc_iso_part_sw_rd_en),
    .lc_iso_part_sw_wr_en_o(lc_ctrl_lc_iso_part_sw_wr_en),
    .lc_seed_hw_rd_en_o(lc_ctrl_lc_seed_hw_rd_en),
    .lc_rma_state_o(lc_ctrl_lc_rma_state),
    .lc_keymgr_div_o(lc_ctrl_lc_keymgr_div),
    .otp_device_id_i(lc_ctrl_otp_device_id),
    .otp_manuf_state_i(lc_ctrl_otp_manuf_state),
    .hw_rev_o(),
    .strap_en_override_o(lc_ctrl_strap_en_override_o),
    .regs_tl_i(lc_ctrl_regs_tl_req),
    .regs_tl_o(lc_ctrl_regs_tl_rsp),
    .dmi_tl_i(tlul_pkg::TL_H2D_DEFAULT),
    .dmi_tl_o()
  );

  alert_handler #(
    .AlertSkewCycles(top_pkg::AlertSkewCycles),
    .RndCnstLfsrSeed(RndCnstAlertHandlerLfsrSeed),
    .RndCnstLfsrPerm(RndCnstAlertHandlerLfsrPerm),
    .EscNumSeverities(AlertHandlerEscNumSeverities),
    .EscPingCountWidth(AlertHandlerEscPingCountWidth)
  ) u_alert_handler (
    // Clock and reset connections
    .clk_i(clkmgr_clocks.clk_io_div4_secure),
    .clk_edn_i(clkmgr_clocks.clk_main_secure),
    .rst_shadowed_ni(rstmgr_resets.rst_lc_io_div4_shadowed_n),
    .rst_ni(rstmgr_resets.rst_lc_io_div4_n),
    .rst_edn_ni(rstmgr_resets.rst_lc_n),

    // Interrupts
    .intr_classa_o(intr_alert_handler_classa),
    .intr_classb_o(intr_alert_handler_classb),
    .intr_classc_o(intr_alert_handler_classc),
    .intr_classd_o(intr_alert_handler_classd),


    // Inter-module signals
    .crashdump_o(alert_handler_crashdump),
    .edn_o(edn0_edn_req[4]),
    .edn_i(edn0_edn_rsp[4]),
    .esc_rx_i(alert_handler_esc_rx),
    .esc_tx_o(alert_handler_esc_tx),
    .tl_i(alert_handler_tl_req),
    .tl_o(alert_handler_tl_rsp),

    // Alert signals
    .alert_rx_o(alert_rx),
    .alert_tx_i(alert_tx),

    // Reset and clock gating indications for each low power group
    .lpg_cg_en_i (lpg_cg_en ),
    .lpg_rst_en_i(lpg_rst_en)
  );

  spi_host #(
    .AlertAsyncOn(alert_handler_reg_pkg::AsyncOn[21]),
    .AlertSkewCycles(top_pkg::AlertSkewCycles),
    .NumCS(SpiHost0NumCS)
  ) u_spi_host0 (
    // Clock and reset connections
    .clk_i(clkmgr_clocks.clk_io_peri),
    .rst_ni(rstmgr_resets.rst_spi_host0_n),

    // Interrupts
    .intr_error_o    (intr_spi_host0_error),
    .intr_spi_event_o(intr_spi_host0_spi_event),

    // alert_handler[21]: fatal_fault
    .alert_tx_o(alert_tx[21]),
    .alert_rx_i(alert_rx[21]),

    // CIO inputs
    .cio_sd_i    (cio_spi_host0_sd_p2d),

    // CIO outputs
    .cio_sck_o   (cio_spi_host0_sck_d2p),
    .cio_sck_en_o(cio_spi_host0_sck_en_d2p),
    .cio_csb_o   (cio_spi_host0_csb_d2p),
    .cio_csb_en_o(cio_spi_host0_csb_en_d2p),
    .cio_sd_o    (cio_spi_host0_sd_d2p),
    .cio_sd_en_o (cio_spi_host0_sd_en_d2p),

    // Inter-module signals
    .passthrough_i(spi_device_passthrough_req),
    .passthrough_o(spi_device_passthrough_rsp),
    .lsio_trigger_o(),
    .racl_policies_i(top_racl_pkg::RACL_POLICY_VEC_DEFAULT),
    .racl_error_o(),
    .tl_i(spi_host0_tl_req),
    .tl_o(spi_host0_tl_rsp)
  );

  spi_host #(
    .AlertAsyncOn(alert_handler_reg_pkg::AsyncOn[22]),
    .AlertSkewCycles(top_pkg::AlertSkewCycles),
    .NumCS(SpiHost1NumCS)
  ) u_spi_host1 (
    // Clock and reset connections
    .clk_i(clkmgr_clocks.clk_io_spi_host1),
    .rst_ni(rstmgr_resets.rst_spi_host1_n),

    // Interrupts
    .intr_error_o    (intr_spi_host1_error),
    .intr_spi_event_o(intr_spi_host1_spi_event),

    // alert_handler[22]: fatal_fault
    .alert_tx_o(alert_tx[22]),
    .alert_rx_i(alert_rx[22]),

    // CIO inputs
    .cio_sd_i    (cio_spi_host1_sd_p2d),

    // CIO outputs
    .cio_sck_o   (cio_spi_host1_sck_d2p),
    .cio_sck_en_o(cio_spi_host1_sck_en_d2p),
    .cio_csb_o   (cio_spi_host1_csb_d2p),
    .cio_csb_en_o(cio_spi_host1_csb_en_d2p),
    .cio_sd_o    (cio_spi_host1_sd_d2p),
    .cio_sd_en_o (cio_spi_host1_sd_en_d2p),

    // Inter-module signals
    .passthrough_i(spi_device_pkg::PASSTHROUGH_REQ_DEFAULT),
    .passthrough_o(),
    .lsio_trigger_o(),
    .racl_policies_i(top_racl_pkg::RACL_POLICY_VEC_DEFAULT),
    .racl_error_o(),
    .tl_i(spi_host1_tl_req),
    .tl_o(spi_host1_tl_rsp)
  );

  usbdev #(
    .AlertAsyncOn(alert_handler_reg_pkg::AsyncOn[23]),
    .AlertSkewCycles(top_pkg::AlertSkewCycles),
    .Stub(UsbdevStub),
    .RcvrWakeTimeUs(UsbdevRcvrWakeTimeUs)
  ) u_usbdev (
    // Clock and reset connections
    .clk_i(clkmgr_clocks.clk_usb_peri),
    .clk_aon_i(clkmgr_clocks.clk_aon_gated_peri),
    .rst_ni(rstmgr_resets.rst_usb_n),
    .rst_aon_ni(rstmgr_resets.rst_usb_aon_n),

    // Interrupts
    .intr_pkt_received_o   (intr_usbdev_pkt_received),
    .intr_pkt_sent_o       (intr_usbdev_pkt_sent),
    .intr_disconnected_o   (intr_usbdev_disconnected),
    .intr_host_lost_o      (intr_usbdev_host_lost),
    .intr_link_reset_o     (intr_usbdev_link_reset),
    .intr_link_suspend_o   (intr_usbdev_link_suspend),
    .intr_link_resume_o    (intr_usbdev_link_resume),
    .intr_av_out_empty_o   (intr_usbdev_av_out_empty),
    .intr_rx_full_o        (intr_usbdev_rx_full),
    .intr_av_overflow_o    (intr_usbdev_av_overflow),
    .intr_link_in_err_o    (intr_usbdev_link_in_err),
    .intr_rx_crc_err_o     (intr_usbdev_rx_crc_err),
    .intr_rx_pid_err_o     (intr_usbdev_rx_pid_err),
    .intr_rx_bitstuff_err_o(intr_usbdev_rx_bitstuff_err),
    .intr_frame_o          (intr_usbdev_frame),
    .intr_powered_o        (intr_usbdev_powered),
    .intr_link_out_err_o   (intr_usbdev_link_out_err),
    .intr_av_setup_empty_o (intr_usbdev_av_setup_empty),

    // alert_handler[23]: fatal_fault
    .alert_tx_o(alert_tx[23]),
    .alert_rx_i(alert_rx[23]),

    // CIO inputs
    .cio_sense_i    (cio_usbdev_sense_p2d),
    .cio_usb_dp_i   (cio_usbdev_usb_dp_p2d),
    .cio_usb_dn_i   (cio_usbdev_usb_dn_p2d),

    // CIO outputs
    .cio_usb_dp_o   (cio_usbdev_usb_dp_d2p),
    .cio_usb_dp_en_o(cio_usbdev_usb_dp_en_d2p),
    .cio_usb_dn_o   (cio_usbdev_usb_dn_d2p),
    .cio_usb_dn_en_o(cio_usbdev_usb_dn_en_d2p),

    // Inter-module signals
    .usb_rx_d_i(usbdev_usb_rx_d_i),
    .usb_tx_d_o(usbdev_usb_tx_d_o),
    .usb_tx_se0_o(usbdev_usb_tx_se0_o),
    .usb_tx_use_d_se0_o(usbdev_usb_tx_use_d_se0_o),
    .usb_dp_pullup_o(usbdev_usb_dp_pullup_o),
    .usb_dn_pullup_o(usbdev_usb_dn_pullup_o),
    .usb_rx_enable_o(usbdev_usb_rx_enable_o),
    .usb_ref_val_o(usbdev_usb_ref_val),
    .usb_ref_pulse_o(usbdev_usb_ref_pulse),
    .usb_aon_suspend_req_o(usbdev_usb_aon_suspend_req_o),
    .usb_aon_wake_ack_o(usbdev_usb_aon_wake_ack_o),
    .usb_aon_bus_reset_i(usbdev_usb_aon_bus_reset_i),
    .usb_aon_sense_lost_i(usbdev_usb_aon_sense_lost_i),
    .usb_aon_bus_not_idle_i(usbdev_usb_aon_bus_not_idle_i),
    .usb_aon_wake_detect_active_i(pinmux_usbdev_wake_detect_active_i),
    .ram_cfg_i(usbdev_ram_cfg_req),
    .ram_cfg_o(usbdev_ram_cfg_rsp),
    .tl_i(usbdev_tl_req),
    .tl_o(usbdev_tl_rsp)
  );

  rstmgr_part_primary #(
    .AlertAsyncOn(alert_handler_reg_pkg::AsyncOn[26:25]),
    .AlertSkewCycles(top_pkg::AlertSkewCycles),
    .SecCheck(SecRstmgrCheck),
    .SecMaxSyncDelay(SecRstmgrMaxSyncDelay)
  ) u_rstmgr_part_primary (
    // Clock and reset connections
    .clk_i(clkmgr_clocks.clk_io_div4_powerup),
    .clk_por_i(clkmgr_clocks.clk_io_div4_powerup),
    .clk_aon_i(clkmgr_clocks.clk_aon_gated_powerup),
    .clk_main_i(clkmgr_clocks.clk_main_powerup),
    .clk_io_i(clkmgr_clocks.clk_io_powerup),
    .clk_usb_i(clkmgr_clocks.clk_usb_powerup),
    .clk_io_div4_i(clkmgr_clocks.clk_io_div4_powerup),
    .rst_ni(rstmgr_resets.rst_lc_io_div4_n),
    .rst_por_ni(rstmgr_resets.rst_por_io_div4_n),

    // alert_handler[25]: fatal_fault
    // alert_handler[26]: fatal_cnsty_fault
    .alert_tx_o(alert_tx[26:25]),
    .alert_rx_i(alert_rx[26:25]),

    // Inter-module signals
    .resets_o(rstmgr_resets),
    .rst_en_o(rstmgr_rst_en),
    .alert_dump_i(alert_handler_crashdump),
    .cpu_dump_i(rv_core_ibex_crash_dump),
    .intraip_s2p_i(rstmgr_intraip_s2p_i),
    .intraip_p2s_o(rstmgr_intraip_p2s_o),
    .tl_i(rstmgr_tl_req),
    .tl_o(rstmgr_tl_rsp)
  );

  clkmgr_part_primary #(
    .AlertAsyncOn(alert_handler_reg_pkg::AsyncOn[28:27]),
    .AlertSkewCycles(top_pkg::AlertSkewCycles)
  ) u_clkmgr_part_primary (
    // Clock and reset connections
    .clk_i(clkmgr_clocks.clk_io_div4_powerup),
    .clk_main_i(ast_clk_src_sys),
    .clk_io_i(ast_clk_src_io),
    .clk_usb_i(ast_clk_src_usb),
    .rst_shadowed_ni(rstmgr_resets.rst_lc_io_div4_shadowed_n),
    .rst_ni(rstmgr_resets.rst_lc_io_div4_n),
    .rst_aon_ni(rstmgr_resets.rst_lc_aon_n),
    .rst_io_ni(rstmgr_resets.rst_lc_io_n),
    .rst_io_div4_ni(rstmgr_resets.rst_lc_io_div4_n),
    .rst_main_ni(rstmgr_resets.rst_lc_n),
    .rst_usb_ni(rstmgr_resets.rst_lc_usb_n),
    .rst_root_ni(rstmgr_resets.rst_por_io_div4_n),
    .rst_root_io_ni(rstmgr_resets.rst_por_io_n),
    .rst_root_io_div4_ni(rstmgr_resets.rst_por_io_div4_n),
    .rst_root_main_ni(rstmgr_resets.rst_por_n),
    .rst_root_usb_ni(rstmgr_resets.rst_por_usb_n),

    // alert_handler[27]: recov_fault
    // alert_handler[28]: fatal_fault
    .alert_tx_o(alert_tx[28:27]),
    .alert_rx_i(alert_rx[28:27]),

    // Inter-module signals
    .clocks_o(clkmgr_clocks),
    .cg_en_o(clkmgr_cg_en),
    .intraip_s2p_i(clkmgr_intraip_s2p_i),
    .intraip_p2s_o(clkmgr_intraip_p2s_o),
    .lc_hw_debug_en_i(lc_ctrl_lc_hw_debug_en),
    .io_clk_byp_req_o(clkmgr_io_clk_byp_req),
    .io_clk_byp_ack_i(clkmgr_io_clk_byp_ack),
    .all_clk_byp_req_o(clkmgr_all_clk_byp_req),
    .all_clk_byp_ack_i(clkmgr_all_clk_byp_ack),
    .hi_speed_sel_o(clkmgr_hi_speed_sel),
    .div_step_down_req_i(clkmgr_div_step_down_req),
    .lc_clk_byp_req_i(lc_ctrl_lc_clk_byp_req),
    .lc_clk_byp_ack_o(lc_ctrl_lc_clk_byp_ack),
    .jitter_en_o(ast_clk_src_sys_jen),
    .idle_i(clkmgr_idle),
    .calib_rdy_i(ast_init_done),
    .tl_i(clkmgr_tl_req),
    .tl_o(clkmgr_tl_rsp)
  );

  pinmux_part_secondary #(
    .TargetCfg(PinmuxTargetCfg)
  ) u_pinmux_part_secondary (
    // Clock and reset connections
    .clk_i(clkmgr_clocks.clk_io_div4_powerup),
    .rst_ni(rstmgr_resets.rst_lc_io_div4_n),


    // Inter-module signals
    .lc_boundary_scan_en_i(lc_ctrl_lc_dft_en),
    .periph_to_mio_i(periph_to_mio),
    .periph_to_mio_oe_i(periph_to_mio_oe),
    .mio_to_periph_o(mio_to_periph),
    .periph_to_dio_i(periph_to_dio),
    .periph_to_dio_oe_i(periph_to_dio_oe),
    .dio_to_periph_o(dio_to_periph),
    .p2s_i(pinmux_p2s_i),
    .s2p_o(pinmux_s2p_o)
  );

  ast_part_primary #(
    .EntropyStreams(AstEntropyStreams)
  ) u_ast_part_primary (
    // Clock and reset connections
    .clk_ast_tlul_i(clkmgr_clocks.clk_io_div4_infra),
    .clk_ast_es_i(clkmgr_clocks.clk_main_secure),
    .clk_ast_rng_i(clkmgr_clocks.clk_main_secure),
    .clk_ast_usb_i(clkmgr_clocks.clk_usb_peri),
    .clk_ast_ext_i(clk_ast_ext_i),
    .rst_ast_tlul_ni(rstmgr_resets.rst_lc_io_div4_n),
    .rst_ast_es_ni(rstmgr_resets.rst_lc_n),
    .rst_ast_rng_ni(rstmgr_resets.rst_lc_n),
    .rst_ast_usb_ni(rstmgr_resets.rst_usb_n),


    // Inter-module signals
    .rng_b_o(ast_rng_b),
    .init_done_o(ast_init_done),
    .rng_en_i(entropy_src_entropy_src_rng_enable),
    .rng_fips_i(entropy_src_rng_fips),
    .rng_val_o(ast_rng_val),
    .edn_o(edn0_edn_req[2]),
    .edn_i(edn0_edn_rsp[2]),
    .clk_src_sys_jen_i(ast_clk_src_sys_jen),
    .clk_src_sys_o(ast_clk_src_sys),
    .clk_src_io_o(ast_clk_src_io),
    .clk_src_io_48m_o(clkmgr_div_step_down_req),
    .clk_src_usb_o(ast_clk_src_usb),
    .io_clk_byp_ack_o(clkmgr_io_clk_byp_ack),
    .all_clk_byp_ack_o(clkmgr_all_clk_byp_ack),
    .sns_clks_i(ast_sns_clks),
    .sns_rsts_i(ast_sns_rsts),
    .usb_ref_pulse_i(usbdev_usb_ref_pulse),
    .usb_ref_val_i(usbdev_usb_ref_val),
    .mem_cfg_o(ast_mem_cfg_req),
    .mem_cfg_i(ast_mem_cfg_rsp),
    .clk_osc_byp_i(ast_clk_osc_byp),
    .ext_freq_is_96m_i(clkmgr_hi_speed_sel),
    .all_clk_byp_req_i(clkmgr_all_clk_byp_req),
    .io_clk_byp_req_i(clkmgr_io_clk_byp_req),
    .intraip_s2p_i(ast_intraip_s2p_i),
    .intraip_p2s_o(ast_intraip_p2s_o),
    .tl_i(ast_tl_req),
    .tl_o(ast_tl_rsp)
  );

  rram_ctrl #(
    .AlertAsyncOn(alert_handler_reg_pkg::AsyncOn[40:36]),
    .AlertSkewCycles(top_pkg::AlertSkewCycles),
    .RndCnstAddrKey(RndCnstRramCtrlAddrKey),
    .RndCnstDataKey(RndCnstRramCtrlDataKey),
    .RndCnstAllSeeds(RndCnstRramCtrlAllSeeds),
    .RndCnstLfsrSeed(RndCnstRramCtrlLfsrSeed),
    .RndCnstLfsrPerm(RndCnstRramCtrlLfsrPerm),
    .SecScrambleEn(SecRramCtrlScrambleEn),
    .WrFifoDepth(RramCtrlWrFifoDepth),
    .RdFifoDepth(RramCtrlRdFifoDepth),
    .RemapStart(RramCtrlRemapStart),
    .RemapSize(RramCtrlRemapSize),
    .LcStart(RramCtrlLcStart),
    .LcSize(RramCtrlLcSize)
  ) u_rram_ctrl (
    // Clock and reset connections
    .clk_i(clkmgr_clocks.clk_main_infra),
    .clk_otp_i(clkmgr_clocks.clk_io_div4_infra),
    .rst_ni(rstmgr_resets.rst_lc_n),
    .rst_otp_ni(rstmgr_resets.rst_lc_io_div4_n),

    // Interrupts
    .intr_wr_empty_o (intr_rram_ctrl_wr_empty),
    .intr_wr_lvl_o   (intr_rram_ctrl_wr_lvl),
    .intr_rd_full_o  (intr_rram_ctrl_rd_full),
    .intr_rd_lvl_o   (intr_rram_ctrl_rd_lvl),
    .intr_op_done_o  (intr_rram_ctrl_op_done),
    .intr_corr1_err_o(intr_rram_ctrl_corr1_err),
    .intr_corr2_err_o(intr_rram_ctrl_corr2_err),

    // alert_handler[36]: recov_err
    // alert_handler[37]: fatal_std_err
    // alert_handler[38]: fatal_err
    // alert_handler[39]: fatal_macro_err
    // alert_handler[40]: recov_macro_err
    .alert_tx_o(alert_tx[40:36]),
    .alert_rx_i(alert_rx[40:36]),

    // Inter-module signals
    .rram_macro_o(rram_ctrl_rram_macro_req),
    .rram_macro_i(rram_ctrl_rram_macro_rsp),
    .otp_key_o(rram_ctrl_otp_key_req),
    .otp_key_i(rram_ctrl_otp_key_rsp),
    .otp_macro_i(otp_ctrl_otp_macro_req),
    .otp_macro_o(otp_ctrl_otp_macro_rsp),
    .lc_creator_seed_sw_rw_en_i(lc_ctrl_lc_creator_seed_sw_rw_en),
    .lc_owner_seed_sw_rw_en_i(lc_ctrl_lc_owner_seed_sw_rw_en),
    .lc_iso_part_sw_rd_en_i(lc_ctrl_lc_iso_part_sw_rd_en),
    .lc_iso_part_sw_wr_en_i(lc_ctrl_lc_iso_part_sw_wr_en),
    .lc_seed_hw_rd_en_i(lc_ctrl_lc_seed_hw_rd_en),
    .lc_escalate_en_i(lc_ctrl_lc_escalate_en),
    .lc_nvm_debug_en_i(lc_ctrl_pkg::Off),
    .cp_done_i(prim_mubi_pkg::MuBi8False),
    .rma_req_i(lc_ctrl_lc_nvm_rma_req),
    .rma_ack_o(lc_ctrl_lc_nvm_rma_ack[0]),
    .rma_seed_i(lc_ctrl_lc_nvm_rma_seed),
    .pwrmgr_o(pwrmgr_pwr_nvm_o),
    .keymgr_creator_seed_o(rram_ctrl_keymgr_creator_seed),
    .keymgr_owner_seed_o(rram_ctrl_keymgr_owner_seed),
    .core_tl_i(rram_ctrl_core_tl_req),
    .core_tl_o(rram_ctrl_core_tl_rsp),
    .host_tl_i(rram_ctrl_host_tl_req),
    .host_tl_o(rram_ctrl_host_tl_rsp)
  );

  rram_macro #(
    .TotalDataPages(RramMacroTotalDataPages),
    .DataWidth(RramMacroDataWidth),
    .WordsPerPage(RramMacroWordsPerPage),
    .TotalInfoPages(RramMacroTotalInfoPages),
    .MaxWrWords(RramMacroMaxWrWords)
  ) u_rram_macro (
    // Clock and reset connections
    .clk_i(clkmgr_clocks.clk_main_infra),
    .rst_ni(rstmgr_resets.rst_lc_n),

    // DFT/scan connections
    .scanmode_i,
    .scan_rst_ni,
    .scan_en_i,


    // Inter-module signals
    .rram_macro_i(rram_ctrl_rram_macro_req),
    .rram_macro_o(rram_ctrl_rram_macro_rsp),
    .allow_vol_unlock_o(),
    .cp_done_o(),
    .lc_nvm_debug_en_i(lc_ctrl_lc_nvm_debug_en),
    .jtag_i(pinmux_rram_jtag_req_i),
    .jtag_o(pinmux_rram_jtag_rsp_o),
    .rram_power_down_h_i(ast_rram_power_down_h_i),
    .rram_disable_i(ast_rram_disable_i),
    .rram_analog_io(rram_analog_io),
    .rram_analog_pd_en_o(rram_analog_pd_en_o),
    .prim_tl_i(rram_macro_prim_tl_req),
    .prim_tl_o(rram_macro_prim_tl_rsp)
  );

  rv_dm #(
    .AlertAsyncOn(alert_handler_reg_pkg::AsyncOn[41]),
    .AlertSkewCycles(top_pkg::AlertSkewCycles),
    .IdcodeValue(RvDmIdcodeValue),
    .UseDmiInterface(RvDmUseDmiInterface),
    .CheriotSupport(RvDmCheriotSupport),
    .SecVolatileRawUnlockEn(SecRvDmVolatileRawUnlockEn),
    .TlulHostUserRsvdBits(RvDmTlulHostUserRsvdBits)
  ) u_rv_dm (
    // Clock and reset connections
    .clk_i(clkmgr_clocks.clk_main_infra),
    .clk_lc_i(clkmgr_clocks.clk_main_infra),
    .rst_ni(rstmgr_resets.rst_sys_n),
    .rst_lc_ni(rstmgr_resets.rst_lc_n),

    // DFT/scan connections
    .scanmode_i,
    .scan_rst_ni,

    // alert_handler[41]: fatal_fault
    .alert_tx_o(alert_tx[41]),
    .alert_rx_i(alert_rx[41]),

    // Inter-module signals
    .next_dm_addr_i('0),
    .jtag_i(pinmux_rv_jtag_req_i),
    .jtag_o(pinmux_rv_jtag_rsp_o),
    .cheriot_ena_i(rv_core_ibex_cheriot_ena),
    .lc_init_done_i(lc_ctrl_lc_init_done),
    .lc_hw_debug_clr_i(lc_ctrl_lc_hw_debug_clr),
    .lc_hw_debug_en_i(lc_ctrl_lc_hw_debug_en),
    .lc_dft_en_i(lc_ctrl_lc_dft_en),
    .pinmux_hw_debug_en_i(pinmux_pinmux_hw_debug_en_i),
    .otp_dis_rv_dm_late_debug_i(rv_dm_otp_dis_rv_dm_late_debug),
    .unavailable_i(1'b0),
    .ndmreset_req_o(rv_dm_ndmreset_req_o),
    .dmactive_o(),
    .debug_req_o(rv_dm_debug_req),
    .lc_escalate_en_i(lc_ctrl_pkg::Off),
    .lc_check_byp_en_i(lc_ctrl_pkg::Off),
    .strap_en_i(1'b0),
    .strap_en_override_i(1'b0),
    .racl_policies_i(top_racl_pkg::RACL_POLICY_VEC_DEFAULT),
    .racl_error_o(),
    .sba_tl_h_o(main_tl_rv_dm__sba_req),
    .sba_tl_h_i(main_tl_rv_dm__sba_rsp),
    .regs_tl_d_i(rv_dm_regs_tl_d_req),
    .regs_tl_d_o(rv_dm_regs_tl_d_rsp),
    .mem_tl_d_i(rv_dm_mem_tl_d_req),
    .mem_tl_d_o(rv_dm_mem_tl_d_rsp),
    .dbg_tl_d_i(tlul_pkg::TL_H2D_DEFAULT),
    .dbg_tl_d_o()
  );

  rv_plic #(
    .AlertAsyncOn(alert_handler_reg_pkg::AsyncOn[42]),
    .AlertSkewCycles(top_pkg::AlertSkewCycles)
  ) u_rv_plic (
    // Clock and reset connections
    .clk_i(clkmgr_clocks.clk_main_secure),
    .rst_ni(rstmgr_resets.rst_lc_n),

    // alert_handler[42]: fatal_fault
    .alert_tx_o(alert_tx[42]),
    .alert_rx_i(alert_rx[42]),

    // Inter-module signals
    .irq_o(rv_plic_irq),
    .irq_id_o(),
    .msip_o(rv_plic_msip),
    .tl_i(rv_plic_tl_req),
    .tl_o(rv_plic_tl_rsp),


    // Interrupt source vector
    .intr_src_i(intr_vector)
  );

  aes #(
    .AlertAsyncOn(alert_handler_reg_pkg::AsyncOn[44:43]),
    .AlertSkewCycles(top_pkg::AlertSkewCycles),
    .AES192Enable(1'b1),
    .AESGCMEnable(AesAESGCMEnable),
    .SecMasking(SecAesMasking),
    .SecSBoxImpl(SecAesSBoxImpl),
    .SecStartTriggerDelay(SecAesStartTriggerDelay),
    .SecAllowForcingMasks(SecAesAllowForcingMasks),
    .SecSkipPRNGReseeding(SecAesSkipPRNGReseeding),
    .RndCnstClearingLfsrSeed(RndCnstAesClearingLfsrSeed),
    .RndCnstClearingLfsrPerm(RndCnstAesClearingLfsrPerm),
    .RndCnstClearingSharePerm(RndCnstAesClearingSharePerm),
    .RndCnstMaskingLfsrSeed(RndCnstAesMaskingLfsrSeed),
    .RndCnstMaskingLfsrPerm(RndCnstAesMaskingLfsrPerm)
  ) u_aes (
    // Clock and reset connections
    .clk_i(clkmgr_clocks.clk_main_aes),
    .clk_edn_i(clkmgr_clocks.clk_main_aes),
    .rst_shadowed_ni(rstmgr_resets.rst_lc_shadowed_n),
    .rst_ni(rstmgr_resets.rst_lc_n),
    .rst_edn_ni(rstmgr_resets.rst_lc_n),

    // alert_handler[43]: recov_ctrl_update_err
    // alert_handler[44]: fatal_fault
    .alert_tx_o(alert_tx[44:43]),
    .alert_rx_i(alert_rx[44:43]),

    // Inter-module signals
    .idle_o(clkmgr_idle[0]),
    .output_valid_o(),
    .input_ready_o(),
    .lc_escalate_en_i(lc_ctrl_lc_escalate_en),
    .edn_o(edn0_edn_req[5]),
    .edn_i(edn0_edn_rsp[5]),
    .keymgr_key_i(keymgr_dpe_aes_key),
    .tl_i(aes_tl_req),
    .tl_o(aes_tl_rsp)
  );

  hmac #(
    .AlertAsyncOn(alert_handler_reg_pkg::AsyncOn[45]),
    .AlertSkewCycles(top_pkg::AlertSkewCycles)
  ) u_hmac (
    // Clock and reset connections
    .clk_i(clkmgr_clocks.clk_main_hmac),
    .rst_ni(rstmgr_resets.rst_lc_n),

    // Interrupts
    .intr_hmac_done_o (intr_hmac_hmac_done),
    .intr_fifo_empty_o(intr_hmac_fifo_empty),
    .intr_hmac_err_o  (intr_hmac_hmac_err),

    // alert_handler[45]: fatal_fault
    .alert_tx_o(alert_tx[45]),
    .alert_rx_i(alert_rx[45]),

    // Inter-module signals
    .idle_o(clkmgr_idle[1]),
    .keymgr_key_i(keymgr_dpe_hmac_key),
    .tl_i(hmac_tl_req),
    .tl_o(hmac_tl_rsp)
  );

  kmac #(
    .AlertAsyncOn(alert_handler_reg_pkg::AsyncOn[47:46]),
    .AlertSkewCycles(top_pkg::AlertSkewCycles),
    .EnMasking(KmacEnMasking),
    .EnFullKmac(KmacEnFullKmac),
    .SwKeyMasked(KmacSwKeyMasked),
    .SecCmdDelay(SecKmacCmdDelay),
    .SecIdleAcceptSwMsg(SecKmacIdleAcceptSwMsg),
    .NumAppIntf(KmacNumAppIntf),
    .AppCfg(KmacAppCfg),
    .AppIdxKeyMgr(KmacAppIdxKeyMgr),
    .RndCnstLfsrSeed(RndCnstKmacLfsrSeed),
    .RndCnstLfsrPerm(RndCnstKmacLfsrPerm),
    .RndCnstBufferLfsrSeed(RndCnstKmacBufferLfsrSeed),
    .RndCnstMsgPerm(RndCnstKmacMsgPerm)
  ) u_kmac (
    // Clock and reset connections
    .clk_i(clkmgr_clocks.clk_main_kmac),
    .clk_edn_i(clkmgr_clocks.clk_main_kmac),
    .rst_shadowed_ni(rstmgr_resets.rst_lc_shadowed_n),
    .rst_ni(rstmgr_resets.rst_lc_n),
    .rst_edn_ni(rstmgr_resets.rst_lc_n),

    // Interrupts
    .intr_kmac_done_o (intr_kmac_kmac_done),
    .intr_fifo_empty_o(intr_kmac_fifo_empty),
    .intr_kmac_err_o  (intr_kmac_kmac_err),

    // alert_handler[46]: recov_operation_err
    // alert_handler[47]: fatal_fault_err
    .alert_tx_o(alert_tx[47:46]),
    .alert_rx_i(alert_rx[47:46]),

    // Inter-module signals
    .keymgr_key_i(keymgr_dpe_kmac_key),
    .app_i(kmac_app_req),
    .app_o(kmac_app_rsp),
    .keymgr_sensitive_key_i(kmac_keymgr_sensitive_key),
    .entropy_o(edn0_edn_req[3]),
    .entropy_i(edn0_edn_rsp[3]),
    .idle_o(clkmgr_idle[2]),
    .en_masking_o(kmac_en_masking),
    .lc_escalate_en_i(lc_ctrl_lc_escalate_en),
    .tl_i(kmac_tl_req),
    .tl_o(kmac_tl_rsp)
  );

  otbn #(
    .AlertAsyncOn(alert_handler_reg_pkg::AsyncOn[49:48]),
    .AlertSkewCycles(top_pkg::AlertSkewCycles),
    .Stub(OtbnStub),
    .RegFile(OtbnRegFile),
    .RndCnstUrndPrngSeed(RndCnstOtbnUrndPrngSeed),
    .RndCnstUrndPerm(RndCnstOtbnUrndPerm),
    .SecFixMaiOpSeq(SecOtbnFixMaiOpSeq),
    .SecFixMacOpSeq(SecOtbnFixMacOpSeq),
    .SecSkipUrndReseedAtStart(SecOtbnSkipUrndReseedAtStart),
    .FeatStubMai(OtbnFeatStubMai),
    .RndCnstBnMacUrndPerm(RndCnstOtbnBnMacUrndPerm),
    .RndCnstMaiUrndPerm(RndCnstOtbnMaiUrndPerm),
    .RndCnstOtbnKey(RndCnstOtbnOtbnKey),
    .RndCnstOtbnNonce(RndCnstOtbnOtbnNonce)
  ) u_otbn (
    // Clock and reset connections
    .clk_i(clkmgr_clocks.clk_main_otbn),
    .clk_edn_i(clkmgr_clocks.clk_main_secure),
    .clk_otp_i(clkmgr_clocks.clk_io_div4_secure),
    .rst_ni(rstmgr_resets.rst_lc_n),
    .rst_edn_ni(rstmgr_resets.rst_lc_n),
    .rst_otp_ni(rstmgr_resets.rst_lc_io_div4_n),

    // Interrupts
    .intr_done_o(intr_otbn_done),

    // alert_handler[48]: fatal
    // alert_handler[49]: recov
    .alert_tx_o(alert_tx[49:48]),
    .alert_rx_i(alert_rx[49:48]),

    // Inter-module signals
    .otbn_otp_key_o(otp_ctrl_otbn_otp_key_req),
    .otbn_otp_key_i(otp_ctrl_otbn_otp_key_rsp),
    .edn_rnd_o(edn1_edn_req[0]),
    .edn_rnd_i(edn1_edn_rsp[0]),
    .edn_urnd_o(edn0_edn_req[6]),
    .edn_urnd_i(edn0_edn_rsp[6]),
    .idle_o(clkmgr_idle[3]),
    .ram_cfg_imem_i(otbn_ram_cfg_imem_req),
    .ram_cfg_imem_o(otbn_ram_cfg_imem_rsp),
    .ram_cfg_dmem_i(otbn_ram_cfg_dmem_req),
    .ram_cfg_dmem_o(otbn_ram_cfg_dmem_rsp),
    .lc_escalate_en_i(lc_ctrl_lc_escalate_en),
    .lc_rma_req_i(lc_ctrl_lc_nvm_rma_req),
    .lc_rma_ack_o(lc_ctrl_lc_nvm_rma_ack[1]),
    .keymgr_key_i(keymgr_dpe_otbn_key),
    .kmac_app_o(kmac_app_req[3]),
    .kmac_app_i(kmac_app_rsp[3]),
    .keymgr_app_i(otbn_keymgr_app_req),
    .keymgr_app_o(otbn_keymgr_app_rsp),
    .keymgr_sensitive_key_i(otbn_keymgr_sensitive_key),
    .tl_i(otbn_tl_req),
    .tl_o(otbn_tl_rsp)
  );

  keymgr_dpe #(
    .AlertAsyncOn(alert_handler_reg_pkg::AsyncOn[51:50]),
    .AlertSkewCycles(top_pkg::AlertSkewCycles),
    .KmacEnMasking(KeymgrDpeKmacEnMasking),
    .RndCnstLfsrSeed(RndCnstKeymgrDpeLfsrSeed),
    .RndCnstLfsrPerm(RndCnstKeymgrDpeLfsrPerm),
    .RndCnstRandPerm(RndCnstKeymgrDpeRandPerm),
    .RndCnstRevisionSeed(RndCnstKeymgrDpeRevisionSeed),
    .RndCnstSoftOutputSeed(RndCnstKeymgrDpeSoftOutputSeed),
    .RndCnstHardOutputSeed(RndCnstKeymgrDpeHardOutputSeed),
    .RndCnstAesSeed(RndCnstKeymgrDpeAesSeed),
    .RndCnstKmacSeed(RndCnstKeymgrDpeKmacSeed),
    .RndCnstOtbnSeed(RndCnstKeymgrDpeOtbnSeed),
    .RndCnstHmacSeed(RndCnstKeymgrDpeHmacSeed),
    .RndCnstFieldEntropySeed(RndCnstKeymgrDpeFieldEntropySeed),
    .RndCnstNoneSeed(RndCnstKeymgrDpeNoneSeed),
    .NumInstHwSlot(KeymgrDpeNumInstHwSlot),
    .NumBootStages(KeymgrDpeNumBootStages),
    .NumRomDigestInputs(KeymgrDpeNumRomDigestInputs),
    .KdfEngineSel(KeymgrDpeKdfEngineSel)
  ) u_keymgr_dpe (
    // Clock and reset connections
    .clk_i(clkmgr_clocks.clk_main_secure),
    .clk_edn_i(clkmgr_clocks.clk_main_secure),
    .rst_shadowed_ni(rstmgr_resets.rst_lc_shadowed_n),
    .rst_ni(rstmgr_resets.rst_lc_n),
    .rst_edn_ni(rstmgr_resets.rst_lc_n),

    // Interrupts
    .intr_op_done_o(intr_keymgr_dpe_op_done),

    // alert_handler[50]: recov_operation_err
    // alert_handler[51]: fatal_fault_err
    .alert_tx_o(alert_tx[51:50]),
    .alert_rx_i(alert_rx[51:50]),

    // Inter-module signals
    .edn_o(edn0_edn_req[0]),
    .edn_i(edn0_edn_rsp[0]),
    .aes_key_o(keymgr_dpe_aes_key),
    .kmac_key_o(keymgr_dpe_kmac_key),
    .hmac_key_o(keymgr_dpe_hmac_key),
    .otbn_key_o(keymgr_dpe_otbn_key),
    .kmac_app_o(kmac_app_req[0]),
    .kmac_app_i(kmac_app_rsp[0]),
    .kmac_sensitive_key_o(kmac_keymgr_sensitive_key),
    .otbn_app_o(otbn_keymgr_app_req),
    .otbn_app_i(otbn_keymgr_app_rsp),
    .otbn_sensitive_key_o(otbn_keymgr_sensitive_key),
    .creator_root_key_i(otp_ctrl_keymgr_creator_root_key),
    .secondary_root_key_i(otp_ctrl_keymgr_secondary_root_key),
    .creator_seed_i(rram_ctrl_keymgr_creator_seed),
    .owner_seed_i(rram_ctrl_keymgr_owner_seed),
    .device_id_i(keymgr_dpe_device_id),
    .field_entropy_i(otp_ctrl_keymgr_field_entropy),
    .lc_keymgr_en_i(lc_ctrl_lc_keymgr_en),
    .lc_keymgr_div_i(lc_ctrl_lc_keymgr_div),
    .rom_digest_i(rom_ctrl_keymgr_data),
    .kmac_en_masking_i(kmac_en_masking),
    .tl_i(keymgr_dpe_tl_req),
    .tl_o(keymgr_dpe_tl_rsp)
  );

  csrng #(
    .AlertAsyncOn(alert_handler_reg_pkg::AsyncOn[53:52]),
    .AlertSkewCycles(top_pkg::AlertSkewCycles),
    .RndCnstCsKeymgrDivNonProduction(RndCnstCsrngCsKeymgrDivNonProduction),
    .RndCnstCsKeymgrDivProduction(RndCnstCsrngCsKeymgrDivProduction),
    .SBoxImpl(CsrngSBoxImpl)
  ) u_csrng (
    // Clock and reset connections
    .clk_i(clkmgr_clocks.clk_main_secure),
    .rst_ni(rstmgr_resets.rst_lc_n),

    // Interrupts
    .intr_cs_cmd_req_done_o(intr_csrng_cs_cmd_req_done),
    .intr_cs_entropy_req_o (intr_csrng_cs_entropy_req),
    .intr_cs_hw_inst_exc_o (intr_csrng_cs_hw_inst_exc),
    .intr_cs_fatal_err_o   (intr_csrng_cs_fatal_err),

    // alert_handler[52]: recov_alert
    // alert_handler[53]: fatal_alert
    .alert_tx_o(alert_tx[53:52]),
    .alert_rx_i(alert_rx[53:52]),

    // Inter-module signals
    .csrng_cmd_i(csrng_csrng_cmd_req),
    .csrng_cmd_o(csrng_csrng_cmd_rsp),
    .entropy_src_hw_if_o(csrng_entropy_src_hw_if_req),
    .entropy_src_hw_if_i(csrng_entropy_src_hw_if_rsp),
    .lc_hw_debug_en_i(lc_ctrl_lc_hw_debug_en),
    .tl_i(csrng_tl_req),
    .tl_o(csrng_tl_rsp)
  );

  entropy_src #(
    .AlertAsyncOn(alert_handler_reg_pkg::AsyncOn[55:54]),
    .AlertSkewCycles(top_pkg::AlertSkewCycles),
    .RngBusWidth(EntropySrcRngBusWidth),
    .RngBusBitSelWidth(EntropySrcRngBusBitSelWidth),
    .HealthTestWindowWidth(EntropySrcHealthTestWindowWidth),
    .EsFifoDepth(EntropySrcEsFifoDepth),
    .DistrFifoDepth(EntropySrcDistrFifoDepth),
    .Stub(EntropySrcStub)
  ) u_entropy_src (
    // Clock and reset connections
    .clk_i(clkmgr_clocks.clk_main_secure),
    .rst_ni(rstmgr_resets.rst_lc_n),

    // Interrupts
    .intr_es_entropy_valid_o     (intr_entropy_src_es_entropy_valid),
    .intr_es_health_test_failed_o(intr_entropy_src_es_health_test_failed),
    .intr_es_observe_fifo_ready_o(intr_entropy_src_es_observe_fifo_ready),
    .intr_es_fatal_err_o         (intr_entropy_src_es_fatal_err),

    // alert_handler[54]: recov_alert
    // alert_handler[55]: fatal_alert
    .alert_tx_o(alert_tx[55:54]),
    .alert_rx_i(alert_rx[55:54]),

    // Inter-module signals
    .entropy_src_hw_if_i(csrng_entropy_src_hw_if_req),
    .entropy_src_hw_if_o(csrng_entropy_src_hw_if_rsp),
    .entropy_src_rng_enable_o(entropy_src_entropy_src_rng_enable),
    .entropy_src_rng_valid_i(ast_rng_val),
    .entropy_src_rng_bits_i(ast_rng_b),
    .entropy_src_xht_valid_o(),
    .entropy_src_xht_bits_o(),
    .entropy_src_xht_bit_sel_o(),
    .entropy_src_xht_health_test_window_o(),
    .entropy_src_xht_meta_o(),
    .entropy_src_xht_meta_i(entropy_src_pkg::ENTROPY_SRC_XHT_META_RSP_DEFAULT),
    .rng_fips_o(entropy_src_rng_fips),
    .tl_i(entropy_src_tl_req),
    .tl_o(entropy_src_tl_rsp)
  );

  edn #(
    .AlertAsyncOn(alert_handler_reg_pkg::AsyncOn[57:56]),
    .AlertSkewCycles(top_pkg::AlertSkewCycles),
    .NumEndPoints(Edn0NumEndPoints)
  ) u_edn0 (
    // Clock and reset connections
    .clk_i(clkmgr_clocks.clk_main_secure),
    .rst_ni(rstmgr_resets.rst_lc_n),

    // Interrupts
    .intr_edn_cmd_req_done_o(intr_edn0_edn_cmd_req_done),
    .intr_edn_fatal_err_o   (intr_edn0_edn_fatal_err),

    // alert_handler[56]: recov_alert
    // alert_handler[57]: fatal_alert
    .alert_tx_o(alert_tx[57:56]),
    .alert_rx_i(alert_rx[57:56]),

    // Inter-module signals
    .csrng_cmd_o(csrng_csrng_cmd_req[0]),
    .csrng_cmd_i(csrng_csrng_cmd_rsp[0]),
    .edn_i(edn0_edn_req),
    .edn_o(edn0_edn_rsp),
    .tl_i(edn0_tl_req),
    .tl_o(edn0_tl_rsp)
  );

  edn #(
    .AlertAsyncOn(alert_handler_reg_pkg::AsyncOn[59:58]),
    .AlertSkewCycles(top_pkg::AlertSkewCycles),
    .NumEndPoints(Edn1NumEndPoints)
  ) u_edn1 (
    // Clock and reset connections
    .clk_i(clkmgr_clocks.clk_main_secure),
    .rst_ni(rstmgr_resets.rst_lc_n),

    // Interrupts
    .intr_edn_cmd_req_done_o(intr_edn1_edn_cmd_req_done),
    .intr_edn_fatal_err_o   (intr_edn1_edn_fatal_err),

    // alert_handler[58]: recov_alert
    // alert_handler[59]: fatal_alert
    .alert_tx_o(alert_tx[59:58]),
    .alert_rx_i(alert_rx[59:58]),

    // Inter-module signals
    .csrng_cmd_o(csrng_csrng_cmd_req[1]),
    .csrng_cmd_i(csrng_csrng_cmd_rsp[1]),
    .edn_i(edn1_edn_req),
    .edn_o(edn1_edn_rsp),
    .tl_i(edn1_tl_req),
    .tl_o(edn1_tl_rsp)
  );

  sram_ctrl #(
    .AlertAsyncOn(alert_handler_reg_pkg::AsyncOn[60]),
    .AlertSkewCycles(top_pkg::AlertSkewCycles),
    .RndCnstSramKey(RndCnstSramCtrlMainSramKey),
    .RndCnstSramNonce(RndCnstSramCtrlMainSramNonce),
    .RndCnstLfsrSeed(RndCnstSramCtrlMainLfsrSeed),
    .RndCnstLfsrPerm(RndCnstSramCtrlMainLfsrPerm),
    .MemSizeRam(131072),
    .InstSize(SramCtrlMainInstSize),
    .NumRamInst(SramCtrlMainNumRamInst),
    .InstrExec(SramCtrlMainInstrExec),
    .NumPrinceRoundsHalf(SramCtrlMainNumPrinceRoundsHalf),
    .NumAddrScrRounds(SramCtrlMainNumAddrScrRounds),
    .Outstanding(SramCtrlMainOutstanding),
    .EccCorrection(SramCtrlMainEccCorrection),
    .SecZeroInit(SecSramCtrlMainZeroInit)
  ) u_sram_ctrl_main (
    // Clock and reset connections
    .clk_i(clkmgr_clocks.clk_main_infra),
    .clk_otp_i(clkmgr_clocks.clk_io_div4_infra),
    .rst_ni(rstmgr_resets.rst_lc_n),
    .rst_otp_ni(rstmgr_resets.rst_lc_io_div4_n),

    // alert_handler[60]: fatal_error
    .alert_tx_o(alert_tx[60]),
    .alert_rx_i(alert_rx[60]),

    // RACL policies
    .racl_policy_sel_ranges_ram_i(top_racl_pkg::RACL_RANGE_T_DEFAULT),

    // Inter-module signals
    .sram_otp_key_o(otp_ctrl_sram_otp_key_req[0]),
    .sram_otp_key_i(otp_ctrl_sram_otp_key_rsp[0]),
    .ram_cfg_i(sram_ctrl_main_ram_cfg_req),
    .ram_cfg_o(sram_ctrl_main_ram_cfg_rsp),
    .lc_escalate_en_i(lc_ctrl_lc_escalate_en),
    .lc_hw_debug_en_i(lc_ctrl_lc_hw_debug_en),
    .otp_en_sram_ifetch_i(sram_ctrl_main_otp_en_sram_ifetch),
    .racl_policies_i(top_racl_pkg::RACL_POLICY_VEC_DEFAULT),
    .racl_error_o(),
    .sram_rerror_o(),
    .regs_tl_i(sram_ctrl_main_regs_tl_req),
    .regs_tl_o(sram_ctrl_main_regs_tl_rsp),
    .ram_tl_i(sram_ctrl_main_ram_tl_req),
    .ram_tl_o(sram_ctrl_main_ram_tl_rsp)
  );

  sram_ctrl #(
    .AlertAsyncOn(alert_handler_reg_pkg::AsyncOn[61]),
    .AlertSkewCycles(top_pkg::AlertSkewCycles),
    .RndCnstSramKey(RndCnstSramCtrlSecSramKey),
    .RndCnstSramNonce(RndCnstSramCtrlSecSramNonce),
    .RndCnstLfsrSeed(RndCnstSramCtrlSecLfsrSeed),
    .RndCnstLfsrPerm(RndCnstSramCtrlSecLfsrPerm),
    .MemSizeRam(65536),
    .InstSize(SramCtrlSecInstSize),
    .NumRamInst(SramCtrlSecNumRamInst),
    .InstrExec(SramCtrlSecInstrExec),
    .NumPrinceRoundsHalf(SramCtrlSecNumPrinceRoundsHalf),
    .NumAddrScrRounds(SramCtrlSecNumAddrScrRounds),
    .Outstanding(SramCtrlSecOutstanding),
    .EccCorrection(SramCtrlSecEccCorrection),
    .SecZeroInit(SecSramCtrlSecZeroInit)
  ) u_sram_ctrl_sec (
    // Clock and reset connections
    .clk_i(clkmgr_clocks.clk_main_infra),
    .clk_otp_i(clkmgr_clocks.clk_io_div4_infra),
    .rst_ni(rstmgr_resets.rst_lc_n),
    .rst_otp_ni(rstmgr_resets.rst_lc_io_div4_n),

    // alert_handler[61]: fatal_error
    .alert_tx_o(alert_tx[61]),
    .alert_rx_i(alert_rx[61]),

    // RACL policies
    .racl_policy_sel_ranges_ram_i(top_racl_pkg::RACL_RANGE_T_DEFAULT),

    // Inter-module signals
    .sram_otp_key_o(otp_ctrl_sram_otp_key_req[1]),
    .sram_otp_key_i(otp_ctrl_sram_otp_key_rsp[1]),
    .ram_cfg_i(sram_ctrl_sec_ram_cfg_req),
    .ram_cfg_o(sram_ctrl_sec_ram_cfg_rsp),
    .lc_escalate_en_i(lc_ctrl_lc_escalate_en),
    .lc_hw_debug_en_i(lc_ctrl_lc_hw_debug_en),
    .otp_en_sram_ifetch_i(sram_ctrl_sec_otp_en_sram_ifetch),
    .racl_policies_i(top_racl_pkg::RACL_POLICY_VEC_DEFAULT),
    .racl_error_o(),
    .sram_rerror_o(),
    .regs_tl_i(sram_ctrl_sec_regs_tl_req),
    .regs_tl_o(sram_ctrl_sec_regs_tl_rsp),
    .ram_tl_i(sram_ctrl_sec_ram_tl_req),
    .ram_tl_o(sram_ctrl_sec_ram_tl_rsp)
  );

  rom_ctrl #(
    .AlertAsyncOn(alert_handler_reg_pkg::AsyncOn[62]),
    .AlertSkewCycles(top_pkg::AlertSkewCycles),
    .BootRomInitFile(RomCtrlBootRomInitFile),
    .FlopToKmac(RomCtrlFlopToKmac),
    .RndCnstScrNonce(RndCnstRomCtrlScrNonce),
    .RndCnstScrKey(RndCnstRomCtrlScrKey),
    .SecDisableScrambling(SecRomCtrlDisableScrambling),
    .MemSizeRom(196608)
  ) u_rom_ctrl (
    // Clock and reset connections
    .clk_i(clkmgr_clocks.clk_main_infra),
    .rst_ni(rstmgr_resets.rst_lc_n),

    // alert_handler[62]: fatal
    .alert_tx_o(alert_tx[62]),
    .alert_rx_i(alert_rx[62]),

    // Inter-module signals
    .rom_cfg_i(rom_ctrl_rom_cfg_req),
    .rom_cfg_o(rom_ctrl_rom_cfg_rsp),
    .pwrmgr_data_o(rom_ctrl_pwrmgr_data_o),
    .keymgr_data_o(rom_ctrl_keymgr_data),
    .kmac_data_o(kmac_app_req[2]),
    .kmac_data_i(kmac_app_rsp[2]),
    .regs_tl_i(rom_ctrl_regs_tl_req),
    .regs_tl_o(rom_ctrl_regs_tl_rsp),
    .rom_tl_i(rom_ctrl_rom_tl_req),
    .rom_tl_o(rom_ctrl_rom_tl_rsp)
  );

  rv_core_ibex #(
    .AlertAsyncOn(alert_handler_reg_pkg::AsyncOn[66:63]),
    .AlertSkewCycles(top_pkg::AlertSkewCycles),
    .RndCnstLfsrSeed(RndCnstRvCoreIbexLfsrSeed),
    .RndCnstLfsrPerm(RndCnstRvCoreIbexLfsrPerm),
    .RndCnstIbexKey(RndCnstRvCoreIbexIbexKey),
    .RndCnstIbexNonce(RndCnstRvCoreIbexIbexNonce),
    .NEscalationSeverities(AlertHandlerEscNumSeverities),
    .WidthPingCounter(AlertHandlerEscPingCountWidth),
    .PMPEnable(RvCoreIbexPMPEnable),
    .PMPGranularity(RvCoreIbexPMPGranularity),
    .PMPNumRegions(RvCoreIbexPMPNumRegions),
    .MHPMCounterNum(RvCoreIbexMHPMCounterNum),
    .MHPMCounterWidth(RvCoreIbexMHPMCounterWidth),
    .PMPRstCfg(RvCoreIbexPMPRstCfg),
    .PMPRstAddr(RvCoreIbexPMPRstAddr),
    .PMPRstMsecCfg(RvCoreIbexPMPRstMsecCfg),
    .CheriotRevBitmapAddrWidth(RvCoreIbexCheriotRevBitmapAddrWidth),
    .CheriotRevBitmapBaseAddr(RvCoreIbexCheriotRevBitmapBaseAddr),
    .CheriotTrvkHeapBaseAddr(RvCoreIbexCheriotTrvkHeapBaseAddr),
    .RV32E(RvCoreIbexRV32E),
    .RV32M(RvCoreIbexRV32M),
    .RV32B(RvCoreIbexRV32B),
    .RV32ZC(RvCoreIbexRV32ZC),
    .RegFile(RvCoreIbexRegFile),
    .BranchTargetALU(RvCoreIbexBranchTargetALU),
    .WritebackStage(RvCoreIbexWritebackStage),
    .ICache(RvCoreIbexICache),
    .ICacheECC(RvCoreIbexICacheECC),
    .ICacheScramble(RvCoreIbexICacheScramble),
    .ICacheNWays(RvCoreIbexICacheNWays),
    .BranchPredictor(RvCoreIbexBranchPredictor),
    .DbgTriggerEn(RvCoreIbexDbgTriggerEn),
    .DbgHwBreakNum(RvCoreIbexDbgHwBreakNum),
    .SecureIbex(RvCoreIbexSecureIbex),
    .DmBaseAddr(RvCoreIbexDmBaseAddr),
    .DmAddrMask(RvCoreIbexDmAddrMask),
    .DmHaltAddr(RvCoreIbexDmHaltAddr),
    .DmExceptionAddr(RvCoreIbexDmExceptionAddr),
    .PipeLine(RvCoreIbexPipeLine),
    .TlulHostUserRsvdBits(RvCoreIbexTlulHostUserRsvdBits),
    .CsrMvendorId(RvCoreIbexCsrMvendorId),
    .CsrMimpId(RvCoreIbexCsrMimpId),
    .InstructionPipeline(RvCoreIbexInstructionPipeline)
  ) u_rv_core_ibex (
    // Clock and reset connections
    .clk_i(clkmgr_clocks.clk_main_infra),
    .clk_edn_i(clkmgr_clocks.clk_main_infra),
    .clk_esc_i(clkmgr_clocks.clk_io_div4_secure),
    .clk_otp_i(clkmgr_clocks.clk_io_div4_secure),
    .rst_ni(rstmgr_resets.rst_lc_n),
    .rst_edn_ni(rstmgr_resets.rst_lc_n),
    .rst_esc_ni(rstmgr_resets.rst_lc_io_div4_n),
    .rst_otp_ni(rstmgr_resets.rst_lc_io_div4_n),

    // DFT/scan connections
    .scanmode_i,
    .scan_rst_ni,

    // alert_handler[63]: fatal_sw_err
    // alert_handler[64]: recov_sw_err
    // alert_handler[65]: fatal_hw_err
    // alert_handler[66]: recov_hw_err
    .alert_tx_o(alert_tx[66:63]),
    .alert_rx_i(alert_rx[66:63]),

    // Inter-module signals
    .rst_cpu_n_o(),
    .cheriot_ena_o(rv_core_ibex_cheriot_ena),
    .cheriot_ena_memsys_o(rv_core_ibex_cheriot_ena_memsys),
    .cheriot_ena_memsys_shadow_o(rv_core_ibex_cheriot_ena_memsys_shadow),
    .cheriot_ena_cmp_o(rv_core_ibex_cheriot_ena_cmp),
    .cored_tl_h_o(rv_core_ibex_cored_tl_h_req),
    .cored_tl_h_i(rv_core_ibex_cored_tl_h_rsp),
    .cored_tag_h2d_o(rv_core_ibex_cored_tag_h2d),
    .cored_tag_d2h_i(cheriot_mem_sys_cored_tag_d2h),
    .corerevbm_tl_o(rv_core_ibex_corerevbm_tl_req),
    .corerevbm_tl_i(rv_core_ibex_corerevbm_tl_rsp),
    .ram_cfg_icache_tag_i(rv_core_ibex_ram_cfg_icache_tag_req),
    .ram_cfg_icache_tag_o(rv_core_ibex_ram_cfg_icache_tag_rsp),
    .ram_cfg_icache_data_i(rv_core_ibex_ram_cfg_icache_data_req),
    .ram_cfg_icache_data_o(rv_core_ibex_ram_cfg_icache_data_rsp),
    .hart_id_i(rv_core_ibex_hart_id),
    .boot_addr_i(rv_core_ibex_boot_addr),
    .irq_software_i(rv_plic_msip),
    .irq_timer_i(rv_core_ibex_irq_timer),
    .irq_external_i(rv_plic_irq),
    .esc_tx_i(alert_handler_esc_tx[0]),
    .esc_rx_o(alert_handler_esc_rx[0]),
    .debug_req_i(rv_dm_debug_req),
    .crash_dump_o(rv_core_ibex_crash_dump),
    .lc_cpu_en_i(lc_ctrl_lc_cpu_en),
    .pwrmgr_cpu_en_i(pwrmgr_fetch_en_i),
    .pwrmgr_o(rv_core_ibex_pwrmgr_o),
    .nmi_wdog_i(aon_timer_nmi_wdog_timer_bark_i),
    .edn_o(edn0_edn_req[7]),
    .edn_i(edn0_edn_rsp[7]),
    .icache_otp_key_o(otp_ctrl_sram_otp_key_req[4]),
    .icache_otp_key_i(otp_ctrl_sram_otp_key_rsp[4]),
    .corei_tl_h_o(main_tl_rv_core_ibex__corei_req),
    .corei_tl_h_i(main_tl_rv_core_ibex__corei_rsp),
    .cfg_tl_d_i(rv_core_ibex_cfg_tl_d_req),
    .cfg_tl_d_o(rv_core_ibex_cfg_tl_d_rsp)
  );

  cheriot_mem_sys #(
    .AlertAsyncOn(alert_handler_reg_pkg::AsyncOn[68:67]),
    .AlertSkewCycles(top_pkg::AlertSkewCycles),
    .MainSramBaseAddr(CheriotMemSysMainSramBaseAddr),
    .MainSramTopAddr(CheriotMemSysMainSramTopAddr),
    .NvmBaseAddr(CheriotMemSysNvmBaseAddr),
    .NvmTopAddr(CheriotMemSysNvmTopAddr),
    .MetaSramBaseAddr(CheriotMemSysMetaSramBaseAddr),
    .MemSizeRevbm(3072),
    .SecLockstep(SecCheriotMemSysLockstep),
    .LockstepOffset(CheriotMemSysLockstepOffset)
  ) u_cheriot_mem_sys (
    // Clock and reset connections
    .clk_i(clkmgr_clocks.clk_main_infra),
    .rst_shadowed_ni(rstmgr_resets.rst_lc_shadowed_n),
    .rst_ni(rstmgr_resets.rst_lc_n),

    // DFT/scan connections
    .scanmode_i,
    .scan_rst_ni,

    // Interrupts
    .intr_tbre_done_o(intr_cheriot_mem_sys_tbre_done),

    // alert_handler[67]: fatal_fault
    // alert_handler[68]: recov_ctrl_update_err
    .alert_tx_o(alert_tx[68:67]),
    .alert_rx_i(alert_rx[68:67]),

    // Inter-module signals
    .cheriot_ena_i(rv_core_ibex_cheriot_ena_memsys),
    .cheriot_ena_shadow_i(rv_core_ibex_cheriot_ena_memsys_shadow),
    .cheriot_ena_cmp_i(rv_core_ibex_cheriot_ena_cmp),
    .cored_tl_d_i(rv_core_ibex_cored_tl_h_req),
    .cored_tl_d_o(rv_core_ibex_cored_tl_h_rsp),
    .cored_tag_h2d_i(rv_core_ibex_cored_tag_h2d),
    .cored_tag_d2h_o(cheriot_mem_sys_cored_tag_d2h),
    .corerevbm_tl_i(rv_core_ibex_corerevbm_tl_req),
    .corerevbm_tl_o(rv_core_ibex_corerevbm_tl_rsp),
    .meta_sram_tl_o(cheriot_mem_sys_meta_sram_tl_req),
    .meta_sram_tl_i(cheriot_mem_sys_meta_sram_tl_rsp),
    .cored_tl_h_o(main_tl_cheriot_mem_sys__cored_req),
    .cored_tl_h_i(main_tl_cheriot_mem_sys__cored_rsp),
    .tbre_tl_h_o(main_tl_cheriot_mem_sys__tbre_req),
    .tbre_tl_h_i(main_tl_cheriot_mem_sys__tbre_rsp),
    .regs_tl_d_i(cheriot_mem_sys_regs_tl_d_req),
    .regs_tl_d_o(cheriot_mem_sys_regs_tl_d_rsp),
    .revbm_tl_d_i(cheriot_mem_sys_revbm_tl_d_req),
    .revbm_tl_d_o(cheriot_mem_sys_revbm_tl_d_rsp)
  );

  sram_ctrl #(
    .AlertAsyncOn(alert_handler_reg_pkg::AsyncOn[69]),
    .AlertSkewCycles(top_pkg::AlertSkewCycles),
    .RndCnstSramKey(RndCnstSramCtrlMetaSramKey),
    .RndCnstSramNonce(RndCnstSramCtrlMetaSramNonce),
    .RndCnstLfsrSeed(RndCnstSramCtrlMetaLfsrSeed),
    .RndCnstLfsrPerm(RndCnstSramCtrlMetaLfsrPerm),
    .MemSizeRam(38912),
    .InstSize(SramCtrlMetaInstSize),
    .NumRamInst(SramCtrlMetaNumRamInst),
    .InstrExec(SramCtrlMetaInstrExec),
    .NumPrinceRoundsHalf(SramCtrlMetaNumPrinceRoundsHalf),
    .NumAddrScrRounds(SramCtrlMetaNumAddrScrRounds),
    .Outstanding(SramCtrlMetaOutstanding),
    .EccCorrection(SramCtrlMetaEccCorrection),
    .SecZeroInit(SecSramCtrlMetaZeroInit)
  ) u_sram_ctrl_meta (
    // Clock and reset connections
    .clk_i(clkmgr_clocks.clk_main_infra),
    .clk_otp_i(clkmgr_clocks.clk_io_div4_infra),
    .rst_ni(rstmgr_resets.rst_lc_n),
    .rst_otp_ni(rstmgr_resets.rst_lc_io_div4_n),

    // alert_handler[69]: fatal_error
    .alert_tx_o(alert_tx[69]),
    .alert_rx_i(alert_rx[69]),

    // RACL policies
    .racl_policy_sel_ranges_ram_i(top_racl_pkg::RACL_RANGE_T_DEFAULT),

    // Inter-module signals
    .sram_otp_key_o(otp_ctrl_sram_otp_key_req[3]),
    .sram_otp_key_i(otp_ctrl_sram_otp_key_rsp[3]),
    .ram_cfg_i(sram_ctrl_meta_ram_cfg_req),
    .ram_cfg_o(sram_ctrl_meta_ram_cfg_rsp),
    .lc_escalate_en_i(lc_ctrl_lc_escalate_en),
    .lc_hw_debug_en_i(lc_ctrl_lc_hw_debug_en),
    .otp_en_sram_ifetch_i(prim_mubi_pkg::MuBi8False),
    .racl_policies_i(top_racl_pkg::RACL_POLICY_VEC_DEFAULT),
    .racl_error_o(),
    .sram_rerror_o(),
    .regs_tl_i(sram_ctrl_meta_regs_tl_req),
    .regs_tl_o(sram_ctrl_meta_regs_tl_rsp),
    .ram_tl_i(cheriot_mem_sys_meta_sram_tl_req),
    .ram_tl_o(cheriot_mem_sys_meta_sram_tl_rsp)
  );


  // Interrupt assignments
  assign intr_vector = {
    intr_cheriot_mem_sys_tbre_done,           // ID 221
    intr_edn1_edn_fatal_err,                  // ID 220
    intr_edn1_edn_cmd_req_done,               // ID 219
    intr_edn0_edn_fatal_err,                  // ID 218
    intr_edn0_edn_cmd_req_done,               // ID 217
    intr_entropy_src_es_fatal_err,            // ID 216
    intr_entropy_src_es_observe_fifo_ready,   // ID 215
    intr_entropy_src_es_health_test_failed,   // ID 214
    intr_entropy_src_es_entropy_valid,        // ID 213
    intr_csrng_cs_fatal_err,                  // ID 212
    intr_csrng_cs_hw_inst_exc,                // ID 211
    intr_csrng_cs_entropy_req,                // ID 210
    intr_csrng_cs_cmd_req_done,               // ID 209
    intr_keymgr_dpe_op_done,                  // ID 208
    intr_otbn_done,                           // ID 207
    intr_kmac_kmac_err,                       // ID 206
    intr_kmac_fifo_empty,                     // ID 205
    intr_kmac_kmac_done,                      // ID 204
    intr_hmac_hmac_err,                       // ID 203
    intr_hmac_fifo_empty,                     // ID 202
    intr_hmac_hmac_done,                      // ID 201
    intr_rram_ctrl_corr2_err,                 // ID 200
    intr_rram_ctrl_corr1_err,                 // ID 199
    intr_rram_ctrl_op_done,                   // ID 198
    intr_rram_ctrl_rd_lvl,                    // ID 197
    intr_rram_ctrl_rd_full,                   // ID 196
    intr_rram_ctrl_wr_lvl,                    // ID 195
    intr_rram_ctrl_wr_empty,                  // ID 194
    intr_vector_pd_aon_i[6],                  // ID 193 (sensor_ctrl_init_status_change)
    intr_vector_pd_aon_i[5],                  // ID 192 (sensor_ctrl_io_status_change)
    intr_vector_pd_aon_i[4],                  // ID 191 (aon_timer_wdog_timer_bark)
    intr_vector_pd_aon_i[3],                  // ID 190 (aon_timer_wkup_timer_expired)
    intr_vector_pd_aon_i[2],                  // ID 189 (adc_ctrl_match_pending)
    intr_vector_pd_aon_i[1],                  // ID 188 (sysrst_ctrl_event_detected)
    intr_vector_pd_aon_i[0],                  // ID 187 (pwrmgr_wakeup)
    intr_usbdev_av_setup_empty,               // ID 186
    intr_usbdev_link_out_err,                 // ID 185
    intr_usbdev_powered,                      // ID 184
    intr_usbdev_frame,                        // ID 183
    intr_usbdev_rx_bitstuff_err,              // ID 182
    intr_usbdev_rx_pid_err,                   // ID 181
    intr_usbdev_rx_crc_err,                   // ID 180
    intr_usbdev_link_in_err,                  // ID 179
    intr_usbdev_av_overflow,                  // ID 178
    intr_usbdev_rx_full,                      // ID 177
    intr_usbdev_av_out_empty,                 // ID 176
    intr_usbdev_link_resume,                  // ID 175
    intr_usbdev_link_suspend,                 // ID 174
    intr_usbdev_link_reset,                   // ID 173
    intr_usbdev_host_lost,                    // ID 172
    intr_usbdev_disconnected,                 // ID 171
    intr_usbdev_pkt_sent,                     // ID 170
    intr_usbdev_pkt_received,                 // ID 169
    intr_spi_host1_spi_event,                 // ID 168
    intr_spi_host1_error,                     // ID 167
    intr_spi_host0_spi_event,                 // ID 166
    intr_spi_host0_error,                     // ID 165
    intr_alert_handler_classd,                // ID 164
    intr_alert_handler_classc,                // ID 163
    intr_alert_handler_classb,                // ID 162
    intr_alert_handler_classa,                // ID 161
    intr_otp_ctrl_otp_error,                  // ID 160
    intr_otp_ctrl_otp_operation_done,         // ID 159
    intr_rv_timer_timer_expired_hart0_timer0, // ID 158
    intr_i3c1_targ,                           // ID 157
    intr_i3c1_hci,                            // ID 156
    intr_i3c0_targ,                           // ID 155
    intr_i3c0_hci,                            // ID 154
    intr_i2c2_host_timeout,                   // ID 153
    intr_i2c2_unexp_stop,                     // ID 152
    intr_i2c2_acq_stretch,                    // ID 151
    intr_i2c2_tx_threshold,                   // ID 150
    intr_i2c2_tx_stretch,                     // ID 149
    intr_i2c2_cmd_complete,                   // ID 148
    intr_i2c2_sda_unstable,                   // ID 147
    intr_i2c2_stretch_timeout,                // ID 146
    intr_i2c2_sda_interference,               // ID 145
    intr_i2c2_scl_interference,               // ID 144
    intr_i2c2_controller_halt,                // ID 143
    intr_i2c2_rx_overflow,                    // ID 142
    intr_i2c2_acq_threshold,                  // ID 141
    intr_i2c2_rx_threshold,                   // ID 140
    intr_i2c2_fmt_threshold,                  // ID 139
    intr_i2c1_host_timeout,                   // ID 138
    intr_i2c1_unexp_stop,                     // ID 137
    intr_i2c1_acq_stretch,                    // ID 136
    intr_i2c1_tx_threshold,                   // ID 135
    intr_i2c1_tx_stretch,                     // ID 134
    intr_i2c1_cmd_complete,                   // ID 133
    intr_i2c1_sda_unstable,                   // ID 132
    intr_i2c1_stretch_timeout,                // ID 131
    intr_i2c1_sda_interference,               // ID 130
    intr_i2c1_scl_interference,               // ID 129
    intr_i2c1_controller_halt,                // ID 128
    intr_i2c1_rx_overflow,                    // ID 127
    intr_i2c1_acq_threshold,                  // ID 126
    intr_i2c1_rx_threshold,                   // ID 125
    intr_i2c1_fmt_threshold,                  // ID 124
    intr_i2c0_host_timeout,                   // ID 123
    intr_i2c0_unexp_stop,                     // ID 122
    intr_i2c0_acq_stretch,                    // ID 121
    intr_i2c0_tx_threshold,                   // ID 120
    intr_i2c0_tx_stretch,                     // ID 119
    intr_i2c0_cmd_complete,                   // ID 118
    intr_i2c0_sda_unstable,                   // ID 117
    intr_i2c0_stretch_timeout,                // ID 116
    intr_i2c0_sda_interference,               // ID 115
    intr_i2c0_scl_interference,               // ID 114
    intr_i2c0_controller_halt,                // ID 113
    intr_i2c0_rx_overflow,                    // ID 112
    intr_i2c0_acq_threshold,                  // ID 111
    intr_i2c0_rx_threshold,                   // ID 110
    intr_i2c0_fmt_threshold,                  // ID 109
    intr_spi_device_tpm_rdfifo_drop,          // ID 108
    intr_spi_device_tpm_rdfifo_cmd_end,       // ID 107
    intr_spi_device_tpm_header_not_empty,     // ID 106
    intr_spi_device_readbuf_flip,             // ID 105
    intr_spi_device_readbuf_watermark,        // ID 104
    intr_spi_device_upload_payload_overflow,  // ID 103
    intr_spi_device_upload_payload_not_empty, // ID 102
    intr_spi_device_upload_cmdfifo_not_empty, // ID 101
    intr_gpio1_gpio,                          // IDs [69 +: 32]
    intr_gpio0_gpio,                          // IDs [37 +: 32]
    intr_uart3_tx_empty,                      // ID 36
    intr_uart3_rx_parity_err,                 // ID 35
    intr_uart3_rx_timeout,                    // ID 34
    intr_uart3_rx_break_err,                  // ID 33
    intr_uart3_rx_frame_err,                  // ID 32
    intr_uart3_rx_overflow,                   // ID 31
    intr_uart3_tx_done,                       // ID 30
    intr_uart3_rx_watermark,                  // ID 29
    intr_uart3_tx_watermark,                  // ID 28
    intr_uart2_tx_empty,                      // ID 27
    intr_uart2_rx_parity_err,                 // ID 26
    intr_uart2_rx_timeout,                    // ID 25
    intr_uart2_rx_break_err,                  // ID 24
    intr_uart2_rx_frame_err,                  // ID 23
    intr_uart2_rx_overflow,                   // ID 22
    intr_uart2_tx_done,                       // ID 21
    intr_uart2_rx_watermark,                  // ID 20
    intr_uart2_tx_watermark,                  // ID 19
    intr_uart1_tx_empty,                      // ID 18
    intr_uart1_rx_parity_err,                 // ID 17
    intr_uart1_rx_timeout,                    // ID 16
    intr_uart1_rx_break_err,                  // ID 15
    intr_uart1_rx_frame_err,                  // ID 14
    intr_uart1_rx_overflow,                   // ID 13
    intr_uart1_tx_done,                       // ID 12
    intr_uart1_rx_watermark,                  // ID 11
    intr_uart1_tx_watermark,                  // ID 10
    intr_uart0_tx_empty,                      // ID 9
    intr_uart0_rx_parity_err,                 // ID 8
    intr_uart0_rx_timeout,                    // ID 7
    intr_uart0_rx_break_err,                  // ID 6
    intr_uart0_rx_frame_err,                  // ID 5
    intr_uart0_rx_overflow,                   // ID 4
    intr_uart0_tx_done,                       // ID 3
    intr_uart0_rx_watermark,                  // ID 2
    intr_uart0_tx_watermark,                  // ID 1
    1'b0 // ID 0 is a special case and tied to zero.
  };

  // Instantiation of TL-UL crossbars
  xbar_main u_xbar_main (
    .clk_main_i(clkmgr_clocks.clk_main_infra),
    .clk_fixed_i(clkmgr_clocks.clk_io_div4_infra),
    .clk_usb_i(clkmgr_clocks.clk_usb_infra),
    .clk_io_i(clkmgr_clocks.clk_io_infra),
    .rst_main_ni(rstmgr_resets.rst_lc_n),
    .rst_fixed_ni(rstmgr_resets.rst_lc_io_div4_n),
    .rst_usb_ni(rstmgr_resets.rst_lc_usb_n),
    .rst_io_ni(rstmgr_resets.rst_lc_io_n),

    // port: tl_rv_core_ibex__corei
    .tl_rv_core_ibex__corei_i(main_tl_rv_core_ibex__corei_req),
    .tl_rv_core_ibex__corei_o(main_tl_rv_core_ibex__corei_rsp),

    // port: tl_cheriot_mem_sys__cored
    .tl_cheriot_mem_sys__cored_i(main_tl_cheriot_mem_sys__cored_req),
    .tl_cheriot_mem_sys__cored_o(main_tl_cheriot_mem_sys__cored_rsp),

    // port: tl_cheriot_mem_sys__tbre
    .tl_cheriot_mem_sys__tbre_i(main_tl_cheriot_mem_sys__tbre_req),
    .tl_cheriot_mem_sys__tbre_o(main_tl_cheriot_mem_sys__tbre_rsp),

    // port: tl_rv_dm__sba
    .tl_rv_dm__sba_i(main_tl_rv_dm__sba_req),
    .tl_rv_dm__sba_o(main_tl_rv_dm__sba_rsp),

    // port: tl_rv_dm__regs
    .tl_rv_dm__regs_o(rv_dm_regs_tl_d_req),
    .tl_rv_dm__regs_i(rv_dm_regs_tl_d_rsp),

    // port: tl_rv_dm__mem
    .tl_rv_dm__mem_o(rv_dm_mem_tl_d_req),
    .tl_rv_dm__mem_i(rv_dm_mem_tl_d_rsp),

    // port: tl_rom_ctrl__rom
    .tl_rom_ctrl__rom_o(rom_ctrl_rom_tl_req),
    .tl_rom_ctrl__rom_i(rom_ctrl_rom_tl_rsp),

    // port: tl_rom_ctrl__regs
    .tl_rom_ctrl__regs_o(rom_ctrl_regs_tl_req),
    .tl_rom_ctrl__regs_i(rom_ctrl_regs_tl_rsp),

    // port: tl_peri
    .tl_peri_o(main_tl_peri_req),
    .tl_peri_i(main_tl_peri_rsp),

    // port: tl_spi_host0
    .tl_spi_host0_o(spi_host0_tl_req),
    .tl_spi_host0_i(spi_host0_tl_rsp),

    // port: tl_spi_host1
    .tl_spi_host1_o(spi_host1_tl_req),
    .tl_spi_host1_i(spi_host1_tl_rsp),

    // port: tl_i3c0
    .tl_i3c0_o(i3c0_tl_req),
    .tl_i3c0_i(i3c0_tl_rsp),

    // port: tl_i3c1
    .tl_i3c1_o(i3c1_tl_req),
    .tl_i3c1_i(i3c1_tl_rsp),

    // port: tl_usbdev
    .tl_usbdev_o(usbdev_tl_req),
    .tl_usbdev_i(usbdev_tl_rsp),

    // port: tl_rram_ctrl__core
    .tl_rram_ctrl__core_o(rram_ctrl_core_tl_req),
    .tl_rram_ctrl__core_i(rram_ctrl_core_tl_rsp),

    // port: tl_rram_macro__prim
    .tl_rram_macro__prim_o(rram_macro_prim_tl_req),
    .tl_rram_macro__prim_i(rram_macro_prim_tl_rsp),

    // port: tl_rram_ctrl__host
    .tl_rram_ctrl__host_o(rram_ctrl_host_tl_req),
    .tl_rram_ctrl__host_i(rram_ctrl_host_tl_rsp),

    // port: tl_hmac
    .tl_hmac_o(hmac_tl_req),
    .tl_hmac_i(hmac_tl_rsp),

    // port: tl_kmac
    .tl_kmac_o(kmac_tl_req),
    .tl_kmac_i(kmac_tl_rsp),

    // port: tl_aes
    .tl_aes_o(aes_tl_req),
    .tl_aes_i(aes_tl_rsp),

    // port: tl_entropy_src
    .tl_entropy_src_o(entropy_src_tl_req),
    .tl_entropy_src_i(entropy_src_tl_rsp),

    // port: tl_csrng
    .tl_csrng_o(csrng_tl_req),
    .tl_csrng_i(csrng_tl_rsp),

    // port: tl_edn0
    .tl_edn0_o(edn0_tl_req),
    .tl_edn0_i(edn0_tl_rsp),

    // port: tl_edn1
    .tl_edn1_o(edn1_tl_req),
    .tl_edn1_i(edn1_tl_rsp),

    // port: tl_rv_plic
    .tl_rv_plic_o(rv_plic_tl_req),
    .tl_rv_plic_i(rv_plic_tl_rsp),

    // port: tl_otbn
    .tl_otbn_o(otbn_tl_req),
    .tl_otbn_i(otbn_tl_rsp),

    // port: tl_keymgr_dpe
    .tl_keymgr_dpe_o(keymgr_dpe_tl_req),
    .tl_keymgr_dpe_i(keymgr_dpe_tl_rsp),

    // port: tl_rv_core_ibex__cfg
    .tl_rv_core_ibex__cfg_o(rv_core_ibex_cfg_tl_d_req),
    .tl_rv_core_ibex__cfg_i(rv_core_ibex_cfg_tl_d_rsp),

    // port: tl_sram_ctrl_main__regs
    .tl_sram_ctrl_main__regs_o(sram_ctrl_main_regs_tl_req),
    .tl_sram_ctrl_main__regs_i(sram_ctrl_main_regs_tl_rsp),

    // port: tl_sram_ctrl_main__ram
    .tl_sram_ctrl_main__ram_o(sram_ctrl_main_ram_tl_req),
    .tl_sram_ctrl_main__ram_i(sram_ctrl_main_ram_tl_rsp),

    // port: tl_sram_ctrl_sec__regs
    .tl_sram_ctrl_sec__regs_o(sram_ctrl_sec_regs_tl_req),
    .tl_sram_ctrl_sec__regs_i(sram_ctrl_sec_regs_tl_rsp),

    // port: tl_sram_ctrl_meta__regs
    .tl_sram_ctrl_meta__regs_o(sram_ctrl_meta_regs_tl_req),
    .tl_sram_ctrl_meta__regs_i(sram_ctrl_meta_regs_tl_rsp),

    // port: tl_sram_ctrl_sec__ram
    .tl_sram_ctrl_sec__ram_o(sram_ctrl_sec_ram_tl_req),
    .tl_sram_ctrl_sec__ram_i(sram_ctrl_sec_ram_tl_rsp),

    // port: tl_cheriot_mem_sys__regs
    .tl_cheriot_mem_sys__regs_o(cheriot_mem_sys_regs_tl_d_req),
    .tl_cheriot_mem_sys__regs_i(cheriot_mem_sys_regs_tl_d_rsp),

    // port: tl_cheriot_mem_sys__revbm
    .tl_cheriot_mem_sys__revbm_o(cheriot_mem_sys_revbm_tl_d_req),
    .tl_cheriot_mem_sys__revbm_i(cheriot_mem_sys_revbm_tl_d_rsp),

    .scanmode_i
  );

  xbar_peri u_xbar_peri (
    .clk_peri_i(clkmgr_clocks.clk_io_div4_infra),
    .rst_peri_ni(rstmgr_resets.rst_lc_io_div4_n),

    // port: tl_main
    .tl_main_i(main_tl_peri_req),
    .tl_main_o(main_tl_peri_rsp),

    // port: tl_uart0
    .tl_uart0_o(uart0_tl_req),
    .tl_uart0_i(uart0_tl_rsp),

    // port: tl_uart1
    .tl_uart1_o(uart1_tl_req),
    .tl_uart1_i(uart1_tl_rsp),

    // port: tl_uart2
    .tl_uart2_o(uart2_tl_req),
    .tl_uart2_i(uart2_tl_rsp),

    // port: tl_uart3
    .tl_uart3_o(uart3_tl_req),
    .tl_uart3_i(uart3_tl_rsp),

    // port: tl_i2c0
    .tl_i2c0_o(i2c0_tl_req),
    .tl_i2c0_i(i2c0_tl_rsp),

    // port: tl_i2c1
    .tl_i2c1_o(i2c1_tl_req),
    .tl_i2c1_i(i2c1_tl_rsp),

    // port: tl_i2c2
    .tl_i2c2_o(i2c2_tl_req),
    .tl_i2c2_i(i2c2_tl_rsp),

    // port: tl_gpio0
    .tl_gpio0_o(gpio0_tl_req),
    .tl_gpio0_i(gpio0_tl_rsp),

    // port: tl_gpio1
    .tl_gpio1_o(gpio1_tl_req),
    .tl_gpio1_i(gpio1_tl_rsp),

    // port: tl_spi_device
    .tl_spi_device_o(spi_device_tl_req),
    .tl_spi_device_i(spi_device_tl_rsp),

    // port: tl_rv_timer
    .tl_rv_timer_o(rv_timer_tl_req),
    .tl_rv_timer_i(rv_timer_tl_rsp),

    // port: tl_pwrmgr
    .tl_pwrmgr_o(pwrmgr_tl_req_o),
    .tl_pwrmgr_i(pwrmgr_tl_rsp_i),

    // port: tl_rstmgr
    .tl_rstmgr_o(rstmgr_tl_req),
    .tl_rstmgr_i(rstmgr_tl_rsp),

    // port: tl_clkmgr
    .tl_clkmgr_o(clkmgr_tl_req),
    .tl_clkmgr_i(clkmgr_tl_rsp),

    // port: tl_pinmux
    .tl_pinmux_o(pinmux_tl_req_o),
    .tl_pinmux_i(pinmux_tl_rsp_i),

    // port: tl_otp_ctrl__core
    .tl_otp_ctrl__core_o(otp_ctrl_core_tl_req),
    .tl_otp_ctrl__core_i(otp_ctrl_core_tl_rsp),

    // port: tl_lc_ctrl__regs
    .tl_lc_ctrl__regs_o(lc_ctrl_regs_tl_req),
    .tl_lc_ctrl__regs_i(lc_ctrl_regs_tl_rsp),

    // port: tl_sensor_ctrl
    .tl_sensor_ctrl_o(sensor_ctrl_tl_req_o),
    .tl_sensor_ctrl_i(sensor_ctrl_tl_rsp_i),

    // port: tl_alert_handler
    .tl_alert_handler_o(alert_handler_tl_req),
    .tl_alert_handler_i(alert_handler_tl_rsp),

    // port: tl_sram_ctrl_ret__regs
    .tl_sram_ctrl_ret__regs_o(sram_ctrl_ret_regs_tl_req_o),
    .tl_sram_ctrl_ret__regs_i(sram_ctrl_ret_regs_tl_rsp_i),

    // port: tl_sram_ctrl_ret__ram
    .tl_sram_ctrl_ret__ram_o(sram_ctrl_ret_ram_tl_req_o),
    .tl_sram_ctrl_ret__ram_i(sram_ctrl_ret_ram_tl_rsp_i),

    // port: tl_aon_timer
    .tl_aon_timer_o(aon_timer_tl_req_o),
    .tl_aon_timer_i(aon_timer_tl_rsp_i),

    // port: tl_sysrst_ctrl
    .tl_sysrst_ctrl_o(sysrst_ctrl_tl_req_o),
    .tl_sysrst_ctrl_i(sysrst_ctrl_tl_rsp_i),

    // port: tl_adc_ctrl
    .tl_adc_ctrl_o(adc_ctrl_tl_req_o),
    .tl_adc_ctrl_i(adc_ctrl_tl_rsp_i),

    // port: tl_ast
    .tl_ast_o(ast_tl_req),
    .tl_ast_i(ast_tl_rsp),

    .scanmode_i
  );


  // Pinmux connections
  // All muxed inputs
  assign cio_spi_host0_sd_p2d[0] = mio_to_periph[MioInSpiHost0Sd0];
  assign cio_spi_host0_sd_p2d[1] = mio_to_periph[MioInSpiHost0Sd1];
  assign cio_spi_host0_sd_p2d[2] = mio_to_periph[MioInSpiHost0Sd2];
  assign cio_spi_host0_sd_p2d[3] = mio_to_periph[MioInSpiHost0Sd3];
  assign cio_spi_host1_sd_p2d[0] = mio_to_periph[MioInSpiHost1Sd0];
  assign cio_spi_host1_sd_p2d[1] = mio_to_periph[MioInSpiHost1Sd1];
  assign cio_spi_host1_sd_p2d[2] = mio_to_periph[MioInSpiHost1Sd2];
  assign cio_spi_host1_sd_p2d[3] = mio_to_periph[MioInSpiHost1Sd3];
  assign cio_spi_device_sd_p2d[0] = mio_to_periph[MioInSpiDeviceSd0];
  assign cio_spi_device_sd_p2d[1] = mio_to_periph[MioInSpiDeviceSd1];
  assign cio_spi_device_sd_p2d[2] = mio_to_periph[MioInSpiDeviceSd2];
  assign cio_spi_device_sd_p2d[3] = mio_to_periph[MioInSpiDeviceSd3];
  assign cio_gpio0_gpio_p2d[0] = mio_to_periph[MioInGpio0Gpio0];
  assign cio_gpio0_gpio_p2d[1] = mio_to_periph[MioInGpio0Gpio1];
  assign cio_gpio0_gpio_p2d[2] = mio_to_periph[MioInGpio0Gpio2];
  assign cio_gpio0_gpio_p2d[3] = mio_to_periph[MioInGpio0Gpio3];
  assign cio_gpio0_gpio_p2d[4] = mio_to_periph[MioInGpio0Gpio4];
  assign cio_gpio0_gpio_p2d[5] = mio_to_periph[MioInGpio0Gpio5];
  assign cio_gpio0_gpio_p2d[6] = mio_to_periph[MioInGpio0Gpio6];
  assign cio_gpio0_gpio_p2d[7] = mio_to_periph[MioInGpio0Gpio7];
  assign cio_gpio0_gpio_p2d[8] = mio_to_periph[MioInGpio0Gpio8];
  assign cio_gpio0_gpio_p2d[9] = mio_to_periph[MioInGpio0Gpio9];
  assign cio_gpio0_gpio_p2d[10] = mio_to_periph[MioInGpio0Gpio10];
  assign cio_gpio0_gpio_p2d[11] = mio_to_periph[MioInGpio0Gpio11];
  assign cio_gpio0_gpio_p2d[12] = mio_to_periph[MioInGpio0Gpio12];
  assign cio_gpio0_gpio_p2d[13] = mio_to_periph[MioInGpio0Gpio13];
  assign cio_gpio0_gpio_p2d[14] = mio_to_periph[MioInGpio0Gpio14];
  assign cio_gpio0_gpio_p2d[15] = mio_to_periph[MioInGpio0Gpio15];
  assign cio_gpio0_gpio_p2d[16] = mio_to_periph[MioInGpio0Gpio16];
  assign cio_gpio0_gpio_p2d[17] = mio_to_periph[MioInGpio0Gpio17];
  assign cio_gpio0_gpio_p2d[18] = mio_to_periph[MioInGpio0Gpio18];
  assign cio_gpio0_gpio_p2d[19] = mio_to_periph[MioInGpio0Gpio19];
  assign cio_gpio0_gpio_p2d[20] = mio_to_periph[MioInGpio0Gpio20];
  assign cio_gpio0_gpio_p2d[21] = mio_to_periph[MioInGpio0Gpio21];
  assign cio_gpio0_gpio_p2d[22] = mio_to_periph[MioInGpio0Gpio22];
  assign cio_gpio0_gpio_p2d[23] = mio_to_periph[MioInGpio0Gpio23];
  assign cio_gpio0_gpio_p2d[24] = mio_to_periph[MioInGpio0Gpio24];
  assign cio_gpio0_gpio_p2d[25] = mio_to_periph[MioInGpio0Gpio25];
  assign cio_gpio0_gpio_p2d[26] = mio_to_periph[MioInGpio0Gpio26];
  assign cio_gpio0_gpio_p2d[27] = mio_to_periph[MioInGpio0Gpio27];
  assign cio_gpio0_gpio_p2d[28] = mio_to_periph[MioInGpio0Gpio28];
  assign cio_gpio0_gpio_p2d[29] = mio_to_periph[MioInGpio0Gpio29];
  assign cio_gpio0_gpio_p2d[30] = mio_to_periph[MioInGpio0Gpio30];
  assign cio_gpio0_gpio_p2d[31] = mio_to_periph[MioInGpio0Gpio31];
  assign cio_gpio1_gpio_p2d[0] = mio_to_periph[MioInGpio1Gpio0];
  assign cio_gpio1_gpio_p2d[1] = mio_to_periph[MioInGpio1Gpio1];
  assign cio_gpio1_gpio_p2d[2] = mio_to_periph[MioInGpio1Gpio2];
  assign cio_gpio1_gpio_p2d[3] = mio_to_periph[MioInGpio1Gpio3];
  assign cio_gpio1_gpio_p2d[4] = mio_to_periph[MioInGpio1Gpio4];
  assign cio_gpio1_gpio_p2d[5] = mio_to_periph[MioInGpio1Gpio5];
  assign cio_gpio1_gpio_p2d[6] = mio_to_periph[MioInGpio1Gpio6];
  assign cio_gpio1_gpio_p2d[7] = mio_to_periph[MioInGpio1Gpio7];
  assign cio_gpio1_gpio_p2d[8] = mio_to_periph[MioInGpio1Gpio8];
  assign cio_gpio1_gpio_p2d[9] = mio_to_periph[MioInGpio1Gpio9];
  assign cio_gpio1_gpio_p2d[10] = mio_to_periph[MioInGpio1Gpio10];
  assign cio_gpio1_gpio_p2d[11] = mio_to_periph[MioInGpio1Gpio11];
  assign cio_gpio1_gpio_p2d[12] = mio_to_periph[MioInGpio1Gpio12];
  assign cio_gpio1_gpio_p2d[13] = mio_to_periph[MioInGpio1Gpio13];
  assign cio_gpio1_gpio_p2d[14] = mio_to_periph[MioInGpio1Gpio14];
  assign cio_gpio1_gpio_p2d[15] = mio_to_periph[MioInGpio1Gpio15];
  assign cio_gpio1_gpio_p2d[16] = mio_to_periph[MioInGpio1Gpio16];
  assign cio_gpio1_gpio_p2d[17] = mio_to_periph[MioInGpio1Gpio17];
  assign cio_gpio1_gpio_p2d[18] = mio_to_periph[MioInGpio1Gpio18];
  assign cio_gpio1_gpio_p2d[19] = mio_to_periph[MioInGpio1Gpio19];
  assign cio_gpio1_gpio_p2d[20] = mio_to_periph[MioInGpio1Gpio20];
  assign cio_gpio1_gpio_p2d[21] = mio_to_periph[MioInGpio1Gpio21];
  assign cio_gpio1_gpio_p2d[22] = mio_to_periph[MioInGpio1Gpio22];
  assign cio_gpio1_gpio_p2d[23] = mio_to_periph[MioInGpio1Gpio23];
  assign cio_gpio1_gpio_p2d[24] = mio_to_periph[MioInGpio1Gpio24];
  assign cio_gpio1_gpio_p2d[25] = mio_to_periph[MioInGpio1Gpio25];
  assign cio_gpio1_gpio_p2d[26] = mio_to_periph[MioInGpio1Gpio26];
  assign cio_gpio1_gpio_p2d[27] = mio_to_periph[MioInGpio1Gpio27];
  assign cio_gpio1_gpio_p2d[28] = mio_to_periph[MioInGpio1Gpio28];
  assign cio_gpio1_gpio_p2d[29] = mio_to_periph[MioInGpio1Gpio29];
  assign cio_gpio1_gpio_p2d[30] = mio_to_periph[MioInGpio1Gpio30];
  assign cio_gpio1_gpio_p2d[31] = mio_to_periph[MioInGpio1Gpio31];
  assign cio_i2c0_sda_p2d = mio_to_periph[MioInI2c0Sda];
  assign cio_i2c0_scl_p2d = mio_to_periph[MioInI2c0Scl];
  assign cio_i2c1_sda_p2d = mio_to_periph[MioInI2c1Sda];
  assign cio_i2c1_scl_p2d = mio_to_periph[MioInI2c1Scl];
  assign cio_i2c2_sda_p2d = mio_to_periph[MioInI2c2Sda];
  assign cio_i2c2_scl_p2d = mio_to_periph[MioInI2c2Scl];
  assign cio_i3c0_scl_p2d = mio_to_periph[MioInI3c0Scl];
  assign cio_i3c0_sda_p2d = mio_to_periph[MioInI3c0Sda];
  assign cio_i3c1_scl_p2d = mio_to_periph[MioInI3c1Scl];
  assign cio_i3c1_rstdet_scl_p2d = mio_to_periph[MioInI3c1Scl];
  assign cio_i3c1_sda_p2d = mio_to_periph[MioInI3c1Sda];
  assign cio_i3c1_rstdet_sda_p2d = mio_to_periph[MioInI3c1Sda];
  assign cio_usbdev_sense_p2d = mio_to_periph[MioInUsbdevSense];
  assign cio_spi_device_sck_p2d = mio_to_periph[MioInSpiDeviceSck];
  assign cio_spi_device_csb_p2d = mio_to_periph[MioInSpiDeviceCsb];
  assign cio_spi_device_tpm_csb_p2d = mio_to_periph[MioInSpiDeviceTpmCsb];
  assign cio_uart0_rx_p2d = mio_to_periph[MioInUart0Rx];
  assign cio_uart1_rx_p2d = mio_to_periph[MioInUart1Rx];
  assign cio_uart2_rx_p2d = mio_to_periph[MioInUart2Rx];
  assign cio_uart3_rx_p2d = mio_to_periph[MioInUart3Rx];
  logic unused_mio_to_periph;
  assign unused_mio_to_periph = ^{
    mio_to_periph[MioInSysrstCtrlEcRstL],
    mio_to_periph[MioInSysrstCtrlFlashWpL],
    mio_to_periph[MioInSysrstCtrlAcPresent],
    mio_to_periph[MioInSysrstCtrlKey0In],
    mio_to_periph[MioInSysrstCtrlKey1In],
    mio_to_periph[MioInSysrstCtrlKey2In],
    mio_to_periph[MioInSysrstCtrlPwrbIn],
    mio_to_periph[MioInSysrstCtrlLidOpen]
  };

  // All muxed outputs
  assign periph_to_mio[MioOutSpiHost0Sd0] = cio_spi_host0_sd_d2p[0];
  assign periph_to_mio[MioOutSpiHost0Sd1] = cio_spi_host0_sd_d2p[1];
  assign periph_to_mio[MioOutSpiHost0Sd2] = cio_spi_host0_sd_d2p[2];
  assign periph_to_mio[MioOutSpiHost0Sd3] = cio_spi_host0_sd_d2p[3];
  assign periph_to_mio[MioOutSpiHost1Sd0] = cio_spi_host1_sd_d2p[0];
  assign periph_to_mio[MioOutSpiHost1Sd1] = cio_spi_host1_sd_d2p[1];
  assign periph_to_mio[MioOutSpiHost1Sd2] = cio_spi_host1_sd_d2p[2];
  assign periph_to_mio[MioOutSpiHost1Sd3] = cio_spi_host1_sd_d2p[3];
  assign periph_to_mio[MioOutSpiDeviceSd0] = cio_spi_device_sd_d2p[0];
  assign periph_to_mio[MioOutSpiDeviceSd1] = cio_spi_device_sd_d2p[1];
  assign periph_to_mio[MioOutSpiDeviceSd2] = cio_spi_device_sd_d2p[2];
  assign periph_to_mio[MioOutSpiDeviceSd3] = cio_spi_device_sd_d2p[3];
  assign periph_to_mio[MioOutGpio0Gpio0] = cio_gpio0_gpio_d2p[0];
  assign periph_to_mio[MioOutGpio0Gpio1] = cio_gpio0_gpio_d2p[1];
  assign periph_to_mio[MioOutGpio0Gpio2] = cio_gpio0_gpio_d2p[2];
  assign periph_to_mio[MioOutGpio0Gpio3] = cio_gpio0_gpio_d2p[3];
  assign periph_to_mio[MioOutGpio0Gpio4] = cio_gpio0_gpio_d2p[4];
  assign periph_to_mio[MioOutGpio0Gpio5] = cio_gpio0_gpio_d2p[5];
  assign periph_to_mio[MioOutGpio0Gpio6] = cio_gpio0_gpio_d2p[6];
  assign periph_to_mio[MioOutGpio0Gpio7] = cio_gpio0_gpio_d2p[7];
  assign periph_to_mio[MioOutGpio0Gpio8] = cio_gpio0_gpio_d2p[8];
  assign periph_to_mio[MioOutGpio0Gpio9] = cio_gpio0_gpio_d2p[9];
  assign periph_to_mio[MioOutGpio0Gpio10] = cio_gpio0_gpio_d2p[10];
  assign periph_to_mio[MioOutGpio0Gpio11] = cio_gpio0_gpio_d2p[11];
  assign periph_to_mio[MioOutGpio0Gpio12] = cio_gpio0_gpio_d2p[12];
  assign periph_to_mio[MioOutGpio0Gpio13] = cio_gpio0_gpio_d2p[13];
  assign periph_to_mio[MioOutGpio0Gpio14] = cio_gpio0_gpio_d2p[14];
  assign periph_to_mio[MioOutGpio0Gpio15] = cio_gpio0_gpio_d2p[15];
  assign periph_to_mio[MioOutGpio0Gpio16] = cio_gpio0_gpio_d2p[16];
  assign periph_to_mio[MioOutGpio0Gpio17] = cio_gpio0_gpio_d2p[17];
  assign periph_to_mio[MioOutGpio0Gpio18] = cio_gpio0_gpio_d2p[18];
  assign periph_to_mio[MioOutGpio0Gpio19] = cio_gpio0_gpio_d2p[19];
  assign periph_to_mio[MioOutGpio0Gpio20] = cio_gpio0_gpio_d2p[20];
  assign periph_to_mio[MioOutGpio0Gpio21] = cio_gpio0_gpio_d2p[21];
  assign periph_to_mio[MioOutGpio0Gpio22] = cio_gpio0_gpio_d2p[22];
  assign periph_to_mio[MioOutGpio0Gpio23] = cio_gpio0_gpio_d2p[23];
  assign periph_to_mio[MioOutGpio0Gpio24] = cio_gpio0_gpio_d2p[24];
  assign periph_to_mio[MioOutGpio0Gpio25] = cio_gpio0_gpio_d2p[25];
  assign periph_to_mio[MioOutGpio0Gpio26] = cio_gpio0_gpio_d2p[26];
  assign periph_to_mio[MioOutGpio0Gpio27] = cio_gpio0_gpio_d2p[27];
  assign periph_to_mio[MioOutGpio0Gpio28] = cio_gpio0_gpio_d2p[28];
  assign periph_to_mio[MioOutGpio0Gpio29] = cio_gpio0_gpio_d2p[29];
  assign periph_to_mio[MioOutGpio0Gpio30] = cio_gpio0_gpio_d2p[30];
  assign periph_to_mio[MioOutGpio0Gpio31] = cio_gpio0_gpio_d2p[31];
  assign periph_to_mio[MioOutGpio1Gpio0] = cio_gpio1_gpio_d2p[0];
  assign periph_to_mio[MioOutGpio1Gpio1] = cio_gpio1_gpio_d2p[1];
  assign periph_to_mio[MioOutGpio1Gpio2] = cio_gpio1_gpio_d2p[2];
  assign periph_to_mio[MioOutGpio1Gpio3] = cio_gpio1_gpio_d2p[3];
  assign periph_to_mio[MioOutGpio1Gpio4] = cio_gpio1_gpio_d2p[4];
  assign periph_to_mio[MioOutGpio1Gpio5] = cio_gpio1_gpio_d2p[5];
  assign periph_to_mio[MioOutGpio1Gpio6] = cio_gpio1_gpio_d2p[6];
  assign periph_to_mio[MioOutGpio1Gpio7] = cio_gpio1_gpio_d2p[7];
  assign periph_to_mio[MioOutGpio1Gpio8] = cio_gpio1_gpio_d2p[8];
  assign periph_to_mio[MioOutGpio1Gpio9] = cio_gpio1_gpio_d2p[9];
  assign periph_to_mio[MioOutGpio1Gpio10] = cio_gpio1_gpio_d2p[10];
  assign periph_to_mio[MioOutGpio1Gpio11] = cio_gpio1_gpio_d2p[11];
  assign periph_to_mio[MioOutGpio1Gpio12] = cio_gpio1_gpio_d2p[12];
  assign periph_to_mio[MioOutGpio1Gpio13] = cio_gpio1_gpio_d2p[13];
  assign periph_to_mio[MioOutGpio1Gpio14] = cio_gpio1_gpio_d2p[14];
  assign periph_to_mio[MioOutGpio1Gpio15] = cio_gpio1_gpio_d2p[15];
  assign periph_to_mio[MioOutGpio1Gpio16] = cio_gpio1_gpio_d2p[16];
  assign periph_to_mio[MioOutGpio1Gpio17] = cio_gpio1_gpio_d2p[17];
  assign periph_to_mio[MioOutGpio1Gpio18] = cio_gpio1_gpio_d2p[18];
  assign periph_to_mio[MioOutGpio1Gpio19] = cio_gpio1_gpio_d2p[19];
  assign periph_to_mio[MioOutGpio1Gpio20] = cio_gpio1_gpio_d2p[20];
  assign periph_to_mio[MioOutGpio1Gpio21] = cio_gpio1_gpio_d2p[21];
  assign periph_to_mio[MioOutGpio1Gpio22] = cio_gpio1_gpio_d2p[22];
  assign periph_to_mio[MioOutGpio1Gpio23] = cio_gpio1_gpio_d2p[23];
  assign periph_to_mio[MioOutGpio1Gpio24] = cio_gpio1_gpio_d2p[24];
  assign periph_to_mio[MioOutGpio1Gpio25] = cio_gpio1_gpio_d2p[25];
  assign periph_to_mio[MioOutGpio1Gpio26] = cio_gpio1_gpio_d2p[26];
  assign periph_to_mio[MioOutGpio1Gpio27] = cio_gpio1_gpio_d2p[27];
  assign periph_to_mio[MioOutGpio1Gpio28] = cio_gpio1_gpio_d2p[28];
  assign periph_to_mio[MioOutGpio1Gpio29] = cio_gpio1_gpio_d2p[29];
  assign periph_to_mio[MioOutGpio1Gpio30] = cio_gpio1_gpio_d2p[30];
  assign periph_to_mio[MioOutGpio1Gpio31] = cio_gpio1_gpio_d2p[31];
  assign periph_to_mio[MioOutI2c0Sda] = cio_i2c0_sda_d2p;
  assign periph_to_mio[MioOutI2c0Scl] = cio_i2c0_scl_d2p;
  assign periph_to_mio[MioOutI2c1Sda] = cio_i2c1_sda_d2p;
  assign periph_to_mio[MioOutI2c1Scl] = cio_i2c1_scl_d2p;
  assign periph_to_mio[MioOutI2c2Sda] = cio_i2c2_sda_d2p;
  assign periph_to_mio[MioOutI2c2Scl] = cio_i2c2_scl_d2p;
  assign periph_to_mio[MioOutI3c0Scl] = cio_i3c0_scl_d2p;
  assign periph_to_mio[MioOutI3c0Sda] = cio_i3c0_sda_d2p;
  assign periph_to_mio[MioOutI3c1Scl] = cio_i3c1_scl_d2p;
  assign periph_to_mio[MioOutI3c1Sda] = cio_i3c1_sda_d2p;
  assign periph_to_mio[MioOutSysrstCtrlEcRstL] = 1'b0;
  assign periph_to_mio[MioOutSysrstCtrlFlashWpL] = 1'b0;
  assign periph_to_mio[MioOutSpiHost0Sck] = cio_spi_host0_sck_d2p;
  assign periph_to_mio[MioOutSpiHost0Csb0] = cio_spi_host0_csb_d2p[0];
  assign periph_to_mio[MioOutSpiHost0Csb1] = cio_spi_host0_csb_d2p[1];
  assign periph_to_mio[MioOutSpiHost0Csb2] = cio_spi_host0_csb_d2p[2];
  assign periph_to_mio[MioOutSpiHost1Sck] = cio_spi_host1_sck_d2p;
  assign periph_to_mio[MioOutSpiHost1Csb0] = cio_spi_host1_csb_d2p[0];
  assign periph_to_mio[MioOutSpiHost1Csb1] = cio_spi_host1_csb_d2p[1];
  assign periph_to_mio[MioOutSpiHost1Csb2] = cio_spi_host1_csb_d2p[2];
  assign periph_to_mio[MioOutUart0Tx] = cio_uart0_tx_d2p;
  assign periph_to_mio[MioOutUart1Tx] = cio_uart1_tx_d2p;
  assign periph_to_mio[MioOutUart2Tx] = cio_uart2_tx_d2p;
  assign periph_to_mio[MioOutUart3Tx] = cio_uart3_tx_d2p;
  assign periph_to_mio[MioOutI3c0CtrlSdaPu] = cio_i3c0_ctrl_sda_pu_d2p;
  assign periph_to_mio[MioOutI3c1CtrlSdaPu] = cio_i3c1_ctrl_sda_pu_d2p;
  assign periph_to_mio[MioOutSensorCtrlAstDebugOut0] = 1'b0;
  assign periph_to_mio[MioOutSensorCtrlAstDebugOut1] = 1'b0;
  assign periph_to_mio[MioOutSensorCtrlAstDebugOut2] = 1'b0;
  assign periph_to_mio[MioOutSensorCtrlAstDebugOut3] = 1'b0;
  assign periph_to_mio[MioOutSensorCtrlAstDebugOut4] = 1'b0;
  assign periph_to_mio[MioOutSensorCtrlAstDebugOut5] = 1'b0;
  assign periph_to_mio[MioOutSensorCtrlAstDebugOut6] = 1'b0;
  assign periph_to_mio[MioOutSensorCtrlAstDebugOut7] = 1'b0;
  assign periph_to_mio[MioOutSysrstCtrlBatDisable] = 1'b0;
  assign periph_to_mio[MioOutSysrstCtrlKey0Out] = 1'b0;
  assign periph_to_mio[MioOutSysrstCtrlKey1Out] = 1'b0;
  assign periph_to_mio[MioOutSysrstCtrlKey2Out] = 1'b0;
  assign periph_to_mio[MioOutSysrstCtrlPwrbOut] = 1'b0;
  assign periph_to_mio[MioOutSysrstCtrlZ3Wakeup] = 1'b0;

  // All muxed output enables
  assign periph_to_mio_oe[MioOutSpiHost0Sd0] = cio_spi_host0_sd_en_d2p[0];
  assign periph_to_mio_oe[MioOutSpiHost0Sd1] = cio_spi_host0_sd_en_d2p[1];
  assign periph_to_mio_oe[MioOutSpiHost0Sd2] = cio_spi_host0_sd_en_d2p[2];
  assign periph_to_mio_oe[MioOutSpiHost0Sd3] = cio_spi_host0_sd_en_d2p[3];
  assign periph_to_mio_oe[MioOutSpiHost1Sd0] = cio_spi_host1_sd_en_d2p[0];
  assign periph_to_mio_oe[MioOutSpiHost1Sd1] = cio_spi_host1_sd_en_d2p[1];
  assign periph_to_mio_oe[MioOutSpiHost1Sd2] = cio_spi_host1_sd_en_d2p[2];
  assign periph_to_mio_oe[MioOutSpiHost1Sd3] = cio_spi_host1_sd_en_d2p[3];
  assign periph_to_mio_oe[MioOutSpiDeviceSd0] = cio_spi_device_sd_en_d2p[0];
  assign periph_to_mio_oe[MioOutSpiDeviceSd1] = cio_spi_device_sd_en_d2p[1];
  assign periph_to_mio_oe[MioOutSpiDeviceSd2] = cio_spi_device_sd_en_d2p[2];
  assign periph_to_mio_oe[MioOutSpiDeviceSd3] = cio_spi_device_sd_en_d2p[3];
  assign periph_to_mio_oe[MioOutGpio0Gpio0] = cio_gpio0_gpio_en_d2p[0];
  assign periph_to_mio_oe[MioOutGpio0Gpio1] = cio_gpio0_gpio_en_d2p[1];
  assign periph_to_mio_oe[MioOutGpio0Gpio2] = cio_gpio0_gpio_en_d2p[2];
  assign periph_to_mio_oe[MioOutGpio0Gpio3] = cio_gpio0_gpio_en_d2p[3];
  assign periph_to_mio_oe[MioOutGpio0Gpio4] = cio_gpio0_gpio_en_d2p[4];
  assign periph_to_mio_oe[MioOutGpio0Gpio5] = cio_gpio0_gpio_en_d2p[5];
  assign periph_to_mio_oe[MioOutGpio0Gpio6] = cio_gpio0_gpio_en_d2p[6];
  assign periph_to_mio_oe[MioOutGpio0Gpio7] = cio_gpio0_gpio_en_d2p[7];
  assign periph_to_mio_oe[MioOutGpio0Gpio8] = cio_gpio0_gpio_en_d2p[8];
  assign periph_to_mio_oe[MioOutGpio0Gpio9] = cio_gpio0_gpio_en_d2p[9];
  assign periph_to_mio_oe[MioOutGpio0Gpio10] = cio_gpio0_gpio_en_d2p[10];
  assign periph_to_mio_oe[MioOutGpio0Gpio11] = cio_gpio0_gpio_en_d2p[11];
  assign periph_to_mio_oe[MioOutGpio0Gpio12] = cio_gpio0_gpio_en_d2p[12];
  assign periph_to_mio_oe[MioOutGpio0Gpio13] = cio_gpio0_gpio_en_d2p[13];
  assign periph_to_mio_oe[MioOutGpio0Gpio14] = cio_gpio0_gpio_en_d2p[14];
  assign periph_to_mio_oe[MioOutGpio0Gpio15] = cio_gpio0_gpio_en_d2p[15];
  assign periph_to_mio_oe[MioOutGpio0Gpio16] = cio_gpio0_gpio_en_d2p[16];
  assign periph_to_mio_oe[MioOutGpio0Gpio17] = cio_gpio0_gpio_en_d2p[17];
  assign periph_to_mio_oe[MioOutGpio0Gpio18] = cio_gpio0_gpio_en_d2p[18];
  assign periph_to_mio_oe[MioOutGpio0Gpio19] = cio_gpio0_gpio_en_d2p[19];
  assign periph_to_mio_oe[MioOutGpio0Gpio20] = cio_gpio0_gpio_en_d2p[20];
  assign periph_to_mio_oe[MioOutGpio0Gpio21] = cio_gpio0_gpio_en_d2p[21];
  assign periph_to_mio_oe[MioOutGpio0Gpio22] = cio_gpio0_gpio_en_d2p[22];
  assign periph_to_mio_oe[MioOutGpio0Gpio23] = cio_gpio0_gpio_en_d2p[23];
  assign periph_to_mio_oe[MioOutGpio0Gpio24] = cio_gpio0_gpio_en_d2p[24];
  assign periph_to_mio_oe[MioOutGpio0Gpio25] = cio_gpio0_gpio_en_d2p[25];
  assign periph_to_mio_oe[MioOutGpio0Gpio26] = cio_gpio0_gpio_en_d2p[26];
  assign periph_to_mio_oe[MioOutGpio0Gpio27] = cio_gpio0_gpio_en_d2p[27];
  assign periph_to_mio_oe[MioOutGpio0Gpio28] = cio_gpio0_gpio_en_d2p[28];
  assign periph_to_mio_oe[MioOutGpio0Gpio29] = cio_gpio0_gpio_en_d2p[29];
  assign periph_to_mio_oe[MioOutGpio0Gpio30] = cio_gpio0_gpio_en_d2p[30];
  assign periph_to_mio_oe[MioOutGpio0Gpio31] = cio_gpio0_gpio_en_d2p[31];
  assign periph_to_mio_oe[MioOutGpio1Gpio0] = cio_gpio1_gpio_en_d2p[0];
  assign periph_to_mio_oe[MioOutGpio1Gpio1] = cio_gpio1_gpio_en_d2p[1];
  assign periph_to_mio_oe[MioOutGpio1Gpio2] = cio_gpio1_gpio_en_d2p[2];
  assign periph_to_mio_oe[MioOutGpio1Gpio3] = cio_gpio1_gpio_en_d2p[3];
  assign periph_to_mio_oe[MioOutGpio1Gpio4] = cio_gpio1_gpio_en_d2p[4];
  assign periph_to_mio_oe[MioOutGpio1Gpio5] = cio_gpio1_gpio_en_d2p[5];
  assign periph_to_mio_oe[MioOutGpio1Gpio6] = cio_gpio1_gpio_en_d2p[6];
  assign periph_to_mio_oe[MioOutGpio1Gpio7] = cio_gpio1_gpio_en_d2p[7];
  assign periph_to_mio_oe[MioOutGpio1Gpio8] = cio_gpio1_gpio_en_d2p[8];
  assign periph_to_mio_oe[MioOutGpio1Gpio9] = cio_gpio1_gpio_en_d2p[9];
  assign periph_to_mio_oe[MioOutGpio1Gpio10] = cio_gpio1_gpio_en_d2p[10];
  assign periph_to_mio_oe[MioOutGpio1Gpio11] = cio_gpio1_gpio_en_d2p[11];
  assign periph_to_mio_oe[MioOutGpio1Gpio12] = cio_gpio1_gpio_en_d2p[12];
  assign periph_to_mio_oe[MioOutGpio1Gpio13] = cio_gpio1_gpio_en_d2p[13];
  assign periph_to_mio_oe[MioOutGpio1Gpio14] = cio_gpio1_gpio_en_d2p[14];
  assign periph_to_mio_oe[MioOutGpio1Gpio15] = cio_gpio1_gpio_en_d2p[15];
  assign periph_to_mio_oe[MioOutGpio1Gpio16] = cio_gpio1_gpio_en_d2p[16];
  assign periph_to_mio_oe[MioOutGpio1Gpio17] = cio_gpio1_gpio_en_d2p[17];
  assign periph_to_mio_oe[MioOutGpio1Gpio18] = cio_gpio1_gpio_en_d2p[18];
  assign periph_to_mio_oe[MioOutGpio1Gpio19] = cio_gpio1_gpio_en_d2p[19];
  assign periph_to_mio_oe[MioOutGpio1Gpio20] = cio_gpio1_gpio_en_d2p[20];
  assign periph_to_mio_oe[MioOutGpio1Gpio21] = cio_gpio1_gpio_en_d2p[21];
  assign periph_to_mio_oe[MioOutGpio1Gpio22] = cio_gpio1_gpio_en_d2p[22];
  assign periph_to_mio_oe[MioOutGpio1Gpio23] = cio_gpio1_gpio_en_d2p[23];
  assign periph_to_mio_oe[MioOutGpio1Gpio24] = cio_gpio1_gpio_en_d2p[24];
  assign periph_to_mio_oe[MioOutGpio1Gpio25] = cio_gpio1_gpio_en_d2p[25];
  assign periph_to_mio_oe[MioOutGpio1Gpio26] = cio_gpio1_gpio_en_d2p[26];
  assign periph_to_mio_oe[MioOutGpio1Gpio27] = cio_gpio1_gpio_en_d2p[27];
  assign periph_to_mio_oe[MioOutGpio1Gpio28] = cio_gpio1_gpio_en_d2p[28];
  assign periph_to_mio_oe[MioOutGpio1Gpio29] = cio_gpio1_gpio_en_d2p[29];
  assign periph_to_mio_oe[MioOutGpio1Gpio30] = cio_gpio1_gpio_en_d2p[30];
  assign periph_to_mio_oe[MioOutGpio1Gpio31] = cio_gpio1_gpio_en_d2p[31];
  assign periph_to_mio_oe[MioOutI2c0Sda] = cio_i2c0_sda_en_d2p;
  assign periph_to_mio_oe[MioOutI2c0Scl] = cio_i2c0_scl_en_d2p;
  assign periph_to_mio_oe[MioOutI2c1Sda] = cio_i2c1_sda_en_d2p;
  assign periph_to_mio_oe[MioOutI2c1Scl] = cio_i2c1_scl_en_d2p;
  assign periph_to_mio_oe[MioOutI2c2Sda] = cio_i2c2_sda_en_d2p;
  assign periph_to_mio_oe[MioOutI2c2Scl] = cio_i2c2_scl_en_d2p;
  assign periph_to_mio_oe[MioOutI3c0Scl] = cio_i3c0_scl_en_d2p;
  assign periph_to_mio_oe[MioOutI3c0Sda] = cio_i3c0_sda_en_d2p;
  assign periph_to_mio_oe[MioOutI3c1Scl] = cio_i3c1_scl_en_d2p;
  assign periph_to_mio_oe[MioOutI3c1Sda] = cio_i3c1_sda_en_d2p;
  assign periph_to_mio_oe[MioOutSysrstCtrlEcRstL] = 1'b0;
  assign periph_to_mio_oe[MioOutSysrstCtrlFlashWpL] = 1'b0;
  assign periph_to_mio_oe[MioOutSpiHost0Sck] = cio_spi_host0_sck_en_d2p;
  assign periph_to_mio_oe[MioOutSpiHost0Csb0] = cio_spi_host0_csb_en_d2p[0];
  assign periph_to_mio_oe[MioOutSpiHost0Csb1] = cio_spi_host0_csb_en_d2p[1];
  assign periph_to_mio_oe[MioOutSpiHost0Csb2] = cio_spi_host0_csb_en_d2p[2];
  assign periph_to_mio_oe[MioOutSpiHost1Sck] = cio_spi_host1_sck_en_d2p;
  assign periph_to_mio_oe[MioOutSpiHost1Csb0] = cio_spi_host1_csb_en_d2p[0];
  assign periph_to_mio_oe[MioOutSpiHost1Csb1] = cio_spi_host1_csb_en_d2p[1];
  assign periph_to_mio_oe[MioOutSpiHost1Csb2] = cio_spi_host1_csb_en_d2p[2];
  assign periph_to_mio_oe[MioOutUart0Tx] = cio_uart0_tx_en_d2p;
  assign periph_to_mio_oe[MioOutUart1Tx] = cio_uart1_tx_en_d2p;
  assign periph_to_mio_oe[MioOutUart2Tx] = cio_uart2_tx_en_d2p;
  assign periph_to_mio_oe[MioOutUart3Tx] = cio_uart3_tx_en_d2p;
  assign periph_to_mio_oe[MioOutI3c0CtrlSdaPu] = cio_i3c0_ctrl_sda_pu_en_d2p;
  assign periph_to_mio_oe[MioOutI3c1CtrlSdaPu] = cio_i3c1_ctrl_sda_pu_en_d2p;
  assign periph_to_mio_oe[MioOutSensorCtrlAstDebugOut0] = 1'b0;
  assign periph_to_mio_oe[MioOutSensorCtrlAstDebugOut1] = 1'b0;
  assign periph_to_mio_oe[MioOutSensorCtrlAstDebugOut2] = 1'b0;
  assign periph_to_mio_oe[MioOutSensorCtrlAstDebugOut3] = 1'b0;
  assign periph_to_mio_oe[MioOutSensorCtrlAstDebugOut4] = 1'b0;
  assign periph_to_mio_oe[MioOutSensorCtrlAstDebugOut5] = 1'b0;
  assign periph_to_mio_oe[MioOutSensorCtrlAstDebugOut6] = 1'b0;
  assign periph_to_mio_oe[MioOutSensorCtrlAstDebugOut7] = 1'b0;
  assign periph_to_mio_oe[MioOutSysrstCtrlBatDisable] = 1'b0;
  assign periph_to_mio_oe[MioOutSysrstCtrlKey0Out] = 1'b0;
  assign periph_to_mio_oe[MioOutSysrstCtrlKey1Out] = 1'b0;
  assign periph_to_mio_oe[MioOutSysrstCtrlKey2Out] = 1'b0;
  assign periph_to_mio_oe[MioOutSysrstCtrlPwrbOut] = 1'b0;
  assign periph_to_mio_oe[MioOutSysrstCtrlZ3Wakeup] = 1'b0;

  // All dedicated inputs
  logic [pinmux_reg_pkg::NDioPads-1:0] unused_dio_to_periph;
  assign unused_dio_to_periph = dio_to_periph;
  assign cio_usbdev_usb_dp_p2d = dio_to_periph[DioUsbdevUsbDp];
  assign cio_usbdev_usb_dn_p2d = dio_to_periph[DioUsbdevUsbDn];

  // All dedicated outputs
  assign periph_to_dio[DioUsbdevUsbDp] = cio_usbdev_usb_dp_d2p;
  assign periph_to_dio[DioUsbdevUsbDn] = cio_usbdev_usb_dn_d2p;

  // All dedicated output enables
  assign periph_to_dio_oe[DioUsbdevUsbDp] = cio_usbdev_usb_dp_en_d2p;
  assign periph_to_dio_oe[DioUsbdevUsbDn] = cio_usbdev_usb_dn_en_d2p;

  // Tie-off unused clock gate signal
  logic unused_cg_en_ast_ext;
  assign unused_cg_en_ast_ext = ^cg_en_ast_ext_i;

  // Connect local memory configurations
  assign otbn_ram_cfg_imem_req                    = ast_mem_cfg_req.otbn_imem;
  assign ast_mem_cfg_rsp.otbn_imem                = otbn_ram_cfg_imem_rsp;
  assign otbn_ram_cfg_dmem_req                    = ast_mem_cfg_req.otbn_dmem;
  assign ast_mem_cfg_rsp.otbn_dmem                = otbn_ram_cfg_dmem_rsp;
  assign i2c0_ram_cfg_req                         = ast_mem_cfg_req.i2c0;
  assign ast_mem_cfg_rsp.i2c0                     = i2c0_ram_cfg_rsp;
  assign i2c1_ram_cfg_req                         = ast_mem_cfg_req.i2c1;
  assign ast_mem_cfg_rsp.i2c1                     = i2c1_ram_cfg_rsp;
  assign i2c2_ram_cfg_req                         = ast_mem_cfg_req.i2c2;
  assign ast_mem_cfg_rsp.i2c2                     = i2c2_ram_cfg_rsp;
  assign i3c0_ram_cfg_req                         = ast_mem_cfg_req.i3c0_ram;
  assign ast_mem_cfg_rsp.i3c0_ram                 = i3c0_ram_cfg_rsp;
  assign i3c0_dat_cfg_req                         = ast_mem_cfg_req.i3c0_dat;
  assign ast_mem_cfg_rsp.i3c0_dat                 = i3c0_dat_cfg_rsp;
  assign i3c0_dct_cfg_req                         = ast_mem_cfg_req.i3c0_dct;
  assign ast_mem_cfg_rsp.i3c0_dct                 = i3c0_dct_cfg_rsp;
  assign i3c1_ram_cfg_req                         = ast_mem_cfg_req.i3c1_ram;
  assign ast_mem_cfg_rsp.i3c1_ram                 = i3c1_ram_cfg_rsp;
  assign i3c1_dat_cfg_req                         = ast_mem_cfg_req.i3c1_dat;
  assign ast_mem_cfg_rsp.i3c1_dat                 = i3c1_dat_cfg_rsp;
  assign i3c1_dct_cfg_req                         = ast_mem_cfg_req.i3c1_dct;
  assign ast_mem_cfg_rsp.i3c1_dct                 = i3c1_dct_cfg_rsp;
  assign usbdev_ram_cfg_req                       = ast_mem_cfg_req.usbdev_ram;
  assign ast_mem_cfg_rsp.usbdev_ram               = usbdev_ram_cfg_rsp;
  assign rv_core_ibex_ram_cfg_icache_tag_req      = ast_mem_cfg_req.rv_core_ibex_icache_tag;
  assign ast_mem_cfg_rsp.rv_core_ibex_icache_tag  = rv_core_ibex_ram_cfg_icache_tag_rsp;
  assign rv_core_ibex_ram_cfg_icache_data_req     = ast_mem_cfg_req.rv_core_ibex_icache_data;
  assign ast_mem_cfg_rsp.rv_core_ibex_icache_data = rv_core_ibex_ram_cfg_icache_data_rsp;
  assign sram_ctrl_main_ram_cfg_req               = ast_mem_cfg_req.sram_ctrl_main;
  assign ast_mem_cfg_rsp.sram_ctrl_main           = sram_ctrl_main_ram_cfg_rsp;
  assign sram_ctrl_sec_ram_cfg_req                = ast_mem_cfg_req.sram_ctrl_sec;
  assign ast_mem_cfg_rsp.sram_ctrl_sec            = sram_ctrl_sec_ram_cfg_rsp;
  assign sram_ctrl_meta_ram_cfg_req               = ast_mem_cfg_req.sram_ctrl_meta;
  assign ast_mem_cfg_rsp.sram_ctrl_meta           = sram_ctrl_meta_ram_cfg_rsp;
  assign spi_device_ram_cfg_sys2spi_req           = ast_mem_cfg_req.spi_device_sys2spi;
  assign ast_mem_cfg_rsp.spi_device_sys2spi       = spi_device_ram_cfg_sys2spi_rsp;
  assign spi_device_ram_cfg_spi2sys_req           = ast_mem_cfg_req.spi_device_spi2sys;
  assign ast_mem_cfg_rsp.spi_device_spi2sys       = spi_device_ram_cfg_spi2sys_rsp;
  assign rom_ctrl_rom_cfg_req                     = ast_mem_cfg_req.rom_ctrl_rom;
  assign ast_mem_cfg_rsp.rom_ctrl_rom             = rom_ctrl_rom_cfg_rsp;

  // Make sure that scanmode_i is never X, including during reset. The check uses the raw main clock
  // of this domain.
  `ASSERT_KNOWN(scanmodeKnown, scanmode_i, ast_clk_src_sys, 0)
  // Connect the sense inputs of the AST to the clocks and resets of the primary partitions of the
  // clkmgr and the rstmgr.
  assign ast_sns_clks = clkmgr_clocks;
  assign ast_sns_rsts = rstmgr_resets;

  // Expose the raw system clock of the AST as scan clock to the padring
  assign padring_scan_clk_o = ast_clk_src_sys;

endmodule
