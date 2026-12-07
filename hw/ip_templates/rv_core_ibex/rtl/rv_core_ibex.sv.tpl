// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

`include "prim_assert.sv"

/**
 * Ibex RISC-V core
 *
 * 32 bit RISC-V core supporting the RV32I + optionally EMC instruction sets.
 * Instruction and data bus are 32 bit wide TileLink-UL (TL-UL).
 */
module ${module_instance_name}
  import ibex_pkg::*;
  import rv_core_ibex_pkg::*;
  import ${module_instance_name}_reg_pkg::*;
#(
  parameter logic [NumAlerts-1:0]           AlertAsyncOn                = {NumAlerts{1'b1}},
  // Number of cycles a differential skew is tolerated on the alert and escalation signal
  parameter int unsigned                    AlertSkewCycles             = 1,
  parameter bit                             PMPEnable                   = 1'b1,
  parameter int unsigned                    PMPGranularity              = 0,
  parameter int unsigned                    PMPNumRegions               = 16,
  parameter int unsigned                    MHPMCounterNum              = 10,
  parameter int unsigned                    MHPMCounterWidth            = 32,
  parameter pmp_cfg_t                       PMPRstCfg[PMP_MAX_REGIONS]  = PmpCfgRst,
  parameter logic [PMP_ADDR_MSB:0]          PMPRstAddr[PMP_MAX_REGIONS] = PmpAddrRst,
  parameter pmp_mseccfg_t                   PMPRstMsecCfg               = PmpMseccfgRst,
  parameter bit                             RV32E                       = 0,
  parameter rv32m_e                         RV32M                       = RV32MSingleCycle,
  parameter rv32b_e                         RV32B                       = RV32BFull,
  parameter rv32zc_e                        RV32ZC                      = RV32ZcaZcbZcmp,
  parameter regfile_e                       RegFile                     = RegFileFF,
  parameter bit                             BranchTargetALU             = 1'b1,
  parameter bit                             WritebackStage              = 1'b1,
  parameter bit                             ICache                      = 1'b1,
  parameter bit                             ICacheECC                   = 1'b1,
  parameter bit                             ICacheScramble              = 1'b1,
  parameter int unsigned                    ICacheNWays                 = 2,
  parameter bit                             BranchPredictor             = 1'b0,
  parameter bit                             DbgTriggerEn                = 1'b1,
  parameter int unsigned                    DbgHwBreakNum               = 4,
  parameter bit                             SecureIbex                  = 1'b1,
  parameter int unsigned                    LockstepOffset              = 1,
  parameter lfsr_seed_t                     RndCnstLfsrSeed             = RndCnstLfsrSeedDefault,
  parameter lfsr_perm_t                     RndCnstLfsrPerm             = RndCnstLfsrPermDefault,
  parameter int unsigned                    DmBaseAddr                  = 32'h1A110000,
  parameter int unsigned                    DmAddrMask                  = 32'h00000FFF,
  parameter int unsigned                    DmHaltAddr                  = 32'h1A110800,
  parameter int unsigned                    DmExceptionAddr             = 32'h1A110808,
  parameter bit                             PipeLine                    = 1'b0,
  parameter bit                             InstructionPipeline         = 1'b0,
  parameter logic [SCRAMBLE_KEY_W-1:0]      RndCnstIbexKey              = RndCnstIbexKeyDefault,
  parameter logic [SCRAMBLE_NONCE_W-1:0]    RndCnstIbexNonce            = RndCnstIbexNonceDefault,
  parameter int unsigned                    NEscalationSeverities       = 4,
  parameter int unsigned                    WidthPingCounter            = 16,
% if racl_support:
  parameter bit                             EnableRacl                  = 1'b0,
  parameter bit                             RaclErrorRsp                = EnableRacl,
  parameter top_racl_pkg::racl_policy_sel_t
    RaclPolicySelVecCfg[${module_instance_name}_reg_pkg::NumRegsCfg]    =
      '{${module_instance_name}_reg_pkg::NumRegsCfg{0}},
% endif
  parameter logic [tlul_pkg::RsvdWidth-1:0] TlulHostUserRsvdBits        = 0,
  parameter logic [31:0]                    CsrMvendorId                = 32'b0,
  parameter logic [31:0]                    CsrMimpId                   = 32'b0${"," if cheriot_available else ""}
% if cheriot_available:
  parameter int unsigned                    CheriotRevBitmapAddrWidth   = 32'd11,
  parameter int unsigned                    CheriotRevBitmapBaseAddr    = 32'h0,
  parameter int unsigned                    CheriotTrvkHeapBaseAddr     = 32'h0
% endif
) (
  // Clock and Reset
  input  logic        clk_i,
  input  logic        rst_ni,
  // Clock domain for edn
  input  logic        clk_edn_i,
  input  logic        rst_edn_ni,
  // Clock domain for escalation receiver
  input  logic        clk_esc_i,
  input  logic        rst_esc_ni,
  // Reset feedback to rstmgr
  output logic        rst_cpu_n_o,

  input  prim_ram_1p_pkg::ram_1p_cfg_req_t [ICacheNWays-1:0] ram_cfg_icache_tag_i,
  output prim_ram_1p_pkg::ram_1p_cfg_rsp_t [ICacheNWays-1:0] ram_cfg_icache_tag_o,
  input  prim_ram_1p_pkg::ram_1p_cfg_req_t [ICacheNWays-1:0] ram_cfg_icache_data_i,
  output prim_ram_1p_pkg::ram_1p_cfg_rsp_t [ICacheNWays-1:0] ram_cfg_icache_data_o,

  input  logic [31:0] hart_id_i,
  input  logic [31:0] boot_addr_i,

% if cheriot_available:
  // CHERIoT mode enables: the core's (for the debug module) and the memory subsystem's main and
  // shadow enables, plus the compare enable of the subsystem's enable comparison.
  output prim_mubi_pkg::mubi4_t cheriot_ena_o,
  output prim_mubi_pkg::mubi4_t cheriot_ena_memsys_o,
  output prim_mubi_pkg::mubi4_t cheriot_ena_memsys_shadow_o,
  output prim_mubi_pkg::mubi4_t cheriot_ena_cmp_o,

% endif
  // Instruction memory interface
  output tlul_pkg::tl_h2d_t     corei_tl_h_o,
  input  tlul_pkg::tl_d2h_t     corei_tl_h_i,

  // Data memory interface
  output tlul_pkg::tl_h2d_t     cored_tl_h_o,
  input  tlul_pkg::tl_d2h_t     cored_tl_h_i,

% if cheriot_available:
  // CHERIoT capability tags
  output prim_mubi_pkg::mubi4_t cored_tag_h2d_o,
  input  prim_mubi_pkg::mubi4_t cored_tag_d2h_i,

  // CHERIoT TRVK revocation bitmap (revbm) memory interface
  output tlul_pkg::tl_h2d_t     corerevbm_tl_o,
  input  tlul_pkg::tl_d2h_t     corerevbm_tl_i,

% endif
  // Interrupt inputs
  input  logic        irq_software_i,
  input  logic        irq_timer_i,
  input  logic        irq_external_i,

  // Escalation input for NMI
  input  prim_esc_pkg::esc_tx_t esc_tx_i,
  output prim_esc_pkg::esc_rx_t esc_rx_o,

  // watchdog NMI input
  input logic nmi_wdog_i,

  // Debug Interface
  input  logic        debug_req_i,

  // Crash dump information
  output cpu_crash_dump_t crash_dump_o,

  // CPU Control Signals
  input lc_ctrl_pkg::lc_tx_t lc_cpu_en_i,
  input lc_ctrl_pkg::lc_tx_t pwrmgr_cpu_en_i,
  output cpu_pwrmgr_t pwrmgr_o,

  // dft bypass
  input scan_rst_ni,
  input prim_mubi_pkg::mubi4_t scanmode_i,

  // peripheral interface access
  input  tlul_pkg::tl_h2d_t cfg_tl_d_i,
  output tlul_pkg::tl_d2h_t cfg_tl_d_o,

  // connection to edn
  output edn_pkg::edn_req_t edn_o,
  input edn_pkg::edn_rsp_t edn_i,

  // connection to otp scramble interface
  input clk_otp_i,
  input rst_otp_ni,
  output otp_ctrl_pkg::sram_otp_key_req_t icache_otp_key_o,
  input  otp_ctrl_pkg::sram_otp_key_rsp_t icache_otp_key_i,

% if racl_support:
  // RACL interface
  input  top_racl_pkg::racl_policy_vec_t racl_policies_i,
  output top_racl_pkg::racl_error_log_t  racl_error_o,

% endif
  // interrupts and alerts
  input  prim_alert_pkg::alert_rx_t [NumAlerts-1:0] alert_rx_i,
  output prim_alert_pkg::alert_tx_t [NumAlerts-1:0] alert_tx_o

);

  import top_pkg::*;
  import tlul_pkg::*;

  // Register module
  ${module_instance_name}_cfg_reg2hw_t reg2hw;
  ${module_instance_name}_cfg_hw2reg_t hw2reg;

  // if pipeline=1, do not allow pass through and always break the path
  // if pipeline is 0, passthrough the fifo completely
  localparam bit FifoPass = PipeLine ? 1'b0 : 1'b1;
  localparam int unsigned FifoDepth = PipeLine ? 2 : 0;
  // ICache creates more outstanding transactions
  localparam int NumOutstandingReqs = ICache ? 8 : 2;

  // Main core instruction interface (internal)
  logic        main_core_instr_req, main_core_instr_req_q;
  logic        main_core_instr_gnt, main_core_instr_gnt_ibex;
  logic        main_core_instr_rvalid;
  logic [31:0] main_core_instr_addr, main_core_instr_addr_q;
  logic [31:0] main_core_instr_rdata;
  logic [6:0]  main_core_instr_rdata_intg;
  logic        main_core_instr_err;

  // Shadow core instruction interface (internal)
  logic        shadow_core_instr_req;
  logic [31:0] shadow_core_instr_addr;

  // Main core data interface (internal)
  logic        main_core_data_req;
  logic        main_core_data_gnt;
  logic        main_core_data_rvalid;
  logic        main_core_data_we;
  logic [3:0]  main_core_data_be;
  logic [31:0] main_core_data_addr;
  logic [31:0] main_core_data_wdata;
  logic [6:0]  main_core_data_wdata_intg;
  logic [31:0] main_core_data_rdata;
  logic [6:0]  main_core_data_rdata_intg;
  logic        main_core_data_err;

  // Shadow core data interface (internal)
  logic        shadow_core_data_req;
  logic        shadow_core_data_we;
  logic [3:0]  shadow_core_data_be;
  logic [31:0] shadow_core_data_addr;
  logic [31:0] shadow_core_data_wdata;
  logic [6:0]  shadow_core_data_wdata_intg;

% if cheriot_available:
  // Main core CHERIoT TRVK revocation bitmap (revbm) interface (internal)
  logic        main_core_revbm_req;
  logic        main_core_revbm_gnt;
  logic [31:0] main_core_revbm_addr;
  logic        main_core_revbm_rvalid;
  logic [31:0] main_core_revbm_rdata;
  logic [6:0]  main_core_revbm_rdata_intg;
  logic        main_core_revbm_err;

  // Shadow core CHERIoT TRVK revocation bitmap (revbm) interface (internal)
  logic        shadow_core_revbm_req;
  logic [31:0] shadow_core_revbm_addr;

% endif
  // Lockstep interface
  ibex_pkg::ibex_mubi_t core_lockstep_cmp_en;

  // Pipeline interfaces
  tl_h2d_t tl_i_ibex2fifo;
  tl_d2h_t tl_i_fifo2ibex;
  tl_h2d_t tl_d_ibex2fifo_main_core;
  tl_d2h_t tl_d_fifo2ibex;
% if cheriot_available:
  tl_h2d_t tl_revbm_ibex2fifo;
  tl_d2h_t tl_revbm_fifo2ibex;

  // Capability tags: ibex_mubi_t towards Ibex, MuBi4 towards the CHERIoT memory subsystem. The
  // FIFO spare ports are plain vectors.
  ibex_pkg::ibex_mubi_t                 main_core_data_tag_h2d;
  ibex_pkg::ibex_mubi_t                 main_core_data_tag_d2h;
  logic [prim_mubi_pkg::MuBi4Width-1:0] tag_d_fifo2out;
  logic [prim_mubi_pkg::MuBi4Width-1:0] tag_d_fifo2ibex;
% endif

  // TLUL LC Gate interfaces
  tl_h2d_t tl_d_fifo2gate;
  tl_d2h_t tl_d_gate2fifo;

  logic tlul_lc_gate_core_d_error;

`ifdef RVFI
  logic                   rvfi_valid;
  logic [63:0]            rvfi_order;
  logic [31:0]            rvfi_insn;
  logic                   rvfi_trap;
  logic                   rvfi_halt;
  logic                   rvfi_intr;
  logic [ 1:0]            rvfi_mode;
  logic [ 1:0]            rvfi_ixl;
  logic [ 4:0]            rvfi_rs1_addr;
  logic [ 4:0]            rvfi_rs2_addr;
  logic [ 4:0]            rvfi_rs3_addr;
  logic [31:0]            rvfi_rs1_rdata;
  logic [31:0]            rvfi_rs2_rdata;
  logic [31:0]            rvfi_rs3_rdata;
  logic [ 4:0]            rvfi_rd_addr;
  logic [31:0]            rvfi_rd_wdata;
  logic [31:0]            rvfi_pc_rdata;
  logic [31:0]            rvfi_pc_wdata;
  logic [31:0]            rvfi_mem_addr;
  logic [ 3:0]            rvfi_mem_rmask;
  logic [ 3:0]            rvfi_mem_wmask;
  logic [31:0]            rvfi_mem_rdata;
  logic [31:0]            rvfi_mem_wdata;
  logic                   rvfi_ext_expanded_insn_valid;
  logic [15:0]            rvfi_ext_expanded_insn;
  ibex_cheriot_pkg::cap_t rvfi_rs1_rcap;
  ibex_cheriot_pkg::cap_t rvfi_rs2_rcap;
  ibex_cheriot_pkg::cap_t rvfi_rd_wcap;
  logic                   rvfi_mem_is_cap;
  ibex_cheriot_pkg::cap_t rvfi_mem_rcap;
  ibex_cheriot_pkg::cap_t rvfi_mem_wcap;
`endif

  import tlul_pkg::tl_h2d_t;
  import tlul_pkg::tl_d2h_t;
  localparam int TlH2DWidth = $bits(tl_h2d_t);
  localparam int TlD2HWidth = $bits(tl_d2h_t);

  // core sleeping
  logic core_sleep;

% if cheriot_available:
  // CHERIoT signals
  logic                         cheriot_switch_unlocked;
  logic                         cheriot_switch_error;
  prim_mubi_pkg::mubi4_t        cheriot_ena_core, cheriot_ena_core_shadow;
  prim_mubi_pkg::mubi4_t        cheriot_ena_memsys, cheriot_ena_memsys_shadow;
  prim_mubi_pkg::mubi4_t        cheriot_ena_compare;
  prim_mubi_pkg::mubi4_t        cheriot_ena_core_shadow_buf;
  ibex_pkg::ibex_mubi_t         cheriot_enable_ibex, cheriot_enable_shadow_ibex;
  ibex_pkg::ibex_mubi_t         cheriot_enable_cmp_ibex;

  // Destinations of the buffered copies of the core enable and of the compare enable
  typedef enum logic [1:0] {
    CoreEnaIbexIdx,
    CoreEnaRvDmIdx,
    CoreEnaLast
  } cheriot_ena_core_pos_e;

  typedef enum logic [1:0] {
    CmpEnaIbexIdx,
    CmpEnaMemsysIdx,
    CmpEnaLast
  } cheriot_ena_cmp_pos_e;

  prim_mubi_pkg::mubi4_t [CoreEnaLast-1:0] cheriot_ena_core_buf;
  prim_mubi_pkg::mubi4_t [CmpEnaLast-1:0]  cheriot_ena_cmp_buf;

% endif
  // The following intermediate signals are created to aid in simulations.
  //
  // If a parent port is connected directly to a port of sub-modules, the implicit wire connection
  // can have only one procedural driver (assign, force etc). What that means is, it prevents us
  // from forcing the sub-module port without impacting the same port on other sub-modules. The
  // reason for this is, regardless of which hierarchy the port signal is forced, it is a singular
  // wire-connected entity - the effect of the force ends up getting reflected on the same port of
  // sub-modules, as well as the parent port. To achieve the behavior of a force on a sub-module
  // port not impacting (i.e. back-propagating to) the same port on parent / peer sub-modules, we
  // need to add an extra `logic` type variables between the port-port connections.
  logic ibex_top_clk_i;
  logic addr_trans_rst_ni;
  assign ibex_top_clk_i = clk_i;
  assign addr_trans_rst_ni = rst_ni;

  // errors and core alert events
  logic ibus_intg_err, dbus_intg_err;
% if cheriot_available:
  logic revbmbus_intg_err;
  logic dbus_tag_intg_err;
% endif
  logic alert_minor, alert_major_internal, alert_major_bus;
  logic double_fault;
  logic fatal_intg_err, fatal_core_err, recov_core_err;
  logic alert_rv_d_tlul_comparison;
  logic alert_rv_i_tlul_comparison;
% if cheriot_available:
  logic alert_rv_revbm_tlul_comparison;
% endif

  // alert events to peripheral module
  logic fatal_intg_event;
  logic fatal_core_event;
  logic recov_core_event;
  // SEC_CM: BUS.INTEGRITY
% if cheriot_available:
  // An invalid encoding of the capability tag on either side of the data FIFO counts as an
  // integrity error, too (CORED_TAG.INTERSIG.MUBI).
  assign fatal_intg_event = ibus_intg_err | dbus_intg_err | dbus_tag_intg_err | revbmbus_intg_err |
                            alert_major_bus;
% else:
  assign fatal_intg_event = ibus_intg_err | dbus_intg_err | alert_major_bus;
% endif
  assign fatal_core_event = alert_major_internal        |
                            double_fault                |
                            tlul_lc_gate_core_d_error   |
                            alert_rv_d_tlul_comparison  |
% if cheriot_available:
                            alert_rv_i_tlul_comparison  |
                            alert_rv_revbm_tlul_comparison;
% else:
                            alert_rv_i_tlul_comparison;
% endif
  assign recov_core_event = alert_minor;

  // configurations for address translation
  region_cfg_t [NumRegions-1:0] ibus_region_cfg;
  region_cfg_t [NumRegions-1:0] dbus_region_cfg;

  // Reset feedback to clkmgr
  assign rst_cpu_n_o = rst_ni;

  // Escalation receiver that converts differential
  // protocol into single ended signal.
  logic esc_irq_nm;
  prim_esc_receiver #(
    .N_ESC_SEV   (NEscalationSeverities),
    .PING_CNT_DW (WidthPingCounter),
    .SkewCycles  (AlertSkewCycles)
  ) u_prim_esc_receiver (
    .clk_i     ( clk_esc_i  ),
    .rst_ni    ( rst_esc_ni ),
    .esc_req_o ( esc_irq_nm ),
    .esc_rx_o,
    .esc_tx_i
  );

  // Synchronize to fast Ibex clock domain.
  logic alert_irq_nm;
  prim_flop_2sync #(
    .Width(1)
  ) u_alert_nmi_sync (
    .clk_i,
    .rst_ni,
    .d_i(esc_irq_nm),
    .q_o(alert_irq_nm)
  );

  logic wdog_irq_nm;
  prim_flop_2sync #(
    .Width(1)
  ) u_wdog_nmi_sync (
    .clk_i,
    .rst_ni,
    .d_i(nmi_wdog_i),
    .q_o(wdog_irq_nm)
  );

  assign hw2reg.nmi_state.alert.d  = 1'b1;
  assign hw2reg.nmi_state.alert.de = alert_irq_nm;
  assign hw2reg.nmi_state.wdog.d   = 1'b1;
  assign hw2reg.nmi_state.wdog.de  = wdog_irq_nm;

  logic irq_nm;
  assign irq_nm = |(reg2hw.nmi_state & reg2hw.nmi_enable);

  lc_ctrl_pkg::lc_tx_t [1:0] lc_cpu_en;
  prim_lc_sync #(
    .NumCopies(2)
  ) u_lc_sync (
    .clk_i,
    .rst_ni,
    .lc_en_i(lc_cpu_en_i),
    .lc_en_o(lc_cpu_en)
  );

  lc_ctrl_pkg::lc_tx_t [0:0] pwrmgr_cpu_en;
  prim_lc_sync u_pwrmgr_sync (
    .clk_i,
    .rst_ni,
    .lc_en_i(pwrmgr_cpu_en_i),
    .lc_en_o(pwrmgr_cpu_en)
  );

  // timer interrupts do not come from
  // rv_plic and may not be synchronous to the ibex core
  logic irq_timer_sync;
  prim_flop_2sync #(
    .Width(1)
  ) u_intr_timer_sync (
    .clk_i,
    .rst_ni,
    .d_i(irq_timer_i),
    .q_o(irq_timer_sync)
  );


  logic irq_software;
  logic irq_timer;
  logic irq_external;

  prim_sec_anchor_buf #(
    .Width(3)
  ) u_prim_buf_irq (
    .in_i({irq_software_i,
           irq_timer_sync,
           irq_external_i}),
    .out_o({irq_software,
            irq_timer,
            irq_external})
  );


  logic key_req, key_ack;
  logic [ibex_pkg::SCRAMBLE_KEY_W-1:0] key;
  logic [ibex_pkg::SCRAMBLE_NONCE_W-1:0] nonce;
  logic unused_seed_valid;
  localparam int PayLoadW = ibex_pkg::SCRAMBLE_KEY_W + ibex_pkg::SCRAMBLE_NONCE_W + 1;
  prim_sync_reqack_data #(
    .Width(PayLoadW),
    .DataSrc2Dst(1'b0)
  ) u_prim_sync_reqack_data (
    .clk_src_i  ( clk_i                         ),
    .rst_src_ni ( rst_ni                        ),
    .clk_dst_i  ( clk_otp_i                     ),
    .rst_dst_ni ( rst_otp_ni                    ),
    .req_chk_i  ( 1'b1                          ),
    .src_req_i  ( key_req                       ),
    .src_ack_o  ( key_ack                       ),
    .dst_req_o  ( icache_otp_key_o.req          ),
    .dst_ack_i  ( icache_otp_key_i.ack          ),
    .data_i     ( {icache_otp_key_i.key,
                   icache_otp_key_i.nonce[ibex_pkg::SCRAMBLE_NONCE_W-1:0],
                   icache_otp_key_i.seed_valid} ),
    .data_o     ( {key,
                   nonce,
                   unused_seed_valid}           )
  );

  logic unused_nonce;
  assign unused_nonce = |icache_otp_key_i.nonce;

  // Local fetch enable control.
  // Whenever a fatal core error is seen disable local fetch enable.
  lc_ctrl_pkg::lc_tx_t local_fetch_enable_d, local_fetch_enable_q;

  assign local_fetch_enable_d = fatal_core_err ? lc_ctrl_pkg::Off : local_fetch_enable_q;

  prim_lc_sender #(
    .AsyncOn(1), // this instantiates a register
    .ResetValueIsOn(1)
  ) u_prim_lc_sender (
    .clk_i,
    .rst_ni,
    .lc_en_i(local_fetch_enable_d),
    .lc_en_o(local_fetch_enable_q)
  );

  // Multibit AND computation for fetch enable. Fetch is only enabled when local fetch enable,
  // lifecycle CPU enable and power manager CPU enable are all enabled.
  lc_ctrl_pkg::lc_tx_t fetch_enable;
  assign fetch_enable = lc_ctrl_pkg::lc_tx_and_hi(local_fetch_enable_q,
                                                  lc_ctrl_pkg::lc_tx_and_hi(lc_cpu_en[0],
                                                                            pwrmgr_cpu_en[0]));

  prim_mubi_pkg::mubi4_t mcounteren_writable_mubi4;
  ibex_pkg::ibex_mubi_t mcounteren_writable_ibex;
  assign mcounteren_writable_mubi4 = prim_mubi_pkg::mubi4_t'(reg2hw.mcounteren_writable.q);
  // Convert the mubi4 to ibex_mubi. They are both four bit, but with different encodings.
  // SEC_CM: MCOUNTEREN_WRITABLE.CTRL.MUBI
  assign mcounteren_writable_ibex = mcounteren_writable_mubi4 == prim_mubi_pkg::MuBi4True ?
                                    ibex_pkg::IbexMuBiOn : ibex_pkg::IbexMuBiOff;
% if cheriot_available:
  // Convert the mubi4 CHERIoT enables to ibex_mubi. Invalid mubi inputs must not accidentally map
  // to a valid ibex_mubi value and switch modes, so they map to an invalid ibex_mubi value that the
  // core can detect and escalate (and that turns the compare in Ibex on).
  // SEC_CM: CHERIOT_ENABLE.CTRL.MUBI
  function automatic ibex_pkg::ibex_mubi_t mubi4_to_ibex_mubi(prim_mubi_pkg::mubi4_t mubi);
    unique case (mubi)
      prim_mubi_pkg::MuBi4True:  return ibex_pkg::IbexMuBiOn;
      prim_mubi_pkg::MuBi4False: return ibex_pkg::IbexMuBiOff;
      default:                   return ibex_pkg::ibex_mubi_t'('0);
    endcase
  endfunction

  assign cheriot_enable_ibex        = mubi4_to_ibex_mubi(cheriot_ena_core_buf[CoreEnaIbexIdx]);
  assign cheriot_enable_shadow_ibex = mubi4_to_ibex_mubi(cheriot_ena_core_shadow_buf);
  assign cheriot_enable_cmp_ibex    = mubi4_to_ibex_mubi(cheriot_ena_cmp_buf[CmpEnaIbexIdx]);
% endif

  ibex_pkg::crash_dump_t crash_dump;
  ibex_top #(
% if cheriot_available:
    .BaseIsa                     ( ibex_pkg::BaseIsaRV32IorCHERIoT ),
% else:
    .BaseIsa                     ( ibex_pkg::BaseIsaRV32I   ),
% endif
    .PMPEnable                   ( PMPEnable                ),
    .PMPGranularity              ( PMPGranularity           ),
    .PMPNumRegions               ( PMPNumRegions            ),
    .MHPMCounterNum              ( MHPMCounterNum           ),
    .MHPMCounterWidth            ( MHPMCounterWidth         ),
    .PMPRstCfg                   ( PMPRstCfg                ),
    .PMPRstAddr                  ( PMPRstAddr               ),
    .PMPRstMsecCfg               ( PMPRstMsecCfg            ),
% if cheriot_available:
    .CheriotRevBitmapAddrWidth   ( CheriotRevBitmapAddrWidth),
    .CheriotRevBitmapBaseAddr    ( CheriotRevBitmapBaseAddr ),
% endif
    .RV32E                       ( RV32E                    ),
    .RV32M                       ( RV32M                    ),
    .RV32B                       ( RV32B                    ),
    .RV32ZC                      ( RV32ZC                   ),
    .RegFile                     ( RegFile                  ),
    .BranchTargetALU             ( BranchTargetALU          ),
    .WritebackStage              ( WritebackStage           ),
    .ICache                      ( ICache                   ),
    // Our automatic SEC_CM label check doesn't look at vendored code so the SEC_CM labels need
    // to be mentioned here. The real locations can be found by grepping the vendored code.
    // TODO(#10071): this should be fixed.
    // SEC_CM: ICACHE.MEM.INTEGRITY
    .ICacheECC                   ( ICacheECC                ),
    // SEC_CM: ICACHE.MEM.SCRAMBLE, SCRAMBLE.KEY.SIDELOAD
    .ICacheScramble              ( ICacheScramble           ),
    // Reduce the number of PRINCE half rounds to 2 (5 effective rounds) to ease timing. This is
    // acceptable for the instruction cache, whereas 3 half rounds (7 effective rounds) are used
    // elsewhere in the design.
    .ICacheScrNumPrinceRoundsHalf( 2                        ),
    .BranchPredictor             ( BranchPredictor          ),
    .DbgTriggerEn                ( DbgTriggerEn             ),
    .DbgHwBreakNum               ( DbgHwBreakNum            ),
    // SEC_CM: LOGIC.SHADOW
    // SEC_CM: PC.CTRL_FLOW.CONSISTENCY, CTRL_FLOW.UNPREDICTABLE, CORE.DATA_REG_SW.SCA
    // SEC_CM: EXCEPTION.CTRL_FLOW.GLOBAL_ESC, EXCEPTION.CTRL_FLOW.LOCAL_ESC
    // SEC_CM: DATA_REG_SW.INTEGRITY, DATA_REG_SW.GLITCH_DETECT
    // SEC_CM: ICACHE.MEM.ADDR_INFECTION
% if cheriot_available:
    // SEC_CM: CHERIOT_ENABLE.CTRL.REDUN
% endif
    .SecureIbex                  ( SecureIbex               ),
    .LockstepOffset              ( LockstepOffset           ),
    .RndCnstLfsrSeed             ( RndCnstLfsrSeed          ),
    .RndCnstLfsrPerm             ( RndCnstLfsrPerm          ),
    .RndCnstIbexKey              ( RndCnstIbexKey           ),
    .RndCnstIbexNonce            ( RndCnstIbexNonce         ),
    .DmBaseAddr                  ( DmBaseAddr               ),
    .DmAddrMask                  ( DmAddrMask               ),
    .DmHaltAddr                  ( DmHaltAddr               ),
    .DmExceptionAddr             ( DmExceptionAddr          ),
    .CsrMvendorId                ( CsrMvendorId             ),
    .CsrMimpId                   ( CsrMimpId                )
  ) u_core (
    .clk_i              (ibex_top_clk_i),
    .rst_ni,


    .test_en_i          (prim_mubi_pkg::mubi4_test_true_strict(scanmode_i)),
    .scan_rst_ni,

    .ram_cfg_icache_tag_i,
    .ram_cfg_icache_tag_o,
    .ram_cfg_icache_data_i,
    .ram_cfg_icache_data_o,

    .hart_id_i,
    .boot_addr_i,

% if cheriot_available:
    .cheriot_enable_i       (cheriot_enable_ibex),
    .cheriot_enable_shadow_i(cheriot_enable_shadow_ibex),
    .cheriot_enable_cmp_i   (cheriot_enable_cmp_ibex),
    .trvk_heap_base_addr_i  (CheriotTrvkHeapBaseAddr), // SRAM base address
% else:
    .cheriot_enable_i       (ibex_pkg::IbexMuBiOff),
    .cheriot_enable_shadow_i(ibex_pkg::IbexMuBiOff),
    .cheriot_enable_cmp_i   (ibex_pkg::IbexMuBiOff),
    .trvk_heap_base_addr_i  ('0), // Unused, CHERIoT not available
% endif

    .instr_req_o        (main_core_instr_req),
    .instr_gnt_i        (main_core_instr_gnt_ibex),
    .instr_rvalid_i     (main_core_instr_rvalid),
    .instr_addr_o       (main_core_instr_addr),
    .instr_rdata_i      (main_core_instr_rdata),
    .instr_rdata_intg_i (main_core_instr_rdata_intg),
    .instr_err_i        (main_core_instr_err),

    .data_req_o         (main_core_data_req),
    .data_gnt_i         (main_core_data_gnt),
    .data_rvalid_i      (main_core_data_rvalid),
    .data_we_o          (main_core_data_we),
    .data_be_o          (main_core_data_be),
    .data_addr_o        (main_core_data_addr),
    .data_wdata_o       (main_core_data_wdata),
    .data_wdata_intg_o  (main_core_data_wdata_intg),
% if cheriot_available:
    .data_tag_o         (main_core_data_tag_h2d),
% else:
    .data_tag_o         (),
% endif
    .data_rdata_i       (main_core_data_rdata),
    .data_rdata_intg_i  (main_core_data_rdata_intg),
% if cheriot_available:
    .data_tag_i         (main_core_data_tag_d2h),
% else:
    .data_tag_i         (ibex_pkg::IbexMuBiOff),
% endif
    .data_err_i         (main_core_data_err),

% if cheriot_available:
    .trvk_revbm_req_o       (main_core_revbm_req),
    .trvk_revbm_gnt_i       (main_core_revbm_gnt),
    .trvk_revbm_rvalid_i    (main_core_revbm_rvalid),
    .trvk_revbm_addr_o      (main_core_revbm_addr),
    .trvk_revbm_rdata_i     (main_core_revbm_rdata),
    .trvk_revbm_rdata_intg_i(main_core_revbm_rdata_intg),
    .trvk_revbm_err_i       (main_core_revbm_err),

% else:
    .trvk_revbm_req_o       (),
    .trvk_revbm_gnt_i       ('0),
    .trvk_revbm_rvalid_i    ('0),
    .trvk_revbm_addr_o      (),
    .trvk_revbm_rdata_i     ('0),
    .trvk_revbm_rdata_intg_i('0),
    .trvk_revbm_err_i       ('0),

% endif
    .irq_software_i     ( irq_software     ),
    .irq_timer_i        ( irq_timer        ),
    .irq_external_i     ( irq_external     ),
    .irq_fast_i         ( '0               ),
    .irq_nm_i           ( irq_nm           ),

    .debug_req_i,
    .crash_dump_o       ( crash_dump       ),

    // icache scramble interface
    .scramble_key_valid_i (key_ack),
    .scramble_key_i       (key),
    .scramble_nonce_i     (nonce),
    .scramble_req_o       (key_req),

    // double fault
    .double_fault_seen_o  (double_fault),

`ifdef RVFI
    .rvfi_valid,
    .rvfi_order,
    .rvfi_insn,
    .rvfi_trap,
    .rvfi_halt,
    .rvfi_intr,
    .rvfi_mode,
    .rvfi_ixl,
    .rvfi_rs1_addr,
    .rvfi_rs2_addr,
    .rvfi_rs3_addr,
    .rvfi_rs1_rdata,
    .rvfi_rs2_rdata,
    .rvfi_rs3_rdata,
    .rvfi_rd_addr,
    .rvfi_rd_wdata,
    .rvfi_pc_rdata,
    .rvfi_pc_wdata,
    .rvfi_mem_addr,
    .rvfi_mem_rmask,
    .rvfi_mem_wmask,
    .rvfi_mem_rdata,
    .rvfi_mem_wdata,
    // CHERIoT capability RVFI signals
    .rvfi_rs1_rcap,
    .rvfi_rs2_rcap,
    .rvfi_rd_wcap,
    .rvfi_mem_is_cap,
    .rvfi_mem_rcap,
    .rvfi_mem_wcap,
    // Unused ports from the RVFI interface
    .rvfi_ext_pre_mip            (),
    .rvfi_ext_post_mip           (),
    .rvfi_ext_nmi                (),
    .rvfi_ext_nmi_int            (),
    .rvfi_ext_nmip               (),
    .rvfi_ext_debug_req          (),
    .rvfi_ext_debug_mode         (),
    .rvfi_ext_rf_wr_suppress     (),
    .rvfi_ext_mcycle             (),
    .rvfi_ext_mhpmcounters       (),
    .rvfi_ext_mhpmcountersh      (),
    .rvfi_ext_ic_scr_key_valid   (),
    .rvfi_ext_irq_valid          (),
    .rvfi_ext_expanded_insn_valid(),
    .rvfi_ext_expanded_insn      (),
    .rvfi_ext_expanded_insn_last (),
`endif
    // SEC_CM: FETCH.CTRL.LC_GATED
    .fetch_enable_i         (fetch_enable),
    .mcounteren_writable_i  (mcounteren_writable_ibex),
    .alert_minor_o          (alert_minor),
    .alert_major_internal_o (alert_major_internal),
    .alert_major_bus_o      (alert_major_bus),
    .core_sleep_o           (core_sleep),

    // Lockstep outputs.
    .lockstep_cmp_en_o        (core_lockstep_cmp_en),

    // Shadow core data interface outputs.
    .data_req_shadow_o        (shadow_core_data_req),
    .data_we_shadow_o         (shadow_core_data_we),
    .data_be_shadow_o         (shadow_core_data_be),
    .data_addr_shadow_o       (shadow_core_data_addr),
    .data_wdata_shadow_o      (shadow_core_data_wdata),
    .data_wdata_intg_shadow_o (shadow_core_data_wdata_intg),

    // Shadow core instruction interface outputs.
    .instr_req_shadow_o       (shadow_core_instr_req),
    .instr_addr_shadow_o      (shadow_core_instr_addr),

    // Shadow core TRVK revocation bitmap interface outputs.
% if cheriot_available:
    .trvk_revbm_req_shadow_o  (shadow_core_revbm_req),
    .trvk_revbm_addr_shadow_o (shadow_core_revbm_addr)
% else:
    .trvk_revbm_req_shadow_o  (),
    .trvk_revbm_addr_shadow_o ()
% endif
  );

  logic core_sleep_q;
  always_ff @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni) begin
      core_sleep_q <= '0;
    end else begin
      core_sleep_q <= core_sleep;
    end
  end

  prim_buf #(
    .Width(1)
  ) u_core_sleeping_buf (
    .in_i(core_sleep_q),
    .out_o(pwrmgr_o.core_sleeping)
  );



  logic prev_valid;
  logic [31:0] prev_exception_pc;
  logic [31:0] prev_exception_addr;

  assign crash_dump_o.current = crash_dump;
  assign crash_dump_o.prev_valid = prev_valid;
  assign crash_dump_o.prev_exception_pc = prev_exception_pc;
  assign crash_dump_o.prev_exception_addr = prev_exception_addr;

  always_ff @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni) begin
      prev_valid <= '0;
      prev_exception_pc <= '0;
      prev_exception_addr <= '0;
    end else if (double_fault) begin
      // After an NMI, these are mnepc and mnval until MNRET or the next regular trap.
      prev_valid <= 1'b1;
      prev_exception_pc <= crash_dump.exception_pc;
      prev_exception_addr <= crash_dump.exception_addr;
    end
  end

  // Add an optional pipeline stage between Ibex and the address translation
  if (InstructionPipeline) begin : gen_instr_req_pipe
    // Request is granted for Ibex if the pipeline's request is granted or if the pipeline is empty
    assign main_core_instr_gnt_ibex = main_core_instr_gnt || !main_core_instr_req_q;
    always_ff @(posedge clk_i or negedge rst_ni) begin
      if (!rst_ni) begin
        main_core_instr_req_q  <= 1'b0;
        main_core_instr_addr_q <= 32'h0;
      end else if (main_core_instr_gnt_ibex) begin
        // The request is captured if the pipeline's request is granted or if the pipeline is empty
        main_core_instr_req_q  <= main_core_instr_req;
        // Only capture the address if the request is valid
        if (main_core_instr_req) begin
          main_core_instr_addr_q <= main_core_instr_addr;
        end
      end
    end
  end else begin : gen_no_instr_req_pipe
    assign main_core_instr_req_q = main_core_instr_req;
    assign main_core_instr_addr_q = main_core_instr_addr;
    assign main_core_instr_gnt_ibex = main_core_instr_gnt;
  end

  //
  // Convert ibex data/instruction bus to TL-UL
  //
  logic [31:0] main_core_instr_addr_trans;
  ${module_instance_name}_addr_trans #(
    .AddrWidth(32),
    .NumRegions(NumRegions)
  ) u_ibus_trans (
    .clk_i,
    .rst_ni(addr_trans_rst_ni),
    .region_cfg_i(ibus_region_cfg),
    .addr_i(main_core_instr_addr_q),
    .addr_o(main_core_instr_addr_trans)
  );

  logic [6:0]  instr_wdata_intg;
  logic [top_pkg::TL_DW-1:0] unused_data;
  // tl_adapter_host_i_ibex only reads instruction. a_data is always 0
  assign {instr_wdata_intg, unused_data} = prim_secded_pkg::prim_secded_inv_39_32_enc('0);
  // SEC_CM: BUS.INTEGRITY
  tlul_adapter_host #(
    .MAX_REQS(NumOutstandingReqs),
    // if secure ibex is not set, data integrity is not generated
    // from ibex, therefore generate it in the gasket instead.
    .EnableDataIntgGen(~SecureIbex)
  ) tl_adapter_host_i_ibex (
    .clk_i,
    .rst_ni,
    .req_i        (main_core_instr_req_q),
    .instr_type_i (prim_mubi_pkg::MuBi4True),
    .gnt_o        (main_core_instr_gnt),
    .addr_i       (main_core_instr_addr_trans),
    .we_i         (1'b0),
    .wdata_i      (32'b0),
    .wdata_intg_i (instr_wdata_intg),
    .be_i         (4'hF),
    .user_rsvd_i  (TlulHostUserRsvdBits),
    .valid_o      (main_core_instr_rvalid),
    .rdata_o      (main_core_instr_rdata),
    .rdata_intg_o (main_core_instr_rdata_intg),
    .err_o        (main_core_instr_err),
    .intg_err_o   (ibus_intg_err),
    .tl_o         (tl_i_ibex2fifo),
    .tl_i         (tl_i_fifo2ibex)
  );

  tlul_fifo_sync #(
    .ReqPass(FifoPass),
    .RspPass(FifoPass),
    .ReqDepth(FifoDepth),
    .RspDepth(FifoDepth)
  ) fifo_i (
    .clk_i,
    .rst_ni,
    .tl_h_i      (tl_i_ibex2fifo),
    .tl_h_o      (tl_i_fifo2ibex),
    .tl_d_o      (corei_tl_h_o),
    .tl_d_i      (corei_tl_h_i),
    .spare_req_i (1'b0),
    .spare_req_o (),
    .spare_rsp_i (1'b0),
    .spare_rsp_o ());

  /////////////////////////////////////////////////////
  // Main Core Address Translation and TL-UL Adapter //
  ////////////////////////////////////////////////////
  logic [31:0] main_core_data_addr_trans;
  ${module_instance_name}_addr_trans #(
    .AddrWidth(32),
    .NumRegions(NumRegions)
  ) u_dbus_trans (
    .clk_i,
    .rst_ni(addr_trans_rst_ni),
    .region_cfg_i(dbus_region_cfg),
    .addr_i(main_core_data_addr),
    .addr_o(main_core_data_addr_trans)
  );

  // SEC_CM: BUS.INTEGRITY
  tlul_adapter_host #(
    .MAX_REQS(2),
    .EnableDataIntgGen(~SecureIbex)
  ) tl_adapter_host_d_ibex (
    .clk_i,
    .rst_ni,
    .req_i        (main_core_data_req),
    .instr_type_i (prim_mubi_pkg::MuBi4False),
    .gnt_o        (main_core_data_gnt),
    .addr_i       (main_core_data_addr_trans),
    .we_i         (main_core_data_we),
    .wdata_i      (main_core_data_wdata),
    .wdata_intg_i (main_core_data_wdata_intg),
    .be_i         (main_core_data_be),
    .user_rsvd_i  (TlulHostUserRsvdBits),
    .valid_o      (main_core_data_rvalid),
    .rdata_o      (main_core_data_rdata),
    .rdata_intg_o (main_core_data_rdata_intg),
    .err_o        (main_core_data_err),
    .intg_err_o   (dbus_intg_err),
    .tl_o         (tl_d_ibex2fifo_main_core),
    .tl_i         (tl_d_fifo2ibex)
  );
% if cheriot_available:

  // SEC_CM: CORED_TAG.INTERSIG.MUBI
  // The capability tags of the data interface stay multi-bit encoded from Ibex, which encodes and
  // decodes them in each lockstep copy, to the CHERIoT memory subsystem, including inside the data
  // FIFO. ibex_mubi_t and mubi4_t differ only in the order of bits 1 and 0, so the conversion is
  // wiring only and keeps an invalid tag invalid. An invalid tag on either side of the data
  // FIFO is a fatal integrity error.
  function automatic logic [prim_mubi_pkg::MuBi4Width-1:0] swap_tag_bits(
      logic [prim_mubi_pkg::MuBi4Width-1:0] tag);
    return {tag[3:2], tag[0], tag[1]};
  endfunction

  `ASSERT_INIT(CoredTagWidth_A, $bits(ibex_pkg::ibex_mubi_t) == prim_mubi_pkg::MuBi4Width)
  `ASSERT_INIT(CoredTagSwapOn_A, swap_tag_bits(ibex_pkg::IbexMuBiOn) == prim_mubi_pkg::MuBi4True)
  `ASSERT_INIT(CoredTagSwapOff_A, swap_tag_bits(ibex_pkg::IbexMuBiOff) == prim_mubi_pkg::MuBi4False)

  // Each tag that enters or leaves the data FIFO gets one buffered copy for the path and one for
  // its check, so synthesis cannot share logic between the two, and the next check downstream
  // covers the path's copy. With AsyncOn(0) the receivers add no flop. The response tag towards
  // Ibex has no check downstream, so Ibex and the check read the same copy; inside Ibex, the
  // receiver and the lockstep's buffers keep the decoders apart from the check.
  typedef enum logic [1:0] {
    TagPassIdx,
    TagCheckIdx,
    TagLast
  } tag_copy_pos_e;

  prim_mubi_pkg::mubi4_t [TagLast-1:0] tag_h2d_fifo_in_buf, tag_h2d_fifo_out_buf;
  prim_mubi_pkg::mubi4_t [TagLast-1:0] tag_d2h_fifo_in_buf;
  prim_mubi_pkg::mubi4_t [0:0]         tag_d2h_fifo_out_buf;

  prim_mubi4_sync #(
    .NumCopies(int'(TagLast)),
    .AsyncOn  (1'b0)
  ) u_tag_h2d_fifo_in_sync (
    .clk_i,
    .rst_ni,
    .mubi_i(prim_mubi_pkg::mubi4_t'(swap_tag_bits(main_core_data_tag_h2d))),
    .mubi_o(tag_h2d_fifo_in_buf)
  );

  prim_mubi4_sync #(
    .NumCopies(int'(TagLast)),
    .AsyncOn  (1'b0)
  ) u_tag_h2d_fifo_out_sync (
    .clk_i,
    .rst_ni,
    .mubi_i(prim_mubi_pkg::mubi4_t'(tag_d_fifo2out)),
    .mubi_o(tag_h2d_fifo_out_buf)
  );

  prim_mubi4_sync #(
    .NumCopies(int'(TagLast)),
    .AsyncOn  (1'b0)
  ) u_tag_d2h_fifo_in_sync (
    .clk_i,
    .rst_ni,
    .mubi_i(cored_tag_d2h_i),
    .mubi_o(tag_d2h_fifo_in_buf)
  );

  prim_mubi4_sync #(
    .NumCopies(1),
    .AsyncOn  (1'b0)
  ) u_tag_d2h_fifo_out_sync (
    .clk_i,
    .rst_ni,
    .mubi_i(prim_mubi_pkg::mubi4_t'(tag_d_fifo2ibex)),
    .mubi_o(tag_d2h_fifo_out_buf)
  );

  assign main_core_data_tag_d2h = ibex_pkg::ibex_mubi_t'(swap_tag_bits(tag_d2h_fifo_out_buf[0]));

  // The tag only carries a value with its beat: between beats, the empty data FIFO drives it to
  // zero if PipeLine is set. So only a request or response with an invalid encoding is a fault.
  assign dbus_tag_intg_err =
      (tl_d_ibex2fifo_main_core.a_valid &&
       prim_mubi_pkg::mubi4_test_invalid(tag_h2d_fifo_in_buf[TagCheckIdx])) ||
      (tl_d_fifo2gate.a_valid &&
       prim_mubi_pkg::mubi4_test_invalid(tag_h2d_fifo_out_buf[TagCheckIdx])) ||
      (tl_d_gate2fifo.d_valid &&
       prim_mubi_pkg::mubi4_test_invalid(tag_d2h_fifo_in_buf[TagCheckIdx])) ||
      (tl_d_fifo2ibex.d_valid &&
       prim_mubi_pkg::mubi4_test_invalid(tag_d2h_fifo_out_buf[0]));
% endif

  tlul_fifo_sync #(
    .ReqPass(FifoPass),
    .RspPass(FifoPass),
    .ReqDepth(FifoDepth),
% if cheriot_available:
    .RspDepth(FifoDepth),
    .SpareReqW(prim_mubi_pkg::MuBi4Width),
    .SpareRspW(prim_mubi_pkg::MuBi4Width)
% else:
    .RspDepth(FifoDepth)
% endif
  ) fifo_d (
    .clk_i,
    .rst_ni,
    .tl_h_i      (tl_d_ibex2fifo_main_core),
    .tl_h_o      (tl_d_fifo2ibex),
    .tl_d_o      (tl_d_fifo2gate),
    .tl_d_i      (tl_d_gate2fifo),
% if cheriot_available:
    .spare_req_i (prim_mubi_pkg::MuBi4Width'(tag_h2d_fifo_in_buf[TagPassIdx])),
    .spare_req_o (tag_d_fifo2out),
    .spare_rsp_i (prim_mubi_pkg::MuBi4Width'(tag_d2h_fifo_in_buf[TagPassIdx])),
    .spare_rsp_o (tag_d_fifo2ibex));

  assign cored_tag_h2d_o = tag_h2d_fifo_out_buf[TagPassIdx];
% else:
    .spare_req_i (1'b0),
    .spare_req_o (),
    .spare_rsp_i (1'b0),
    .spare_rsp_o ());
% endif

  // SEC_CM: CORED_TLUL.BUS.LC_GATED
  // Gate any pending requests on escalation
  tlul_lc_gate #(
    .Outstanding(NumOutstandingReqs),
    .NumGatesPerDirection(1),
    // Don't return an error. Only interested in blocking a request at this stage
    .ReturnBlankResp(1)
  ) u_tlul_lc_gate_cored (
    .clk_i,
    .rst_ni,
    .tl_h2d_i       (tl_d_fifo2gate),
    .tl_d2h_o       (tl_d_gate2fifo),
    .tl_h2d_o       (cored_tl_h_o),
    .tl_d2h_i       (cored_tl_h_i),
    .flush_req_i    (1'b0),
    .flush_ack_o    (),
    .resp_pending_o (),
    .lc_en_i        (lc_cpu_en[1]),
    .err_o          (tlul_lc_gate_core_d_error)
  );

% if cheriot_available:
  logic [6:0]  revbm_wdata_intg;
  logic [top_pkg::TL_DW-1:0] unused_revbm_data;
  // tl_adapter_host_revbm_ibex only reads the revocation bitmap. a_data is always 0
  assign {revbm_wdata_intg, unused_revbm_data} = prim_secded_pkg::prim_secded_inv_39_32_enc('0);
  // SEC_CM: BUS.INTEGRITY
  tlul_adapter_host #(
    .MAX_REQS(NumOutstandingReqs),
    // if secure ibex is not set, data integrity is not generated
    // from ibex, therefore generate it in the gasket instead.
    .EnableDataIntgGen(~SecureIbex)
  ) tl_adapter_host_revbm_ibex (
    .clk_i,
    .rst_ni,
    .req_i        (main_core_revbm_req),
    .instr_type_i (prim_mubi_pkg::MuBi4False),
    .gnt_o        (main_core_revbm_gnt),
    .addr_i       (main_core_revbm_addr),
    .we_i         (1'b0),
    .wdata_i      (32'b0),
    .wdata_intg_i (revbm_wdata_intg),
    .be_i         (4'hF),
    .user_rsvd_i  (TlulHostUserRsvdBits),
    .valid_o      (main_core_revbm_rvalid),
    .rdata_o      (main_core_revbm_rdata),
    .rdata_intg_o (main_core_revbm_rdata_intg),
    .err_o        (main_core_revbm_err),
    .intg_err_o   (revbmbus_intg_err),
    .tl_o         (tl_revbm_ibex2fifo),
    .tl_i         (tl_revbm_fifo2ibex)
  );

  tlul_fifo_sync #(
    .ReqPass(FifoPass),
    .RspPass(FifoPass),
    .ReqDepth(FifoDepth),
    .RspDepth(FifoDepth)
  ) fifo_revbm (
    .clk_i,
    .rst_ni,
    .tl_h_i      (tl_revbm_ibex2fifo),
    .tl_h_o      (tl_revbm_fifo2ibex),
    .tl_d_o      (corerevbm_tl_o),
    .tl_d_i      (corerevbm_tl_i),
    .spare_req_i (1'b0),
    .spare_req_o (),
    .spare_rsp_i (1'b0),
    .spare_rsp_o ()
  );

% endif
`ifdef RVFI
  ibex_tracer ibex_tracer_i (
    .clk_i,
    .rst_ni,

% if cheriot_available:
    .cheriot_enable_i (cheriot_enable_ibex),
% else:
    .cheriot_enable_i (ibex_pkg::IbexMuBiOff),
% endif

    .hart_id_i,

    .rvfi_valid,
    .rvfi_order,
    .rvfi_insn,
    .rvfi_trap,
    .rvfi_halt,
    .rvfi_intr,
    .rvfi_mode,
    .rvfi_ixl,
    .rvfi_rs1_addr,
    .rvfi_rs2_addr,
    .rvfi_rs3_addr,
    .rvfi_rs1_rdata,
    .rvfi_rs2_rdata,
    .rvfi_rs3_rdata,
    .rvfi_rd_addr,
    .rvfi_rd_wdata,
    .rvfi_pc_rdata,
    .rvfi_pc_wdata,
    .rvfi_mem_addr,
    .rvfi_mem_rmask,
    .rvfi_mem_wmask,
    .rvfi_mem_rdata,
    .rvfi_mem_wdata,
    .rvfi_rs1_rcap,
    .rvfi_rs2_rcap,
    .rvfi_rd_wcap,
    .rvfi_mem_is_cap,
    .rvfi_mem_rcap,
    .rvfi_mem_wcap,
    .rvfi_ext_expanded_insn_valid,
    .rvfi_ext_expanded_insn
  );
`endif

  //////////////////////////////////
  // Peripheral functions
  //////////////////////////////////

  logic cfg_reg_intg_err;
  logic cfg_reg_intg_err_shadow;
  tlul_pkg::tl_h2d_t tl_win_h2d;
  tlul_pkg::tl_d2h_t tl_win_d2h;
% if racl_support:
  ${module_instance_name}_cfg_reg_top #(
    .EnableRacl(EnableRacl),
    .RaclErrorRsp(RaclErrorRsp),
    .RaclPolicySelVec(RaclPolicySelVecCfg)
  ) u_reg_cfg (
% else:
  ${module_instance_name}_cfg_reg_top u_reg_cfg (
% endif
    .clk_i,
    .rst_ni,
    .tl_i(cfg_tl_d_i),
    .tl_o(cfg_tl_d_o),
    .reg2hw,
    .hw2reg,
  % if racl_support:
    .racl_policies_i,
    .racl_error_o,
  % endif
    .intg_err_o (cfg_reg_intg_err),
    .tl_win_o(tl_win_h2d),
    .tl_win_i(tl_win_d2h)
  );

  ///////////////////////
  // Region assignments
  ///////////////////////

  logic [NumRegions-1:0] unused_ibus_region_cfg_qe;
  for(genvar i = 0; i < NumRegions; i++) begin : gen_ibus_region_cfgs
    assign ibus_region_cfg[i].en = reg2hw.ibus_addr_en[i].q;
    assign ibus_region_cfg[i].matching_region = reg2hw.ibus_addr_matching[i].q;
    assign ibus_region_cfg[i].remap_addr = reg2hw.ibus_remap_addr[i].q;
    // Tie off the unused `qe` signals as they are only used in the shadow cfg registers in the
    // TLUL lockstep.
    assign unused_ibus_region_cfg_qe[i] = ^{reg2hw.ibus_addr_en[i].qe,
                                            reg2hw.ibus_addr_matching[i].qe,
                                            reg2hw.ibus_remap_addr[i].qe};
  end

  logic [NumRegions-1:0] unused_dbus_region_cfg_qe;
  for(genvar i = 0; i < NumRegions; i++) begin : gen_dbus_region_cfgs
    assign dbus_region_cfg[i].en = reg2hw.dbus_addr_en[i].q;
    assign dbus_region_cfg[i].matching_region = reg2hw.dbus_addr_matching[i].q;
    assign dbus_region_cfg[i].remap_addr = reg2hw.dbus_remap_addr[i].q;
    // Tie off the unused `qe` signals as they are only used in the shadow cfg registers in the
    // TLUL lockstep.
    assign unused_dbus_region_cfg_qe[i] = ^{reg2hw.dbus_addr_en[i].qe,
                                            reg2hw.dbus_addr_matching[i].qe,
                                            reg2hw.dbus_remap_addr[i].qe};
  end

  ///////////////////////
  // Error assignment
  ///////////////////////

  assign fatal_intg_err = fatal_intg_event;
  assign fatal_core_err = fatal_core_event;
  assign recov_core_err = recov_core_event;

  assign hw2reg.err_status.reg_intg_err.d = 1'b1;
  assign hw2reg.err_status.reg_intg_err.de = cfg_reg_intg_err | cfg_reg_intg_err_shadow;
  assign hw2reg.err_status.fatal_intg_err.d = 1'b1;
  assign hw2reg.err_status.fatal_intg_err.de = fatal_intg_err;
  assign hw2reg.err_status.fatal_core_err.d = 1'b1;
  assign hw2reg.err_status.fatal_core_err.de = fatal_core_err;
  assign hw2reg.err_status.recov_core_err.d = 1'b1;
  assign hw2reg.err_status.recov_core_err.de = recov_core_err;

  ///////////////////////
  // Alert generation
  ///////////////////////

  logic [NumAlerts-1:0] alert_test;
  assign alert_test[0] = reg2hw.alert_test.fatal_sw_err.q &
                         reg2hw.alert_test.fatal_sw_err.qe;
  assign alert_test[1] = reg2hw.alert_test.recov_sw_err.q &
                         reg2hw.alert_test.recov_sw_err.qe;
  assign alert_test[2] = reg2hw.alert_test.fatal_hw_err.q &
                         reg2hw.alert_test.fatal_hw_err.qe;
  assign alert_test[3] = reg2hw.alert_test.recov_hw_err.q &
                         reg2hw.alert_test.recov_hw_err.qe;

  localparam bit [NumAlerts-1:0] AlertFatal = '{1'b0, 1'b1, 1'b0, 1'b1};

  logic [NumAlerts-1:0] alert_events;
  logic [NumAlerts-1:0] alert_acks;

  import prim_mubi_pkg::mubi4_test_true_loose;
  import prim_mubi_pkg::mubi4_t;
  assign alert_events[0] = mubi4_test_true_loose(mubi4_t'(reg2hw.sw_fatal_err.q));
  assign alert_events[1] = mubi4_test_true_loose(mubi4_t'(reg2hw.sw_recov_err.q));
  assign alert_events[2] = cfg_reg_intg_err | cfg_reg_intg_err_shadow |
% if cheriot_available:
                           fatal_intg_err | fatal_core_err | cheriot_switch_error;
% else:
                           fatal_intg_err | fatal_core_err;
% endif
  assign alert_events[3] = recov_core_err;

  logic unused_alert_acks;
  assign unused_alert_acks = |alert_acks;

  // recoverable alerts are sent once and silenced until activated again.
  assign hw2reg.sw_recov_err.de = alert_acks[1];
  assign hw2reg.sw_recov_err.d = prim_mubi_pkg::MuBi4False;

  for (genvar i = 0; i < NumAlerts; i++) begin : gen_alert_senders
    prim_alert_sender #(
      .AsyncOn(AlertAsyncOn[0]),
      .SkewCycles(AlertSkewCycles),
      .IsFatal(AlertFatal[i])
    ) u_alert_sender (
      .clk_i,
      .rst_ni,
      .alert_test_i(alert_test[i]),
      .alert_req_i(alert_events[i]),
      .alert_ack_o(alert_acks[i]),
      .alert_state_o(),
      .alert_rx_i(alert_rx_i[i]),
      .alert_tx_o(alert_tx_o[i])
    );
  end

  //////////////
  // RND Data //
  //////////////

  logic [31:0] rnd_data_q, rnd_data_d;
  logic rnd_valid_q, rnd_valid_d;
  logic rnd_fips_q, rnd_fips_d;
  logic edn_req;
  logic [31:0] edn_data;
  logic edn_ack;
  logic edn_fips;

  always_comb begin
    rnd_valid_d = rnd_valid_q;
    rnd_data_d  = rnd_data_q;
    rnd_fips_d  = rnd_fips_q;

    if (reg2hw.rnd_data.re) begin
      rnd_valid_d = '0;
      rnd_data_d  = '0;
      rnd_fips_d  = '0;
    end else if (edn_req && edn_ack) begin
      rnd_valid_d = 1'b1;
      rnd_data_d  = edn_data;
      rnd_fips_d  = edn_fips;
    end
  end

  always_ff @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni) begin
      rnd_valid_q <= '0;
      rnd_data_q  <= '0;
      rnd_fips_q  <= '0;
    end else begin
      rnd_valid_q <= rnd_valid_d;
      rnd_data_q  <= rnd_data_d;
      rnd_fips_q  <= rnd_fips_d;
    end
  end

  assign edn_req = ~rnd_valid_q;

  prim_edn_req #(
    .OutWidth(32)
  ) u_edn_if (
    .clk_i,
    .rst_ni,
    .req_chk_i(1'b1),
    .req_i(edn_req),
    .ack_o(edn_ack),
    .data_o(edn_data),
    .fips_o(edn_fips),
    .err_o(),
    .clk_edn_i,
    .rst_edn_ni,
    .edn_o,
    .edn_i
  );

  assign hw2reg.rnd_data.d                  = rnd_data_q;
  assign hw2reg.rnd_status.rnd_data_valid.d = rnd_valid_q;
  assign hw2reg.rnd_status.rnd_data_fips.d  = rnd_fips_q;

% if cheriot_available:
  ////////////////////
  // CHERIoT switch
  ////////////////////

  // SEC_CM: CHERIOT_SWITCH.FSM.SPARSE, CHERIOT_SWITCH.CONFIG.REDUN
  rv_core_ibex_cheriot_switch u_cheriot_switch (
    .clk_i,
    .rst_ni,
    .ena_i              (mubi4_t'(reg2hw.cheriot_ena.q)),
    .ena_ni             (mubi4_t'(reg2hw.cheriot_ena_bar.q)),
    .lock_i             (mubi4_t'(reg2hw.cheriot_lock.q)),
    .lock_access_i      (reg2hw.cheriot_lock.qe),
    .ena_core_o         (cheriot_ena_core),
    .ena_core_shadow_o  (cheriot_ena_core_shadow),
    .ena_memsys_o       (cheriot_ena_memsys),
    .ena_memsys_shadow_o(cheriot_ena_memsys_shadow),
    .ena_compare_o      (cheriot_ena_compare),
    .unlocked_o         (cheriot_switch_unlocked),
    .error_o            (cheriot_switch_error)
  );

  // The mode selection can be written only until the lock.
  assign hw2reg.cheriot_ena_regwen.d = cheriot_switch_unlocked;

  // The switch drives each enable from its own flop. Each enable passes one layer of buffers that
  // synthesis keeps, so its multi-bit encoding survives up to the receivers in Ibex, the debug
  // module and the memory subsystem. None of these buffers adds a flop, so the switch's staging
  // order reaches Ibex and the memory subsystem unchanged. The core and the compare enable go to
  // two places each and get one buffered copy per place, the other enables a sender without a flop.
  prim_mubi4_sync #(
    .NumCopies(int'(CoreEnaLast)),
    .AsyncOn  (1'b0)
  ) u_cheriot_ena_core_sync (
    .clk_i,
    .rst_ni,
    .mubi_i(cheriot_ena_core),
    .mubi_o(cheriot_ena_core_buf)
  );

  // The debug module follows the core's enable.
  assign cheriot_ena_o = cheriot_ena_core_buf[CoreEnaRvDmIdx];

  prim_mubi4_sender #(
    .AsyncOn(1'b0)
  ) u_cheriot_ena_core_shadow_sender (
    .clk_i,
    .rst_ni,
    .mubi_i(cheriot_ena_core_shadow),
    .mubi_o(cheriot_ena_core_shadow_buf)
  );

  prim_mubi4_sender #(
    .AsyncOn(1'b0)
  ) u_cheriot_ena_memsys_sender (
    .clk_i,
    .rst_ni,
    .mubi_i(cheriot_ena_memsys),
    .mubi_o(cheriot_ena_memsys_o)
  );

  prim_mubi4_sender #(
    .AsyncOn(1'b0)
  ) u_cheriot_ena_memsys_shadow_sender (
    .clk_i,
    .rst_ni,
    .mubi_i(cheriot_ena_memsys_shadow),
    .mubi_o(cheriot_ena_memsys_shadow_o)
  );

  // The compare enable goes to the comparison in Ibex and the one in the memory subsystem.
  prim_mubi4_sync #(
    .NumCopies(int'(CmpEnaLast)),
    .AsyncOn  (1'b0)
  ) u_cheriot_ena_cmp_sync (
    .clk_i,
    .rst_ni,
    .mubi_i(cheriot_ena_compare),
    .mubi_o(cheriot_ena_cmp_buf)
  );

  assign cheriot_ena_cmp_o = cheriot_ena_cmp_buf[CmpEnaMemsysIdx];

  // Ibex delays the compare enable by LockstepOffset - 1 cycles, but the switch turns it off in the
  // cycle the core's enable changes, so with a larger offset every switch to CHERIoT mode would be
  // flagged.
  if (SecureIbex) begin : gen_cheriot_lockstep_offset
    `ASSERT_INIT(CheriotLockstepOffset_A, LockstepOffset == 1)
    `ASSERT_STATIC_LINT_ERROR(CheriotLockstepOffset_L, LockstepOffset == 1)
  end

% endif
  logic unused_reg2hw;
  assign unused_reg2hw = |reg2hw.rnd_data.q;

  // SEC_CM: TLUL_ADAPTER.LOGIC.SHADOW
  if (SecureIbex) begin : gen_tlul_lockstep
    // The lockstep shadow core runs at least one cycle behind the main core; neither Ibex nor the
    // lockstep logic below has a zero-offset mode.
    `ASSERT_INIT(LockstepOffsetMin_A, LockstepOffset > 0)
    `ASSERT_STATIC_LINT_ERROR(LockstepOffsetMin_L, LockstepOffset > 0)

    /////////////////////////////////////////////////////
    // Shadow Core instruction and data region config. //
    /////////////////////////////////////////////////////

    rv_core_ibex_cfg_reg2hw_t reg2hw_shadow;
    region_cfg_t [NumRegions-1:0] ibus_region_cfg_shadow;
    region_cfg_t [NumRegions-1:0] dbus_region_cfg_shadow;
    logic        [NumRegions-1:0] ibus_region_cfg_shadow_changed;
    logic        [NumRegions-1:0] dbus_region_cfg_shadow_changed;

    tlul_pkg::tl_h2d_t unused_tl_win_h2d_shadow;
    tlul_pkg::tl_d2h_t unused_cfg_tl_d_shadow;

    rv_core_ibex_cfg_reg_top u_reg_cfg_shadow (
      .clk_i,
      .rst_ni,
      .tl_i       (cfg_tl_d_i),
      .tl_o       (unused_cfg_tl_d_shadow),
      .reg2hw     (reg2hw_shadow),
      .hw2reg     (rv_core_ibex_cfg_hw2reg_t'('0)),
      .intg_err_o (cfg_reg_intg_err_shadow),
      .tl_win_o   (unused_tl_win_h2d_shadow),
      .tl_win_i   (tl_win_d2h)
    );

    for(genvar i = 0; i < NumRegions; i++) begin : gen_ibus_region_cfg_shadows
      assign ibus_region_cfg_shadow[i].en = reg2hw_shadow.ibus_addr_en[i].q;
      assign ibus_region_cfg_shadow[i].matching_region = reg2hw_shadow.ibus_addr_matching[i].q;
      assign ibus_region_cfg_shadow[i].remap_addr = reg2hw_shadow.ibus_remap_addr[i].q;
      assign ibus_region_cfg_shadow_changed[i] = reg2hw_shadow.ibus_addr_en[i].qe |
                                                 reg2hw_shadow.ibus_addr_matching[i].qe |
                                                 reg2hw_shadow.ibus_remap_addr[i].qe;
    end

    for(genvar i = 0; i < NumRegions; i++) begin : gen_dbus_region_cfg_shadows
      assign dbus_region_cfg_shadow[i].en = reg2hw_shadow.dbus_addr_en[i].q;
      assign dbus_region_cfg_shadow[i].matching_region = reg2hw_shadow.dbus_addr_matching[i].q;
      assign dbus_region_cfg_shadow[i].remap_addr = reg2hw_shadow.dbus_remap_addr[i].q;
      assign dbus_region_cfg_shadow_changed[i] = reg2hw_shadow.dbus_addr_en[i].qe |
                                                 reg2hw_shadow.dbus_addr_matching[i].qe |
                                                 reg2hw_shadow.dbus_remap_addr[i].qe;
    end

    // When the dbus or ibus region configuration register shadow has been updated, which is
    // detected by the write enable (.qe) signal, delay this write enable by LockstepOffset
    // cycles and disable the lockstep comparison in this time.
    logic tlul_lockstep_cmp_en;
    logic [LockstepOffset-1:0] reg_cfg_shadow_updated_q;
    if (LockstepOffset > 1) begin : gen_multi_cycle_delay
      always_ff @(posedge clk_i or negedge rst_ni) begin
        if (!rst_ni) begin
          reg_cfg_shadow_updated_q <= '0;
        end else begin
          reg_cfg_shadow_updated_q <= {reg_cfg_shadow_updated_q[LockstepOffset-2:0],
                                       (|dbus_region_cfg_shadow_changed) |
                                       (|ibus_region_cfg_shadow_changed)};
        end
      end
    end else begin : gen_single_cycle_delay
      always_ff @(posedge clk_i or negedge rst_ni) begin
        if (!rst_ni) begin
          reg_cfg_shadow_updated_q <= '0;
        end else begin
          reg_cfg_shadow_updated_q <= |{dbus_region_cfg_shadow_changed,
                                        ibus_region_cfg_shadow_changed};
        end
      end
    end

    // Enable the lockstep comparison if no change in the register has been observed.
    assign tlul_lockstep_cmp_en = ~|reg_cfg_shadow_updated_q &
                                  ~|dbus_region_cfg_shadow_changed &
                                  ~|ibus_region_cfg_shadow_changed;

    // Tie off unused signals.
    logic unused_reg_cfg_signals;
    logic unused_reg2hw_shadow;
    assign unused_reg_cfg_signals = ^{unused_tl_win_h2d_shadow, unused_cfg_tl_d_shadow};

    assign unused_reg2hw_shadow = ^{reg2hw_shadow.alert_test, reg2hw_shadow.nmi_enable,
                                    reg2hw_shadow.nmi_state, reg2hw_shadow.rnd_data,
                                    reg2hw_shadow.sw_fatal_err, reg2hw_shadow.sw_recov_err,
% if cheriot_available:
                                    reg2hw_shadow.mcounteren_writable,
                                    reg2hw_shadow.cheriot_ena, reg2hw_shadow.cheriot_ena_bar,
                                    reg2hw_shadow.cheriot_lock};
% else:
                                    reg2hw_shadow.mcounteren_writable};
% endif

    /////////////////////////////////////////////////////////////////
    // Shadow Core Data Address Translation Unit and TL-UL Adapter //
    /////////////////////////////////////////////////////////////////
    // TL-UL output signals
    tl_h2d_t      tl_d_shadow_core;

    // Translated addresses.
    logic [31:0]  shadow_core_data_addr_trans;

    // Delayed signals.
    tl_d2h_t tl_d_fifo2ibex_delayed;
    tl_h2d_t tl_d_main_core_delayed;

    // Buffer the incoming TL-UL request from the main core to avoid synthesis optimizations.
    tl_d2h_t tl_d_fifo2ibex_buf;

    prim_buf #(
      .Width(TlD2HWidth)
    ) u_tl_d_fifo2ibex_buf (
      .in_i(tl_d_fifo2ibex),
      .out_o(tl_d_fifo2ibex_buf)
    );

    // Delay the main core TL-UL input and outputs.
    if (LockstepOffset > 1) begin : gen_tl_d_multi_cycle_delay
      tl_h2d_t tl_d_main_core_q [LockstepOffset];
      tl_d2h_t tl_d_fifo2ibex_q [LockstepOffset];

      assign tl_d_main_core_delayed = tl_d_main_core_q[0];
      assign tl_d_fifo2ibex_delayed = tl_d_fifo2ibex_q[0];

      always_ff @(posedge clk_i or negedge rst_ni) begin
        if (!rst_ni) begin
          for (int unsigned i = 0; i < LockstepOffset; i++) begin
            tl_d_main_core_q[i] <= tl_h2d_t'('0);
            tl_d_fifo2ibex_q[i] <= tl_d2h_t'('0);
          end
        end else begin
          for (int unsigned i = 0; i < LockstepOffset - 1; i++) begin
            tl_d_main_core_q[i] <= tl_d_main_core_q[i+1];
            tl_d_fifo2ibex_q[i] <= tl_d_fifo2ibex_q[i+1];
          end
          tl_d_main_core_q[LockstepOffset-1] <= tl_d_ibex2fifo_main_core;
          tl_d_fifo2ibex_q[LockstepOffset-1] <= tl_d_fifo2ibex_buf;
        end
      end
    end else begin : gen_tl_d_single_cycle_delay
      tl_h2d_t tl_d_main_core_q;
      tl_d2h_t tl_d_fifo2ibex_q;

      assign tl_d_main_core_delayed = tl_d_main_core_q;
      assign tl_d_fifo2ibex_delayed = tl_d_fifo2ibex_q;

      always_ff @(posedge clk_i or negedge rst_ni) begin
        if (!rst_ni) begin
          tl_d_main_core_q <= tl_h2d_t'('0);
          tl_d_fifo2ibex_q <= tl_d2h_t'('0);
        end else begin
          tl_d_main_core_q <= tl_d_ibex2fifo_main_core;
          tl_d_fifo2ibex_q <= tl_d_fifo2ibex_buf;
        end
      end
    end

    rv_core_ibex_addr_trans #(
      .AddrWidth    (32),
      .NumRegions   (NumRegions)
    ) u_dbus_trans_shadow_core (
      .clk_i,
      .rst_ni       (addr_trans_rst_ni),
      .region_cfg_i (dbus_region_cfg_shadow),
      .addr_i       (shadow_core_data_addr),
      .addr_o       (shadow_core_data_addr_trans)
    );

    logic unused_shadow_core_valid, unused_shadow_core_gnt;
    logic unused_shadow_core_err, unused_shadow_core_intg_err;
    logic [31:0] unused_shadow_core_rdata;
    logic [6:0]  unused_shadow_core_rdata_intg;

    tlul_adapter_host #(
      .MAX_REQS(2),
      .EnableDataIntgGen(~SecureIbex)
    ) tl_adapter_host_d_ibex_shadow_core  (
      .clk_i,
      .rst_ni,
      .req_i        (shadow_core_data_req),
      .instr_type_i (prim_mubi_pkg::MuBi4False),
      .gnt_o        (unused_shadow_core_gnt),
      .addr_i       (shadow_core_data_addr_trans),
      .we_i         (shadow_core_data_we),
      .wdata_i      (shadow_core_data_wdata),
      .wdata_intg_i (shadow_core_data_wdata_intg),
      .be_i         (shadow_core_data_be),
      .user_rsvd_i  (TlulHostUserRsvdBits),
      .valid_o      (unused_shadow_core_valid),
      .rdata_o      (unused_shadow_core_rdata),
      .rdata_intg_o (unused_shadow_core_rdata_intg),
      .err_o        (unused_shadow_core_err),
      .intg_err_o   (unused_shadow_core_intg_err),
      .tl_o         (tl_d_shadow_core),
      .tl_i         (tl_d_fifo2ibex_delayed)
    );

    // Compare the main and shadow core TL-UL outputs.
    assign alert_rv_d_tlul_comparison =
      ((core_lockstep_cmp_en != ibex_pkg::IbexMuBiOff) &
       (tlul_lockstep_cmp_en == 1'b1) &
       (tl_d_main_core_delayed != tl_d_shadow_core));

    // Tie off unused signals.
    logic unused_tlul_d_signals;
    assign unused_tlul_d_signals = ^{unused_shadow_core_rdata_intg, unused_shadow_core_rdata,
                                     unused_shadow_core_err, unused_shadow_core_intg_err,
                                     unused_shadow_core_valid, unused_shadow_core_gnt};

    ////////////////////////////////////////////////////////////////////////
    // Shadow Core Instruction Address Translation Unit and TL-UL Adapter //
    ////////////////////////////////////////////////////////////////////////

    // Shadow core instruction interface (internal)
    logic        shadow_core_instr_gnt, shadow_core_instr_gnt_ibex;
    logic        shadow_core_instr_req_q;
    logic [31:0] shadow_core_instr_addr_q;
    logic [31:0] shadow_core_instr_addr_trans;

    // TL-UL output signals
    tl_h2d_t tl_i_shadow_core;

    // Buffer the incoming TL-UL request from the main core to avoid synthesis optimizations.
    tl_d2h_t tl_i_fifo2ibex_buf;

    // Delayed signals.
    tl_d2h_t tl_i_fifo2ibex_delayed;
    tl_h2d_t tl_i_main_core_delayed;

    prim_buf #(
      .Width(TlD2HWidth)
    ) u_tl_i_fifo2ibex_buf (
      .in_i(tl_i_fifo2ibex),
      .out_o(tl_i_fifo2ibex_buf)
    );

    // Add an optional pipeline stage between Ibex and the address translation
    if (InstructionPipeline) begin : gen_instr_req_pipe_lockstep
      // Request is granted for Ibex if the pipeline's request is granted or if the pipeline
      // is empty
      assign shadow_core_instr_gnt_ibex = shadow_core_instr_gnt || !shadow_core_instr_req_q;
      always_ff @(posedge clk_i or negedge rst_ni) begin
        if (!rst_ni) begin
          shadow_core_instr_req_q  <= 1'b0;
          shadow_core_instr_addr_q <= 32'h0;
        end else if (shadow_core_instr_gnt_ibex) begin
          // The request is captured if the pipeline's request is granted or if the pipeline
          // is empty
          shadow_core_instr_req_q  <= shadow_core_instr_req;
          // Only capture the address if the request is valid
          if (shadow_core_instr_req) begin
            shadow_core_instr_addr_q <= shadow_core_instr_addr;
          end
        end
      end
    end else begin : gen_no_instr_req_pipe_lockstep
      assign shadow_core_instr_req_q = shadow_core_instr_req;
      assign shadow_core_instr_addr_q = shadow_core_instr_addr;
      assign shadow_core_instr_gnt_ibex = shadow_core_instr_gnt;

      // Tie off unused signal.
      logic unused_instr_gnt_signal;
      assign unused_instr_gnt_signal = shadow_core_instr_gnt_ibex;
    end

    // Delay the main core TL-UL input and outputs.
    if (LockstepOffset > 1) begin : gen_tl_i_multi_cycle_delay
      tl_h2d_t tl_i_main_core_q [LockstepOffset];
      tl_d2h_t tl_i_fifo2ibex_q [LockstepOffset];

      assign tl_i_main_core_delayed = tl_i_main_core_q[0];
      assign tl_i_fifo2ibex_delayed = tl_i_fifo2ibex_q[0];

      always_ff @(posedge clk_i or negedge rst_ni) begin
        if (!rst_ni) begin
          for (int unsigned i = 0; i < LockstepOffset; i++) begin
            tl_i_main_core_q[i] <= tl_h2d_t'('0);
            tl_i_fifo2ibex_q[i] <= tl_d2h_t'('0);
          end
        end else begin
          for (int unsigned i = 0; i < LockstepOffset - 1; i++) begin
            tl_i_main_core_q[i] <= tl_i_main_core_q[i+1];
            tl_i_fifo2ibex_q[i] <= tl_i_fifo2ibex_q[i+1];
          end
          tl_i_main_core_q[LockstepOffset-1] <= tl_i_ibex2fifo;
          tl_i_fifo2ibex_q[LockstepOffset-1] <= tl_i_fifo2ibex_buf;
        end
      end
    end else begin : gen_tl_i_single_cycle_delay
      tl_h2d_t tl_i_main_core_q;
      tl_d2h_t tl_i_fifo2ibex_q;

      assign tl_i_main_core_delayed = tl_i_main_core_q;
      assign tl_i_fifo2ibex_delayed = tl_i_fifo2ibex_q;

      always_ff @(posedge clk_i or negedge rst_ni) begin
        if (!rst_ni) begin
          tl_i_main_core_q <= tl_h2d_t'('0);
          tl_i_fifo2ibex_q <= tl_d2h_t'('0);
        end else begin
          tl_i_main_core_q <= tl_i_ibex2fifo;
          tl_i_fifo2ibex_q <= tl_i_fifo2ibex_buf;
        end
      end
    end

    rv_core_ibex_addr_trans #(
      .AddrWidth    (32),
      .NumRegions   (NumRegions)
    ) u_ibus_trans_shadow_core (
      .clk_i,
      .rst_ni       (addr_trans_rst_ni),
      .region_cfg_i (ibus_region_cfg_shadow),
      .addr_i       (shadow_core_instr_addr_q),
      .addr_o       (shadow_core_instr_addr_trans)
    );

    logic unused_shadow_core_instr_rvalid;
    logic unused_shadow_core_instr_err, unused_shadow_core_ibus_intg_err;
    logic [31:0] unused_shadow_core_instr_rdata;
    logic [6:0]  unused_shadow_core_instr_rdata_intg;

    tlul_adapter_host #(
      .MAX_REQS(NumOutstandingReqs),
      // if secure ibex is not set, data integrity is not generated
      // from ibex, therefore generate it in the gasket instead.
      .EnableDataIntgGen(~SecureIbex)
    ) tl_adapter_host_i_ibex_shadow_core (
      .clk_i,
      .rst_ni,
      .req_i        (shadow_core_instr_req_q),
      .instr_type_i (prim_mubi_pkg::MuBi4True),
      .gnt_o        (shadow_core_instr_gnt),
      .addr_i       (shadow_core_instr_addr_trans),
      .we_i         (1'b0),
      .wdata_i      (32'b0),
      .wdata_intg_i (instr_wdata_intg),
      .be_i         (4'hF),
      .user_rsvd_i  (TlulHostUserRsvdBits),
      .valid_o      (unused_shadow_core_instr_rvalid),
      .rdata_o      (unused_shadow_core_instr_rdata),
      .rdata_intg_o (unused_shadow_core_instr_rdata_intg),
      .err_o        (unused_shadow_core_instr_err),
      .intg_err_o   (unused_shadow_core_ibus_intg_err),
      .tl_o         (tl_i_shadow_core),
      .tl_i         (tl_i_fifo2ibex_delayed)
    );

    // Compare the main and shadow core TL-UL outputs.
    assign alert_rv_i_tlul_comparison =
      ((core_lockstep_cmp_en != ibex_pkg::IbexMuBiOff) &
       (tlul_lockstep_cmp_en == 1'b1) &
       (tl_i_main_core_delayed != tl_i_shadow_core));

    // Tie off unused signals.
    logic unused_tlul_i_signals;
    assign unused_tlul_i_signals = ^{unused_shadow_core_instr_rvalid,
                                     unused_shadow_core_instr_rdata,
                                     unused_shadow_core_instr_rdata_intg,
                                     unused_shadow_core_instr_err,
                                     unused_shadow_core_ibus_intg_err};
% if cheriot_available:

    /////////////////////////////////////////////////////////
    // Shadow Core Revocation Bitmap (revbm) TL-UL Adapter //
    /////////////////////////////////////////////////////////

    // TL-UL output signals
    tl_h2d_t tl_revbm_shadow_core;

    // Buffer the incoming TL-UL response from the main core to avoid synthesis optimizations.
    tl_d2h_t tl_revbm_fifo2ibex_buf;

    // Delayed signals.
    tl_d2h_t tl_revbm_fifo2ibex_delayed;
    tl_h2d_t tl_revbm_main_core_delayed;

    prim_buf #(
      .Width(TlD2HWidth)
    ) u_tl_revbm_fifo2ibex_buf (
      .in_i(tl_revbm_fifo2ibex),
      .out_o(tl_revbm_fifo2ibex_buf)
    );

    // Delay the main core TL-UL input and outputs.
    if (LockstepOffset > 1) begin : gen_tl_revbm_multi_cycle_delay
      tl_h2d_t tl_revbm_main_core_q [LockstepOffset];
      tl_d2h_t tl_revbm_fifo2ibex_q [LockstepOffset];

      assign tl_revbm_main_core_delayed = tl_revbm_main_core_q[0];
      assign tl_revbm_fifo2ibex_delayed = tl_revbm_fifo2ibex_q[0];

      always_ff @(posedge clk_i or negedge rst_ni) begin
        if (!rst_ni) begin
          for (int unsigned i = 0; i < LockstepOffset; i++) begin
            tl_revbm_main_core_q[i] <= tl_h2d_t'('0);
            tl_revbm_fifo2ibex_q[i] <= tl_d2h_t'('0);
          end
        end else begin
          for (int unsigned i = 0; i < LockstepOffset - 1; i++) begin
            tl_revbm_main_core_q[i] <= tl_revbm_main_core_q[i+1];
            tl_revbm_fifo2ibex_q[i] <= tl_revbm_fifo2ibex_q[i+1];
          end
          tl_revbm_main_core_q[LockstepOffset-1] <= tl_revbm_ibex2fifo;
          tl_revbm_fifo2ibex_q[LockstepOffset-1] <= tl_revbm_fifo2ibex_buf;
        end
      end
    end else begin : gen_tl_revbm_single_cycle_delay
      tl_h2d_t tl_revbm_main_core_q;
      tl_d2h_t tl_revbm_fifo2ibex_q;

      assign tl_revbm_main_core_delayed = tl_revbm_main_core_q;
      assign tl_revbm_fifo2ibex_delayed = tl_revbm_fifo2ibex_q;

      always_ff @(posedge clk_i or negedge rst_ni) begin
        if (!rst_ni) begin
          tl_revbm_main_core_q <= tl_h2d_t'('0);
          tl_revbm_fifo2ibex_q <= tl_d2h_t'('0);
        end else begin
          tl_revbm_main_core_q <= tl_revbm_ibex2fifo;
          tl_revbm_fifo2ibex_q <= tl_revbm_fifo2ibex_buf;
        end
      end
    end

    logic unused_shadow_core_revbm_rvalid, unused_shadow_core_revbm_gnt;
    logic unused_shadow_core_revbm_err, unused_shadow_core_revbmbus_intg_err;
    logic [31:0] unused_shadow_core_revbm_rdata;
    logic [6:0]  unused_shadow_core_revbm_rdata_intg;

    tlul_adapter_host #(
      .MAX_REQS(NumOutstandingReqs),
      // if secure ibex is not set, data integrity is not generated
      // from ibex, therefore generate it in the gasket instead.
      .EnableDataIntgGen(~SecureIbex)
    ) tl_adapter_host_revbm_ibex_shadow_core (
      .clk_i,
      .rst_ni,
      .req_i        (shadow_core_revbm_req),
      .instr_type_i (prim_mubi_pkg::MuBi4False),
      .gnt_o        (unused_shadow_core_revbm_gnt),
      .addr_i       (shadow_core_revbm_addr),
      .we_i         (1'b0),
      .wdata_i      (32'b0),
      .wdata_intg_i (revbm_wdata_intg),
      .be_i         (4'hF),
      .user_rsvd_i  (TlulHostUserRsvdBits),
      .valid_o      (unused_shadow_core_revbm_rvalid),
      .rdata_o      (unused_shadow_core_revbm_rdata),
      .rdata_intg_o (unused_shadow_core_revbm_rdata_intg),
      .err_o        (unused_shadow_core_revbm_err),
      .intg_err_o   (unused_shadow_core_revbmbus_intg_err),
      .tl_o         (tl_revbm_shadow_core),
      .tl_i         (tl_revbm_fifo2ibex_delayed)
    );

    // Compare the main and shadow core TL-UL outputs. The revocation bitmap interface has no
    // address translation, so the comparison does not pause on region configuration updates.
    assign alert_rv_revbm_tlul_comparison =
      ((core_lockstep_cmp_en != ibex_pkg::IbexMuBiOff) &
       (tl_revbm_main_core_delayed != tl_revbm_shadow_core));

    // Tie off unused signals.
    logic unused_tlul_revbm_signals;
    assign unused_tlul_revbm_signals = ^{unused_shadow_core_revbm_rvalid,
                                         unused_shadow_core_revbm_gnt,
                                         unused_shadow_core_revbm_rdata,
                                         unused_shadow_core_revbm_rdata_intg,
                                         unused_shadow_core_revbm_err,
                                         unused_shadow_core_revbmbus_intg_err};
% endif
  end else begin : gen_no_tlul_lockstep
    assign alert_rv_d_tlul_comparison = 1'b0;
    assign alert_rv_i_tlul_comparison = 1'b0;
% if cheriot_available:
    assign alert_rv_revbm_tlul_comparison = 1'b0;
% endif
    assign cfg_reg_intg_err_shadow = 1'b0;
  end

  /////////////////////////////////////
  // The carved out space is for DV emulation purposes only
  /////////////////////////////////////

  logic [TlH2DWidth-1:0] tl_win_h2d_int;
  logic [TlD2HWidth-1:0] tl_win_d2h_int;
  tl_d2h_t tl_win_d2h_err_rsp;

  prim_buf #(
    .Width(TlH2DWidth)
  ) u_tlul_req_buf (
    .in_i(tl_win_h2d),
    .out_o(tl_win_h2d_int)
  );

  prim_buf #(
    .Width(TlD2HWidth)
  ) u_tlul_rsp_buf (
    .in_i(tl_win_d2h_err_rsp),
    .out_o(tl_win_d2h_int)
  );

  // Interception point for connecting simulation SRAM by disconnecting the tl_d output. The
  // disconnection is done only if `SYNTHESIS is NOT defined AND `RV_CORE_IBEX_SIM_SRAM is
  // defined.
  // This define is used only for verilator as verilator does not support forces.
`ifdef RV_CORE_IBEX_SIM_SRAM
`ifdef SYNTHESIS
  // Induce a compilation error by instantiating a non-existent module.
  illegal_preprocessor_branch_taken u_illegal_preprocessor_branch_taken();
`endif
`else
  assign tl_win_d2h = tl_d2h_t'(tl_win_d2h_int);
`endif

  tlul_err_resp u_sim_win_rsp (
    .clk_i,
    .rst_ni,
    .tl_h_i(tl_h2d_t'(tl_win_h2d_int)),
    .tl_h_o(tl_win_d2h_err_rsp)
  );

  `ASSERT_INIT(ICacheNWaysCorrect_A, ICacheNWays == ibex_pkg::IC_NUM_WAYS)

  // X checks for top-level outputs
  `ASSERT_KNOWN(RstCpuNOKnown_A, rst_cpu_n_o)
  `ASSERT_KNOWN(RamCfgIcacheTagOKnown_A, ram_cfg_icache_tag_o)
  `ASSERT_KNOWN(RamCfgIcacheDataOKnown_A, ram_cfg_icache_data_o)
% if cheriot_available:
  `ASSERT_KNOWN(CheriotEnaOKnown_A, cheriot_ena_o)
  `ASSERT_KNOWN(CheriotEnaMemsysOKnown_A, cheriot_ena_memsys_o)
  `ASSERT_KNOWN(CheriotEnaMemsysShadowOKnown_A, cheriot_ena_memsys_shadow_o)
  `ASSERT_KNOWN(CheriotEnaCmpOKnown_A, cheriot_ena_cmp_o)
% endif
  `ASSERT_KNOWN(CoreiTlHAValidKnown_A, corei_tl_h_o.a_valid)
  `ASSERT_KNOWN(CoreiTlHDReadyKnown_A, corei_tl_h_o.d_ready)
  `ASSERT_KNOWN(CoredTlHAValidKnown_A, cored_tl_h_o.a_valid)
  `ASSERT_KNOWN(CoredTlHDReadyKnown_A, cored_tl_h_o.d_ready)
% if cheriot_available:
  `ASSERT_KNOWN(CoredTagH2dOKnown_A, cored_tag_h2d_o)
  `ASSERT_KNOWN(CorerevbmTlAValidKnown_A, corerevbm_tl_o.a_valid)
  `ASSERT_KNOWN(CorerevbmTlDReadyKnown_A, corerevbm_tl_o.d_ready)
% endif
  `ASSERT_KNOWN(EscRxOKnown_A, esc_rx_o, clk_esc_i, !rst_esc_ni)
  `ASSERT_KNOWN(CrashDumpOKnown_A, crash_dump_o)
  `ASSERT_KNOWN(PwrmgrOKnown_A, pwrmgr_o)
  `ASSERT_KNOWN(CfgTlDAReadyKnown_A, cfg_tl_d_o.a_ready)
  `ASSERT_KNOWN(CfgTlDDValidKnown_A, cfg_tl_d_o.d_valid)
  `ASSERT_KNOWN(EdnOKnown_A, edn_o, clk_edn_i, !rst_edn_ni)
  `ASSERT_KNOWN(IcacheOtpKeyOKnown_A, icache_otp_key_o, clk_otp_i, !rst_otp_ni)
  `ASSERT_KNOWN(AlertTxOKnown_A, alert_tx_o)
% if racl_support:
  `ASSERT_KNOWN(RaclErrorValidKnown_A, racl_error_o.valid)
  `ASSERT_KNOWN_IF(RaclErrorPayloadKnown_A, racl_error_o, racl_error_o.valid)
% endif

  // Assertions for CPU enable
  // Allow 2 or 3 cycles for input to enable due to synchronizers
  `ASSERT(FpvSecCmIbexFetchEnable0_A,
      fatal_core_err
      |=>
      lc_ctrl_pkg::lc_tx_test_false_loose(fetch_enable))
  `ASSERT(FpvSecCmIbexFetchEnable1_A,
      lc_ctrl_pkg::lc_tx_test_false_loose(lc_cpu_en_i)
      |->
      ${"##"}[2:3] lc_ctrl_pkg::lc_tx_test_false_loose(fetch_enable))
  `ASSERT(FpvSecCmIbexFetchEnable2_A,
      lc_ctrl_pkg::lc_tx_test_false_loose(pwrmgr_cpu_en_i)
      |->
      ${"##"}[2:3] lc_ctrl_pkg::lc_tx_test_false_loose(fetch_enable))
  `ASSERT(FpvSecCmIbexFetchEnable3_A,
      lc_ctrl_pkg::lc_tx_test_true_strict(lc_cpu_en_i) &&
      lc_ctrl_pkg::lc_tx_test_true_strict(pwrmgr_cpu_en_i) ${"##"}1
      lc_ctrl_pkg::lc_tx_test_true_strict(local_fetch_enable_q) &&
      !fatal_core_err
      |=>
      ${"##"}[0:1] lc_ctrl_pkg::lc_tx_test_true_strict(fetch_enable))
  `ASSERT(FpvSecCmIbexFetchEnable3Rev_A,
      ${"##"}2 lc_ctrl_pkg::lc_tx_test_true_strict(fetch_enable)
      |->
      ($past(lc_ctrl_pkg::lc_tx_test_true_strict(lc_cpu_en_i), 2) ||
       $past(lc_ctrl_pkg::lc_tx_test_true_strict(lc_cpu_en_i), 3)) &&
      ($past(lc_ctrl_pkg::lc_tx_test_true_strict(pwrmgr_cpu_en_i), 2) ||
       $past(lc_ctrl_pkg::lc_tx_test_true_strict(pwrmgr_cpu_en_i), 3)) &&
      $past(!fatal_core_err))

  // Alert assertions for reg_we onehot check
  `ASSERT_PRIM_REG_WE_ONEHOT_ERROR_TRIGGER_ALERT(RegWeOnehotCheck_A, u_reg_cfg, alert_tx_o[2])
  if (SecureIbex) begin : gen_u_reg_cfg_shadow_assert
    `ASSERT_PRIM_REG_WE_ONEHOT_ERROR_TRIGGER_ALERT(RegWeOnehotCheckShdw_A,
        gen_tlul_lockstep.u_reg_cfg_shadow, alert_tx_o[2])
  end

`ifdef INC_ASSERT
  if (ICache && ICacheScramble) begin : gen_icache_scramble_asserts

    // Sample icache scramble key for use in assertions below.
    // pragma coverage off
    //VCS coverage off
    logic [ibex_pkg::SCRAMBLE_KEY_W-1:0] icache_otp_key_q;
    always_ff @(posedge clk_i, negedge rst_ni) begin
      if (!rst_ni) begin
        icache_otp_key_q <= '0;
      end else if (icache_otp_key_i.ack) begin
        icache_otp_key_q <= icache_otp_key_i.key;
      end
    end
    //VCS coverage on
    // pragma coverage on

    // Ensure that when a scramble key is received, it is correctly forwarded to the core.  The core
    // will then internally ensure that the key is correctly applied to the icache scrambled
    // memory primitives.
    `ASSERT(IbexIcacheScrambleKeyForwardedToCore_A,
            icache_otp_key_i.ack
            |-> ${"##"}[0:10] // upper bound is not exact, but it should not take more than 10 cycles
            u_core.scramble_key_valid_i && (u_core.scramble_key_i == icache_otp_key_q)
    )

    // Ensure that when a FENCE.I is executed, a new icache scramble key is requested.
    `ASSERT(IbexIcacheScrambleKeyRequestAfterFenceI_A,
        u_core.u_ibex_core.id_stage_i.instr_valid_i
        && u_core.u_ibex_core.id_stage_i.decoder_i.opcode == ibex_pkg::OPCODE_MISC_MEM
        && u_core.u_ibex_core.id_stage_i.decoder_i.instr[14:12] == 3'b001 // FENCE.I
        |-> ${"##"}[0:20] // upper bound is not exact, but it should not take more than a few cycles
        icache_otp_key_o.req
    )

  end

  `define ASSERT_IBEX_CORE_ERROR_TRIGGER_ALERT(__assert_name, __alert_name, _hier, __error_name)   ${"\\"}
    if (1) begin : g_``__error_name``_assert_signals                                               ${"\\"}
      logic __error_name;                                                                          ${"\\"}
      assign __error_name = u_core._hier``.__error_name;                                           ${"\\"}
                                                                                                   ${"\\"}
      logic unused_assert_connected;                                                               ${"\\"}
      `ASSERT_INIT_NET(AssertConnected_A, unused_assert_connected === 1'b1)                        ${"\\"}
    end                                                                                            ${"\\"}
    `ASSERT_ERROR_TRIGGER_ALERT(__assert_name, g_``__error_name``_assert_signals, __alert_name, 0, ${"\\"}
        30, // MAX_CYCLES_, use a large value as ibex clock is 4x faster than clk in alert_handler ${"\\"}
        __error_name)

  `ASSERT_IBEX_CORE_ERROR_TRIGGER_ALERT(IbexPcMismatchCheck_A, alert_tx_o[2],
      u_ibex_core.if_stage_i, pc_mismatch_alert_o)
  `ASSERT_IBEX_CORE_ERROR_TRIGGER_ALERT(IbexRfEccErrCheck_A, alert_tx_o[2], u_ibex_core,
      rf_ecc_err_comb)
  `ASSERT_IBEX_CORE_ERROR_TRIGGER_ALERT(IbexLoadRespIntgErrCheck_A, alert_tx_o[2], u_ibex_core,
      lsu_load_resp_intg_err)
  `ASSERT_IBEX_CORE_ERROR_TRIGGER_ALERT(IbexStoreRespIntgErrCheck_A, alert_tx_o[2], u_ibex_core,
      lsu_store_resp_intg_err)
  `ASSERT_IBEX_CORE_ERROR_TRIGGER_ALERT(IbexInstrIntgErrCheck_A, alert_tx_o[2], u_ibex_core,
      instr_intg_err)
  if (LockstepOffset > 1) begin: gen_lockstep_rst_cnt_assert
    `ASSERT_PRIM_COUNT_ERROR_TRIGGER_ALERT(IbexLockstepResetCountAlertCheck_A,
      u_core.gen_lockstep.u_ibex_lockstep.gen_reset_counter.u_rst_shadow_cnt, alert_tx_o[2])
  end
  `ASSERT_PRIM_FSM_ERROR_TRIGGER_ALERT(CoredTlLcGateFsm_A,
      u_tlul_lc_gate_cored.u_state_regs, alert_tx_o[2])

% if cheriot_available:
  `ASSERT_PRIM_FSM_ERROR_TRIGGER_ALERT(CheriotSwitchFsm_A,
      u_cheriot_switch.u_state_regs, alert_tx_o[2])

% endif
`endif // ifdef INC_ASSERT
endmodule
