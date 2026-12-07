// Copyright lowRISC contributors.
// Copyright 2018 ETH Zurich and University of Bologna, see also CREDITS.md.
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

`ifdef RISCV_FORMAL
  `define RVFI
`endif

`include "prim_assert.sv"

/**
 * Top level module of the ibex RISC-V core
 */
module ibex_top import ibex_pkg::*; import ibex_cheriot_pkg::*; #(
  parameter ibex_pkg::base_isa_e    BaseIsa                      = ibex_pkg::BaseIsaRV32I,
  parameter bit                     PMPEnable                    = 1'b0,
  parameter int unsigned            PMPGranularity               = 0,
  parameter int unsigned            PMPNumRegions                = 4,
  parameter int unsigned            MHPMCounterNum               = 0,
  parameter int unsigned            MHPMCounterWidth             = 40,
  parameter ibex_pkg::pmp_cfg_t     PMPRstCfg[PMP_MAX_REGIONS]   = ibex_pkg::PmpCfgRst,
  parameter logic [PMP_ADDR_MSB:0]  PMPRstAddr[PMP_MAX_REGIONS]  = ibex_pkg::PmpAddrRst,
  parameter ibex_pkg::pmp_mseccfg_t PMPRstMsecCfg                = ibex_pkg::PmpMseccfgRst,
  parameter int unsigned            CheriotRevBitmapAddrWidth    = 32'd11,
  parameter int unsigned            CheriotRevBitmapBaseAddr     = 32'h0,
  parameter bit                     RV32E                        = 1'b0,
  parameter rv32m_e                 RV32M                        = RV32MFast,
  parameter rv32b_e                 RV32B                        = RV32BNone,
  parameter rv32zc_e                RV32ZC                       = RV32ZcaZcbZcmp,
  parameter regfile_e               RegFile                      = RegFileFF,
  parameter bit                     BranchTargetALU              = 1'b0,
  parameter bit                     WritebackStage               = 1'b0,
  parameter bit                     ICache                       = 1'b0,
  parameter bit                     ICacheECC                    = 1'b0,
  parameter bit                     BranchPredictor              = 1'b0,
  parameter bit                     DbgTriggerEn                 = 1'b0,
  parameter int unsigned            DbgHwBreakNum                = 1,
  parameter bit                     SecureIbex                   = 1'b0,
  parameter int unsigned            LockstepOffset               = 1,
  parameter bit                     MemECC                       = SecureIbex,
  parameter int unsigned            MemDataWidth                 = MemECC ? 32 + 7 : 32,
  parameter bit                     ICacheScramble               = 1'b0,
  parameter int unsigned            ICacheScrNumPrinceRoundsHalf = 2,
  parameter bit                     ICacheTweakInfection         = SecureIbex,
  parameter lfsr_seed_t             RndCnstLfsrSeed              = RndCnstLfsrSeedDefault,
  parameter lfsr_perm_t             RndCnstLfsrPerm              = RndCnstLfsrPermDefault,
  parameter int unsigned            DmBaseAddr                   = 32'h1A110000,
  parameter int unsigned            DmAddrMask                   = 32'h00000FFF,
  parameter int unsigned            DmHaltAddr                   = 32'h1A110800,
  parameter int unsigned            DmExceptionAddr              = 32'h1A110808,
  // Default seed and nonce for scrambling
  parameter logic [SCRAMBLE_KEY_W-1:0]   RndCnstIbexKey          = RndCnstIbexKeyDefault,
  parameter logic [SCRAMBLE_NONCE_W-1:0] RndCnstIbexNonce        = RndCnstIbexNonceDefault,
  // mvendorid: encoding of manufacturer/provider
  // 0 indicates this field is not implemented. Ibex implementers may wish to set their
  // own JEDEC ID here.
  parameter logic [31:0]            CsrMvendorId                 = 32'b0,
  // mimpid: encoding of processor implementation version
  // 0 indicates this field is not implemented. Ibex implementers may wish to indicate an
  // RTL/netlist version here using their own unique encoding (e.g. 32 bits of the git hash of the
  // implemented commit).
  parameter logic [31:0]            CsrMimpId                    = 32'b0
) (
  // Clock and Reset
  input  logic                                                         clk_i,
  input  logic                                                         rst_ni,

  // enable all clock gates for testing
  input  logic                                                         test_en_i,
  input  prim_ram_1p_pkg::ram_1p_cfg_req_t [ibex_pkg::IC_NUM_WAYS-1:0] ram_cfg_icache_tag_i,
  output prim_ram_1p_pkg::ram_1p_cfg_rsp_t [ibex_pkg::IC_NUM_WAYS-1:0] ram_cfg_icache_tag_o,
  input  prim_ram_1p_pkg::ram_1p_cfg_req_t [ibex_pkg::IC_NUM_WAYS-1:0] ram_cfg_icache_data_i,
  output prim_ram_1p_pkg::ram_1p_cfg_rsp_t [ibex_pkg::IC_NUM_WAYS-1:0] ram_cfg_icache_data_o,

  input  ibex_mubi_t                                                   cheriot_enable_i,
  input  ibex_mubi_t                                                   cheriot_enable_shadow_i,
  input  ibex_mubi_t                                                   cheriot_enable_cmp_i,

  input  logic [31:0]                                                  hart_id_i,
  input  logic [31:0]                                                  boot_addr_i,

  input  logic [31:0]                                                  trvk_heap_base_addr_i,

  // Instruction memory interface
  output logic                                                         instr_req_o,
  input  logic                                                         instr_gnt_i,
  input  logic                                                         instr_rvalid_i,
  output logic [31:0]                                                  instr_addr_o,
  input  logic [31:0]                                                  instr_rdata_i,
  input  logic [6:0]                                                   instr_rdata_intg_i,
  input  logic                                                         instr_err_i,

  // Data memory interface
  output logic                                                         data_req_o,
  input  logic                                                         data_gnt_i,
  input  logic                                                         data_rvalid_i,
  output logic                                                         data_we_o,
  output logic [3:0]                                                   data_be_o,
  output logic [31:0]                                                  data_addr_o,
  output logic [31:0]                                                  data_wdata_o,
  output logic [6:0]                                                   data_wdata_intg_o,
  output ibex_mubi_t                                                   data_tag_o,
  input  logic [31:0]                                                  data_rdata_i,
  input  logic [6:0]                                                   data_rdata_intg_i,
  input  ibex_mubi_t                                                   data_tag_i,
  input  logic                                                         data_err_i,

  // TRVK revocation bitmap read interface
  output logic                                                         trvk_revbm_req_o,
  input  logic                                                         trvk_revbm_gnt_i,
  input  logic                                                         trvk_revbm_rvalid_i,
  output logic [31:0]                                                  trvk_revbm_addr_o,
  input  logic [31:0]                                                  trvk_revbm_rdata_i,
  input  logic [6:0]                                                   trvk_revbm_rdata_intg_i,
  input  logic                                                         trvk_revbm_err_i,

  // Interrupt inputs
  input  logic                                                         irq_software_i,
  input  logic                                                         irq_timer_i,
  input  logic                                                         irq_external_i,
  input  logic [14:0]                                                  irq_fast_i,
  // non-maskeable interrupt
  input  logic                                                         irq_nm_i,

  // Scrambling Interface
  input  logic                                                         scramble_key_valid_i,
  input  logic [SCRAMBLE_KEY_W-1:0]                                    scramble_key_i,
  input  logic [SCRAMBLE_NONCE_W-1:0]                                  scramble_nonce_i,
  output logic                                                         scramble_req_o,

  // Debug Interface
  input  logic                                                         debug_req_i,
  output crash_dump_t                                                  crash_dump_o,
  output logic                                                         double_fault_seen_o,

  // RISC-V Formal Interface
  // Does not comply with the coding standards of _i/_o suffixes, but follows
  // the convention of RISC-V Formal Interface Specification.
`ifdef RVFI
  output logic                                                        rvfi_valid,
  output logic [63:0]                                                 rvfi_order,
  output logic [31:0]                                                 rvfi_insn,
  output logic                                                        rvfi_trap,
  output logic                                                        rvfi_halt,
  output logic                                                        rvfi_intr,
  output logic [ 1:0]                                                 rvfi_mode,
  output logic [ 1:0]                                                 rvfi_ixl,
  output logic [ 4:0]                                                 rvfi_rs1_addr,
  output logic [ 4:0]                                                 rvfi_rs2_addr,
  output logic [ 4:0]                                                 rvfi_rs3_addr,
  output logic [31:0]                                                 rvfi_rs1_rdata,
  output logic [31:0]                                                 rvfi_rs2_rdata,
  output logic [31:0]                                                 rvfi_rs3_rdata,
  output cap_t                                                        rvfi_rs1_rcap,
  output cap_t                                                        rvfi_rs2_rcap,
  output cap_t                                                        rvfi_rd_wcap,
  output logic [ 4:0]                                                 rvfi_rd_addr,
  output logic [31:0]                                                 rvfi_rd_wdata,
  output logic [31:0]                                                 rvfi_pc_rdata,
  output logic [31:0]                                                 rvfi_pc_wdata,
  output logic [31:0]                                                 rvfi_mem_addr,
  output logic [ 3:0]                                                 rvfi_mem_rmask,
  output logic [ 3:0]                                                 rvfi_mem_wmask,
  output logic [31:0]                                                 rvfi_mem_rdata,
  output logic [31:0]                                                 rvfi_mem_wdata,
  output logic                                                        rvfi_mem_is_cap,
  output cap_t                                                        rvfi_mem_rcap,
  output cap_t                                                        rvfi_mem_wcap,
  output logic [31:0]                                                 rvfi_ext_pre_mip,
  output logic [31:0]                                                 rvfi_ext_post_mip,
  output logic                                                        rvfi_ext_nmi,
  output logic                                                        rvfi_ext_nmi_int,
  output logic                                                        rvfi_ext_nmip,
  output logic                                                        rvfi_ext_debug_req,
  output logic                                                        rvfi_ext_debug_mode,
  output logic                                                        rvfi_ext_rf_wr_suppress,
  output logic [63:0]                                                 rvfi_ext_mcycle,
  output logic [31:0]                                                 rvfi_ext_mhpmcounters [10],
  output logic [31:0]                                                 rvfi_ext_mhpmcountersh [10],
  output logic                                                        rvfi_ext_ic_scr_key_valid,
  output logic                                                        rvfi_ext_irq_valid,
  output logic                                                        rvfi_ext_expanded_insn_valid,
  output logic [15:0]                                                 rvfi_ext_expanded_insn,
  output logic                                                        rvfi_ext_expanded_insn_last,
`endif

  // CPU Control Signals
  input  ibex_mubi_t                                                  fetch_enable_i,
  input  ibex_mubi_t                                                  mcounteren_writable_i,
  output logic                                                        alert_minor_o,
  output logic                                                        alert_major_internal_o,
  output logic                                                        alert_major_bus_o,
  output logic                                                        core_sleep_o,

  // DFT bypass controls
  input logic                                                         scan_rst_ni,

  // Lockstep signals
  output ibex_mubi_t                                                  lockstep_cmp_en_o,

  // Shadow core data interface outputs
  output logic                                                        data_req_shadow_o,
  output logic                                                        data_we_shadow_o,
  output logic [3:0]                                                  data_be_shadow_o,
  output logic [31:0]                                                 data_addr_shadow_o,
  output logic [31:0]                                                 data_wdata_shadow_o,
  output logic [6:0]                                                  data_wdata_intg_shadow_o,

  // Shadow core instruction interface outputs
  output logic                                                        instr_req_shadow_o,
  output logic [31:0]                                                 instr_addr_shadow_o,

  // Shadow TRVK revocation bitmap interface outputs
  output logic                                                        trvk_revbm_req_shadow_o,
  output logic [31:0]                                                 trvk_revbm_addr_shadow_o
);

  localparam bit          Lockstep              = SecureIbex;
  localparam bit          ResetAll              = Lockstep;
  localparam bit          DummyInstructions     = SecureIbex;
  localparam bit          RegFileECC            = 1'b0;
  localparam bit          RegFileLockstepECC    = Lockstep;
  localparam int unsigned RegFileDataWidth      = 32;
  localparam int unsigned RegFileDataEccWidth   = 32 + 7;
  localparam int unsigned RegFileCapEccWidth    = REGCAP_W + 7;
  // Icache parameters
  localparam int unsigned BusSizeECC        = ICacheECC ? (BUS_SIZE + IC_DATA_ECC_SIZE) :
                                                           BUS_SIZE;
  localparam int unsigned LineSizeECC       = BusSizeECC * IC_LINE_BEATS;
  localparam int unsigned TagSizeECC        = ICacheECC ? (IC_TAG_SIZE + IC_TAG_ECC_SIZE) :
                                                           IC_TAG_SIZE;
  // Scrambling Parameter
  localparam int unsigned NumAddrScrRounds  = ICacheScramble ? 2 : 0;

  // Ibex can have a maximum of 2 accesses outstanding on the DSide. This is because it does not
  // speculative data accesses so the only requests that can be in flight must relate to a single
  // ongoing load or store instruction. Due to unaligned access support a single load or store can
  // generate 2 accesses.
  localparam int unsigned MaxOutstandingDSideAccesses = 2;

  // Clock signals
  logic                        clk;
  ibex_mubi_t                  core_busy_d, core_busy_q;
  logic                        clock_en;
  logic                        clock_gate_err;
  ibex_mubi_t                  core_busy_buf;
  logic                        debug_req_buf;
  logic                        irq_pending_buf;
  logic                        irq_nm_buf;
  logic                        irq_pending;
  // Core <-> Register file signals
  logic                        dummy_instr_id;
  logic                        dummy_instr_wb;
  logic [4:0]                  rf_raddr_a;
  logic [4:0]                  rf_raddr_b;
  logic [4:0]                  rf_waddr_wb;
  logic                        rf_we_wb;
  logic [RegFileDataWidth-1:0] rf_wdata_wb;
  logic [RegFileDataWidth-1:0] rf_rdata_a;
  logic [RegFileDataWidth-1:0] rf_rdata_b;
  logic [REGCAP_W-1:0]         rf_rcap_a, rf_rcap_b, rf_wcap;

  // Combined data and integrity for data and instruction busses
  logic [MemDataWidth-1:0]     data_wdata_core;
  logic [MemDataWidth-1:0]     data_rdata_core;
  logic [MemDataWidth-1:0]     instr_rdata_core;

  // Core <-> TRVK connection
  logic        trvk_req;
  logic        trvk_gnt;
  logic        trvk_rvalid;
  logic        trvk_we;
  logic [3:0]  trvk_be;
  logic [31:0] trvk_addr;
  logic [31:0] trvk_wdata;
  logic [6:0]  trvk_wdata_intg;
  logic        trvk_wtag;
  logic [31:0] trvk_rdata;
  logic [6:0]  trvk_rdata_intg;
  logic        trvk_rtag;
  logic        trvk_err;
  logic        trvk_revbm_data_intg_error;
  logic        trvk_revbm_device_error;

  // Core <-> RAMs signals
  logic [IC_NUM_WAYS-1:0]      ic_tag_req;
  logic                        ic_tag_write;
  logic [IC_INDEX_W-1:0]       ic_tag_addr;
  logic [TagSizeECC-1:0]       ic_tag_wdata;
  logic [TagSizeECC-1:0]       ic_tag_rdata [IC_NUM_WAYS];
  logic [IC_NUM_WAYS-1:0]      ic_data_req;
  logic                        ic_data_write;
  logic [IC_INDEX_W-1:0]       ic_data_addr;
  logic [LineSizeECC-1:0]      ic_data_wdata;
  logic [LineSizeECC-1:0]      ic_data_rdata [IC_NUM_WAYS];
  logic                        ic_scr_key_req;
  // Alert signals
  logic                        core_alert_major_internal, core_alert_major_bus, core_alert_minor;
  logic                        lockstep_alert_major_internal, lockstep_alert_major_bus;
  logic                        lockstep_alert_minor;
  // Scramble signals
  logic [SCRAMBLE_KEY_W-1:0]   scramble_key_q;
  logic [SCRAMBLE_NONCE_W-1:0] scramble_nonce_q;
  logic                        scramble_key_valid_d, scramble_key_valid_q;
  logic                        scramble_req_d, scramble_req_q;

  ibex_mubi_t                  fetch_enable_buf;
  ibex_mubi_t                  mcounteren_writable_buf;

  /////////////////////
  // Main clock gate //
  /////////////////////

  if (SecureIbex) begin : g_clock_en_secure
    // For secure Ibex core_busy_q must be a specific multi-bit pattern to enable the clock.
    prim_flop #(
      .Width($bits(ibex_mubi_t)),
      .ResetValue(IbexMuBiOff)
    ) u_prim_core_busy_flop (
      .clk_i (clk_i),
      .rst_ni(rst_ni),
      .d_i   (core_busy_d),
      .q_o   (core_busy_q)
    );
    assign clock_en = (core_busy_q != IbexMuBiOff) | debug_req_i | irq_pending | irq_nm_i;

    // Clock gate check. Faulting the clock enable logic, core_busy_q, or the clock gate stops
    // the main and shadow core. To detect such attacks, introduce a redundant clock enable signal
    // (clock_en_chk). In addition, monitor the gated clock signal and check, whether it was
    // enabled when we are expecting it.

    ibex_mubi_t core_busy_chk_q;
    logic       clock_en_chk;

    prim_flop #(
      .Width($bits(ibex_mubi_t)),
      .ResetValue(IbexMuBiOff)
    ) u_prim_core_busy_chk_flop (
      .clk_i (clk_i),
      .rst_ni(rst_ni),
      .d_i   (core_busy_buf),
      .q_o   (core_busy_chk_q)
    );

    // The redundant clock enable signal. Use the buffered signal to avoid synthesis optimizations.
    assign clock_en_chk = (core_busy_chk_q != IbexMuBiOff) | debug_req_buf | irq_pending_buf |
                          irq_nm_buf;

    // If the gated clock (clk) stops, clk_toggle_q will keep its value.
    logic clk_toggle_q;
    always_ff @(posedge clk or negedge rst_ni) begin
      if (!rst_ni) begin
        clk_toggle_q <= 1'b0;
      end else begin
        clk_toggle_q <= ~clk_toggle_q;
      end
    end

    // Sample clk_toggle_q and clock_en_chk with the ungated clock (clk_i).
    logic clk_toggle_prev_q;
    logic clock_en_chk_q;

    always_ff @(posedge clk_i or negedge rst_ni) begin
      if (!rst_ni) begin
        clk_toggle_prev_q <= 1'b0;
        clock_en_chk_q    <= 1'b0;
      end else begin
        clk_toggle_prev_q <= clk_toggle_q;
        clock_en_chk_q    <= clock_en_chk;
      end
    end

    // Check if the previous clock cycle was correct. It is correct, when both, redundant clock
    // enable signals (clock_en and clock_en_chk) agree that the clock is either gated or not
    // gated.
    assign clock_gate_err = clock_en_chk_q & (clk_toggle_q == clk_toggle_prev_q);
  end else begin : g_clock_en_non_secure
    // For non secure Ibex only the bottom bit of core_busy_q is considered. Other FFs can be
    // optimized away during synthesis.
    always_ff @(posedge clk_i or negedge rst_ni) begin
      if (!rst_ni) begin
        core_busy_q <= IbexMuBiOff;
      end else begin
        core_busy_q <= core_busy_d;
      end
    end
    assign clock_en = core_busy_q[0] | debug_req_i | irq_pending | irq_nm_i;

    // No clock gate check for non secure Ibex.
    assign clock_gate_err = 1'b0;

    logic unused_core_busy;
    assign unused_core_busy = ^{core_busy_q[$bits(ibex_mubi_t)-1:1], core_busy_buf, debug_req_buf,
                                irq_pending_buf, irq_nm_buf};
  end

  assign core_sleep_o = ~clock_en;

  prim_clock_gating core_clock_gate_i (
    .clk_i    (clk_i),
    .en_i     (clock_en),
    .test_en_i(test_en_i),
    .clk_o    (clk)
  );

  ////////////////////////
  // Core instantiation //
  ////////////////////////

  // Buffer security critical signals to prevent synthesis optimisation removing them
  prim_buf #(.Width($bits(ibex_mubi_t))) u_fetch_enable_buf (
    .in_i (fetch_enable_i),
    .out_o(fetch_enable_buf)
  );

  prim_buf #(.Width($bits(ibex_mubi_t))) u_mcounteren_writable_buf (
    .in_i (mcounteren_writable_i),
    .out_o(mcounteren_writable_buf)
  );

  // CHERIoT enable of the core and its register file, driven in the lockstep section below
  // (IbexMuBiOff without CHERIoT)
  ibex_mubi_t cheriot_enable_core;
  ibex_mubi_t cheriot_enable_rf;

  // ibex_core takes integrity and data bits together. Combine the separate integrity and data
  // inputs here.
  assign data_rdata_core[31:0] = trvk_rdata;
  assign instr_rdata_core[31:0] = instr_rdata_i;

  if (MemECC) begin : gen_mem_rdata_ecc
    assign data_rdata_core[MemDataWidth-1:32] = trvk_rdata_intg;
    assign instr_rdata_core[MemDataWidth-1:32] = instr_rdata_intg_i;
  end else begin : gen_non_mem_rdata_ecc
    logic unused_intg;

    assign unused_intg = ^{instr_rdata_intg_i, trvk_rdata_intg};
  end

  ibex_core #(
    .PMPEnable            (PMPEnable),
    .PMPGranularity       (PMPGranularity),
    .PMPNumRegions        (PMPNumRegions),
    .PMPRstCfg            (PMPRstCfg),
    .PMPRstAddr           (PMPRstAddr),
    .PMPRstMsecCfg        (PMPRstMsecCfg),
    .MHPMCounterNum       (MHPMCounterNum),
    .MHPMCounterWidth     (MHPMCounterWidth),
    .RV32E                (RV32E),
    .RV32M                (RV32M),
    .RV32B                (RV32B),
    .RV32ZC               (RV32ZC),
    .BranchTargetALU      (BranchTargetALU),
    .ICache               (ICache),
    .ICacheECC            (ICacheECC),
    .ICacheTweakInfection (ICacheTweakInfection),
    .BusSizeECC           (BusSizeECC),
    .TagSizeECC           (TagSizeECC),
    .LineSizeECC          (LineSizeECC),
    .BranchPredictor      (BranchPredictor),
    .DbgTriggerEn         (DbgTriggerEn),
    .DbgHwBreakNum        (DbgHwBreakNum),
    .WritebackStage       (WritebackStage),
    .ResetAll             (ResetAll),
    .RndCnstLfsrSeed      (RndCnstLfsrSeed),
    .RndCnstLfsrPerm      (RndCnstLfsrPerm),
    .SecureIbex           (SecureIbex),
    .DummyInstructions    (DummyInstructions),
    .RegFileECC           (RegFileECC),
    .RegFileDataWidth     (RegFileDataWidth),
    .RegFileCapEccWidth   (REGCAP_W),
    .MemECC               (MemECC),
    .MemDataWidth         (MemDataWidth),
    .DmBaseAddr           (DmBaseAddr),
    .DmAddrMask           (DmAddrMask),
    .DmHaltAddr           (DmHaltAddr),
    .DmExceptionAddr      (DmExceptionAddr),
    .CsrMvendorId         (CsrMvendorId),
    .CsrMimpId            (CsrMimpId),
    .BaseIsa              (BaseIsa)
  ) u_ibex_core (
    .clk_i(clk),
    .rst_ni,

    .hart_id_i,
    .boot_addr_i,
    .cheriot_enable_i(cheriot_enable_core),

    .instr_req_o,
    .instr_gnt_i,
    .instr_rvalid_i,
    .instr_addr_o,
    .instr_rdata_i(instr_rdata_core),
    .instr_err_i,

    .data_req_o   (trvk_req),
    .data_gnt_i   (trvk_gnt),
    .data_rvalid_i(trvk_rvalid),
    .data_we_o    (trvk_we),
    .data_be_o    (trvk_be),
    .data_addr_o  (trvk_addr),
    .data_wdata_o (data_wdata_core),
    .data_tag_o   (trvk_wtag),
    .data_rdata_i (data_rdata_core),
    .data_tag_i   (trvk_rtag),
    .data_err_i   (trvk_err),

    .dummy_instr_id_o (dummy_instr_id),
    .dummy_instr_wb_o (dummy_instr_wb),
    .rf_raddr_a_o     (rf_raddr_a),
    .rf_raddr_b_o     (rf_raddr_b),
    .rf_waddr_wb_o    (rf_waddr_wb),
    .rf_we_wb_o       (rf_we_wb),
    .rf_wdata_wb_ecc_o(rf_wdata_wb),
    .rf_rdata_a_ecc_i (rf_rdata_a),
    .rf_rdata_b_ecc_i (rf_rdata_b),
    .rf_wcap_ecc_wb_o (rf_wcap),
    .rf_rcap_a_ecc_i  (rf_rcap_a),
    .rf_rcap_b_ecc_i  (rf_rcap_b),

    .ic_tag_req_o      (ic_tag_req),
    .ic_tag_write_o    (ic_tag_write),
    .ic_tag_addr_o     (ic_tag_addr),
    .ic_tag_wdata_o    (ic_tag_wdata),
    .ic_tag_rdata_i    (ic_tag_rdata),
    .ic_data_req_o     (ic_data_req),
    .ic_data_write_o   (ic_data_write),
    .ic_data_addr_o    (ic_data_addr),
    .ic_data_wdata_o   (ic_data_wdata),
    .ic_data_rdata_i   (ic_data_rdata),
    .ic_scr_key_valid_i(scramble_key_valid_q),
    .ic_scr_key_req_o  (ic_scr_key_req),

    .irq_software_i,
    .irq_timer_i,
    .irq_external_i,
    .irq_fast_i,
    .irq_nm_i,
    .irq_pending_o(irq_pending),

    .debug_req_i,
    .crash_dump_o,
    .double_fault_seen_o,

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
    .rvfi_rs1_rcap,
    .rvfi_rs2_rdata,
    .rvfi_rs2_rcap,
    .rvfi_rs3_rdata,
    .rvfi_rd_addr,
    .rvfi_rd_wdata,
    .rvfi_rd_wcap,
    .rvfi_pc_rdata,
    .rvfi_pc_wdata,
    .rvfi_mem_addr,
    .rvfi_mem_rmask,
    .rvfi_mem_wmask,
    .rvfi_mem_rdata,
    .rvfi_mem_wdata,
    .rvfi_mem_rcap,
    .rvfi_mem_wcap,
    .rvfi_mem_is_cap,
    .rvfi_ext_pre_mip,
    .rvfi_ext_post_mip,
    .rvfi_ext_nmi,
    .rvfi_ext_nmi_int,
    .rvfi_ext_nmip,
    .rvfi_ext_debug_req,
    .rvfi_ext_debug_mode,
    .rvfi_ext_rf_wr_suppress,
    .rvfi_ext_mcycle,
    .rvfi_ext_mhpmcounters,
    .rvfi_ext_mhpmcountersh,
    .rvfi_ext_ic_scr_key_valid,
    .rvfi_ext_irq_valid,
    .rvfi_ext_expanded_insn_valid,
    .rvfi_ext_expanded_insn,
    .rvfi_ext_expanded_insn_last,
`endif

    .fetch_enable_i        (fetch_enable_buf),
    .mcounteren_writable_i (mcounteren_writable_buf),
    .alert_minor_o         (core_alert_minor),
    .alert_major_internal_o(core_alert_major_internal),
    .alert_major_bus_o     (core_alert_major_bus),
    .core_busy_o           (core_busy_d)
  );

  /////////////////////////////////
  // Register file Instantiation //
  /////////////////////////////////
  if (RegFile == RegFileFF) begin : gen_regfile_ff

    ibex_register_file_ff #(
      .BaseIsa          (BaseIsa),
      .RV32E            (RV32E),
      .DataWidth        (RegFileDataWidth),
      .DummyInstructions(DummyInstructions),
      .WordZeroVal      (RegFileDataWidth'(prim_secded_pkg::SecdedInv3932ZeroWord))
    ) register_file_i (
      .clk_i (clk),
      .rst_ni(rst_ni),

      .test_en_i        (test_en_i),
      .dummy_instr_id_i (dummy_instr_id),
      .dummy_instr_wb_i (dummy_instr_wb),
      .cheriot_enable_i (cheriot_enable_rf),

      .raddr_a_i(rf_raddr_a),
      .rdata_a_o(rf_rdata_a),
      .rcap_a_o (rf_rcap_a),
      .raddr_b_i(rf_raddr_b),
      .rdata_b_o(rf_rdata_b),
      .rcap_b_o (rf_rcap_b),
      .waddr_a_i(rf_waddr_wb),
      .wdata_a_i(rf_wdata_wb),
      .wcap_a_i (rf_wcap),
      .we_a_i   (rf_we_wb)
    );

  end else if (RegFile == RegFileFPGA) begin : gen_regfile_fpga
    ibex_register_file_fpga #(
      .BaseIsa          (BaseIsa),
      .RV32E            (RV32E),
      .DataWidth        (RegFileDataWidth),
      .DummyInstructions(DummyInstructions),
      .WordZeroVal      (RegFileDataWidth'(prim_secded_pkg::SecdedInv3932ZeroWord))
    ) register_file_i (
      .clk_i (clk),
      .rst_ni(rst_ni),

      .test_en_i       (test_en_i),
      .dummy_instr_id_i(dummy_instr_id),
      .dummy_instr_wb_i(dummy_instr_wb),
      .cheriot_enable_i (cheriot_enable_rf),

      .raddr_a_i(rf_raddr_a),
      .rdata_a_o(rf_rdata_a),
      .rcap_a_o (rf_rcap_a),
      .raddr_b_i(rf_raddr_b),
      .rdata_b_o(rf_rdata_b),
      .rcap_b_o (rf_rcap_b),
      .waddr_a_i(rf_waddr_wb),
      .wdata_a_i(rf_wdata_wb),
      .wcap_a_i (rf_wcap),
      .we_a_i   (rf_we_wb)
    );

  end else if (RegFile == RegFileLatch) begin : gen_regfile_latch
    ibex_register_file_latch #(
      .BaseIsa          (BaseIsa),
      .RV32E            (RV32E),
      .DataWidth        (RegFileDataWidth),
      .DummyInstructions(DummyInstructions),
      .WordZeroVal      (RegFileDataWidth'(prim_secded_pkg::SecdedInv3932ZeroWord))
    ) register_file_i (
      .clk_i (clk),
      .rst_ni(rst_ni),

      .test_en_i       (test_en_i),
      .dummy_instr_id_i(dummy_instr_id),
      .dummy_instr_wb_i(dummy_instr_wb),
      .cheriot_enable_i (cheriot_enable_rf),

      .raddr_a_i(rf_raddr_a),
      .rdata_a_o(rf_rdata_a),
      .rcap_a_o (rf_rcap_a),
      .raddr_b_i(rf_raddr_b),
      .rdata_b_o(rf_rdata_b),
      .rcap_b_o (rf_rcap_b),
      .waddr_a_i(rf_waddr_wb),
      .wdata_a_i(rf_wdata_wb),
      .wcap_a_i (rf_wcap),
      .we_a_i   (rf_we_wb)
    );

  end

  ///////////////////////////////
  // Scrambling Infrastructure //
  ///////////////////////////////

  if (ICacheScramble) begin : gen_scramble

    // SEC_CM: ICACHE.MEM.SCRAMBLE
    // Scramble key valid resets high with the RndCnstIbexKey default key. It goes low when a new
    // key is requested and high again when the key provider acknowledges the request.
    assign scramble_key_valid_d = scramble_req_q ? scramble_key_valid_i :
                                  ic_scr_key_req ? 1'b0                 :
                                                   scramble_key_valid_q;

    always_ff @(posedge clk_i or negedge rst_ni) begin
      if (!rst_ni) begin
        scramble_key_q       <= RndCnstIbexKey;
        scramble_nonce_q     <= RndCnstIbexNonce;
      end else if (scramble_key_valid_i) begin
        scramble_key_q       <= scramble_key_i;
        scramble_nonce_q     <= scramble_nonce_i;
      end
    end

    always_ff @(posedge clk_i or negedge rst_ni) begin
      if (!rst_ni) begin
        scramble_key_valid_q <= 1'b1;
        scramble_req_q       <= '0;
      end else begin
        scramble_key_valid_q <= scramble_key_valid_d;
        scramble_req_q       <= scramble_req_d;
      end
    end

  // Scramble key request starts with invalidate signal from ICache and stays high
  // until we got a valid key.
    assign scramble_req_d = scramble_req_q ? ~scramble_key_valid_i : ic_scr_key_req;
    assign scramble_req_o = scramble_req_q;

  end else begin : gen_noscramble

    logic unused_scramble_inputs = scramble_key_valid_i & (|scramble_key_i) & (|RndCnstIbexKey) &
                                   (|scramble_nonce_i) & (|RndCnstIbexNonce) & scramble_req_q &
                                   ic_scr_key_req & scramble_key_valid_d & scramble_req_d &
                                   (|scramble_key_q) & (|scramble_nonce_q) & scramble_key_valid_q &
                                   scramble_key_valid_d;

    assign scramble_req_d       = 1'b0;
    assign scramble_req_q       = 1'b0;
    assign scramble_req_o       = 1'b0;
    assign scramble_key_q       = '0;
    assign scramble_nonce_q     = '0;
    assign scramble_key_valid_q = 1'b1;
    assign scramble_key_valid_d = 1'b1;
  end

  ////////////////////////
  // Rams Instantiation //
  ////////////////////////

  logic [IC_NUM_WAYS-1:0] icache_tag_alert;
  logic [IC_NUM_WAYS-1:0] icache_data_alert;

  if (ICache) begin : gen_rams

    for (genvar way = 0; way < IC_NUM_WAYS; way++) begin : gen_rams_inner

      if (ICacheScramble) begin : gen_scramble_rams

        // SEC_CM: ICACHE.MEM.SCRAMBLE
        // Tag RAM instantiation
        prim_ram_1p_scr #(
          .Width              (TagSizeECC),
          .Depth              (IC_NUM_LINES),
          .DataBitsPerMask    (TagSizeECC),
          .EnableParity       (0),
          .NumPrinceRoundsHalf(ICacheScrNumPrinceRoundsHalf),
          .NumAddrScrRounds   (NumAddrScrRounds)
        ) tag_bank (
          .clk_i,
          .rst_ni,

          .key_valid_i      (scramble_key_valid_q),
          .key_i            (scramble_key_q),
          .nonce_i          (scramble_nonce_q),

          .req_i            (ic_tag_req[way]),

          .gnt_o            (),
          .write_i          (ic_tag_write),
          .addr_i           (ic_tag_addr),
          .wdata_i          (ic_tag_wdata),
          .wmask_i          ({TagSizeECC{1'b1}}),
          .intg_error_i     (1'b0),

          .rdata_o          (ic_tag_rdata[way]),
          .rvalid_o         (),
          .raddr_o          (),
          .rerror_o         (),
          .cfg_i            (ram_cfg_icache_tag_i[way]),
          .cfg_o            (ram_cfg_icache_tag_o[way]),
          .wr_collision_o   (),
          .write_pending_o  (),

          .alert_o          (icache_tag_alert[way])
        );

        // Data RAM instantiation
        prim_ram_1p_scr #(
          .Width              (LineSizeECC),
          .Depth              (IC_NUM_LINES),
          .DataBitsPerMask    (LineSizeECC),
          .ReplicateKeyStream (1),
          .EnableParity       (0),
          .NumPrinceRoundsHalf(ICacheScrNumPrinceRoundsHalf),
          .NumAddrScrRounds   (NumAddrScrRounds)
        ) data_bank (
          .clk_i,
          .rst_ni,

          .key_valid_i      (scramble_key_valid_q),
          .key_i            (scramble_key_q),
          .nonce_i          (scramble_nonce_q),

          .req_i            (ic_data_req[way]),

          .gnt_o            (),
          .write_i          (ic_data_write),
          .addr_i           (ic_data_addr),
          .wdata_i          (ic_data_wdata),
          .wmask_i          ({LineSizeECC{1'b1}}),
          .intg_error_i     (1'b0),

          .rdata_o          (ic_data_rdata[way]),
          .rvalid_o         (),
          .raddr_o          (),
          .rerror_o         (),
          .cfg_i            (ram_cfg_icache_data_i[way]),
          .cfg_o            (ram_cfg_icache_data_o[way]),
          .wr_collision_o   (),
          .write_pending_o  (),

          .alert_o          (icache_data_alert[way])
        );

        `ifdef INC_ASSERT
          // Sample scramble key whenever it is valid for use in the assertions below.  This may be
          // redundant with the sampling performed in the actual design, but that is okay because
          // the assertions exist to check the correct functioning of the design.
          logic [SCRAMBLE_KEY_W-1:0] sampled_scramble_key;
          always_ff @(posedge clk_i, negedge rst_ni) begin
            if (!rst_ni) begin
              sampled_scramble_key <= 'x;
            end else if (scramble_key_valid_i) begin
              sampled_scramble_key <= scramble_key_i;
            end
          end

          // Ensure that when a scramble key is received, it is correctly applied to the icache
          // scrambled memory primitives.  The upper bound in the cycle ranges below is not exact,
          // but it should not take more than 10 cycles.
          `ASSERT(ScrambleKeyAppliedAtTagBank_A,
                  scramble_key_valid_i
                  |-> ##[0:10]
                  tag_bank.key_valid_i && (tag_bank.key_i == sampled_scramble_key),
                  clk_i, !rst_ni
          )
          `ASSERT(ScrambleKeyAppliedAtDataBank_A,
                  scramble_key_valid_i
                  |-> ##[0:10]
                  data_bank.key_valid_i && (data_bank.key_i == sampled_scramble_key),
                  clk_i, !rst_ni
          )
        `endif

      end else begin : gen_noscramble_rams

        // Tag RAM instantiation
        prim_ram_1p #(
          .Width            (TagSizeECC),
          .Depth            (IC_NUM_LINES),
          .DataBitsPerMask  (TagSizeECC)
        ) tag_bank (
          .clk_i,
          .rst_ni,

          .req_i       (ic_tag_req[way]),

          .write_i     (ic_tag_write),
          .addr_i      (ic_tag_addr),
          .wdata_i     (ic_tag_wdata),
          .wmask_i     ({TagSizeECC{1'b1}}),

          .rdata_o     (ic_tag_rdata[way]),
          .cfg_i       (ram_cfg_icache_tag_i[way]),
          .cfg_o       (ram_cfg_icache_tag_o[way])
        );

        // Data RAM instantiation
        prim_ram_1p #(
          .Width              (LineSizeECC),
          .Depth              (IC_NUM_LINES),
          .DataBitsPerMask    (LineSizeECC)
        ) data_bank (
          .clk_i,
          .rst_ni,

          .req_i       (ic_data_req[way]),

          .write_i     (ic_data_write),
          .addr_i      (ic_data_addr),
          .wdata_i     (ic_data_wdata),
          .wmask_i     ({LineSizeECC{1'b1}}),

          .rdata_o     (ic_data_rdata[way]),
          .cfg_i       (ram_cfg_icache_data_i[way]),
          .cfg_o       (ram_cfg_icache_data_o[way])
        );

        assign icache_tag_alert  = '{default:'b0};
        assign icache_data_alert = '{default:'b0};
      end
    end

  end else begin : gen_norams

    logic unused_ram_cfg;
    logic unused_ram_inputs;

    assign unused_ram_cfg        = |{ram_cfg_icache_tag_i, ram_cfg_icache_data_i};
    assign ram_cfg_icache_tag_o  = '{default: prim_ram_1p_pkg::RAM_1P_CFG_RSP_DEFAULT};
    assign ram_cfg_icache_data_o = '{default: prim_ram_1p_pkg::RAM_1P_CFG_RSP_DEFAULT};
    assign unused_ram_inputs     = (|ic_tag_req) & ic_tag_write & (|ic_tag_addr) &
                                   (|ic_tag_wdata) & (|ic_data_req) & ic_data_write &
                                   (|ic_data_addr) & (|ic_data_wdata) & (|NumAddrScrRounds);

    assign ic_tag_rdata      = '{default:'b0};
    assign ic_data_rdata     = '{default:'b0};

    assign icache_tag_alert  = '{default:'b0};
    assign icache_data_alert = '{default:'b0};
  end

  assign trvk_wdata = data_wdata_core[31:0];

  if (MemECC) begin : gen_mem_wdata_ecc
    prim_buf #(.Width(7)) u_prim_buf_data_wdata_intg (
      .in_i (data_wdata_core[MemDataWidth-1:32]),
      .out_o(trvk_wdata_intg)
    );
  end else begin : gen_no_mem_ecc
    assign trvk_wdata_intg = '0;
  end

  // Redundant lockstep core implementation
  if (Lockstep) begin : gen_lockstep
    // The shadow core runs at least one cycle behind the main core; ibex_lockstep has no
    // zero-offset mode.
    `ASSERT_INIT(IbexLockstepOffsetMin_A, LockstepOffset > 0)

    // SEC_CM: LOGIC.SHADOW
    // Note: certain synthesis tools like DC are very smart at optimizing away redundant logic.
    // Hence, we have to insert an optimization barrier at the IOs of the lockstep Ibex.
    // This is achieved by manually buffering each bit using prim_buf.
    // Our Xilinx and DC synthesis flows make sure that these buffers cannot be optimized away
    // using keep attributes (Vivado) and size_only constraints (DC).
    //
    // The lockstep taps the data and revocation bitmap interfaces of ibex_top, so with CHERIoT it
    // covers the TRVK filter, too.

    // ibex_lockstep takes the integrity and data bits of the data interface response together.
    logic [MemDataWidth-1:0] data_rdata_bus;

    assign data_rdata_bus[31:0] = data_rdata_i;
    if (MemECC) begin : gen_data_rdata_bus_ecc
      assign data_rdata_bus[MemDataWidth-1:32] = data_rdata_intg_i;
    end

    localparam int unsigned NumBufferBits = $bits({
      hart_id_i,
      boot_addr_i,
      instr_req_o,
      instr_gnt_i,
      instr_rvalid_i,
      instr_addr_o,
      instr_rdata_core,
      instr_err_i,
      data_req_o,
      data_gnt_i,
      data_rvalid_i,
      data_we_o,
      data_be_o,
      data_addr_o,
      data_wdata_o,
      data_rdata_bus,
      data_err_i,
      rf_raddr_a,
      rf_raddr_b,
      rf_waddr_wb,
      rf_we_wb,
      rf_wdata_wb,
      rf_rdata_a,
      rf_rdata_b,
      ic_tag_req,
      ic_tag_write,
      ic_tag_addr,
      ic_tag_wdata,
      ic_data_req,
      ic_data_write,
      ic_data_addr,
      ic_data_wdata,
      scramble_key_valid_i,
      ic_scr_key_req,
      irq_software_i,
      irq_timer_i,
      irq_external_i,
      irq_fast_i,
      irq_nm_i,
      irq_pending,
      debug_req_i,
      crash_dump_o,
      double_fault_seen_o,
      fetch_enable_i,
      mcounteren_writable_i,
      core_busy_d,
      rf_wcap,
      rf_rcap_a,
      rf_rcap_b
    });

    logic [NumBufferBits-1:0] buf_in, buf_out;

    logic [31:0]                  hart_id_local;
    logic [31:0]                  boot_addr_local;
    logic [31:0]                  trvk_heap_base_addr_local;

    logic                         instr_req_local;
    logic                         instr_gnt_local;
    logic                         instr_rvalid_local;
    logic [31:0]                  instr_addr_local;
    logic [MemDataWidth-1:0]      instr_rdata_local;
    logic                         instr_err_local;

    logic                         data_req_local;
    logic                         data_gnt_local;
    logic                         data_rvalid_local;
    logic                         data_we_local;
    logic [3:0]                   data_be_local;
    logic [31:0]                  data_addr_local;
    logic [31:0]                  data_wdata_local;
    ibex_mubi_t                   data_tag_local;
    logic [MemDataWidth-1:0]      data_rdata_local;
    ibex_mubi_t                   data_rdata_tag_local;
    logic                         data_err_local;

    logic                         trvk_revbm_req_local;
    logic                         trvk_revbm_gnt_local;
    logic                         trvk_revbm_rvalid_local;
    logic [31:0]                  trvk_revbm_addr_local;
    logic [31:0]                  trvk_revbm_rdata_local;
    logic [6:0]                   trvk_revbm_rdata_intg_local;
    logic                         trvk_revbm_err_local;

    logic [4:0]                   rf_raddr_a_local;
    logic [4:0]                   rf_raddr_b_local;
    logic [4:0]                   rf_waddr_wb_local;
    logic                         rf_we_wb_local;
    logic [RegFileDataWidth-1:0]  rf_wdata_wb_local;
    logic [RegFileDataWidth-1:0]  rf_rdata_a_local;
    logic [RegFileDataWidth-1:0]  rf_rdata_b_local;

    logic [REGCAP_W-1:0]          rf_wcap_vec_local;
    logic [REGCAP_W-1:0]          rf_rcap_a_vec_local;
    logic [REGCAP_W-1:0]          rf_rcap_b_vec_local;
    cap_t                         rf_wcap_local, rf_rcap_a_local, rf_rcap_b_local;

    logic [IC_NUM_WAYS-1:0]       ic_tag_req_local;
    logic                         ic_tag_write_local;
    logic [IC_INDEX_W-1:0]        ic_tag_addr_local;
    logic [TagSizeECC-1:0]        ic_tag_wdata_local;
    logic [IC_NUM_WAYS-1:0]       ic_data_req_local;
    logic                         ic_data_write_local;
    logic [IC_INDEX_W-1:0]        ic_data_addr_local;
    logic [LineSizeECC-1:0]       ic_data_wdata_local;
    logic                         scramble_key_valid_local;
    logic                         ic_scr_key_req_local;

    logic                         irq_software_local;
    logic                         irq_timer_local;
    logic                         irq_external_local;
    logic [14:0]                  irq_fast_local;
    logic                         irq_nm_local;
    logic                         irq_pending_local;

    logic                         debug_req_local;
    crash_dump_t                  crash_dump_local;
    logic                         double_fault_seen_local;
    ibex_mubi_t                   fetch_enable_local;
    ibex_mubi_t                   mcounteren_writable_local;

    ibex_mubi_t                   core_busy_local;

    assign buf_in = {
      hart_id_i,
      boot_addr_i,
      instr_req_o,
      instr_gnt_i,
      instr_rvalid_i,
      instr_addr_o,
      instr_rdata_core,
      instr_err_i,
      data_req_o,
      data_gnt_i,
      data_rvalid_i,
      data_we_o,
      data_be_o,
      data_addr_o,
      data_wdata_o,
      data_rdata_bus,
      data_err_i,
      rf_raddr_a,
      rf_raddr_b,
      rf_waddr_wb,
      rf_we_wb,
      rf_wdata_wb,
      rf_rdata_a,
      rf_rdata_b,
      ic_tag_req,
      ic_tag_write,
      ic_tag_addr,
      ic_tag_wdata,
      ic_data_req,
      ic_data_write,
      ic_data_addr,
      ic_data_wdata,
      scramble_key_valid_q,
      ic_scr_key_req,
      irq_software_i,
      irq_timer_i,
      irq_external_i,
      irq_fast_i,
      irq_nm_i,
      irq_pending,
      debug_req_i,
      crash_dump_o,
      double_fault_seen_o,
      fetch_enable_i,
      mcounteren_writable_i,
      core_busy_d,
      rf_wcap,
      rf_rcap_a,
      rf_rcap_b
    };

    assign {
      hart_id_local,
      boot_addr_local,
      instr_req_local,
      instr_gnt_local,
      instr_rvalid_local,
      instr_addr_local,
      instr_rdata_local,
      instr_err_local,
      data_req_local,
      data_gnt_local,
      data_rvalid_local,
      data_we_local,
      data_be_local,
      data_addr_local,
      data_wdata_local,
      data_rdata_local,
      data_err_local,
      rf_raddr_a_local,
      rf_raddr_b_local,
      rf_waddr_wb_local,
      rf_we_wb_local,
      rf_wdata_wb_local,
      rf_rdata_a_local,
      rf_rdata_b_local,
      ic_tag_req_local,
      ic_tag_write_local,
      ic_tag_addr_local,
      ic_tag_wdata_local,
      ic_data_req_local,
      ic_data_write_local,
      ic_data_addr_local,
      ic_data_wdata_local,
      scramble_key_valid_local,
      ic_scr_key_req_local,
      irq_software_local,
      irq_timer_local,
      irq_external_local,
      irq_fast_local,
      irq_nm_local,
      irq_pending_local,
      debug_req_local,
      crash_dump_local,
      double_fault_seen_local,
      fetch_enable_local,
      mcounteren_writable_local,
      core_busy_local,
      rf_wcap_vec_local,
      rf_rcap_a_vec_local,
      rf_rcap_b_vec_local
    } = buf_out;

    assign rf_wcap_local   = cheriot_vec_to_regcap(rf_wcap_vec_local);
    assign rf_rcap_a_local = cheriot_vec_to_regcap(rf_rcap_a_vec_local);
    assign rf_rcap_b_local = cheriot_vec_to_regcap(rf_rcap_b_vec_local);

    // Manually buffer the remaining input signals.
    prim_buf #(.Width(NumBufferBits)) u_signals_prim_buf (
      .in_i(buf_in),
      .out_o(buf_out)
    );

    // The buffered copies of the clock enable signals are also used by the clock gate check.
    assign core_busy_buf   = core_busy_local;
    assign debug_req_buf   = debug_req_local;
    assign irq_pending_buf = irq_pending_local;
    assign irq_nm_buf      = irq_nm_local;

    // The CHERIoT signals get their own barrier: without the TRVK filter, they are constant or
    // unused.
    if (BaseIsa == BaseIsaRV32IorCHERIoT) begin : gen_cheriot_buf
      localparam int unsigned NumCheriotBufferBits = $bits({
        trvk_heap_base_addr_i,
        data_tag_o,
        data_tag_i,
        trvk_revbm_req_o,
        trvk_revbm_gnt_i,
        trvk_revbm_rvalid_i,
        trvk_revbm_addr_o,
        trvk_revbm_rdata_i,
        trvk_revbm_rdata_intg_i,
        trvk_revbm_err_i
      });

      logic [NumCheriotBufferBits-1:0] cheriot_buf_in, cheriot_buf_out;

      assign cheriot_buf_in = {
        trvk_heap_base_addr_i,
        data_tag_o,
        data_tag_i,
        trvk_revbm_req_o,
        trvk_revbm_gnt_i,
        trvk_revbm_rvalid_i,
        trvk_revbm_addr_o,
        trvk_revbm_rdata_i,
        trvk_revbm_rdata_intg_i,
        trvk_revbm_err_i
      };

      assign {
        trvk_heap_base_addr_local,
        data_tag_local,
        data_rdata_tag_local,
        trvk_revbm_req_local,
        trvk_revbm_gnt_local,
        trvk_revbm_rvalid_local,
        trvk_revbm_addr_local,
        trvk_revbm_rdata_local,
        trvk_revbm_rdata_intg_local,
        trvk_revbm_err_local
      } = cheriot_buf_out;

      prim_buf #(.Width(NumCheriotBufferBits)) u_cheriot_signals_prim_buf (
        .in_i(cheriot_buf_in),
        .out_o(cheriot_buf_out)
      );
    end else begin : gen_no_cheriot_buf
      assign trvk_heap_base_addr_local   = '0;
      assign data_tag_local              = IbexMuBiOff;
      assign data_rdata_tag_local        = IbexMuBiOff;
      assign trvk_revbm_req_local        = 1'b0;
      assign trvk_revbm_gnt_local        = 1'b0;
      assign trvk_revbm_rvalid_local     = 1'b0;
      assign trvk_revbm_addr_local       = '0;
      assign trvk_revbm_rdata_local      = '0;
      assign trvk_revbm_rdata_intg_local = '0;
      assign trvk_revbm_err_local        = 1'b0;
    end

    logic [TagSizeECC-1:0]  ic_tag_rdata_local [IC_NUM_WAYS];
    logic [LineSizeECC-1:0] ic_data_rdata_local [IC_NUM_WAYS];
    for (genvar k = 0; k < IC_NUM_WAYS; k++) begin : gen_ways
      prim_buf #(.Width(TagSizeECC)) u_tag_prim_buf (
        .in_i(ic_tag_rdata[k]),
        .out_o(ic_tag_rdata_local[k])
      );
      prim_buf #(.Width(LineSizeECC)) u_data_prim_buf (
        .in_i(ic_data_rdata[k]),
        .out_o(ic_data_rdata_local[k])
      );
    end

    logic lockstep_alert_minor_local, lockstep_alert_major_internal_local;
    logic lockstep_alert_major_bus_local;

    // CHERIoT enable countermeasures, only with CHERIoT: the shadow core has its own enable,
    // cheriot_enable_shadow_i, which ibex_lockstep delays by LockstepOffset - 1 cycles and returns
    // as a separate copy, and a comparison checks that copy against cheriot_enable_i.
    // Without CHERIoT both cores run with IbexMuBiOff.
    ibex_mubi_t cheriot_enable_shadow_cmp;
    logic       cheriot_enable_mismatch;

    if (BaseIsa == BaseIsaRV32IorCHERIoT) begin : gen_cheriot_enable
      // Receivers, one buffered copy per consumer: the core, the register file and the
      // comparison. With AsyncOn(0) the primitive only buffers, so the ibex_mubi_t encoding passes
      // through unchanged.
      typedef enum logic [1:0] {
        EnableCoreIdx,
        EnableRfIdx,
        EnableCompareIdx,
        EnableLast
      } cheriot_enable_pos_e;

      prim_mubi_pkg::mubi4_t [EnableLast-1:0] cheriot_enable_buf;
      prim_mubi_pkg::mubi4_t [0:0]            cheriot_enable_cmp_buf;
      ibex_mubi_t                             cheriot_enable_main_cmp, cheriot_enable_cmp_delayed;

      prim_mubi4_sync #(
        .NumCopies(int'(EnableLast)),
        .AsyncOn  (1'b0)
      ) u_cheriot_enable_sync (
        .clk_i (clk),
        .rst_ni,
        .mubi_i(prim_mubi_pkg::mubi4_t'(cheriot_enable_i)),
        .mubi_o(cheriot_enable_buf)
      );

      prim_mubi4_sync #(
        .NumCopies(1),
        .AsyncOn  (1'b0)
      ) u_cheriot_enable_cmp_sync (
        .clk_i (clk),
        .rst_ni,
        .mubi_i(prim_mubi_pkg::mubi4_t'(cheriot_enable_cmp_i)),
        .mubi_o(cheriot_enable_cmp_buf)
      );

      assign cheriot_enable_core = ibex_mubi_t'(cheriot_enable_buf[EnableCoreIdx]);
      assign cheriot_enable_rf   = ibex_mubi_t'(cheriot_enable_buf[EnableRfIdx]);

      assign cheriot_enable_main_cmp = ibex_mubi_t'(cheriot_enable_buf[EnableCompareIdx]);

      // Once the compare enable is given (any value except IbexMuBiOff), cheriot_enable_i and the
      // shadow enable must be valid and equal. The compare enable passes LockstepOffset - 1 flops
      // on the core clock, like the shadow enable, so it turns the comparison on only after the
      // delayed shadow enable has settled.
      if (LockstepOffset > 1) begin : gen_cheriot_enable_cmp_delay
        // Stage LockstepOffset - 1 is the input, stage 0 feeds the comparison.
        ibex_mubi_t [LockstepOffset-1:0] cheriot_enable_cmp_q;

        assign cheriot_enable_cmp_q[LockstepOffset-1] = ibex_mubi_t'(cheriot_enable_cmp_buf[0]);

        for (genvar i = 0; i < LockstepOffset - 1; i++) begin : gen_stages
          prim_flop #(
            .Width     ($bits(ibex_mubi_t)),
            .ResetValue(IbexMuBiOff)
          ) u_prim_cheriot_enable_cmp_flop (
            .clk_i (clk),
            .rst_ni(rst_ni),
            .d_i   (cheriot_enable_cmp_q[i+1]),
            .q_o   (cheriot_enable_cmp_q[i])
          );
        end

        assign cheriot_enable_cmp_delayed = cheriot_enable_cmp_q[0];
      end else begin : gen_no_cheriot_enable_cmp_delay
        assign cheriot_enable_cmp_delayed = ibex_mubi_t'(cheriot_enable_cmp_buf[0]);
      end

      // SEC_CM: CHERIOT_ENABLE.CTRL.REDUN
      assign cheriot_enable_mismatch =
          (cheriot_enable_cmp_delayed != IbexMuBiOff) &
          (!(cheriot_enable_main_cmp inside {IbexMuBiOn, IbexMuBiOff}) |
           !(cheriot_enable_shadow_cmp inside {IbexMuBiOn, IbexMuBiOff}) |
           (cheriot_enable_main_cmp != cheriot_enable_shadow_cmp));

      // Only valid values are checked: to fail closed, an integrator may drive all three enables
      // invalid at once, which the comparison reports.
      `ASSERT(IbexCheriotEnableShadowLag_A,
              cheriot_enable_shadow_i inside {IbexMuBiOn, IbexMuBiOff} |->
              cheriot_enable_shadow_i == $past(cheriot_enable_i))
      `ASSERT(IbexCheriotEnableCmpEqual_A,
              cheriot_enable_cmp_i == IbexMuBiOn |->
              cheriot_enable_i == cheriot_enable_shadow_i &&
              $stable(cheriot_enable_i) && $stable(cheriot_enable_shadow_i))
    end else begin : gen_no_cheriot_enable
      assign cheriot_enable_core     = IbexMuBiOff;
      assign cheriot_enable_rf       = IbexMuBiOff;
      assign cheriot_enable_mismatch = 1'b0;

      logic unused_cheriot_enable;
      assign unused_cheriot_enable = ^{cheriot_enable_i, cheriot_enable_cmp_i,
                                       cheriot_enable_shadow_cmp};
    end

    ibex_lockstep #(
      .PMPEnable                 (PMPEnable),
      .PMPGranularity            (PMPGranularity),
      .PMPNumRegions             (PMPNumRegions),
      .PMPRstCfg                 (PMPRstCfg),
      .PMPRstAddr                (PMPRstAddr),
      .PMPRstMsecCfg             (PMPRstMsecCfg),
      .CheriotRevBitmapAddrWidth (CheriotRevBitmapAddrWidth),
      .CheriotRevBitmapBaseAddr  (CheriotRevBitmapBaseAddr),
      .TrvkNumOutstanding        (MaxOutstandingDSideAccesses),
      .MHPMCounterNum            (MHPMCounterNum),
      .MHPMCounterWidth          (MHPMCounterWidth),
      .RV32E                     (RV32E),
      .RV32M                     (RV32M),
      .RV32B                     (RV32B),
      .RV32ZC                    (RV32ZC),
      .BranchTargetALU           (BranchTargetALU),
      .ICache                    (ICache),
      .ICacheECC                 (ICacheECC),
      .ICacheTweakInfection      (ICacheTweakInfection),
      .BusSizeECC                (BusSizeECC),
      .TagSizeECC                (TagSizeECC),
      .LineSizeECC               (LineSizeECC),
      .BranchPredictor           (BranchPredictor),
      .DbgTriggerEn              (DbgTriggerEn),
      .DbgHwBreakNum             (DbgHwBreakNum),
      .WritebackStage            (WritebackStage),
      .ResetAll                  (ResetAll),
      .RndCnstLfsrSeed           (RndCnstLfsrSeed),
      .RndCnstLfsrPerm           (RndCnstLfsrPerm),
      .SecureIbex                (SecureIbex),
      .LockstepOffset            (LockstepOffset),
      .DummyInstructions         (DummyInstructions),
      .RegFileECC                (RegFileLockstepECC),
      .RegFileDataWidth          (RegFileDataWidth),
      .RegFileDataEccWidth       (RegFileDataEccWidth),
      .RegFileCapEccWidth        (RegFileCapEccWidth),
      .RegFile                   (RegFile),
      .MemECC                    (MemECC),
      .DmBaseAddr                (DmBaseAddr),
      .DmAddrMask                (DmAddrMask),
      .DmHaltAddr                (DmHaltAddr),
      .DmExceptionAddr           (DmExceptionAddr),
      .CsrMvendorId              (CsrMvendorId),
      .CsrMimpId                 (CsrMimpId),
      .BaseIsa                   (BaseIsa)
    ) u_ibex_lockstep (
      .clk_i                    (clk),
      .rst_ni                   (rst_ni),

      .hart_id_i                (hart_id_local),
      .boot_addr_i              (boot_addr_local),
      .cheriot_enable_shadow_i  (cheriot_enable_shadow_i),
      .trvk_heap_base_addr_i    (trvk_heap_base_addr_local),

      .instr_req_i              (instr_req_local),
      .instr_gnt_i              (instr_gnt_local),
      .instr_rvalid_i           (instr_rvalid_local),
      .instr_addr_i             (instr_addr_local),
      .instr_rdata_i            (instr_rdata_local),
      .instr_err_i              (instr_err_local),

      .data_req_i               (data_req_local),
      .data_gnt_i               (data_gnt_local),
      .data_rvalid_i            (data_rvalid_local),
      .data_we_i                (data_we_local),
      .data_be_i                (data_be_local),
      .data_addr_i              (data_addr_local),
      .data_wdata_i             (data_wdata_local),
      .data_tag_i               (data_tag_local),
      .data_rdata_i             (data_rdata_local),
      .data_rdata_tag_i         (data_rdata_tag_local),
      .data_err_i               (data_err_local),

      .trvk_revbm_req_i         (trvk_revbm_req_local),
      .trvk_revbm_gnt_i         (trvk_revbm_gnt_local),
      .trvk_revbm_rvalid_i      (trvk_revbm_rvalid_local),
      .trvk_revbm_addr_i        (trvk_revbm_addr_local),
      .trvk_revbm_rdata_i       (trvk_revbm_rdata_local),
      .trvk_revbm_rdata_intg_i  (trvk_revbm_rdata_intg_local),
      .trvk_revbm_err_i         (trvk_revbm_err_local),

      .rf_raddr_a_i             (rf_raddr_a_local),
      .rf_raddr_b_i             (rf_raddr_b_local),
      .rf_waddr_wb_i            (rf_waddr_wb_local),
      .rf_we_wb_i               (rf_we_wb_local),
      .rf_wdata_wb_i            (rf_wdata_wb_local),
      .rf_rdata_a_i             (rf_rdata_a_local),
      .rf_rdata_b_i             (rf_rdata_b_local),

      .rf_wcap_wb_i             (rf_wcap_local),
      .rf_rcap_a_i              (rf_rcap_a_local),
      .rf_rcap_b_i              (rf_rcap_b_local),

      .ic_tag_req_i             (ic_tag_req_local),
      .ic_tag_write_i           (ic_tag_write_local),
      .ic_tag_addr_i            (ic_tag_addr_local),
      .ic_tag_wdata_i           (ic_tag_wdata_local),
      .ic_tag_rdata_i           (ic_tag_rdata_local),
      .ic_data_req_i            (ic_data_req_local),
      .ic_data_write_i          (ic_data_write_local),
      .ic_data_addr_i           (ic_data_addr_local),
      .ic_data_wdata_i          (ic_data_wdata_local),
      .ic_data_rdata_i          (ic_data_rdata_local),
      .ic_scr_key_valid_i       (scramble_key_valid_local),
      .ic_scr_key_req_i         (ic_scr_key_req_local),

      .irq_software_i           (irq_software_local),
      .irq_timer_i              (irq_timer_local),
      .irq_external_i           (irq_external_local),
      .irq_fast_i               (irq_fast_local),
      .irq_nm_i                 (irq_nm_local),
      .irq_pending_i            (irq_pending_local),

      .debug_req_i              (debug_req_local),
      .crash_dump_i             (crash_dump_local),
      .double_fault_seen_i      (double_fault_seen_local),

      .fetch_enable_i           (fetch_enable_local),
      .mcounteren_writable_i    (mcounteren_writable_local),
      .alert_minor_o            (lockstep_alert_minor_local),
      .alert_major_internal_o   (lockstep_alert_major_internal_local),
      .alert_major_bus_o        (lockstep_alert_major_bus_local),
      .core_busy_i              (core_busy_local),
      .test_en_i                (test_en_i),
      .scan_rst_ni              (scan_rst_ni),

      .lockstep_cmp_en_o        (lockstep_cmp_en_o),
      .cheriot_enable_shadow_o  (cheriot_enable_shadow_cmp),
      .data_req_shadow_o        (data_req_shadow_o),
      .data_we_shadow_o         (data_we_shadow_o),
      .data_be_shadow_o         (data_be_shadow_o),
      .data_addr_shadow_o       (data_addr_shadow_o),
      .data_wdata_shadow_o      (data_wdata_shadow_o),
      .data_wdata_intg_shadow_o (data_wdata_intg_shadow_o),
      .instr_req_shadow_o       (instr_req_shadow_o),
      .instr_addr_shadow_o      (instr_addr_shadow_o),
      .trvk_revbm_req_shadow_o  (trvk_revbm_req_shadow_o),
      .trvk_revbm_addr_shadow_o (trvk_revbm_addr_shadow_o)
    );

    prim_buf u_prim_buf_alert_minor (
      .in_i (lockstep_alert_minor_local),
      .out_o(lockstep_alert_minor)
    );

    prim_buf u_prim_buf_alert_major_internal (
      .in_i (lockstep_alert_major_internal_local | cheriot_enable_mismatch),
      .out_o(lockstep_alert_major_internal)
    );

    prim_buf u_prim_buf_alert_major_bus (
      .in_i (lockstep_alert_major_bus_local),
      .out_o(lockstep_alert_major_bus)
    );

  end else begin : gen_no_lockstep
    assign lockstep_alert_major_internal = 1'b0;
    assign lockstep_alert_major_bus      = 1'b0;
    assign lockstep_alert_minor          = 1'b0;
    assign core_busy_buf                 = IbexMuBiOff;
    assign debug_req_buf                 = 1'b0;
    assign irq_pending_buf               = 1'b0;
    assign irq_nm_buf                    = 1'b0;

    assign lockstep_cmp_en_o             = IbexMuBiOff;
    assign data_req_shadow_o             = 1'b0;
    assign data_we_shadow_o              = 1'b0;
    assign data_be_shadow_o              = '0;
    assign data_addr_shadow_o            = '0;
    assign data_wdata_shadow_o           = '0;
    assign data_wdata_intg_shadow_o      = '0;
    assign instr_req_shadow_o            = 1'b0;
    assign instr_addr_shadow_o           = '0;
    assign trvk_revbm_req_shadow_o       = 1'b0;
    assign trvk_revbm_addr_shadow_o      = '0;

    logic unused_scan;
    assign unused_scan = scan_rst_ni;

    // Without the lockstep there is no shadow core and no enable comparison. The core uses
    // cheriot_enable_i directly with CHERIoT and IbexMuBiOff without it.
    if (BaseIsa == BaseIsaRV32IorCHERIoT) begin : gen_cheriot_enable
      assign cheriot_enable_core = cheriot_enable_i;
      assign cheriot_enable_rf   = cheriot_enable_i;
    end else begin : gen_no_cheriot_enable
      assign cheriot_enable_core = IbexMuBiOff;
      assign cheriot_enable_rf   = IbexMuBiOff;

      logic unused_cheriot_enable;
      assign unused_cheriot_enable = ^cheriot_enable_i;
    end

    logic unused_cheriot_enable_shadow;
    assign unused_cheriot_enable_shadow = ^{cheriot_enable_shadow_i, cheriot_enable_cmp_i};
  end


  //////////
  // TRVK //
  //////////

  if (BaseIsa == BaseIsaRV32IorCHERIoT) begin : gen_cheriot_trvk
    // The tag crosses the boundary of ibex_top multi-bit encoded. The lockstep compares the encoded
    // request tag, and the shadow core decodes its own copy of the response tag.
    logic                  data_wtag, data_rtag;
    prim_mubi_pkg::mubi4_t data_wtag_enc;
    ibex_mubi_t            data_rtag_buf;

    // The sender (AsyncOn(0), EnSecBuf(1)) and the buffer below are anchor buffers without a flop,
    // so the four encoded bits stay separate from each other and from the logic outside Ibex. The
    // sender is typed mubi4_t but keeps the ibex_mubi_t encoding. data_tag_i only has to be known
    // with data_rvalid_i; a prim_mubi4_sync would assert it known at all times.
    prim_mubi4_sender #(
      .AsyncOn (1'b0),
      .EnSecBuf(1'b1)
    ) u_data_tag_sender (
      .clk_i (clk),
      .rst_ni,
      .mubi_i(prim_mubi_pkg::mubi4_t'(data_wtag ? IbexMuBiOn : IbexMuBiOff)),
      .mubi_o(data_wtag_enc)
    );

    assign data_tag_o = ibex_mubi_t'(data_wtag_enc);

    prim_sec_anchor_buf #(.Width($bits(ibex_mubi_t))) u_data_tag_buf (
      .in_i (data_tag_i),
      .out_o(data_rtag_buf)
    );

    assign data_rtag = data_rtag_buf == IbexMuBiOn;

    ibex_trvk #(
      .NumOutstanding(MaxOutstandingDSideAccesses),
      .MemECC(MemECC),
      .RevBitmapAddrWidth(CheriotRevBitmapAddrWidth),
      .RevBitmapBaseAddr(CheriotRevBitmapBaseAddr)
    ) i_ibex_trvk (
      .clk_i                  (clk),
      .rst_ni                 (rst_ni),
      .heap_base_addr_i       (trvk_heap_base_addr_i),
      .upstream_req_i         (trvk_req),
      .upstream_gnt_o         (trvk_gnt),
      .upstream_rvalid_o      (trvk_rvalid),
      .upstream_we_i          (trvk_we),
      .upstream_be_i          (trvk_be),
      .upstream_addr_i        (trvk_addr),
      .upstream_wdata_i       (trvk_wdata),
      .upstream_wdata_intg_i  (trvk_wdata_intg),
      .upstream_rdata_o       (trvk_rdata),
      .upstream_rdata_intg_o  (trvk_rdata_intg),
      .upstream_err_o         (trvk_err),
      .upstream_tag_i         (trvk_wtag),
      .upstream_tag_o         (trvk_rtag),
      .downstream_req_o       (data_req_o),
      .downstream_gnt_i       (data_gnt_i),
      .downstream_rvalid_i    (data_rvalid_i),
      .downstream_we_o        (data_we_o),
      .downstream_be_o        (data_be_o),
      .downstream_addr_o      (data_addr_o),
      .downstream_wdata_o     (data_wdata_o),
      .downstream_wdata_intg_o(data_wdata_intg_o),
      .downstream_rdata_i     (data_rdata_i),
      .downstream_rdata_intg_i(data_rdata_intg_i),
      .downstream_err_i       (data_err_i),
      .downstream_tag_o       (data_wtag),
      .downstream_tag_i       (data_rtag),
      .revbm_req_o            (trvk_revbm_req_o),
      .revbm_gnt_i            (trvk_revbm_gnt_i),
      .revbm_rvalid_i         (trvk_revbm_rvalid_i),
      .revbm_addr_o           (trvk_revbm_addr_o),
      .revbm_rdata_i          (trvk_revbm_rdata_i),
      .revbm_rdata_intg_i     (trvk_revbm_rdata_intg_i),
      .revbm_err_i            (trvk_revbm_err_i),
      .revbm_data_intg_error_o(trvk_revbm_data_intg_error),
      .revbm_device_error_o   (trvk_revbm_device_error)
    );
  end else begin : gen_no_cheriot_trvk

    logic unused_trvk;

    assign trvk_revbm_req_o           = '0;
    assign trvk_revbm_addr_o          = '0;
    assign trvk_rtag                  = 1'b0;
    assign data_tag_o                 = IbexMuBiOff;
    assign trvk_revbm_data_intg_error = 1'b0;
    assign trvk_revbm_device_error    = 1'b0;
    assign unused_trvk = ^{
      trvk_heap_base_addr_i,
      trvk_revbm_gnt_i,
      trvk_revbm_rvalid_i,
      trvk_revbm_rdata_i,
      trvk_revbm_rdata_intg_i,
      trvk_revbm_err_i,
      trvk_wtag,
      data_tag_i
    };

    // Through-connect TRVK
    assign data_req_o        = trvk_req;
    assign trvk_gnt          = data_gnt_i;
    assign trvk_rvalid       = data_rvalid_i;
    assign data_we_o         = trvk_we;
    assign data_be_o         = trvk_be;
    assign data_addr_o       = trvk_addr;
    assign data_wdata_o      = trvk_wdata;
    assign data_wdata_intg_o = trvk_wdata_intg;
    assign trvk_rdata        = data_rdata_i;
    assign trvk_rdata_intg   = data_rdata_intg_i;
    assign trvk_err          = data_err_i;
  end


  // Enable or disable iCache multi bit encoding checking error generation.
  // If enabled and a MuBi encoding error is detected, raise a major alert.
  logic icache_alert_major_internal;
  assign icache_alert_major_internal = (|icache_tag_alert) | (|icache_data_alert);

  assign alert_major_internal_o = core_alert_major_internal     |
                                  lockstep_alert_major_internal |
                                  icache_alert_major_internal   |
                                  clock_gate_err;
  assign alert_major_bus_o      = core_alert_major_bus       |
                                  lockstep_alert_major_bus   |
                                  trvk_revbm_data_intg_error |
                                  trvk_revbm_device_error;
  assign alert_minor_o          = core_alert_minor | lockstep_alert_minor;

  // X checks for top-level outputs
  `ASSERT_KNOWN(IbexInstrReqX, instr_req_o)
  `ASSERT_KNOWN_IF(IbexInstrReqPayloadX, instr_addr_o, instr_req_o)

  `ASSERT_KNOWN(IbexDataReqX, data_req_o)
  `ASSERT_KNOWN_IF(IbexDataReqPayloadX,
    {data_we_o, data_be_o, data_addr_o, data_wdata_o, data_wdata_intg_o, data_tag_o}, data_req_o)

  `ASSERT_KNOWN(IbexTrvkRevbmReqX, trvk_revbm_req_o)
  `ASSERT_KNOWN_IF(IbexTrvkRevbmReqPayloadX, trvk_revbm_addr_o, trvk_revbm_req_o)

  `ASSERT_KNOWN(IbexScrambleReqX, scramble_req_o)
  `ASSERT_KNOWN(IbexDoubleFaultSeenX, double_fault_seen_o)
  `ASSERT_KNOWN(IbexAlertMinorX, alert_minor_o)
  `ASSERT_KNOWN(IbexAlertMajorInternalX, alert_major_internal_o)
  `ASSERT_KNOWN(IbexAlertMajorBusX, alert_major_bus_o)
  `ASSERT_KNOWN(IbexCoreSleepX, core_sleep_o)
  `ASSERT_KNOWN(IbexRamCfgIcacheTagOX, ram_cfg_icache_tag_o)
  `ASSERT_KNOWN(IbexRamCfgIcacheDataOX, ram_cfg_icache_data_o)
  `ASSERT_KNOWN(IbexLockstepCmpEnX, lockstep_cmp_en_o)
  `ASSERT_KNOWN(IbexDataReqShadowX, data_req_shadow_o)
  `ASSERT_KNOWN_IF(IbexDataReqShadowPayloadX,
    {data_we_shadow_o, data_be_shadow_o, data_addr_shadow_o,
     data_wdata_shadow_o, data_wdata_intg_shadow_o}, data_req_shadow_o)
  `ASSERT_KNOWN(IbexInstrReqShadowX, instr_req_shadow_o)
  `ASSERT_KNOWN_IF(IbexInstrReqShadowPayloadX, instr_addr_shadow_o, instr_req_shadow_o)
  `ASSERT_KNOWN(IbexTrvkRevbmReqShadowX, trvk_revbm_req_shadow_o)
  `ASSERT_KNOWN_IF(IbexTrvkRevbmReqShadowPayloadX, trvk_revbm_addr_shadow_o,
    trvk_revbm_req_shadow_o)

  // The lockstep compares the revocation bitmap address and the data tag without qualifying them
  // by their request.
  if (Lockstep) begin : g_lockstep_assert_known
    `ASSERT_KNOWN(IbexTrvkRevbmAddrX, trvk_revbm_addr_o)
    `ASSERT_KNOWN(IbexDataTagX, data_tag_o)
  end

  // X check for top-level inputs
  `ASSERT_KNOWN(IbexTestEnX, test_en_i)
  `ASSERT_KNOWN(IbexRamCfgTagX, ram_cfg_icache_tag_i)
  `ASSERT_KNOWN(IbexRamCfgDataX, ram_cfg_icache_data_i)
  `ASSERT_KNOWN(IbexCHERIoTEnableX, cheriot_enable_i)
  `ASSERT_KNOWN(IbexCHERIoTEnableShadowX, cheriot_enable_shadow_i)
  `ASSERT_KNOWN(IbexCHERIoTEnableCmpX, cheriot_enable_cmp_i)
  `ASSERT_KNOWN(IbexHartIdX, hart_id_i)
  `ASSERT_KNOWN(IbexBootAddrX, boot_addr_i)
  `ASSERT_KNOWN(IbexTrvkHeapBaseAddrX, trvk_heap_base_addr_i)

  `ASSERT_KNOWN(IbexInstrGntX, instr_gnt_i)
  `ASSERT_KNOWN(IbexInstrRValidX, instr_rvalid_i)
  `ASSERT_KNOWN_IF(IbexInstrRPayloadX,
    {instr_rdata_i, instr_rdata_intg_i, instr_err_i}, instr_rvalid_i)

  `ASSERT_KNOWN(IbexDataGntX, data_gnt_i)
  `ASSERT_KNOWN(IbexDataRValidX, data_rvalid_i)

  `ASSERT_KNOWN(IbexTrvkRevbmGntX, trvk_revbm_gnt_i)
  `ASSERT_KNOWN(IbexTrvkRevbmRValidX, trvk_revbm_rvalid_i)
  `ASSERT_KNOWN_IF(IbexTrvkRevbmRPayloadX,
    {trvk_revbm_rdata_i, trvk_revbm_rdata_intg_i, trvk_revbm_err_i}, trvk_revbm_rvalid_i)

  // current_pc and next_pc in crash_dump_o depend on FFs that are only defined at reset if the
  // ResetAll flag is set
  `ASSERT_KNOWN(IbexCrashDumpLastDataAddrX, crash_dump_o.last_data_addr)
  `ASSERT_KNOWN(IbexCrashDumpExceptionPcX, crash_dump_o.exception_pc)
  `ASSERT_KNOWN(IbexCrashDumpExceptionAddrX, crash_dump_o.exception_addr)
  if (ResetAll) begin : g_reset_all_ibex_assert_known
    `ASSERT_KNOWN(IbexCrashDumpCurrentPcX, crash_dump_o.current_pc)
    `ASSERT_KNOWN(IbexCrashDumpNextPcX, crash_dump_o.next_pc)
  end

  `ifdef INC_ASSERT
    typedef struct packed {
      logic valid;
      logic is_read;
    } pending_access_t;

    pending_access_t pending_dside_accesses_q[MaxOutstandingDSideAccesses];
    pending_access_t pending_dside_accesses_d[MaxOutstandingDSideAccesses];
    pending_access_t pending_dside_accesses_shifted[MaxOutstandingDSideAccesses];

    for (genvar i = 0; i < MaxOutstandingDSideAccesses; i++) begin : g_dside_tracker
      always_ff @(posedge clk or negedge rst_ni) begin
        if (!rst_ni) begin
          pending_dside_accesses_q[i] <= '0;
        end else begin
          pending_dside_accesses_q[i] <= pending_dside_accesses_d[i];
        end
      end

      always_comb begin
        pending_dside_accesses_shifted[i] = pending_dside_accesses_q[i];

        if (data_rvalid_i) begin
          if (i != MaxOutstandingDSideAccesses - 1) begin
            pending_dside_accesses_shifted[i] = pending_dside_accesses_q[i + 1];
          end else begin
            pending_dside_accesses_shifted[i] = '0;
          end
        end
      end

      if (i == 0) begin : g_track_first_entry
        always_comb begin
          pending_dside_accesses_d[i] = pending_dside_accesses_shifted[i];

          if (data_req_o && data_gnt_i && !pending_dside_accesses_shifted[i].valid) begin
            pending_dside_accesses_d[i].valid = 1'b1;
            pending_dside_accesses_d[i].is_read = ~data_we_o;
          end
        end
      end else begin : g_track_other_entries
        always_comb begin
          pending_dside_accesses_d[i] = pending_dside_accesses_shifted[i];

          if (data_req_o && data_gnt_i && pending_dside_accesses_shifted[i - 1].valid &&
              !pending_dside_accesses_shifted[i].valid) begin
            pending_dside_accesses_d[i].valid = 1'b1;
            pending_dside_accesses_d[i].is_read = ~data_we_o;
          end
        end
      end
    end

    // We should never start a new data request if we've already got the maximum outstanding. We can
    // start a new request in the same cycle an old one ends, in which case we'll see all pending
    // accesses valid but one will be ending this cycle so the empty slot can be immediately used by
    // the new request.
    `ASSERT(MaxOutstandingDSideAccessesCorrect,
        data_req_o |->
        ~pending_dside_accesses_q[MaxOutstandingDSideAccesses-1].valid | data_rvalid_i)

    // Should only see a request response if we're expecting one
    `ASSERT(PendingAccessTrackingCorrect, data_rvalid_i |-> pending_dside_accesses_q[0])

    if (SecureIbex) begin : g_secure_ibex_mem_assert
      // For SecureIbex responses to both writes and reads must specify rdata and rdata_intg (for
      // writes rdata is effectively ignored by rdata_intg still checked against rdata)
      `ASSERT_KNOWN_IF(IbexDataRPayloadX, {data_rdata_i, data_rdata_intg_i},
          data_rvalid_i)
    end else begin : g_no_secure_ibex_mem_assert
      // Without SecureIbex data_rdata_i and data_rdata_intg_i are only relevant to reads. Check
      // neither are X on a response to a read.
      `ASSERT_KNOWN_IF(IbexDataRPayloadX, {data_rdata_i, data_rdata_intg_i},
          data_rvalid_i & pending_dside_accesses_q[0].is_read)
    end

    // data_err_i and data_tag_i are relevant to both reads and writes. Check neither is X on any
    // response.
    `ASSERT_KNOWN_IF(IbexDataRErrPayloadX, {data_err_i, data_tag_i}, data_rvalid_i)

    `ifdef RVFI
    // Tracking logic and predictor for double_fault_seen_o output, relies on RVFI so only include
    // it where RVFI is available.

    // Returns 1'b1 if the provided instruction decodes to one that would write the sync_exc_bit of
    // the CPUCTRLSTS CSR
    function automatic logic insn_write_sync_exc_seen(logic [31:0] insn_bits);
      return (insn_bits[6:0] == OPCODE_SYSTEM) &&
             (insn_bits[14:12] inside {3'b001, 3'b010, 3'b011, 3'b101}) &&
             (insn_bits[31:20] == CSR_CPUCTRLSTS);
    endfunction

    // Given an instruction that writes the sync_exc_bit of the CPUCTRLSTS CSR along with the value
    // of the rs1 register read for that instruction and the current predicted sync_exc_bit bit
    // return the new value of the sync_exc_bit after the instruction is executed.
    function automatic logic new_sync_exc_bit(logic [31:0] insn_bits, logic [31:0] rs1,
        logic cur_bit);
      logic sync_exc_update_bit;

      sync_exc_update_bit = insn_bits[14] ? 1'b0 : rs1[6];

      case (insn_bits[13:12])
        2'b01: return sync_exc_update_bit;
        2'b10: return cur_bit | sync_exc_update_bit;
        2'b11: return cur_bit & ~sync_exc_update_bit;
        default: return 1'bx;
      endcase
    endfunction

    localparam int DoubleFaultSeenLatency = 3;
    logic [DoubleFaultSeenLatency-1:0] double_fault_seen_delay_buffer;
    logic [DoubleFaultSeenLatency-2:0] double_fault_seen_delay_buffer_q;
    logic                              sync_exc_seen;
    logic                              new_sync_exc;
    logic                              double_fault_seen_predicted;

    assign new_sync_exc                = rvfi_valid & rvfi_trap & ~rvfi_ext_debug_mode;
    assign double_fault_seen_predicted = sync_exc_seen & new_sync_exc;

    // Depending on whether the exception comes from the WB or ID/EX stage the precise timing of the
    // double_fault_seen_o output vs the double fault instruction being visible on RVFI differs. At
    // the earliest extreme it can be asserted the same cycle the instruction is visible on the
    // RVFI.  Buffer the last few cycles of double_fault_seen_o output for checking. We can
    // guarantee the minimum spacing between double_fault_seen_o assertions  (occurring when the
    // first instruction of an exception handler continuously double faults with a single cycle
    // memory access time) is sufficient that we'll only see a single bit set in the delay buffer.
    assign double_fault_seen_delay_buffer = {double_fault_seen_delay_buffer_q, double_fault_seen_o};

    always @(posedge clk_i or negedge rst_ni) begin
      if (!rst_ni) begin
        double_fault_seen_delay_buffer_q <= '0;
        sync_exc_seen <= 1'b0;
      end else begin
        double_fault_seen_delay_buffer_q <=
          double_fault_seen_delay_buffer[DoubleFaultSeenLatency-2:0];

        if (new_sync_exc) begin
          // Set flag when we see a new synchronous exception
          sync_exc_seen <= 1'b1;
        end else if (rvfi_valid && rvfi_insn == 32'h30200073) begin
          // Clear flag when we see an MRET
          sync_exc_seen <= 1'b0;
        end else if (rvfi_valid && insn_write_sync_exc_seen(rvfi_insn)) begin
          // Update predicted sync_exc_seen when the instruction modifies the relevant CPUCTRLSTS
          // CSR bit.
          sync_exc_seen <= new_sync_exc_bit(rvfi_insn, rvfi_rs1_rdata, sync_exc_seen);
        end
      end
    end

    // We should only have a single assertion of double_fault_seen in the delay buffer
    `ASSERT(DoubleFaultSinglePulse, $onehot0(double_fault_seen_delay_buffer))
    // If we predict a double_fault_seen_o we should see one in the delay buffer
    `ASSERT(DoubleFaultPulseSeenOnDoubleFault,
      double_fault_seen_predicted |-> |double_fault_seen_delay_buffer)
    // If double_fault_seen_o is asserted we should see predict one occurring within a bounded time
    `ASSERT(DoubleFaultPulseOnlyOnDoubleFault,
      double_fault_seen_o |-> ##[0:DoubleFaultSeenLatency] double_fault_seen_predicted)
    `endif // RVFI
  `endif

  `ASSERT_KNOWN(IbexIrqX, {irq_software_i, irq_timer_i, irq_external_i, irq_fast_i, irq_nm_i})

  `ASSERT_KNOWN(IbexScrambleKeyValidX, scramble_key_valid_i)
  `ASSERT_KNOWN_IF(IbexScramblePayloadX, {scramble_key_i, scramble_nonce_i}, scramble_key_valid_i)

  `ASSERT_KNOWN(IbexDebugReqX, debug_req_i)
  `ASSERT_KNOWN(IbexFetchEnableX, fetch_enable_i)
  `ASSERT_KNOWN(IbexMcounterEnableWritableX, mcounteren_writable_i)

  // Dummy instructions may only write to register 0, which is a special register when dummy
  // instructions are enabled.
  `ASSERT(WaddrAZeroForDummyInstr, dummy_instr_wb && rf_we_wb |-> rf_waddr_wb == '0)

  // Ensure the crash dump is connected to the correct internal signals
  `ASSERT(CrashDumpCurrentPCConn, crash_dump_o.current_pc === u_ibex_core.pc_id)
  `ASSERT(CrashDumpNextPCConn, crash_dump_o.next_pc === u_ibex_core.pc_if)
  `ASSERT(CrashDumpLastDataAddrConn,
    crash_dump_o.last_data_addr === u_ibex_core.load_store_unit_i.addr_last_q)
  `ASSERT(CrashDumpExceptionPCConn,
    crash_dump_o.exception_pc === (u_ibex_core.cs_registers_i.last_trap_nmi_q ?
      u_ibex_core.cs_registers_i.mnepc_q : u_ibex_core.cs_registers_i.mepc_q))
  `ASSERT(CrashDumpExceptionAddrConn,
    crash_dump_o.exception_addr === (u_ibex_core.cs_registers_i.last_trap_nmi_q ?
      u_ibex_core.cs_registers_i.mnval_q : u_ibex_core.cs_registers_i.mtval_q))

  // Explicit INC_ASSERT due to instantiation of prim_secded_inv_39_32_dec below that is only used
  // by assertions
  `ifdef INC_ASSERT
  if (MemECC) begin : g_mem_ecc_asserts
    logic [1:0] data_ecc_err, instr_ecc_err;

    // Check alerts from memory integrity failures

    prim_secded_inv_39_32_dec u_data_intg_dec (
      .data_i     (data_rdata_core),
      .data_o     (),
      .syndrome_o (),
      .err_o      (data_ecc_err)
    );
    `ASSERT(MajorAlertOnDMemIntegrityErr,
      trvk_rvalid && (|data_ecc_err) |-> ##[0:5] alert_major_bus_o)

    prim_secded_inv_39_32_dec u_instr_intg_dec (
      .data_i     (instr_rdata_core),
      .data_o     (),
      .syndrome_o (),
      .err_o      (instr_ecc_err)
    );
    // Check alerts from memory integrity failures
    `ASSERT(MajorAlertOnIMemIntegrityErr,
      instr_rvalid_i && (|instr_ecc_err) |-> ##[0:5] alert_major_bus_o)
  end
  `endif
endmodule
