// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

package rram_ctrl_env_pkg;
  // Dep packages
  import uvm_pkg::*;
  import top_pkg::*;
  import dv_utils_pkg::*;
  import tl_agent_pkg::*;
  import otp_macro_agent_pkg::*;
  import dv_lib_pkg::*;
  import cip_base_pkg::*;
  import dv_base_reg_pkg::*;
  import csr_utils_pkg::*;
  import rram_ctrl_core_ral_pkg::*;
  import rram_ctrl_host_ral_pkg::*;
  import rram_macro_prim_ral_pkg::*;
  import rram_ctrl_bkdr_util_pkg::rram_ctrl_otp_bkdr_util;
  import otp_ctrl_macro_pkg::otp_macro_addr_t;
  import otp_ctrl_macro_pkg::otp_macro_size_t;
  import otp_ctrl_macro_pkg::otp_macro_data_t;
  import otp_ctrl_macro_pkg::OtpDepth;
  import otp_ctrl_macro_pkg::OtpWidth;

  import prim_mubi_pkg::mubi4_t;
  import prim_mubi_pkg::MuBi4False;
  import prim_mubi_pkg::MuBi4True;

  import otp_ctrl_pkg::NvmKeyWidth;

  import rram_ctrl_pkg::DataWidth;
  import rram_ctrl_pkg::WordsPerPage;
  import rram_ctrl_pkg::TotalDataPages;
  import rram_ctrl_pkg::TotalInfoPages;
  import rram_ctrl_pkg::OtpStartPage;
  import rram_ctrl_pkg::NumOutstandingRdReq;
  import rram_ctrl_pkg::rram_op_e;
  import rram_ctrl_pkg::RramOpRead, rram_ctrl_pkg::RramOpWrite, rram_ctrl_pkg::RramOpRewrite;
  import rram_ctrl_pkg::rram_part_e, rram_ctrl_pkg::RramPartData, rram_ctrl_pkg::RramPartInfo;

  import nvm_otp_key_agent_pkg::nvm_otp_key_agent_cfg;
  import nvm_otp_key_agent_pkg::nvm_otp_key_rsp_seq_item;
  import nvm_otp_key_agent_pkg::nvm_otp_key_agent;

  import mem_bkdr_util_pkg::mem_bkdr_util;
  import rram_ctrl_bkdr_util_pkg::rram_ctrl_bkdr_util;

  import rram_ctrl_reg_pkg::NumRegions;
  import rram_ctrl_reg_pkg::NumDataPages;
  import rram_ctrl_reg_pkg::NumInfoPages;
  import rram_ctrl_reg_pkg::NumEmulInfoRegions;
  import rram_ctrl_reg_pkg::NumEmulInfoSubregions;

  import rram_ctrl_bkdr_util_pkg::rram_ctrl_bkdr_util;

  // Macro includes
  `include "uvm_macros.svh"
  `include "dv_macros.svh"

  // Parameters
  parameter uint   NUM_ALERTS = 5;
  parameter string LIST_OF_ALERTS[NUM_ALERTS] = {
    "recov_err",
    "fatal_std_err",
    "fatal_err",
    "fatal_macro_err",
    "recov_macro_err"
  };

  // Frequency of the OTP interface clock (clk_otp_i). The testbench uses this to configure
  // otp_clk_rst_if directly.
  parameter uint OTP_CLK_FREQ_MHZ = 24;

  // Number of OTP words that share an integrity byte
  parameter int unsigned OtpWordsPerIntgBlock = rram_ctrl_pkg::OtpIntgDataWidth / OtpWidth;

  // The OTP data covered by one integrity byte
  typedef bit [rram_ctrl_pkg::OtpIntgDataWidth-1:0] otp_intg_block_t;

  typedef enum bit [1:0] {
    AddrRead  = 0,
    AddrWrite = 1,
    DataRead  = 2,
    DataWrite = 3
  } tl_phase_e;

  // Bit positions of the interrupts in intr_state/intr_enable/intr_test, matching
  // the order of the `interrupt_list` entries in data/rram_ctrl.hjson.
  typedef enum int {
    WrEmpty         = 0,
    WrLvl           = 1,
    RdFull          = 2,
    RdLvl           = 3,
    OpDone          = 4,
    Corr1Err        = 5,
    Corr2Err        = 6,
    NumRramCtrlIntr = 7
  } rram_ctrl_intr_e;

  // What an OTP write does to the words it targets, for coverage.
  typedef enum int {
    OtpWriteToBlank,    // The words were blank (all zero).
    OtpWriteAddsBits,   // The words were already programmed, and the write sets more bits.
    OtpWriteNoNewBits,  // The words were already programmed, and the write sets no new bits.
    OtpWriteClearsBits  // The write tries to clear a set bit, so it fails with WriteBlankError.
  } otp_write_kind_e;

  `include "rram_ctrl_env_cfg.sv"
  `include "rram_ctrl_env_cov.sv"
  `include "rram_ctrl_virtual_sequencer.sv"
  `include "rram_ctrl_reg_predictor_filter.sv"
  `include "rram_partition_model.svh"
  `include "rram_ctrl_reg_cbs.svh"
  `include "rram_ctrl_scoreboard.sv"
  `include "rram_ctrl_env.sv"
  `include "rram_ctrl_vseq_list.sv"
endpackage : rram_ctrl_env_pkg
