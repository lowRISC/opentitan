// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

package kmac_env_pkg;
  // dep packages
  import uvm_pkg::*;
  import top_pkg::*;
  import dv_utils_pkg::*;
  import dv_lib_pkg::*;
  import dv_base_reg_pkg::*;
  import tl_agent_pkg::*;
  import str_utils_pkg::*;
  import test_vectors_pkg::*;
  import digestpp_dpi_pkg::*;
  import cip_base_pkg::*;
  import csr_utils_pkg::*;
  import push_pull_agent_pkg::*;
  import kmac_app_agent_pkg::*;
  import kmac_ral_pkg::*;
  import kmac_pkg::*;
  import keymgr_dpe_pkg::*;
  import key_sideload_agent_pkg::*;
  import sec_cm_pkg::*;

  // macro includes
  `include "uvm_macros.svh"
  `include "dv_macros.svh"

  // parameters

  // max number of shares in design
  parameter int KMAC_NUM_SHARES = 2;

  parameter int KMAC_NUM_KEYS_PER_SHARE = 16;

  parameter int KMAC_NUM_PREFIX_WORDS = 11;

  // share1 of the 1600-bit KMAC state memory
  parameter bit [TL_AW-1:0] KMAC_STATE_SHARE0_BASE = 32'h400;
  parameter bit [TL_AW-1:0] KMAC_STATE_SHARE0_END  = 32'h4C7;

  // share2 of the 1600-bit KMAC state memory
  parameter bit [TL_AW-1:0] KMAC_STATE_SHARE1_BASE = 32'h500;
  parameter bit [TL_AW-1:0] KMAC_STATE_SHARE1_END  = 32'h5C7;

  // base and end addresses of the KAMC message FIFO.
  parameter bit [TL_AW-1:0] KMAC_FIFO_BASE = 32'h800;
  parameter bit [TL_AW-1:0] KMAC_FIFO_END = 32'hFFC;

  // width and depth of the msgfifo
  parameter int KMAC_FIFO_DEPTH = kmac_pkg::MsgFifoDepth;
  parameter int KMAC_FIFO_WIDTH = kmac_pkg::MsgWidth;

  parameter int KMAC_FIFO_WORDS_PER_ENTRY = KMAC_FIFO_WIDTH / TL_DW;

  parameter int KMAC_FIFO_BYTES_PER_ENTRY = KMAC_FIFO_WIDTH / 8;

  parameter int KMAC_FIFO_NUM_WORDS = KMAC_FIFO_DEPTH * KMAC_FIFO_WORDS_PER_ENTRY;

  parameter int KMAC_FIFO_NUM_BYTES = KMAC_FIFO_NUM_WORDS * 4;

  // Represents the max bit-width of some value to be encoded with either
  // `right_encode()` or `left_encode()`.
  parameter int MAX_ENCODE_WIDTH = 2040;

  parameter uint HASH_CNT_WIDTH = 10;
  // alerts
  parameter uint NUM_ALERTS = 2;
  parameter string LIST_OF_ALERTS[NUM_ALERTS] = {"recov_operation_err", "fatal_fault_err"};

  parameter uint NUM_EDN = 1;

  parameter uint NUM_APP_INTF = 4;
  parameter app_config_t APP_CFG[NUM_APP_INTF] =
    '{kmac_pkg::AppCfgKeyMgr, kmac_pkg::AppCfgLcCtrl,
      kmac_pkg::AppCfgRomCtrl, kmac_pkg::AppCfgOtbn};

  /////////////////////////////
  // Timing Model Parameters //
  /////////////////////////////
  // Will include information related to both the keccak datapath and the entropy system,
  // as both directly relate to how many cycles a given hash operation will take

  // Existing parameters:
  //
  // sha3_pkg::MsgWidth = 64 -> width of internal datapath
  //
  // sha3_pkg::StateW = 1600 -> represents width of Keccak state

  // keccak datapath (lane) size
  localparam int W = sha3_pkg::StateW / 25;

  // log_2(W)
  localparam int L = $clog2(W);

  // interrupt types
  typedef enum int {
    KmacDone = 0,
    KmacFifoEmpty = 1,
    KmacErr = 2,
    KmacNumIntrs = 3
  } kmac_intr_e;

  // CFG csr bit positions
  typedef enum int {
    KmacEn = 0,
    KmacStrengthLSB = 1,
    KmacStrengthMSB = 3,
    KmacModeLSB = 4,
    KmacModeMSB = 5,
    KmacMsgEndian = 8,
    KmacStateEndian = 9,
    KmacSideload = 12,
    KmacFastEntropy = 19,
    KmacErrProcessed = 25
  } kmac_cfg_e;

  // ENTROPY_CFG csr bit positions
  typedef enum int {
    KmacEntropyBootMode = 0,
    KmacEntropyMode = 1,
    KmacEntropyIgnoreCmdEntropyReq = 2,
    KmacEntropyEdnModeRefreshThresholdLSB = 16,
    KmacEntropyEdnModeRefreshThresholdMSB = 25
  } kmac_entropy_cfg_e;

  // STATUS csr bit positions
  typedef enum int {
    KmacStatusSha3Idle = 0,
    KmacStatusSha3Absorb = 1,
    KmacStatusSha3Squeeze = 2,
    // STATE-window ownership/readability bits used by the claim-aware software state model.
    KmacStatusSha3Stopped = 3,
    KmacStatusStateWrite = 4,
    KmacStatusFifoDepthLSB = 8,
    KmacStatusFifoDepthMSB = 12,
    KmacStatusFifoEmpty = 14,
    KmacStatusFifoFull = 15,
    KmacStatusEntropyReady = 20,
    KmacStatusEntropyReseeding = 21
  } kmac_status_e;

  typedef enum int {
    KmacCmdIdx = 5,
    KmacEntropyReqIdx = 8,
    KmacHashCntClrIdx = 9,
    // CMD.err_processed is bit 10 in CMD (distinct from CFG.ENTROPY_READY / CFG fields).
    KmacCmdErrProcessedIdx = 10
  } kmac_cmd_idx_e;

  typedef enum int {
    AppKeymgr,
    AppLc,
    AppRom,
    AppOtbn
  } kmac_app_e;

  // Scoreboard's abstract app-FSM states. Values are local model encodings (not RTL sparse-FSM
  // encodings); the added StError* entries model the static service-rejected path and key-invalid
  // recovery path through request/response handshakes, SW acknowledgement, and idle.
  typedef enum bit [9:0] {
    StIdle                  = 10'b1011011010,
    StAppCfg                = 10'b0001010000,
    StAppMsg                = 10'b0001011111,
    StAppOutLen             = 10'b1011001111,
    StAppProcess            = 10'b1000100110,
    StAppWait               = 10'b0010010110,
    StAppPushDigest         = 10'b0000000001,
    StAppFinish             = 10'b0000000010,
    // Error handling for static apps:
    // - rejected configuration: accept the final request, handshake its error, return to idle;
    // - invalid key: accept the request, handshake its error, wait for SW and SHA3 recovery.
    StErrorAwaitMsg         = 10'b0000000011,
    StErrorNotify           = 10'b0000000100,
    StErrorFinish           = 10'b0000000101,
    StErrorAwaitSw          = 10'b0000000110,
    StErrorAwaitAbsorbed    = 10'b0000000111,
    StSw                    = 10'b0111111111,
    StErrorKeyNotValid      = 10'b1001110100,
    StError                 = 10'b1101011101
  } kmac_app_st_e;

  typedef enum bit [23:0] {
    kmac_cmd_idx = 0,
    kmac_st_idx = 8
  } kmac_err_info_idx_e;

  typedef struct packed {
    bit [4:0] padded_zeros_0;
    bit sw_err;       // Field that recommended to fill
    bit mode_strength_err;
    bit prefix_err;
    bit [4:0] padded_zeros_1;
    bit [2:0] StL;    // Field that recommended to fill
    bit [1:0] padded_zeros_2;
    bit [5:0] sw_cmd; // Field that recommended to fill
  } kmac_sw_cmd_seq_err_info_t;

  typedef virtual key_sideload_if sideload_vif;
  typedef virtual kmac_if         kmac_vif;

  // Helper functions that returns the KMAC key size in bytes/words/blocks
  function automatic int get_key_size_bytes(kmac_pkg::key_len_e len);
    case (len)
      Key128: return 16;
      Key192: return 24;
      Key256: return 32;
      Key384: return 48;
      Key512: return 64;
      default: `uvm_fatal("kmac_env_pkg", $sformatf("%0d is an invalid key length", len))
    endcase
  endfunction

  function automatic int get_key_size_words(kmac_pkg::key_len_e len);
    return (get_key_size_bytes(len) / 4);
  endfunction

  function automatic int get_key_size_blocks(kmac_pkg::key_len_e len);
    return (get_key_size_words(len) / 2);
  endfunction

  // package sources
  `include "kmac_env_cfg.sv"
  `include "kmac_env_cov.sv"
  `include "kmac_virtual_sequencer.sv"
  `include "kmac_scoreboard.sv"
  `include "kmac_env.sv"
  `include "kmac_vseq_list.sv"

endpackage
