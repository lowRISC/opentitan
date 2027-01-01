// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

package csrng_env_pkg;
  // dep packages
  import uvm_pkg::*;
  import top_pkg::*;
  import dv_utils_pkg::*;
  import push_pull_agent_pkg::*;
  import csrng_agent_pkg::*;
  import dv_lib_pkg::*;
  import tl_agent_pkg::*;
  import cip_base_pkg::*;
  import csr_utils_pkg::*;
  import csrng_ral_pkg::*;
  import aes_model_dpi_pkg::*;
  import prim_mubi_pkg::*;
  import entropy_src_pkg::*;
  import csrng_pkg::*;
  import lc_ctrl_pkg::*;

  // macro includes
  `include "uvm_macros.svh"
  `include "dv_macros.svh"

  // The maximum number of HW apps supported by the environment
  parameter int unsigned MaxNumHwApps = 4;

  // The maximum number of apps supported by the environment
  parameter int unsigned MaxNumApps = MaxNumHwApps + 1;

  // parameters
  parameter uint     NUM_ALERTS                 = 2;
  parameter string   LIST_OF_ALERTS[NUM_ALERTS] = {"recov_alert","fatal_alert"};
  parameter uint     KEY_LEN                    = 256;
  parameter uint     BLOCK_LEN                  = 128;
  parameter uint     CTR_LEN                    = 32;
  parameter uint     RSD_CTR_LEN                = 32;
  parameter cs_keymgr_div_t LC_HW_DEBUG_EN_ON_DATA = {
    256'hfc827b4156bf4dcdaef8f4d6faf53fd50067750a9bf9a4519342ed0780a45be0,
    128'h07fb3e51ae9af6a7246865cb385c7b8a
  };
  parameter cs_keymgr_div_t LC_HW_DEBUG_EN_OFF_DATA = {
    256'h6f2027d7f6e841153db471eed732b5f6fc5cbc10b8732bbb9b6c7a44e293627e,
    128'h6e550307f59bfcb7c69a2ab37815951d
  };
  parameter uint     CSRNG_CMD_STS_WIDTH        = 3;

  // types
  typedef enum int {
    CmdReqDone = 0,
    EntropyReq = 1,
    HwInstExc  = 2,
    FifoErr    = 3
  } csrng_intr_e;

  typedef enum int {
    invalid_enable         = 0,
    invalid_sw_app_enable  = 1,
    invalid_read_int_state = 2
  } invalid_mubi_e;

  // Keep these in groups and with ascending encodings as csrng_env_cfg refers to
  // ranges of certain errors to define the distribution of error codes to test.
  typedef enum int {
    sfifo_cmd_error      = 0,
    sfifo_genbits_error  = 1,
    cmd_stage_sm_error   = 2,
    main_sm_error        = 3,
    ctr_drbg_sm_error    = 4,
    aes_cipher_sm_error  = 5,
    ctr_error            = 6,
    fifo_write_error     = 7,
    fifo_read_error      = 8,
    fifo_state_error     = 9
  } fatal_err_e;

  typedef enum int {
    // ERR_CODE
    sfifo_cmd_err           = 0,
    sfifo_genbits_err       = 1,
    cmd_stage_sm_err        = 2,
    main_sm_err             = 3,
    ctr_drbg_sm_err         = 4,
    aes_cipher_sm_err       = 5,
    ctr_err                 = 6,
    fifo_write_err          = 7,
    fifo_read_err           = 8,
    fifo_state_err          = 9,
    // ERR_CODE_TEST
    sfifo_cmd_err_test      = 10,
    sfifo_genbits_err_test  = 11,
    cmd_stage_sm_err_test   = 12,
    main_sm_err_test        = 13,
    ctr_drbg_sm_err_test    = 14,
    aes_cipher_sm_err_test  = 15,
    ctr_err_test            = 16,
    fifo_write_err_test     = 17,
    fifo_read_err_test      = 18,
    fifo_state_err_test     = 19
  } err_code_e;

  // These encodings must match the respective bit position of each
  // field in the regfile/IP hjson.
  typedef enum int {
    SFIFO_CMD_ERR      = 0,
    SFIFO_GENBITS_ERR  = 1,
    CMD_STAGE_SM_ERR   = 20,
    MAIN_SM_ERR        = 21,
    CTR_DRBG_SM_ERR    = 22,
    AES_CIPHER_SM_ERR  = 25,
    CTR_ERR            = 26,
    FIFO_WRITE_ERR     = 28,
    FIFO_READ_ERR      = 29,
    FIFO_STATE_ERR     = 30
  } err_code_bit_e;

  typedef enum int {
    ENABLE_FIELD_ALERT              = 0,
    SW_APP_ENABLE_FIELD_ALERT       = 1,
    READ_INT_STATE_FIELD_ALERT      = 2,
    WRITE_INT_STATE_FIELD_ALERT     = 3,
    FIPS_FORCE_ENABLE_FIELD_ALERT   = 4,
    ACMD_FLAG0_FIELD_ALERT          = 5,
    GEN_ABORT_INVALID_ALERT         = 6,
    GEN_ABORT_FIELD_ALERT           = 7,
    INT_STATE_HALT_FIELD_ALERT      = 8,
    INT_STATE_OVERWRITE_ALERT       = 9,
    INT_STATE_NUM_INVALID_ALERT     = 10,
    CS_BUS_CMP_ALERT                = 12,
    CMD_STAGE_INVALID_ACMD_ALERT    = 13,
    CMD_STAGE_INVALID_GEN_CMD_ALERT = 14,
    CMD_STAGE_INVALID_CMD_SEQ_ALERT = 15,
    CMD_STAGE_RESEED_CNT_ALERT      = 16
  } recov_alert_bit_e;

  typedef enum int {
    sfifo_cmd     = 0,
    sfifo_genbits = 1
  } which_fifo_e;

  typedef enum int {
    fifo_write = 0,
    fifo_read  = 1,
    fifo_state = 2
  } which_fifo_err_e;

  typedef enum int {
    fsm_sparse  = 0,
    fsm_redun   = 1,
    ctrl_sparse = 2,
    ctr_redun   = 3
  } which_aes_cm_e;

  typedef enum int {
    ctr_drbg_cnt     = 0,
    state_db_reg_ptr = 1
  } which_cnt_e;

  // functions

  // package sources
  `include "csrng_env_cfg.sv"
  `include "csrng_env_cov.sv"
  `include "csrng_virtual_sequencer.sv"
  `include "csrng_scoreboard.sv"
  `include "csrng_env.sv"
  `include "csrng_vseq_list.sv"

endpackage
