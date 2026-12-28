// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
//

module otbn_keymgr_if_bind_fpv;

  bind otbn_keymgr_if otbn_keymgr_if_assert_fpv i_otbn_keymgr_if_assert_fpv (
    .clk_i,
    .rst_ni,
    .keymgr_app_i,
    .keymgr_app_o,
    .ispr_keymgr_ctrl_wr_i,
    .ispr_keymgr_ctrl_wdata_i,
    .ispr_keymgr_status_rdata_o,
    .ispr_keymgr_msg_s0_l_wr_i,
    .ispr_keymgr_msg_s0_l_wdata_i,
    .ispr_keymgr_msg_s0_h_wr_i,
    .ispr_keymgr_msg_s0_h_wdata_i,
    .ispr_keymgr_msg_s1_l_wr_i,
    .ispr_keymgr_msg_s1_l_wdata_i,
    .ispr_keymgr_msg_s1_h_wr_i,
    .ispr_keymgr_msg_s1_h_wdata_i,
    .ispr_keymgr_msg_s0_l_rd_i,
    .ispr_keymgr_msg_s0_l_rdata_o,
    .ispr_keymgr_msg_s0_h_rdata_o,
    .ispr_keymgr_msg_s1_l_rdata_o,
    .ispr_keymgr_msg_s1_h_rdata_o,
    .sec_wipe_running_i,
    .sec_wipe_ispr_keymgr_msg_s0_l_i,
    .sec_wipe_ispr_keymgr_msg_s0_h_i,
    .sec_wipe_ispr_keymgr_msg_s1_l_i,
    .sec_wipe_ispr_keymgr_msg_s1_h_i,
    .urnd_data_i,
    .sec_wipe_err_o,
    .reg_intg_violation_err_o,
    .state_err_o,
    // Internal signal of otbn_keymgr_if.
    .sec_wipe_detected
  );

endmodule : otbn_keymgr_if_bind_fpv
