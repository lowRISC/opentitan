// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
//

module otbn_kmac_if_bind_fpv;


  bind otbn_kmac_if otbn_kmac_if_assert_fpv i_otbn_kmac_if_assert_fpv (
    .clk_i,
    .rst_ni,
    .app_req_o,
    .app_rsp_i,
    .ispr_kmac_status_wr_i,
    .ispr_kmac_status_wdata_i,
    .ispr_kmac_ctrl_wr_i,
    .ispr_kmac_ctrl_wdata_i,
    .ispr_kmac_cfg_wr_i,
    .ispr_kmac_cfg_wdata_i,
    .ispr_kmac_strb_wr_i,
    .ispr_kmac_strb_wdata_i,
    .ispr_kmac_status_rdata_o,
    .ispr_kmac_cfg_rdata_o,
    .ispr_kmac_strb_rdata_o,
    .ispr_kmac_data_s0_wr_i,
    .ispr_kmac_data_s0_wdata_i,
    .ispr_kmac_data_s1_wr_i,
    .ispr_kmac_data_s1_wdata_i,
    .ispr_kmac_data_s0_rd_i,
    .ispr_kmac_data_s0_rdata_o,
    .ispr_kmac_data_s1_rd_i,
    .ispr_kmac_data_s1_rdata_o,
    .sec_wipe_running_i,
    .sec_wipe_ispr_kmac_data_s0_i,
    .sec_wipe_ispr_kmac_data_s1_i,
    .urnd_data_i,
    .sec_wipe_err_o,
    .reg_intg_violation_err_o,
    .state_err_o,
    .state_q(state_q)
  );


endmodule : otbn_kmac_if_bind_fpv
