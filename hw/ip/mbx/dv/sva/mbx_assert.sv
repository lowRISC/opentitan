// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// A module that is bound into the mbx module and checks basic properties of its output ports.
//
// This module is passed the parameters and ports from the mbx module into which it is bound, which
// makes access to the signals more convenient. Using an upwards hierarchical reference would also
// work (with syntax like mbx.intr_mbx_ready_o), but the resulting code in assertions is a bit
// harder to understand.
//
// Note that the ports have the same name as in mbx, which means that output ports of mbx are input
// ports in this module, but have names matching the output name convention.
//
// Note that this has to be a module (rather than an interface) because tlul_assert is itself a
// module.

`include "prim_assert.sv"

module mbx_assert
  import mbx_reg_pkg::*;
  import prim_alert_pkg::alert_rx_t, prim_alert_pkg::alert_tx_t;
  import top_racl_pkg::racl_policy_vec_t, top_racl_pkg::racl_error_log_t;
  import tlul_pkg::tl_h2d_t, tlul_pkg::tl_d2h_t;
#(
  parameter logic [NumAlerts-1:0]           AlertAsyncOn                      = '0,
  parameter int unsigned                    AlertSkewCycles                   = '0,
  parameter int unsigned                    CfgSramAddrWidth                  = '0,
  parameter int unsigned                    CfgSramDataWidth                  = '0,
  parameter int unsigned                    CfgObjectSizeWidth                = '0,
  parameter bit                             DoeIrqSupport                     = '0,
  parameter bit                             DoeAsyncMsgSupport                = '0,
  parameter bit                             EnableRacl                        = '0,
  parameter bit                             RaclErrorRsp                      = EnableRacl,
  parameter top_racl_pkg::racl_policy_sel_t RaclPolicySelVecSoc[NumRegsSoc]   = '{default: '0},
  parameter top_racl_pkg::racl_policy_sel_t RaclPolicySelWinSocWdata          = '0,
  parameter top_racl_pkg::racl_policy_sel_t RaclPolicySelWinSocRdata          = '0,
  parameter top_racl_pkg::racl_policy_sel_t RaclPolicySelVecCore[NumRegsCore] = '{default: '0}
) (
  input wire                            clk_i,
  input wire                            rst_ni,
  input wire                            intr_mbx_ready_o,
  input wire                            intr_mbx_abort_o,
  input wire                            intr_mbx_error_o,
  input wire                            doe_intr_support_o,
  input wire                            doe_intr_en_o,
  input wire                            doe_intr_o,
  input wire                            doe_async_msg_support_o,
  input wire alert_rx_t [NumAlerts-1:0] alert_rx_i,
  input wire alert_tx_t [NumAlerts-1:0] alert_tx_o,
  input wire racl_policy_vec_t          racl_policies_i,
  input wire racl_error_log_t           racl_error_o,
  input wire tl_h2d_t                   core_tl_d_i,
  input wire tl_d2h_t                   core_tl_d_o,
  input wire tl_h2d_t                   soc_tl_d_i,
  input wire tl_d2h_t                   soc_tl_d_o,
  input wire tl_d2h_t                   sram_tl_h_i,
  input wire tl_h2d_t                   sram_tl_h_o
);
  default disable iff !rst_ni;
  default clocking @(posedge clk_i); endclocking

  // The doe_intr_support_o port reports whether DOE interrupts are supported by the mailbox. This
  // is configured through a DoeIrqSupport parameter and must match.
  //
  // Note that the assertion doesn't apply when in reset (although it will remain true): there is no
  // requirement defined in the specification of the module about outputs when in reset.
  DoeIntrSupportCorrect_A:
    assert property (doe_intr_support_o == DoeIrqSupport)
    else `ASSERT_ERROR(DoeIntrSupportCorrect_A)

  // The doe_async_msg_support_o port reports whether the DOE interface has asynchronous message
  // support. This is configured through a DoeAsyncMsgSupport parameter and must match.
  //
  // As with DoeIntrSupportCorrect_A, this is not checked when the module is in reset.
  DoeAsyncMsgSupportCorrect_A:
    assert property (doe_async_msg_support_o == DoeAsyncMsgSupport)
    else `ASSERT_ERROR(DoeAsyncMsgSupportCorrect_A)

  // Assertion module for RoT-side SRAM interface
  tlul_assert #(.EndpointType("Host"))
  u_sram_tlul_assert_core (.clk_i, .rst_ni, .h2d(sram_tl_h_o), .d2h(sram_tl_h_i));

  // Assertion module for RoT-side config interface
  tlul_assert #(.EndpointType("Device"))
  u_core_tlul_assert_device (.clk_i, .rst_ni, .h2d(core_tl_d_i), .d2h(core_tl_d_o));

  // Assertion module for SoC-side config interface
  tlul_assert #(.EndpointType("Device"))
  u_soc_tlul_assert_device (.clk_i, .rst_ni, .h2d(soc_tl_d_i), .d2h(soc_tl_d_o));

  // CSR read and write assertions on ROT-side config interface
  mbx_core_csr_assert_fpv
  mbx_core_csr_assert (.clk_i, .rst_ni, .h2d (core_tl_d_i), .d2h(core_tl_d_o));

  // CSR read and write assertions on SoC-side config interface
  mbx_soc_csr_assert_fpv
  mbx_soc_csr_assert (.clk_i, .rst_ni, .h2d (soc_tl_d_i), .d2h(soc_tl_d_o));
endmodule : mbx_assert
