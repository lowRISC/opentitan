// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

`include "clkmgr_base_vseq.sv"
`include "clkmgr_clk_status_vseq.sv"
`include "clkmgr_common_vseq.sv"
`include "clkmgr_frequency_timeout_vseq.sv"
`include "clkmgr_frequency_vseq.sv"
% if ext_clk_bypass:
`include "clkmgr_extclk_vseq.sv"
% endif
% if main_clk_div:
`include "clkmgr_main_clk_div_vseq.sv"
`include "clkmgr_main_clk_div_fault_vseq.sv"
% endif
`include "clkmgr_peri_vseq.sv"
`include "clkmgr_regwen_vseq.sv"
`include "clkmgr_smoke_vseq.sv"
`include "clkmgr_stress_all_vseq.sv"
`include "clkmgr_trans_vseq.sv"
