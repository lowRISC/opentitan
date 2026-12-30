CAPI=2:
# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
name: ${instance_vlnv("lowrisc:ip:clkmgr:0.1")}
description: "Top specific clock manager "

filesets:
  files_rtl:
    depend:
      - lowrisc:ip:lc_ctrl_pkg
      - ${instance_vlnv("lowrisc:ip:pwrmgr_pkg")}
      - lowrisc:ip:tlul
      - lowrisc:prim:all
      - lowrisc:prim:buf
      - lowrisc:prim:clock_buf
      - lowrisc:prim:clock_div
      - lowrisc:prim:clock_gating
      - lowrisc:prim:edge_detector
      - lowrisc:prim:lc_sync
      - lowrisc:prim:lc_sender
      - lowrisc:prim:measure
      - ${instance_vlnv("lowrisc:ip:clkmgr_pkg:0.1")}
      - ${instance_vlnv("lowrisc:ip:clkmgr_reg:0.1")}
    files:
      - rtl/clkmgr_part_primary.sv
      - rtl/clkmgr_part_secondary.sv
      - rtl/clkmgr_byp.sv
      - rtl/clkmgr_clk_status.sv
      - rtl/clkmgr_meas_chk.sv
      - rtl/clkmgr_root_ctrl.sv
% if main_clk_div:
      - rtl/clkmgr_sw_div.sv
% endif
      - rtl/clkmgr_trans.sv
    file_type: systemVerilogSource

  files_verilator_waiver:
    depend:
      # common waivers
      - lowrisc:lint:common
      - lowrisc:lint:comportable

  files_ascentlint_waiver:
    depend:
      # common waivers
      - lowrisc:lint:common
      - lowrisc:lint:comportable
    files:
      - lint/clkmgr.waiver
    file_type: waiver

  files_slang_waiver:
    depend:
      # common waivers
      - lowrisc:lint:common
      - lowrisc:lint:comportable

parameters:
  SYNTHESIS:
    datatype: bool
    paramtype: vlogdefine

targets:
  default: &default_target
    filesets:
      - tool_verilator  ? (files_verilator_waiver)
      - tool_ascentlint ? (files_ascentlint_waiver)
      - tool_slang      ? (files_slang_waiver)
      - files_rtl
    # The primary partition has the registers and most of the logic.
    toplevel: clkmgr_part_primary

  lint:
    <<: *default_target
    default_tool: verilator
    parameters:
      - SYNTHESIS=true
    tools:
      verilator:
        mode: lint-only
        verilator_options:
          - "-Wall"
