CAPI=2:
# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
#
# FPV testbench for the clock manager of top_${topname}. Run it with clkmgr_formal_cfg.hjson.
name: ${instance_vlnv("lowrisc:ip:clkmgr_fpv:0.1")}
description: "FPV for the clock manager, top_${topname}"

filesets:
  files_formal:
    depend:
      - lowrisc:ip:tlul
      - lowrisc:prim:all
      - ${instance_vlnv("lowrisc:ip:clkmgr")}
      - ${instance_vlnv("lowrisc:constants:top_pkg")}
      - ${instance_vlnv("lowrisc:constants:top_racl_pkg")}
      - lowrisc:fpv:csr_assert_gen
      - ${instance_vlnv("lowrisc:dv:clkmgr_sva_ifs:0.1")}
    files:
      - vip/clkmgr_assert_fpv.sv
      - tb/clkmgr_tb.sv
      - tb/clkmgr_bind_fpv.sv
    file_type: systemVerilogSource

generate:
  csr_assert_gen:
    generator: csr_assert_gen
    parameters:
      spec: ../data/clkmgr.hjson

targets:
  default: &default_target
    # Only used to produce the file list for Jasper.
    default_tool: icarus
    filesets:
      - files_formal
    generate:
      - csr_assert_gen
    toplevel: clkmgr_tb

  formal:
    <<: *default_target

  lint:
    <<: *default_target
