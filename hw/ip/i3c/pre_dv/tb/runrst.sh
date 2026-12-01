#!/bin/bash
# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

RTL=../../rtl
PRIM=../../../prim/rtl
PRIMGEN=../../../prim_generic/rtl
xrun -input waves.tcl -access r -incdir $PRIM $PRIM/prim_mubi_pkg.sv $RTL/i3c_consts_pkg.sv $RTL/i3c_reg_pkg.sv $RTL/i3c_pkg.sv $PRIMGEN/prim_flop.sv $PRIMGEN/prim_buf.sv $PRIMGEN/prim_flop_2sync.sv $PRIMGEN/prim_clock_buf.sv $PRIMGEN/prim_clock_inv.sv $PRIMGEN/prim_clock_mux2.sv $RTL/i3c_clock_buf_en.sv $RTL/i3c_clock_inv_en.sv $RTL/i3c_buf_en.sv $RTL/i3c_input_buffers.sv $RTL/i3c_reset_detector.sv tb_rst.sv
