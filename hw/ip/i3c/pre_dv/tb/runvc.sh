#!/bin/bash
# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
#
# Simple script for running one of the `pre_dv` test scripts with `VCS`.

export RTL=../../rtl
export TB=.
export PRIM=../../../prim/rtl
export PRIMGEN=../../../prim_generic/rtl
export RACL=../../../../top_earlgrey/rtl/autogen
export TOP=../../../../top_earlgrey/rtl
export TLUL=../../../tlul/rtl
# Choose between two styles of output drivers.
# export IO_PKG="$RTL/io_sep/i3c_io_pkg.sv"
export IO_PKG="$RTL/io_vod/i3c_io_pkg.sv"
# Simulation options.
SIM_OPTS="+define+SIMULATION"
# Elaborate and compile.
vcs -full64 -sverilog -debug_access $SIM_OPTS +incdir+$PRIM -f files.f $CAL_RTL
# Simulate the compiled design.
./simv -ucli -do wavesvc.tcl +cfg=${I3C_CFG} +test=${I3C_TEST} +log=${I3C_LOG} +cal_rtl=$I3C_ROOT_DIR
