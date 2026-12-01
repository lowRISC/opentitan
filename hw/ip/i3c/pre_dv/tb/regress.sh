#!/bin/bash
# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# Choose a simulator.
RUN=./runxc.sh
#RUN=./runvc.sh
# We don't want Caliptra for these tests.
export CAL_RTL=
rm -f results
export I3C_LOG=results
# Simple register/buffer access testing.
export I3C_CFG=scripts/parser;$RUN
export I3C_CFG=scripts/cfg_buffers;$RUN
export I3C_CFG=scripts/cfg_reg_dump;$RUN
export I3C_CFG=scripts/cfg_dxt;$RUN
export I3C_CFG=scripts/cfg_swbuf;$RUN
export I3C_CFG=scripts/cfg_extcaps;$RUN
export I3C_CFG=scripts/cfg_ext_info;$RUN
export I3C_CFG=scripts/cfg_soft_rsts;$RUN
# Very simple I3C bus connectivity testing.
export I3C_CFG=scripts/cfg_dir_drive;$RUN
# Basic I3C Traffic.
export I3C_CFG=scripts/cfg_sdr_r;$RUN
export I3C_CFG=scripts/cfg_sdr_w;$RUN
export I3C_CFG=scripts/cfg_ddr_r;$RUN
export I3C_CFG=scripts/cfg_ddr_w;$RUN
export I3C_CFG=scripts/cfg_scan;$RUN
#
export I3C_CFG=scripts/cfg_crc5_ddr_w;$RUN
export I3C_CFG=scripts/cfg_crc5_ddr_r;$RUN
export I3C_CFG=scripts/cfg_priv_dual_phase;$RUN
#
export I3C_CFG=scripts/cfg_async_evt;$RUN
export I3C_CFG=scripts/cfg_blocking;$RUN
export I3C_CFG=scripts/cfg_ctrl_abt;$RUN
export I3C_CFG=scripts/cfg_setaasa;$RUN
export I3C_CFG=scripts/cfg_setdasa;$RUN
# Simple CCC handling.
export I3C_CFG=scripts/cfg_grp_addr;$RUN
export I3C_CFG=scripts/cfg_getbcr;$RUN
export I3C_CFG=scripts/cfg_getdaa_info;$RUN
export I3C_CFG=scripts/cfg_endisec;$RUN
export I3C_CFG=scripts/cfg_mxl;$RUN
export I3C_CFG=scripts/cfg_rstact_virt;$RUN
# IBI/Hot-Join traffic.
export I3C_CFG=scripts/cfg_crr_hj;$RUN
export I3C_CFG=scripts/cfg_hj_passive;$RUN
export I3C_CFG=scripts/cfg_send_ibi;$RUN
export I3C_CFG=scripts/cfg_prn;$RUN
export I3C_CFG=scripts/cfg_prn_autocmd;$RUN
# The following cannot yet work... the Target requires completion of ENTDAA support.
# export I3C_CFG=scripts/cfg_entdaa;$RUN

# Other miscellaneous functionality.
export I3C_CFG=scripts/cfg_data_sink;$RUN
export I3C_CFG=scripts/cfg_disable;$RUN
export I3C_CFG=scripts/cfg_slow;$RUN
export I3C_CFG=scripts/cfg_hc_scl;$RUN
export I3C_CFG=scripts/cfg_targ_reset;$RUN

# TODO: Change the following tests to perform some automated checking:
# export I3C_CFG=scripts/cfg_timers;$RUN
# TODO: The following definitely need updating and additional work, but can be useful:
# export I3C_CFG=scripts/cfg_dual_ctrl;$RUN
# export I3C_CFG=scripts/cfg_dual_targ;$RUN
# export I3C_CFG=scripts/cfg_getvals;$RUN

# This test takes a long time to reach completion, but there is textual output throughout.
export I3C_CFG=scripts/cfg_stream_sdr;$RUN
# Keep this one at the end of the list because it involves a long delay because of command retrying.
export I3C_CFG=scripts/cfg_nein;$RUN
