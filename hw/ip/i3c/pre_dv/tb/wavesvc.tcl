# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
#
# wavesvc.tcl for vcs
global vpd_fid
set vpd_fid [dump -file "waves.vpd" -type VPD]
dump -add "tb" -fid $vpd_fid -depth 0
run
