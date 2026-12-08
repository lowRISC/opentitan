# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
#
# waves.tcl for xcelium
database -open waves.shm -default -shm
probe tb -all -depth all -memories -shm
run
finish 2
