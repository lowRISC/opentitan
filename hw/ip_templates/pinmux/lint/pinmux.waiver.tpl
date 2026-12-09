# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
#
# waiver file for pinmux
% if not enable_boundary_scan_bypass:

waive -rules {CLOCK_USE} -regexp {is connected to 'pinmux_part_secondary' port 'clk_i', and used as a clock} ${"\\"}
      -comment "The secondary partition does not use its clock yet."

waive -rules {RESET_USE} -regexp {is connected to 'pinmux_part_secondary' port 'rst_ni', and used as an asynchronous reset} ${"\\"}
      -comment "The secondary partition does not use its reset yet."
% endif
% if enable_strap_sampling:

waive -rules RESET_MUX -location {pinmux_strap_sampling.sv} -regexp {Asynchronous reset 'rst_ni' reaches a multiplexer here, used as a reset at pinmux_strap_sampling} ${"\\"}
      -comment "This is a clock mux for DFT."

waive -rules {CLOCK_DRIVER CLOCK_MUX} -location {pinmux_jtag_buf.sv} -regexp {'tck_gated' is driven by instance 'u_prim_and2_tck' of module 'prim_and2', and used as a clock 'tck_i' at dmi_jtag_tap.sv} ${"\\"}
      -comment "TCK is gated per TAP by a hand-instantiated prim_and2 cell inside pinmux_jtag_buf, enabled by the TAP Selection Mux, before being re-buffered onto req_o.tck by prim_clock_buf."
% endif
