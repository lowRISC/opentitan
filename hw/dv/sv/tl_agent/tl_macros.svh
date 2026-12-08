// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

`ifndef __TL_MACROS_SVH__
`define __TL_MACROS_SVH__

// A helper for INSTANTIATE_TL_IF and INSTANTIATE_TL_IF_DEFAULT
`define _INSTANTIATE_TL_IF_HELPER(full_tl_name, clk_signal, rst_n_signal) \
   wire tlul_pkg::tl_h2d_t ``full_tl_name``_h2d;                          \
   wire tlul_pkg::tl_d2h_t ``full_tl_name``_d2h;                          \
   tl_if ``full_tl_name``_if (                                            \
     .clk  (clk_signal),                                                  \
     .rst_n(rst_n_signal),                                                \
     .h2d  (``full_tl_name``_h2d),                                        \
     .d2h  (``full_tl_name``_d2h)                                         \
   );

// Instantiate a tl_if to represent a TLUL connection to a block
//
// This creates an interface called <tl_name>_tl_if and wires called <tl_name>_tl_h2d and
// <tl_name>_tl_d2h (which should be connected to the design).
`define INSTANTIATE_TL_IF(tl_name, clk_signal, rst_n_signal) \
  `_INSTANTIATE_TL_IF_HELPER(``tl_name``_tl, clk_signal, rst_n_signal)

// Instantiate a tl_if to represent the only TLUL connection to a block
//
// This creates an interface called tl_if and wires called tl_h2d and tl_d2h (which should be
// connected to the design).
`define INSTANTIATE_TL_IF_DEFAULT(clk_signal, rst_n_signal) \
  `_INSTANTIATE_TL_IF_HELPER(tl, clk_signal, rst_n_signal)


`endif
