// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

`ifndef __TL_MACROS_SVH__
`define __TL_MACROS_SVH__

// A helper for INSTANTIATE_TL_IF and INSTANTIATE_TL_IF_DEFAULT.
//
// This creates the wires those macros use, with names <h2d_name> and <d2h_name>.
`define _INSTANTIATE_TL_IF_DECLARE_WIRES(h2d_name, d2h_name) \
   wire tlul_pkg::tl_h2d_t h2d_name;                         \
   wire tlul_pkg::tl_d2h_t d2h_name;

// A helper for INSTANTIATE_TL_IF and the other INSTANTIATE_TL_IF_* macros
//
// This actually instantiates the tl_if with name <if_name>, tracking <clk_name>, <rst_n_name>,
// <h2d_name> and <d2h_name>.
`define _INSTANTIATE_TL_IF_INSTANCE(if_name, clk_name, rst_n_name, h2d_name, d2h_name) \
   tl_if if_name (                                                                     \
     .clk  (clk_name),                                                                 \
     .rst_n(rst_n_name),                                                               \
     .h2d  (h2d_name),                                                                 \
     .d2h  (d2h_name)                                                                  \
   );

// Instantiate a tl_if to represent a TLUL connection to a block
//
// This defines wires called <name>_tl_h2d and <name>_tl_d2h (which should be connected to the
// design) and an interface called <name>_tl_if that uses those wires and tracks <clk> and <rst_n>.
`define INSTANTIATE_TL_IF(name, clk, rst_n)                                                 \
  `_INSTANTIATE_TL_IF_DECLARE_WIRES(``name``_tl_h2d, ``name``_tl_d2h)                       \
  `_INSTANTIATE_TL_IF_INSTANCE(``name``_tl_if, clk, rst_n, ``name``_tl_h2d, ``name``_tl_d2h)

// Instantiate a tl_if to represent the only TLUL connection to a block, with standard names.
//
// This defines wires called tl_h2d and tl_d2h (which should be connected to the design) and an
// interface called tl_if that uses those wires and tracks <clk> and <rst_n>.
`define INSTANTIATE_TL_IF_DEFAULT(clk, rst_n)                    \
  `_INSTANTIATE_TL_IF_DECLARE_WIRES(tl_h2d, tl_d2h)              \
  `_INSTANTIATE_TL_IF_INSTANCE(tl_if, clk, rst_n, tl_h2d, tl_d2h)

// Instantiate a tl_if to represent a TLUL connection to a block (without creating wires)
//
// This creates an interface called <name>_tl_if and connects it to wires called <h2d> and <d2h>
// (which should already be defined as nets).
`define INSTANTIATE_TL_IF_NOWIRES(name, clk, rst_n, h2d, d2h)        \
  `_INSTANTIATE_TL_IF_INSTANCE(``name``_tl_if, clk, rst_n, h2d, d2h)

// Instantiate a tl_if to represent the only TLUL connection to a block (without creating wires)
//
// This creates an interface called tl_if and connects it to wires called tl_h2d and tl_d2h (which
// should already be defined as nets).
`define INSTANTIATE_TL_IF_DEFAULT_NOWIRES(clk, rst_n)             \
  `_INSTANTIATE_TL_IF_INSTANCE(tl_if, clk, rst_n, tl_h2d, tl_d2h)

`endif
