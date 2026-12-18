# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

##################################################################################
# Flow parameters and top level specific definitions used by the other SDC files #
##################################################################################
# Full constraints for chip_earlgrey_asic, split into:
# - earlgrey_asic_config.sdc:     Defines paths and global parameters, sources util.tcl
# - earlgrey_asic_clocks.sdc:     All clock definitions
# - earlgrey_asic_spi.sdc:        SPI specific top level constraints
# - earlgrey_asic_i3c.sdc:        I3C specific top level constraints
# - earlgrey_asic_cdc.sdc:        CDC related constraints
# - earlgrey_asic_io.sdc:         IO drive/load constraints
# - earlgrey_asic_exceptions.sdc: Case analysis for quasi-static signals, false paths, etc.
#
# The files are read in this order. chip_earlgrey_asic.sdc sets the parameters below to the
# OpenTitan defaults and reads the files. A flow can also read the files directly, e.g. to add
# technology specific constraints in between, as long as clocks that must be in the clock groups
# of earlgrey_asic_cdc.sdc exist before it.
#
# The following parameters must get set before this file is sourced (e.g., in chip_earlgrey_asic.sdc
# or a technology specific SDC file). Note that we do not fix hold timing in this flow.
# - SETUP_CLOCK_UNCERTAINTY
# - MAIN_TCK_TARGET_PERIOD
# - USB_TCK_TARGET_PERIOD
# - IO_TCK_TARGET_PERIOD
# - SYSRST_MAXDELAY
# - AON_TCK_TARGET_PERIOD
# - JTAG_TCK_TARGET_PERIOD
# - SPI_DEV_TCK
# - SPI_DEV_HC_TCK
# - SPI_DEV_SLOW_PASS_TCK
# - SPI_DEV_FAST_PASS_TCK
# - BUF_CLK_PIN
#   - We need the technology dependent clock pin name of buffers. Used by SPI constraints.
# Optional:
# - synopsys_program_name: the Synopsys tool, several constraints differ for pt_shell, dc_shell
#   and icc2_shell (default: dc_shell)
# - IS_CDC_RUN: 1 skips the constraints that CDC and RDC runs do not need (default: 0)
# - ::sdc_cfg: netlist naming used by the helpers in util.tcl (defaults below)
# - CLK_PERIOD_FACTOR, MAIN_TCK_FACTOR: overconstraining factors (defaults below)
# - MAIN_GROUP_CLOCKS: MAIN_CLK and the clocks derived from it that are synchronous to it
#   (default: MAIN_CLK), used by the clock groups in earlgrey_asic_cdc.sdc
# - PAD_MACRO_PATTERN: name pattern of the pad cells in the technology pad wrappers, matched
#   hierarchically (default: *.u_pad), they get set_dont_touch in earlgrey_asic_io.sdc
# - PAD_ATTR_DEFAULT: attributes pinned on the MIO pads without fixed attributes, see
#   earlgrey_asic_io.sdc (default: all free)
# - pad_input_transition, pad_output_load: board-level input transition (ns) and output load (pF)
#   of the pads (earlgrey_asic_io.sdc). Default: 1.0ns and 10.0pF, unless the technology gives a
#   driver and load in their place:
#   - input_driving_cell, output_load_pin: pad or standard cell driver and load
#   - input_driving_pin: output pin of input_driving_cell (default: chosen by the tool)
# - i3c_bus_load: load of the I3C pads in pF, replaces the load above for them (default: 50.0 as
#   per the I3C Basic specification)
# - CHIP_SDC_DIR: directory of these files, set by chip_earlgrey_asic.sdc (default: the directory
#   of this file), used to find the OpenTitan scripts below
#
# The generic constraint helpers (hw/syn/util.tcl) and the I3C procedures
# (hw/ip/i3c/syn/i3c_constraints.tcl) are required. They are looked for in CHIP_SDC_DIR first,
# where a flow that copies these files copies them too, then in the aforementioned repository
# directories, relative to CHIP_SDC_DIR (hw/top_earlgrey/syn/sdc).

puts "Applying constraints for ASIC top level"

# Set default value for variables that are not predefined.
# Several constraints differ per Synopsys tool. Without one, take the Design Compiler branches.
# chip_earlgrey_asic.sdc sets an empty name instead, so that other tools take the generic
# branches.
if {! [info exists synopsys_program_name]} {
  set synopsys_program_name "dc_shell"
}
if {! [info exists spec_constr]} {
  set spec_constr 1
}

# Clock overconstraining factor for
# - USB_CLK
# - IO_CLK
# - AON_CLK
# - JTAG_TCK
# - AST_EXT_CLK
if {! [info exists CLK_PERIOD_FACTOR]} {
  set CLK_PERIOD_FACTOR 0.95
}

# Clock overconstraining for main clock
if {! [info exists MAIN_TCK_FACTOR]} {
  set MAIN_TCK_FACTOR 0.85
}

# Variables abstracting absolute paths
# Note: The clock sdc part defines additional hard coded paths. Adapt when RTL changes.
set PD_MAIN              top_earlgrey/earlgrey_pd_main
set PD_AON               top_earlgrey/earlgrey_pd_aon
set MAIN_CLK_PIN         ${PD_MAIN}/u_ast_part_primary/clk_src_sys_o
set MAIN_RST_PIN         POR_N
set IO_CLK_PIN           ${PD_MAIN}/u_ast_part_primary/clk_src_io_o
set IO_DIV4_CLK_PATH     ${PD_MAIN}/u_clkmgr_part_primary/u_no_scan_io_div4_div/clk_o
set USB_CLK_PIN          ${PD_MAIN}/u_ast_part_primary/clk_src_usb_o
set USB_INSTANCE         ${PD_MAIN}/u_usbdev
set SYSRST_CTRL_INSTANCE ${PD_AON}/u_sysrst_ctrl
set AON_CLK_PIN          ${PD_AON}/u_ast_part_secondary/clk_src_aon_o
# JTAG TCK is strapped onto IOA5 (MioPadIoa5 = 17)
set JTAG_CLK_PIN         IOA5
set AST_EXT_CLK_PIN      IOC6
set PINMUX_INSTANCE      ${PD_AON}/u_pinmux_part_primary
set PINMUX_PARTITIONS    top_earlgrey/earlgrey_pd_*/u_pinmux_part_*
set SPI_DEVICE_INSTANCE  ${PD_MAIN}/u_spi_device
set SPI_HOST1_INSTANCE   ${PD_MAIN}/u_spi_host1

if {! [info exists MAIN_GROUP_CLOCKS]} {
  set MAIN_GROUP_CLOCKS {MAIN_CLK}
}

##############################
# Generic constraint helpers #
##############################
# Directory which contains the constraint chunks (including this file). If the top-level sdc did
# not set it, derive it here. Either from `info script`, which is available if this file has
# been loaded with `source`, or through `pwd` as a fallback.
if {! [info exists CHIP_SDC_DIR]} {
  if {[info script] ne ""} {
    set CHIP_SDC_DIR [file dirname [file normalize [info script]]]
  } else {
    set CHIP_SDC_DIR [pwd]
  }
}

# Find the path of a script or sdc, in two possible locations:
# - `sdc_dir` (CHIP_SDC_DIR) for synthesis flows that do a flat copy of all required files
#   into one directory
# - construct the path of the requested file within the OpenTitan repository, relative to
#   `sdc_dir` (CHIP_SDC_DIR). For this, repo_dir/name must be the path of the requested
#   file in the hw/ directory tree of the repo.
proc chip_sdc_find_script {sdc_dir name repo_dir} {
  foreach dir [list ${sdc_dir} [file join ${sdc_dir} .. .. .. {*}${repo_dir}]] {
    set path [file join ${dir} ${name}]
    if {[file exists ${path}]} {
      set path [file normalize ${path}]
      puts "INFO: using ${path}"
      return ${path}
    }
  }
  # read_sdc swallows a bare `error`, so report it where it will be seen.
  puts "ERROR: cannot find ${name} in ${sdc_dir} or the repository"
  error "cannot find ${name}"
}

# Used by the SPI and I3C constraints and by the I3C procedures.
set SDC_UTIL [chip_sdc_find_script ${CHIP_SDC_DIR} util.tcl {syn}]

# Netlist naming used by the helpers, unless set before this file. The defaults are for the
# elaborated netlist, where the register pins are lower case:
# - bit of a prim_subreg: its output port, kept as the hierarchy is preserved
# - pad attribute flops of the pinmux: <signal>_reg[<pad>][<field>]
if {![info exists ::sdc_cfg(reg_q_pin)]} {
  set ::sdc_cfg(reg_q_pin) {q[%d]}
}
if {![info exists ::sdc_cfg(pad_attr_pin)]} {
  set ::sdc_cfg(pad_attr_pin) {mio_pad_attr_q_reg[%d][%s]/q}
}

source ${SDC_UTIL}
