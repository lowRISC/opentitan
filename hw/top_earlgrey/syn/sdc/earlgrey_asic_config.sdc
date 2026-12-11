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
# The files are read in this order by chip_earlgrey_asic.sdc.

# Set default value for variables that are not predefined.
if {! [info exists spec_constr]} {
    set spec_constr 1
}

set CLK_PERIOD_FACTOR $CLK_PERIOD_FACTOR ;# clock period over constraining factor
puts "Applying constraints for top level"

# Generic constraint helpers, used here and by the IP-specific constraint files
# sourced below. Looked for next to this file first, so a flow that copies the
# SDC into a build directory stays reproducible, then in the repository.
# `info script` is not usable here because `read_sdc` (called on this file)
# does not set it.
set SDC_UTIL ""
foreach SDC_UTIL_CANDIDATE [list \
    [file join [pwd] sdc util.tcl] \
    [file join [pwd] .. .. syn util.tcl]] {
  if {[file exists ${SDC_UTIL_CANDIDATE}]} {
    set SDC_UTIL [file normalize ${SDC_UTIL_CANDIDATE}]
    break
  }
}
if {${SDC_UTIL} eq ""} {
  # read_sdc swallows a bare `error`, so report it where it will be seen.
  puts "ERROR: cannot find the generic constraint helpers (util.tcl)"
  error "cannot find the generic constraint helpers"
}

# Netlist naming used by the helpers.
# Bit of a prim_subreg: its output port, kept by every tool as the hierarchy is
# preserved (see the pinmux case analysis below).
set ::sdc_cfg(reg_q_pin) {q[%d]}
# Pad attribute flops of the pinmux. PrimeTime sees the mapped netlist after
# change_names (see the pad attribute exceptions at the end of this file), DC
# the elaborated netlist.
if {${synopsys_program_name} eq "pt_shell"} {
  set ::sdc_cfg(pad_attr_pin) {mio_pad_attr_q_reg_%d__%s/Q}
} elseif {${synopsys_program_name} eq "dc_shell"} {
  set ::sdc_cfg(pad_attr_pin) {mio_pad_attr_q_reg[%d][%s]/Q}
}

puts "INFO: sourcing the generic constraint helpers from ${SDC_UTIL}"
source ${SDC_UTIL}
