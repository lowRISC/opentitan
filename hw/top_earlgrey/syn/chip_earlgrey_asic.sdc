# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
#
# Design constraints for the Earlgrey 2 ASIC (chip_earlgrey_asic)
#
# Sets the parameters of the constraint set to sensible defaults and reads its files, in
# this order:
# - earlgrey_asic_config.sdc:     Defines paths and global parameters, sources util.tcl
# - earlgrey_asic_clocks.sdc:     All clock definitions
# - earlgrey_asic_spi.sdc:        SPI specific top level constraints
# - earlgrey_asic_i3c.sdc:        I3C specific top level constraints
# - earlgrey_asic_cdc.sdc:        CDC related constraints
# - earlgrey_asic_io.sdc:         IO drive/load constraints
# - earlgrey_asic_exceptions.sdc: Case analysis for quasi-static signals, false paths, etc.
#
# earlgrey_asic_config.sdc lists most parameters used in the set.
# Each parameter value below is only a default: A value set before this file gets loaded, e.g.,
# in a technology setup file, takes precedence. Technology-specific constraints that only add to
# this set can be read after this file.
# However, a flow that has to add constraints between the individual files of this set, e.g.,
# clocks that join the clock groups of earlgrey_asic_cdc.sdc, must read the files directly
# instead of through the loop at the end of this file.
#
# Note that we do not fix hold timing in this flow.

puts "Applying constraints for chip_earlgrey_asic"

#########
# Tools #
#########

# Several constraints differ per Synopsys tool. Other tools take the generic branches.
if {! [info exists synopsys_program_name]} {
  set synopsys_program_name ""
}

# Netlist naming of the constraints (::sdc_cfg). PrimeTime sees the mapped netlist after
# change_names, DC the elaborated netlist. For other tools, the defaults defined in
# earlgrey_asic_config.sdc take effect.
if {! [info exists ::sdc_cfg(pad_attr_pin)]} {
  if {${synopsys_program_name} eq "pt_shell"} {
    set ::sdc_cfg(pad_attr_pin) {mio_pad_attr_q_reg_%d__%s/Q}
  } elseif {${synopsys_program_name} eq "dc_shell"} {
    set ::sdc_cfg(pad_attr_pin) {mio_pad_attr_q_reg[%d][%s]/Q}
  }
}
if {! [info exists ::sdc_cfg(flop_q_pin)]} {
  if {${synopsys_program_name} in {pt_shell dc_shell}} {
    set ::sdc_cfg(flop_q_pin) Q
  }
}

##########
# Clocks #
##########

if {! [info exists SETUP_CLOCK_UNCERTAINTY]} {
  if {${synopsys_program_name} eq "pt_shell"} {
    set SETUP_CLOCK_UNCERTAINTY 0.05
  } else {
    set SETUP_CLOCK_UNCERTAINTY 0.5
  }
}

# Target periods in ns. The clocks of earlgrey_asic_clocks.sdc are overconstrained by
# MAIN_TCK_FACTOR (MAIN_CLK) and CLK_PERIOD_FACTOR (the others), see earlgrey_asic_config.sdc:
# - MAIN 100 MHz, USB 48 MHz, IO 96 MHz, AON 200 kHz, JTAG 30 MHz
# The SPI device periods are used as they are, already overconstrained:
# - 50 MHz with full-cycle sampling (target 48 MHz), 25 MHz with half-cycle sampling (target
#   24 MHz), passthrough 25 MHz (slow) and 40 MHz (fast)
# - SYSRST_MAXDELAY: maximum delay of the sysrst_ctrl paths between pads
foreach {CHIP_SDC_PARAM CHIP_SDC_VALUE} {
  MAIN_TCK_TARGET_PERIOD 10.0
  USB_TCK_TARGET_PERIOD  20.8
  IO_TCK_TARGET_PERIOD   10.416
  AON_TCK_TARGET_PERIOD  5000.0
  JTAG_TCK_TARGET_PERIOD 33.3
  SPI_DEV_TCK            20.0
  SPI_DEV_HC_TCK         40.0
  SPI_DEV_SLOW_PASS_TCK  40.0
  SPI_DEV_FAST_PASS_TCK  25.0
  SYSRST_MAXDELAY        70.0
} {
  if {! [info exists ${CHIP_SDC_PARAM}]} {
    set ${CHIP_SDC_PARAM} ${CHIP_SDC_VALUE}
  }
}

# Output pin of the clock buffers (prim_clock_buf), on which the SPI constraints create clocks.
# CLK_PIN can be set in a technology-specific setup file.
if {! [info exists BUF_CLK_PIN]} {
  if {[info exists CLK_PIN]} {
    set BUF_CLK_PIN ${CLK_PIN}
  } else {
    set BUF_CLK_PIN clk_o
  }
}

######
# IO #
######

# Pad driver and load of the IO constraints, assigned from variables defined in
# technology-specific setup files (DRIVING_PAD, DRIVING_PAD_PIN, LOAD_PAD_LIB, LOAD_PAD,
# LOAD_PAD_PIN). CDC and RDC runs (IS_CDC_RUN) do not need them.
if {! [info exists input_driving_cell] && [info exists DRIVING_PAD]} {
  set input_driving_cell ${DRIVING_PAD}
  if {[info exists DRIVING_PAD_PIN]} {
    set input_driving_pin ${DRIVING_PAD_PIN}
  }
}
if {! [info exists output_load_pin] && [info exists LOAD_PAD]} {
  set output_load_pin ${LOAD_PAD_LIB}/${LOAD_PAD}/${LOAD_PAD_PIN}
}

# USB pad settings

# Enable USB pad timing (earlgrey_asic_clocks.sdc): USB_P is DIO pad 2, USB_N is DIO pad 3
# To use other pins, also set USB_PAD_CONSTRAINTS, otherwise the values below overwrite them.
if {! [info exists USB_PAD_CONSTRAINTS]} {
  set USB_PAD_CONSTRAINTS 1
  set USB_PAD_CELLS {
    {u_padring/gen_dio_pads[2].u_dio_pad/*.u_pad}
    {u_padring/gen_dio_pads[3].u_dio_pad/*.u_pad}
  }
  set USB_PAD_OE_PINS  {}
  set USB_PAD_OUT_PINS {}
  set USB_PAD_IN_PINS  {}
  foreach cell ${USB_PAD_CELLS} {
    lappend USB_PAD_OE_PINS  "${cell}/OE"
    lappend USB_PAD_OUT_PINS "${cell}/A"
    lappend USB_PAD_IN_PINS  "${cell}/Y"
  }
  if {! [info exists USB_DIFF_RX_CONSTRAINTS]} {
    # Only enable this when the real library files for prim_usb_diff_rx are available
    set USB_DIFF_RX_CONSTRAINTS 1
  }
}

# Attributes for all MIO pads that earlgrey_asic_io.sdc does not pin through PAD_ATTR_CASES.
# Pin slew_rate[0] to 0 which selects the fast slew mode.
# Entries are {slew_rate[0] drive_strength[0] drive_strength[1] schmitt_en oe}; '-' means not
# constrained.
if {! [info exists PAD_ATTR_DEFAULT]} {
  set PAD_ATTR_DEFAULT {0 - - - -}
}

#########
# Files #
#########

# Determine the directory of the constraint files (CHIP_SDC_DIR), unless already set.
# The first of the directories below which holds earlgrey_asic_config.sdc "wins".
# Each base directory is tried with sdc/ below it first, then on its own (to support flows
# that make a flat sdc copy).
# The base directories are, in this order:
# - The directory of this file, if it got sourced. `read_sdc` does not set `info script`.
# - The directory of each file in CONSTRAINT, the Tcl variable of the dvsim CDC and RDC
#   flows. These flows load the constraints with `read_sdc`.
# - The working directory.
# All other scripts are looked up relative to CHIP_SDC_DIR, see earlgrey_asic_config.sdc.
if {! [info exists CHIP_SDC_DIR]} {
  set CHIP_SDC_BASES {}
  if {[info script] ne ""} {
    lappend CHIP_SDC_BASES [file dirname [file normalize [info script]]]
  }
  if {[info exists CONSTRAINT]} {
    foreach CHIP_SDC_FILE ${CONSTRAINT} {
      lappend CHIP_SDC_BASES [file dirname [file normalize ${CHIP_SDC_FILE}]]
    }
  }
  lappend CHIP_SDC_BASES [pwd]

  set CHIP_SDC_DIR_CANDIDATES {}
  # For each BASE_DIR, add BASE_DIR plus BASE_DIR/sdc to candidate lists
  foreach CHIP_SDC_BASE ${CHIP_SDC_BASES} {
    lappend CHIP_SDC_DIR_CANDIDATES [file join ${CHIP_SDC_BASE} sdc] ${CHIP_SDC_BASE}
  }
  foreach CHIP_SDC_DIR_CANDIDATE ${CHIP_SDC_DIR_CANDIDATES} {
    if {[file exists [file join ${CHIP_SDC_DIR_CANDIDATE} earlgrey_asic_config.sdc]]} {
      set CHIP_SDC_DIR [file normalize ${CHIP_SDC_DIR_CANDIDATE}]
      break
    }
  }
  if {! [info exists CHIP_SDC_DIR]} {
    # read_sdc swallows a bare `error`, so report it where it will be seen.
    puts "ERROR: cannot find the constraint files (earlgrey_asic_*.sdc)"
    error "cannot find the constraint files"
  }
}

# Source each part of the constraints in the order below. Tech-specific settings should be
# sourced before, and anything that depends on clocks or other objects generated by one of
# the parts afterwards.
foreach CHIP_SDC_PART {config clocks spi i3c cdc io exceptions} {
  set CHIP_SDC_FILE [file join ${CHIP_SDC_DIR} earlgrey_asic_${CHIP_SDC_PART}.sdc]
  puts "INFO: reading ${CHIP_SDC_FILE}"
  source ${CHIP_SDC_FILE}
}
