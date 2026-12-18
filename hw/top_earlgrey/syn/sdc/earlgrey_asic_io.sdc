# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

###########################################
# IO related constraints of earlgrey_asic #
###########################################
# This is to be used with earlgrey_asic_config.sdc (see there for the file order).

# This is not needed by CDC runs
if {!$IS_CDC_RUN} {
  # attach load and drivers to IOs to get a more realistic estimate.
  # The ports of chip_earlgrey_asic are pads. In this order of preference, they get:
  # - board-level values set before this file (pad_input_transition, pad_output_load)
  # - a pad or standard cell driver and load of the technology (input_driving_cell with
  #   input_driving_pin, output_load_pin)
  # - else default board-level values: 1 ns input transition and 10 pF output load
  # Values are in library units, assumed to be ns and pF.
  if {![info exists pad_input_transition] && ![info exists input_driving_cell]} {
    set pad_input_transition 1.0
  }
  if {![info exists pad_output_load] && ![info exists output_load_pin]} {
    set pad_output_load 10.0
  }
  if {[info exists pad_input_transition]} {
    set_input_transition ${pad_input_transition} [all_inputs]
  } else {
    if {[info exists input_driving_pin]} {
      set_driving_cell -no_design_rule -lib_cell ${input_driving_cell} \
        -pin ${input_driving_pin} [all_inputs]
    } else {
      set_driving_cell -no_design_rule -lib_cell ${input_driving_cell} [all_inputs]
    }
  }
  if {[info exists pad_output_load]} {
    set_load ${pad_output_load} [all_outputs]
  } else {
    set_load [load_of ${output_load_pin}] [all_outputs]
  }
  # The I3C Basic specification assumes a bus capacitance of up to 50 pF on each of SCL and
  # SDA, which is well above a typical board load. It replaces the load above on the I3C pads
  # (I3C0 SCL/SDA = IOB11/IOB12, I3C1 SCL/SDA = IOB9/IOB10, see earlgrey_asic_i3c.sdc).
  if {![info exists i3c_bus_load]} {
    set i3c_bus_load 50.0
  }
  set I3C_BUS_PORTS {IOB9 IOB10 IOB11 IOB12}
  set_load ${i3c_bus_load} [get_ports ${I3C_BUS_PORTS}]
}

###################################
# Size Only and Don't touch Cells #
###################################

# This is not needed by CDC runs
if {!$IS_CDC_RUN} {
  # This is for architectural clock buffers, inverters and muxes. The lookups
  # are quiet, since the pad macro only exists for the vendor pad wrappers,
  # not the generic one.
  set SIZE_ONLY_CELLS [get_cells -quiet -hierarchical *u_size_only*]
  if {[llength ${SIZE_ONLY_CELLS}] > 0} {
    set_size_only ${SIZE_ONLY_CELLS} true
  } else {
    puts "INFO: no *u_size_only* instances, skipping set_size_only"
  }
  # do not touch pad cells
  if {![info exists PAD_MACRO_PATTERN]} {
    set PAD_MACRO_PATTERN {*.u_pad}
  }
  set PAD_MACROS [get_cells -quiet -hierarchical ${PAD_MACRO_PATTERN}]
  if {[llength ${PAD_MACROS}] > 0} {
    set_dont_touch ${PAD_MACROS}
  } else {
    puts "INFO: no ${PAD_MACRO_PATTERN} instances, skipping set_dont_touch on pads"
  }
}

##################
# Pad attributes #
##################
# Pin the slew rate, drive strength and Schmitt trigger of the fast pads (SPI, I3C, IOA7, IOB0-6)
# with set_case_analysis, so the pad timing arcs of these modes are used. The constraints go on the
# attribute inputs of prim_pad_wrapper, which exist for every technology and reach the pad cell
# pins through the wrapper. Attributes that a technology does not support (WARL masked in
# prim_pad_attr) are simply unconnected in its wrapper.
#
# Entries are {mio_pad slew_rate[0] drive_strength[0] drive_strength[1] schmitt_en oe}, - means
# not constrained.
set PAD_ATTR_CASES {
  {0  0 1 1 0 -}
  {1  0 1 1 0 -}
  {2  0 1 1 0 -}
  {3  0 1 1 0 -}
  {4  0 1 1 1 1}
  {5  0 1 1 1 1}
  {6  0 1 1 0 -}
  {7  0 1 1 0 -}
  {8  0 1 1 0 -}
  {9  0 1 1 0 -}
  {10 0 1 1 1 -}
  {11 0 1 1 1 -}
  {19 0 1 1 1 -}
  {21 0 1 1 - -}
  {22 0 1 1 - -}
  {23 0 1 1 - -}
  {24 0 1 1 - -}
  {25 0 1 1 - -}
  {27 0 1 1 - -}
  {30 0 1 1 1 -}
  {31 0 1 1 1 -}
  {32 0 1 1 1 -}
  {33 0 1 1 1 -}
}
# MioPadSpiHostD0-3 (0-3), MioPadSpiHostClk (4), MioPadSpiHostCsL (5), MioPadSpiDevD0-3 (6-9),
# MioPadSpiDevClk (10), MioPadSpiDevCsL (11), MioPadIoa7 (19), MioPadIob0-4 (21-25),
# MioPadIob6 (27), MioPadIob9-12 (30-33, I3C)

# Pin the attributes of MIO pad `pad` (the fields of a PAD_ATTR_CASES entry), - leaves one free
proc set_pad_attr {pad sr ds0 ds1 is oe} {
  set PAD_WRAPPER "u_padring/gen_mio_pads\[${pad}\].u_mio_pad"
  foreach {value pin} [list ${sr}  {attr_i[slew_rate][0]} \
                            ${ds0} {attr_i[drive_strength][0]} \
                            ${ds1} {attr_i[drive_strength][1]} \
                            ${is}  {attr_i[schmitt_en]} \
                            ${oe}  oe_i] {
    if {${value} ne "-"} {
      sdc_case_if_present ${value} "${PAD_WRAPPER}/${pin}"
    }
  }
}

foreach entry ${PAD_ATTR_CASES} {
  lassign ${entry} pad sr ds0 ds1 is oe
  set_pad_attr ${pad} ${sr} ${ds0} ${ds1} ${is} ${oe}
}
# The attributes of all other MIO pads are free, so STA times them in their slowest mode. A
# technology whose slow modes do not fit the IO budgets can pin the attributes of these pads with
# PAD_ATTR_DEFAULT {slew_rate[0] drive_strength[0] drive_strength[1] schmitt_en oe}, - means not
# constrained.
# PAD_ATTR_DEFAULT must be set by the technology constraints that run before this file.
if {[info exists PAD_ATTR_DEFAULT]} {
  set PAD_ATTR_PINNED {}
  foreach entry ${PAD_ATTR_CASES} {
    lappend PAD_ATTR_PINNED [lindex ${entry} 0]
  }
  # MioPadCount (top_earlgrey_pkg)
  set NUM_MIO_PADS 61
  for {set pad 0} {${pad} < ${NUM_MIO_PADS}} {incr pad} {
    if {${pad} ni ${PAD_ATTR_PINNED}} {
      lassign ${PAD_ATTR_DEFAULT} sr ds0 ds1 is oe
      set_pad_attr ${pad} ${sr} ${ds0} ${ds1} ${is} ${oe}
    }
  }
}
sdc_summary pad_attr

# Approved by Ziv: no hold check on the falling output enable of the SPI host and device data pads
# and of the SPI_HOST1 pads (IOB0-4, IOB6). The pad wrapper drives the OE pin of the pad cell from
# oe_i (virtual open drain is pinned off in earlgrey_asic_exceptions.sdc).
foreach pad {0 1 2 3 6 7 8 9 21 22 23 24 25 27} {
  set_false_path -hold -fall_through [get_pins "u_padring/gen_mio_pads\[${pad}\].u_mio_pad/oe_i"]
}
