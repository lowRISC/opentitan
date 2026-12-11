# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

###########################################
# IO related constraints of earlgrey_asic #
###########################################
# This is to be used with earlgrey_asic_config.sdc (see there for the file order).

# This is not needed by CDC runs
if {!$IS_CDC_RUN} {
  # attach load and drivers to IOs to get a more realistic estimate
  set_driving_cell -no_design_rule -lib_cell ${DRIVING_PAD} -pin ${DRIVING_PAD_PIN} [all_inputs]
  set_load [load_of ${LOAD_PAD_LIB}/${LOAD_PAD}/${LOAD_PAD_PIN}] [all_outputs]
}

###################################
# Size Only and Don't touch Cells #
###################################

# This is not needed by CDC runs
if {!$IS_CDC_RUN} {
  # this is for architectural clock buffers, inverters and muxes
  set_size_only -all_instances [get_cells -h *u_size_only*] true
  # do not touch pad cells
  set_dont_touch [get_cells -h *u_pad_macro*]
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
proc sdc_set_pad_attr {pad sr ds0 ds1 is oe} {
  set PAD_WRAPPER "u_padring/gen_mio_pads\[${pad}\].u_mio_pad"
  foreach {value pin} [list ${sr}  {attr_i[slew_rate][0]}      \
                            ${ds0} {attr_i[drive_strength][0]} \
                            ${ds1} {attr_i[drive_strength][1]} \
                            ${is}  {attr_i[schmitt_en]}        \
                            ${oe}  oe_i] {
    if {${value} ne "-"} {
      sdc_case_if_present ${value} "${PAD_WRAPPER}/${pin}"
    }
  }
}

foreach entry ${PAD_ATTR_CASES} {
  lassign ${entry} pad sr ds0 ds1 is oe
  sdc_set_pad_attr ${pad} ${sr} ${ds0} ${ds1} ${is} ${oe}
}
sdc_summary pad_attr

# Approved by Ziv: no hold check on the falling output enable of the SPI host and device data pads
# and of the SPI_HOST1 pads (IOB0-4, IOB6). The pad wrapper drives the OE pin of the pad cell from
# oe_i.
foreach pad {0 1 2 3 6 7 8 9 21 22 23 24 25 27} {
  set_false_path -hold -fall_through [get_pins "u_padring/gen_mio_pads\[${pad}\].u_mio_pad/oe_i"]
}
