# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

####################################
# I3C constraints of earlgrey_asic #
####################################
# This is to be used with earlgrey_asic_config.sdc (which sources util.tcl). It
# must be read before earlgrey_asic_cdc.sdc, since its clock groups refer to the
# clocks created here.

#####################
# I3C               #
#####################
# Both I3C instances are constrained by the shared procedures in
# hw/ip/i3c/syn/i3c_constraints.tcl. See there for the clock structure and the
# I3C v1.2 numbers; only the integration choices are made here.
#
# The Target half of each instance is clocked by the bus itself, and the
# Controller half generates SCL out of clk_i onto the same pad. Each pad
# therefore carries two mutually exclusive SCL sources. The Target is timed
# against the external one; the paths the generated SCL clocks in the Target
# are cut, see the header of i3c_constraints.tcl.
#
# Pads, used in both directions, may need to be changed:
#   I3C0: SCL = IOB11 (MIO pad 32), SDA = IOB12 (MIO pad 33)
#   I3C1: SCL = IOB9  (MIO pad 30), SDA = IOB10 (MIO pad 31)

# Set these to the real numbers for the package and board this is taped out on.
# The defaults assume the pad cells are timed by the library.
set ::i3c_cfg(board_dly_max) 2.0
set ::i3c_cfg(board_dly_min) 0.1

# Looked for in CHIP_SDC_DIR first, then in hw/ip/i3c/syn of the repository, see
# earlgrey_asic_config.sdc.
source [chip_sdc_find_script ${CHIP_SDC_DIR} i3c_constraints.tcl {ip i3c syn}]

# Entries are {peripheral_input peripheral_output mio_pad}, using the MioIn* /
# MioOut* / MioPad* indices of top_earlgrey_pkg.sv. The reset detectors follow
# the SCL and SDA inputs and need no entries of their own because they connect
# after the pinmux.
# Keep the list below as
# {MioInI3c0Scl MioOutI3c0Scl MioPadIob11}
# {MioInI3c0Sda MioOutI3c0Sda MioPadIob12}
# {MioInI3c1Scl MioOutI3c1Scl MioPadIob9 }
# {MioInI3c1Sda MioOutI3c1Sda MioPadIob10}
set I3C_PINMUX {
    {82 82 32}
    {83 83 33}
    {84 84 30}
    {85 85 31}
}
sdc_pinmux_case_analysis top_earlgrey/earlgrey_pd_aon/u_pinmux_part_primary ${I3C_PINMUX}

# These peripheral inputs take a clock from their pad. Add them to the list
# below; used to keep clock propagation from them.
foreach entry ${I3C_PINMUX} {
  lappend MIO_PERIPH_CLOCK_INPUTS [lindex ${entry} 0]
}

# Call the constrain entry points for both instances.
# The IP runs on clk_io_peri, a gated copy of IO_CLK, so IO_CLK is both the
# source of the generated SCL and the clock that captures the Controller's
# received data.
i3c_constrain top_earlgrey/earlgrey_pd_main/u_i3c0_part_primary IOB11 IOB12 \
    I3C0 ${IO_CLK_PIN} IO_CLK ${IO_TCK_PERIOD}
i3c_constrain top_earlgrey/earlgrey_pd_main/u_i3c1_part_primary IOB9 IOB10 \
    I3C1 ${IO_CLK_PIN} IO_CLK ${IO_TCK_PERIOD}

# The reset detectors are the secondary partitions. i3c0 can wake the chip from
# deep sleep, so its detector sits in the AON power domain while i3c1's stays
# in the Main domain. Both run on the AON peripheral clock; their crossings are
# bounded in chip_earlgrey_asic_check_only.sdc.
i3c_constrain_rstdet top_earlgrey/earlgrey_pd_aon/u_i3c0_part_secondary \
    I3C0 IO_CLK
i3c_constrain_rstdet top_earlgrey/earlgrey_pd_main/u_i3c1_part_secondary \
    I3C1 IO_CLK

i3c_summary

# Pads can be routed into sysrst_ctrl and from there combinationally out to any
# other pad. The I3C bus I/O delays only describe the I3C pads talking to the
# I3C IPs, so cut them through sysrst_ctrl in both directions.
set I3C_BUS_CLKS [get_clocks {I3C0_SCL_INT I3C0_SCL_EXT I3C0_SDA I3C0_RSTDET_SDA
                              I3C1_SCL_INT I3C1_SCL_EXT I3C1_SDA I3C1_RSTDET_SDA}]
set_false_path -from ${I3C_BUS_CLKS} -through [get_pins top_earlgrey/earlgrey_pd_aon/u_sysrst_ctrl/*]
set_false_path -to   ${I3C_BUS_CLKS} -through [get_pins top_earlgrey/earlgrey_pd_aon/u_sysrst_ctrl/*]

# Even with the pinmux select signals for I3C pinned, the I3C periph_out signals
# still leak through the pinmux to all pads which don't have a pinned function.
# Since SPI_HOST1 and I3C*_SCL_INT are both derived from IO_CLK and are in the
# same clock group, this leads to bogus timing checks between SPI_HOST1_CLKS and
# the I3C clocks.
# Note: This is not an issue for SPI_HOST0, the pinmux matrix allows no I3C
# output on the SPI pads.
set SPI_HOST1_CLKS [get_clocks {SPI_HOST1_CLK SPI_HOST1_INTERNAL_CLK}]
set_false_path -from ${I3C_BUS_CLKS}   -to ${SPI_HOST1_CLKS}
set_false_path -from ${SPI_HOST1_CLKS} -to ${I3C_BUS_CLKS}
set_false_path -through [get_pins top_earlgrey/earlgrey_pd_main/u_i3c*_part_primary/*] -to ${SPI_HOST1_CLKS}
