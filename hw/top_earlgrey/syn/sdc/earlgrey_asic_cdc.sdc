# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

########################################
# All CDC constraints of earlgrey_asic #
########################################
# This is to be used with earlgrey_asic_config.sdc (see there for the file order).

# SPI_DEV_CSB_CLK -> SPI_HOST_CLK
#
set SPI_DEV_CLKS "SPI_DEV_CLK SPI_DEV_IN_CLK SPI_DEV_OUT_CLK SPI_DEV_CSB_CLK"
set SPI_DEV_HC_CLKS "SPI_DEV_HC_CLK SPI_DEV_HC_IN_CLK SPI_DEV_HC_OUT_CLK SPI_DEV_HC_CSB_CLK"
set SPI_DEV_SLOW_PASS_CLKS "SPI_HOST_SLOW_PASS_CLK SPI_DEV_SLOW_PASS_CLK SPI_DEV_SLOW_PASS_IN_CLK SPI_DEV_SLOW_PASS_OUT_CLK SPI_DEV_SLOW_PASS_CSB_CLK"
set SPI_DEV_FAST_PASS_CLKS "SPI_HOST_FAST_PASS_CLK SPI_DEV_FAST_PASS_CLK SPI_DEV_FAST_PASS_IN_CLK SPI_DEV_FAST_PASS_OUT_CLK SPI_DEV_FAST_PASS_CSB_CLK"
set SPI_TPM_CLKS "SPI_TPM_CLK SPI_TPM_IN_CLK SPI_TPM_OUT_CLK"

# This may need some refinement (and max delay / skew needs to be constrained)
# note that internal CDCs that are not timed as a result of this set_clock_groups
# directive are being checked post-route to make sure they are within spec.
# see chip_earlgrey_asic_check_only.sdc.
# MAIN_GROUP_CLOCKS (earlgrey_asic_config.sdc) holds MAIN_CLK and the clocks a technology adds
# that are synchronous to it.
set_clock_groups -name group1 -async                                     \
    -group [get_clocks ${MAIN_GROUP_CLOCKS}                            ] \
    -group [get_clocks USB_CLK                                         ] \
    -group [get_clocks "${SPI_DEV_CLKS} ${SPI_DEV_HC_CLKS} ${SPI_DEV_SLOW_PASS_CLKS} ${SPI_DEV_FAST_PASS_CLKS} ${SPI_TPM_CLKS}"] \
    -group [get_clocks {IO_CLK SPI_HOST_CLK SPI_HOST1_CLK SPI_HOST1_INTERNAL_CLK I3C0_SCL_INT I3C1_SCL_INT}] \
    -group [get_clocks IO_DIV4_CLK                                     ] \
    -group [get_clocks "JTAG_TCK RV_JTAG_TCK LC_JTAG_TCK RRAM_JTAG_TCK"] \
    -group [get_clocks AON_CLK                                         ]

# UART loopback path can be considered to be a false path
set_false_path -through [get_pins ${PD_MAIN}/u_uart*/cio_rx_i] -through [get_pins ${PD_MAIN}/u_uart*/cio_tx_o]

# Break all timing paths through bidirectional IO buffers (i.e., from output and oe to input buffer output)
# TODO: Is this still applicable to EG2?
# The generic prim_pad_wrapper implements the bidir pads as continuous assignments, so there is no
# instance below to reach into. Use the pins of the wrapper itself, which exist for every technology.
set_false_path -through [get_pins *padring/*pad/oe_i]  -through [get_pins *padring/*pad/in_o]
set_false_path -through [get_pins *padring/*pad/out_i] -through [get_pins *padring/*pad/in_o]

# Break path through jtag mux
set_false_path -from [get_ports IOC7] -to [get_ports IOR*]
