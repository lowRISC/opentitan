# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

#########################################################################
# All clock definitions of earlgrey_asic except for SPI specific clocks #
#########################################################################
# This is to be used with earlgrey_asic_config.sdc (see there for the file order).

# Note: the netlist does include pads at this level, but not all IO interfaces
# have been constrained. The clocks are generated inside AST and
# for the purpose of test synthesis, these clock nets are just set to ideal networks.

#####################
# Architectural CGs #
#####################

# CDC and RDC runs set this to 1
if {! [info exists IS_CDC_RUN]} {
  set IS_CDC_RUN 0
}
# This is not needed by CDC runs
if {!$IS_CDC_RUN} {
  # in synthesis, we treat all clock networks as ideal nets.
  # architecturally inserted CGs however can be interpreted as
  # sequential cells by the tool, hence stopping automatic propagation
  # of ideal network attributes. therefore, we go through the design and
  # declare all architectural CG outputs as ideal.
  # set_ideal_network [get_pins -hierarchical u_clkgate/Q] # TODO: Doesn't exist in design
}

#####################
# main clock        #
#####################

# Overconstrain by factor
set MAIN_TCK_PERIOD [expr $MAIN_TCK_TARGET_PERIOD*$MAIN_TCK_FACTOR]
# For now we remove this as clock is, by default, ideal. Reset, we'll try w/o ideal_network.
#set_ideal_network [get_pins ${MAIN_CLK_PIN}]
#set_ideal_network [get_ports ${MAIN_RST_PINS}]

create_clock -name MAIN_CLK -period ${MAIN_TCK_PERIOD} [get_pins ${MAIN_CLK_PIN}] -add
set_clock_uncertainty ${SETUP_CLOCK_UNCERTAINTY} [get_clocks MAIN_CLK]

#####################
# USB clock         #
#####################

# Overconstrain by factor
set USB_TCK_PERIOD [expr $USB_TCK_TARGET_PERIOD*$CLK_PERIOD_FACTOR]

# USB clock uncertainty needs to be within 2500ppm
set USB_CLOCK_UNCERTAINTY [expr $USB_TCK_PERIOD * .0025]
create_clock -name USB_CLK -period ${USB_TCK_PERIOD} [get_pins ${USB_CLK_PIN}] -add
set_clock_uncertainty ${USB_CLOCK_UNCERTAINTY} [get_clocks USB_CLK]

# The USB pad constraints need the pad cell pins, which only the technology pad wrappers have. A
# technology SDC file read before this one can enable them through USB_PAD_CONSTRAINTS.
# It must then list the pins of the USB_P and USB_N pad cells as:
# - USB_PAD_OE_PINS:  output enable of the pad drivers
# - USB_PAD_OUT_PINS: output data of the pad drivers
# - USB_PAD_IN_PINS:  output of the pad receivers
# The flops are addressed through the boundary pins of their prims (q_o, d_i), which do not depend
# on the prim library. Paths are selected with -from USB_CLK -through <prim pin>, since some tools
# do not take hierarchical pins as startpoints.
if {! [info exists USB_PAD_CONSTRAINTS]} {
  set USB_PAD_CONSTRAINTS 0
}
if {$USB_PAD_CONSTRAINTS} {
  set USB_TX ${USB_INSTANCE}/usbdev_impl/u_usb_fs_nb_pe/u_usb_fs_tx
  set USB_RX_SYNC [get_pins ${USB_INSTANCE}/i_usbdev_iomux/cdc_io_to_usb/u_sync_1/d_i*]

  # The USB 2.0 spec specifies that full-speed driver rise/fall times can be 4ns to 20ns, and that
  # differential edges should be within +-10% to minimize skew. Assuming the fastest rise/fall time
  # of 4ns, we end up with a maximum skew tolerance of 400ps. In order to make the constraints
  # straightforward, we use set_max_delay between output flop and pad driver, and constrain to 350ps to
  # retain some margin.
  set MAX_USB_DELAY 0.35

  # output enable timing
  set_max_delay ${MAX_USB_DELAY} -from [get_clocks USB_CLK] \
                                 -through [get_pins ${USB_TX}/u_oe_flop/q_o*] \
                                 -to [get_pins ${USB_PAD_OE_PINS}]
  # dp and dn output timing
  # note that there is a path to the OE as well due to virtual open drain emulation in the pad
  # wrapper (although it is likely not being used for USB).
  foreach flop {u_usb_dp_o_flop u_usb_dn_o_flop} {
    set_max_delay ${MAX_USB_DELAY} -from [get_clocks USB_CLK] \
                                   -through [get_pins ${USB_TX}/${flop}/q_o*] \
                                   -to [get_pins [concat ${USB_PAD_OE_PINS} ${USB_PAD_OUT_PINS}]]
  }

  # We reuse the same set_max_delay constraints as for the driver paths to stay on the safe side
  # (there is more skew budget on the receiver side according to the spec, but we shouldn't be using that
  # up since there would otherwise be no margin for cable and PCB skew).
  #
  # The USBDEV has both a regular and a differential amplifier input mode.
  # For the former, the skew only matters up to the differential amplifier inputs.
  # For the latter, we need to constrain the skew up to the flop inputs.

  # dp/dn input timing to the differential receiver: up to the leaf input pins on its pad nets.
  # Only meaningful for a real (analog) receiver; a technology file without one sets
  # USB_DIFF_RX_CONSTRAINTS to 0.
  if {! [info exists USB_DIFF_RX_CONSTRAINTS]} {
    set USB_DIFF_RX_CONSTRAINTS 1
  }
  if {${USB_DIFF_RX_CONSTRAINTS}} {
    foreach {port rx_pin} {USB_P input_pi USB_N input_ni} {
      set RX_LOADS [get_pins -quiet -leaf -filter {@pin_direction == in} -of_objects \
                        [get_nets -segments -of_objects [get_pins u_prim_usb_diff_rx/${rx_pin}]]]
      if {[llength ${RX_LOADS}] > 0} {
        set_max_delay ${MAX_USB_DELAY} -from [get_ports ${port}] -to ${RX_LOADS}
      } else {
        puts "INFO: no leaf loads on u_prim_usb_diff_rx/${rx_pin}, skipping its input skew constraint"
      }
    }
  }

  # dp/dn input timing to regular regs
  set_max_delay ${MAX_USB_DELAY} -from [get_pins ${USB_PAD_IN_PINS}] -through ${USB_RX_SYNC}
}

#####################
# IO clk            #
#####################

# Overconstrain by factor
set IO_TCK_PERIOD [expr $IO_TCK_TARGET_PERIOD*$CLK_PERIOD_FACTOR]

create_clock -name IO_CLK -period ${IO_TCK_PERIOD} [get_pins ${IO_CLK_PIN}] -add
set_clock_uncertainty ${SETUP_CLOCK_UNCERTAINTY} [get_clocks IO_CLK]

# Generated clocks (div4)
create_generated_clock -name IO_DIV4_CLK  \
    -source [get_pins ${IO_CLK_PIN}] -divide_by 4 [get_pins ${IO_DIV4_CLK_PATH}] -master IO_CLK -add
set_clock_uncertainty -setup  ${SETUP_CLOCK_UNCERTAINTY} [get_clocks IO_DIV4_CLK]

# Define these variables for later use
set IO_DIV4_TCK_PERIOD [expr $IO_TCK_PERIOD * 4]

# note that due to the muxing, additional timing views with set_case_analysis may be needed.

# aggregate all IO banks
set IO_BANKS [get_ports IOA*]
append_to_collection IO_BANKS [get_ports IOB*]
append_to_collection IO_BANKS [get_ports IOC*]
append_to_collection IO_BANKS [get_ports IOR*]
# The SPI pads are muxed pads
append_to_collection IO_BANKS [get_ports SPI_HOST_*]
append_to_collection IO_BANKS [get_ports SPI_DEV_*]

# constrain muxed IOs running on IO_DIV4_CLK
set IO_IN_DEL_FRACTION 0.40
set IO_OUT_DEL_FRACTION 0.40

# IO_DIV4_CLK
set IO_DIV4_IN_DEL    [expr ${IO_IN_DEL_FRACTION} * ${IO_TCK_PERIOD} * 4.0]
set IO_DIV4_OUT_DEL   [expr ${IO_OUT_DEL_FRACTION} * ${IO_TCK_PERIOD} * 4.0]

# The AST external clock and JTAG TCK ports carry clocks of their own, no IO_DIV4_CLK data.
set IO_BANKS_DATA [remove_from_collection ${IO_BANKS} \
    [get_ports "${AST_EXT_CLK_PIN} ${JTAG_CLK_PIN}"]]
set_input_delay ${IO_DIV4_IN_DEL}   ${IO_BANKS_DATA} -clock IO_DIV4_CLK -add_delay
set_output_delay ${IO_DIV4_OUT_DEL} ${IO_BANKS} -clock IO_DIV4_CLK -add_delay

#####################
# sysrst_ctrl       #
#####################

# MIO paths that go into sysrst_ctrl and fan out into MIOs or dedicated sysrst_ctrl outputs are async in nature, hence we constrain them using a max delay.
# Must set the delay on pins and not cells (TODO: clean up upstream SDC which still sets it on cells?)
set_max_delay -from ${IO_BANKS} -to ${IO_BANKS} -through [get_pins ${SYSRST_CTRL_INSTANCE}/*] ${SYSRST_MAXDELAY}

#####################
# AON clk           #
#####################

# Overconstrain by factor
set AON_TCK_PERIOD [expr $AON_TCK_TARGET_PERIOD*$CLK_PERIOD_FACTOR]
create_clock -name AON_CLK -period ${AON_TCK_PERIOD} [get_pins ${AON_CLK_PIN}] -add
set_clock_uncertainty ${SETUP_CLOCK_UNCERTAINTY} [get_clocks AON_CLK]

#####################
# JTAG clock        #
#####################
# Overconstrain by factor
set JTAG_TCK_PERIOD [expr $JTAG_TCK_TARGET_PERIOD*$CLK_PERIOD_FACTOR]
create_clock -name JTAG_TCK -period $JTAG_TCK_PERIOD [get_ports $JTAG_CLK_PIN] -add
set_clock_uncertainty ${SETUP_CLOCK_UNCERTAINTY} [get_clocks JTAG_TCK]
# TODO: Not supported by all tools
set_propagated_clock JTAG_TCK

set JTAG_LC_TCK_PATH ${PINMUX_INSTANCE}/u_pinmux_strap_sampling/u_pinmux_jtag_buf_lc/prim_clock_buf_tck/clk_o
set JTAG_RV_TCK_PATH ${PINMUX_INSTANCE}/u_pinmux_strap_sampling/u_pinmux_jtag_buf_rv/prim_clock_buf_tck/clk_o

create_generated_clock -name LC_JTAG_TCK -source [get_ports $JTAG_CLK_PIN] -divide_by 1 \
    [get_pins ${JTAG_LC_TCK_PATH}] -master_clock JTAG_TCK -add
create_generated_clock -name RV_JTAG_TCK -source [get_ports $JTAG_CLK_PIN] -divide_by 1 \
    [get_pins ${JTAG_RV_TCK_PATH}] -master_clock JTAG_TCK -add
# TAP of the RRAM macro
set JTAG_RRAM_TCK_PATH ${PINMUX_INSTANCE}/u_pinmux_strap_sampling/u_pinmux_jtag_buf_rram/prim_clock_buf_tck/clk_o
create_generated_clock -name RRAM_JTAG_TCK -source [get_ports $JTAG_CLK_PIN] -divide_by 1 \
    [get_pins ${JTAG_RRAM_TCK_PATH}] -master_clock JTAG_TCK -add

set LC_JTAG_TCK_INV_PATH ${PD_MAIN}/u_lc_ctrl/gen_tap_tlul.u_dmi_jtag/i_dmi_jtag_tap/i_tck_inv/clk_no
set LC_JTAG_TCK_INV_PIN \
  [get_pins -leaf -filter {@pin_direction == out} -of_objects \
    [get_nets -segments -of_objects \
      [get_pins $LC_JTAG_TCK_INV_PATH] \
    ] \
  ]

set RV_JTAG_TCK_INV_PATH ${PD_MAIN}/u_rv_dm/gen_jtag_gating.dap/i_dmi_jtag_tap/i_tck_inv/clk_no
set RV_JTAG_TCK_INV_PIN \
  [get_pins -leaf -filter {@pin_direction == out} -of_objects \
    [get_nets -segments -of_objects \
      [get_pins $RV_JTAG_TCK_INV_PATH] \
    ] \
  ]

set_sense -negative ${LC_JTAG_TCK_INV_PIN}
set_sense -negative ${RV_JTAG_TCK_INV_PIN}

# TDO on IOA1, TMS on IOA0, TDI on IOA4
set_output_delay -add_delay             -clock JTAG_TCK -max  7.0 [get_ports IOA1]
set_output_delay -add_delay             -clock JTAG_TCK -min -5.0 [get_ports IOA1]
set_input_delay  -add_delay -clock_fall -clock JTAG_TCK -min  0.0 [get_ports {IOA0 IOA4}]
set_input_delay  -add_delay -clock_fall -clock JTAG_TCK -max  8.0 [get_ports {IOA0 IOA4}]

# Don't apply these constraints to the DFT TAP. Leave this to the implementation.
if { $synopsys_program_name eq "pt_shell" || $synopsys_program_name eq "icc2_shell" || $synopsys_program_name eq "dc_shell"  } {
set_sense -stop_propagation -clocks JTAG_TCK \
  [get_pins -leaf -filter "@pin_direction == out" -of_objects \
    [get_nets -segments -of_objects \
      [get_pins ${PINMUX_INSTANCE}/u_pinmux_strap_sampling/u_pinmux_jtag_buf_dft/prim_clock_buf_tck/clk_o] \
    ] \
  ]
} else {
# Keep the deprecated set_clock_sense here: not all tools that take this branch (e.g., in the CDC and
# RDC flows) support -logical_stop_propagation for set_sense.
set_clock_sense -logical_stop_propagation -clock JTAG_TCK \
  [get_pins -leaf -filter "@pin_direction == out" -of_objects \
    [get_nets -segments -of_objects \
      [get_pins ${PINMUX_INSTANCE}/u_pinmux_strap_sampling/u_pinmux_jtag_buf_dft/prim_clock_buf_tck/clk_o] \
    ] \
  ]
}
# Don't carry the JTAG clock through the pinmux.
set_sense -stop_propagation -clocks JTAG_TCK \
  [get_pins -leaf -filter "@pin_direction == out" -of_objects \
    [get_nets -segments -of_objects \
      [get_pins ${PINMUX_INSTANCE}/u_pinmux_strap_sampling/in_core_o[17]] \
    ] \
  ]
set_false_path -hold -from [get_clocks JTAG_TCK] \
  -to [get_ports IOA1] \
  -through [get_ports "IOA0 IOA4 IOA5"]  \
  -through [get_pins -leaf -filter "@pin_direction == out" -of_objects \
    [get_nets -segments -of_objects \
      [get_pins ${PINMUX_INSTANCE}/u_pinmux_strap_sampling/in_core_o*] \
    ] \
  ]

#####################
# AST clock        #
#####################

# Overconstrain by factor
set AST_EXT_TCK_TARGET_PERIOD [expr $IO_TCK_TARGET_PERIOD*2]
set AST_EXT_TCK_PERIOD [expr $AST_EXT_TCK_TARGET_PERIOD*$CLK_PERIOD_FACTOR]

create_clock -name AST_EXT_CLK -period ${AST_EXT_TCK_PERIOD} [get_ports ${AST_EXT_CLK_PIN}] -add
set_clock_uncertainty -setup  ${SETUP_CLOCK_UNCERTAINTY} [get_clocks AST_EXT_CLK]

# This is not needed by CDC runs because io_clk/usb_clk/main_clk/aon_clk are propagated from ast_ext_clk in ast.lib
# we don't use this constraint to avoid unnecessary CDC issues
if {!$IS_CDC_RUN} {
    set_clock_groups -name group_ast -async -group [get_clocks AST_EXT_CLK]
}
