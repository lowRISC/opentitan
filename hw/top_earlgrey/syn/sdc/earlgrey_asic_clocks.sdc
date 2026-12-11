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

# This is not needed by CDC runs
if {!$IS_CDC_RUN} {
    # in synthesis, we treat all clock networks as ideal nets.
    # architecturally inserted CGs however can be interpreted as
    # sequential cells by the tool, hence stopping automatic propagation
    # of ideal network attributes. therefore, we go through the design and
    # declare all architectural CG outputs as ideal.
    set_ideal_network [get_pins -hier u_clkgate/Q]
}

#####################
# main clock        #
#####################
set MAIN_CLK_PIN $MAIN_CLK_PIN
set MAIN_RST_PIN IO_RST_N
# target is 100MHz, overconstrain by factor
set MAIN_TCK_TARGET_PERIOD  10
set MAIN_TCK_FACTOR $MAIN_TCK_FACTOR
set MAIN_TCK_PERIOD [expr $MAIN_TCK_TARGET_PERIOD*$MAIN_TCK_FACTOR] ;# over constraining
# For now we remove this as clock is, by default, ideal. Reset, we'll try w/o ideal_network.
#set_ideal_network [get_pins ${MAIN_CLK_PIN}]
#set_ideal_network [get_ports ${MAIN_RST_PIN}]

create_clock -name MAIN_CLK -period ${MAIN_TCK_PERIOD} [get_pins ${MAIN_CLK_PIN}] -add
set_clock_uncertainty ${SETUP_CLOCK_UNCERTAINTY} [get_clocks MAIN_CLK]
#set_false_path -from [get_clocks ${MAIN_CLK_PIN_AST}] -to [get_clocks ${MAIN_CLK_PIN}]
#####################
# USB clock         #
#####################
set USB_CLK_PIN $USB_CLK_PIN
# target is 48MHz, overconstrain by 5%
set USB_TCK_TARGET_PERIOD 20.8
set USB_TCK_PERIOD [expr $USB_TCK_TARGET_PERIOD*$CLK_PERIOD_FACTOR]
# USB clock uncertainty needs to be within 2500ppm
set USB_CLOCK_UNCERTAINTY [expr $USB_TCK_PERIOD * .0025]
create_clock -name USB_CLK -period ${USB_TCK_PERIOD} [get_pins ${USB_CLK_PIN}] -add
set_clock_uncertainty ${USB_CLOCK_UNCERTAINTY} [get_clocks USB_CLK]

# This requires knowledge of actual pin names, hence we only run this if we're compiling against
# real libs (i.e., not GTECH mode).
if {$FOUNDRY_ROOT != ""} {
  # generic constraints to make sure all reg <-> pad paths have a constraint.
  # specific constraints to minimize skew are further below.
  set FLOP_PATH gen_*u_impl*/gen_flops?0?*?u_size_only_reg
  set_max_delay 5 -from [get_pins top_earlgrey/earlgrey_pd_main/u_usbdev/usbdev_impl/u_usb_fs_nb_pe/u_usb_fs_tx/u_*_flop/${FLOP_PATH}/Q] \
                  -to   [get_ports USB_*]
  set_max_delay 5 -from [get_ports USB_*] \
                  -to   [get_pins top_earlgrey/earlgrey_pd_main/u_usbdev/i_usbdev_iomux/cdc_io_to_usb/gen_generic_u_impl_generic/u_sync_1/${FLOP_PATH}/D]

  # The USB 2.0 spec specifies that full-speed driver rise/fall times can be 4ns to 20ns, and that
  # differential edges should be within +-10% to minimize skew. Assuming the fastest rise/fall time
  # of 4ns, we end up with a maximum skew tolerance of 400ps. In order to make the constraints
  # straightforward, we use set_max_delay between output flop and pad driver, and constrain to 350ps to
  # retain some margin.
  set MAX_USB_DELAY 0.35

  # output enable timing
  set_max_delay ${MAX_USB_DELAY} -from [get_pins top_earlgrey/earlgrey_pd_main/u_usbdev/usbdev_impl/u_usb_fs_nb_pe/u_usb_fs_tx/u_oe_flop/${FLOP_PATH}/Q*] \
                                 -to  [get_pins -hierarchical -filter "full_name =~ *u_dio_pad*usb_pad_wrap/u_pad_macro_PBIDIR_*/OE"]
  # dp output timing
  # note that there is a path to the OE as well due to virtual open drain emulation in the pad wrapper (although it is likely not being used for USB).
  set_max_delay ${MAX_USB_DELAY} -from [get_pins top_earlgrey/earlgrey_pd_main/u_usbdev/usbdev_impl/u_usb_fs_nb_pe/u_usb_fs_tx/u_usb_dp_o_flop/${FLOP_PATH}/Q*] \
                                 -to   [get_pins -hierarchical -filter "full_name =~ *u_dio_pad*usb_pad_wrap/u_pad_macro_PBIDIR_*/OE"]
  set_max_delay ${MAX_USB_DELAY} -from [get_pins top_earlgrey/earlgrey_pd_main/u_usbdev/usbdev_impl/u_usb_fs_nb_pe/u_usb_fs_tx/u_usb_dp_o_flop/${FLOP_PATH}/Q*] \
                                 -to  [get_pins -hierarchical -filter "full_name =~ *u_dio_pad*usb_pad_wrap/u_pad_macro_PBIDIR_*/A"]

  # dn output timing
  # note that there is a path to the OE as well due to virtual open drain emulation in the pad wrapper (although it is likely not being used for USB).
  set_max_delay ${MAX_USB_DELAY} -from [get_pins top_earlgrey/earlgrey_pd_main/u_usbdev/usbdev_impl/u_usb_fs_nb_pe/u_usb_fs_tx/u_usb_dn_o_flop/${FLOP_PATH}/Q*] \
                                 -to   [get_pins -hierarchical -filter "full_name =~ *u_dio_pad*usb_pad_wrap/u_pad_macro_PBIDIR_*/OE"]
  set_max_delay ${MAX_USB_DELAY} -from [get_pins top_earlgrey/earlgrey_pd_main/u_usbdev/usbdev_impl/u_usb_fs_nb_pe/u_usb_fs_tx/u_usb_dn_o_flop/${FLOP_PATH}/Q*] \
                                 -to  [get_pins -hierarchical -filter "full_name =~ *u_dio_pad*usb_pad_wrap/u_pad_macro_PBIDIR_*/A"]


  # We reuse the same set_max_delay constraints as for the driver paths to stay on the safe side
  # (there is more skew budget on the receiver side according to the spec, but we shouldn't be using that
  # up since there would otherwise be no margin for cable and PCB skew).
  #
  # The USBDEV has both a regular and a differential amplifier input mode.
  # For the former, the skew only matters up to the differential amplifier inputs.
  # For the latter, we need to constrain the skew up to the flop inputs.

  # dp input timing to differential receiver
  set_max_delay ${MAX_USB_DELAY} -from [get_ports USB_P]                                        \
                                 -to [get_pins -leaf -filter {@pin_direction == in} -of_objects \
                                        [get_nets -segments -of_objects                         \
                                          [get_pins u_prim_usb_diff_rx/input_pi]]]

  # dn input timing to differential receiver
  set_max_delay ${MAX_USB_DELAY} -from [get_ports USB_N]                                        \
                                 -to [get_pins -leaf -filter {@pin_direction == in} -of_objects \
                                        [get_nets -segments -of_objects                         \
                                          [get_pins u_prim_usb_diff_rx/input_ni]]]

  # dp/dn input timing to regular regs
  set_max_delay ${MAX_USB_DELAY} -from [get_pins -hierarchical -filter "full_name =~ *u_dio_pad*usb_pad_wrap/u_pad_macro_PBIDIR_*/Y"] \
                                 -to   [get_pins top_earlgrey/earlgrey_pd_main/u_usbdev/i_usbdev_iomux/cdc_io_to_usb/gen_generic_u_impl_generic/u_sync_1/${FLOP_PATH}/D]
}

#####################
# IO clk            #
#####################
set IO_CLK_PIN $IO_CLK_PIN
# target is 96MHz, overconstrain by factor
set IO_TCK_TARGET_PERIOD 10.416
set IO_TCK_PERIOD [expr $IO_TCK_TARGET_PERIOD*$CLK_PERIOD_FACTOR]

create_clock -name IO_CLK -period ${IO_TCK_PERIOD} [get_pins ${IO_CLK_PIN}] -add
set_clock_uncertainty ${SETUP_CLOCK_UNCERTAINTY} [get_clocks IO_CLK]

# This requires knowledge of actual port name
set CLK_DST_NAME $CLK_DST_PIN

# generated clocks (div4)
set CLK_PATH top_earlgrey/earlgrey_pd_main/u_clkmgr_part_primary/u_no_scan_io_div4_div
create_generated_clock -name IO_DIV4_CLK  \
    -source [get_pins ${IO_CLK_PIN}] -divide_by 4 [get_pins ${CLK_PATH}/${CLK_DST_NAME}] -master IO_CLK -add
set_clock_uncertainty -setup  ${SETUP_CLOCK_UNCERTAINTY} [get_clocks IO_DIV4_CLK]

# Define these variables for later use
set IO_DIV4_TCK_PERIOD [expr $IO_TCK_PERIOD * 4]

# note that due to the muxing, additional timing views with set_case_analysis may be needed.

# aggregate all IO banks
set IO_BANKS [get_ports IOA*]
append_to_collection IO_BANKS [get_ports IOB*]
append_to_collection IO_BANKS [get_ports IOC*]
append_to_collection IO_BANKS [get_ports IOR*]
append_to_collection IO_BANKS [get_ports SPI_HOST_*]
append_to_collection IO_BANKS [get_ports SPI_DEV_*]

# constrain muxed IOs running on IO_DIV4_CLK
set IO_IN_DEL_FRACTION 0.40
set IO_OUT_DEL_FRACTION 0.40

# IO_DIV4_CLK
set IO_DIV4_IN_DEL    [expr ${IO_IN_DEL_FRACTION} * ${IO_TCK_PERIOD} * 4.0]
set IO_DIV4_OUT_DEL   [expr ${IO_OUT_DEL_FRACTION} * ${IO_TCK_PERIOD} * 4.0]

set_input_delay ${IO_DIV4_IN_DEL}   ${IO_BANKS} -clock IO_DIV4_CLK -add_delay
set_output_delay ${IO_DIV4_OUT_DEL} ${IO_BANKS} -clock IO_DIV4_CLK -add_delay

#####################
# sysrst_ctrl       #
#####################

# MIO paths that go into sysrst_ctrl and fan out into MIOs or dedicated sysrst_ctrl outputs are async in nature, hence we constrain them using a max delay.
set SYSRST_MAXDELAY 70.0
set_max_delay -from ${IO_BANKS} -to ${IO_BANKS} -through [get_cells top_earlgrey/earlgrey_pd_aon/u_sysrst_ctrl/*] ${SYSRST_MAXDELAY}

#####################
# AON clk           #
#####################
set AON_CLK_PIN $AON_CLK_PIN
# target is 200KHz, overconstrain by factor
set AON_TCK_TARGET_PERIOD 5000.0
set AON_TCK_PERIOD [expr $AON_TCK_TARGET_PERIOD*$CLK_PERIOD_FACTOR]
#set_ideal_network [get_pins ${AON_CLK_PIN}]

create_clock -name AON_CLK -period ${AON_TCK_PERIOD} [get_pins ${AON_CLK_PIN}] -add
set_clock_uncertainty ${SETUP_CLOCK_UNCERTAINTY} [get_clocks AON_CLK]

#####################
# JTAG clock        #
#####################
set JTAG_CLK_PIN IOA5
# target is 30MHz, overconstrain by factor
set JTAG_TCK_TARGET_PERIOD 33.3
set JTAG_TCK_PERIOD [expr $JTAG_TCK_TARGET_PERIOD*$CLK_PERIOD_FACTOR]

create_clock -name JTAG_TCK -period $JTAG_TCK_PERIOD [get_ports $JTAG_CLK_PIN] -add
#set_ideal_network [get_ports $JTAG_CLK_PIN]
set_clock_uncertainty ${SETUP_CLOCK_UNCERTAINTY} [get_clocks JTAG_TCK]
set_propagated_clock JTAG_TCK

create_generated_clock -name LC_JTAG_TCK -source [get_ports IOA5] -divide_by 1 \
    [get_pins top_earlgrey/earlgrey_pd_aon/u_pinmux_part_primary/u_pinmux_strap_sampling/u_pinmux_jtag_buf_lc/prim_clock_buf_tck/clk_o] -master_clock JTAG_TCK -add
create_generated_clock -name RV_JTAG_TCK -source [get_ports IOA5] -divide_by 1 \
    [get_pins top_earlgrey/earlgrey_pd_aon/u_pinmux_part_primary/u_pinmux_strap_sampling/u_pinmux_jtag_buf_rv/prim_clock_buf_tck/clk_o] -master_clock JTAG_TCK -add
create_generated_clock -name RRAM_JTAG_TCK -source [get_ports IOA5] -divide_by 1 \
    [get_pins top_earlgrey/earlgrey_pd_aon/u_pinmux_part_primary/u_pinmux_strap_sampling/u_pinmux_jtag_buf_rram/prim_clock_buf_tck/clk_o] -master_clock JTAG_TCK -add

set LC_JTAG_TCK_INV_PIN \
  [get_pins -leaf -filter {@pin_direction == out} -of_objects \
    [get_nets -segments -of_objects \
      [get_pins top_earlgrey/earlgrey_pd_main/u_lc_ctrl/u_dmi_jtag/i_dmi_jtag_tap/i_tck_inv/clk_no] \
    ] \
  ]

set RV_JTAG_TCK_INV_PIN \
  [get_pins -leaf -filter {@pin_direction == out} -of_objects \
    [get_nets -segments -of_objects \
      [get_pins top_earlgrey/earlgrey_pd_main/u_rv_dm/dap/i_dmi_jtag_tap/i_tck_inv/clk_no] \
    ] \
  ]

set_clock_sense -negative ${LC_JTAG_TCK_INV_PIN}
set_clock_sense -negative ${RV_JTAG_TCK_INV_PIN}

set_output_delay -add_delay             -clock JTAG_TCK -max  7.0 [get_ports IOA1]
set_output_delay -add_delay             -clock JTAG_TCK -min -5.0 [get_ports IOA1]
set_input_delay  -add_delay -clock_fall -clock JTAG_TCK -min  0.0 [get_ports {IOA0 IOA4}]
set_input_delay  -add_delay -clock_fall -clock JTAG_TCK -max  8.0 [get_ports {IOA0 IOA4}]

# Don't apply these constraints to the DFT TAP. Leave this to the
# implementation.
if { $synopsys_program_name eq "pt_shell" || $synopsys_program_name eq "icc2_shell" || $synopsys_program_name eq "dc_shell"  } {
set_clock_sense -stop_propagation -clock JTAG_TCK \
  [get_pins -leaf -filter "@pin_direction == out" -of_objects \
    [get_nets -segments -of_objects \
      [get_pins top_earlgrey/earlgrey_pd_aon/u_pinmux_part_primary/u_pinmux_strap_sampling/u_pinmux_jtag_buf_dft/prim_clock_buf_tck/clk_o] \
    ] \
  ]
} else {
set_clock_sense -logical_stop_propagation -clock JTAG_TCK \
  [get_pins -leaf -filter "@pin_direction == out" -of_objects \
    [get_nets -segments -of_objects \
      [get_pins top_earlgrey/earlgrey_pd_aon/u_pinmux_part_primary/u_pinmux_strap_sampling/u_pinmux_jtag_buf_dft/prim_clock_buf_tck/clk_o] \
    ] \
  ]
}
# Don't carry the JTAG clock through the pinmux.
set_clock_sense -stop_propagation -clock JTAG_TCK \
  [get_pins -leaf -filter "@pin_direction == out" -of_objects \
    [get_nets -segments -of_objects \
      [get_pins top_earlgrey/earlgrey_pd_aon/u_pinmux_part_primary/u_pinmux_strap_sampling/in_core_o[17]] \
    ] \
  ]
set_false_path -hold -from [get_clocks JTAG_TCK] \
  -to [get_ports IOA1] \
  -through [get_ports "IOA0 IOA4 IOA5"]  \
  -through [get_pins -leaf -filter "@pin_direction == out" -of_objects \
    [get_nets -segments -of_objects \
      [get_pins top_earlgrey/earlgrey_pd_aon/u_pinmux_part_primary/u_pinmux_strap_sampling/in_core_o*] \
    ] \
  ]

#####################
# AST clock        #
#####################

set AST_EXT_CLK_PIN IOC6
# target is 48MHz, overconstrain by factor
set AST_EXT_TCK_TARGET_PERIOD [expr $IO_TCK_TARGET_PERIOD*2]
set AST_EXT_TCK_PERIOD [expr $AST_EXT_TCK_TARGET_PERIOD*$CLK_PERIOD_FACTOR]

create_clock -name AST_EXT_CLK -period ${AST_EXT_TCK_PERIOD} [get_ports ${AST_EXT_CLK_PIN}] -add
set_clock_uncertainty -setup  ${SETUP_CLOCK_UNCERTAINTY} [get_clocks AST_EXT_CLK]

# This is not needed by CDC runs because io_clk/usb_clk/main_clk/aon_clk are propagated from ast_ext_clk in ast.lib
# we don't use this constraint to avoid unnecessary CDC issues
if {!$IS_CDC_RUN} {
    set_clock_groups -name group_ast -async -group [get_clocks AST_EXT_CLK]
}
