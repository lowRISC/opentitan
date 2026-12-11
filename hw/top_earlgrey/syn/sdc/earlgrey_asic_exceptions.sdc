# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

##########################################################
# Case analysis for quasi-static signals and false paths #
##########################################################
# This is to be used with earlgrey_asic_config.sdc (see there for the file order).

# assume a value of 0 for the (virtual) open drain pad attribute
set_case_analysis 0 [get_pins u_padring/*_pad/attr_i?od_en*]
set_case_analysis 0 [get_pins u_padring/*_pad/attr_i?virt_od_en*]

# SPI propagation through flop.
#
# Inferred registers are named as follows:
# - <signal>_reg[<index>][<field>] in the elaborated netlist
# - <signal>_reg_<index>__<field>_ after change_names
# The patterns below match both. The pin names differ between tools and libraries,
# so the output pin is ::sdc_cfg(flop_q_pin) (see earlgrey_asic_config.sdc), and
# paths that start at a register name the register cell instead of its clock pin.
# For registers inside prims, constrain the prim's own boundary pin as the level
# below differs between the generic and the various technology-specific prim mappings.
set STRAPS ${PINMUX_INSTANCE}/u_pinmux_strap_sampling
set FLOP_Q $::sdc_cfg(flop_q_pin)

set_sense -stop_propagation [get_pins ${SPI_DEVICE_INSTANCE}/u_reg/u_control_mode/q*]

# Invert pad attribute, retention, and sleep status registers of both the MIO and the DIO pads.
set_sense -stop_propagation [get_pins ${PINMUX_INSTANCE}/*io_pad_attr_q_reg*invert*/${FLOP_Q}]
set_sense -stop_propagation [get_pins ${PINMUX_INSTANCE}/*io_out_retreg_q_reg*/${FLOP_Q}]
set_sense -stop_propagation [get_pins ${PINMUX_INSTANCE}/u_reg/u_*io_pad_sleep_status*/q*]

# A hierarchical clock pin is not a timing startpoint, so start from the sequential cells themselves.
# Which leaf cells those are depends on the prim mapping, hence the filter rather than a hard-coded path.
set_false_path -to [get_ports IO*] -from [get_cells -filter "@is_sequential" \
    ${STRAPS}/u_prim_lc_sync_lc_dft_en/gen_flops.u_prim_flop_2sync/u_sync_2/*]
set_false_path -to [get_ports IO*] -from [get_cells -filter "@is_sequential" \
    ${STRAPS}/u_prim_lc_sender_pinmux_hw_debug_en/gen_flops.u_prim_flop/u_secure_anchor_flop/*]
set_false_path -to [get_ports IO*] -from [get_cells ${STRAPS}/tap_strap_q_reg*]

# Disable timing from the invert and input disable pad attributes of the MIO and DIO pads to the
# chip ports. Their paths into the CSR readback and the peripherals stay timed (the latter unless
# more specific case analysis constraints disable them).
set_false_path -to [all_outputs] -from [get_cells ${PINMUX_INSTANCE}/*io_pad_attr_q_reg*invert*]
set_false_path -to [all_outputs] -from [get_cells ${PINMUX_INSTANCE}/*io_pad_attr_q_reg*input_disable*]

if { $synopsys_program_name  == "pt_shell" } {
  # The USB flops are addressed through the boundary pins of their prims, as in
  # earlgrey_asic_clocks.sdc: the level below differs between the prim mappings, and a
  # hierarchical pin is not a startpoint, hence -from USB_CLK -through the prim output.
  set_max_delay 5 -from [get_clocks USB_CLK] \
                  -through [get_pins ${USB_INSTANCE}/usbdev_impl/u_usb_fs_nb_pe/u_usb_fs_tx/u_*_flop/q_o*] \
                  -to   [get_ports USB_*] -probe
  set_max_delay 5 -from [get_ports USB_*] \
                  -to   [get_pins ${USB_INSTANCE}/i_usbdev_iomux/cdc_io_to_usb/u_sync_1/d_i*] -probe
  set_max_delay -from ${IO_BANKS} -to ${IO_BANKS} -through [get_pins ${SYSRST_CTRL_INSTANCE}/*] ${SYSRST_MAXDELAY} -probe
}

# Prevent that clocks that are defined on a muxed pad (the I3C SCL and SDA clocks, SPI_HOST1's SCK)
# leak through every peripheral input mux in pinmux whose select is not pinned. Through the various
# combinational feedthrough paths (sysrst_ctrl, UART loopback, SPI passthrough, JTAG muxes) they
# would then even propagate back to the pinmux output muxes, then to the pads.
# The only exceptions are pinmux input muxes that really take a clock from a pad. The respective
# indices must be added by the peripheral-specific constraint sections to MIO_PERIPH_CLOCK_INPUTS.
# As the pinmux is split we do this for both partitions. This will apply a stop_propagation also to
# the unused index, i.e., the mio_to_periph_o of the other partition which is not used at top level.
# This is fine as these are anyway tied-off values. In case of a follower both partitions must and
# will receive the stop_propagation.
if {![info exists MIO_PERIPH_CLOCK_INPUTS]} {
  set MIO_PERIPH_CLOCK_INPUTS {}
}
set MIO_PERIPH_DATA_INPUTS {}
foreach_in_collection pin [get_pins ${PINMUX_PARTITIONS}/mio_to_periph_o*] {
  if {[regexp {\[([0-9]+)\]$} [get_object_name ${pin}] -> idx] &&
      [lsearch -exact ${MIO_PERIPH_CLOCK_INPUTS} ${idx}] < 0} {
    lappend MIO_PERIPH_DATA_INPUTS [get_object_name ${pin}]
  }
}
puts "INFO: stopping clock propagation at [llength ${MIO_PERIPH_DATA_INPUTS}] pinmux peripheral inputs"
set_sense -stop_propagation [get_pins ${MIO_PERIPH_DATA_INPUTS}]
