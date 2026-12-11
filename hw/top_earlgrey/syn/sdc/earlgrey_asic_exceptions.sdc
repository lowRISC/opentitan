# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

##########################################################
# Case analysis for quasi-static signals and false paths #
##########################################################
# This is to be used with earlgrey_asic_config.sdc (see there for the file order).

# assume a value of 0 for the open drain pad attribute
set_case_analysis 0 [get_pins u_padring/*_pad/attr_i?od_en*]

#SPI propagation through flop
set_sense -stop_propagation top_earlgrey/earlgrey_pd_main/u_spi_device/u_reg/u_control_mode/q_reg*/Q
set_sense -stop_propagation top_earlgrey/earlgrey_pd_aon/u_pinmux_part_primary/dio_pad_attr_q_reg_*__invert/Q
set_sense -stop_propagation top_earlgrey/earlgrey_pd_aon/u_pinmux_part_primary/dio_out_retreg_q_reg*/Q
set_sense -stop_propagation top_earlgrey/earlgrey_pd_aon/u_pinmux_part_primary/u_reg/u_dio_pad_sleep_status_en*/q_reg*/Q

set_false_path -from top_earlgrey/earlgrey_pd_aon/u_pinmux_part_primary/u_pinmux_strap_sampling/u_prim_lc_sync_lc_dft_en/gen_flops_u_prim_flop_2sync/gen_generic_u_impl_generic/u_sync_2/gen_techlib_u_impl_techlib/gen_flops*_u_size_only_reg/CK -to [get_ports IO*]
set_false_path -from top_earlgrey/earlgrey_pd_aon/u_pinmux_part_primary/u_pinmux_strap_sampling/u_prim_lc_sender_pinmux_hw_debug_en/gen_flops_u_prim_flop/u_secure_anchor_flop/gen_techlib_u_impl_techlib/gen_flops*_u_size_only_reg/CK -to [get_ports IO*]
set_false_path -from top_earlgrey/earlgrey_pd_aon/u_pinmux_part_primary/mio_pad_attr_q_reg_*input_disable/CK -to [get_ports IO*]
set_false_path -from top_earlgrey/earlgrey_pd_aon/u_pinmux_part_primary/u_pinmux_strap_sampling/tap_strap_q_reg*/CK -to [get_ports IO*]
set_false_path -from top_earlgrey/earlgrey_pd_aon/u_pinmux_part_primary/mio_pad_attr_q_reg*invert/CK -to [get_ports IO*]
set_false_path -from top_earlgrey/earlgrey_pd_aon/u_pinmux_part_primary/mio_pad_attr_q_reg*input_disable/CK -to [get_ports IO*]
set_false_path -from top_earlgrey/earlgrey_pd_aon/u_pinmux_part_primary/u_pinmux_strap_sampling/u_prim_lc_sender_pinmux_hw_debug_en/gen_flops_u_prim_flop/u_secure_anchor_flop/gen_techlib_u_impl_techlib/gen_flops_*u_size_only_reg/CK -to [get_ports IO*]
set_false_path -from top_earlgrey/earlgrey_pd_aon/u_pinmux_part_primary/u_pinmux_strap_sampling/u_prim_lc_sync_lc_dft_en/gen_flops_u_prim_flop_2sync/gen_generic_u_impl_generic/u_sync_2/gen_techlib_u_impl_techlib/gen_flops_*u_size_only_reg/CK -to [get_ports IO*]
set_false_path -from top_earlgrey/earlgrey_pd_aon/u_pinmux_part_primary/u_pinmux_strap_sampling/tap_strap_q_reg*/CK -to [get_ports IO*]
set_false_path -from top_earlgrey/earlgrey_pd_aon/u_pinmux_part_primary/dio_pad_attr_q_reg*input_disable/CK -to [get_ports IO*]
# The SPI pads are muxed pads as well, IO* does not match their ports.
set_false_path -from top_earlgrey/earlgrey_pd_aon/u_pinmux_part_primary/mio_pad_attr_q_reg*invert/CK \
    -to [get_ports {SPI_HOST_* SPI_DEV_*}]
set_false_path -from top_earlgrey/earlgrey_pd_aon/u_pinmux_part_primary/mio_pad_attr_q_reg*input_disable/CK \
    -to [get_ports {SPI_HOST_* SPI_DEV_*}]

if { $synopsys_program_name  == "pt_shell" } {
  set_max_delay 5 -from [get_pins top_earlgrey/earlgrey_pd_main/u_usbdev/usbdev_impl/u_usb_fs_nb_pe/u_usb_fs_tx/u_*_flop/${FLOP_PATH}/Q] \
                  -to   [get_ports USB_*] -probe
  set_max_delay 5 -from [get_ports USB_*] \
                  -to   [get_pins top_earlgrey/earlgrey_pd_main/u_usbdev/i_usbdev_iomux/cdc_io_to_usb/gen_generic_u_impl_generic/u_sync_1/gen_techlib_u_impl_techlib/gen_flops_0__gen_reset_to_0_u_size_only_reg/D] -probe
  set_max_delay -from ${IO_BANKS} -to ${IO_BANKS} -through [get_cells top_earlgrey/earlgrey_pd_aon/u_sysrst_ctrl/*] ${SYSRST_MAXDELAY} -probe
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
foreach_in_collection pin [get_pins top_earlgrey/earlgrey_pd_*/u_pinmux_part_*/mio_to_periph_o*] {
  if {[regexp {\[([0-9]+)\]$} [get_object_name ${pin}] -> idx] &&
      [lsearch -exact ${MIO_PERIPH_CLOCK_INPUTS} ${idx}] < 0} {
    lappend MIO_PERIPH_DATA_INPUTS [get_object_name ${pin}]
  }
}
puts "INFO: stopping clock propagation at [llength ${MIO_PERIPH_DATA_INPUTS}] pinmux peripheral inputs"
set_sense -stop_propagation [get_pins ${MIO_PERIPH_DATA_INPUTS}]
