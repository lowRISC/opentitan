# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
#
# SPI constraints on EG 2 ASIC top level. This depends on earlgrey_asic_config.sdc and
# earlgrey_asic_clocks.sdc (see earlgrey_asic_config.sdc for the file order).

puts "Applying constraints for ASIC top level SPI part"

####################################
# SPI System Parameters             #
#####################################

# Routing delay from external component to device
# Represents approximately 5 inches of trace
set PCB_DEL 0.85

# Max skew between signals. Represents approximately 3 inches.
set PCB_SKEW 0.51

# external spi host setup and hold
set HOST_SETUP_DEL 5
set HOST_HOLD_DEL -5
# Limit hold requirements for full-cycle sampling.
set HOST_HOLD_DEL_FULL_CYCLE -2

# external spi host clk-to-q
set HOST_OUT_DEL_MIN -2
set HOST_OUT_DEL_MAX  3

# external spi dev setup and hold
set STORAGE_SETUP_DEL 3
set STORAGE_HOLD_DEL -3

# external spi dev clk-to-q
set STORAGE_OUT_DEL_MIN 0
set STORAGE_OUT_DEL_MAX 9

###################################################
# SPI input output delay based Ziv Spec
###################################################
# Note: below values apply if the spec_constr variable is set to "false".
# If the spec_constr variable is set to true:
# - below values are not used, and
# - the values defined in other sections of this SDC are used instead (see e.g. "SPI_HOST_1 timing (full-cycle sampling)").
#
# For Earlgrey-PROD, both sets of constraints (spec_constr "true" and "false") have been verified.
# In the future, those can ideally be merged together.

# TODO: Which ones do we want?
set spec_constr false

if { $synopsys_program_name eq "pt_shell" } {
    set out_val 0
} else {
    set out_val 3
}

set spi_host_inp_max             11.5
set spi_host_inp_min               -1
set spi_host_out_val_max          [expr 5.5 + $out_val]
set spi_host_out_val_min          -9

# SPI_HOST1 is intended to be usable at the same frequencies as SPI_HOST0.
set spi_host1_inp_max              $spi_host_inp_max
set spi_host1_inp_min              $spi_host_inp_min
set spi_host1_out_val_max          $spi_host_out_val_max
set spi_host1_out_val_min          $spi_host_out_val_min

set spi_dev_inp_max                 5
set spi_dev_inp_min                -7
set spi_dev_inp_csb_max             5
set spi_dev_inp_csb_min            -3
set spi_dev_out_val_max           [expr 7.5 + $out_val]
set spi_dev_out_val_min            -2

set spi_tpm_inp_max                18
set spi_tpm_inp_min               -17
set spi_tpm_inp_csb_max            15
set spi_tpm_inp_csb_min           -17
set spi_tpm_out_val_max           [expr 7.5 + $out_val]
set spi_tpm_out_val_min           -22

set spi_dev_hc_inp_max             15
set spi_dev_hc_inp_min            -17
set spi_dev_hc_inp_csb_max         15
set spi_dev_hc_inp_csb_min        -17
set spi_dev_hc_out_val_max        [expr 7.5 + $out_val]
set spi_dev_hc_out_val_min        -22

set spi_fast_pass_host_inp_max     16
set spi_fast_pass_host_inp_min      0

set spi_fast_pass_dev_out_val_max   [expr 12.5 + $out_val]
set spi_fast_pass_dev_out_val_min   -2

set spi_fast_pass_soc_in_max        4.8
set spi_fast_pass_soc_in_min       -5
set spi_fast_pass_flsh_out_max     [expr  5 + $out_val]
set spi_fast_pass_flsh_out_min     -4.8

set spi_slow_pass_flsh_in_max    10.7
set spi_slow_pass_flsh_in_min       0
set spi_slow_pass_soc_out_max      [expr 6.7 + $out_val]
set spi_slow_pass_soc_out_min      -2

#################
# SPI DEV clock #
#################
# TODO
# Add source delays for generated clocks

# The SPI DEV section is for all non-passthrough modes with full-cycle sampling.
# The full-cycle sampling target frequency is 48 MHz.
set SPI_DEV_CLK_PIN SPI_DEV_CLK
# Overconstrain to 50 MHz.
set SPI_DEV_TCK_HALF [expr ${SPI_DEV_TCK} / 2]
#set_ideal_network ${SPI_DEV_CLK_PIN}

# Board skew affects input sampling path.
set SPI_DEV_IN_DEL_MIN [expr ${HOST_OUT_DEL_MIN} - ${PCB_SKEW}]
set SPI_DEV_IN_DEL_MAX [expr ${HOST_OUT_DEL_MAX} + ${PCB_SKEW}]

# Board propagation delay affects return path.
set SPI_DEV_OUT_DEL_MIN ${HOST_HOLD_DEL}
set SPI_DEV_OUT_DEL_MIN_FC ${HOST_HOLD_DEL_FULL_CYCLE}
set SPI_DEV_OUT_DEL_MAX [expr ${HOST_SETUP_DEL} + 2 * ${PCB_DEL}]

create_clock -name SPI_DEV_CLK  -period ${SPI_DEV_TCK} [get_ports ${SPI_DEV_CLK_PIN}] -add
set_clock_uncertainty ${SETUP_CLOCK_UNCERTAINTY} [get_clocks SPI_DEV_CLK]
set_propagated_clock SPI_DEV_CLK

create_generated_clock -name SPI_DEV_IN_CLK \
    -source [get_ports ${SPI_DEV_CLK_PIN}] -divide_by 1 \
    [get_pins ${SPI_DEVICE_INSTANCE}/u_clk_spi_in_buf/${BUF_CLK_PIN}] -master_clock SPI_DEV_CLK -add
create_generated_clock -name SPI_DEV_OUT_CLK \
    -source [get_ports ${SPI_DEV_CLK_PIN}] -divide_by 1 -invert \
    [get_pins ${SPI_DEVICE_INSTANCE}/u_clk_spi_out_buf/${BUF_CLK_PIN}] -master_clock SPI_DEV_CLK -add

# bidir ports
set SPI_DEV_DATA_PORTS [get_ports {SPI_DEV_D0 SPI_DEV_D1 SPI_DEV_D2 SPI_DEV_D3}]
if {$spec_constr} {
set_input_delay -min ${SPI_DEV_IN_DEL_MIN} ${SPI_DEV_DATA_PORTS} \
    -clock_fall -clock SPI_DEV_CLK -add_delay
set_input_delay -max ${SPI_DEV_IN_DEL_MAX} ${SPI_DEV_DATA_PORTS} \
    -clock_fall -clock SPI_DEV_CLK -add_delay
} else {
set_input_delay -min $spi_dev_inp_min ${SPI_DEV_DATA_PORTS} \
    -clock_fall -clock SPI_DEV_CLK -add_delay
set_input_delay -max $spi_dev_inp_max ${SPI_DEV_DATA_PORTS} \
    -clock_fall -clock SPI_DEV_CLK -add_delay
}
# Full-cycle sampling has the host on the next falling edge.
if {$spec_constr} {
set_output_delay -min ${SPI_DEV_OUT_DEL_MIN_FC} ${SPI_DEV_DATA_PORTS} \
    -clock_fall -clock SPI_DEV_CLK -add_delay
set_output_delay -max ${SPI_DEV_OUT_DEL_MAX} ${SPI_DEV_DATA_PORTS} \
    -clock_fall -clock SPI_DEV_CLK -add_delay
} else {
set_output_delay -min $spi_dev_out_val_min ${SPI_DEV_DATA_PORTS} \
    -clock_fall -clock SPI_DEV_CLK -add_delay
set_output_delay -max $spi_dev_out_val_max ${SPI_DEV_DATA_PORTS} \
    -clock_fall -clock SPI_DEV_CLK -add_delay
}
set_multicycle_path -setup 2 -from [get_clocks SPI_DEV_IN_CLK] \
    -to [get_clocks SPI_DEV_CLK] -through [get_ports ${SPI_DEV_DATA_PORTS}]
#leonids updated based on interaction with Alex
set_multicycle_path -hold -end 1 -from [get_clocks SPI_DEV_IN_CLK] \
    -to [get_clocks SPI_DEV_CLK] -through [get_ports ${SPI_DEV_DATA_PORTS}]

# SPI DEV CSB, the chip-select for non-TPM modes, acts as clock, data, and
# reset.
create_clock -name SPI_DEV_CSB_CLK -period [expr 2 * ${SPI_DEV_TCK}] \
    -waveform "${SPI_DEV_TCK_HALF} [expr ${SPI_DEV_TCK_HALF} + ${SPI_DEV_TCK}]" \
    [get_ports SPI_DEV_CS_L] -add
if {$spec_constr} {
set_clock_latency -source -min ${SPI_DEV_IN_DEL_MIN} [get_clocks SPI_DEV_CSB_CLK]
set_clock_latency -source -max ${SPI_DEV_IN_DEL_MAX} [get_clocks SPI_DEV_CSB_CLK]
} else {
set_clock_latency -source -min $spi_dev_inp_csb_min [get_clocks SPI_DEV_CSB_CLK]
set_clock_latency -source -max $spi_dev_inp_csb_max [get_clocks SPI_DEV_CSB_CLK]
}
set_propagated_clock [get_clocks SPI_DEV_CSB_CLK]
if { $synopsys_program_name eq "pt_shell" || $synopsys_program_name eq "icc2_shell" || $synopsys_program_name eq "dc_shell"  } {
set_clock_sense -stop_propagation [get_pins -leaf -of_objects ${SPI_DEVICE_INSTANCE}/u_csb_buf/out_o[0]]
} else {
set_clock_sense -logical_stop_propagation [get_pins -leaf -of_objects [get_pins ${SPI_DEVICE_INSTANCE}/u_csb_buf/out_o[0]]]
}
# CSB-clocked status bits to various negedge-triggered flops, especially in the
# serializer.
# Advance the hold edge by one cycle, since CSB changes nominally on the same
# edge as SPI_DEV_OUT_CLK, but SPI_DEV_OUT_CLK isn't actually toggling.
#set_ideal_network [get_pins ${SPI_DEVICE_INSTANCE}/u_csb_rst_scan_mux/clk_o]
set_multicycle_path -hold -end -from [get_clocks SPI_DEV_CSB_CLK] \
    -to [get_clocks SPI_DEV_OUT_CLK] 1
# Because this section does full-cycle sampling, the same moving of the capture
# edge is needed for SPI_DEV_CSB_CLK -> SPI_DEV_D* hold analysis. The default
# falling edge of SPI_DEV_CLK would not be active.
set_multicycle_path -hold -end -from [get_clocks SPI_DEV_CSB_CLK] \
    -to [get_clocks SPI_DEV_CLK] -through [get_ports ${SPI_DEV_DATA_PORTS}] 1
# Relax the hold time constraint for the passthrough clock gate. Really this is
# to accommodate the gate for the inverted clock, which isn't active for the
# modes used for these constraints. However, it would be an okay outcome if the
# filter result reached the gate before even the 7th clock edge got out.
set_multicycle_path -hold -end 1 -from [get_clocks SPI_DEV_CLK] \
    -to [get_pins -leaf -filter "@pin_direction == in" -of_objects \
        [get_nets ${SPI_DEVICE_INSTANCE}/u_passthrough/sck_gate_en]]

##
# Remove hold analysis from the following paths to ports. Even though the pins
# can change before the prior data was latched upstream, their effect is held
# back by other logic on SPI_DEV_OUT_CLK.
# Note: The final output logic equation must not permit glitches in the presence
# of changes on the listed pins. Otherwise, any hold time failures could be
# real.
##

# This path is from locality logic that is on the *_IN_CLK domain and selects
# between fixed values or the return-by-hw register value. The flopped bits
# settle in the middle of the command/address phase, many cycles before the
# data phase.
set_false_path -hold -from [get_clocks SPI_DEV_IN_CLK] \
    -to [get_ports ${SPI_DEV_DATA_PORTS}] \
    -through [get_pins -leaf -filter "@pin_direction == out" -of_objects \
               [get_nets -segments -of_objects \
                 [get_pins ${SPI_DEVICE_INSTANCE}/u_spi_tpm/miso_o]]]

# Remove scan paths for timing analysis
# TODO Those don't exist in the design
# set_clock_sense -stop_propagation -clock SPI_DEV_CLK [get_pins -leaf -filter "@pin_direction == in" -of_objects [get_nets -segments -of_objects [get_pins u_ast/u_scan_clk/in_i*]]]
# set_false_path -from [get_clocks SPI_DEV_CSB_CLK] \
#     -through [get_pins -leaf -filter "@pin_direction == in" -of_objects \
#         [get_nets -segments -of_objects \
#             [get_pins u_ast/u_scan_rst_n/in_i*]]]


############################
# SPI DEV HALF CYCLE clock #
############################
# The SPI DEV HALF CYCLE section is for all non-passthrough modes with
# half-cycle sampling.
# The half-cycle sampling target frequency is 24 MHz.
set SPI_DEV_CLK_PIN SPI_DEV_CLK
# Overconstrain to 25 MHz.
set SPI_DEV_HC_TCK_HALF [expr ${SPI_DEV_HC_TCK} / 2]

create_clock -name SPI_DEV_HC_CLK -period ${SPI_DEV_HC_TCK} [get_ports ${SPI_DEV_CLK_PIN}] -add
set_clock_uncertainty ${SETUP_CLOCK_UNCERTAINTY} [get_clocks SPI_DEV_HC_CLK]
set_propagated_clock SPI_DEV_HC_CLK

create_generated_clock -name SPI_DEV_HC_IN_CLK \
    -source [get_ports ${SPI_DEV_CLK_PIN}] -divide_by 1 \
    [get_pins ${SPI_DEVICE_INSTANCE}/u_clk_spi_in_buf/${BUF_CLK_PIN}] -add -master_clock SPI_DEV_HC_CLK
create_generated_clock -name SPI_DEV_HC_OUT_CLK \
    -source [get_ports ${SPI_DEV_CLK_PIN}] -divide_by 1 -invert \
    [get_pins ${SPI_DEVICE_INSTANCE}/u_clk_spi_out_buf/${BUF_CLK_PIN}] -add -master_clock SPI_DEV_HC_CLK

# bidir ports
set SPI_DEV_DATA_PORTS [get_ports {SPI_DEV_D0 SPI_DEV_D1 SPI_DEV_D2 SPI_DEV_D3}]
if {$spec_constr} {
set_input_delay -min ${SPI_DEV_IN_DEL_MIN} ${SPI_DEV_DATA_PORTS} \
    -clock_fall -clock SPI_DEV_HC_CLK -add_delay
set_input_delay -max ${SPI_DEV_IN_DEL_MAX} ${SPI_DEV_DATA_PORTS} \
    -clock_fall -clock SPI_DEV_HC_CLK -add_delay
} else {
set_input_delay -min $spi_dev_hc_inp_min ${SPI_DEV_DATA_PORTS} \
    -clock_fall -clock SPI_DEV_HC_CLK -add_delay
set_input_delay -max $spi_dev_hc_inp_max ${SPI_DEV_DATA_PORTS} \
    -clock_fall -clock SPI_DEV_HC_CLK -add_delay
}
# Half-cycle sampling has the host on the next rising edge.
if {$spec_constr} {
set_output_delay -min ${SPI_DEV_OUT_DEL_MIN} ${SPI_DEV_DATA_PORTS} \
    -clock SPI_DEV_HC_CLK -add_delay
set_output_delay -max ${SPI_DEV_OUT_DEL_MAX} ${SPI_DEV_DATA_PORTS} \
    -clock SPI_DEV_HC_CLK -add_delay
} else {
set_output_delay -min $spi_dev_hc_out_val_min ${SPI_DEV_DATA_PORTS} \
    -clock SPI_DEV_HC_CLK -add_delay
set_output_delay -max $spi_dev_hc_out_val_max ${SPI_DEV_DATA_PORTS} \
    -clock SPI_DEV_HC_CLK -add_delay
}
# SPI DEV CSB, the chip-select for non-TPM modes, acts as clock, data, and
# reset.
create_clock -name SPI_DEV_HC_CSB_CLK -period [expr 2 * ${SPI_DEV_HC_TCK}] \
    -waveform "${SPI_DEV_HC_TCK_HALF} [expr ${SPI_DEV_HC_TCK_HALF} + ${SPI_DEV_HC_TCK}]" \
    [get_ports SPI_DEV_CS_L] -add
if {$spec_constr} {
set_clock_latency -source -min ${SPI_DEV_IN_DEL_MIN} [get_clocks SPI_DEV_HC_CSB_CLK]
set_clock_latency -source -max ${SPI_DEV_IN_DEL_MAX} [get_clocks SPI_DEV_HC_CSB_CLK]
} else {
set_clock_latency -source -min $spi_dev_hc_inp_csb_min [get_clocks SPI_DEV_HC_CSB_CLK]
set_clock_latency -source -max $spi_dev_hc_inp_csb_max [get_clocks SPI_DEV_HC_CSB_CLK]
}
set_propagated_clock [get_clocks SPI_DEV_HC_CSB_CLK]
if { $synopsys_program_name eq "pt_shell" || $synopsys_program_name eq "icc2_shell" || $synopsys_program_name eq "dc_shell"  } {
set_clock_sense -stop_propagation [get_pins -leaf -of_objects ${SPI_DEVICE_INSTANCE}/u_csb_buf/out_o[0]]
} else {
set_clock_sense -logical_stop_propagation [get_pins -leaf -of_objects ${SPI_DEVICE_INSTANCE}/u_csb_buf/out_o[0]]
}
# CSB-clocked status bits to various negedge-triggered flops, especially in the
# serializer.
# Advance the hold edge by one cycle, since CSB changes nominally on the same
# edge as SPI_DEV_OUT_CLK, but SPI_DEV_OUT_CLK isn't actually toggling.
#set_ideal_network [get_pins ${SPI_DEVICE_INSTANCE}/u_csb_rst_scan_mux/clk_o]
set_multicycle_path -hold -end -from [get_clocks SPI_DEV_HC_CSB_CLK] \
    -to [get_clocks SPI_DEV_HC_OUT_CLK] 1
# Because this section does full-cycle sampling, the same moving of the capture
# edge is needed for SPI_DEV_CSB_CLK -> SPI_DEV_D* hold analysis. The default
# falling edge of SPI_DEV_CLK would not be active.
set_multicycle_path -hold -end -from [get_clocks SPI_DEV_HC_CSB_CLK] \
    -to [get_clocks SPI_DEV_HC_CLK] -through [get_ports ${SPI_DEV_DATA_PORTS}] 1
# Relax the hold time constraint for the passthrough clock gate. Really this is
# to accommodate the gate for the inverted clock, which isn't active for the
# modes used for these constraints. However, it would be an okay outcome if the
# filter result reached the gate before even the 7th clock edge got out.
set_multicycle_path -hold -end 1 -from [get_clocks SPI_DEV_HC_CLK] \
    -to [get_pins -leaf -filter "@pin_direction == in" -of_objects \
        [get_nets ${SPI_DEVICE_INSTANCE}/u_passthrough/sck_gate_en]]

##
# Remove hold analysis from the following paths to ports. Even though the pins
# can change before the prior data was latched upstream, their effect is held
# back by other logic on SPI_DEV_HC_OUT_CLK.
# Note: The final output logic equation must not permit glitches in the presence
# of changes on the listed pins. Otherwise, any hold time failures could be
# real.
##

# This path is from locality logic that is on the *_IN_CLK domain and selects
# between fixed values or the return-by-hw register value. The flopped bits
# settle in the middle of the command/address phase, many cycles before the
# data phase.
set_false_path -hold -from [get_clocks SPI_DEV_HC_IN_CLK] \
    -to [get_ports ${SPI_DEV_DATA_PORTS}] \
    -through [get_pins -leaf -filter "@pin_direction == out" -of_objects \
               [get_nets -segments -of_objects \
                 [get_pins ${SPI_DEVICE_INSTANCE}/u_spi_tpm/miso_o]]]

# TODO Those don't exist in the design
# Remove scan paths for timing analysis
# set_clock_sense -stop_propagation -clock SPI_DEV_HC_CLK [get_pins -leaf -filter "@pin_direction == in" -of_objects [get_nets -segments -of_objects [get_pins u_ast/u_scan_clk/in_i*]]]
# set_false_path -from [get_clocks SPI_DEV_HC_CSB_CLK] \
#     -through [get_pins -leaf -filter "@pin_direction == in" -of_objects \
#         [get_nets -segments -of_objects \
#             [get_pins u_ast/u_scan_rst_n/in_i*]]]

# false path from spi_cmdparse to the ports on SPI_DEV_HC_CLK
set_false_path -hold -from [get_clocks SPI_DEV_HC_IN_CLK] \
    -to [get_clocks SPI_DEV_HC_CLK] \
    -through [get_pins -leaf -filter "@pin_direction == out" -of_objects \
        [get_cells -filter "@is_sequential" ${SPI_DEVICE_INSTANCE}/u_cmdparse/*]]

set_false_path -hold -from [get_clocks SPI_DEV_HC_IN_CLK] \
    -to [get_clocks SPI_DEV_HC_CLK] \
    -through [get_pins -leaf -filter "@pin_direction == out" -of_objects \
        [get_cells -filter "@is_sequential" ${SPI_DEVICE_INSTANCE}/u_passthrough/cmd_info_reg*read_pipeline_mode*]]

####################
# SPI DEV TPM mode #
####################
# The SPI DEV TPM section is for TPM mode with half-cycle sampling. The TPM mode
# has its own constraint section, since the setup and hold characteristics come
# from the TPM spec, and these may be substantially different from what are
# required for flash mode.
# The half-cycle sampling target frequency is 24 MHz. Over-constrain to 25 MHz.
set SPI_TPM_TCK 40.0
set SPI_TPM_TCK_HALF [expr ${SPI_TPM_TCK} / 2]
set SPI_TPM_CSB_HOLD 5.0
set SPI_TPM_CSB_SETUP 10.0
set SPI_TPM_MOSI_HOLD 5.0
set SPI_TPM_MOSI_SETUP 10.0
set SPI_TPM_MISO_CLKQ_MIN 0.0
set SPI_TPM_MISO_CLKQ_MAX 12.6
set SPI_TPM_CSB_IN_DEL_MIN [expr ${SPI_TPM_CSB_HOLD} - ${SPI_TPM_TCK_HALF}]
set SPI_TPM_CSB_IN_DEL_MAX [expr ${SPI_TPM_TCK_HALF} - ${SPI_TPM_CSB_SETUP}]
set SPI_TPM_MOSI_IN_DEL_MIN [expr ${SPI_TPM_MOSI_HOLD} - ${SPI_TPM_TCK_HALF}]
set SPI_TPM_MOSI_IN_DEL_MAX [expr ${SPI_TPM_TCK_HALF} - ${SPI_TPM_MOSI_SETUP}]
set SPI_TPM_MISO_OUT_DEL_MIN ${SPI_TPM_MISO_CLKQ_MIN}
set SPI_TPM_MISO_OUT_DEL_MAX [expr ${SPI_TPM_TCK_HALF} - ${SPI_TPM_MISO_CLKQ_MAX}]

create_clock -name SPI_TPM_CLK -add -period ${SPI_TPM_TCK} [get_ports ${SPI_DEV_CLK_PIN}]
set_clock_uncertainty ${SETUP_CLOCK_UNCERTAINTY} [get_clocks SPI_TPM_CLK]
set_propagated_clock SPI_TPM_CLK

create_generated_clock -name SPI_TPM_IN_CLK \
    -source [get_ports ${SPI_DEV_CLK_PIN}] -divide_by 1 \
    -master_clock SPI_TPM_CLK -add \
    [get_pins ${SPI_DEVICE_INSTANCE}/u_clk_spi_in_buf/${BUF_CLK_PIN}]
create_generated_clock -name SPI_TPM_OUT_CLK \
    -source [get_ports ${SPI_DEV_CLK_PIN}] -divide_by 1 -invert \
    -master_clock SPI_TPM_CLK -add \
    [get_pins ${SPI_DEVICE_INSTANCE}/u_clk_spi_out_buf/${BUF_CLK_PIN}]

# bidir ports
if {$spec_constr} {
set_input_delay -min ${SPI_TPM_MOSI_IN_DEL_MIN} [get_ports SPI_DEV_D0] \
    -clock_fall -clock SPI_TPM_CLK -add_delay
set_input_delay -max ${SPI_TPM_MOSI_IN_DEL_MAX} [get_ports SPI_DEV_D0] \
    -clock_fall -clock SPI_TPM_CLK -add_delay
} else {
set_input_delay -min $spi_tpm_inp_min [get_ports SPI_DEV_D0] \
    -clock_fall -clock SPI_TPM_CLK -add_delay
set_input_delay -max $spi_tpm_inp_max [get_ports SPI_DEV_D0] \
    -clock_fall -clock SPI_TPM_CLK -add_delay
}
# Half-cycle sampling has the host on the next rising edge.
if {$spec_constr} {
set_output_delay -min ${SPI_TPM_MISO_OUT_DEL_MIN} [get_ports SPI_DEV_D1] \
    -clock SPI_TPM_CLK -add_delay
set_output_delay -max ${SPI_TPM_MISO_OUT_DEL_MAX} [get_ports SPI_DEV_D1] \
    -clock SPI_TPM_CLK -add_delay
} else {
set_output_delay -min $spi_tpm_out_val_min [get_ports SPI_DEV_D1] \
    -clock SPI_TPM_CLK -add_delay
set_output_delay -max $spi_tpm_out_val_max [get_ports SPI_DEV_D1] \
    -clock SPI_TPM_CLK -add_delay
}
# SPI TPM CSB, the chip-select for TPM mode.
# The SPI TPM CSB can be muxed to IOA2, IOA4 and IOA7, but:
# - IOA7 has been selected as the primary target and we guarantee it meets timing.
# - IOA2 was selected as a secondary opportunistic target.
set TPM_CSB_PORT [get_ports {IOA7 IOA2}]

# TPM CSB input delays.
if {$spec_constr} {
set_input_delay -min ${SPI_TPM_CSB_IN_DEL_MIN} [get_ports ${TPM_CSB_PORT}] \
    -clock SPI_TPM_CLK -clock_fall -add_delay
set_input_delay -max ${SPI_TPM_CSB_IN_DEL_MAX} [get_ports ${TPM_CSB_PORT}] \
    -clock SPI_TPM_CLK -clock_fall -add_delay
} else {
set_input_delay -min $spi_tpm_inp_csb_min [get_ports ${TPM_CSB_PORT}] \
    -clock SPI_TPM_CLK -clock_fall -add_delay
set_input_delay -max $spi_tpm_inp_csb_max [get_ports ${TPM_CSB_PORT}] \
    -clock SPI_TPM_CLK -clock_fall -add_delay
}
# Relax hold path for TPM CSB, since CSB changes nominally on the same edge as
# SPI_TPM_OUT_CLK, but the latter isn't actually toggling.
# Every one of these paths leaves the TPM reset mux, so go through its output
# rather than through the leaf loads of the reset net as before mapping, several
# of those loads are tool-generated gates, which some tools do not accept as
# exception anchor points.
set_multicycle_path -hold -end 1 -from [get_ports ${TPM_CSB_PORT}] \
    -to [get_clocks SPI_TPM_OUT_CLK] \
    -through [get_pins ${SPI_DEVICE_INSTANCE}/u_tpm_csb_rst_scan_mux/clk_o]
# Relax the hold time constraint for the passthrough clock gate. Really this is
# to accommodate the gate for the inverted clock, which isn't active for the
# modes used for these constraints. However, it would be an okay outcome if the
# filter result reached the gate before even the 7th clock edge got out.
set_multicycle_path -hold -end 1 -from [get_clocks SPI_TPM_CLK] \
  -to [get_pins -leaf -filter "@pin_direction == in" -of_objects \
      [get_nets ${SPI_DEVICE_INSTANCE}/u_passthrough/sck_gate_en]]

# Remove paths originating from flash logic. Entries are {launch clock, spi_device pin}.
foreach {clk pin} {
  SPI_TPM_IN_CLK  u_p2s/data_valid_i
  SPI_TPM_IN_CLK  u_p2s/data_i*
  SPI_TPM_OUT_CLK u_p2s/s_o*
  SPI_TPM_OUT_CLK u_p2s/s_en_o*
  SPI_TPM_OUT_CLK u_read_pipe_stg1/q_o*
  SPI_TPM_OUT_CLK u_read_en_pipe_stg1/q_o*
  SPI_TPM_OUT_CLK u_read_pipe_stg2/q_o*
  SPI_TPM_OUT_CLK u_read_en_pipe_stg2/q_o*
} {
  set_false_path -from [get_clocks ${clk}] \
      -to [get_ports ${SPI_DEV_DATA_PORTS}] \
      -through [get_pins -leaf -filter "@pin_direction == out" -of_objects \
                 [get_nets -segments -of_objects \
                   [get_pins ${SPI_DEVICE_INSTANCE}/${pin}]]]
}

##
# Remove hold analysis from the following paths to ports. Even though the pins
# can change before the prior data was latched upstream, their effect is held
# back by other logic on SPI_TPM_OUT_CLK.
# Note: The final output logic equation must not permit glitches in the presence
# of changes on the listed pins. Otherwise, any hold time failures could be
# real.
##

# This path is from locality logic that is on the *_IN_CLK domain and selects
# between fixed values or the return-by-hw register value. The flopped bits
# settle in the middle of the command/address phase, many cycles before the
# data phase.
set_false_path -hold -from [get_clocks SPI_TPM_IN_CLK] \
    -to [get_ports ${SPI_DEV_DATA_PORTS}] \
    -through [get_pins -leaf -filter "@pin_direction == out" -of_objects \
               [get_nets -segments -of_objects \
                 [get_pins ${SPI_DEVICE_INSTANCE}/u_spi_tpm/miso_o]]]

# Remove scan paths for timing analysis
# TODO Those don't exist in the design
# set_clock_sense -stop_propagation -clock SPI_TPM_CLK [get_pins -leaf -filter "@pin_direction == in" -of_objects [get_nets -segments -of_objects [get_pins u_ast/u_scan_clk/in_i*]]]

set_false_path -hold -from [get_clocks SPI_TPM_IN_CLK] \
    -to [get_clocks SPI_TPM_CLK] \
    -through [get_pins -leaf -filter "@pin_direction == out" -of_objects \
        [get_cells -filter "@is_sequential" ${SPI_DEVICE_INSTANCE}/u_cmdparse/*]]

set_false_path -hold -from [get_clocks SPI_TPM_CLK] \
  -to [get_clocks SPI_TPM_CLK] \
  -through [get_pins -leaf -filter "@pin_direction == out" -of_objects \
      [get_cells -filter "@is_sequential" ${SPI_DEVICE_INSTANCE}/u_passthrough/cmd_info_reg*read_pipeline_mode*]]

##################
# SPI HOST clock #
##################
# SPI host core logic operates on the IO_CLK
#
# See https://docs.google.com/drawings/d/1qkUnXaRafIPyBnVpreqfbF_zSy0xlpHqXMZp6F-j8Cc/edit?usp=sharing
# During pre-layout, the SPI_HOST_CLK source latencies are estimated to account
# for pad and logic latencies. After CTS, source latency must be removed as all
# clocks are propagated.

# cascaded generated clock on the port
create_generated_clock -name SPI_HOST_CLK -source [get_pins ${IO_CLK_PIN}] \
                       -divide_by 2 [get_ports SPI_HOST_CLK] -master_clock  IO_CLK -add

# Multi-cycle path to adjust the hold edge, since launch and capture edges are
# opposite in the SPI_HOST_CLK domain.
set_multicycle_path -setup 1 -start -from [get_clocks IO_CLK] -to [get_clocks SPI_HOST_CLK]
set_multicycle_path -hold  1 -start -from [get_clocks IO_CLK] -to [get_clocks SPI_HOST_CLK]

# set multicycle path for data going from SPI_HOST_CLK to logic
# the SPI host logic will read these paths at "full cycle"
set_multicycle_path -setup 2 -end -from [get_clocks SPI_HOST_CLK] -to [get_clocks IO_CLK]
set_multicycle_path -hold 1  -end -from [get_clocks SPI_HOST_CLK] -to [get_clocks IO_CLK]

# computed delays from connected device
# host in has 2x the pcb delay to account for delays on both outgoing clocks and incoming data
set SPI_HOST_OUT_DEL_MIN [expr ${STORAGE_HOLD_DEL}  - ${PCB_SKEW}]
set SPI_HOST_OUT_DEL_MAX [expr ${STORAGE_SETUP_DEL} + ${PCB_SKEW}]
set SPI_HOST_IN_DEL_MIN  [expr ${STORAGE_OUT_DEL_MIN}]
set SPI_HOST_IN_DEL_MAX  [expr ${STORAGE_OUT_DEL_MAX} + 2 * ${PCB_DEL}]

# bidir ports, with the downstream device launching on falling edge
set SPI_HOST_DATA_PORTS [get_ports SPI_HOST_D*]
if {$spec_constr} {
set_input_delay -min ${SPI_HOST_IN_DEL_MIN} ${SPI_HOST_DATA_PORTS} \
    -clock_fall -clock SPI_HOST_CLK -add_delay
set_input_delay -max ${SPI_HOST_IN_DEL_MAX} ${SPI_HOST_DATA_PORTS} \
    -clock_fall -clock SPI_HOST_CLK -add_delay
set_output_delay -min ${SPI_HOST_OUT_DEL_MIN} \
    [get_ports "SPI_HOST_CS_L ${SPI_HOST_DATA_PORTS}"] \
    -clock SPI_HOST_CLK -add_delay
set_output_delay -max ${SPI_HOST_OUT_DEL_MAX} \
    [get_ports "SPI_HOST_CS_L ${SPI_HOST_DATA_PORTS}"] \
    -clock SPI_HOST_CLK -add_delay
} else {
set_input_delay -min $spi_host_inp_min ${SPI_HOST_DATA_PORTS} \
    -clock_fall -clock SPI_HOST_CLK -add_delay
set_input_delay -max $spi_host_inp_max ${SPI_HOST_DATA_PORTS} \
    -clock_fall -clock SPI_HOST_CLK -add_delay
set_output_delay -min $spi_host_out_val_min \
    [get_ports "SPI_HOST_CS_L ${SPI_HOST_DATA_PORTS}"] \
    -clock SPI_HOST_CLK -add_delay
set_output_delay -max $spi_host_out_val_max \
    [get_ports "SPI_HOST_CS_L ${SPI_HOST_DATA_PORTS}"] \
    -clock SPI_HOST_CLK -add_delay
}

##########################################
# SPI DEV SLOW clock Passthru Operation  #
##########################################
# Passthrough target freq for slow commands is 24MHz. Using 25MHz to over-constrain
# For details on SPI passthrough timing, please see
# https://docs.google.com/presentation/d/1GEPxKaOsr9ZcJwI_MBEL74P7jQvBFzOdzSbgru_yVLQ/edit?usp=sharing
# See the SPI TPM section for half-cycle sampling with non-passthrough modes.
#
# The constraints below take the following approach:
# Define incoming passthrough clock on the SPI_DEV_CLK pin and relate all the inputs to it.
# Define also output delays since all pins are bidirectional.
# Define outgoing passthrough clock on the SPI_HOST_CLK pin but make sure it is a generated version
# of the incoming passthrough clock, relate the host side pins to this clock in both input/output
# directions.

set SPI_DEV_SLOW_PASS_TCK_HALF [expr ${SPI_DEV_SLOW_PASS_TCK} / 2]
create_clock -name SPI_DEV_SLOW_PASS_CLK -period ${SPI_DEV_SLOW_PASS_TCK} \
    [get_ports ${SPI_DEV_CLK_PIN}] -add
set_clock_uncertainty ${SETUP_CLOCK_UNCERTAINTY} [get_clocks SPI_DEV_SLOW_PASS_CLK]

# clocks used by spi device internally
create_generated_clock -name SPI_DEV_SLOW_PASS_IN_CLK \
    -source [get_ports ${SPI_DEV_CLK_PIN}] -divide_by 1 \
    -master_clock SPI_DEV_SLOW_PASS_CLK -add \
    [get_pins ${SPI_DEVICE_INSTANCE}/u_clk_spi_in_buf/${BUF_CLK_PIN}]
create_generated_clock -name SPI_DEV_SLOW_PASS_OUT_CLK \
    -source [get_ports ${SPI_DEV_CLK_PIN}] -divide_by 1 -invert \
    -master_clock SPI_DEV_SLOW_PASS_CLK -add \
    [get_pins ${SPI_DEVICE_INSTANCE}/u_clk_spi_out_buf/${BUF_CLK_PIN}]


# clocks accounting for propagation delay to the other side
create_generated_clock -name SPI_HOST_SLOW_PASS_CLK \
    -source [get_ports ${SPI_DEV_CLK_PIN}] -divide_by 1 \
    -master_clock SPI_DEV_SLOW_PASS_CLK -add \
    [get_ports SPI_HOST_CLK]

# The propagated properties are needed to ensure the passthrough clocks assume all passthrough delay.
# This is done specifically for the passthrough interface to get realistic timing even during
# pre-layout.
set_propagated_clock [get_clock SPI_DEV_SLOW_PASS_CLK]
set_propagated_clock [get_clock SPI_HOST_SLOW_PASS_CLK]

# bidir ports facing host, with full-cycle sampling at the upstream host
if {$spec_constr} {
# This is the fast passthrough mode: Check the direct timing paths from an upstream host to a downstream Flash device.
# SPI Device is defined as input and SPI Host is defined as output.
set_input_delay -min ${SPI_DEV_IN_DEL_MIN} ${SPI_DEV_DATA_PORTS} \
    -clock_fall -clock SPI_DEV_SLOW_PASS_CLK -add_delay
set_input_delay -max ${SPI_DEV_IN_DEL_MAX} ${SPI_DEV_DATA_PORTS} \
    -clock_fall -clock SPI_DEV_SLOW_PASS_CLK -add_delay
set_output_delay -min ${SPI_DEV_OUT_DEL_MIN_FC} ${SPI_DEV_DATA_PORTS} \
    -clock_fall -clock SPI_DEV_SLOW_PASS_CLK -add_delay
set_output_delay -max ${SPI_DEV_OUT_DEL_MAX} ${SPI_DEV_DATA_PORTS} \
    -clock_fall -clock SPI_DEV_SLOW_PASS_CLK -add_delay
} else {
# This is the slow passthrough mode: Check the direct timing paths from a downstream Flash device to an upstream host.
# SPI Device is defined as output only and SPI Host is defined as input.
# No set_input_delay constraints for SPI Device (these are applied for the fast passthrough mode and for other SPI modes).
set_output_delay -min $spi_slow_pass_soc_out_min ${SPI_DEV_DATA_PORTS} \
    -clock_fall -clock SPI_DEV_SLOW_PASS_CLK -add_delay
set_output_delay -max $spi_slow_pass_soc_out_max ${SPI_DEV_DATA_PORTS} \
    -clock_fall -clock SPI_DEV_SLOW_PASS_CLK -add_delay
}
set_multicycle_path -setup 2 -from [get_clocks SPI_DEV_SLOW_PASS_IN_CLK] \
    -to [get_clocks SPI_DEV_SLOW_PASS_CLK] -through [get_ports ${SPI_DEV_DATA_PORTS}]
#leonids updated based on interaction with Alex
set_multicycle_path -hold -end 1 -from [get_clocks SPI_DEV_SLOW_PASS_IN_CLK] \
    -to [get_clocks SPI_DEV_SLOW_PASS_CLK] -through [get_ports ${SPI_DEV_DATA_PORTS}]

# bidir ports facing storage device
if {$spec_constr} {
# This is the fast passthrough mode: Check the direct timing paths from an upstream host to a downstream Flash device.
# SPI Device is defined as input and SPI Host is defined as output.
set_input_delay -min ${SPI_HOST_IN_DEL_MIN} ${SPI_HOST_DATA_PORTS} \
    -clock_fall -clock SPI_HOST_SLOW_PASS_CLK -add_delay
set_input_delay -max ${SPI_HOST_IN_DEL_MAX} ${SPI_HOST_DATA_PORTS} \
    -clock_fall -clock SPI_HOST_SLOW_PASS_CLK -add_delay
set_output_delay -min ${SPI_HOST_OUT_DEL_MIN} \
    [get_ports "SPI_HOST_CS_L ${SPI_HOST_DATA_PORTS}"] \
    -clock SPI_HOST_SLOW_PASS_CLK -add_delay
set_output_delay -max ${SPI_HOST_OUT_DEL_MAX} \
    [get_ports "SPI_HOST_CS_L ${SPI_HOST_DATA_PORTS}"] \
    -clock SPI_HOST_SLOW_PASS_CLK -add_delay
} else {
# This is the slow passthrough mode: Check the direct timing paths from a downstream Flash device to an upstream host.
# SPI Device is defined as output only and SPI Host is defined as input.
# No set_output_delay constraints for SPI Host (these are applied for the fast passthrough mode and for other SPI modes).
set_input_delay -min $spi_slow_pass_flsh_in_min ${SPI_HOST_DATA_PORTS} \
    -clock_fall -clock SPI_HOST_SLOW_PASS_CLK -add_delay
set_input_delay -max $spi_slow_pass_flsh_in_max ${SPI_HOST_DATA_PORTS} \
    -clock_fall -clock SPI_HOST_SLOW_PASS_CLK -add_delay
}
# CSB clock from top-level port (added to SPI_DEV_CSB_CLK)
create_clock -name SPI_DEV_SLOW_PASS_CSB_CLK -add \
    -period [expr 2 * ${SPI_DEV_SLOW_PASS_TCK}] \
    -waveform "${SPI_DEV_SLOW_PASS_TCK_HALF} [expr ${SPI_DEV_SLOW_PASS_TCK_HALF} + ${SPI_DEV_SLOW_PASS_TCK}]" \
    [get_ports SPI_DEV_CS_L]
if {$spec_constr} {
set_clock_latency -source -min ${SPI_DEV_IN_DEL_MIN} \
    -clock SPI_DEV_SLOW_PASS_CSB_CLK [get_ports SPI_DEV_CS_L]
set_clock_latency -source -max ${SPI_DEV_IN_DEL_MAX} \
    -clock SPI_DEV_SLOW_PASS_CSB_CLK [get_ports SPI_DEV_CS_L]
} else {
set_clock_latency -source -min $spi_dev_inp_csb_min \
    -clock SPI_DEV_SLOW_PASS_CSB_CLK [get_ports SPI_DEV_CS_L]
set_clock_latency -source -max $spi_dev_inp_csb_max \
    -clock SPI_DEV_SLOW_PASS_CSB_CLK [get_ports SPI_DEV_CS_L]
}
set_propagated_clock [get_clock SPI_DEV_SLOW_PASS_CSB_CLK]

# CSB-clocked status bits to various negedge-triggered flops, especially in the
# serializer.
# Advance the hold edge by one cycle, since CSB changes nominally on the same
# edge as SPI_DEV_SLOW_PASS_OUT_CLK, but SPI_DEV_SLOW_PASS_OUT_CLK isn't
# actually toggling.
#set_ideal_network [get_pins ${SPI_DEVICE_INSTANCE}/u_csb_rst_scan_mux/clk_o]
set_multicycle_path -hold -end -from [get_clocks SPI_DEV_SLOW_PASS_CSB_CLK] \
    -to [get_clocks SPI_DEV_SLOW_PASS_OUT_CLK] 1
# Because this section does full-cycle sampling, the same moving of the capture
# edge is needed for SPI_DEV_CSB_CLK -> SPI_DEV_D* hold analysis. The default
# falling edge of SPI_DEV_CLK would not be active.
set_multicycle_path -hold -end -from [get_clocks SPI_DEV_SLOW_PASS_CSB_CLK] \
    -to [get_clocks SPI_DEV_SLOW_PASS_CLK] -through [get_ports ${SPI_DEV_DATA_PORTS}] 1
# Relax the hold time constraint for the passthrough clock gate. Really this is
# to accommodate the gate for the inverted clock, which isn't active for the
# modes used for these constraints. However, it would be an okay outcome if the
# filter result reached the gate before even the 7th clock edge got out.
set_multicycle_path -hold -end 1 -from [get_clocks SPI_DEV_SLOW_PASS_CLK] \
   -to [get_pins -leaf -filter "@pin_direction == in" -of_objects \
       [get_nets ${SPI_DEVICE_INSTANCE}/u_passthrough/sck_gate_en]]

##
# Remove hold analysis from the following paths to ports. Even though the pins
# can change before the prior data was latched upstream, their effect is held
# back by other logic on SPI_DEV_SLOW_PASS_OUT_CLK.
# Note: The final output logic equation must not permit glitches in the presence
# of changes on the listed pins. Otherwise, any hold time failures could be
# real.
##

# This path is from locality logic that is on the *_IN_CLK domain and selects
# between fixed values or the return-by-hw register value. The flopped bits
# settle in the middle of the command/address phase, many cycles before the
# data phase.
set_false_path -hold -from [get_clocks SPI_DEV_SLOW_PASS_IN_CLK] \
    -to [get_ports ${SPI_DEV_DATA_PORTS}] \
    -through [get_pins -leaf -filter "@pin_direction == out" -of_objects \
               [get_nets -segments -of_objects \
                 [get_pins ${SPI_DEVICE_INSTANCE}/u_spi_tpm/miso_o]]]

# TODO Those don't exist in the design
# Remove scan paths for timing analysis
# set_clock_sense -stop_propagation -clock SPI_DEV_SLOW_PASS_CLK [get_pins -leaf -filter "@pin_direction == in" -of_objects [get_nets -segments -of_objects [get_pins u_ast/u_scan_clk/in_i*]]]
# set_false_path -from [get_clocks SPI_DEV_SLOW_PASS_CSB_CLK] \
#     -through [get_pins -leaf -filter "@pin_direction == in" -of_objects \
#         [get_nets -segments -of_objects \
#             [get_pins u_ast/u_scan_rst_n/in_i*]]]

##########################################
# SPI DEV FAST clock Passthru Operation  #
##########################################
# Passthrough target freq for fast commands is 33MHz. Using 40MHz to over-constrain
# For details on SPI passthrough timing, please see
# https://docs.google.com/presentation/d/1GEPxKaOsr9ZcJwI_MBEL74P7jQvBFzOdzSbgru_yVLQ/edit?usp=sharing
# See the SPI TPM section for half-cycle sampling with non-passthrough modes.
#
# The constraints below take the following approach:
# Define incoming passthrough clock on the SPI_DEV_CLK pin and relate all the inputs to it.
# Define also output delays since all pins are bidirectional.
# Define outgoing passthrough clock on the SPI_HOST_CLK pin but make sure it is a generated version
# of the incoming passthrough clock, relate the host side pins to this clock in both input/output
# directions.

set SPI_DEV_FAST_PASS_TCK_HALF [expr ${SPI_DEV_FAST_PASS_TCK} / 2]
create_clock -name SPI_DEV_FAST_PASS_CLK -period ${SPI_DEV_FAST_PASS_TCK} \
    [get_ports ${SPI_DEV_CLK_PIN}] -add
set_clock_uncertainty ${SETUP_CLOCK_UNCERTAINTY} [get_clocks SPI_DEV_FAST_PASS_CLK]

# clocks used by spi device internally
create_generated_clock -name SPI_DEV_FAST_PASS_IN_CLK \
    -source [get_ports ${SPI_DEV_CLK_PIN}] -divide_by 1 \
    -master_clock SPI_DEV_FAST_PASS_CLK -add \
    [get_pins ${SPI_DEVICE_INSTANCE}/u_clk_spi_in_buf/${BUF_CLK_PIN}]
create_generated_clock -name SPI_DEV_FAST_PASS_OUT_CLK \
    -source [get_ports ${SPI_DEV_CLK_PIN}] -divide_by 1 -invert \
    -master_clock SPI_DEV_FAST_PASS_CLK -add \
    [get_pins ${SPI_DEVICE_INSTANCE}/u_clk_spi_out_buf/${BUF_CLK_PIN}]


# clocks accounting for propagation delay to the other side
create_generated_clock -name SPI_HOST_FAST_PASS_CLK \
    -source [get_ports ${SPI_DEV_CLK_PIN}] -divide_by 1 \
    -master_clock SPI_DEV_FAST_PASS_CLK -add \
    [get_ports SPI_HOST_CLK]

# The propagated properties are needed to ensure the passthrough clocks assume all passthrough delay.
# This is done specifically for the passthrough interface to get realistic timing even during
# pre-layout.
set_propagated_clock [get_clock SPI_DEV_FAST_PASS_CLK]
set_propagated_clock [get_clock SPI_HOST_FAST_PASS_CLK]

# bidir ports facing host, with full-cycle sampling at the upstream host
if {$spec_constr} {
set_input_delay -min ${SPI_DEV_IN_DEL_MIN} ${SPI_DEV_DATA_PORTS} \
    -clock_fall -clock SPI_DEV_FAST_PASS_CLK -add_delay
set_input_delay -max ${SPI_DEV_IN_DEL_MAX} ${SPI_DEV_DATA_PORTS} \
    -clock_fall -clock SPI_DEV_FAST_PASS_CLK -add_delay
set_output_delay -min ${SPI_DEV_OUT_DEL_MIN_FC} ${SPI_DEV_DATA_PORTS} \
    -clock_fall -clock SPI_DEV_FAST_PASS_CLK -add_delay
set_output_delay -max ${SPI_DEV_OUT_DEL_MAX} ${SPI_DEV_DATA_PORTS} \
    -clock_fall -clock SPI_DEV_FAST_PASS_CLK -add_delay
} else {
set_input_delay -min $spi_fast_pass_soc_in_min ${SPI_DEV_DATA_PORTS} \
    -clock_fall -clock SPI_DEV_FAST_PASS_CLK -add_delay
set_input_delay -max $spi_fast_pass_soc_in_max ${SPI_DEV_DATA_PORTS} \
    -clock_fall -clock SPI_DEV_FAST_PASS_CLK -add_delay
set_output_delay -min $spi_fast_pass_dev_out_val_min ${SPI_DEV_DATA_PORTS} \
    -clock_fall -clock SPI_DEV_FAST_PASS_CLK -add_delay
set_output_delay -max $spi_fast_pass_dev_out_val_max ${SPI_DEV_DATA_PORTS} \
    -clock_fall -clock SPI_DEV_FAST_PASS_CLK -add_delay
}
set_multicycle_path -setup 2 -from [get_clocks SPI_DEV_FAST_PASS_IN_CLK] \
    -to [get_clocks SPI_DEV_FAST_PASS_CLK] -through [get_ports ${SPI_DEV_DATA_PORTS}]
#leonids updated based on interaction with Alex
set_multicycle_path -hold -end 1 -from [get_clocks SPI_DEV_FAST_PASS_IN_CLK] \
    -to [get_clocks SPI_DEV_FAST_PASS_CLK] -through [get_ports ${SPI_DEV_DATA_PORTS}]

# bidir ports facing storage device
if {$spec_constr} {
set_input_delay -min ${SPI_HOST_IN_DEL_MIN} ${SPI_HOST_DATA_PORTS} \
    -clock_fall -clock SPI_HOST_FAST_PASS_CLK -add_delay
set_input_delay -max ${SPI_HOST_IN_DEL_MAX} ${SPI_HOST_DATA_PORTS} \
    -clock_fall -clock SPI_HOST_FAST_PASS_CLK -add_delay
set_output_delay -min ${SPI_HOST_OUT_DEL_MIN} \
    [get_ports "SPI_HOST_CS_L ${SPI_HOST_DATA_PORTS}"] \
    -clock SPI_HOST_FAST_PASS_CLK -add_delay
set_output_delay -max ${SPI_HOST_OUT_DEL_MAX} \
    [get_ports "SPI_HOST_CS_L ${SPI_HOST_DATA_PORTS}"] \
    -clock SPI_HOST_FAST_PASS_CLK -add_delay
} else {
set_input_delay -min $spi_fast_pass_host_inp_min ${SPI_HOST_DATA_PORTS} \
    -clock_fall -clock SPI_HOST_FAST_PASS_CLK -add_delay
set_input_delay -max $spi_fast_pass_host_inp_max ${SPI_HOST_DATA_PORTS} \
    -clock_fall -clock SPI_HOST_FAST_PASS_CLK -add_delay
set_output_delay -min $spi_fast_pass_flsh_out_min \
    [get_ports "SPI_HOST_CS_L ${SPI_HOST_DATA_PORTS}"] \
    -clock SPI_HOST_FAST_PASS_CLK -add_delay
set_output_delay -max $spi_fast_pass_flsh_out_max \
    [get_ports "SPI_HOST_CS_L ${SPI_HOST_DATA_PORTS}"] \
    -clock SPI_HOST_FAST_PASS_CLK -add_delay
}
# Fast commands must use the fast read pipeline. Disable timing for the
# combinatorial passthrough path.
set_false_path -from [get_clocks SPI_HOST_FAST_PASS_CLK] \
    -through [get_ports ${SPI_DEV_DATA_PORTS}] \
    -to [get_clocks SPI_DEV_FAST_PASS_CLK]

#leonids 03/06/2024 Updated based on interaction with Alex
# full-cycle sampling flops
set_false_path -from [get_clocks SPI_HOST_FAST_PASS_CLK] \
    -to [get_clocks SPI_DEV_FAST_PASS_IN_CLK]

# CSB clock from top-level port (added to SPI_DEV_CSB_CLK)
create_clock -name SPI_DEV_FAST_PASS_CSB_CLK -add \
    -period [expr 2 * ${SPI_DEV_FAST_PASS_TCK}] \
    -waveform "${SPI_DEV_FAST_PASS_TCK_HALF} [expr ${SPI_DEV_FAST_PASS_TCK_HALF} + ${SPI_DEV_FAST_PASS_TCK}]" \
    [get_ports SPI_DEV_CS_L]
if {$spec_constr} {
set_clock_latency -source -min ${SPI_DEV_IN_DEL_MIN} \
    -clock SPI_DEV_FAST_PASS_CSB_CLK [get_ports SPI_DEV_CS_L]
set_clock_latency -source -max ${SPI_DEV_IN_DEL_MAX} \
    -clock SPI_DEV_FAST_PASS_CSB_CLK [get_ports SPI_DEV_CS_L]
} else {
set_clock_latency -source -min $spi_dev_inp_csb_min \
    -clock SPI_DEV_FAST_PASS_CSB_CLK [get_ports SPI_DEV_CS_L]
set_clock_latency -source -max $spi_dev_inp_csb_max \
    -clock SPI_DEV_FAST_PASS_CSB_CLK [get_ports SPI_DEV_CS_L]
}
set_propagated_clock [get_clock SPI_DEV_FAST_PASS_CSB_CLK]

# CSB-clocked status bits to various negedge-triggered flops, especially in the
# serializer.
# Advance the hold edge by one cycle, since CSB changes nominally on the same
# edge as SPI_DEV_FAST_PASS_OUT_CLK, but SPI_DEV_FAST_PASS_OUT_CLK isn't
# actually toggling.
#set_ideal_network [get_pins ${SPI_DEVICE_INSTANCE}/u_csb_rst_scan_mux/clk_o]
set_multicycle_path -hold -end -from [get_clocks SPI_DEV_FAST_PASS_CSB_CLK] \
    -to [get_clocks SPI_DEV_FAST_PASS_OUT_CLK] 1
# Because this section does full-cycle sampling, the same moving of the capture
# edge is needed for SPI_DEV_CSB_CLK -> SPI_DEV_D* hold analysis. The default
# falling edge of SPI_DEV_CLK would not be active.
set_multicycle_path -hold -end -from [get_clocks SPI_DEV_FAST_PASS_CSB_CLK] \
    -to [get_clocks SPI_DEV_FAST_PASS_CLK] -through [get_ports ${SPI_DEV_DATA_PORTS}] 1
# Relax the hold time constraint for the passthrough clock gate. Really this is
# to accommodate the gate for the inverted clock, which isn't active for the
# modes used for these constraints. However, it would be an okay outcome if the
# filter result reached the gate before even the 7th clock edge got out.
set_multicycle_path -hold -end 1 -from [get_clocks SPI_DEV_FAST_PASS_CLK] \
  -to [get_pins -leaf -filter "@pin_direction == in" -of_objects \
      [get_nets ${SPI_DEVICE_INSTANCE}/u_passthrough/sck_gate_en]]

##
# Remove hold analysis from the following paths to ports. Even though the pins
# can change before the prior data was latched upstream, their effect is held
# back by other logic on SPI_DEV_FAST_PASS_OUT_CLK.
# Note: The final output logic equation must not permit glitches in the presence
# of changes on the listed pins. Otherwise, any hold time failures could be
# real.
##

# This path is from locality logic that is on the *_IN_CLK domain and selects
# between fixed values or the return-by-hw register value. The flopped bits
# settle in the middle of the command/address phase, many cycles before the
# data phase.
set_false_path -hold -from [get_clocks SPI_DEV_FAST_PASS_IN_CLK] \
    -to [get_ports ${SPI_DEV_DATA_PORTS}] \
    -through [get_pins -leaf -filter "@pin_direction == out" -of_objects \
               [get_nets -segments -of_objects \
                 [get_pins ${SPI_DEVICE_INSTANCE}/u_spi_tpm/miso_o]]]

# TODO Those don't exist in the design
# Remove scan paths for timing analysis
# set_clock_sense -stop_propagation -clock SPI_DEV_FAST_PASS_CLK [get_pins -leaf -filter "@pin_direction == in" -of_objects [get_nets -segments -of_objects [get_pins u_ast/u_scan_clk/in_i*]]]
# set_false_path -from [get_clocks SPI_DEV_FAST_PASS_CSB_CLK] \
#     -through [get_pins -leaf -filter "@pin_direction == in" -of_objects \
#         [get_nets -segments -of_objects \
#             [get_pins u_ast/u_scan_rst_n/in_i*]]]

# Alex Williams SPI_TPM constraints
set_false_path -from [get_clocks SPI_TPM_CLK] -through [get_pins -leaf -filter "@pin_direction == out" -of_objects [get_nets -segments -of_objects  [get_pins ${SPI_DEVICE_INSTANCE}/u_s2p/data_valid_o]]]
set_false_path -from [get_clocks SPI_TPM_CLK] -through [get_pins -leaf -filter "@pin_direction == out" -of_objects [get_nets -segments -of_objects [get_pins ${SPI_DEVICE_INSTANCE}/u_s2p/data_o*]]]
set_false_path -from [get_clocks SPI_TPM_CLK] -to [get_pins -leaf -filter "@pin_direction == in" -of_objects [get_cells -filter "@is_sequential" ${SPI_DEVICE_INSTANCE}/u_passthrough/*]]

#leonids updated based on interaction with Alex
set_multicycle_path -setup 2 -from [get_ports ${TPM_CSB_PORT}]     -to [get_clocks SPI_TPM_CLK]
set_multicycle_path -hold -end 1 -from [get_ports ${TPM_CSB_PORT}] -to [get_clocks SPI_TPM_CLK]

# Some tools reject '-through' on unmapped combinational or hierarchical
# instances, which is all that [get_cells <hinst>/*] returns before mapping.
# Go through the block boundary pins, which selects the same paths.
set SYSRST_CTRL_PINS [get_pins ${SYSRST_CTRL_INSTANCE}/*]
set_false_path -from [get_clocks SPI_DEV_CLK]           -through ${SYSRST_CTRL_PINS}
set_false_path -from [get_clocks SPI_DEV_HC_CLK]        -through ${SYSRST_CTRL_PINS}
set_false_path -from [get_clocks SPI_HOST_CLK]          -through ${SYSRST_CTRL_PINS}
set_false_path -from [get_clocks SPI_DEV_FAST_PASS_CLK] -through ${SYSRST_CTRL_PINS} ; #leonids updated based on interaction with Alex

set_false_path -from SPI_HOST_D* -to SPI_HOST_D*
set_false_path -from SPI_DEV_D* -to SPI_DEV_D*
set_false_path -from SPI_DEV_CS_L -to SPI_DEV_D*
# The SPI ports are in IO_BANKS for their gpio0 function. The combinational SPI passthrough
# between them is timed by the passthrough clocks, not by IO_DIV4_CLK.
set_false_path -from [get_clocks IO_DIV4_CLK] -to [get_clocks IO_DIV4_CLK] \
    -through [get_pins ${PD_MAIN}/u_spi_host0/passthrough_*]

##########################################
# SPI HOST 1                             #
##########################################

# 1. Rework the blanket constraints for the muxed I/Os to only apply to the IO_DIV4_CLK IPs. SPI_HOST1 is on IO_CLK, and its constraints are special:
# aggregate all IO banks
set IO_BANKS [get_ports IOA*]
append_to_collection IO_BANKS [get_ports IOB*]
append_to_collection IO_BANKS [get_ports IOC*]
append_to_collection IO_BANKS [get_ports IOR*]
append_to_collection IO_BANKS [get_ports SPI_HOST_*]
append_to_collection IO_BANKS [get_ports SPI_DEV_*]

# constrain muxed IOs running on IO_DIV4_CLK. SPI_HOST1 runs on IO_CLK and has
# special constraints that are defined later.
set IO_IN_DEL_FRACTION 0.4
set IO_OUT_DEL_FRACTION 0.4

# IO_DIV4_CLK IPs are all either asynchronous or have a loose skew requirement.
# Constrain the max delay from reg to port and port to reg, and ignore hold time.
set IO_DIV4_IN_DEL    [expr ${IO_IN_DEL_FRACTION} * ${IO_TCK_PERIOD} * 4.0]
set IO_DIV4_OUT_DEL   [expr ${IO_OUT_DEL_FRACTION} * ${IO_TCK_PERIOD} * 4.0]

set IO_BANKS_DATA [remove_from_collection ${IO_BANKS} \
    [get_ports "${AST_EXT_CLK_PIN} ${JTAG_CLK_PIN}"]]
set_input_delay ${IO_DIV4_IN_DEL}   ${IO_BANKS_DATA} -clock IO_DIV4_CLK -add_delay
set_output_delay ${IO_DIV4_OUT_DEL} ${IO_BANKS} -clock IO_DIV4_CLK -add_delay

# 2. Create the generated clocks for SPI_HOST1, input and output delays, and multi-cycle paths just like SPI_HOST0. Place these after the SPI_HOST0 constraints.

###########################################
# SPI_HOST_1 timing (full-cycle sampling) #
###########################################
# Preferred sites for SPI HOST 1
set SPI_HOST1_CLK_PORT IOB3
set SPI_HOST1_DATA_PORTS "IOB0 IOB1 IOB2 IOB4 IOB6"

# prim_flop_en's own boundary pins. Do not reach into the instance below it:
# That level only exists in the generic prim library, the vendor mappings
# (e.g. prim_asap7) instantiate a library flop directly instead.
set SPI_HOST1_SRC_CLK [get_pins ${SPI_HOST1_INSTANCE}/u_spi_core/u_fsm/u_sck_flop/clk_i]
set SPI_HOST1_DIV_CLK [get_pins ${SPI_HOST1_INSTANCE}/u_spi_core/u_fsm/u_sck_flop/q_o[0]]

# First model the clock divider that generates a new frequency internally.
create_generated_clock -name SPI_HOST1_INTERNAL_CLK -divide_by 2 -add \
  -source ${SPI_HOST1_SRC_CLK} \
  -master_clock [get_clocks IO_CLK] \
  ${SPI_HOST1_DIV_CLK}

# Then create a derived clock at the top-level port for input and output delays.
create_generated_clock -name SPI_HOST1_CLK -divide_by 1 -add \
  -source ${SPI_HOST1_DIV_CLK} \
  -master_clock [get_clocks SPI_HOST1_INTERNAL_CLK] \
  [get_ports ${SPI_HOST1_CLK_PORT}]

if {$spec_constr} {
set_input_delay  -clock SPI_HOST1_CLK -clock_fall -min ${SPI_HOST_IN_DEL_MIN} \
    [get_ports ${SPI_HOST1_DATA_PORTS}] -add_delay
set_input_delay  -clock SPI_HOST1_CLK -clock_fall -max ${SPI_HOST_IN_DEL_MAX} \
    [get_ports ${SPI_HOST1_DATA_PORTS}] -add_delay
set_output_delay -clock SPI_HOST1_CLK -min ${SPI_HOST_OUT_DEL_MIN} \
    [get_ports ${SPI_HOST1_DATA_PORTS}] -add_delay
set_output_delay -clock SPI_HOST1_CLK -max ${SPI_HOST_OUT_DEL_MAX} \
    [get_ports ${SPI_HOST1_DATA_PORTS}] -add_delay
} else {
set_input_delay -min $spi_host1_inp_min  [get_ports ${SPI_HOST1_DATA_PORTS}] \
    -clock_fall -clock SPI_HOST1_CLK -add_delay
set_input_delay -max $spi_host1_inp_max  [get_ports ${SPI_HOST1_DATA_PORTS}] \
    -clock_fall -clock SPI_HOST1_CLK -add_delay
set_output_delay -min $spi_host1_out_val_min \
    [get_ports ${SPI_HOST1_DATA_PORTS}] \
    -clock SPI_HOST1_CLK -add_delay
set_output_delay -max $spi_host1_out_val_max \
    [get_ports ${SPI_HOST1_DATA_PORTS}] \
    -clock SPI_HOST1_CLK -add_delay
}
# Multi-cycle path to adjust the hold edge, since launch and capture edges are
# opposite in the SPI_HOST1_CLK domain.
set_multicycle_path -setup -start 1 \
    -from [get_clocks IO_CLK] \
    -to [get_clocks SPI_HOST1_CLK]
set_multicycle_path -hold -start 1 \
    -from [get_clocks IO_CLK] \
    -to [get_clocks SPI_HOST1_CLK]

# set multicycle path for data going from SPI_HOST1_CLK to logic
# the SPI host logic will read these paths at "full cycle"
set_multicycle_path -setup -end 2 \
    -from [get_clocks SPI_HOST1_CLK] \
    -to [get_clocks IO_CLK]
set_multicycle_path -hold -end 1 \
    -from [get_clocks SPI_HOST1_CLK] \
    -to [get_clocks IO_CLK]

# 3. Adjust the asynchronous clock groups so SPI_HOST1_CLK is grouped with IO_CLK.
# -    -group [get_clocks {IO_CLK SPI_HOST_CLK}       ] \
# +    -group [get_clocks {IO_CLK SPI_HOST_CLK SPI_HOST1_CLK SPI_HOST1_INTERNAL_CLK}] \
# --> Moved to earlgrey_asic_cdc.sdc

# The hold false paths through the falling output enable of the SPI and SPI_HOST1 pads are in
# earlgrey_asic_io.sdc, on the oe_i pins of the pad wrappers.

# For SPI_HOST1, I/O timing is only closed on pads IOB0, IOB1, IOB2, IOB3, IOB4, and IOB6 (see below for details).
# Some tools reject '-through' on unmapped combinational or hierarchical
# instances. Use the block boundary pins, which selects the same paths and
# avoids a full-chip get_cells -hierarchical sweep per port.
set SPI_HOST1_PINS [get_pins ${SPI_HOST1_INSTANCE}/*]

# Ports SPI_HOST1 is never timed to.
set SPI_HOST1_UNTIMED_PORTS {
    IOA0 IOA1 IOA2 IOA3 IOA4 IOA5 IOA6 IOA7
    IOA8 IOB10 IOB11 IOB12 IOB5 IOB7 IOB8 IOB9
    IOC0 IOC1 IOC10 IOC11 IOC12 IOC2 IOC3 IOC4
    IOC5 IOC6 IOC7 IOC8 IOC9 IOR0 IOR10 IOR11
    IOR12 IOR13 IOR2 IOR3 IOR4 IOR5 IOR6 IOR7
}
set_false_path -from [get_clocks IO_CLK] -through ${SPI_HOST1_PINS} \
    -to [get_ports ${SPI_HOST1_UNTIMED_PORTS}]

# Loopback through the pads SPI_HOST1 does drive.
set SPI_HOST1_LOOPBACK_PORTS {IOB0 IOB1 IOB2 IOB4 IOB6 IOR1}
set_false_path -from [get_clocks IO_CLK] -through ${SPI_HOST1_PINS} \
    -through [get_ports ${SPI_HOST1_LOOPBACK_PORTS}] -to [get_clocks IO_CLK]
set_false_path -from [get_clocks SPI_HOST1_INTERNAL_CLK] -through ${SPI_HOST1_PINS} \
    -through [get_ports IOR1] -to [get_clocks IO_CLK]


# SPI_HOST1 sits on muxed pads, which sysrst_ctrl reaches in both directions.
# Its I/O delays have no meaning through sysrst_ctrl.
set_false_path -from [get_clocks {SPI_HOST1_CLK SPI_HOST1_INTERNAL_CLK}] -through ${SYSRST_CTRL_PINS}
set_false_path -to   [get_clocks {SPI_HOST1_CLK SPI_HOST1_INTERNAL_CLK}] -through ${SYSRST_CTRL_PINS}

# The SCK output select is not pinned, so SPI_HOST1's clock reaches every muxed pad.
# Each bidir pad loops its output back to its input, and those timing paths cannot be
# easily disabled for the generic prim_pad_wrapper.
set_sense -stop_propagation -clocks [get_clocks {SPI_HOST1_CLK SPI_HOST1_INTERNAL_CLK}] \
    [get_pins ${PINMUX_INSTANCE}/mio_in_i*]


## begin: SPI Host 1 constraints for PrimeTime

########################################
# SPI Host 1 constraints for PrimeTime #
########################################
# Note that these set_case_analysis and set_false_path constraints have not been used for synthesis but as PrimeTime waivers only.
if { $synopsys_program_name eq "pt_shell"  } {
    # Pin the SPI_HOST1 pads like the SPI pads (see "SPI pinmux" below): select the SPI_HOST1
    # function in both directions, take the functional branch of the sleep mux and turn off the pad
    # attributes that make the paths non-unate.
    # Entries are {peripheral_input peripheral_output mio_pad}, keep the list below as
    # {-                MioOutSpiHost1Csb0 MioPadIob0}
    # {MioInSpiHost1Sd0 MioOutSpiHost1Sd0  MioPadIob1}
    # {MioInSpiHost1Sd1 MioOutSpiHost1Sd1  MioPadIob2}
    # {-                MioOutSpiHost1Sck  MioPadIob3}
    # {MioInSpiHost1Sd2 MioOutSpiHost1Sd2  MioPadIob4}
    # {MioInSpiHost1Sd3 MioOutSpiHost1Sd3  MioPadIob6}
    set SPI_HOST1_PINMUX {
        { -  93 21}
        { 4   4 22}
        { 5   5 23}
        { -  92 24}
        { 6   6 25}
        { 7   7 27}
    }
    sdc_pinmux_case_analysis ${PINMUX_INSTANCE} ${SPI_HOST1_PINMUX}
    sdc_summary spi_host1_pinmux

    set_false_path -from SPI_HOST1_INTERNAL_CLK -through [get_cells -hierarchical -filter "full_name =~ *u_spi_host1*"] -through ${SPI_HOST1_DATA_PORTS} -to IO_CLK
    set_false_path -from SPI_HOST1_INTERNAL_CLK -to [concat ${SPI_HOST1_UNTIMED_PORTS} IOR1]
}
## end: SPI Host 1 constraints for PrimeTime

#leonids 06Jul False path that prevent SPI report
set_false_path -from [get_clocks SPI*] -through [get_cells -hierarchical -filter "full_name =~ *u_ast_dft*"]

#leonids 06Jul24 updated based on interaction with Alex
# For the false clock-gating check, we could try something like this to remove the CSB "clock" from the analysis:
foreach clks {SPI_DEV_CSB_CLK SPI_DEV_*PASS_CSB_CLK} {
  set_sense -stop_propagation  \
      -clocks ${clks} \
      [get_pins -leaf \
          -filter "@pin_direction == in and full_name =~ ${SPI_DEVICE_INSTANCE}/u_passthrough/*" \
          -of_objects \
              [get_nets -segments -of_objects \
                  [get_pins ${SPI_DEVICE_INSTANCE}/u_passthrough/rst_ni] \
              ] \
      ]
}
#leonids updated constraints probided by Alex do not prevent repot - Temp use of the next set_disable_clock_gating_check
# TODO: What does `gpo` here refer to?
# set_disable_clock_gating_check [get_cells -of_objects [gpo ${SPI_DEVICE_INSTANCE}/u_passthrough/passthrough_o_csb]]

# SPI slew rate, drive strength and Schmitt trigger: set in earlgrey_asic_io.sdc (Pad attributes),
# on the attribute inputs of the pad wrappers.

####################
# SPI-specific CDC #
####################
# Only one mode can be active at a time.
set_clock_groups -physically_exclusive \
    -group {SPI_DEV_CLK SPI_DEV_IN_CLK SPI_DEV_OUT_CLK SPI_DEV_CSB_CLK} \
    -group {SPI_DEV_HC_CLK SPI_DEV_HC_IN_CLK SPI_DEV_HC_OUT_CLK SPI_DEV_HC_CSB_CLK} \
    -group {SPI_HOST_SLOW_PASS_CLK SPI_DEV_SLOW_PASS_CLK SPI_DEV_SLOW_PASS_IN_CLK SPI_DEV_SLOW_PASS_OUT_CLK SPI_DEV_SLOW_PASS_CSB_CLK} \
    -group {SPI_HOST_FAST_PASS_CLK SPI_DEV_FAST_PASS_CLK SPI_DEV_FAST_PASS_IN_CLK SPI_DEV_FAST_PASS_OUT_CLK SPI_DEV_FAST_PASS_CSB_CLK} \
    -group {SPI_TPM_CLK SPI_TPM_IN_CLK SPI_TPM_OUT_CLK}

#####################
# SPI pinmux        #
#####################
# The SPI pads are muxed pads (MIO 0-11). Pin the pads that carry SPI clocks like the I3C pads:
# select the SPI function, take the functional branch of the sleep mux and turn off the pad
# attributes that make the clock paths non-unate. This takes gpio0[4] on SPI_HOST_CLK out of
# the analysis, gpio0 on the other SPI pads stays timed through IO_BANKS.
# Entries are {peripheral_input peripheral_output mio_pad} (see earlgrey_asic_i3c.sdc), keep the
# list below as
# {MioInSpiDeviceSck -                 MioPadSpiDevClk }
# {MioInSpiDeviceCsb -                 MioPadSpiDevCsL }
# {-                 MioOutSpiHost0Sck MioPadSpiHostClk}
set SPI_PINMUX {
    {89   - 10}
    {90   - 11}
    { -  88  4}
}
sdc_pinmux_case_analysis ${PINMUX_INSTANCE} ${SPI_PINMUX}

# spi_device takes its clocks from these peripheral inputs. Without them in
# MIO_PERIPH_CLOCK_INPUTS, earlgrey_asic_exceptions.sdc stops every SPI_DEV_* clock in the pinmux.
foreach entry ${SPI_PINMUX} {
  if {[lindex ${entry} 0] ne "-"} {
    lappend MIO_PERIPH_CLOCK_INPUTS [lindex ${entry} 0]
  }
}

sdc_summary spi_pinmux
