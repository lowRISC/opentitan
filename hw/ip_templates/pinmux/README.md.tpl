# Pinmux Technical Specification
% if topname == "earlgrey":

This IP has been taped out in Earl Grey 1.0.0. The corresponding documentation can be found [here](https://opentitan.org/earlgrey_1.0.0/book/hw/ip/pinmux/index.html).
% endif


# Overview

This document specifies the functionality of the pin multiplexer (`pinmux`) peripheral.
This module conforms to the [OpenTitan guideline for peripheral device functionality](https://opentitan.org/book/doc/contributing/hw/comportability).
See that document for integration overview within the broader OpenTitan top level system.
The module provides a mechanism to reconfigure the peripheral-to-pin mapping at runtime, which greatly enhances the system flexibility.
In addition to that, the `pinmux` also allows the user to control pad attributes (such as pull-up, pull-down, open-drain, drive-strength, keeper and inversion), and it contains features that facilitate low-power modes of the system.
For example, the sleep behavior of each pad can be programmed individually, and the module contains additional pattern detectors that can listen on the wakeup capable IOs and wake up the system if a specific pattern has been detected.

${"##"} Features

- Configurable number of chip bidirectional IOs

- Configurable number of peripheral inputs and outputs

- Programmable mapping from peripheral outputs (and output enables) to top-level outputs (and output enables)

- Programmable mapping from top-level inputs to peripheral inputs

- Sparse muxing matrix, the top-level configuration defines which pads each peripheral IO can be muxed to

- Default muxing defined by the top-level configuration

- Programmable control of chip pad attributes like output drive-strength, pull-up, pull-down and virtual open-drain, with reset values defined by the top-level configuration

- Programmable pattern detectors to detect wakeup conditions during sleep mode on the wakeup capable IOs

- Programmable sleep mode behavior

- Split into a primary and a secondary partition, which can be placed in different power domains

- Support for life-cycle-based JTAG (TAP) isolation and muxing
% if enable_boundary_scan_bypass:

- Boundary scan bypass of the pad outputs
% endif
