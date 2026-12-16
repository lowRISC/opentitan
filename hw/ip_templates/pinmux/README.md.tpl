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

${"##"} Supported Parameter Sets

The pinmux IP-template is rendered based on the [top-level configuration](../../data/top_${topname}.hjson).
There are parameters to enable certain features and there are parameters defining the pinmux based on the configured muxing capabilities.
The resulting pinout and mappings for this top are also documented [here](./doc/targets.md).

The following table lists the parameters a top can define to enable certain functional features.
The supported configuration is the setting for which verification is ensured by the Earl Grey top.

Parameter                     | Supported configuration | Description
------------------------------|-------------------------|-------------
`num_wkup_detect`             |                       8 | Number of wakeup detectors.
`wkup_cnt_width`              |                       8 | Bit-width of wakeup counters.
`enable_usb_wakeup`           |                    true | Enable USB wakeup.
`enable_strap_sampling`       |                    true | Set to true to instantiate the HW strap sampling and TAP selection module.
`enable_rram_tap`             |                    true | Set to true to add an RRAM TAP to the TAP selection. The RRAM_JTAG_SEL register enables it on the TAP strap value 0, while lc_nvm_debug_en is On. Requires enable_strap_sampling.
`enable_boundary_scan_bypass` |                    true | Set to true to add a boundary scan bypass to the pad output, output enable and attribute signals.
`SecVolatileRawUnlockEn`      |                       0 | Disable (0) or enable (1) volatile RAW UNLOCK capability. If enabled, the strap_en_override_i input can be used to re-sample the straps at runtime. IMPORTANT NOTE: This should only be used in test chips. The parameter must be set to 0 in production tapeouts since this weakens the security posture of the RAW UNLOCK mechanism.

The following table lists the parameters which are inferred by topgen based on the [top-level configuration](../../data/top_${topname}.hjson).

Parameter                 | Description
--------------------------|---------------
`NMioPeriphOut`           | Number of muxed peripheral outputs.
`NMioPeriphIn`            | Number of muxed peripheral inputs.
`NMioPads`                | Number of muxed bidirectional pads.
`NDioPads`                | Number of dedicated pads.
`MioPeriphInselLegal`     | Defines the sparsity of the INSEL muxes.
`MioOutselLegal`          | Defines the sparsity of the OUTSEL muxes.
`MioPeriphInselPartition` | Defines in which partition the INSEL muxes reside.
`MioPeriphOutFromPrimary` | Defines in which partition the peripheral output is driven.
`MioPadMuxedInPrimary`    | Defines in which partition the OUTSEL muxes reside.
`DioPadSourceInPrimary`   | Defines in which partition the direct output source resides.
`MioPadAttrResval`        | Reset values of the pad attributes per MIO.
`DioPadAttrResval`        | Reset values of the pad attributes per DIO.
`MioWkupPadselLegal`      | Defines which MIOs are observable by the wakeup detectors.
`DioWkupPadselLegal`      | Defines which DIOs are observable by the wakeup detectors.
