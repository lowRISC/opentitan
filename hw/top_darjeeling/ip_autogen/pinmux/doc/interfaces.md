# Hardware Interfaces

<!-- BEGIN CMDGEN util/regtool.py --interfaces ./hw/top_darjeeling/ip_autogen/pinmux/data/pinmux.hjson -->
Referring to the [Comportable guideline for peripheral device functionality](https://opentitan.org/book/doc/contributing/hw/comportability), the module **`pinmux`** has the following hardware interfaces defined
- Primary Clock: **`clk_i`**
- Other Clocks: **`clk_aon_i`**
- Bus Device Interfaces (TL-UL): **`tl`**
- Bus Host Interfaces (TL-UL): *none*
- Peripheral Pins for Chip IO: *none*
- Interrupts: *none*

## [Inter-Module Signals](https://opentitan.org/book/doc/contributing/hw/comportability/index.html#inter-signal-handling)

| Port Name        | Package::Struct                | Type    | Act   |   Width | Description                                                                           |
|:-----------------|:-------------------------------|:--------|:------|--------:|:--------------------------------------------------------------------------------------|
| sleep_en         | logic                          | uni     | rcv   |       1 | Level signal that is asserted when the power manager enters sleep.                    |
| pin_wkup_req     | logic                          | uni     | req   |       1 | Wakeup request from wakeup detectors, to the power manager, running on the AON clock. |
| periph_to_mio    | logic                          | uni     | rcv   |       5 | Peripheral outputs towards the muxing matrix (primary partition).                     |
| periph_to_mio_oe | logic                          | uni     | rcv   |       5 | Output enables of the muxed peripheral outputs (primary partition).                   |
| mio_to_periph    | logic                          | uni     | req   |       4 | Results of muxing towards peripheral inputs (primary partition).                      |
| periph_to_dio    | logic                          | uni     | rcv   |      73 | Dedicated peripheral outputs towards the pads (primary partition).                    |
| periph_to_dio_oe | logic                          | uni     | rcv   |      73 | Output enables of the dedicated peripheral outputs (primary partition).               |
| dio_to_periph    | logic                          | uni     | req   |      73 | Pad values towards the dedicated peripheral inputs (primary partition).               |
| periph_to_mio    | logic                          | uni     | rcv   |       5 | Peripheral outputs towards the muxing matrix (secondary partition).                   |
| periph_to_mio_oe | logic                          | uni     | rcv   |       5 | Output enables of the muxed peripheral outputs (secondary partition).                 |
| mio_to_periph    | logic                          | uni     | req   |       4 | Results of muxing towards peripheral inputs (secondary partition).                    |
| periph_to_dio    | logic                          | uni     | rcv   |      73 | Dedicated peripheral outputs towards the pads (secondary partition).                  |
| periph_to_dio_oe | logic                          | uni     | rcv   |      73 | Output enables of the dedicated peripheral outputs (secondary partition).             |
| dio_to_periph    | logic                          | uni     | req   |      73 | Pad values towards the dedicated peripheral inputs (secondary partition).             |
| mio_attr         | prim_pad_wrapper_pkg::pad_attr | uni     | req   |      12 | Pad attributes of the muxed pads.                                                     |
| mio_out          | logic                          | uni     | req   |      12 | Outputs to the muxed pads.                                                            |
| mio_oe           | logic                          | uni     | req   |      12 | Output enables of the muxed pads.                                                     |
| mio_in           | logic                          | uni     | rcv   |      12 | Inputs from the muxed pads.                                                           |
| dio_attr         | prim_pad_wrapper_pkg::pad_attr | uni     | req   |      73 | Pad attributes of the dedicated pads.                                                 |
| dio_out          | logic                          | uni     | req   |      73 | Outputs to the dedicated pads.                                                        |
| dio_oe           | logic                          | uni     | req   |      73 | Output enables of the dedicated pads.                                                 |
| dio_in           | logic                          | uni     | rcv   |      73 | Inputs from the dedicated pads.                                                       |
| p2s              | pinmux_pkg::p2s                | uni     | req   |       1 | Primary-to-secondary partition communication.                                         |
| p2s              | pinmux_pkg::p2s                | uni     | rcv   |       1 | Primary-to-secondary partition communication.                                         |
| s2p              | pinmux_pkg::s2p                | uni     | req   |       1 | Secondary-to-primary partition communication.                                         |
| s2p              | pinmux_pkg::s2p                | uni     | rcv   |       1 | Secondary-to-primary partition communication.                                         |
| tl               | tlul_pkg::tl                   | req_rsp | rsp   |       1 |                                                                                       |

## Security Alerts

| Alert Name   | Description                                                                       |
|:-------------|:----------------------------------------------------------------------------------|
| fatal_fault  | This fatal alert is triggered when a fatal TL-UL bus integrity fault is detected. |

## Security Countermeasures

| Countermeasure ID    | Description                      |
|:---------------------|:---------------------------------|
| PINMUX.BUS.INTEGRITY | End-to-end bus integrity scheme. |


<!-- END CMDGEN -->

## Parameters

The following table lists the main parameters used throughout the `pinmux` design.
Note that the `pinmux` is generated based on the system configuration, and hence these parameters are placed into a package.
The pinout and `pinmux` mappings are listed under [Pinout and Pinmux Mapping](programmers_guide.md#pinout-and-pinmux-mapping) for specific top-level configurations.

Parameter       | Description
----------------|---------------
`NMioPeriphOut` | Number of muxed peripheral outputs.
`NMioPeriphIn`  | Number of muxed peripheral inputs.
`NMioPads`      | Number of muxed bidirectional pads.
`NDioPads`      | Number of dedicated pads.
