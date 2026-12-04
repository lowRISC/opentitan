# RISC-V Debug System Wrapper Technical Specification
<!-- BEGIN CMDGEN util/mdbook_regression_links.py --hjson hw/ip/rv_dm/data/rv_dm.hjson --top earlgrey -->
| Regression | Version | [Stages](https://opentitan.org/book/doc/project_governance/development_stages.html) | Results |
|-|-|-|-|
 [`rv_dm_use_jtag_interface`](https://dashboard.reports.lowrisc.org/opentitan/earlgrey/dashboard.html) | 1.3.0 | D2, V1 | ![](https://dashboard.reports.lowrisc.org/opentitan/earlgrey/badge/rv_dm_use_jtag_interface/test.svg) ![](https://dashboard.reports.lowrisc.org/opentitan/earlgrey/badge/rv_dm_use_jtag_interface/passing.svg) ![](https://dashboard.reports.lowrisc.org/opentitan/earlgrey/badge/rv_dm_use_jtag_interface/functional.svg) ![](https://dashboard.reports.lowrisc.org/opentitan/earlgrey/badge/rv_dm_use_jtag_interface/code.svg) |

This IP has been taped out in Earl Grey 1.0.0. The corresponding documentation and regression results can be found [here](https://opentitan.org/earlgrey_1.0.0/book/hw/ip/rv_dm/index.html).

<!-- END CMDGEN -->

# Overview

This document specifies the RISC-V Debug System wrapper functionality.

## Features

The debug system follows the execution-based debug approach described in the [RISC-V Debug Specification 0.13.2](https://github.com/riscv/riscv-debug-spec/raw/4e0bb0fc2d843473db2356623792c6b7603b94d4/riscv-debug-release.pdf) and provides the following features.

- JTAG Test Access Port (TAP)
- Run-control debug features (in cooperation with the CPU core), including breakpoints, single-stepping through code, and reading core registers
- System Bus Access (SBA): Access to arbitrary bus-attached peripherals through JTAG
- Compatible with RISC-V Debug Specification 0.13-compliant debug software, including OpenOCD and GDB
- TileLink Uncached Light (TL-UL) bus interfaces
- Late debug enable mechanism in DEV life cycle state
- [CHERIoT mode](doc/theory_of_operation.md#cheriot-mode): debugging of a CHERIoT hart, selected at runtime

## Supported Parameter Sets

Only the parameter set of the Earl Grey instance is planned to be verified and signed off.

| Parameter              | Type                            | Earl Grey                        |
|:-----------------------|:--------------------------------|:---------------------------------|
| CheriotSupport         | bit                             | 1                                |
| UseDmiInterface        | bit                             | 0                                |
| SecVolatileRawUnlockEn | bit                             | 0                                |
| TlulHostUserRsvdBits   | logic [tlul_pkg::RsvdWidth-1:0] | 0                                |
| EnableRacl             | bit                             | 0 (default)                      |
| IdcodeValue            | logic [31:0]                    | `jtag_id_pkg::RV_DM_JTAG_IDCODE` |

The values come from the `param_list` of `rv_dm` in [top_earlgrey.gen.hjson](https://github.com/lowRISC/opentitan/blob/ef3ba8b54b37539ca9a26e068dacc51b061b83a6/hw/top_earlgrey/data/autogen/top_earlgrey.gen.hjson#L8615-L8669).
`CheriotSupport = 1` adds the CHERIoT debug ROM and the [CHERIoT mode](doc/theory_of_operation.md#cheriot-mode) that `cheriot_ena_i` selects at runtime.
CHERIoT mode needs the debug ROM with two scratch registers, which rv_dm always uses because it sets `DmBaseAddress` to a non-zero value.
`UseDmiInterface = 0` selects the JTAG TAP inside rv_dm and ties off the TL-UL `dbg` window.
The TL-UL DMI (`UseDmiInterface = 1`) and RACL (`EnableRacl = 1`) are not used in Earl Grey and are not part of this signoff.

## Description

This module provides a RISC-V Debug Specification-compliant debug system with TileLink Uncached Light bus interfaces.
The main functionality is provided by the [PULP RISC-V Debug System](https://github.com/pulp-platform/riscv-dbg), which is instantiated by this module.
All bus interfaces are converted into TL-UL.

See the [PULP RISC-V Debug System Documentation](https://github.com/lowRISC/opentitan/blob/master/hw/vendor/pulp_riscv_dbg/doc/debug-system.md) for a full list of features and further design documentation.
This document only describes the additional logic provided on top of the PULP RISC-V Debug System.

## Compatibility

The debug system is compliant with the [RISC-V Debug Specification 0.13.2](https://github.com/riscv/riscv-debug-spec/raw/4e0bb0fc2d843473db2356623792c6b7603b94d4/riscv-debug-release.pdf).
