# Reset Manager HWIP Technical Specification
<!-- BEGIN CMDGEN util/mdbook_regression_links.py --hjson hw/top_earlgrey/ip_autogen/rstmgr/data/rstmgr.hjson --top earlgrey -->
| Regression | Version | [Stages](https://opentitan.org/book/doc/project_governance/development_stages.html) | Results |
|-|-|-|-|
 [`rstmgr`](https://dashboard.reports.lowrisc.org/opentitan/earlgrey/dashboard.html) | 2.0.0 | D1, V1 | ![](https://dashboard.reports.lowrisc.org/opentitan/earlgrey/badge/rstmgr/test.svg) ![](https://dashboard.reports.lowrisc.org/opentitan/earlgrey/badge/rstmgr/passing.svg) ![](https://dashboard.reports.lowrisc.org/opentitan/earlgrey/badge/rstmgr/functional.svg) ![](https://dashboard.reports.lowrisc.org/opentitan/earlgrey/badge/rstmgr/code.svg) |

This IP has been taped out in Earl Grey 1.0.0. The corresponding documentation and regression results can be found [here](https://opentitan.org/earlgrey_1.0.0/book/hw/top_earlgrey/ip_autogen/rstmgr/index.html).

<!-- END CMDGEN -->

# Overview

This document describes the functionality of the reset controller and its interaction with the rest of the OpenTitan system.

## Features

- Stretch incoming POR.
- Cascaded system resets.
- Peripheral system reset requests.
- RISC-V non-debug-module reset support.
- Limited and selective software controlled module reset.
- Reset information register.
- Alert crash dump register.
- CPU crash dump register.
- Reset consistency checks.
- Split into a primary and a secondary partition, which a top can place in different power domains, so that the primary partition can be powered down during deep sleep:
  - The secondary partition:
    - Generates the `por` root of each power domain from its POR.
    - Generates the `life cycle` and `system` roots of each power domain at the power manager's requests.
    - Generates the Aon variants of the leaf resets.
    - Keeps the registers that a deep sleep does not reset: [`RESET_REQ`](doc/registers.md#reset_req), [`RESET_INFO`](doc/registers.md#reset_info), [`ERR_CODE`](doc/registers.md#err_code), and the crash dump controls.
    - Decides when the crash dumps are captured.
  - The primary partition:
    - Generates the Main variants of the leaf resets, including the software-controlled resets.
    - Contains the register file, the crash dump storage and the alert senders.
    - Outputs the reset asserted indications of both partitions.
  - The other CSRs and the crash dumps return to their reset values during deep sleep, see [Integration](#integration).

## Supported Parameter Sets

The reset manager is generated for each top from its configuration.
Only the configurations of the following tops are supported.
The supported tops have two power domains: Aon, which is always on, and Main, which powers down in a deep sleep.
The rest of the documentation refers to them by these names.

| Top                                                                 | Primary partition power domain | Secondary partition power domain | Primary partition resets | Bus and POR clock |
| ------------------------------------------------------------------- | ------------------------------ | -------------------------------- | ------------------------ | ----------------- |
| [Earl Grey](../../../top_earlgrey/ip_autogen/rstmgr/README.md)      | Main                           | Aon                              | Main                     | `io_div4`         |
| [Darjeeling](../../../top_darjeeling/ip_autogen/rstmgr/README.md)   | Aon                            | Aon                              | Main                     | `io`              |

The following template parameters define the configuration of the reset manager in top_earlgrey.
topgen sets them from the top's configuration, in the keys given.

| Template parameter   | Set from                                                      | top_earlgrey                                                                                             | Description                                                                                      |
| -------------------- | ------------------------------------------------------------- | -------------------------------------------------------------------------------------------------------- | ------------------------------------------------------------------------------------------------ |
| `clk_freqs`          | `clocks.srcs`, `clocks.derived_srcs`                          | `aon` 200 kHz, `io_div4` 24 MHz, `main` 100 MHz, `io` 96 MHz, `usb` 48 MHz                               | The clocks of the leaf resets.                                                                   |
| `aon_clock`          | `clocks.srcs`                                                 | `aon`                                                                                                    | The clock from the always-on source, on which the secondary partition generates the `por` roots. |
| `bus_clk`            | `clock_srcs.clk_i` of the reset manager                       | `io_div4`                                                                                                | The clock of the register interface.                                                             |
| `por_clk`            | `clock_srcs.clk_por_i` of the reset manager                   | `io_div4`                                                                                                | The clock of the `life cycle` and `system` roots, `RESET_INFO` and the crash dumps.              |
| `power_domains`      | `power.domains`                                               | `Aon`, `Main`                                                                                            | The power domains, one variant of a reset each.                                                  |
| `reqs`               | `reset_requests`, and the `reset_request_list` of the modules | `sysrst_ctrl.rst_req`, `aon_timer.aon_timer_rst_req`, `pwrmgr.MainPwr`, `alert_handler.Esc`, `rv_dm.Ndm` | The hardware reset requests, one `HW_REQ` bit each in `RESET_INFO`.                              |
| `output_rsts`        | `resets.nodes`                                                | 22 resets                                                                                                | The resets that the reset manager outputs.                                                       |
| `leaf_rsts`          | `resets.nodes`                                                | 21 resets                                                                                                | The resets that the reset manager generates as leaves.                                           |
| `sw_rsts`            | `resets.nodes` with `sw: true`                                | `spi_device`, `spi_host0`, `spi_host1`, `usb`, `usb_aon`, `i2c0`, `i2c1`, `i2c2`, `i3c0`, `i3c1`         | The software-controlled resets.                                                                  |
| `rst_ni`             | `reset_connections.rst_ni` of the reset manager               | `lc_io_div4`                                                                                             | The reset of the register interface.                                                             |
| `export_rsts`        | `exported_rsts`                                               | None                                                                                                     | The resets exported to top-level interfaces.                                                     |
| `with_alert_handler` | an `alert_handler` module                                     | `true`                                                                                                   | Whether the top has an alert handler, which uses the reset asserted indications.                 |

The following parameters are defined in `rstmgr_reg_pkg`.
They are defined as local in the reset manager's hjson, `data/rstmgr.hjson`, so they cannot be set at instantiation.
`NumHwResets`, `NumSwResets` and `NumTotalResets` are derived from the template parameters, and `RdWidth` and `IdxWidth` are fixed.

| Parameter        | top_earlgrey | Description                                                                                                      |
| ---------------- | ------------ | ---------------------------------------------------------------------------------------------------------------- |
| `NumHwResets`    | 5            | The number of hardware reset requests.                                                                           |
| `NumSwResets`    | 10           | The number of software-controlled resets, one control each in [`SW_RST_CTRL_N`](doc/registers.md#sw_rst_ctrl_n). |
| `NumTotalResets` | 8            | The number of reset reasons: POR, low power exit, software reset and the hardware requests.                      |
| `RdWidth`        | 32           | The read width of the crash dumps.                                                                               |
| `IdxWidth`       | 4            | The index width of the crash dumps.                                                                              |

Each top's block-level testbench is generated from the same template parameters as its reset manager, so it tests that top's configuration.
The design and verification stages are set in the template, so every top's reset manager shows the same stages.

## Integration

- Partitions:
  - A top places the primary partition in the power domain given by `domain` on the reset manager's entry in its modules.
  - It places the secondary partition in the power domain given by `domain_secondary`.
  - topgen connects the two partitions through `intraip_s2p` and `intraip_p2s`, see [Signals Between the Partitions](doc/interfaces.md#signals-between-the-partitions).
- Clocks:
  - Every clock except the one from the always-on source enters the primary partition only.
    The secondary partition gets the clocks it uses from the primary partition, in `intraip_p2s`.
  - The secondary partition receives the clock from the always-on source, and the primary partition the gated copy of it.
  - The bus clock and the POR clock must be the same clock, because some signals pass between them without synchronization.
- Clamp: where the primary partition is in Main, the clamp of Main must hold each field of `intraip_p2s` at a safe value while Main is powered down.
  So no software write and no false error reach the secondary partition.
- POR: `por_n` has one bit for each power domain, from the AST.
- Power manager:
  - Its reset requests, `pwr_i`, request the `life cycle` and `system` roots of each power domain and give the cause.
  - The reset manager returns the roots in `pwr_o`.
  - The reset manager sends the power manager the software reset request, `sw_rst_req`.
- Scan: the scan mode and the scan reset enter the secondary partition only, and pass through it to the primary partition, in `intraip_s2p`.
- Deep sleep:
  - The primary partition takes its resets from the Main variant of `por` and `life cycle`.
    So the CSRs that it keeps and the crash dumps return to their reset values during deep sleep.
  - The registers that the secondary partition keeps survive a deep sleep.
  - Software should read the crash dumps before entering deep sleep, and should reinitialise the CSRs it uses after returning from it, see the [programmer's guide](doc/programmers_guide.md#deep-sleep).
