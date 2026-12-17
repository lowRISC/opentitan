# Power Manager HWIP Technical Specification
<!-- BEGIN CMDGEN util/mdbook_regression_links.py --hjson hw/top_earlgrey/ip_autogen/pwrmgr/data/pwrmgr.hjson --top earlgrey -->
| Regression | Version | [Stages](https://opentitan.org/book/doc/project_governance/development_stages.html) | Results |
|-|-|-|-|
 [`pwrmgr`](https://dashboard.reports.lowrisc.org/opentitan/earlgrey/dashboard.html) | 1.1.0 | D3, V2S | ![](https://dashboard.reports.lowrisc.org/opentitan/earlgrey/badge/pwrmgr/test.svg) ![](https://dashboard.reports.lowrisc.org/opentitan/earlgrey/badge/pwrmgr/passing.svg) ![](https://dashboard.reports.lowrisc.org/opentitan/earlgrey/badge/pwrmgr/functional.svg) ![](https://dashboard.reports.lowrisc.org/opentitan/earlgrey/badge/pwrmgr/code.svg) |

This IP has been taped out in Earl Grey 1.0.0. The corresponding documentation and regression results can be found [here](https://opentitan.org/earlgrey_1.0.0/book/hw/top_earlgrey/ip_autogen/pwrmgr/index.html).

<!-- END CMDGEN -->

# Overview

This document specifies the functionality of the OpenTitan power manager.

## Features

- Cold boot, low power entry / exit and reset support.
- 2 different low power modes.
- Software initiated low power entry and hardware requested low power exit.
- Peripheral reset requests
- Low power abort and low power fall-through support.
- ROM integrity check at power-up.
- Local checks for escalator and power stability.
- Requests the clock manager to gate the copy of the Aon clock for Main while Main is powered down.

## Description

The power manager sequences power, clocks, and reset resources of the design through cold boot, low power entry/exit and reset scenarios.

Cold boot, also known as POR (power on reset) is the first reset state of the design.
The power manager sequences the design from a freshly reset state to an active state where software can be initialized.

- Low power entry is the process in which the device enters one of two low power modes (sleep or deep sleep).
- Low power exit is the process in which the device exits low power mode and returns to active state.
- Low power entry is always initiated by software, while low power exit is always initiated by a previously setup hardware event such as pins or internal timers.
- The power manager processes the software and hardware requests to perform the appropriate actions.

Reset scenarios refer to non-POR events that cause the device to reboot.
There are various stimuli that can cause such a reset, ranging from external user input to watchdog timeout.
The power manager processes the reset request and brings the device to an appropriate state.

## Supported Parameter Sets

The power manager is generated for each top from its configuration.
Only the configurations of the following tops are supported.
The supported tops have two power domains: Aon, which is always on, and Main, which powers down in a deep sleep.
The rest of the documentation refers to them by these names.

| Top                                                               | Wakeups | Peripheral reset requests | ROM inputs | Waits for an external reset | Source clocks       |
| ----------------------------------------------------------------- | ------- | ------------------------- | ---------- | --------------------------- | ------------------- |
| [Earl Grey](../../../top_earlgrey/ip_autogen/pwrmgr/README.md)    | 8       | 2                         | 1          | No                          | `main`, `io`, `usb` |
| [Darjeeling](../../../top_darjeeling/ip_autogen/pwrmgr/README.md) | 3       | 2                         | 3          | Yes                         | `main`, `io`        |

In top_earlgrey, in the order of their bits in [`WAKEUP_EN`](doc/registers.md#wakeup_en) and [`RESET_EN`](doc/registers.md#reset_en):

- The wakeups: `i3c0.rstdet_wkup_req`, `i3c1.rstdet_wkup_req`, `sysrst_ctrl.wkup_req`, `adc_ctrl.wkup_req`, `pinmux.pin_wkup_req`, `pinmux.usb_wkup_req`, `aon_timer.wkup_req`, `sensor_ctrl.wkup_req`.
- The peripheral reset requests: `sysrst_ctrl.rst_req`, `aon_timer.aon_timer_rst_req`.

Each top's block-level testbench is generated from the same template parameters as its power manager, so it tests that top's configuration.
The design and verification stages are set in the template, so every top's power manager shows the same stages.

## Integration

- Clocks and resets: see [Clocks and Resets](doc/interfaces.md#clocks-and-resets).
- The AST, through `pwr_ast_o` and `pwr_ast_i`:
  - The power of Main, the clamps and the source clocks.
  - `main_pok` and the clocks valid.
- The clock manager:
  - `pwr_clk_o` and `pwr_clk_i`: the root clock enables of Main and their status.
  - `main_pd_aon_clk_en`, to the secondary partition: the Aon clock gate.
- The reset manager:
  - `pwr_rst_o` and `pwr_rst_i`: the `life cycle` and `system` roots of each power domain, and the reset cause.
  - `sw_rst_req_i`: its software reset request.
- `otp_ctrl` and `lc_ctrl`: their initialization and idle status.
- The non-volatile memory controller, if any: `pwr_nvm_i`.
- The ROM inputs, `rom_ctrl_i`: one for each of `NumRomInputs`.
- The processor: `pwr_cpu_i.core_sleeping` and `fetch_en_o`; the debug module: `ndmreset_req_i`.
- Wakeups and reset requests, `wakeups_i` and `rstreqs_i`: captured on the slow clock.
  Each must last at least one slow clock cycle.
  A wakeup must stay asserted until software clears it.
- `low_power_o` and `strap_o`: to the modules that receive them.
