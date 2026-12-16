# Theory of Operation

Clock management in OpenTitan is divided into groups.
Each group has specific attributes and controls whether software is allowed to influence individual clocks during the active power state.
For low power states, please see [power manager](../../pwrmgr/README.md).

## Capabilities and Configuration

The clock manager is generated for each top from its configuration.
This section describes what the clock manager can do and how it is configured, the same for every top.
The rest of this document describes the clock manager as configured in top_englishbreakfast.

| Capability                 | Description                                                                                                                         | Configured by                     |
| -------------------------- | ----------------------------------------------------------------------------------------------------------------------------------- | --------------------------------- |
| Clock sources              | The frequency of each clock source, and which one is always-on, that is, keeps running in every power state. There must be exactly one. | `clocks.srcs`                     |
| Divided clocks             | Clocks each made by dividing a source by an even number. With the external clock bypass, the divisor can be halved, doubling the divided clock's frequency, to keep it at its nominal frequency while the source runs at half speed. | `clocks.derived_srcs`             |
| Clock groups               | The number and names of the groups, the clocks of each, and how software can gate them.                                             | `clocks.groups`                   |
| Partitions                 | The power domain of the primary and of the secondary partition, set on the clock manager's entry in the top's modules.              | `domain`, `domain_secondary`      |
| Main clock divider         | A divider that software can use to halve the frequency of the main clock, set as a parameter of the clock manager. | `main_clk_div`                    |
| External clock bypass      | The external clock bypass, with the halving of the dividers and the calibration-ready input, set as a parameter of the clock manager. | `ext_clk_bypass`                  |

The supported tops have two power domains: Aon, which is always on, and Main, which powers down in a deep sleep, see the [power manager](../../pwrmgr/README.md).

The clock manager's output clocks are of four types:

| Type           | Gating                                                                                                           |
| -------------- | ---------------------------------------------------------------------------------------------------------------- |
| Ungated        | No root gate, enable or hint.                                                                                    |
| Root-gated     | Gated at the root, under the control of the power manager.                                                       |
| Software-gated | Gated at the root, then by an enable in [`CLK_ENABLES`](registers.md#clk_enables).                               |
| Hinted         | Gated at the root, then when software allows it in [`CLK_HINTS`](registers.md#clk_hints) and the unit is idle.   |

These rules, taken in order, decide each clock's type:

1. Every clock of the group named `powerup` is ungated.
2. Every clock from the always-on source is ungated, whatever its group.
3. Every other clock takes its type from its group's `sw_cg`: root-gated for `"no"`, software-gated for `"yes"` and hinted for `"hint"`.

For example, if a group with `sw_cg: "yes"` has one clock from the always-on source and one from another source, only the second gets an enable.

With `unique: "yes"`, each unit in the group gets its own clock, and so its own enable or hint.

Every source of a root-gated clock, including a divided clock, has a frequency and time-out measurement against the always-on source.

The external clock bypass is a single option.
It brings in the following, none of which can be configured separately:

- The bypass handshakes with the life cycle controller and the AST.
- The high speed select.
- The halving of the dividers, which the AST requests.
- The calibration-ready input from the AST.

Wait-for-interrupt clock gating, which would gate clocks while the processor sleeps, is an idea for an improvement and is not implemented.

## System Overview

The clocks are grouped by the function and security properties of the modules they clock.
The figure below shows the clock manager in top_englishbreakfast:

- Its two partitions and the power domain of each.
- The clock groups that each partition drives.
- The consumers of each group, with the clocks that each one takes.

![Clock manager system overview](clkmgr_system_overview_englishbreakfast.svg)

Each clock group is drawn as a frame around the consumers it clocks, since a group is a logical grouping rather than a block.
A group that clocks consumers in both power domains is drawn in each, with the clocks its consumers there take.
The squares beside each consumer show the clocks it takes.
Hatched clocks and squares are the ones software can gate, through an enable or a hint.

A group can take clocks from several sources, which may be asynchronous to each other.
A group names a set of clocks, and its `sw_cg` sets the type of those that are not from the always-on source.
Beyond the type, a group matters only for software control:

- A software-gated group has one enable for each of its sources, shared by everything in the group on that source.
- A group with `unique: "yes"` gives each unit its own enable or hint.

Root-gated clocks from the same source are the same clock in every group, under different names.

The table below lists the output clocks of top_englishbreakfast by type, with the source and frequency of each.
Each clock's name ends with the name of its group, or for a group with `unique: "yes"` with the name of its unit.
The sections after it describe each type, and the clock groups of that type.

| Clock                   | Type           | Source  | Frequency |
| ----------------------- | -------------- | ------- | --------- |
| `clk_io_div4_powerup`   | Ungated        | io_div4 | 24 MHz    |
| `clk_aon_powerup`       | Ungated        | aon     | 200 kHz   |
| `clk_aon_gated_powerup` | Ungated        | aon     | 200 kHz   |
| `clk_main_powerup`      | Ungated        | main    | 100 MHz   |
| `clk_io_powerup`        | Ungated        | io      | 96 MHz    |
| `clk_usb_powerup`       | Ungated        | usb     | 48 MHz    |
| `clk_aon_gated_secure`  | Ungated        | aon     | 200 kHz   |
| `clk_aon_gated_peri`    | Ungated        | aon     | 200 kHz   |
| `clk_aon_timers`        | Ungated        | aon     | 200 kHz   |
| `clk_main_infra`        | Root-gated     | main    | 100 MHz   |
| `clk_io_div4_infra`     | Root-gated     | io_div4 | 24 MHz    |
| `clk_io_infra`          | Root-gated     | io      | 96 MHz    |
| `clk_usb_infra`         | Root-gated     | usb     | 48 MHz    |
| `clk_io_div4_secure`    | Root-gated     | io_div4 | 24 MHz    |
| `clk_main_secure`       | Root-gated     | main    | 100 MHz   |
| `clk_io_div4_timers`    | Root-gated     | io_div4 | 24 MHz    |
| `clk_io_div4_peri`      | Software-gated | io_div4 | 24 MHz    |
| `clk_io_peri`           | Software-gated | io      | 96 MHz    |
| `clk_usb_peri`          | Software-gated | usb     | 48 MHz    |
| `clk_main_aes`          | Hinted         | main    | 100 MHz   |

The secondary partition passes a copy of the clock from the always-on source to the primary partition.
The secondary partition gates this copy with the power manager's enable, `main_pd_aon_clk_en`.
So the copy stops while the Main power domain is powered down.
The clocks taken from it are `clk_aon_gated_powerup`, `clk_aon_gated_secure` and `clk_aon_gated_peri`.
They have no root gate, enable or hint, so they are ungated, but they stop with the Main power domain.

## Ungated Clocks

Every clock from the always-on source is ungated, whatever its group.

### Power-up Clock Group

The group refers to modules responsible for power up, such as power, reset and clock managers.
Large portions of these modules operate to release clocks and resets for the rest of the design, thus cannot operate on gated versions of the clocks themselves.
Apart from the clocks from the always-on source, its clocks are the only ones taken directly from the source.
All other clocks are derived after root clock gating.
See [block diagram](#block-diagram) for more details.

## Root-gated Clocks

### Infrastructure Clock Group

This group refers to the collection of modules that support infrastructure functions.

If the clocks to these modules are turned off, there may not be a way to turn them back on and could thus result in system deadlock.
This includes but is not limited to:

* Turning off fabric / gasket clocks, and thus having no way to access the fabric and resume the clock.
* Turning off memory clocks such that there is no way to execute code that would resume the clocks.

For this group, there is no reason to allow software control over the clocks, as it could be used to create a system deadlock where after disabling infrastructure clocks there is no way to turn them back on.

### Security Clock Group

The security clock group is made up of security modules that either have background functions or perform critical security functions where disabling clocks could have unexpected side effects.

For this group, no software influence over the clock state is allowed during the active state.
The clocks are always running as long as the source is on.

This group is not functionally identical to the power-up group.
The power-up group is run on clocks directly from the clock source, while the security group is derived after root clock gating.

### Timer Clock Group

The timer clock group is composed of modules that track time for various purposes.
As influencing time can change the perspective of software and potentially reveal security vulnerabilities, the clock state for these modules cannot be directly or indirectly influenced by software.

Functionally, this group is identical to the security group.

## Software-gated Clocks

A peripheral can have a group of its own, so that its clock has an enable of its own.

### Peripheral Clock Group

The peripheral clock group is composed of I/O peripherals modules.
By their nature, I/O peripherals are both transactional and most of the time not security critical - so long as proper care is taken to sandbox peripherals from the system.

These modules can be directly controlled by software.
Each control gates one clock of the group, so the peripherals that share that clock share its control.

## Hinted Clocks

### Transactional Clock Group

This group refers to the collection of modules that are transactional by nature, in top_englishbreakfast: `aes`.
This means these modules perform specific tasks (for example encrypt, decrypt or hashing).
While performing these tasks, it is unsafe to manipulate or change the clocks.
Once these tasks are complete, the clocks can be safely shut-off.

To ensure such behavior on the clocks, The final clock enable is qualified with an `Idle` indication to signify that a transaction is ongoing and manipulation of the clock is not permitted.
The `Idle` signal must be sourced from the transactional modules and sent to the clock manager.

For this group software can only express its intent to shut-off, and does not have full control over the final state.
This intent is indicated with a register in the clock manager register file, see [`CLK_HINTS`](registers.md#clk_hints).

Even when the hint is set, the `Idle` does not directly manipulate the clock.
When an idle indication is received, the `clkmgr` counts for a period of 10 local clocks to ensure the idle was not a glitch.

For modules in this group, each module can be individually influenced, and thus each has its own dedicated clock gating logic.
The added benefit of allowing software control in this group is to save power, as some transactional modules can be both power and area hungry.

## Block Diagram

There is currently no block diagram or control diagram for top_englishbreakfast.
The system overview above shows the groups and their consumers.

### Reset Domains

Since the function of the clock manager is tied closely into the power-up behavior of the device, the reset domain selection must also be purposefully done.
To ensure that default clocks are available for the [power manager to release resets and initialize memories](../../pwrmgr/doc/theory_of_operation.md#fast-clock-domain-fsm), the root gates, and any clock dividers, inside the clock manager directly use `por` (power-on-reset) derived resets.
This ensures that the root clocks are freely running after power-up and its status can be communicated to the `pwrmgr` regardless of any other activity in the device.

The other reset connections of the clock manager are currently not described for top_englishbreakfast.

For a detailed breakdown between `por` and `life cycle` resets, please see the [reset manager](../../rstmgr/README.md).

The secondary partition has no state.
Its one synchronizer, the `prim_mubi4_sync` of the scan mode for its clock gate, has `AsyncOn(0)`, so it has no flops.
Its reset, from the always-on power domain, is used only by its assertions.

### Clock Gated Indications

The clock manager's `cg_en_o` holds a 4bit MuBi signal for each clock, which is True while the clock is gated.
The indications also cover the clocks from the always-on source that the secondary partition generates.
These clocks are never gated, so their indications are fixed at not gated.

## Design Details

### Root Clock Gating and Interface with Power Manager

All clocks except the ungated clocks run from gated source clocks.
The source clocks are gated off during low power states as controlled by the power manager.
When the power manager makes a clock enable request, the clock manager ensures all root clock gates are enabled before acknowledging.
Likewise, when the power manager makes a clock disable request, the clock manager ensures all root clock gates are disabled before acknowledging.

The power manager's requests reach the root gates through the secondary partition.
Its signal bundles `pwr_i` and `pwr_o` carry the requests in and the status of the root gates out, and `intraip_s2p` and `intraip_p2s` pass them to and from the primary partition, see [Signals Between the Partitions](interfaces.md#signals-between-the-partitions).
Before a deep sleep, the power manager turns all root clocks off and waits for their status, before the Main power domain loses power.
At wake up, the power manager turns the root clocks on again before it releases the life cycle resets.

Note, the power manager's request to turn off clocks supersedes all other local controls in the clock manager.
This means even if a particular clock is turned on by the clock manager (for example a transactional unit that is ongoing or a peripheral that is enabled), the power manager requests will still turn clocks on / off at the root.

This makes it software's responsibility to ensure low power entry requests (which can only be initiated by software) do not conflict with any ongoing activities controlled by software.
For example, software should ensure that Aes / Otbn activities have completed before initializing a low power entry process.

### Clock Division

Not all peripherals run at the full speed of their source clock, hence some source clocks are divided down: in top_englishbreakfast, `io_div4` is `io` divided by 4.
The divisor can be halved when switching to an external clock, since the external clock may be slower than the internal clock source.
The AST requests the halving of the divisor through a dedicated hardware interface (`div_step_down_req_i`).
See also [external clock switch support](#external-clock-switch-support).

The divided clock is not assumed to be synchronous with its source and is thus treated like another asynchronous branch.
Further, the clock dividers are hardwired and have no software control, this is to further ensure there are no simple paths for faulty or malicious software to tamper.

### External Clock Switch Support

The use of the external clock bypass is currently not described for top_englishbreakfast.

### Clock Frequency / Time-out Measurements

Clock manager can continuously measure the root clocks, the clocks supplied from `ast` and their divided variants, against the clock from the always-on source, to see if any of them have deviated from the expected frequency.
This feature can be enabled through the various measurement control registers such as [`IO_MEAS_CTRL_EN`](registers.md#io_meas_ctrl_en).
Software sets both an expected maximum and minimum for each measured clock.

Clock manager then counts the cycles of each measured clock over a fixed number of cycles of the always-on source.
If the resulting count differs from the programmed thresholds, a recoverable error is registered.

The tooling derives the number of cycles of the always-on source for each clock when it generates the clock manager, in `config_clk_meas` in `util/ipgen/clkmgr_gen.py`, so it is fixed in the hardware.
A clock at least 100 times faster than the always-on source is measured over one of its cycles.
A slower clock is measured over enough cycles for an expected count of at least 128.
The minimal error that can be detected is one count, so it depends on the expected count.
The table below gives these values for top_englishbreakfast.

| Clock     | Frequency | Always-on cycles per measurement | Expected count | Minimal detectable error |
| --------- | --------- | -------------------------------- | -------------- | ------------------------ |
| `io`      | 96 MHz    | 1                                | 480            | 0.21%                    |
| `io_div4` | 24 MHz    | 1                                | 120            | 0.83%                    |
| `main`    | 100 MHz   | 1                                | 500            | 0.20%                    |
| `usb`     | 48 MHz    | 1                                | 240            | 0.42%                    |

For example, `io_div4`, at 24 MHz, is measured over 1 cycle of the always-on source, at 200 kHz, so its expected count is 120 and the minimal error detection is 1 / 120, or approximately 0.83%.
This means if the clock's actual value is between 23.8 MHz and 24.2 MHz, this deviation will not be detected.
Conversely, if the clock's natural operation has an error range wider than this resolution, the min / max counts must be adjusted to account for this error.

The measurements are in the primary partition, which is reset in every deep sleep.
So a deep sleep disables the measurements, and clears [`RECOV_ERR_CODE`](registers.md#recov_err_code) and [`FATAL_ERR_CODE`](registers.md#fatal_err_code).
Software reads the error codes before a deep sleep, and enables the measurements again after it.

Additionally, clock manager uses a similar time-out mechanism to see if any of the root clocks have stopped toggling for an extended period of time.
This is done by creating an artificial handshake between the root clock domain and the domain of the always-on source that must complete within a certain amount of time based on known clock ratios.
Based on the nature of the handshake and the margin window, the minimal timeout detection window is approximately 2-4 cycles of the always-on source.
If the root clock domain stops and resumes in significantly less time than this window, the time-out may not be detected.

There are three types of errors:

* Clock too fast error
* Clock too slow error
* Clock time-out error

Clock too fast is registered when the clock cycle count is greater than the software programmed max threshold.
Clock too slow is registered when the clock cycle count is less than the software programmed min threshold.
Clock time-out is registered when the clock stops toggling and the timeout threshold is reached.

As these are all software supplied values, the entire measurement control can be locked from further programming through [`MEASURE_CTRL_REGWEN`](registers.md#measure_ctrl_regwen).

The measurements are only meaningful while the clocks are calibrated, which the `calib_rdy_i` input indicates.
When `calib_rdy_i` is `MuBi4False`, hardware sets [`MEASURE_CTRL_REGWEN`](registers.md#measure_ctrl_regwen) to 1 and disables all measurements by clearing the measurement enables, such as [`IO_MEAS_CTRL_EN`](registers.md#io_meas_ctrl_en).
No measurement errors are registered while calibration is lost, and software can reprogram the thresholds before re-enabling the measurements.
