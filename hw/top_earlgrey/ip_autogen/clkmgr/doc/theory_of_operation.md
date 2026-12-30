# Theory of Operation

Clock management in OpenTitan is divided into groups.
Each group has specific attributes and controls whether software is allowed to influence individual clocks during the active power state.
For low power states, please see [power manager](../../pwrmgr/README.md).

## Capabilities and Configuration

The clock manager is generated for each top from its configuration.
This section describes what the clock manager can do and how it is configured, the same for every top.
The rest of this document describes the clock manager as configured in top_earlgrey.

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
The figure below shows the clock manager in top_earlgrey:

- Its two partitions and the power domain of each.
- The clock groups that each partition drives.
- The consumers of each group, with the clocks that each one takes.

![Clock manager system overview](clkmgr_system_overview_earlgrey.svg)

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

The table below lists the output clocks of top_earlgrey by type, with the source and frequency of each.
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
| `clk_aon_secure`        | Ungated        | aon     | 200 kHz   |
| `clk_aon_gated_peri`    | Ungated        | aon     | 200 kHz   |
| `clk_aon_peri`          | Ungated        | aon     | 200 kHz   |
| `clk_aon_timers`        | Ungated        | aon     | 200 kHz   |
| `clk_io_div4_infra`     | Root-gated     | io_div4 | 24 MHz    |
| `clk_main_infra`        | Root-gated     | main    | 100 MHz   |
| `clk_usb_infra`         | Root-gated     | usb     | 48 MHz    |
| `clk_io_infra`          | Root-gated     | io      | 96 MHz    |
| `clk_io_div4_secure`    | Root-gated     | io_div4 | 24 MHz    |
| `clk_main_secure`       | Root-gated     | main    | 100 MHz   |
| `clk_io_div4_timers`    | Root-gated     | io_div4 | 24 MHz    |
| `clk_io_div4_peri`      | Software-gated | io_div4 | 24 MHz    |
| `clk_io_peri`           | Software-gated | io      | 96 MHz    |
| `clk_usb_peri`          | Software-gated | usb     | 48 MHz    |
| `clk_io_spi_host1`      | Software-gated | io      | 96 MHz    |
| `clk_main_aes`          | Hinted         | main    | 100 MHz   |
| `clk_main_hmac`         | Hinted         | main    | 100 MHz   |
| `clk_main_kmac`         | Hinted         | main    | 100 MHz   |
| `clk_main_otbn`         | Hinted         | main    | 100 MHz   |

The secondary partition passes a copy of the clock from the always-on source to the primary partition.
The secondary partition gates this copy with the power manager's enable, `main_pd_aon_clk_en`.
So the copy stops while the Main power domain is powered down.
The clocks taken from it are `clk_aon_gated_powerup` and `clk_aon_gated_peri`.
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

This group refers to the collection of modules that are transactional by nature, in top_earlgrey: `aes`, `hmac`, `kmac`, `otbn`.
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

The following block diagram shows the clock paths through the clock manager in top_earlgrey:

- The root gates that the power manager controls.
- The gates of the clock groups.
- The clocks that pass between the two partitions.

The system overview above shows the groups and their consumers.

![Clock Manager Block Diagram](clkmgr_block_diagram_earlgrey.svg)

The following diagram shows the control of the clock manager in top_earlgrey:

- The requests of the power manager to the root gates, and the status that the gates return.
- The CSRs and the functions that they control.
- The clock measurements.
- The external clock bypass.
- The signals to and from the AST, the alert handler and the transactional units.

![Clock Manager Control Diagram](clkmgr_control_earlgrey.svg)

### Reset Domains

Since the function of the clock manager is tied closely into the power-up behavior of the device, the reset domain selection must also be purposefully done.
To ensure that default clocks are available for the [power manager to release resets and initialize memories](../../pwrmgr/doc/theory_of_operation.md#fast-clock-domain-fsm), the root gates, and any clock dividers, inside the clock manager directly use `por` (power-on-reset) derived resets.
This ensures that the root clocks are freely running after power-up and its status can be communicated to the `pwrmgr` regardless of any other activity in the device.

The other functions inside the clock manager operate on the `life cycle reset` domain.
This ensures that other clock manager functions still release early relative to most functions in the system, and that a user or escalation initiated reset still restores the clock manager to a default clean slate.
In the block diagram, dashed outlines mark the two reset domains.

The escalation reset restoration is especially important as the clock manager can generate fatal faults that lead to escalation.
If there were not a mechanism that allows escalation to clear the original fault, the system would simply remain in a faulted state until a user initiated a `por` event.

The primary partition takes all its resets from the Main variant of `por` and `life cycle`, wherever the partition is placed.
So the primary partition, including the CSRs, is reset in every deep sleep.

For a detailed breakdown between `por` and `life cycle` resets, please see the [reset manager](../../rstmgr/README.md).

The secondary partition has no state.
Its one synchronizer, the `prim_mubi4_sync` of the scan mode for its clock gate, has `AsyncOn(0)`, so it has no flops.
Its reset, from the always-on power domain, is used only by its assertions.

### Clock Gated Indications

The clock manager's `cg_en_o` holds a 4bit MuBi signal for each clock, which is True while the clock is gated.
The indications also cover the clocks from the always-on source that the secondary partition generates.
These clocks are never gated, so their indications are fixed at not gated.

The alert handler needs to know the status of the various clock domains in the system to avoid false alert indications due to the ping mechanism, so it takes these indications.
For more information on this mechanism, see [alert handler documentation](../../alert_handler/doc/theory_of_operation.md#low-power-management-of-alert-channels).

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

Not all peripherals run at the full speed of their source clock, hence some source clocks are divided down: in top_earlgrey, `io_div4` is `io` divided by 4.
The divisor can be halved when switching to an external clock, since the external clock may be slower than the internal clock source.
The AST requests the halving of the divisor through a dedicated hardware interface (`div_step_down_req_i`).
See also [external clock switch support](#external-clock-switch-support).

The divided clock is not assumed to be synchronous with its source and is thus treated like another asynchronous branch.
Further, the clock dividers are hardwired and have no software control, this is to further ensure there are no simple paths for faulty or malicious software to tamper.

### Software Controlled Division of the Main Clock

Software can divide the main clock by 2 through [`MAIN_CLK_DIV`](registers.md#main_clk_div).
The divider is a clock gate directly after the root buffer of the main clock.
A 1-bit counter opens the gate when it matches the divider value.
The gate removes every second pulse, so the divided clock has a duty cycle of 25%.
A change of the divider value does not cause glitches.

Everything that uses the main clock runs on the divided clock, including the clock measurement.
The measurement thresholds must therefore match the divider value.

The divider uses the undivided clock and the root reset.
In scan mode the gate is always open.
The divider value changes a few cycles of the undivided clock after a write to the register.
The response to this write takes longer, so software does not have to wait before its next access.
A reset of the registers turns the divider off.
This includes every deep sleep, so software must divide the clock again after the wake-up.

#### Supported Sequence to Halve the Main Clock

This is the only supported way to halve the main clock.
Software must perform the steps in this order:

1. Disable the measurement of the main clock in [`MAIN_MEAS_CTRL_EN`](registers.md#main_meas_ctrl_en).
   The measurement is already disabled after a reset.
1. Divide the main clock by setting [`MAIN_CLK_DIV`](registers.md#main_clk_div) to `kMultiBitBool4True`.
1. Reconfigure the measurement.
   Write the thresholds for the new frequency to [`MAIN_MEAS_CTRL_SHADOWED`](registers.md#main_meas_ctrl_shadowed), then enable the measurement again in [`MAIN_MEAS_CTRL_EN`](registers.md#main_meas_ctrl_en).
   If the measurement was enabled before step 1, it must stay disabled for at least 3 cycles of the always-on clock.
1. Adjust the divider of every block that divides the main clock further.
   On Earl Grey, this is `CLK_CFG` of the RRAM macro.
1. Lock the divider values.
   This is [`MAIN_CLK_DIV_REGWEN`](registers.md#main_clk_div_regwen) for the main clock and `CLK_CFG_REGWEN` for the RRAM macro.
1. Lock the measurement with [`MEASURE_CTRL_REGWEN`](registers.md#measure_ctrl_regwen).

The following rules apply:

- **The measurement must not be locked before the main clock is divided.**
  [`MEASURE_CTRL_REGWEN`](registers.md#measure_ctrl_regwen) locks the thresholds and the enable until the next reset.
  A measurement that is locked while enabled keeps the thresholds for the full frequency and reports errors as soon as the clock is divided.
  A measurement that is locked while disabled cannot be used until the next reset.
  Hardware does not enforce this rule.
- **The other dividers must be adjusted after the main clock is divided.**
  In the other order, the clock of the RRAM controller exceeds its maximum frequency until the main clock slows down.
  No RRAM program or erase operation may be in progress from step 2 to step 4.
- **Returning to the full frequency is not supported.**
  Software must not set [`MAIN_CLK_DIV`](registers.md#main_clk_div) back to `kMultiBitBool4False`.
  Only a reset of the registers returns the main clock to its full frequency.
  This reset also releases all locks and disables the measurement.
- The lock in step 6 covers the measurements of all clocks.
  Software must therefore configure the measurements of the other clocks before this step.

The following checks protect the divider against faults:

- The divider exists twice, and only the first copy drives the main clock.
  Each copy has a counter on its gated clock, and the two counters must always match.
  A skipped or an additional cycle in one of the copies sets `MAIN_CLK_DIV_CYCLE_ERR` in [`FATAL_ERR_CODE`](registers.md#fatal_err_code).
- Both copies follow the same divider value, so the counters do not detect a fault there.
  The value is therefore multibit encoded, and the divider ignores invalid values.
  An invalid value that lasts for more than a few cycles sets `MAIN_CLK_DIV_VALUE_ERR` in [`FATAL_ERR_CODE`](registers.md#fatal_err_code).
- If all bits of the divider value flip, the clock measurement reports an error.

Both fatal errors cause a fatal alert, and a reset of the registers clears them.

### External Clock Switch Support

Clock manager supports the ability to request that root clocks are switched to an external clock.
There are two occasions where this is required:

- A life cycle request, when the life cycle controller's [`TRANSITION_CTRL.EXT_CLOCK_EN`](../../../../ip/lc_ctrl/doc/registers.md#transition_ctrl) is set, with or without a transition.
- A software request, which the life cycle controller allows through `lc_hw_debug_en_i`.

The life cycle controller drives two signals: its request for the external clock, `lc_clk_byp_req_i`, and hardware debug, `lc_hw_debug_en_i`, which allows the software request.
The table below shows the two signals in each life cycle state.
"Follows `EXT_CLOCK_EN`" means On while the life cycle controller's [`TRANSITION_CTRL.EXT_CLOCK_EN`](../../../../ip/lc_ctrl/doc/registers.md#transition_ctrl) is set, and Off otherwise.

| Life cycle state                                 | Life cycle request     | Hardware debug     |
| ------------------------------------------------ | ---------------------- | ------------------ |
| `RAW`, `TEST_LOCKED*`                            | Follows `EXT_CLOCK_EN` | Off                |
| `TEST_UNLOCKED*`, `RMA`                          | Follows `EXT_CLOCK_EN` | On                 |
| `DEV`                                            | Off                    | On                 |
| `PROD`, `PROD_END`, `SCRAP` and the other states | Off                    | Off                |

The table below lists the valid combinations of the two requests and the `EXTCLK_CTRL` settings, and the mode that each selects.
Other combinations are not valid.
`SEL` and `HI_SPEED_SEL` are the fields of the clock manager's [`EXTCLK_CTRL`](registers.md#extclk_ctrl), and an `x` is don't care.
The last column gives the source clocks switched to the external clock.

| Mode                         | Life cycle request | Hardware debug     | `SEL` | `HI_SPEED_SEL` | Switched |
| ---------------------------- | ------------------ | ------------------ | ----- | -------------- | -------- |
| Internal clocks              | Off                | Off                | x     | x              | None     |
| Life cycle                   | On                 | Off                | x     | x              | io       |
| Internal clocks              | Off                | On                 | False | x              | None     |
| Life cycle                   | On                 | On                 | False | x              | io       |
| Software external high speed | Off                | On                 | True  | True           | All      |
| Software external low speed  | x                  | On                 | True  | False          | All      |

The clock manager passes the two requests to the AST independently and does not arbitrate between them.
The life cycle acknowledge, `lc_clk_byp_ack_o`, needs both the AST's io acknowledge and the step-down acknowledge of each of the clock manager's dividers, which step down at the AST's request, `div_step_down_req_i`.
In the [AST](../../../ip/ast/README.md) model of this repository, the AST requests the step-down only at low speed, so software external high speed is valid only with the life cycle request Off.
With both requests on, all the source clocks are switched, the same as the software request alone.

* The type of `lc_clk_byp_req_i` and `lc_hw_debug_en_i` is `lc_ctrl_pkg::lc_tx_t`:
  * On is `lc_ctrl_pkg::On`.
  * Off is `lc_ctrl_pkg::Off`.
* The type of the `EXTCLK_CTRL` fields is `prim_mubi_pkg::mubi4_t`:
  * True is `prim_mubi_pkg::MuBi4True`.
  * False is `prim_mubi_pkg::MuBi4False`.

#### Life Cycle Requested External Clock

The life cycle controller only requests the io clock input to be switched.
The clock manager forwards the life cycle controller's request, `lc_clk_byp_req_i`, to the AST through `io_clk_byp_req_o`, which performs the actual clock switch and is acknowledged through `io_clk_byp_ack_i`.
Once the AST has acknowledged the switch, and the dividers have halved their divisor at the AST's request (`div_step_down_req_i`), the clock manager acknowledges the life cycle controller through `lc_clk_byp_ack_o`.

The divisor is halved since the external clock is expected to run at half the nominal frequency of the source clock, so the divided clocks keep their nominal frequencies.
See [Clock Frequency Summary](#clock-frequency-summary) for more details.

#### Software Requested External Clocks

Unlike the life cycle controller, a software request for external clocks switches all clock sources to an external source.
Software is only able to request for external clocks when hardware debug functions are [allowed](../../../../ip/lc_ctrl/doc/theory_of_operation.md#hw_debug_en).

When software requests the external clock switch, it also provides an indication how fast the external clock is through [`EXTCLK_CTRL.HI_SPEED_SEL`](registers.md#extclk_ctrl).
There are two supported clock speeds:

* High speed - the external clock runs at about the nominal frequency of the source clocks.
* Low speed - the external clock runs at about half of it.

When software requests external clock, the register bit [`EXTCLK_CTRL.SEL`](registers.md#extclk_ctrl) is written.
If hardware debug functions are allowed, the `clkmgr` sends a request signal `all_clk_byp_req_o` to `ast` and is acknowledged through `all_clk_byp_ack_i`.

If software requests a low speed external clock, the AST also requests that the dividers halve their divisor, so `io_div4` is `io` divided by 2.

If software requests a high speed external clock, the dividers are kept as is.

Note, software external clock switch support is meant to be a debug / evaluation feature, and should not be used in conjunction with the clock frequency and timeout measurement features.
This is because if the clock frequency suddenly changes, the thresholds used for timeout / measurement checks will no longer apply.
There is currently no support in hardware to dynamically synchronize a threshold change to the expected frequency.

#### Clock Frequency Summary

The table below summarizes the frequencies in each mode, for the sources of the divided clocks and the divided clocks.
It assumes the external clock runs at the speeds given above, and at low speed for the life cycle request.

| Mode                         | External clock frequency | `io`   | `io_div4` |
| ---------------------------- | ------------------------ | ------ | --------- |
| Internal clocks              | Not applicable           | 96 MHz | 24 MHz    |
| Life cycle                   | 48 MHz                   | 48 MHz | 24 MHz    |
| Software external high speed | 96 MHz                   | 96 MHz | 24 MHz    |
| Software external low speed  | 48 MHz                   | 48 MHz | 24 MHz    |

As can be seen from the table, the external clock switch scheme prioritizes the stability of the divided clocks, while allowing the undivided clocks to slow down.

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
The table below gives these values for top_earlgrey.

| Clock     | Frequency | Always-on cycles per measurement | Expected count | Minimal detectable error |
| --------- | --------- | -------------------------------- | -------------- | ------------------------ |
| `io`      | 96 MHz    | 1                                | 480            | 0.21%                    |
| `io_div4` | 24 MHz    | 1                                | 120            | 0.83%                    |
| `main`    | 100 MHz   | 1                                | 500            | 0.20%                    |
| `usb`     | 48 MHz    | 1                                | 240            | 0.42%                    |

The values for `main` apply to the undivided clock.
While software divides the main clock by 2, its expected count is half as large and its minimal detectable error is twice as large.
See [software controlled division of the main clock](#software-controlled-division-of-the-main-clock).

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
