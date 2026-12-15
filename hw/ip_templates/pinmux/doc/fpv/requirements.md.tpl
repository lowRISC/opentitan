# Pinmux FPV requirements

The pinmux connects peripherals to chip pads over software-selected routes for multiplexed I/O (MIO) and fixed routes for dedicated I/O (DIO).
The requirements cover pad routing and attributes, sleep retention, wakeup, and register access.
% if enable_strap_sampling:
They also cover test and debug access.
% endif

The [formal property verification (FPV) plan][fpv-plan] defines the proof boundary and assumptions.
The [environment testplan](../../data/pinmux_env_fpv_testplan.hjson) maps each testpoint to the requirements it checks.

The [source tables](#sources-of-each-requirement) cite register descriptions, design documents, top configurations, and implementation sources.
The (RTL) tag marks a requirement or detail derived from the cited RTL.

## Mako treats a leading ## as a comment.
${"##"} Requirements by feature

- [Input selection][input-select]
- [Output selection][output-select]
- [Pad attributes][pad-attr]
- [Sleep retention][sleep-retention]
- [Register block and bus][register-bus]
- [Register locks][register-locks]
- [Wakeup detectors][wakeup-detectors]
% if enable_usb_wakeup:
- [USB wakeup][usb-wakeup]
% endif
% if enable_strap_sampling:
- [Strap sampling][tap-straps]
- [Latched debug enable][debug-enable]
- [Test access port (TAP) selection and JTAG pads][tap-jtag]
- [Design for test (DFT) straps][dft-straps]
% endif
% if enable_rram_tap:
- [Resistive random-access memory (RRAM) TAP][rram-tap]
% endif
% if enable_boundary_scan_bypass:
- [Boundary scan bypass][scan-bypass]
% endif

${"##"} Configuration and notation

Through the muxing matrix, a multiplexed I/O (MIO) peripheral input can select a pad input, and an MIO pad can select a peripheral output.
Dedicated I/O (DIO) connects the peripheral directly to the pads along fixed routes that bypass the matrix.

% if topname == "earlgrey":
The parameters come from [pinmux_reg_pkg.sv][pinmux-reg-pkg], [pinmux_pkg.sv][pinmux-pkg] and the [Earl Grey pinmux configuration][pinmux-configuration].
% elif topname == "darjeeling":
The parameters come from [pinmux_reg_pkg.sv][pinmux-reg-pkg], [pinmux_pkg.sv][pinmux-pkg] and the [Darjeeling pinmux configuration][pinmux-configuration].
% elif topname == "englishbreakfast":
The parameters come from [pinmux_reg_pkg.sv][pinmux-reg-pkg], [pinmux_pkg.sv][pinmux-pkg] and the [English Breakfast pinmux configuration][pinmux-configuration].
% endif

${"##"}# Parameters

% if topname == "earlgrey":
| Parameter | Meaning | Defined in | Earl Grey value |
% elif topname == "darjeeling":
| Parameter | Meaning | Defined in | Darjeeling value |
% elif topname == "englishbreakfast":
| Parameter | Meaning | Defined in | English Breakfast value |
% endif
| --- | --- | --- | --- |
| `NMioPeriphIn` | MIO peripheral input selectors | `pinmux_reg_pkg` | ${n_mio_periph_in} |
| `NMioPeriphOut` | MIO peripheral outputs | `pinmux_reg_pkg` | ${n_mio_periph_out} |
| `NMioPads` | MIO pads | `pinmux_reg_pkg` | ${n_mio_pads} |
| `NDioPads` | DIO pads | `pinmux_reg_pkg` | ${n_dio_pads} |
| `n_dio_periph_in` | DIO peripheral inputs | pinmux configuration | ${n_dio_periph_in} |
| `n_dio_periph_out` | DIO peripheral outputs | pinmux configuration | ${n_dio_periph_out} |
| `NWkupDetect` | Wakeup detectors | `pinmux_reg_pkg` | ${n_wkup_detect} |
| `WkupCntWidth` | Width of the wakeup detector counters | `pinmux_reg_pkg` | ${wkup_cnt_width} |

${"##"}# Indexes

| Index | What it selects                | Range of values                |
| ---   | ---                            | ---                            |
| `n`   | MIO peripheral input selection | 0 to `NMioPeriphIn` &minus; 1  |
| `k`   | MIO peripheral output          | 0 to `NMioPeriphOut` &minus; 1 |
| `p`   | MIO pad                        | 0 to `NMioPads` &minus; 1      |
| `d`   | DIO pad                        | 0 to `NDioPads` &minus; 1      |
| `w`   | Wakeup detector                | 0 to `NWkupDetect` &minus; 1   |

## Pad assignments live in the chip wrappers.
% if topname == "earlgrey":
${"##"}# Pad roles

    % if enable_strap_sampling:
The [Earl Grey configuration][top-configuration] assigns the strap and JTAG pads in `targets.asic.pinmux.special_signals`.
    % endif
    % if enable_strap_sampling or enable_usb_wakeup:
The ASIC wrapper defines the pad indices in [`PinmuxTargetCfg`][chip-earlgrey-asic].
    % endif
The [scan role package][scan-role-pkg] marks `SPI_DEV_CLK` as `ScanClock`.

The [Pinmux configuration][pinmux-configuration] lists the pads that the wakeup detectors can sample.

On the ASIC, `IOA2` and `IOA3` serve as the test input and output, respectively, for the analog sensor top (AST).
Both pads also have digital MIO routes.
During analog test, the [AST interface][ast-interface] requires the digital drivers on these pads to be high-Z.

% elif topname == "englishbreakfast":
${"##"}# Pad roles

    % if enable_strap_sampling:
The [English Breakfast configuration][top-configuration] assigns the strap and JTAG pads in the CW305 and Verilator targets' `pinmux.special_signals`.
    % endif
    % if enable_strap_sampling or enable_usb_wakeup:
The [CW305][chip-englishbreakfast-cw305] and [Verilator][chip-englishbreakfast-verilator] wrappers define the pad indices in `PinmuxTargetCfg`.
    % endif
    % if enable_strap_sampling:

The CW305 wrapper ties the DFT strap inputs low because the target removes their pads.
The [Verilator pad ring][english-breakfast-verilator-padring] does the same and also ties the TRST_N input low.
    % endif

The [Verilator wrapper][chip-englishbreakfast-verilator] uses the [shared scan role package][scan-role-pkg] to mark the `SPI_DEV_CLK` DIO pad as `ScanClock`.
The [CW305 wrapper][chip-englishbreakfast-cw305] assigns `NoScan` to that lane.

% endif
${"##"} Clock and reset domains

% if topname == "earlgrey":
The [top configuration][top-configuration] places the primary in the always-on (AON) domain and the secondary in Main.
The [primary][theory-block-diagram-and-overview] stores the routing selectors and register write enables for both partitions.
The primary also handles sleep retention and wakeup.
The secondary uses those selectors to route signals in Main.
If Main powers down and restarts while the primary stays out of reset, the selectors and locks keep their values.

% elif topname == "englishbreakfast":
The [English Breakfast configuration][top-configuration] places both partitions in Main.

% elif topname == "darjeeling":
The [Darjeeling configuration][top-configuration] places both partitions in Main.

% endif
% if topname != "earlgrey":
The primary holds the configuration registers and handles routing, sleep retention and wakeup.

% endif
% if enable_strap_sampling:
The primary's registers and strap sampler use separate resets even though both run on `clk_i`.
Asserting `rst_ni` while `rst_sys_ni` stays deasserted leaves the strap sampler and latched debug enable out of reset.

% endif
| Clock | Reset | Pinmux logic |
| --- | --- | --- |
| `clk_i` | Primary `rst_ni` | [TileLink Uncached Lightweight][tilelink-uncached-lightweight] (TL-UL) register interface and pad retention registers |
% if enable_strap_sampling:
| `clk_i` | Primary `rst_sys_ni` | Strap sampling and TAP selection, including the latched hardware debug enable |
% endif
| `clk_aon_i` | Primary `rst_aon_ni` | Wakeup detectors${" and USB wakeup module" if enable_usb_wakeup else ""} |
% if enable_boundary_scan_bypass:
| `clk_i` | Secondary `rst_ni` | Synchronizer for the [boundary scan life cycle enable](#boundary-scan-bypass-requirements). The [secondary muxes and DIO routes][pinmux-part-secondary] are combinational. |
% endif

% if enable_strap_sampling:
A full reset asserts all three primary resets.

    % if topname == "earlgrey":
With hardware debug enabled, the [power manager][power-manager] requests a life cycle reset when its only request is a [non-debug-module (NDM) reset][theory-non-debug-module-reset].
That reset asserts the primary's `rst_ni` and `rst_aon_ni` while `rst_sys_ni` stays deasserted ([top configuration][top-configuration]).
    % elif topname == "englishbreakfast":
The [English Breakfast power manager][english-breakfast-pwrmgr-integration] ties its non-debug-module (NDM) reset request input low.
The [NDM reset][theory-non-debug-module-reset] requirements therefore describe the pinmux IP with only the life cycle reset asserted.
The [reset tree][top-configuration] drives `rst_ni` from the life cycle reset and both `rst_aon_ni` and `rst_sys_ni` from the system reset.
    % endif

% endif
<%\
from ipgen.pinmux_gen import PART_SECONDARY

restricted_input_routes = any(0 < len(port["pads"]) < n_mio_pads for port in mio_periph_ins)
# Both English Breakfast targets assign JTAG roles to DIO pads.
has_dio_jtag_pads = enable_strap_sampling and topname == "englishbreakfast"

dio_route_partitions = {partition for _, partition in dio_partitions}
if len(dio_route_partitions) == 1:
    dio_route_partition = "the " + next(iter(dio_route_partitions))
else:
    dio_route_partition = "the partition configured for lane `d`"

secondary_dio_pads = {name for name, partition in dio_partitions if partition == PART_SECONDARY}
secondary_usb_pads = {"usbdev_usb_dp", "usbdev_usb_dn"} <= secondary_dio_pads
%>\
${"##"} Input selection requirements

% if topname == "earlgrey":
The [Pinmux configuration][pinmux-configuration] places each peripheral input mux in the primary or secondary partition.
When an input is routed to both partitions, each has its own mux and both muxes use the same `MIO_PERIPH_INSEL` register.
% elif topname == "darjeeling":
The [Pinmux configuration][pinmux-configuration] places all peripheral input muxes in the primary partition.
% elif topname == "englishbreakfast":
The [Pinmux configuration][pinmux-configuration] places all peripheral input muxes in the primary partition.
% endif

The routing rules apply while the partition that contains the mux is powered and out of isolation.
A pad can still supply an input while asleep because sleep retention affects only its outputs.

Testpoints: `input_select`, `reset_state`${", `sparse_input_routing`" if restricted_input_routes else ""}.

${"##"}# Constant and pad selections

`MIO_PERIPH_INSEL_n` selects 0, 1 or pad input `mio_in_i[p]` for MIO peripheral input [`n`](#configuration-and-notation) (`mio_to_periph_o[n]`).
The signal's `pads` entry in the [top configuration][top-configuration] lists its **allowed pads**.
An empty list allows every MIO pad, and constants are always allowed.

| ID | Requirement |
| --- | --- |
| REQ_IN_01 | While `MIO_PERIPH_INSEL_n` is 0, MIO peripheral input `n` shall be 0. |
| REQ_IN_02 | While `MIO_PERIPH_INSEL_n` is 1, MIO peripheral input `n` shall be 1. |
| REQ_IN_03a | While `MIO_PERIPH_INSEL_n` is 2 + `p`, MIO peripheral input `n` shall equal the input of MIO pad `p` if the pad is an [allowed pad](#constant-and-pad-selections) for input `n`${" and is not an [overridden pad](#terms-used-in-the-tap-selection-requirements)" if enable_strap_sampling else ""}. |

${"##"}# Inputs forced to zero

% if has_dio_jtag_pads:
On both English Breakfast targets, TRST_N is the only [JTAG pad](#pad-roles) that a MIO input selector can select.

% endif
| ID | Requirement |
| --- | --- |
% if enable_strap_sampling:
| REQ_IN_03b *(RTL)* | While `MIO_PERIPH_INSEL_n` selects an [overridden pad](#terms-used-in-the-tap-selection-requirements), MIO peripheral input `n` shall be 0. |
% endif
| REQ_IN_04 *(RTL)* | MIO peripheral input `n` shall be 0 while `MIO_PERIPH_INSEL_n` is greater than `NMioPads` + 1. |
% if restricted_input_routes:
| REQ_IN_07 | While `MIO_PERIPH_INSEL_n` is 2 + `p` and MIO pad `p` is not an [allowed pad](#constant-and-pad-selections) for input `n`, MIO peripheral input `n` shall be 0. |
% endif

${"##"}# DIO inputs

% if enable_usb_wakeup:
USB D+ and D- enter the primary and reach the [USB wakeup module](#connections).
The [programmable wakeup detectors](#the-watched-signal) can sample either pad if the wakeup list enables it.
    % if secondary_usb_pads:
Both signals also continue through the secondary to usbdev along the fixed DIO routes set by the [pinmux configuration][pinmux-configuration].
    % endif

% endif
| ID | Requirement |
| --- | --- |
| REQ_IN_05 | While ${dio_route_partition} is powered and out of isolation${" and pad `d` is not an [overridden pad](#terms-used-in-the-tap-selection-requirements)" if has_dio_jtag_pads else ""}, its DIO input lane `dio_to_periph_o[d]` shall equal pad input `dio_in_i[d]` in the primary in the same cycle, regardless of the pinmux registers. |
% if has_dio_jtag_pads:
| REQ_IN_09 *(RTL)* | While the primary is powered and out of isolation and JTAG [overrides](#terms-used-in-the-tap-selection-requirements) DIO pad `d`, `dio_to_periph_o[d]` shall be 0. |

The [chip targets][top-configuration] assign the JTAG roles in [Pad roles](#pad-roles).
[REQ_IN_09](#dio-inputs) applies at the pinmux IP boundary.
% endif

<%\
has_mio_input_defaults = any(
    "default_pad" in port or "default_const" in port for port in mio_periph_ins
)
can_override_mio_input_defaults = enable_strap_sampling and any(
    "default_pad" in port for port in mio_periph_ins
)
%>\
${"##"}# Post-reset selection

Each selector (`MIO_PERIPH_INSEL_n`, `MIO_OUTSEL_p`) and pad attribute register (`MIO_PAD_ATTR_p`, `DIO_PAD_ATTR_d`) has its own **post-reset period**.
A register's period starts when the primary's `rst_ni` asserts and runs through the cycle of the first [accepted write](#register-updates) to that register.

% if has_mio_input_defaults:
An MIO input gets its **reset selection** from the `default` entry under `pinmux` in the [top configuration][top-configuration].
`MIO_PERIPH_INSEL_n` resets to the encoding for that selection or, if the input has no default, to the encoding for constant 0.
% else:
The [top configuration][top-configuration] defines no MIO input reset selections, so every `MIO_PERIPH_INSEL_n` resets to the encoding for constant 0.
% endif
The mux uses the written value starting one cycle after the first accepted write.

| ID | Requirement |
| --- | --- |
% if has_mio_input_defaults:
| REQ_IN_06a | During the [post-reset period](#post-reset-selection) of `MIO_PERIPH_INSEL_n`, MIO peripheral input `n` with a configured [reset selection](#post-reset-selection) shall carry that selection's value${" unless it selects an [overridden pad](#terms-used-in-the-tap-selection-requirements)" if enable_strap_sampling else ""}. |
    % if can_override_mio_input_defaults:
| REQ_IN_06b | If an MIO peripheral input's reset selection names an [overridden pad](#terms-used-in-the-tap-selection-requirements), the input shall be 0 during its [post-reset period](#post-reset-selection). |
    % endif
% endif
| REQ_IN_06c | During its [post-reset period](#post-reset-selection), an MIO peripheral input with no reset selection shall be 0. |
% if can_override_mio_input_defaults and topname == "earlgrey":

For Earl Grey, compare the [configured reset selections][pinmux-configuration] with the JTAG pads in each target wrapper ([ASIC][chip-earlgrey-asic], [CW340][chip-earlgrey-cw340], [Verilator][chip-earlgrey-verilator]).
If no reset selection uses a JTAG pad, the structural check establishes `REQ_IN_06b` for that target because its condition cannot occur.
% endif
<%\
i3c_input_partitions = {port["name"]: port["partition"] for port in mio_periph_ins}
has_shared_i3c0 = all(
    i3c_input_partitions.get(f"i3c0_{wire}") == "both" for wire in ("scl", "sda")
)
has_secondary_i3c1 = all(
    i3c_input_partitions.get(f"i3c1_{wire}") == "secondary" for wire in ("scl", "sda")
)
%>\
% if has_shared_i3c0 or has_secondary_i3c1:

${"##"}# Shared I3C input selection

Software uses separate `MIO_PERIPH_INSEL` selectors for each I3C bus's SCL (clock) and SDA (data) sources.
    % if topname == "earlgrey":
In the [Earl Grey configuration][top-configuration], each Target Reset Detector's inputs follow its peripheral's selectors.
    % endif

    % if has_shared_i3c0:
The I3C0 selectors control one pair of muxes in each partition.
        % if topname == "earlgrey":
The secondary pair feeds the Main peripheral, and the primary pair lets the AON detector [watch the bus in deep sleep][watch-the-bus-in-deep-sleep].
        % endif
    % endif
    % if has_secondary_i3c1:
The I3C1 SCL and SDA muxes reside in the secondary.
    % endif
The [FPV boundary][verification-boundary] ends at the pinmux outputs.

| ID | Requirement |
| --- | --- |
    % if has_shared_i3c0:
| REQ_IN_08a | While powered and out of isolation, each partition shall route I3C0 SCL and SDA using each signal's shared `MIO_PERIPH_INSEL` and the [input selection rules](#input-selection-requirements). Each mux shall use the selector's reset selection during its [post-reset period](#post-reset-selection). |
    % endif
    % if has_secondary_i3c1:
| REQ_IN_08b | While powered and out of isolation, the secondary shall route I3C1 SCL and SDA using the corresponding `MIO_PERIPH_INSEL` selectors and the [input selection rules](#input-selection-requirements). Each mux shall use the selector's reset selection during its [post-reset period](#post-reset-selection). |
    % endif

% endif
<%\
from ipgen.pinmux_gen import PART_PRIMARY, mio_pad_muxed_in

restricted_output_routes = any(0 < len(port["pads"]) < n_mio_pads for port in mio_periph_outs)
has_mio_output_defaults = any("default_pad" in port for port in mio_periph_outs)
# The selector has three constant choices before the peripheral outputs.
outsel_count = n_mio_periph_out + 3
has_unused_outsel = outsel_count < (1 << (outsel_count - 1).bit_length())

has_pad_override = enable_strap_sampling or enable_boundary_scan_bypass
has_secondary_mio_outputs = any(port["partition"] == "secondary" for port in mio_periph_outs)
secondary_pad_muxes = any(mio_pad_muxed_in(n_mio_pads, mio_periph_outs, PART_SECONDARY))
%>\
${"##"} Output selection requirements

Under [normal routing](#terms-used-in-the-output-selection-requirements), `MIO_OUTSEL_p` selects both the data and output enable for MIO pad `p` in the same cycle.
Every MIO pad can select 0, 1 or high-Z even if the top configuration restricts which peripherals can drive it.

Testpoints: `output_select`, `reset_state`${", `output_pad_restriction`" if restricted_output_routes else ""}.

${"##"}# Terms used in the output selection requirements

| Term | Meaning |
| --- | --- |
| **Output data** | The value that the output driver of a pad receives: `mio_out_o[p]` for MIO pad `p`, `dio_out_o[d]` for DIO pad `d`. |
| **Output enable** | The control of the output driver of a pad: `mio_oe_o[p]` for MIO pad `p`, `dio_oe_o[d]` for DIO pad `d`. A value of 1 asks the pad wrapper to drive the pin, and [virtual open drain][theory-generic-pad-wrapper] can still release it. |
| **High-Z** | A pad is high-Z at the pinmux interface while its output enable is 0, whatever its output data. |
| **Normal routing** | Normal routing applies to an [awake](#terms-used-in-the-sleep-retention-requirements) MIO pad while its mux partition is powered and out of isolation. |
| **Permitted** | MIO pad `p` may select peripheral output `k` if that output's `pads` list is empty or includes `p`. If the list is nonempty and omits `p`, the selection is **restricted**. |

% if has_secondary_mio_outputs:
The [primary contains the output mux by default][theory-retention-logic].
When that mux selects a secondary peripheral, the secondary forwards the peripheral's data and output enable.
    % if secondary_pad_muxes:

A pad's mux is in the secondary if the pad has at least one permitted peripheral output and every permitted output is in that partition.
The secondary then forwards data and output enable to the primary even for constant and high-Z selections.
    % endif

% endif
The primary applies sleep retention to the selected signals${" before any JTAG override" if enable_strap_sampling else ""}.
% if enable_boundary_scan_bypass:
The [boundary scan bypass](#boundary-scan-bypass-requirements) then selects the final signals that reach the pads.
% endif

% if topname == "earlgrey" and secondary_pad_muxes:
While Main is off, an awake MIO pad with a secondary mux uses the isolation values for output data and enable${", unless a test access port (TAP) controls the pad" if enable_strap_sampling else ""}.
The [AST interface][ast-interface] specifies isolation release after Main powers up and its modules reset.
The [proofs keep both partitions powered][clocks].
% endif

% if has_pad_override:
${"##"}## Pad overrides

    % if enable_strap_sampling and enable_boundary_scan_bypass:
[JTAG](#terms-used-in-the-tap-selection-requirements) and [boundary scan bypass][scan-bypass] can each override a pad.
    % elif enable_strap_sampling:
[JTAG](#terms-used-in-the-tap-selection-requirements) can override a pad.
    % else:
[Boundary scan bypass][scan-bypass] can override a pad.
    % endif

Normal routing, [REQ_ATTR_04a and REQ_ATTR_04b](#reset-value), and [REQ_LOCK_03a](#locked-down-registers) apply while no override controls the pad.
    % if has_dio_jtag_pads:
[REQ_OUT_03a and REQ_OUT_03b](#dio-pad-outputs) apply while JTAG does not override the DIO pad.
    % endif
    % if enable_boundary_scan_bypass:
[REQ_OUT_03a and REQ_OUT_03b](#dio-pad-outputs) apply while boundary scan bypass does not override the DIO pad.
    % endif

% endif
${"##"}## Output selection encoding

| `MIO_OUTSEL_p` set to            | MIO pad `p` selects   |
| ---                              | ---                   |
| 0                                | Constant 0            |
| 1                                | Constant 1            |
| 2                                | High-Z                |
| 3 + `k`                          | Peripheral output `k` |
% if has_unused_outsel:
| Greater than `NMioPeriphOut` + 2 | No output selected    |
% endif

${"##"}# MIO pad outputs

These rules apply to MIO pads under [normal routing](#terms-used-in-the-output-selection-requirements).
% if topname == "earlgrey":
For a selected Main peripheral, the requirements for matching its output data and enable apply only while Main is powered and out of isolation.
% endif

| ID | Requirement |
| --- | --- |
| REQ_OUT_01a1 | While `MIO_OUTSEL_p` is 0, the output enable of MIO pad `p` shall be 1. |
| REQ_OUT_01a2 | While `MIO_OUTSEL_p` is 0, the output data of MIO pad `p` shall be 0. |
| REQ_OUT_01b1 | While `MIO_OUTSEL_p` is 1, the output enable of MIO pad `p` shall be 1. |
| REQ_OUT_01b2 | While `MIO_OUTSEL_p` is 1, the output data of MIO pad `p` shall be 1. |
| REQ_OUT_01c1 | While `MIO_OUTSEL_p` is 2, MIO pad `p` shall be [high-Z](#terms-used-in-the-output-selection-requirements) with output enable 0. |
| REQ_OUT_01c2 | While `MIO_OUTSEL_p` is 2, the output data of MIO pad `p` shall be 0. |
| REQ_OUT_01d1 | While `MIO_OUTSEL_p` is 3 + `k` and the selection is [permitted](#terms-used-in-the-output-selection-requirements), the output enable of MIO pad `p` shall equal that of peripheral output `k` (`periph_to_mio_oe_i[k]`). |
| REQ_OUT_01d2 | While `MIO_OUTSEL_p` is 3 + `k` and the selection is permitted, the output data of MIO pad `p` shall equal that of peripheral output `k` (`periph_to_mio_i[k]`). |
% if restricted_output_routes:
| REQ_OUT_01e1 | While `MIO_OUTSEL_p` is 3 + `k` and the selection is restricted, MIO pad `p` shall be high-Z with output enable 0. |
| REQ_OUT_01e2 | While `MIO_OUTSEL_p` is 3 + `k` and the selection is restricted, the output data of MIO pad `p` shall be 0. |
% endif
% if has_unused_outsel:
| REQ_OUT_01f1 *(RTL)* | While `MIO_OUTSEL_p` is greater than `NMioPeriphOut` + 2, MIO pad `p` shall be high-Z with output enable 0. |
| REQ_OUT_01f2 *(RTL)* | While `MIO_OUTSEL_p` is greater than `NMioPeriphOut` + 2, the output data of MIO pad `p` shall be 0. |
% endif

${"##"}# DIO pad outputs

% if secondary_usb_pads:
The secondary forwards USB data and output enables to the primary on the fixed DIO output lanes.
% endif
On the normal path, the primary routes data and output enable to the pad from the DIO lane while the pad is awake and from the [retention logic](#sleep-retention-requirements) while it is asleep.

| ID | Requirement |
| --- | --- |
| REQ_OUT_03a | While DIO pad `d` is awake and ${dio_route_partition} is powered and out of isolation, the pad's output enable shall equal `periph_to_dio_oe_i[d]` at that partition. |
| REQ_OUT_03b | While DIO pad `d` is awake and ${dio_route_partition} is powered and out of isolation, the pad's output data shall equal `periph_to_dio_i[d]` at that partition. |

${"##"}# Post-reset output selection

% if has_mio_output_defaults:
If a peripheral output names an MIO pad in its `default` entry under `pinmux` in the [top configuration][top-configuration], that output is the pad's **reset selection**.
`MIO_OUTSEL_p` resets to the encoding for that output.
A pad without a default has no reset selection, so its selector resets to high-Z.
% else:
The [top configuration][top-configuration] defines no MIO output reset selections, so every `MIO_OUTSEL_p` resets to the high-Z encoding.
% endif

During the [post-reset period](#post-reset-selection) of `MIO_OUTSEL_p`, these rules apply to MIO pads under [normal routing](#terms-used-in-the-output-selection-requirements).
% if topname == "earlgrey":
If the reset selection names a Main peripheral, the requirements for matching its output data and enable apply only while Main is powered and out of isolation.
% endif

| ID           | Requirement                                                                                      |
| ---          | ---                                                                                              |
% if has_mio_output_defaults:
| REQ_OUT_04a1 | MIO pad `p` with a [reset selection](#post-reset-output-selection) shall have the output enable of that selection. |
| REQ_OUT_04a2 | MIO pad `p` with a reset selection shall have the output data of that selection. |
% endif
| REQ_OUT_04b1 | MIO pad `p` with no reset selection shall be high-Z with output enable 0.                        |
| REQ_OUT_04b2 | The output data of MIO pad `p` with no reset selection shall be 0.                               |

${"##"} Pad attribute requirements

The settings available for attributes such as pull-up and drive strength depend on the pad type.
Software uses the field layout in [`MIO_PAD_ATTR`][register-mio-pad-attr] for MIO pads and the layout in [`DIO_PAD_ATTR`][register-dio-pad-attr] for DIO pads.

With [write any, read legal (WARL)][guide-pad-attributes] behavior, software can write any attribute value to either register while it is unlocked.
On read-back, the pinmux returns the stored value in supported bits and 0 in unsupported bits.

Testpoint: `pad_attr`.

${"##"}# Terms used in the pad attribute requirements

| Term | Meaning |
| --- | --- |
| **Supported bit** | An attribute bit set in the read-back mask that the pinmux reads from `attr_warl_o` of the pad's `prim_pad_attr` instance ([pinmux_part_primary.sv][pinmux-part-primary]). The mask can enable single bits of `slew_rate` and `drive_strength`. |
| **Read-back** | The attribute value that software reads: the stored setting, masked by the supported bits. The attribute registers are [hardware-external][reggen-type-rw-hwext], so the pinmux stores the setting outside the register block. |
| **Reset value** | The entry of the pad in `mio_pad_attr_resvals` or `dio_pad_attr_resvals` of the [pinmux configuration][pinmux-configuration]. A field the entry omits resets to 0. |

`attr_warl_o` identifies the supported attribute bits for pads from both the [generic pad library][prim-pad-attr] and a target library.
The attribute requirements still apply while a pad is [asleep](#terms-used-in-the-sleep-retention-requirements) because sleep retention affects only output data and enable.

${"##"}# Attribute outputs

The pinmux passes the supported settings from the [pad attribute registers][register-mio-pad-attr] to the pad wrapper.
For inversion and open-drain support by pad, see the [generic pad wrapper][theory-generic-pad-wrapper].

| Register field  | Meaning                                                            |
| ---             | ---                                                                |
| `virtual_od_en` | Enables virtual open drain.                                        |
| `od_en`         | Enables true open drain.                                           |
| `pull_en`       | Enables the pull resistor.                                         |
| `pull_select`   | Selects pull-down (0) or pull-up (1).                              |
| `keeper_en`     | Weakly holds the previous pad value when the output driver is off. |
| `schmitt_en`    | Enables the Schmitt trigger.                                       |
| `input_disable` | Disables the input driver.                                         |

% if has_pad_override:
These requirements apply while the pad is free of [overrides](#pad-overrides).
% endif

| ID | Requirement |
| --- | --- |
| REQ_ATTR_01a | `mio_attr_o[p].invert` shall equal the [read-back](#terms-used-in-the-pad-attribute-requirements) of `MIO_PAD_ATTR_p.invert`. |
| REQ_ATTR_01b | `mio_attr_o[p].virt_od_en` shall equal the read-back of `MIO_PAD_ATTR_p.virtual_od_en`. |
| REQ_ATTR_01c | `mio_attr_o[p].pull_en` shall equal the read-back of `MIO_PAD_ATTR_p.pull_en`. |
| REQ_ATTR_01d | `mio_attr_o[p].pull_select` shall equal the read-back of `MIO_PAD_ATTR_p.pull_select`. |
| REQ_ATTR_01e | `mio_attr_o[p].keep_en` shall equal the read-back of `MIO_PAD_ATTR_p.keeper_en`. |
| REQ_ATTR_01f | `mio_attr_o[p].schmitt_en` shall equal the read-back of `MIO_PAD_ATTR_p.schmitt_en`. |
| REQ_ATTR_01g | `mio_attr_o[p].od_en` shall equal the read-back of `MIO_PAD_ATTR_p.od_en`. |
| REQ_ATTR_01h | `mio_attr_o[p].input_disable` shall equal the read-back of `MIO_PAD_ATTR_p.input_disable`. |
| REQ_ATTR_01i | `mio_attr_o[p].slew_rate` shall equal the read-back of `MIO_PAD_ATTR_p.slew_rate`. |
| REQ_ATTR_01j | `mio_attr_o[p].drive_strength` shall equal the read-back of `MIO_PAD_ATTR_p.drive_strength`. |
| REQ_ATTR_02a | `dio_attr_o[d].invert` shall equal the read-back of `DIO_PAD_ATTR_d.invert`. |
| REQ_ATTR_02b | `dio_attr_o[d].virt_od_en` shall equal the read-back of `DIO_PAD_ATTR_d.virtual_od_en`. |
| REQ_ATTR_02c | `dio_attr_o[d].pull_en` shall equal the read-back of `DIO_PAD_ATTR_d.pull_en`. |
| REQ_ATTR_02d | `dio_attr_o[d].pull_select` shall equal the read-back of `DIO_PAD_ATTR_d.pull_select`. |
| REQ_ATTR_02e | `dio_attr_o[d].keep_en` shall equal the read-back of `DIO_PAD_ATTR_d.keeper_en`. |
| REQ_ATTR_02f | `dio_attr_o[d].schmitt_en` shall equal the read-back of `DIO_PAD_ATTR_d.schmitt_en`. |
| REQ_ATTR_02g | `dio_attr_o[d].od_en` shall equal the read-back of `DIO_PAD_ATTR_d.od_en`. |
| REQ_ATTR_02h | `dio_attr_o[d].input_disable` shall equal the read-back of `DIO_PAD_ATTR_d.input_disable`. |
| REQ_ATTR_02i | `dio_attr_o[d].slew_rate` shall equal the read-back of `DIO_PAD_ATTR_d.slew_rate`. |
| REQ_ATTR_02j | `dio_attr_o[d].drive_strength` shall equal the read-back of `DIO_PAD_ATTR_d.drive_strength`. |

${"##"}# Read-back

| ID | Requirement |
| --- | --- |
| REQ_ATTR_03a | A successful software read of a pad's attribute register shall return 0 in every unsupported bit. |
| REQ_ATTR_03b | A successful software read of a pad's attribute register shall return the configured reset value in supported bits during the [post-reset period](#post-reset-selection). After that period, the supported bits shall report the most recent [accepted write](#register-updates). |

${"##"}# Reset value

| ID | Requirement |
| --- | --- |
| REQ_ATTR_04a | During the [post-reset period](#post-reset-selection) of a pad's attribute register, the pad's attribute output shall equal the configured reset value in every supported bit. |
| REQ_ATTR_04b | During the [post-reset period](#post-reset-selection) of a pad's attribute register, the pad's attribute output shall be 0 in every unsupported bit. |

${"##"} Sleep retention requirements

Each pad has a sleep enable (`MIO_PAD_SLEEP_EN_p` or `DIO_PAD_SLEEP_EN_d`) and a mode (`MIO_PAD_SLEEP_MODE_p` or `DIO_PAD_SLEEP_MODE_d`).
When the power manager signals [sleep entry](#terms-used-in-the-sleep-retention-requirements) on `sleep_en_i`, the mode selects output data and enable for each pad with sleep enabled.

An [accepted write](#register-updates) of 0 clears the [sleep status bit](#terms-used-in-the-sleep-retention-requirements) in the next cycle, even while the pad's sleep configuration is locked.
The retention logic then takes its output data and enable from output selection.

Testpoints: `sleep_retention`, `reset_state`.

${"##"}# Terms used in the sleep retention requirements

| Term | Meaning |
| --- | --- |
| **Status bit** | The bit for a pad in the [sleep status registers][register]. An enabled sleep entry sets the bit in the next cycle. An [accepted write](#register-updates) of 0 clears it in the next cycle, even when both events occur together. |
| **Asleep**, **awake** | A pad is asleep while its status bit is 1 and awake while it is 0. |
| **Sleep entry** | A rising edge of `sleep_en_i` on `clk_i`. |
| **Enabled sleep entry** | A sleep entry while the pad's sleep enable is 1. |
| **Entry cycle** | For an asleep pad, the cycle of its most recent enabled sleep entry. |
% if enable_strap_sampling:
| **Retention output** | The data and enable that the retention logic passes to the [JTAG override](#terms-used-in-the-tap-selection-requirements). They come from [output selection](#output-selection-requirements) while the pad is awake and from the retention registers ([Retention Logic][theory-retention-logic]) while it is asleep. |
% else:
| **Retention output** | The data and enable from the retention logic. They come from [output selection](#output-selection-requirements) while the pad is awake and from the retention registers ([Retention Logic][theory-retention-logic]) while it is asleep. |
% endif
| **Entry mode** | The sleep mode of an asleep pad in its entry cycle, which selects the retention output ([Sleep modes](#sleep-modes)). |
| **Retained** | A pad is retained while it is asleep${" and is not an [overridden pad](#terms-used-in-the-tap-selection-requirements)" if enable_strap_sampling else ""}. |

Use `MIO_PAD_SLEEP_STATUS` for an MIO pad and `DIO_PAD_SLEEP_STATUS` for a DIO pad.
With one register, the pad index is the bit index.
When the status registers have multiple banks, divide the pad index by 32 to select the bank.
The remainder is the bit index.

${"##"}## Sleep modes

The sleep mode is the `OUT` field of `MIO_PAD_SLEEP_MODE` or `DIO_PAD_SLEEP_MODE`.

| Entry mode     | Retention output while asleep                                                  |
| ---            | ---                                                                            |
| `Tie-Low` (0)  | Data 0, enable 1                                                               |
| `Tie-High` (1) | Data 1, enable 1                                                               |
| `High-Z` (2)   | Data 0, enable 0                                                               |
| `Keep` (3)     | Data and enable in the entry cycle from the retention output                   |

${"##"}# Setting the status bit

| ID | Requirement |
| --- | --- |
| REQ_SLP_01 | At each [enabled sleep entry](#terms-used-in-the-sleep-retention-requirements) of a pad, its [status bit](#terms-used-in-the-sleep-retention-requirements) shall become 1 in the next cycle, unless an [accepted write](#register-updates) of 0 to the bit occurs in the same cycle ([REQ_SLP_06](#clearing-the-status-bit)). |
| REQ_SLP_02 | A status bit shall change from 0 to 1 only in the cycle after an enabled sleep entry of its pad. |

${"##"}# Output while retained

These requirements hold while a pad is [retained](#terms-used-in-the-sleep-retention-requirements)${" and its [boundary scan bypass](#boundary-scan-bypass-requirements) is disabled" if enable_boundary_scan_bypass else ""}.

| ID | Requirement |
| --- | --- |
| REQ_SLP_03a1 | With [entry mode](#terms-used-in-the-sleep-retention-requirements) `Tie-Low`, the pad's [output enable](#terms-used-in-the-output-selection-requirements) shall be 1. |
| REQ_SLP_03a2 | With entry mode `Tie-Low`, the pad's [output data](#terms-used-in-the-output-selection-requirements) shall be 0. |
| REQ_SLP_03b1 | With entry mode `Tie-High`, the pad's output enable shall be 1. |
| REQ_SLP_03b2 | With entry mode `Tie-High`, the pad's output data shall be 1. |
| REQ_SLP_03c1 | With entry mode `High-Z`, the pad's output enable shall be 0. |
| REQ_SLP_03c2 | With entry mode `High-Z`, the pad's output data shall be 0. |
| REQ_SLP_03d1 | With entry mode `Keep`, the pad's output enable shall equal that of the [retention output](#terms-used-in-the-sleep-retention-requirements) in the [entry cycle](#terms-used-in-the-sleep-retention-requirements)${", regardless of whether a TAP is enabled in that cycle" if enable_strap_sampling else ""}. |
| REQ_SLP_03d2 | With entry mode `Keep`, the pad's output data shall equal that of the retention output in the entry cycle${", regardless of whether a TAP is enabled in that cycle" if enable_strap_sampling else ""}. |

${"##"}# Clearing the status bit

| ID | Requirement |
| --- | --- |
| REQ_SLP_05a | A [status bit](#terms-used-in-the-sleep-retention-requirements) that is 1 shall stay 1 until an [accepted write](#register-updates) of 0 to it or a reset that asserts `rst_ni`, regardless of `sleep_en_i` and of the pad's sleep enable. |
| REQ_SLP_05b | An accepted write of 0 to a status bit shall make the bit 0 in the next cycle. |
| REQ_SLP_06 | If an accepted write of 0 to a pad's status bit occurs in the cycle of its enabled sleep entry, the bit shall be 0 in the next cycle. |

${"##"}# Sleep mode writes while retained

| ID | Requirement |
| --- | --- |
| REQ_SLP_07a | While a pad stays retained${" and its [boundary scan bypass](#boundary-scan-bypass-requirements) stays disabled" if enable_boundary_scan_bypass else ""}, a [software write](#register-updates) to its sleep mode shall not change its [output enable](#terms-used-in-the-output-selection-requirements) before the `clk_i` cycle after its next [enabled sleep entry](#terms-used-in-the-sleep-retention-requirements). |
| REQ_SLP_07b | While a pad stays retained${" and its [boundary scan bypass](#boundary-scan-bypass-requirements) stays disabled" if enable_boundary_scan_bypass else ""}, a [software write](#register-updates) to its sleep mode shall not change its [output data](#terms-used-in-the-output-selection-requirements) before the `clk_i` cycle after its next [enabled sleep entry](#terms-used-in-the-sleep-retention-requirements). |

${"##"} Register block and bus requirements

Software reads and writes the primary partition's registers through one TL-UL device interface (`tl_i`, `tl_o`).
To implement [`BUS.INTEGRITY`](#security-countermeasures) from the [register description][register-description], the register block checks the integrity codes on incoming commands and data and adds codes to its responses.
"TileLink 1.9.3" refers to the SiFive TileLink Specification, version 1.9.3.

Testpoints: `register_block`, `tlul_bus`, `alert`, `reset_state`, `sleep_retention`, `wakeup_cause`, `wakeup_sync`.
The `sleep_retention`, `wakeup_cause` and `wakeup_sync` testpoints also check register updates.

${"##"}# Register updates

| Term | Meaning |
| --- | --- |
| **Software write** | A write that arrives through TL-UL. |
| **Hardware write** | A write that comes from the pinmux logic. Software and hardware writes can both update `WKUP_CAUSE`. |
| **Accepted write** | A software write is accepted on the TL-UL A-channel handshake if the target register is [unlocked](#terms-used-in-the-register-lock-requirements) on that edge and the matching response reports no error. |

A software write changes a register or starts an alert test only if it is an accepted write.

${"##"}# Terms used in the register block and bus requirements

| Term | Meaning |
| --- | --- |
| **Failed request** | A request whose command or data integrity code differs from the recomputed code. The command code covers `a_user.instr_type`, `a_address`, `a_opcode` and `a_mask`. The data code covers `a_data`, even on reads (*RTL*). |
| **Alert event** | One full handshake between the alert sender on `alert_tx_o` and the alert handler, which acknowledges on the pair (`ack_p`, `ack_n`) of `alert_rx_i`. The handler sends pings on the other pair (`ping_p`, `ping_n`) of that port. |
| **Idle** | The alert sender is idle outside a handshake and its two `clk_i` pause cycles. |
| **Alert testing** | Enabled after each reset that asserts `rst_ni`. An [accepted write](#register-updates) of 0 to `ALERT_TEST.regwen` disables it until the next such reset. |
| **Alert test** | An accepted write of 1 to `ALERT_TEST.fatal_fault` while alert testing is enabled. |
| **Pending alert test** | An alert test becomes pending in the next cycle unless it arrives in the final cycle of a handshake for a fatal alert or alert test. It stays pending until such a handshake completes or `rst_ni` asserts. A pending test survives completion of a ping response. |
| **Fatal alert** | A fatal alert is pending from the cycle that follows its cause until the next reset that asserts `rst_ni`. A failed request or the register block's write-enable error (`reg_we_err`) causes a fatal alert. |

The alert time bound runs from the event that causes the alert through completion of the handshake.
It includes the time to synchronize the alert and acknowledgment pairs ([prim_alert_sender.sv][prim-alert-sender]).

${"##"}# Register fields

| ID | Requirement |
| --- | --- |
| REQ_REG_01a | After a reset that asserts `rst_ni` and `rst_aon_ni`, each stored register field shall equal its reset value in the register description. |
| REQ_REG_01b1 | Each stored register field targeted by an [accepted write](#register-updates) shall take the value its access type specifies for that write when no [hardware write](#register-updates) targets the field in the same cycle. |
| REQ_REG_01b2 | An [accepted write](#register-updates) to a field with an [AON copy](#terms-used-in-the-wakeup-requirements) shall reach the copy within a bounded number of `clk_aon_i` cycles. This bound applies while both clocks run and neither `rst_ni` nor `rst_aon_ni` interrupts the transfer. |
| REQ_REG_01b3 | When an [accepted write](#register-updates) reaches a field's [AON copy](#terms-used-in-the-wakeup-requirements), the copy's value on that edge shall follow the field's access type and its update priority for a simultaneous [hardware write](#register-updates). |
| REQ_REG_01b4 | When an [accepted write](#register-updates) and a [hardware write](#register-updates) reach the same stored field on the same update edge, the field shall take the value set by its access type and update priority. For a field with an [AON copy](#terms-used-in-the-wakeup-requirements), the update edge is the edge on which both writes reach the AON copy. |
| REQ_REG_01c | A successful software read shall return the value specified by each field's access type. |
| REQ_REG_01d | While the primary's `rst_ni` stays deasserted, each stored field in its `clk_i` domain shall keep its value when ${"`rst_sys_ni` or " if enable_strap_sampling else ""}`rst_aon_ni` asserts, unless an accepted write or a hardware write changes the field. |
|  | The [detector enable, configuration and threshold registers](#terms-used-in-the-wakeup-requirements) and `WKUP_CAUSE` have AON copies. `WKUP_DETECTOR_PADSEL_w` and the other registers use `clk_i`. |

${"##"}# TL-UL responses

| ID | Requirement |
| --- | --- |
| REQ_BUS_01a | The pinmux shall answer each request that completes its A-channel handshake (`a_valid` and `a_ready` both 1) with exactly one response. |
| REQ_BUS_01c | Every response to a request that completed its A-channel handshake shall follow the TL-UL device rules. |
| REQ_BUS_01d | Every response to a request that completed its A-channel handshake shall carry the source ID of that request. |
| REQ_BUS_02a *(RTL)* | A request shall receive an error response only if it is a [failed request](#terms-used-in-the-register-block-and-bus-requirements) or meets one of the [error conditions](#error-conditions). |
| REQ_BUS_02b *(RTL)* | For a `PutPartialData` request with a noncontiguous byte mask, the pinmux shall return a successful response if the mask covers the target register's required byte lanes, the request passes its integrity checks, and none of the [error conditions](#error-conditions) applies. |
| REQ_BUS_03a | Every response shall carry the integrity code of its opcode, size and error bit in `d_user.rsp_intg`, computed with the TL-UL response integrity function. |
| REQ_BUS_03b | Every response shall carry the integrity code of its data in `d_user.data_intg`, computed with the TL-UL data integrity function. |
| REQ_BUS_04 | A failed request that completes its A-channel handshake shall receive an error response. |
| REQ_BUS_05 | A write that is a [failed request](#terms-used-in-the-register-block-and-bus-requirements) shall cause no software update of any register. |

${"##"}# Fatal alert

% if topname == "englishbreakfast":
The [English Breakfast top][english-breakfast-top] ties the pinmux's alert receiver input to its idle value.
The [FPV plan][environment-assumptions] models the alert peer at the pinmux ports, where these requirements apply under the alert handshake assumptions.

% endif
| ID | Requirement |
| --- | --- |
| REQ_BUS_06a *(RTL)* | Under the [alert handshake assumptions][environment-assumptions] while `rst_ni` stays deasserted, a [failed request](#terms-used-in-the-register-block-and-bus-requirements) shall cause a `fatal_fault` [alert event](#terms-used-in-the-register-block-and-bus-requirements) on `alert_tx_o` within a bounded number of `clk_i` cycles. The bound starts in the request's first cycle with `a_valid` at 1, even if its A-channel handshake never completes. |
| REQ_BUS_06b | The pinmux shall repeat the `fatal_fault` [alert event](#terms-used-in-the-register-block-and-bus-requirements) caused by a [failed request](#terms-used-in-the-register-block-and-bus-requirements) until `rst_ni` is asserted. |
| REQ_BUS_07a1 | While `rst_ni` stays deasserted, the sender shall respond to each [alert test](#terms-used-in-the-register-block-and-bus-requirements) received while [idle](#terms-used-in-the-register-block-and-bus-requirements) with an alert event on `alert_tx_o` within a bounded number of `clk_i` cycles. |
| REQ_BUS_07a2 | From the last reset that asserts `rst_ni`, the number of alert events caused by alert tests shall never exceed the number of alert tests. |
| REQ_BUS_07b | While [alert testing](#terms-used-in-the-register-block-and-bus-requirements) is disabled, a software write of 1 to `ALERT_TEST.fatal_fault` that is not a [failed request](#terms-used-in-the-register-block-and-bus-requirements) shall cause no alert event. |
| REQ_BUS_08 | While `rst_ni` stays deasserted, the pinmux shall answer each ping on `alert_rx_i` with exactly one alert event on `alert_tx_o` within a bounded number of `clk_i` cycles, unless the alert sender gives a new or [pending](#terms-used-in-the-register-block-and-bus-requirements) fatal alert or alert test priority over that ping. |
| REQ_BUS_09 | The pinmux shall send an alert event on `alert_tx_o` only in response to a failed request, an alert test, a ping from the alert handler or the register block's write-enable error `reg_we_err`. |

${"##"}# Error conditions

These rules apply after a request passes its [integrity checks](#terms-used-in-the-register-block-and-bus-requirements) and completes its A-channel handshake.
An invalid operation, address, size, byte mask or instruction type can still cause an error response.

The register block decodes `BlockAw` address bits, with the low two selecting byte lanes.
[pinmux_reg_pkg.sv][pinmux-reg-pkg] defines `BlockAw` and the register offsets.

| ID | Requirement |
| --- | --- |
| REQ_BUS_10a | A request whose `a_opcode` is neither a read (`Get`) nor a write (`PutFullData` or `PutPartialData`) shall receive an error response. |
| REQ_BUS_10b1 | The pinmux shall report an error if `a_size` is greater than 2 or if `a_address` is misaligned for a transfer of 2 to the power of `a_size` bytes. |
| REQ_BUS_10b2 | A request shall receive an error response when a bit in `a_mask` is set for a byte that the address and size do not select. |
| REQ_BUS_10b3 | A `PutFullData` request shall receive an error response when a bit in `a_mask` is 0 for a byte selected by the address and size. |
| REQ_BUS_10c | A write of 8 or 16 bits to an address that is not aligned to a four-byte word shall receive an error response. |
| REQ_BUS_10d *(RTL)* | A write shall receive an error response if any `a_mask` bit is 0 from byte 0 through the byte that contains the target register's highest field bit. |
| REQ_BUS_10e | A request whose address bits [`BlockAw` ${chr(0x2212)} 1:2] select a word at which no register is mapped shall receive an error response. |
| REQ_BUS_10f *(RTL)* | A request whose `a_user.instr_type` is not [`MuBi4False`](#life-cycle-control-values), the value for a data read or write, shall receive an error response. |
| REQ_BUS_10g | The register block shall select the register word from address bits [`BlockAw` ${chr(0x2212)} 1:2], regardless of the higher address bits. |

${"##"}# Writes with an error response

| ID | Requirement |
| --- | --- |
| REQ_BUS_11 | A write that is not a [failed request](#terms-used-in-the-register-block-and-bus-requirements) and receives an error response shall cause no software update of any register. |

${"##"} Register lock requirements

Software blocks further writes to a protected configuration register by clearing its register write enable (REGWEN).
The primary clocks each REGWEN with [`clk_i`](#clock-and-reset-domains) and resets it with `rst_ni`.

Testpoints: `register_block`, `regwen`, `reset_state`.

${"##"}# Terms used in the register lock requirements

| Term | Meaning |
| --- | --- |
| **REGWEN** | The `*_REGWEN` register that protects a register. `WKUP_CAUSE` has no REGWEN. The separate `regwen` field in `ALERT_TEST` controls [alert testing](#terms-used-in-the-register-block-and-bus-requirements). |
| **Unlocked**, **locked down** | A register is locked down while the `EN` bit of its REGWEN is 0, and unlocked otherwise or if it has no REGWEN. |

${"##"}## Protected registers

| REGWEN | Protects |
| --- | --- |
| `MIO_PERIPH_INSEL_REGWEN_n` | `MIO_PERIPH_INSEL_n` |
| `MIO_OUTSEL_REGWEN_p` | `MIO_OUTSEL_p` |
| `MIO_PAD_ATTR_REGWEN_p`, `DIO_PAD_ATTR_REGWEN_d` | The attribute register of the pad |
| `MIO_PAD_SLEEP_REGWEN_p`, `DIO_PAD_SLEEP_REGWEN_d` | The sleep enable and sleep mode of the pad |
| `WKUP_DETECTOR_REGWEN_w` | `WKUP_DETECTOR_EN_w`, `WKUP_DETECTOR_w`, `WKUP_DETECTOR_CNT_TH_w`, `WKUP_DETECTOR_PADSEL_w` |

${"##"}# REGWENs

| ID | Requirement |
| --- | --- |
| REQ_LOCK_01a | After a reset that asserts `rst_ni`, the `EN` bit of every REGWEN shall be 1. |
| REQ_LOCK_01b | An [accepted write](#register-updates) of 0 to a REGWEN's `EN` bit shall lock down its protected registers until the next reset that asserts `rst_ni`. |
| REQ_LOCK_01c | A [software write](#register-updates) of 1 to a REGWEN whose `EN` bit is 0 shall leave that bit at 0. |

${"##"}# Locked-down registers

| ID | Requirement |
| --- | --- |
| REQ_LOCK_02 | A [software write](#register-updates) shall leave its target register unchanged while that register is [locked down](#terms-used-in-the-register-lock-requirements). |
| REQ_LOCK_03a | While a pad's attribute register is locked down, its attribute output shall stay constant despite [software writes](#register-updates) to the register. |
| REQ_LOCK_03b | While a pad's attribute register is locked down, its [read-back](#terms-used-in-the-pad-attribute-requirements) shall stay constant regardless of [software writes](#register-updates) to that register. |

<%\
restricted_wakeup_pads = not (all(mio_pad_wakeup) and all(dio_pad_wakeup))
# Chip wrappers assign SPI_DEV_CLK to these banks.
scan_clock_bank = {"earlgrey": "MIO", "englishbreakfast": "DIO"}.get(topname)
has_scan_clock_target = scan_clock_bank is not None

# Pad attributes and wakeup flags share the same index order.
mio_scan_clock_can_wake = scan_clock_bank == "MIO" and any(
    pad == "SPI_DEV_CLK" and enabled
    for (pad, _), enabled in zip(mio_pad_attr_resvals, mio_pad_wakeup)
)
dio_scan_clock_can_wake = scan_clock_bank == "DIO" and any(
    pad == "SPI_DEV_CLK" and enabled
    for (pad, _), enabled in zip(dio_pad_attr_resvals, dio_pad_wakeup)
)
scan_clock_can_wake = mio_scan_clock_can_wake or dio_scan_clock_can_wake

scan_clock_exception = " unless [REQ_WKUP_23](#the-watched-signal) applies"
%>\
${"##"} Wakeup detector requirements

Each of the `NWkupDetect` detectors watches a pad input or a constant through a synchronizer and an optional filter.
While enabled, a detector writes 1 to its [cause bit](#terms-used-in-the-wakeup-requirements) on the programmed edge or after the programmed level holds for the required number of cycles.

The detectors count in `clk_aon_i` cycles and use `rst_aon_ni` for reset.
They read `WKUP_DETECTOR_PADSEL` directly from the `clk_i` domain and use [AON copies](#terms-used-in-the-wakeup-requirements) of the enable, configuration, threshold and cause registers.

Sampling and detection rules apply from reset release.
The [checker timing][checker-timing] allows startup time for watched-pad comparisons.

Testpoints: `wakeup_detect`, `wakeup_cause`, `wakeup_sync`.

${"##"}# Terms used in the wakeup requirements

| Term | Meaning |
| --- | --- |
| **Wakeup-capable pad** | An MIO pad or DIO channel marked as capable in `mio_pad_wakeup` or `dio_pad_wakeup` in the [pinmux configuration][pinmux-configuration]. |
| **Watched signal** | The pad input or constant selected by `MIODIO` and `PADSEL`. The signal is constant 0 as specified by [REQ_WKUP_03](#the-watched-signal)\
% if restricted_wakeup_pads:
, [REQ_WKUP_21](#the-watched-signal)\
% endif
% if has_scan_clock_target:
, [REQ_WKUP_23](#the-watched-signal)\
% endif
. |
| **Forwarded value** | The value the pattern matcher receives. It comes from the filter when `FILTER` is on and from the two-flop synchronizer when `FILTER` is off ([pinmux_wkup.sv][pinmux-wkup], `.AsyncOn(1)`). |
| **Enabled cycle** | A cycle in which the AON copy of the detector's enable is 1. |
| **Detection conditions** | The detector's AON enable is 1. The AON copies of `MODE` and `CNT_TH` remain at the values they held when that enable became 1. These requirements also apply while `clk_i` is stopped and regardless of `sleep_en_i`. The plan [assumes][environment-assumptions] that software disables a detector before it changes `MODE` or `CNT_TH`. |
| **Cause bit** | Detector `w` uses bit `w` of `WKUP_CAUSE`. A **software clear** is an [accepted write](#register-updates) of 0 to it. |
| **Detector registers with AON copies** | `WKUP_DETECTOR_EN_w`, `WKUP_DETECTOR_w` and `WKUP_DETECTOR_CNT_TH_w`, which `WKUP_DETECTOR_REGWEN_w` [protects](#protected-registers). |
| **AON copy** | The detectors and wakeup request logic use the `clk_aon_i` copy of a detector register or of `WKUP_CAUSE`. Software reads the `clk_i` copies. |

${"##"}## Detector fields

The fields belong to [`WKUP_DETECTOR`][register-wkup-detector] and [`WKUP_DETECTOR_CNT_TH`][register-wkup-detector-cnt-th].

| Field | Value | Meaning |
| --- | --- | --- |
| `MIODIO` | `MIO` (0) | `WKUP_DETECTOR_PADSEL.SEL` (`PADSEL`) selects constant 0 (0), constant 1 (1) or MIO pad `p` (2 + `p`). |
| `MIODIO` | `DIO` (1) | `PADSEL` = `d` selects DIO pad `d`. |
| `MODE` | `Posedge` (0), `Negedge` (1), `Edge` (2) | Detect a rise, a fall, or either edge of the forwarded value, respectively. |
| `MODE` | `TimedHigh` (3), `TimedLow` (4) | Detect a forwarded value of 1 or 0, respectively, held for `CNT_TH` enabled cycles. With `CNT_TH` at least 1 and the [detection conditions](#terms-used-in-the-wakeup-requirements) met, the detector makes the [hardware write](#register-updates) in the cycle when the registered count reaches `CNT_TH`. For `CNT_TH` = 0, see [REQ_WKUP_22](#the-timed-modes). |
| `FILTER` | off (0), on (1) | Setting `FILTER` to 0 bypasses the filter. With `FILTER` set to 1, the filter passes a new value only after four consecutive equal samples. |
| `WKUP_DETECTOR_CNT_TH.TH` (`CNT_TH`) | 0 to ${(1 << wkup_cnt_width) - 1} | A threshold of ${wkup_cnt_width} bits (`WkupCntWidth`), measured in enabled cycles. |

${"##"}# The watched signal

| ID | Requirement |
| --- | --- |
| REQ_WKUP_01a | Detector `w` shall watch [wakeup-capable](#terms-used-in-the-wakeup-requirements) MIO pad `p` when `MIODIO` is `MIO` and `PADSEL` is 2 + `p`, regardless of `sleep_en_i`${scan_clock_exception if mio_scan_clock_can_wake else ""}. |
| REQ_WKUP_01b | With `MIODIO` set to `MIO`, detector `w` shall watch constant 0 for `PADSEL` = 0 and constant 1 for `PADSEL` = 1. |
% if enable_strap_sampling:
| REQ_WKUP_01c | A wakeup detector that selects a [wakeup-capable](#terms-used-in-the-wakeup-requirements) JTAG pad shall watch the pad input, regardless of the [JTAG override](#terms-used-in-the-tap-selection-requirements)${scan_clock_exception if scan_clock_can_wake else ""}. |
% endif
| REQ_WKUP_02 | Detector `w` shall watch [wakeup-capable](#terms-used-in-the-wakeup-requirements) DIO channel `d` when `MIODIO` is `DIO` and `PADSEL` is `d`, regardless of `sleep_en_i`${scan_clock_exception if dio_scan_clock_can_wake else ""}. |
| REQ_WKUP_03 | Detector `w` shall watch constant 0 if `PADSEL` is greater than `NMioPads` + 1 in `MIO` mode or at least `NDioPads` in `DIO` mode, as selected by `MIODIO`. |
% if restricted_wakeup_pads:
| REQ_WKUP_21 | If `MIODIO` and `PADSEL` select an in-range pad or DIO channel outside the [wakeup list](#terms-used-in-the-wakeup-requirements), detector `w` shall watch constant 0. |
% endif
% if has_scan_clock_target:
| REQ_WKUP_23 | In scan mode (`scanmode_i` set to [`MuBi4True`](#life-cycle-control-values)), a wakeup detector that selects the [scan clock pad](#configuration-and-notation) shall watch a constant 0. |
% endif

% if has_scan_clock_target and not scan_clock_can_wake:
The wakeup list excludes the scan clock pad, so [REQ_WKUP_21](#the-watched-signal) already gives a detector input of 0 with scan mode on or off.
The detector input cannot show whether the scan gate also forced it low.
% endif
% if topname == "englishbreakfast":

[REQ_WKUP_23](#the-watched-signal) applies to the IP with the Verilator target configuration.
Both English Breakfast chip wrappers receive a constant `MuBi4False` for scan mode from the [analog sensor top (AST)][english-breakfast-ast-aon].
% endif

${"##"}# The forwarded value

| ID | Requirement |
| --- | --- |
| REQ_WKUP_04 *(RTL)* | While the [AON copy](#terms-used-in-the-wakeup-requirements) of `FILTER` is off, detector `w` shall forward its [watched signal](#terms-used-in-the-wakeup-requirements) with a fixed, bounded delay in `clk_aon_i` cycles. The [forwarded value](#terms-used-in-the-wakeup-requirements) shall follow this rule within a bounded number of `clk_aon_i` cycles after `rst_aon_ni` is deasserted. |
| REQ_WKUP_05a | When the [AON copy](#terms-used-in-the-wakeup-requirements) of `FILTER` turns on, detector `w` shall forward the stored filter value. |
| REQ_WKUP_05b | While the [AON copy](#terms-used-in-the-wakeup-requirements) of `FILTER` remains on, detector `w` shall forward a new level when four consecutive synchronized samples agree on it. Until then it shall keep forwarding its current level. |
| REQ_WKUP_05d *(RTL)* | Detector `w` shall store 0 in the filter after `rst_aon_ni` is asserted. It shall store the synchronized watched value when four consecutive samples agree. |
| REQ_WKUP_13a | In each [enabled cycle](#terms-used-in-the-wakeup-requirements), detector `w` shall feed its pattern matcher from the filter when the AON copy of `FILTER` is on and from the two-flop synchronizer when it is off. |
| REQ_WKUP_13b *(RTL)* | Detector `w`'s synchronizer and filter shall sample on every `clk_aon_i` cycle outside reset, even while the detector is disabled. |
| REQ_WKUP_13c *(RTL)* | With `rst_aon_ni` deasserted, detector `w` shall store the forwarded value at each rising edge of `clk_aon_i`, even while disabled. In the [edge modes](#the-edge-modes), it shall count a change from the last disabled cycle to the first enabled cycle as a rise or fall if AON reset stays deasserted across both cycles. |

${"##"}# The edge modes

| ID | Requirement |
| --- | --- |
| REQ_WKUP_06 | With `MODE` set to `Posedge` and the [detection conditions](#terms-used-in-the-wakeup-requirements) met, detector `w` shall [write](#register-updates) 1 to its cause bit once per rise of its forwarded value, and at no other time. It shall make the hardware write within a bounded number of `clk_aon_i` cycles after the rise. |
| REQ_WKUP_07 | With `MODE` set to `Negedge` and the [detection conditions](#terms-used-in-the-wakeup-requirements) met, detector `w` shall [write](#register-updates) 1 to its cause bit once per fall of its forwarded value, and at no other time. It shall make the hardware write within a bounded number of `clk_aon_i` cycles after the fall. |
| REQ_WKUP_08 | With `MODE` set to `Edge` and the [detection conditions](#terms-used-in-the-wakeup-requirements) met, detector `w` shall [write](#register-updates) 1 to its cause bit once per change of its forwarded value, and at no other time. It shall make the hardware write within a bounded number of `clk_aon_i` cycles after the change. |
| REQ_WKUP_11 | Detector `w` shall use `Posedge` behavior for undefined `MODE` values (5, 6 or 7). |

${"##"}# The timed modes

% if restricted_wakeup_pads:
Selecting a pad outside the wakeup list sends a [constant 0](#the-watched-signal) to the synchronizer.
% endif
Under the [detection conditions](#terms-used-in-the-wakeup-requirements), a `TimedLow` detector with a positive threshold can set its cause bit once the forwarded value stays low for `CNT_TH` consecutive enabled cycles.

| ID | Requirement |
| --- | --- |
| REQ_WKUP_09a *(RTL)* | With `MODE` set to `TimedHigh` and `CNT_TH` at least 1, detector `w` shall make exactly one [hardware write](#register-updates) of 1 to its cause bit in the cycle after each completed run of `CNT_TH` consecutive [enabled cycles](#terms-used-in-the-wakeup-requirements) with a forwarded value of 1, and at no other time. This rule applies while the [detection conditions](#terms-used-in-the-wakeup-requirements) hold and `rst_aon_ni` stays deasserted through the write edge. |
|  | A change in the forwarded value during the write cycle shall leave the write in force. |
| REQ_WKUP_09d *(RTL)* | Under the [detection conditions](#terms-used-in-the-wakeup-requirements) with `MODE` set to `TimedHigh` and `CNT_TH` at least 1, the detector shall restart the count at 0 after each [hardware write](#register-updates) to the cause bit. The next run shall start after the write cycle. |
| REQ_WKUP_10a *(RTL)* | With `MODE` set to `TimedLow` and `CNT_TH` at least 1, detector `w` shall make exactly one [hardware write](#register-updates) of 1 to its cause bit in the cycle after each completed run of `CNT_TH` consecutive [enabled cycles](#terms-used-in-the-wakeup-requirements) with a forwarded value of 0, and at no other time. This rule applies while the [detection conditions](#terms-used-in-the-wakeup-requirements) hold and `rst_aon_ni` stays deasserted through the write edge. |
|  | A change in the forwarded value during the write cycle shall leave the write in force. |
| REQ_WKUP_10d *(RTL)* | Under the [detection conditions](#terms-used-in-the-wakeup-requirements) with `MODE` set to `TimedLow` and `CNT_TH` at least 1, the detector shall restart the count at 0 after each [hardware write](#register-updates) to the cause bit. The next run shall start after the write cycle. |
| REQ_WKUP_22 *(RTL)* | With `CNT_TH` set to 0 and `MODE` set to `TimedHigh` or `TimedLow`, detector `w` shall make a [hardware write](#register-updates) of 1 to its cause bit every cycle while the detection conditions hold, regardless of the forwarded value. |

${"##"}# The enable

| ID          | Requirement                                                                                      |
| ---         | ---                                                                                              |
| REQ_WKUP_12 | Detector `w` shall make no [hardware writes](#register-updates) to its cause bit while disabled. |

${"##"}# The cause bit

The cause bit follows the same rules regardless of detector mode, enable, watched signal or `sleep_en_i`.

| ID | Requirement |
| --- | --- |
| REQ_WKUP_14 | A [hardware write](#register-updates) of 1 from detector `w` shall set its [cause bit](#terms-used-in-the-wakeup-requirements) in the [AON copy](#terms-used-in-the-wakeup-requirements) of `WKUP_CAUSE` at the next `clk_aon_i` edge, unless a [software clear](#terms-used-in-the-wakeup-requirements) of the same bit reaches AON at that edge ([REQ_WKUP_17](#the-cause-bit)). |
|  | The cause bit shall become 1 at no other time. |
| REQ_WKUP_16a | A set cause bit shall stay set until a software clear reaches the bit in the AON copy of `WKUP_CAUSE` or `rst_aon_ni` is asserted. |
| REQ_WKUP_16b1 | A [software clear](#terms-used-in-the-wakeup-requirements) shall leave its [cause bit](#terms-used-in-the-wakeup-requirements) at 0 after the `clk_aon_i` edge on which it reaches the [AON copy](#terms-used-in-the-wakeup-requirements) of `WKUP_CAUSE`. |
| REQ_WKUP_16b2 | Asserting `rst_aon_ni` shall clear the [cause bit](#terms-used-in-the-wakeup-requirements) in the [AON copy](#terms-used-in-the-wakeup-requirements) of `WKUP_CAUSE`. |
| REQ_WKUP_17 | When a [hardware write](#register-updates) of 1 and a software clear of the same cause bit reach the AON copy of `WKUP_CAUSE` at the same `clk_aon_i` edge, the software clear shall win and the cause bit shall be 0 after the edge. |

${"##"}# The wakeup request

| ID | Requirement |
| --- | --- |
| REQ_WKUP_18 | `pin_wkup_req_o` shall be high exactly while any cause bit in the AON copy of `WKUP_CAUSE` is set, regardless of detector state or `sleep_en_i`. |

${"##"}# The AON copies

An enabled detector can keep watching its selected signal while `clk_i` is stopped.
Writes need both `clk_i` and `clk_aon_i` to cross into AON, so the [register transfer checks][clocks] keep both clocks running.
The [plan][out-of-scope] excludes stopped-clock runs.

For a wakeup register with an AON copy, a later access to the same register waits for a pending write to complete in AON.
Software can [read back `WKUP_CAUSE`][guide-wakeup-features] to check that the cause bit is 0.

| ID | Requirement |
| --- | --- |
| REQ_WKUP_19a1 | An [accepted write](#register-updates) to a detector's enable, configuration or threshold register shall reach its [AON copy](#terms-used-in-the-wakeup-requirements) within a bounded number of `clk_aon_i` cycles while both clocks run and neither `rst_ni` nor `rst_aon_ni` interrupts the transfer. |
| REQ_WKUP_19a2 | The [AON copy](#terms-used-in-the-wakeup-requirements) of a detector's enable, configuration or threshold register shall change only when an [accepted write](#register-updates) to that register reaches it or when `rst_aon_ni` resets it. |
| REQ_WKUP_19b1 | Each [software clear](#terms-used-in-the-wakeup-requirements) of a [cause bit](#terms-used-in-the-wakeup-requirements) shall reach the [AON copy](#terms-used-in-the-wakeup-requirements) of `WKUP_CAUSE` within a bounded number of `clk_aon_i` cycles while both clocks run and `rst_ni` and `rst_aon_ni` stay deasserted. |
| REQ_WKUP_19b2 | A [cause bit](#terms-used-in-the-wakeup-requirements) in the [AON copy](#terms-used-in-the-wakeup-requirements) of `WKUP_CAUSE` shall be cleared from the `clk_i` domain only by a [software clear](#terms-used-in-the-wakeup-requirements) of that bit. |
| REQ_WKUP_20 | If the register block accepts a write to `WKUP_DETECTOR_w` or `WKUP_DETECTOR_CNT_TH_w` before it accepts a write to `WKUP_DETECTOR_EN_w`, the earlier write shall reach its AON copy by the time the enable write reaches its own AON copy. |

% if enable_usb_wakeup:
${"##"} USB wakeup requirements

With `enable_usb_wakeup` set, the pinmux instantiates [`usbdev_aon_wake`][theory-usb-wakeup-detection-module] as `u_usbdev_aon_wake`.
On a suspend request from the USB device controller (usbdev), the module in the primary holds the pad pull-up enables and watches the USB data lines and bus-power sense.
    % if topname == "englishbreakfast":
The module can request wakeup while usbdev's clock is stopped if the primary stays powered with `clk_aon_i` running and `rst_aon_ni` deasserted.

The [CW305 wrapper][chip-englishbreakfast-cw305] and [Verilator wrapper][chip-englishbreakfast-verilator] set `UsbdevStub` to 1, so [usbdev][usbdev-rtl] holds its suspend request and wake acknowledge low.
These requirements apply at the pinmux IP boundary.
    % else:
This lets the module request wakeup in deep sleep, even when usbdev is off.
    % endif

Testpoints: `usb_wakeup_ports`, `usb_wakeup`.

${"##"}# Terms used in the USB wakeup requirements

| Term | Meaning |
| --- | --- |
| **Module** | The USB wakeup module `u_usbdev_aon_wake`. |
| **Active**, **inactive** | `usbdev_wake_detect_active_o` is 1 when the module is active and 0 when it is inactive. |
| **Suspend request** | A cycle with `usbdev_suspend_req_i` at 1. |
| **Wake acknowledge** | A cycle with `usbdev_wake_ack_i` at 1. |
| **Captured pull-ups** | The module synchronizes usbdev's two pull-up enables to `clk_aon_i` and holds their values from the suspend request that activates it. For the enables to settle, the plan assumes they are stable for four `clk_aon_i` cycles before that request ([Assumptions][environment-assumptions]). |
| **Idle** | Each bus line matches its pad pull-up enable. With one pull-up on, an attached, suspended bus holds the J state (pulled-up line high, other line low) while neither side drives it. The [FPV plan][environment-assumptions] assumes exactly one usbdev pull-up is on in each cycle of the pre-suspend stability window and in the cycle of the activating suspend request. |
| **Wake event** | An event the module records from a [condition](#wake-events) on D+, D- or bus-power sense (VBUS). |
| **Filtered condition** | The value of a decoded wake condition after a two-flop synchronizer and filter. The filter output drives the corresponding event register. |

${"##"}## Wake events

| Wake event   | Condition                                                                                   |
| ---          | ---                                                                                         |
| Bus-not-idle | The bus is not idle, as during resume signalling from the host                              |
| Bus reset    | D+ and D- are both low (SE0). If a pad pull-up is enabled, SE0 also counts as bus-not-idle. |
| Sense-lost   | VBUS is low                                                                                 |

The module activates when it samples a suspend request on a rising `clk_aon_i` edge.
Its synchronizers and filters keep running while it is inactive.
A condition that has already ended can still trigger a wake event if its filter output is high at activation.

A wake acknowledge returns the active module to the inactive state.
The module clears the wake event bits on the following `clk_aon_i` edge.

${"##"}## Module ports

| Pinmux port | Module signal | Role |
| --- | --- | --- |
| `usbdev_dppullup_en_i`, `usbdev_dnpullup_en_i` | `usbdev_dppullup_en_i`, `usbdev_dnpullup_en_i` | usbdev's pull-up enables for D+ and D- |
| `usbdev_suspend_req_i` | `suspend_req_aon_i` | Suspend request from usbdev |
| `usbdev_wake_ack_i` | `wake_ack_aon_i` | Wake acknowledge from usbdev |
| `usb_dppullup_en_o`, `usb_dnpullup_en_o` | `usb_dppullup_en_o`, `usb_dnpullup_en_o` | Pad pull-up enables, which drive the USB pull-ups |
| `usbdev_bus_not_idle_o` | `bus_not_idle_aon_o` | Bus-not-idle event |
| `usbdev_bus_reset_o` | `bus_reset_aon_o` | Bus reset event, to usbdev |
| `usbdev_sense_lost_o` | `sense_lost_aon_o` | Sense-lost event, to usbdev |
| `usbdev_wake_detect_active_o` | `wake_detect_active_aon_o` | Active state of the module, to usbdev |
| `usb_wkup_req_o` | `wake_req_aon_o` | Wakeup request, to the power manager |

<%\
usb_sense = next((port for port in mio_periph_ins if port["name"] == "usbdev_sense"), None)
shared_usb_sense = usb_sense is not None and usb_sense["partition"] == "both"
usb_sense_uses_zero_default = (
    usb_sense is not None and "default_pad" not in usb_sense and "default_const" not in usb_sense
)
%>\
${"##"}# Connections

    % if shared_usb_sense:
The [pinmux configuration][pinmux-configuration] assigns `usbdev_sense` to both partitions.
The primary mux feeds the USB wakeup module and the secondary mux feeds usbdev.
Software selects the source for both muxes with one `MIO_PERIPH_INSEL` register.
    % else:
The primary mux routes the selected VBUS sense signal to usbdev and the USB wakeup module.
    % endif
    % if usb_sense_uses_zero_default:

Without a reset default in the top configuration, the `usbdev_sense` selector uses constant 0 during the [post-reset period](#post-reset-selection).
    % endif

| ID | Requirement |
| --- | --- |
| REQ_USB_01 | In every cycle, each module input in the [port table](#module-ports) shall match its corresponding Pinmux input. |
| REQ_USB_02 | In every cycle, each Pinmux output in the [port table](#module-ports) shall match its corresponding module output. |
| REQ_USB_04 | The module shall use `clk_aon_i` as its clock and `rst_aon_ni` as its reset. |
| REQ_USB_05a | In every cycle, the USB wakeup module's D+ and D${chr(0x2212)} inputs shall match the corresponding [USB pad](#configuration-and-notation) inputs. |
    % if shared_usb_sense:
| REQ_USB_05b | The primary mux shall route the USB sense value selected by `MIO_PERIPH_INSEL` to the USB wakeup module's VBUS input. While the secondary partition is powered and out of isolation, its mux shall route the USB sense value selected by the same register to usbdev's `sense` input. Both muxes shall apply the [input selection rules](#input-selection-requirements), including during the selector's [post-reset period](#post-reset-selection). |
    % else:
| REQ_USB_05b | The primary mux shall route the USB sense value selected by `MIO_PERIPH_INSEL` to the USB wakeup module's VBUS input and usbdev's `sense` input. The mux shall apply the [input selection rules](#input-selection-requirements), including during its [post-reset period](#post-reset-selection). |
    % endif

${"##"}# The active state

| ID | Requirement |
| --- | --- |
| REQ_USB_06a | Out of reset, a suspend request shall activate the inactive [module](#terms-used-in-the-usb-wakeup-requirements) within a bounded number of `clk_aon_i` cycles. A suspend request shall be the only event that activates the module. |
| REQ_USB_06b | Out of reset, a wake acknowledge shall deactivate the active module within a bounded number of `clk_aon_i` cycles. A wake acknowledge shall be the only event that deactivates the module out of reset. |
| REQ_USB_07 *(RTL)* | Asserting `rst_aon_ni` shall clear the USB wakeup module's active state, all three registered wake events and the wakeup request. |

${"##"}# The pull-ups

The pad pull-up enables follow usbdev while the wakeup module is inactive.
At activation the module takes over with the captured enables.

| ID | Requirement |
| --- | --- |
| REQ_USB_06d | While the [module](#terms-used-in-the-usb-wakeup-requirements) is inactive, each pad pull-up enable shall match the corresponding usbdev enable in the same cycle. |
| REQ_USB_06e | While the module is active and the sense-lost event is clear, each pad pull-up enable shall match the value captured for its line. |
| REQ_USB_06k | After the USB wakeup module records loss of VBUS, what should it drive on the pad pull-up enables while it remains active? |

The [USB disconnect testplan](../../../../../ip/usbdev/data/usbdev_testplan.hjson#aon_wake_disconnect) calls for the module to disable the D+ pull-up while the module is still active.
[`usbdev_aon_wake`][usbdev-aon-wake] continues to drive both captured pull-up enables while active, even after it records loss of VBUS.

${"##"}# The wake events

| ID | Requirement |
| --- | --- |
| REQ_USB_06f1 | While active, the [module](#terms-used-in-the-usb-wakeup-requirements) shall set each [wake event](#terms-used-in-the-usb-wakeup-requirements) once its condition holds for a bounded number of `clk_aon_i` cycles. |
| REQ_USB_06f2 *(RTL)* | If a wake event bit is 0 in an active `clk_aon_i` cycle and `rst_aon_ni` stays deasserted through the next edge, the module shall set the bit at that edge if and only if its [filtered condition](#terms-used-in-the-usb-wakeup-requirements) is 1 in the current cycle. |
| REQ_USB_06f3 *(RTL)* | On each `clk_aon_i` edge with `rst_aon_ni` deasserted, regardless of the module's active state, each filtered condition shall change exactly when the current synchronized input and the preceding samples agree on a new value. The filter compares four samples for bus-not-idle and three for bus reset and sense-lost. The sample history starts at 0 after reset. |
| REQ_USB_06f4 | Asserting `rst_aon_ni` shall clear every filtered condition. |
| REQ_USB_06h1 | The module shall keep a wake event set while it stays active, regardless of its D+, D- and VBUS inputs. |
| REQ_USB_06h2 | A wake acknowledge while the module is active shall clear every wake event within a bounded number of `clk_aon_i` cycles. |
| REQ_USB_06j *(RTL)* | `usb_wkup_req_o` shall be high exactly while any of the three wake events is set. |
| REQ_USB_08 *(RTL)* | If the module is inactive in a `clk_aon_i` cycle, it shall clear all three wake event bits at the next rising edge, regardless of their filtered conditions. |

% endif
<%\
tap_count = "four" if enable_rram_tap else "three"
bypass_disabled = " and the pad's boundary scan bypass is disabled" if enable_boundary_scan_bypass else ""
tap_pad_source = {
    "earlgrey": "[top configuration][top-configuration]: `targets.asic.pinmux.special_signals`",
    "englishbreakfast": "[top configuration][top-configuration]: `targets.cw305.pinmux.special_signals`",
}.get(topname)
%>\
${"##"} Life cycle control values

% if enable_strap_sampling:
The pinmux uses 4-bit `lc_tx_t` controls to enable test and debug access or clear the latched debug enable ([Control Signal Propagation][interfaces-control-signal-propagation]).
These signals enter the `clk_i` domain through two-flop synchronizers (`prim_lc_sync`) in the strap sampling block ([pinmux_strap_sampling.sv][pinmux-strap-sampling]).
A change sampled on a rising edge appears at the synchronizer output within a bounded number of `clk_i` cycles while `rst_sys_ni` stays deasserted.

% endif
| Term | Meaning |
| --- | --- |
% if enable_strap_sampling or enable_boundary_scan_bypass:
| **On** | `4'b0101`. |
| **Off** | `4'b1010`. |
% endif
% if enable_strap_sampling:
| **Invalid** | Any encoding other than On or Off. The pinmux treats every encoding other than On as Off for `lc_dft_en_i` and `lc_hw_debug_en_i`${" and for `lc_nvm_debug_en_i` when the RRAM TAP is present" if enable_rram_tap else ""}. |
| **Asserted** | Each clear input (`lc_hw_debug_clr_i`, `lc_check_byp_en_i` and `lc_escalate_en_i`) is asserted whenever its value is not Off. |
% endif
| **`MuBi4True`**, **`MuBi4False`** | The `prim_mubi_pkg` encodings `4'b0110` and `4'b1001`, respectively. Other multi-bit controls such as `scanmode_i`${" and `RRAM_JTAG_SEL`" if enable_rram_tap else ""} use these values. |

% if enable_strap_sampling:
${"##"} Strap sampling requirements

With `enable_strap_sampling` set, `pinmux_strap_sampling` captures the values of the two [TAP strap pads](#configuration-and-notation).
The [stored values](#terms-used-in-the-strap-sampling-requirements) select which TAP can use the five [JTAG pads](#terms-used-in-the-tap-selection-requirements).

    % if topname == "earlgrey":
The [Earl Grey top][top-earlgrey-sv] supplies the volatile RAW unlock setting.
[REQ_STRAP_08](#between-samples-and-after-reset) applies while volatile RAW unlock is disabled.
    % elif topname == "englishbreakfast":
The [English Breakfast top][english-breakfast-top] supplies the volatile RAW unlock setting through `SecPinmuxVolatileRawUnlockEn`.
[REQ_STRAP_08](#between-samples-and-after-reset) applies while volatile RAW unlock is disabled.

The [English Breakfast integration][english-breakfast-pinmux-integration] ties the life cycle inputs Off, so its pinmux does not sample TAP strap 1 or the DFT straps.
    % endif

Both the RISC-V and DFT TAPs require TAP strap 1 to be high ([Strap Sampling and TAP Isolation][theory-strap-sampling-and-tap-isolation]).
A [full reset](#clock-and-reset-domains) clears strap 1 to 0, where it stays until the pinmux samples it with the [latched debug enable](#terms-used-in-the-latched-debug-enable-requirements) On.
    % if topname == "earlgrey":
An [NDM reset](#clock-and-reset-domains) leaves the stored straps and latched debug enable out of reset because `rst_sys_ni` stays deasserted.
    % else:
At the Pinmux ports, asserting only `rst_ni` leaves the stored straps and latched debug enable out of reset.
    % endif

Testpoints: `tap_strap_sampling`.

${"##"}# Terms used in the strap sampling requirements

| Term | Meaning |
| --- | --- |
| **TAP straps** | The stored values of the two [TAP strap pads](#configuration-and-notation). |
| **Strap pulse** | The cycle in which `strap_en_i` is asserted. The pinmux registers the pulse and reads the strap pads in the next `clk_i` cycle. It uses the newly latched debug enable in that cycle to decide whether to sample TAP strap 1. |
| **Continuous sampling** | Active while synchronized `lc_dft_en_i` is On and `dft_hold_tap_sel_i` is 0. For a test such as boundary scan, the DFT controller can pause sampling by setting `dft_hold_tap_sel_i` to 1.${" The life cycle controller drives `lc_dft_en_i` On in TEST_UNLOCKED and RMA." if topname == "earlgrey" else ""} |

The [power manager model][environment-assumptions] pulses `strap_en_i` for one `clk_i` cycle after each [full reset](#clock-and-reset-domains).
    ## Only Earl Grey uses the integrated NDM path.
    % if topname == "earlgrey":
The Earl Grey model sends no strap pulse after an [NDM reset][theory-non-debug-module-reset].
    % endif

${"##"}# Sampling at the strap pulse

| ID | Requirement |
| --- | --- |
| REQ_STRAP_01 *(RTL)* | While `rst_sys_ni` stays deasserted, the pinmux shall sample the strap 0 pad in the `clk_i` cycle after a [strap pulse](#terms-used-in-the-strap-sampling-requirements) and store that value at the rising edge ending that cycle, regardless of `dft_hold_tap_sel_i`. |
| REQ_STRAP_02a *(RTL)* | While `rst_sys_ni` stays deasserted, if the [latched debug enable](#terms-used-in-the-latched-debug-enable-requirements) is On in the `clk_i` cycle after a strap pulse, TAP strap 1 shall take that cycle's strap 1 pad value at the rising edge ending the cycle, regardless of `dft_hold_tap_sel_i`. |
| REQ_STRAP_02b *(RTL)* | While `rst_sys_ni` stays deasserted, if the latched debug enable is Off or invalid in the `clk_i` cycle after a strap pulse, TAP strap 1 shall keep its stored value at the rising edge ending that cycle, regardless of `dft_hold_tap_sel_i`. |

${"##"}# Continuous sampling

| ID | Requirement |
| --- | --- |
| REQ_STRAP_03a | While `rst_sys_ni` is deasserted and [continuous sampling](#terms-used-in-the-strap-sampling-requirements) is on, TAP strap 0 shall capture the current value of the TAP strap 0 pad at the next rising edge of `clk_i`. |
| REQ_STRAP_03b *(RTL)* | While `rst_sys_ni` is deasserted, continuous sampling is on and the [latched debug enable](#terms-used-in-the-latched-debug-enable-requirements) is On, TAP strap 1 shall capture the current value of the TAP strap 1 pad at the next rising edge of `clk_i`. |

${"##"}# Between samples and after reset

| ID | Requirement |
| --- | --- |
| REQ_STRAP_05 | While `rst_sys_ni` is deasserted, a TAP strap shall keep its value in every cycle in which neither a strap pulse ([REQ_STRAP_01](#sampling-at-the-strap-pulse), [REQ_STRAP_02a](#sampling-at-the-strap-pulse)) nor continuous sampling ([REQ_STRAP_03a](#continuous-sampling), [REQ_STRAP_03b](#continuous-sampling)) updates it. |
| REQ_STRAP_06 | A full reset shall set each TAP strap to 0. Each strap shall stay at 0 until its first sample. |
| REQ_STRAP_07 | Each TAP strap shall keep its value through an NDM reset, except when a sample updates it. |
| REQ_STRAP_08 | If the parameter [`SecVolatileRawUnlockEn`](#strap-sampling-requirements) is 0, `strap_en_override_i` shall not change the TAP straps. |

${"##"} Latched debug enable requirements

A [debug strap pulse](#terms-used-in-the-latched-debug-enable-requirements) sets the latched debug enable On in the next `clk_i` cycle if no clear occurs.
The pinmux drives the [latched value](#terms-used-in-the-latched-debug-enable-requirements) on `pinmux_hw_debug_en_o`.

    % if topname == "earlgrey":
In Earl Grey, the RISC-V debug module (`rv_dm`) uses the latched enable for JTAG access, so an active JTAG session can continue through an [NDM reset](#clock-and-reset-domains).
While the life cycle controller resets, it drives the live enable (`lc_hw_debug_en_i`) Off, closing the [`rv_dm` bus interface][theory-non-debug-module-reset-support] until the controller restores that enable.
    % elif topname == "englishbreakfast":
In [English Breakfast][english-breakfast-pinmux-integration], the live enable is tied Off and the latched output is unconnected.
    % endif

Testpoints: `debug_enable`.

<%\
# English Breakfast ties off the life cycle controls at the chip boundary.
has_chip_life_cycle_peer = topname == "earlgrey"
%>\
${"##"}# Terms used in the latched debug enable requirements

| Term | Meaning |
| --- | --- |
| **Latched debug enable** | The pinmux's stored copy of `lc_hw_debug_en_i`. The copy resets when `rst_sys_ni` asserts. It drives `pinmux_hw_debug_en_o` and determines whether the RISC-V TAP can be enabled. |
| **Debug strap pulse** | A [strap pulse](#terms-used-in-the-strap-sampling-requirements) at which synchronized `lc_hw_debug_en_i` is On. |
| **Clear** | A cycle in which at least one synchronized clear input is [asserted](#life-cycle-control-values). A valid clear turns the latched debug enable Off ([NDM reset behavior][theory-non-debug-module-reset]).${" The life cycle controller asserts `lc_check_byp_en_i` when it starts a life cycle transition, `lc_escalate_en_i` on an escalation, and `lc_hw_debug_clr_i` in the SCRAP, INVALID, POST_TRANSITION and ESCALATION states ([HW_DEBUG_CLR][theory-hw-debug-clr])." if has_chip_life_cycle_peer else ""} |
| **Invalid clear** | A [clear](#terms-used-in-the-latched-debug-enable-requirements) with an invalid input encoding. The pinmux combines the clear inputs with `lc_tx_and_lo` and `lc_tx_and_hi`, so the latched debug enable can be invalid in the next cycle. An invalid value cannot enable debug. Without a debug strap pulse, the latched debug enable turns Off in the following cycle ([pinmux_strap_sampling.sv][pinmux-strap-sampling]). |

${"##"}# Setting and holding

| ID | Requirement |
| --- | --- |
| REQ_DBG_01a | A [debug strap pulse](#terms-used-in-the-latched-debug-enable-requirements) with no [clear](#terms-used-in-the-latched-debug-enable-requirements) shall turn the [latched debug enable](#terms-used-in-the-latched-debug-enable-requirements) On in the next `clk_i` cycle. |
| REQ_DBG_01b | The latched debug enable shall turn On only in the `clk_i` cycle after a debug strap pulse with no clear. |
| REQ_DBG_02a1 | A latched debug enable that is On or Off shall keep its value in each cycle with no [debug strap pulse](#terms-used-in-the-latched-debug-enable-requirements), no clear and no assertion of `rst_sys_ni`. |
| REQ_DBG_02a2 *(RTL)* | An [invalid](#life-cycle-control-values) latched debug enable shall turn Off in the next `clk_i` cycle if there is no [debug strap pulse](#terms-used-in-the-latched-debug-enable-requirements), no clear and no assertion of `rst_sys_ni` in the current cycle. |
| REQ_DBG_02b | An [NDM reset](#clock-and-reset-domains) shall not reset the latched debug enable. The other latched debug enable requirements, including [REQ_DBG_02a2](#setting-and-holding), apply through the NDM reset. |
| REQ_DBG_08a | An assertion of `rst_sys_ni` shall turn the latched debug enable Off. |
| REQ_DBG_08b | After `rst_sys_ni` deasserts, the latched debug enable shall stay Off until the first [debug strap pulse](#terms-used-in-the-latched-debug-enable-requirements). |

${"##"}# Clearing

| ID | Requirement |
| --- | --- |
| REQ_DBG_03a | Each [clear](#terms-used-in-the-latched-debug-enable-requirements) other than an [invalid clear](#terms-used-in-the-latched-debug-enable-requirements) shall turn the latched debug enable Off in the next `clk_i` cycle, even if a debug [strap pulse](#terms-used-in-the-strap-sampling-requirements) occurs in the same cycle as the clear. |
| REQ_DBG_03b | An invalid clear shall prevent the latched debug enable from being On in the next cycle, even if a debug strap pulse occurs in the same cycle as the clear. |
| REQ_DBG_03c *(RTL)* | If there is no debug strap pulse in the cycle after an invalid clear, the latched debug enable shall be Off two cycles after the invalid clear. |

${"##"}# Output

| ID | Requirement |
| --- | --- |
| REQ_DBG_07a | Except in the cycle after an [invalid clear](#terms-used-in-the-latched-debug-enable-requirements), `pinmux_hw_debug_en_o` shall equal the latched debug enable as a valid On or Off value. |
| REQ_DBG_07b *(RTL)* | In the cycle after an [invalid clear](#terms-used-in-the-latched-debug-enable-requirements), `pinmux_hw_debug_en_o` may carry an invalid value but shall not be On. |

${"##"} TAP selection and JTAG pad requirements

The life cycle, RISC-V${", DFT and RRAM" if enable_rram_tap else " and DFT"} TAPs share the five [JTAG pads](#terms-used-in-the-tap-selection-requirements).
The stored [TAP straps](#terms-used-in-the-strap-sampling-requirements) select a TAP, and its [enable conditions](#tap-enable-conditions) govern access.
The pinmux uses the current enable for TMS, TDI and the TDO response, and the [registered enable](#terms-used-in-the-tap-selection-requirements) for TCK and TRST_N.
    % if topname == "englishbreakfast":

The [English Breakfast integration][english-breakfast-pinmux-integration] leaves the life cycle and RISC-V TAP requests unconnected and uses default responses.
It routes the DFT TAP request to a breakout with open outputs and ties the response low.
    % endif

Testpoints: `tap_select`, `jtag_pad`, `tap_strap_sampling`, `debug_enable`, `reset_state`, `dft_strap_sampling`.

${"##"}# Terms used in the TAP selection requirements

| Term | Meaning |
| --- | --- |
| **JTAG pads** | The TCK, TMS, TDI, TRST_N and TDO pads of the JTAG interface ([pad roles](#configuration-and-notation)). |
| **Request** | The TCK, TMS, TDI and TRST_N that the pinmux drives to a TAP on `lc_jtag_o`, `rv_jtag_o`${", `dft_jtag_o` or `rram_jtag_o`" if enable_rram_tap else " or `dft_jtag_o`"}. The pinmux receives each response (TDO and its output enable) on the matching response port. |
| **TAP enable conditions** | The [TAP enable conditions](#tap-enable-conditions) table lists the controls that must permit access to the TAP selected by the straps ([Strap Sampling and TAP Isolation][theory-strap-sampling-and-tap-isolation]). |
| **Enabled**, **isolated** | A TAP is enabled while the TAP straps select it and its TAP enable conditions hold. It is isolated while it is not enabled. |
| **JTAG override** | The override of all five JTAG pads while any TAP is enabled${", including the RRAM TAP" if enable_rram_tap else ""}. |
| **Overridden pad** | A JTAG pad while the JTAG override is active. |
| **Registered enable** | The enable of a TAP delayed by one `clk_i` cycle. It is 0 during a [full reset](#clock-and-reset-domains). The pinmux uses the registered enable to gate each TAP's TCK and TRST_N. This keeps skew between the strap bits from briefly enabling an unintended TAP clock. |
| **Scan mode** | Active while `scanmode_i` is `MuBi4True`. |

${"##"}## TAP enable conditions

| TAP straps (strap 1, strap 0) | Selected TAP | Enable conditions besides the straps |
| --- | --- | --- |
| `01` | Life cycle | None |
| `10` | RISC-V | The [latched debug enable](#terms-used-in-the-latched-debug-enable-requirements) is On |
| `11` | DFT | Synchronized `lc_dft_en_i` is On |
    % if enable_rram_tap:
| `00` | RRAM | `RRAM_JTAG_SEL` is set to [`MuBi4True`](#life-cycle-control-values) and synchronized `lc_nvm_debug_en_i` is On |
    % else:
| `00` | None | No TAP is selected. |
    % endif

After the synchronizer startup delays, the [TAP and JTAG checks][checker-timing] compare each cycle against the expected synchronized life cycle enables.

${"##"}# TAP requests

These requirements cover requests to the life cycle, RISC-V and DFT TAPs.
[REQ_TAP_13](#tap-requests) specifies TRST_N for all ${tap_count} TAPs in scan mode while their respective registered enables are 1.

| ID | Requirement |
| --- | --- |
| REQ_TAP_01a *(RTL)* | While the [registered enable](#terms-used-in-the-tap-selection-requirements) of a TAP is 1, the TCK of the TAP's [request](#terms-used-in-the-tap-selection-requirements) shall equal the TCK pad input. |
|  | While the registered enable is 0, the TCK of the request shall be 0. Both rules shall hold regardless of [scan mode](#terms-used-in-the-tap-selection-requirements). |
| REQ_TAP_01b | While a TAP is enabled, TMS and TDI in its request shall equal their respective pad inputs in the same cycle, regardless of scan mode. |
| REQ_TAP_01c | While a TAP is isolated, TMS and TDI in its request shall both be 0, regardless of scan mode. |
| REQ_TAP_01d *(RTL)* | While the registered enable of a TAP is 1 and scan mode is off, the TRST_N of the TAP's request shall equal the TRST_N pad input. |
|  | While the registered enable is 0, the TRST_N of the request shall be 0, regardless of scan mode. |
|  | [REQ_TAP_13](#tap-requests) covers scan mode while the registered enable is 1. |
| REQ_TAP_13 *(RTL)* | In scan mode, each of the ${tap_count} TAP requests shall carry `rst_sys_ni` on TRST_N while that TAP's registered enable is 1. |

${"##"}# The JTAG pads

| ID | Requirement |
| --- | --- |
| REQ_TAP_06a1 | While the [JTAG override](#terms-used-in-the-tap-selection-requirements) is active${bypass_disabled}, the TDO pad's [output enable](#terms-used-in-the-output-selection-requirements) shall equal the TDO output enable from the enabled TAP's response in the same cycle, regardless of whether the TDO pad is [asleep](#terms-used-in-the-sleep-retention-requirements). |
| REQ_TAP_06a2 | While the JTAG override is active${bypass_disabled}, the TDO pad's [output data](#terms-used-in-the-output-selection-requirements) shall equal the enabled TAP's `tdo` response field in the same cycle, regardless of whether the TDO pad is asleep. |
| REQ_TAP_07a | While the JTAG override is active${bypass_disabled}, the output enable of each TCK, TMS, TDI and TRST_N pad shall be 0, regardless of whether the pad is asleep. |
| REQ_TAP_07b *(RTL)* | While the JTAG override is active${bypass_disabled}, the output data of each TCK, TMS, TDI and TRST_N pad shall be 0, regardless of whether the pad is asleep. |
| REQ_TAP_08a | While the JTAG override is active${bypass_disabled}, every attribute output field of the TMS, TDI and TDO pads shall be 0, regardless of their attribute registers. |
| REQ_TAP_08b | While the JTAG override is active${bypass_disabled}, the `schmitt_en` attribute output on each TCK and TRST_N pad shall be 1 and all other attribute output fields shall be 0, regardless of its attribute register. |
| REQ_TAP_09 | Only a [software write](#register-updates) to a JTAG pad's attribute register or a reset that asserts `rst_ni` shall change that register, regardless of whether a TAP is enabled. |

${"##"}# Life cycle enables and the NDM reset

| ID | Requirement |
| --- | --- |
| REQ_TAP_05a | The pinmux shall treat synchronized `lc_dft_en_i` as On for [`4'b0101`](#life-cycle-control-values) and as Off for every other encoding wherever strap sampling or TAP selection uses it. |
| REQ_TAP_05b | The pinmux shall treat synchronized `lc_hw_debug_en_i` as On for [`4'b0101`](#life-cycle-control-values) and as Off for every other encoding when sampling the latched debug enable. |
| REQ_TAP_12a | While the [TAP straps](#terms-used-in-the-strap-sampling-requirements) and [latched debug enable](#terms-used-in-the-latched-debug-enable-requirements) hold their values, a change to the live `lc_hw_debug_en_i` shall leave the RISC-V TAP enable unchanged. |
| REQ_TAP_12b | During an [NDM reset](#clock-and-reset-domains), an enabled RISC-V TAP shall stay enabled unless a [clear](#terms-used-in-the-latched-debug-enable-requirements) occurs or a sample changes the TAP straps. |

    % if enable_rram_tap:
${"##"} RRAM TAP requirements

        % if topname == "earlgrey":
Earl Grey includes the RRAM TAP because its [top configuration][top-configuration] sets `enable_rram_tap`.
        % endif
The pinmux sends JTAG requests to the RRAM macro on `rram_jtag_o` and receives the macro's response on `rram_jtag_i`.

The RRAM TAP can remain connected during a life cycle transition, but users must not access it while the transition is in progress ([theory of operation][theory-strap-sampling-and-tap-isolation]).

Testpoints: `rram_tap_select`, `tap_select`.

${"##"}# Requests to the RRAM TAP

| ID | Requirement |
| --- | --- |
| REQ_RRAM_01a | While the RRAM TAP is enabled, TMS and TDI in `rram_jtag_o` shall equal their respective pad inputs in the same `clk_i` cycle. |
| REQ_RRAM_01b | While the RRAM TAP is isolated, TMS and TDI in `rram_jtag_o` shall both be 0, regardless of the JTAG pad inputs. |
| REQ_RRAM_09a *(RTL)* | While the [registered enable](#terms-used-in-the-tap-selection-requirements) of the RRAM TAP is 1, the TCK of `rram_jtag_o` shall equal the TCK pad input. |
|  | While the registered enable is 0, the TCK of `rram_jtag_o` shall be 0 (*RTL*). Both rules hold regardless of [scan mode](#terms-used-in-the-tap-selection-requirements). |
| REQ_RRAM_09b *(RTL)* | While the [registered enable](#terms-used-in-the-tap-selection-requirements) of the RRAM TAP is 1 and [scan mode](#terms-used-in-the-tap-selection-requirements) is off, the TRST_N of `rram_jtag_o` shall equal the TRST_N pad input. |
|  | While the registered enable is 0, the TRST_N of `rram_jtag_o` shall be 0, regardless of scan mode. |
|  | [REQ_TAP_13](#tap-requests) covers scan mode while the registered enable is 1. |

${"##"}# Enable conditions

| ID | Requirement |
| --- | --- |
| REQ_RRAM_04 | The RRAM TAP shall be enabled if and only if the sampled [TAP straps](#terms-used-in-the-strap-sampling-requirements) are `00`, `RRAM_JTAG_SEL` is `MuBi4True`, and synchronized [`lc_nvm_debug_en_i`][theory-nvm-debug-en] is [On](#life-cycle-control-values). |
| REQ_RRAM_05 | After every reset that asserts `rst_ni`, the RRAM TAP shall stay isolated until an accepted [software write](#register-updates) sets `RRAM_JTAG_SEL` to `MuBi4True`. This isolation holds for all values of the [TAP straps](#terms-used-in-the-strap-sampling-requirements) and `lc_nvm_debug_en_i`. |
| REQ_RRAM_06a | The enable of each life cycle, RISC-V and DFT TAP shall be independent of `RRAM_JTAG_SEL` and `lc_nvm_debug_en_i`. |
| REQ_RRAM_06b | The [JTAG request](#tap-requests) to each life cycle, RISC-V and DFT TAP shall be independent of `RRAM_JTAG_SEL` and `lc_nvm_debug_en_i`. |
| REQ_RRAM_07 | While the [TAP straps](#terms-used-in-the-strap-sampling-requirements) do not change, neither `lc_check_byp_en_i` nor the [latched debug enable](#terms-used-in-the-latched-debug-enable-requirements) shall change whether the RRAM TAP is enabled. |

    % endif
${"##"} DFT strap requirements

    % if topname != "englishbreakfast":
The design-for-test (DFT) controller selects its test mode from two strap values.
    % endif
The pinmux reads both DFT strap pads one `clk_i` cycle after a [strap pulse](#terms-used-in-the-strap-sampling-requirements) if the [sampling conditions](#terms-used-in-the-dft-strap-requirements) hold.
    % if topname == "englishbreakfast":
It drives the two sampled test-mode values and a valid bit on [`dft_strap_test_o`][interfaces-inter-module-signals] ([Strap Sampling and TAP Isolation][theory-strap-sampling-and-tap-isolation]).

The [English Breakfast integration][english-breakfast-pinmux-integration] ties `lc_dft_en_i` Off, which disables strap sampling for DFT.
The [CW305 wrapper][chip-englishbreakfast-cw305] leaves `dft_strap_test_o` unconnected.
    % else:
It sends the values it reads and a valid bit to the controller on [`dft_strap_test_o`][interfaces-inter-module-signals] ([Strap Sampling and TAP Isolation][theory-strap-sampling-and-tap-isolation]).
    % endif

Testpoints: `dft_strap_sampling`.

${"##"}# Terms used in the DFT strap requirements

| Term | Meaning |
| --- | --- |
| **DFT strap 0 pad**, **DFT strap 1 pad** | The pads assigned to `dft0` and `dft1` in the top configuration ([pad roles](#configuration-and-notation)). |
| **Sample** | A [strap pulse](#terms-used-in-the-strap-sampling-requirements) counts as a sample when synchronized `lc_dft_en_i` is On and `dft_hold_tap_sel_i` is 0 one `clk_i` cycle after the pulse (*RTL*). |

The pinmux registers the sampled values and valid bit, then drives them on `dft_strap_test_o` within a bounded number of `clk_i` cycles.

${"##"}# Sampling

| ID | Requirement |
| --- | --- |
| REQ_DFT_01a | Within a bounded number of `clk_i` cycles after each [sample](#terms-used-in-the-dft-strap-requirements), the valid bit of `dft_strap_test_o` shall be 1. |
| REQ_DFT_01b | Within a bounded number of `clk_i` cycles after each sample, strap bits 0 and 1 of `dft_strap_test_o` shall match the values sampled from DFT strap pads 0 and 1, respectively. |

${"##"}# Between samples

| ID | Requirement |
| --- | --- |
| REQ_DFT_02a | Once the valid bit of `dft_strap_test_o` is 1, it shall stay 1 while `rst_sys_ni` is deasserted, including during an [NDM reset](#clock-and-reset-domains), regardless of changes to `strap_en_i`, `lc_dft_en_i`, `dft_hold_tap_sel_i` or the DFT strap pads. |
| REQ_DFT_02b | The strap bits of `dft_strap_test_o` shall change only within a bounded number of `clk_i` cycles after a sample or when `rst_sys_ni` asserts, regardless of an NDM reset or changes in `lc_dft_en_i`, `dft_hold_tap_sel_i` or the DFT strap pads. |
| REQ_DFT_03a | From a full reset until the first [sample](#terms-used-in-the-dft-strap-requirements), the strap bits of `dft_strap_test_o` shall be 0, regardless of the DFT strap pads. |
| REQ_DFT_03b | From a full reset until the first sample, the valid bit of `dft_strap_test_o` shall be 0, regardless of the DFT strap pads. |

% endif
% if enable_boundary_scan_bypass:
${"##"} Boundary scan bypass requirements

    % if topname == "earlgrey":
Earl Grey enables the [bypass][theory-boundary-scan-bypass] so the design-for-test (DFT) logic in Main can control the pads during boundary scan.
    % else:
The [bypass][theory-boundary-scan-bypass] lets the design-for-test (DFT) logic control the pads during boundary scan.
    % endif
The [secondary partition][pinmux-part-secondary] ties the bypass buffer inputs to 0.
In the DFT-inserted integration, the DFT logic supplies a bypass request and replacement data, output enable and attributes for each MIO and DIO pad.

The secondary gates each request and forwards the resulting enable and values to the primary.
The primary uses that enable to select between the replacement values and the outputs of retention${" and JTAG" if enable_strap_sampling else ""}.
The bypass changes the pad outputs without adding a mux to the input path.

    % if topname == "earlgrey":
The Earl Grey DFT integration supplies isolation and Main reset behavior.
    % endif
The DFT logic keeps bypass disabled on the JTAG pads used by the TAP that controls boundary scan.
The block-level checks model these conditions as [environment assumptions][environment-assumptions].

Testpoint: `boundary_scan_bypass`.

| ID | Requirement |
| --- | --- |
| REQ_BSCAN_01a | For each MIO and DIO pad, the primary shall take output data from the ordinary path after sleep retention${" and JTAG" if enable_strap_sampling else ""} while the pad's bypass enable is 0. While the enable is 1, the primary shall take the pad's bypass data from the secondary. |
| REQ_BSCAN_01b | For each MIO and DIO pad, the primary shall take output enable from the ordinary path after sleep retention${" and JTAG" if enable_strap_sampling else ""} while the pad's bypass enable is 0. While the enable is 1, the primary shall take the pad's bypass output enable from the secondary. |
| REQ_BSCAN_01c | For each MIO and DIO pad, the primary shall take attributes from the ordinary path after sleep retention${" and JTAG" if enable_strap_sampling else ""} while the pad's bypass enable is 0. While the enable is 1, the primary shall take the pad's bypass attributes from the secondary. |
| REQ_BSCAN_02a | While powered and out of reset, the secondary shall enable bypass for a pad exactly when the DFT logic requests bypass for that pad and synchronized `lc_boundary_scan_en_i` is [On](#life-cycle-control-values). |
    % if topname == "earlgrey":
| REQ_BSCAN_02b | Earl Grey shall connect the life cycle controller's DFT enable to the secondary's `lc_boundary_scan_en_i`. |
| REQ_BSCAN_02c | Earl Grey shall route `bs_bypass_en`, `bs_bypass_out`, `bs_bypass_oe` and `bs_bypass_attr` on the secondary-to-primary partition interface. |
| REQ_BSCAN_03a | While Main is isolated, the isolation logic shall force every bypass enable entering the primary to 0. |
| REQ_BSCAN_03b | In the DFT-inserted integration, the DFT logic shall hold its bypass requests at 0 while Main reset is asserted, including after isolation releases. |
    % endif
| REQ_BSCAN_04 | The DFT logic shall leave bypass disabled on the JTAG pads used by the TAP that controls boundary scan. |
| REQ_BSCAN_05a | While the secondary is powered, each [supported bit](#terms-used-in-the-pad-attribute-requirements) of a pad's bypass attribute output shall equal the corresponding requested bit. |
| REQ_BSCAN_05b | While the secondary is powered, each unsupported bit of a pad's bypass attribute output shall be 0. |

% endif
${"##"} Security countermeasures

The [pinmux specification][register-description] declares the countermeasures in the table.
% if enable_strap_sampling or enable_boundary_scan_bypass:
The [`INTERSIG.MUBI` suffix][comportability-security-countermeasures] marks a countermeasure that uses multi-bit encoding on a non-bus signal between IP blocks.
% endif

| Countermeasure | Requirements |
| --- | --- |
| `BUS.INTEGRITY` | [REQ_BUS_03a](#tl-ul-responses), [REQ_BUS_03b](#tl-ul-responses), [REQ_BUS_04](#tl-ul-responses), [REQ_BUS_05](#tl-ul-responses), [REQ_BUS_06a](#fatal-alert), [REQ_BUS_06b](#fatal-alert) |
% if enable_strap_sampling:
| `TAP.MUX.LC_GATED` | [REQ_STRAP_02a](#sampling-at-the-strap-pulse), [REQ_STRAP_02b](#sampling-at-the-strap-pulse), [REQ_TAP_01a](#tap-requests), [REQ_TAP_01b](#tap-requests), [REQ_TAP_01c](#tap-requests), [REQ_TAP_01d](#tap-requests), [REQ_TAP_05a](#life-cycle-enables-and-the-ndm-reset), [REQ_TAP_05b](#life-cycle-enables-and-the-ndm-reset), [REQ_TAP_06a1](#the-jtag-pads), [REQ_TAP_07a](#the-jtag-pads), [REQ_TAP_07b](#the-jtag-pads)${", [REQ_RRAM_01a](#requests-to-the-rram-tap), [REQ_RRAM_01b](#requests-to-the-rram-tap), [REQ_RRAM_04](#enable-conditions)" if enable_rram_tap else ""} |
| `LC_DFT_EN.INTERSIG.MUBI` | [REQ_TAP_05a](#life-cycle-enables-and-the-ndm-reset), [REQ_DFT_01a](#sampling), [REQ_DFT_01b](#sampling) |
| `LC_HW_DEBUG_EN.INTERSIG.MUBI` | [REQ_TAP_05b](#life-cycle-enables-and-the-ndm-reset) |
    % if enable_rram_tap:
| `LC_NVM_DEBUG_EN.INTERSIG.MUBI` | [REQ_RRAM_04](#enable-conditions) |
    % endif
| `LC_HW_DEBUG_CLR.INTERSIG.MUBI`, `LC_CHECK_BYP_EN.INTERSIG.MUBI`, `LC_ESCALATE_EN.INTERSIG.MUBI` | [REQ_DBG_03a](#clearing), [REQ_DBG_03b](#clearing) |
| `PINMUX_HW_DEBUG_EN.INTERSIG.MUBI` | [REQ_DBG_01a](#setting-and-holding), [REQ_DBG_01b](#setting-and-holding), [REQ_DBG_02b](#setting-and-holding), [REQ_DBG_07a](#output), [REQ_DBG_07b](#output), [REQ_TAP_12a](#life-cycle-enables-and-the-ndm-reset), [REQ_TAP_12b](#life-cycle-enables-and-the-ndm-reset) |
% endif
% if enable_boundary_scan_bypass:
| `LC_BOUNDARY_SCAN_EN.INTERSIG.MUBI` | [REQ_BSCAN_02a](#boundary-scan-bypass-requirements) |
% endif

${"##"} Sources of each requirement

Each feature lists its sources by register field, document or RTL.
The requirement numbers in each table link to the subsections where those requirements are stated.

<%\
has_secondary_mio_inputs = any(port["partition"] != "primary" for port in mio_periph_ins)

i3c_refs = []
if has_shared_i3c0:
    i3c_refs.append("[08a](#shared-i3c-input-selection)")
if has_secondary_i3c1:
    i3c_refs.append("[08b](#shared-i3c-input-selection)")
i3c_source_refs = ", ".join(i3c_refs)
%>\
${"##"}# Input selection sources

The numbers are the `REQ_IN_` requirements.

**Register fields**

| Field | Requirements |
| --- | --- |
| [`MIO_PERIPH_INSEL.IN`][register-mio-periph-insel]: "0: tie constantly to zero" | [01](#constant-and-pad-selections) |
| [`MIO_PERIPH_INSEL.IN`][register-mio-periph-insel]: "1: tie constantly to 1" | [02](#constant-and-pad-selections) |
| [`MIO_PERIPH_INSEL.IN`][register-mio-periph-insel]: ">=2: MIO pads (i.e., add 2 to the native MIO pad index)" | [03a](#constant-and-pad-selections) |
| [`MIO_PERIPH_INSEL.IN`][register-mio-periph-insel] | ${"[07](#inputs-forced-to-zero), " if restricted_input_routes else ""}${"[06a](#post-reset-selection), " if has_mio_input_defaults else ""}[06c](#post-reset-selection) |

**Documents**

| Section | Requirements |
| --- | --- |
| [Muxing Matrix][theory-muxing-matrix]: "the top-level configuration can restrict which pads a peripheral input can select" | [03a](#constant-and-pad-selections) |
| [pinmux configuration][pinmux-configuration]: `mio_periph_ins` | [03a](#constant-and-pad-selections) |
% if restricted_input_routes:
| [Muxing Matrix][theory-muxing-matrix]: "Selecting a pad that is not legal for a peripheral input ties that input to 0" | [07](#inputs-forced-to-zero) |
% endif
% if restricted_input_routes:
| [Pinmux Configuration][guide-pinmux-configuration]: "An illegal `periph_insel` value ties the peripheral input to zero" | [07](#inputs-forced-to-zero) |
% endif
% if enable_strap_sampling:
| [Strap Sampling and TAP Isolation][theory-strap-sampling-and-tap-isolation] | [03b](#inputs-forced-to-zero)${", [06b](#post-reset-selection)" if can_override_mio_input_defaults else ""} |
% endif
| [Pinmux Configuration][guide-pinmux-configuration]: "all MIO peripheral inputs are tied off to 0, unless the top-level defines a different reset muxing for a pad / signal" | ${"[06a](#post-reset-selection), " if has_mio_input_defaults else ""}[06c](#post-reset-selection) |
| [MIO and DIO Signal Categories][theory-mio-and-dio-signal-categories] | ${"[06a](#post-reset-selection), " if has_mio_input_defaults else ""}[06c](#post-reset-selection) |
% if topname == "earlgrey":
| [top configuration][top-configuration]: `pinmux` | ${"[06a](#post-reset-selection), " if has_mio_input_defaults else ""}[06c](#post-reset-selection) |
% endif
% if i3c_source_refs:
| The [pinmux configuration][pinmux-configuration] gives the partition and reset selection for each input. | ${i3c_source_refs} |
    % if topname == "earlgrey":
| [Earl Grey design: I3C][design-i3c] describes how each reset detector follows the peripheral's selection. | ${i3c_source_refs} |
    % endif
% endif
% if topname == "darjeeling":
| [top configuration][top-configuration]: `pinmux` | ${"[06a](#post-reset-selection), " if has_mio_input_defaults else ""}[06c](#post-reset-selection) |
% elif topname == "englishbreakfast":
| [top configuration][top-configuration]: `pinmux` | ${"[06a](#post-reset-selection), " if has_mio_input_defaults else ""}[06c](#post-reset-selection) |
% endif
| [MIO and DIO Signal Categories][theory-mio-and-dio-signal-categories]: DIO signals "bypass the `pinmux` matrix" | [05](#dio-inputs) |

**RTL**

| File and line | Requirements |
| --- | --- |
% if enable_strap_sampling:
| [pinmux_strap_sampling.sv][pinmux-strap-sampling] sets `in_core_o[k]` to 0 on a JTAG pad while `jtag_en` is high. The [primary][pinmux-part-primary] uses the masked `mio_in` in its input mux.${" It also forwards `mio_in` in `p2s_o.mio_in` to the [secondary input mux][pinmux-part-secondary]." if has_secondary_mio_inputs else ""} | [03b](#inputs-forced-to-zero)${", [06b](#post-reset-selection)" if can_override_mio_input_defaults else ""} |
    % if has_dio_jtag_pads:
| The [CW305][chip-englishbreakfast-cw305] and [Verilator][chip-englishbreakfast-verilator] wrappers select DIO pads for TCK, TMS, TDI and TDO. The [primary][pinmux-part-primary] passes the strap sampler's DIO input vector to `dio_to_periph_o`. | [09](#dio-inputs) |
| [pinmux_strap_sampling.sv][pinmux-strap-sampling] forces `in_core_o` low on the selected JTAG pads while `jtag_en` is high. | [09](#dio-inputs) |
    % endif
% endif
| In [the primary][pinmux-part-primary]${" and [secondary][pinmux-part-secondary]" if has_secondary_mio_inputs else ""}, the `AlignedMioInMuxSize` cast fills unused inputs with 0. | [04](#inputs-forced-to-zero) |
% if "primary" in dio_route_partitions:
| [The primary][pinmux-part-primary] forwards its fixed-pad inputs to `dio_to_periph_o`. | [05](#dio-inputs) |
% endif
% if "secondary" in dio_route_partitions:
| [The primary][pinmux-part-primary] sends the secondary's fixed-pad inputs in `p2s_o.dio_to_periph`. [The secondary][pinmux-part-secondary] forwards them to `dio_to_periph_o`. | [05](#dio-inputs) |
% endif

<%\
mux_partitions = []
if any(mio_pad_muxed_in(n_mio_pads, mio_periph_outs, PART_PRIMARY)):
    mux_partitions.append("[the primary][pinmux-part-primary]")
if secondary_pad_muxes:
    mux_partitions.append("[the secondary][pinmux-part-secondary]")
pad_output_muxes = " and ".join(mux_partitions)

%>\
${"##"}# Output selection sources

The numbers are the `REQ_OUT_` requirements.

**Register fields**

| Field | Requirements |
| --- | --- |
| [`MIO_OUTSEL.OUT`][register-mio-outsel]: "0: tie constantly to zero" | [01a1](#mio-pad-outputs), [01a2](#mio-pad-outputs) |
| [`MIO_OUTSEL.OUT`][register-mio-outsel]: "1: tie constantly to 1" | [01b1](#mio-pad-outputs), [01b2](#mio-pad-outputs) |
| [`MIO_OUTSEL.OUT`][register-mio-outsel]: "2: high-Z" | [01c1](#mio-pad-outputs), [01c2](#mio-pad-outputs) |
| [`MIO_OUTSEL.OUT`][register-mio-outsel]: ">=3: peripheral outputs" | [01d1](#mio-pad-outputs), [01d2](#mio-pad-outputs) |
% if restricted_output_routes:
| [`MIO_OUTSEL.OUT`][register-mio-outsel] | [01e1](#mio-pad-outputs), [01e2](#mio-pad-outputs) |
% endif
| [`MIO_OUTSEL.OUT`][register-mio-outsel], "OUT reset" `0x2` in the Instances table | [04b1](#post-reset-output-selection), [04b2](#post-reset-output-selection) |

**Documents**

| Section | Requirements |
| --- | --- |
| [Muxing Matrix][theory-muxing-matrix]: "which peripheral outputs a pad can select" | [01d1](#mio-pad-outputs), [01d2](#mio-pad-outputs) |
% if restricted_output_routes:
| [Muxing Matrix][theory-muxing-matrix]: "selecting a peripheral output that is not legal for a pad puts that pad into high-Z state" | [01e1](#mio-pad-outputs), [01e2](#mio-pad-outputs) |
| [Pinmux Configuration][guide-pinmux-configuration] | [01e1](#mio-pad-outputs), [01e2](#mio-pad-outputs) |
% endif
| [MIO and DIO Signal Categories][theory-mio-and-dio-signal-categories]: DIO signals "bypass the `pinmux` matrix" | [03a](#dio-pad-outputs), [03b](#dio-pad-outputs) |
| [Pinmux Configuration][guide-pinmux-configuration]: "unless the top-level defines a different reset muxing for a pad / signal" | ${"[04a1](#post-reset-output-selection), [04a2](#post-reset-output-selection), " if has_mio_output_defaults else ""}[04b1](#post-reset-output-selection), [04b2](#post-reset-output-selection) |
% if has_mio_output_defaults:
| [top configuration][top-configuration]: `pinmux` | [04a1](#post-reset-output-selection), [04a2](#post-reset-output-selection) |
% endif

**RTL**

| File and line | Requirements |
| --- | --- |
| Each output mux in ${pad_output_muxes} sets input 2 to data 0 and enable 0. | [01c2](#mio-pad-outputs), [04b2](#post-reset-output-selection) |
% if has_unused_outsel:
| Each output mux in ${pad_output_muxes} uses an `AlignedMioOutMuxSize` cast to fill unused entries of both vectors with 0. | [01f1](#mio-pad-outputs), [01f2](#mio-pad-outputs) |
% endif
% if restricted_output_routes:
| Each output mux in ${pad_output_muxes} applies `MioOutselLegal` to its inputs, so a restricted selection returns data 0. | [01e2](#mio-pad-outputs) |
% endif
% if "primary" in dio_route_partitions:
| The [primary][pinmux-part-primary] uses its local DIO data and output enables for the DIO pads routed in that partition. | [03a](#dio-pad-outputs), [03b](#dio-pad-outputs) |
% endif
% if "secondary" in dio_route_partitions:
| The [secondary][pinmux-part-secondary] forwards its DIO data and output enables in `s2p_o`. The [primary][pinmux-part-primary] uses them for the DIO pads routed in the secondary. | [03a](#dio-pad-outputs), [03b](#dio-pad-outputs) |
% endif
% if has_dio_jtag_pads:
| [The strap sampler][pinmux-strap-sampling] overrides DIO data and output enable when a TAP owns the pad. | [03a](#dio-pad-outputs), [03b](#dio-pad-outputs) |
% endif

${"##"}# Pad attributes sources

The numbers are the `REQ_ATTR_` requirements.

**Register fields**

| Field | Requirements |
| --- | --- |
| [`MIO_PAD_ATTR`][register-mio-pad-attr], field `invert` | [01a](#attribute-outputs) |
| [`MIO_PAD_ATTR`][register-mio-pad-attr], field `virtual_od_en` | [01b](#attribute-outputs) |
| [`MIO_PAD_ATTR`][register-mio-pad-attr], field `pull_en` | [01c](#attribute-outputs) |
| [`MIO_PAD_ATTR`][register-mio-pad-attr], field `pull_select` | [01d](#attribute-outputs) |
| [`MIO_PAD_ATTR`][register-mio-pad-attr], field `keeper_en` | [01e](#attribute-outputs) |
| [`MIO_PAD_ATTR`][register-mio-pad-attr], field `schmitt_en` | [01f](#attribute-outputs) |
| [`MIO_PAD_ATTR`][register-mio-pad-attr], field `od_en` | [01g](#attribute-outputs) |
| [`MIO_PAD_ATTR`][register-mio-pad-attr], field `input_disable` | [01h](#attribute-outputs) |
| [`MIO_PAD_ATTR`][register-mio-pad-attr], field `slew_rate` | [01i](#attribute-outputs) |
| [`MIO_PAD_ATTR`][register-mio-pad-attr], field `drive_strength` | [01j](#attribute-outputs) |
| [`DIO_PAD_ATTR`][register-dio-pad-attr], field `invert` | [02a](#attribute-outputs) |
| [`DIO_PAD_ATTR`][register-dio-pad-attr], field `virtual_od_en` | [02b](#attribute-outputs) |
| [`DIO_PAD_ATTR`][register-dio-pad-attr], field `pull_en` | [02c](#attribute-outputs) |
| [`DIO_PAD_ATTR`][register-dio-pad-attr], field `pull_select` | [02d](#attribute-outputs) |
| [`DIO_PAD_ATTR`][register-dio-pad-attr], field `keeper_en` | [02e](#attribute-outputs) |
| [`DIO_PAD_ATTR`][register-dio-pad-attr], field `schmitt_en` | [02f](#attribute-outputs) |
| [`DIO_PAD_ATTR`][register-dio-pad-attr], field `od_en` | [02g](#attribute-outputs) |
| [`DIO_PAD_ATTR`][register-dio-pad-attr], field `input_disable` | [02h](#attribute-outputs) |
| [`DIO_PAD_ATTR`][register-dio-pad-attr], field `slew_rate` | [02i](#attribute-outputs) |
| [`DIO_PAD_ATTR`][register-dio-pad-attr], field `drive_strength` | [02j](#attribute-outputs) |
| [`MIO_PAD_ATTR`][register-mio-pad-attr], "This register has WARL behavior since not each pad type may support all attributes." | [03a](#read-back), [03b](#read-back) |
| [`DIO_PAD_ATTR`][register-dio-pad-attr] | [03a](#read-back), [03b](#read-back), [04a](#reset-value), [04b](#reset-value) |
| [`MIO_PAD_ATTR`][register-mio-pad-attr] | [04a](#reset-value), [04b](#reset-value) |

**Documents**

| Section | Requirements |
| --- | --- |
| [hardware-external register interface][reggen-type-rw-hwext] | [01a](#attribute-outputs), [01b](#attribute-outputs), [01c](#attribute-outputs), [01d](#attribute-outputs), [01e](#attribute-outputs), [01f](#attribute-outputs), [01g](#attribute-outputs), [01h](#attribute-outputs), [01i](#attribute-outputs), [01j](#attribute-outputs), [02a](#attribute-outputs), [02b](#attribute-outputs), [02c](#attribute-outputs), [02d](#attribute-outputs), [02e](#attribute-outputs), [02f](#attribute-outputs), [02g](#attribute-outputs), [02h](#attribute-outputs), [02i](#attribute-outputs), [02j](#attribute-outputs) |
| [Pad Attributes][guide-pad-attributes] | [03a](#read-back), [03b](#read-back) |
| [pinmux_part_primary.sv][pinmux-part-primary], `p_regs` loads `MioPadAttrResval` and `DioPadAttrResval`. The `warl_mask` assignments mask software read-back. | [03a](#read-back), [03b](#read-back) |
% if topname == "earlgrey":
| [top configuration][top-configuration]: `pinout` | [04a](#reset-value), [04b](#reset-value) |
% elif topname == "darjeeling":
| [top configuration][top-configuration]: `pinout` | [04a](#reset-value), [04b](#reset-value) |
% elif topname == "englishbreakfast":
| [top configuration][top-configuration]: `pinout` | [04a](#reset-value), [04b](#reset-value) |
% endif
| [pinmux configuration][pinmux-configuration]: `mio_pad_attr_resvals` and `dio_pad_attr_resvals` | [04a](#reset-value) |

${"##"}# Sleep retention sources

The numbers are the `REQ_SLP_` requirements.

**Register fields**

| Field | Requirements |
| --- | --- |
| [`MIO_PAD_SLEEP_EN.EN`][mio-pad-sleep-en-en], "the corresponding bit in MIO_PAD_SLEEP_STATUS will be set to 1" | [01](#setting-the-status-bit) |
| [`MIO_PAD_SLEEP_STATUS.EN`][register], "This register is set to 1 if the deep sleep mode of the corresponding pad has been enabled (MIO_PAD_SLEEP_EN) upon deep sleep entry." | [02](#setting-the-status-bit) |
| [`MIO_PAD_SLEEP_MODE.OUT`][register-mio-pad-sleep-mode], "The pad is driven actively to zero in deep sleep mode." | [03a1](#output-while-retained), [03a2](#output-while-retained) |
| [`DIO_PAD_SLEEP_MODE.OUT`][register-dio-pad-sleep-mode] | [03a1](#output-while-retained), [03a2](#output-while-retained), [03b1](#output-while-retained), [03b2](#output-while-retained), [03c1](#output-while-retained) |
| [`MIO_PAD_SLEEP_MODE.OUT`][register-mio-pad-sleep-mode], "The pad is driven actively to one in deep sleep mode." | [03b1](#output-while-retained), [03b2](#output-while-retained) |
| [`MIO_PAD_SLEEP_MODE.OUT`][register-mio-pad-sleep-mode], "The pad is left undriven in deep sleep mode." | [03c1](#output-while-retained) |
| [`MIO_PAD_SLEEP_MODE.OUT`][register-mio-pad-sleep-mode] | [03c2](#output-while-retained) |
| [`DIO_PAD_SLEEP_MODE.OUT`][register-dio-pad-sleep-mode]. For DIO output data, see the assignment to `dio_out_retreg_d` in [pinmux_part_primary.sv][pinmux-part-primary]. | [03c2](#output-while-retained), [03d2](#output-while-retained) |
| [`MIO_PAD_SLEEP_MODE.OUT`][register-mio-pad-sleep-mode], "Keep last driven value (including high-Z)." | [03d1](#output-while-retained), [03d2](#output-while-retained) |
| [`DIO_PAD_SLEEP_MODE.OUT`][register-dio-pad-sleep-mode]. For DIO output enable, see the assignment to `dio_oe_retreg_d` in [pinmux_part_primary.sv][pinmux-part-primary]. | [03d1](#output-while-retained) |
| [`MIO_PAD_SLEEP_STATUS.EN`][register] and [`DIO_PAD_SLEEP_STATUS.EN`][register]. All fields clear on a write of 0 (`rw0c`). | [05a](#clearing-the-status-bit), [05b](#clearing-the-status-bit) |
| [`MIO_PAD_SLEEP_STATUS`][register] and [`DIO_PAD_SLEEP_STATUS`][register] | [06](#clearing-the-status-bit) |

<%\
# mdBook rewrites testplan chapters only in inline links.
if topname == "englishbreakfast":
    pinmux_testplan = "[Existing pinmux FPV testplan][pinmux-fpv-testplan]"
else:
    pinmux_testplan = "[Existing pinmux FPV testplan](../../data/pinmux_fpv_testplan.hjson)"
%>\
**Documents**

| Section | Requirements |
| --- | --- |
| [Sleep Features][sleep-features] | [01](#setting-the-status-bit), [02](#setting-the-status-bit), [07a](#sleep-mode-writes-while-retained), [07b](#sleep-mode-writes-while-retained) |
| ${pinmux_testplan}: output data 0 for MIO in `MioSleepMode2_A` and for DIO in `DioSleepMode2_A`. | [03c2](#output-while-retained) |
| [Retention Logic][theory-retention-logic] | [03d1](#output-while-retained), [03d2](#output-while-retained), [05a](#clearing-the-status-bit) |
| [reggen: Simultaneous SW and HW access][reggen-simultaneous-sw-and-hw-access], "the software has precedence" | [06](#clearing-the-status-bit) |
| [Retention Logic][theory-retention-logic], "This multiplexor can be configured to be automatically activated upon sleep entry" | [07a](#sleep-mode-writes-while-retained), [07b](#sleep-mode-writes-while-retained) |

**RTL**

| File and line | Requirements |
| --- | --- |
| [pinmux_part_primary.sv][pinmux-part-primary], `(reg2hw.mio_pad_sleep_mode[k].q == 2) ? 1'b0 : mio_out[k];`. This line loads output data 0 into the retention register in `High-Z` mode. | [03c2](#output-while-retained) |
| [pinmux_part_primary.sv][pinmux-part-primary], `(reg2hw.mio_pad_sleep_mode[k].q == 2) ? 1'b0 : mio_oe[k];`. This line loads the retention output enable into the retention register in `Keep` mode. | [03d1](#output-while-retained) |
| [pinmux_part_primary.sv][pinmux-part-primary], `(reg2hw.mio_pad_sleep_mode[k].q == 2) ? 1'b0 : mio_out[k];`. This line loads the retention output data into the retention register in `Keep` mode. | [03d2](#output-while-retained) |

${"##"}# Register block and bus sources

Each number is a `REQ_BUS_` or `REQ_REG_` ID without its `REQ_` prefix.

**Register fields**

| Field | Requirements |
| --- | --- |
| [`ALERT_TEST`][alert-test], bit 0: "Write 1 to trigger one alert event of this kind." | [BUS_07a1](#fatal-alert), [BUS_07a2](#fatal-alert) |
| [`ALERT_TEST`][alert-test], bit 31: "Write 0 to disable alert testing until the next reset." | [BUS_07b](#fatal-alert) |
% if enable_rram_tap:
| [`RRAM_JTAG_SEL`][register-rram-jtag-sel] | [BUS_10e](#error-conditions) |
% else:
| [`WKUP_CAUSE`][register-wkup-cause] | [BUS_10e](#error-conditions) |
% endif

**Documents**

| Section | Requirements |
| --- | --- |
| Each field's reset value in the register description, for example [`MIO_PAD_SLEEP_STATUS`][register] | [REG_01a](#register-fields) |
| [reggen: Configuration and Register Definition File Format][reggen-configuration-and-register-definition-file-format] | [REG_01a](#register-fields), [REG_01b1](#register-fields), [REG_01b3](#register-fields), [REG_01c](#register-fields), [BUS_05](#tl-ul-responses) |
| each field's access type in the register description | [REG_01b1](#register-fields), [REG_01b3](#register-fields), [REG_01c](#register-fields) |
| [reggen: Simultaneous SW and HW access][reggen-simultaneous-sw-and-hw-access] specifies the priority when software and hardware target a field together. | [REG_01b3](#register-fields), [REG_01b4](#register-fields) |
| [register description][register-description]: `async: "clk_aon_i"` only on `WKUP_DETECTOR_EN`, `WKUP_DETECTOR`, `WKUP_DETECTOR_CNT_TH` and `WKUP_CAUSE`, and `clocking` entry `{clock: "clk_i", reset: "rst_ni", primary: true}` | [REG_01d](#register-fields) |
| [Wakeup Features][guide-wakeup-features], "the wakeup detector registers, except WKUP_DETECTOR_PADSEL, live in the slow always-on (AON) clock domain" | [REG_01d](#register-fields) |
| [reggen: Configuration and Register Definition File Format][reggen-configuration-and-register-definition-file-format], `async`: "indicates the register must cross to a different clock domain before use" | [REG_01b2](#register-fields), [REG_01d](#register-fields) |
| [TL-UL: Source ID requirements for device elements][tlul-source-id-requirements-for-device-elements], "All bus devices must simply return the associated `a_source` on the response `d_source` bus." | [BUS_01d](#tl-ul-responses) |
| TileLink 1.9.3, page 39, "Receipt of request messages must result in the eventual receipt of a response message by the requestor." | [BUS_01a](#tl-ul-responses) |
| [TL-UL protocol checker][tlulprotocolchecker] tracks pending requests and checks device responses. | [BUS_01a](#tl-ul-responses), [BUS_01c](#tl-ul-responses) |
| [TL-UL: Explicit Error Cases][tlul-explicit-error-cases] and [Usage of Opcode, Size and Mask][tlul-usage-of-opcode-size-and-mask] describe protocol error cases. The Pinmux-specific list comes from the RTL below. | [BUS_02a](#tl-ul-responses) |
| [reggen: Error responses][reggen-error-responses] describes register-access error cases and the effects of an error response. | [BUS_02a](#tl-ul-responses), [BUS_10a](#error-conditions), [BUS_11](#writes-with-an-error-response) |
| [TL-UL: Usage of User Bits][tlul-usage-of-user-bits], "This is the calculated integrity of the response op code, response size and response error." | [BUS_03a](#tl-ul-responses) |
| [TL-UL: Usage of User Bits][tlul-usage-of-user-bits] specifies the integrity of the response read data. | [BUS_03b](#tl-ul-responses) |
| [register description][register-description]: `countermeasures` entry `BUS.INTEGRITY` | [BUS_03a](#tl-ul-responses), [BUS_03b](#tl-ul-responses) |
| [TL-UL: Usage of User Bits][tlul-usage-of-user-bits] | [BUS_04](#tl-ul-responses) |
| [cip_base_vseq][cip-lib-cip-base-vseq], "verifies that the DUT not only returns an error response (with `d_error` = 1)" | [BUS_04](#tl-ul-responses) |
| [TL-UL: Usage of User Bits][tlul-usage-of-user-bits], "The integrity is checked by downstream consumers to ensure the transaction has not been tampered." | [BUS_05](#tl-ul-responses) |
| [register description][register-description]: `alert_list` entry `fatal_fault`, "This fatal alert is triggered when a fatal TL-UL bus integrity fault is detected." | [BUS_06a](#fatal-alert), [BUS_09](#fatal-alert) |
| [Alerts per Module][comportability-alerts-per-module], "The alert sender continuously transmits alert events until the system is reset." | [BUS_06b](#fatal-alert) |
| [Test Alert Register Creation][comportability-test-alert-register-creation] | [BUS_07a1](#fatal-alert), [BUS_07a2](#fatal-alert) |
% if topname == "earlgrey":
| [Ping Testing][theory-ping-testing], the receiver "waits until the sender responds with a full handshake" | [BUS_08](#fatal-alert) |
| [Ping Testing][theory-ping-testing] | [BUS_09](#fatal-alert) |
% elif topname == "darjeeling":
| [Ping Testing][theory-ping-testing-2], the receiver "waits until the sender responds with a full handshake" | [BUS_08](#fatal-alert) |
| [Ping Testing][theory-ping-testing-2] | [BUS_09](#fatal-alert) |
% elif topname == "englishbreakfast":
| [The shared alert sender][prim-alert-sender] responds to a ping with a full handshake. The [FPV plan][environment-assumptions] defines the receiver model. | [BUS_08](#fatal-alert), [BUS_09](#fatal-alert) |
% endif
| [TL-UL: Usage of Opcode, Size and Mask][tlul-usage-of-opcode-size-and-mask], "All other opcodes are undefined. Bus devices should return an error." | [BUS_10a](#error-conditions) |
| [TL-UL: Explicit Error Cases][tlul-explicit-error-cases]; TileLink 1.9.3 pp. 49${chr(0x2013)}51, "a_address must be aligned to a_size." | [BUS_10b1](#error-conditions), [BUS_10b2](#error-conditions), [BUS_10b3](#error-conditions) |
| [reggen: Error responses][reggen-error-responses], "writes of size 8b or 16b that are not to an address that is 4B aligned return in error." | [BUS_10c](#error-conditions) |
| [reggen: Error responses][reggen-error-responses], "TL-UL writes of size smaller than register size" | [BUS_10d](#error-conditions) |
| [reggen: Error responses][reggen-error-responses], "Accesses to unmapped target addresses that can be fully represented with the internally used address bits typically return an error." | [BUS_10e](#error-conditions) |
| [reggen: Error responses][reggen-error-responses] states that excess address bits are stripped during decoding. | [BUS_10g](#error-conditions) |
| [cip_base_vseq][cip-lib-cip-base-vseq], "will trigger d_error and won't change the CSR/memory value." | [BUS_11](#writes-with-an-error-response) |

**RTL**

| File and line | Requirements |
| --- | --- |
| [tlul_adapter_reg.sv][tlul-adapter-reg] drives `d_error` from the accepted request's `err_internal` and the `error_i` input. In the Pinmux instance, `err_internal` checks write alignment, `tlul_err` and instruction-fetch permission. [pinmux_reg_top.sv][pinmux-reg-top] supplies the integrity result through `reg_error = addrmiss \| wr_err \| intg_err` on `error_i`. | [BUS_02a](#tl-ul-responses) |
| [tlul_err.sv][tlul-err] accepts a partial-write mask that selects only addressed bytes. [pinmux_reg_top.sv][pinmux-reg-top] sets `wr_err` when a byte enable required by the addressed register is missing. Neither mask check tests contiguity. | [BUS_02b](#tl-ul-responses) |
| [tlul_cmd_intg_chk.sv][tlul-cmd-intg-chk] qualifies the integrity error with `a_valid`. [pinmux_reg_top.sv][pinmux-reg-top] includes the result in `reg_error` and latches it in `err_q` for `intg_err_o`. | [BUS_04](#tl-ul-responses), [BUS_06a](#fatal-alert) |
| [pinmux_part_primary.sv][pinmux-part-primary] connects `intg_err_o` to the fatal [alert sender][prim-alert-sender]. The sender latches the fatal request and progresses through `AlertHsPhase1` and `AlertHsPhase2` on the modeled acknowledgments. | [BUS_06a](#fatal-alert) |
| [prim_alert_sender.sv][prim-alert-sender], `assign alert_test_set_d = (alert_clr) ? 1'b0 : alert_test_trigger;`. An alert test during an alert handshake merges into that handshake, and one in the last cycle is dropped. An alert test during a ping handshake stays pending until the next alert handshake. | [BUS_07a2](#fatal-alert) |
| [prim_alert_sender.sv][prim-alert-sender], `state_d = (alert_trigger) ? AlertHsPhase1 : PingHsPhase1;`. An alert test, a cause of a fatal alert, or a pending fatal alert or alert test makes an idle sender start an alert handshake instead. Asserting `rst_ni` clears both pending requests. | [BUS_08](#fatal-alert) |
| [pinmux_reg_top.sv][pinmux-reg-top], `assign intg_err_o = err_q \| intg_err \| reg_we_err;`. This line raises `fatal_fault` on an error of the write-enable one-hot check, as the common TL-UL device-access testplan expects. | [BUS_09](#fatal-alert) |
| In [pinmux_reg_pkg.sv][pinmux-reg-pkg], each `PINMUX_PERMIT` mask includes every byte from byte 0 through the byte containing the register's highest field bit. For a write to the selected register, [pinmux_reg_top.sv][pinmux-reg-top] sets `wr_err` when the corresponding mask ANDed with `~reg_be` has any bit set. | [BUS_10d](#error-conditions) |
| [pinmux_reg_top.sv][pinmux-reg-top], `.en_ifetch_i(prim_mubi_pkg::MuBi4False),`. This line disables instruction fetches, so [tlul_adapter_reg.sv][tlul-adapter-reg] rejects them. RTL: [tlul_err.sv][tlul-err], `assign instr_type_err = prim_mubi_pkg::mubi4_test_invalid(tl_i.a_user.instr_type);`. | [BUS_10f](#error-conditions) |

${"##"}# Register locks sources

The numbers are the `REQ_LOCK_` requirements.

**Register fields**

| Field | Requirements |
| --- | --- |
| [`MIO_PERIPH_INSEL_REGWEN.EN`][mio-periph-insel-regwen-en], "If this is cleared to 0, the corresponding MIO_PERIPH_INSEL is not writable anymore." | [02](#locked-down-registers) |
| [`MIO_PAD_ATTR_REGWEN`][mio-pad-attr-regwen], "If this is cleared to 0, the corresponding MIO_PAD_ATTR is not writable anymore." | [03a](#locked-down-registers), [03b](#locked-down-registers) |

**Documents**

| Section | Requirements |
| --- | --- |
| the `EN` field of each register write enable in the register description, for example [`MIO_PAD_ATTR_REGWEN.EN`][mio-pad-attr-regwen], reset value 1 | [01a](#regwens) |
| [reggen: Configuration and Register Definition File Format][reggen-configuration-and-register-definition-file-format], "The default value should be true" | [01a](#regwens) |
| [reggen: Configuration and Register Definition File Format][reggen-configuration-and-register-definition-file-format], "until at some point software disables future modifications by clearing REGWEN" | [01b](#regwens) |
| [Pad Attributes][guide-pad-attributes], "The configuration can then not be altered anymore until the next system reset." | [01b](#regwens), [03a](#locked-down-registers), [03b](#locked-down-registers) |
| the access type `rw0c` of each `REGWEN` register in the register description | [01c](#regwens) |
| [reggen: Configuration and Register Definition File Format][reggen-configuration-and-register-definition-file-format], `rw0c`: "Read, Write with 0 clears" | [01c](#regwens) |
| [Pinmux Configuration][guide-pinmux-configuration] | [01c](#regwens) |
| [reggen: Configuration and Register Definition File Format][reggen-configuration-and-register-definition-file-format] | [02](#locked-down-registers) |

${"##"}# Wakeup detectors sources

The numbers are the `REQ_WKUP_` requirements.

**Register fields**

| Field | Requirements |
| --- | --- |
| [`WKUP_DETECTOR.MIODIO`][register-wkup-detector] | [01a](#the-watched-signal), [02](#the-watched-signal)${", [21](#the-watched-signal)" if restricted_wakeup_pads else ""} |
| [`WKUP_DETECTOR_PADSEL.SEL`][wkup-detector-padsel-sel] | [01a](#the-watched-signal), [01b](#the-watched-signal), [02](#the-watched-signal)${", [21](#the-watched-signal)" if restricted_wakeup_pads else ""} |
| [`WKUP_DETECTOR.FILTER`][wkup-detector-filter] | [05b](#the-forwarded-value) |
| [`WKUP_DETECTOR.MODE`][register-wkup-detector-mode] | [06](#the-edge-modes), [07](#the-edge-modes), [08](#the-edge-modes), [10a](#the-timed-modes), [10d](#the-timed-modes) |
| [`WKUP_DETECTOR_EN.EN`][wkup-detector-en-en] | [06](#the-edge-modes), [07](#the-edge-modes), [08](#the-edge-modes), [12](#the-enable) |
| [`WKUP_DETECTOR.MODE`][register-wkup-detector-mode]: "Out of range values default to Posedge." | [11](#the-edge-modes) |
| [`WKUP_DETECTOR.MODE`][register-wkup-detector-mode], "when pin is driven HIGH for a certain amount of always-on clock cycles" | [09a](#the-timed-modes) |
| [`WKUP_DETECTOR_CNT_TH.TH`][register-wkup-detector-cnt-th] | [09a](#the-timed-modes), [10a](#the-timed-modes) |
| [`WKUP_CAUSE.CAUSE`][register-wkup-cause] | [14](#the-cause-bit), [17](#the-cause-bit) |
| [`WKUP_CAUSE.CAUSE`][register-wkup-cause], "Write 0 to clear." | [16b1](#the-cause-bit) |
| [Register description][register-description], reset value of `WKUP_CAUSE.CAUSE` | [16b2](#the-cause-bit) |
| The [register description][register-description] assigns `rw0c` to `WKUP_CAUSE.CAUSE`. The [reggen access table][reggen-configuration-and-register-definition-file-format] defines `rw0c` as a write of 0 to clear. | [19b2](#the-aon-copies) |
| [`WKUP_DETECTOR_EN`][wkup-detector-en-en], [`WKUP_DETECTOR`][register-wkup-detector] and [`WKUP_DETECTOR_CNT_TH`][register-wkup-detector-cnt-th], each of which states that the register is synchronized to the always-on clock | [19a1](#the-aon-copies) |
| [`WKUP_CAUSE`][register-wkup-cause], which states that the register is synchronized to the always-on clock | [19b1](#the-aon-copies) |

**Documents**

| Section | Requirements |
| --- | --- |
| [Retention and Wakeup Features][theory-retention-and-wakeup-features] | [01a](#the-watched-signal) |
| [MIO and DIO Signal Categories][theory-mio-and-dio-signal-categories] | [02](#the-watched-signal) |
% if topname == "earlgrey":
| the `pinout.pads` entry `SPI_DEV_CLK` in the [top configuration][top-configuration]: `connection: 'muxed'` | [23](#the-watched-signal) |
% elif topname == "englishbreakfast":
| the `pinout.pads` entry `SPI_DEV_CLK` in the [top configuration][top-configuration]: `connection: 'direct'` | [23](#the-watched-signal) |
% endif
% if restricted_wakeup_pads:
| [Wakeup Features][guide-wakeup-features] and [Wakeup Detectors][theory-wakeup-detectors], which specify the constant-zero input for pads outside the wakeup list | [21](#the-watched-signal) |
% endif
| [Wakeup Detectors][theory-wakeup-detectors] describes the programmable edge and timed detection modes, the cause bit and the wakeup request. | [06](#the-edge-modes), [07](#the-edge-modes), [08](#the-edge-modes), [09a](#the-timed-modes), [10a](#the-timed-modes), [14](#the-cause-bit), [18](#the-wakeup-request) |
| [Wakeup Features][guide-wakeup-features] | [16b1](#the-cause-bit), [19a1](#the-aon-copies), [19a2](#the-aon-copies) |
| [Wakeup Recording][theory-wakeup-recording], which requires each wakeup to stay active until software clears it. | [16a](#the-cause-bit) |
| [reggen: Simultaneous SW and HW access][reggen-simultaneous-sw-and-hw-access], "the software has precedence" | [17](#the-cause-bit) |
| [pinmux interfaces: Inter-Module Signals][interfaces-inter-module-signals] | [18](#the-wakeup-request) |
| [Wakeup Recording][theory-wakeup-recording] | [18](#the-wakeup-request) |
| [Wakeup Features][guide-wakeup-features] describes the clock crossing for a cause clear. | [19b1](#the-aon-copies) |
| [OpenTitan issue #19234][opentitan-issue-19234] records the design clarification that writes to synchronized registers may arrive on the same AON edge, in software order otherwise. The [clock assumptions][clocks] apply to the check. | [20](#the-aon-copies) |
| [Wakeup Features][guide-wakeup-features], which directs software to configure the detectors and then enable them | [20](#the-aon-copies) |

**RTL**

| File and line | Requirements |
| --- | --- |
% if enable_strap_sampling:
| [pinmux_part_primary.sv][pinmux-part-primary] takes the wakeup inputs before JTAG masking and applies the wakeup list. | [01c](#the-watched-signal) |
    % if topname == "earlgrey":
| The [ASIC pinout][mio-pads] identifies `IOA0` (TMS) as wakeup-capable. | [01c](#the-watched-signal) |
    % elif topname == "englishbreakfast":
| The [CW305 pinout][pinout-cw305] identifies `SPI_DEV_CS_L` as TMS, and the [pinmux configuration][pinmux-configuration] enables wakeup on that DIO channel. | [01c](#the-watched-signal) |
    % endif
% endif
| The `AlignedWkupMuxSize` casts in [pinmux_part_primary.sv][pinmux-part-primary] fill unused MIO and DIO mux inputs with 0. | [03](#the-watched-signal) |
% if topname == "earlgrey":
| [pinmux_part_primary.sv][pinmux-part-primary], `mio_wkup_no_scan[k] = 1'b0;`, which replaces the scan clock pad input with 0 in scan mode. | [23](#the-watched-signal) |
| [scan_role_pkg.sv][scan-role-pkg] assigns the `ScanClock` role to `SPI_DEV_CLK`. | [23](#the-watched-signal) |
% elif topname == "englishbreakfast":
| [pinmux_part_primary.sv][pinmux-part-primary] replaces the DIO scan clock input with 0 when `scanmode_i` is `MuBi4True`. | [23](#the-watched-signal) |
| The [Verilator wrapper][chip-englishbreakfast-verilator] imports the DIO scan clock role from the [shared scan role package][scan-role-pkg] through its [core dependency][english-breakfast-verilator-core]. The [CW305 wrapper][chip-englishbreakfast-cw305] assigns `NoScan` to that lane. | [23](#the-watched-signal) |
% endif
| [prim_filter.sv][prim-filter], `assign filter_o = enable_i ? stored_value_q : filter_synced;`, and [prim_flop_2sync.sv][prim-flop-2sync]. While the filter is bypassed, the forwarded value is the synchronizer output, two flops in series outside simulation. | [04](#the-forwarded-value) |
| [prim_filter.sv][prim-filter], `assign filter_o = enable_i ? stored_value_q : filter_synced;`. The filter also updates its stored value while it is bypassed, so turning the filter on passes that stored value. | [05a](#the-forwarded-value), [05d](#the-forwarded-value) |
| [pinmux_reg_top.sv][pinmux-reg-top] connects the synchronized software write strobes and AON reset to the detector registers. | [19a2](#the-aon-copies) |
| [prim_filter.sv][prim-filter], history comparison and reset of `stored_value_q` | [05b](#the-forwarded-value), [05d](#the-forwarded-value) |
| [pinmux_wkup.sv][pinmux-wkup], `filter_out_q <= filter_out_d;` and `if (wkup_en_i) begin`. The sample register and the filter ([prim_filter.sv][prim-filter]) sample in every cycle, and the enable acts only on the pattern match. | [13a](#the-forwarded-value), [13b](#the-forwarded-value), [13c](#the-forwarded-value) |
| [pinmux_wkup.sv][pinmux-wkup] counts the qualifying forwarded levels in `cnt_q`. In either enabled timed mode, `cnt_eq_th` drives `aon_wkup_pulse_o` independently of the input level in the write cycle. [pinmux_part_primary.sv][pinmux-part-primary] wires the pulse to the cause field's `de`. | [09a](#the-timed-modes), [10a](#the-timed-modes) |
| The `cnt_d` assignment in [pinmux_wkup.sv][pinmux-wkup] restarts the count after each cause-bit write. If the forwarded value stays at the programmed level, the detector writes the cause bit again after another full count. | [09d](#the-timed-modes), [10d](#the-timed-modes) |
| [pinmux_wkup.sv][pinmux-wkup], `assign cnt_eq_th = (cnt_q >= wkup_cnt_th_i);`. With a zero threshold this comparison is always true, and the `HighTimed` and `LowTimed` cases drive `aon_wkup_pulse_o` from it whenever `wkup_en_i` is set. | [22](#the-timed-modes) |
| A clear can wait in [prim_reg_cdc_arb.sv][prim-reg-cdc-arb] for a hardware update to complete its handshake across both clocks. | [19b1](#the-aon-copies) |

% if enable_usb_wakeup:
${"##"}# USB wakeup sources

The numbers are the `REQ_USB_` requirements.

**Documents**

| Section | Requirements |
| --- | --- |
| The `inter_module.connect` entries `usbdev.usb_dp_pullup`, `usbdev.usb_dn_pullup`, `usbdev.usb_aon_suspend_req` and `usbdev.usb_aon_wake_ack` in the [top configuration][top-configuration] | [01](#connections) |
| [pinmux interfaces: Inter-Module Signals][interfaces-inter-module-signals] | [01](#connections), [02](#connections) |
| [AON/Wake Interface Pins][theory-aonwake-interface-pins] | [01](#connections), [05a](#connections), [05b](#connections), [06e](#the-pull-ups) |
| The `inter_module.external` entries `pinmux.usb_dppullup_en` and `pinmux.usb_dnpullup_en`, and the `inter_module.connect` entries `usbdev.usb_aon_bus_reset`, `usbdev.usb_aon_sense_lost` and `pinmux.usbdev_wake_detect_active` in the [top configuration][top-configuration] | [02](#connections) |
    % if topname == "earlgrey":
| The `inter_module.connect` entry `usbdev.usb_aon_bus_not_idle` in the [top configuration][top-configuration] | [02](#connections) |
    % endif
| [AON/Wake Interface Pins][theory-aonwake-interface-pins], for the pull-up outputs | [02](#connections) |
| [USB Wakeup Detection Module][theory-usb-wakeup-detection-module] | [04](#connections) |
| [AON/Wake Clocking][theory-aonwake-clocking], "expected to be powered at all times" | [04](#connections) |
| [register description][register-description]: `clocking` | [04](#connections) |
| `pinout.pads` entries `USB_P` and `USB_N`, and `pinmux.signals`, in the [top configuration][top-configuration] | [05a](#connections) |
| The `usbdev_sense` entry in the [pinmux configuration][pinmux-configuration] gives the mux partition and the optional `default_pad` reset selection. | [05b](#connections) |
| [usbdev wake and resume: Suspending][wake-resume-suspending], "The AON module transitions to the active state and takes over the pullup enable." | [06a](#the-active-state) |
| [USB device description][usb-device-description]: `wake_control.suspend_req` | [06a](#the-active-state) |
| [usbdev interfaces: Inter-Module Signals][interfaces-inter-module-signals-2] describes suspend, wake acknowledge and the wake request interface. The RTL below supplies the exact wake request rule. | [06a](#the-active-state), [06b](#the-active-state), [06h2](#the-wake-events), [06j](#the-wake-events) |
| [usbdev wake and resume: Resuming][wake-resume-resuming], "The AON module stops monitoring events and controlling the pull-ups" | [06b](#the-active-state) |
| [USB device description][usb-device-description]: `wake_control.wake_ack` | [06b](#the-active-state) |
| [AON/Wake Interface Pins][theory-aonwake-interface-pins], "The AON/Wake module then modifies these pullup signals when it is activated" | [06d](#the-pull-ups) |
| [usbdev wake and resume: Resuming][wake-resume-resuming] | [06d](#the-pull-ups) |
| [usbdev wake and resume: Overview][wake-resume-overview], "maintains the pull-up state" | [06e](#the-pull-ups) |
| [pinmux interfaces: Inter-Module Signals][interfaces-inter-module-signals], "needs to be maintained in low-power mode" | [06e](#the-pull-ups) |
    % if topname == "earlgrey":
| [chip USB device testplan][chip-usb-device-testplan]: `chip_sw_usbdev_aon_pullup` | [06e](#the-pull-ups) |
    % endif
| [Optional external AON/Wake functionality][theory-optional-external-aonwake-functionality] | [06f1](#the-wake-events) |
| [USB Link State][theory-usb-link-state] | [06f1](#the-wake-events) |
| [AON/Wake Clocking][theory-aonwake-clocking] | [06f1](#the-wake-events) |
| `wake_events.bus_not_idle`, `wake_events.bus_reset` and `wake_events.disconnected` in [USB device description][usb-device-description], "while monitoring events" | [06f1](#the-wake-events) |
| [`aon_wake_resume`](../../../../../ip/usbdev/data/usbdev_testplan.hjson#aon_wake_resume), [`aon_wake_reset`](../../../../../ip/usbdev/data/usbdev_testplan.hjson#aon_wake_reset) and [`aon_wake_disconnect`](../../../../../ip/usbdev/data/usbdev_testplan.hjson#aon_wake_disconnect) in [usbdev_testplan.hjson](../../../../../ip/usbdev/data/usbdev_testplan.hjson) | [06f1](#the-wake-events) |
| [pinmux interfaces: Inter-Module Signals][interfaces-inter-module-signals], "while monitoring" | [06f1](#the-wake-events) |
| [usbdev wake and resume: Resuming][wake-resume-resuming], "The AON module also clears the stored events." | [06h2](#the-wake-events) |

**RTL**

| File and line | Requirements |
| --- | --- |
| [pinmux_part_primary.sv][pinmux-part-primary], `u_usbdev_aon_wake` connections for the wakeup request and active state | [02](#connections) |
| [pinmux_part_primary.sv][pinmux-part-primary] connects the primary mux output selected by `TargetCfg.usb_sense_idx` to `u_usbdev_aon_wake.usb_sense_i`. | [05b](#connections) |
    % if topname == "earlgrey":
| [chip_earlgrey_asic.sv][chip-earlgrey-asic] connects the two pads to usbdev's D+ and D- DIO inputs. [top_earlgrey_pkg.sv][top-earlgrey-pkg-sv] defines their DIO indices. | [05a](#connections) |
    % elif topname == "englishbreakfast":
| [chip_englishbreakfast_cw305.sv][chip-englishbreakfast-cw305] connects the two pads to usbdev's D+ and D- DIO inputs. [top_englishbreakfast_pkg.sv][top-englishbreakfast-pkg] defines their DIO indices. | [05a](#connections) |
| [englishbreakfast_pd_main.sv][english-breakfast-pinmux-integration] leaves `usbdev_bus_not_idle_o` unconnected and ties usbdev's `usb_aon_bus_not_idle_i` input low. The pinmux output still reports the event. | [02](#connections) |
| [englishbreakfast_pd_main.sv][english-breakfast-pinmux-integration] connects `MioInUsbdevSense` from the primary mux to usbdev's `cio_sense_i`. | [05b](#connections) |
    % endif
| [usbdev_aon_wake.sv][usbdev-aon-wake], `aon_dppullup_en_q` and `aon_dnpullup_en_q` hold the captured values while active. The [USB disconnect testplan](../../../../../ip/usbdev/data/usbdev_testplan.hjson#aon_wake_disconnect) calls for the module to disable the D+ pull-up while the module is still active. | [06k](#the-pull-ups) |
| [usbdev_aon_wake.sv][usbdev-aon-wake] enables all three filters and sets `.Cycles(4)` for `filter_activity` and `.Cycles(3)` for `filter_bus_reset` and `filter_sense`. [prim_filter.sv][prim-filter] clears the history and stored value on reset and updates `stored_value_q` when `stored_vector_d` is all 0s or all 1s. | [06f3](#the-wake-events), [06f4](#the-wake-events) |
| In [usbdev_aon_wake.sv][usbdev-aon-wake], `proc_reg_events` clears on reset and otherwise clocks the three event bits and request together. Their next-state expressions use the same active qualifier. The request ORs the three filter results with its own feedback, so its stored value equals the OR of the three sticky event bits after reset. | [06f2](#the-wake-events), [06h1](#the-wake-events), [06j](#the-wake-events), [08](#the-wake-events) |
| [usbdev_aon_wake.sv][usbdev-aon-wake], lines 122${chr(0x2013)}127 and 162${chr(0x2013)}165 clear the event and active registers on `rst_aon_ni`. | [07](#the-active-state) |

% endif
% if enable_strap_sampling:

${"##"}# Strap sampling sources

The numbers are the `REQ_STRAP_` requirements.

**Documents**

| Section | Requirements |
| --- | --- |
| [Strap Sampling and TAP Isolation][theory-strap-sampling-and-tap-isolation] specifies the sampling opportunities at boot and during continuous sampling. | [01](#sampling-at-the-strap-pulse), [02a](#sampling-at-the-strap-pulse), [02b](#sampling-at-the-strap-pulse), [03b](#continuous-sampling) |
| [Strap Sampling and TAP Isolation][theory-strap-sampling-and-tap-isolation], "Sampled continuously after life cycle initialization." | [03a](#continuous-sampling) |
| [Strap Sampling and TAP Isolation][theory-strap-sampling-and-tap-isolation], "Sampled once after life cycle initialization" | [05](#between-samples-and-after-reset) |
| [Strap Sampling and TAP Isolation][theory-strap-sampling-and-tap-isolation] | [06](#between-samples-and-after-reset) |
| [Non-debug Module Reset][theory-non-debug-module-reset], "not reset as part of a non-debug module (NDM) reset" | [07](#between-samples-and-after-reset) |
| The NDM reset tree in [Clock and reset domains](#clock-and-reset-domains) | [07](#between-samples-and-after-reset) |
| [register description][register-description]: `param_list` entry `SecVolatileRawUnlockEn` | [08](#between-samples-and-after-reset) |
| [register description][register-description]: `inter_signal_list` entry `strap_en_override`, "Otherwise this signal is unused." | [08](#between-samples-and-after-reset) |

**RTL**

| File and line | Requirements |
| --- | --- |
| [pinmux_strap_sampling.sv][pinmux-strap-sampling] registers `strap_en_i` in `strap_en_q`. The `strap_en_q \|\| tap_sampling_en` condition enables strap 0 even when hold blocks continuous sampling. The mux reads the pad in that cycle and `tap_strap_q[0]` captures it at the next edge. | [01](#sampling-at-the-strap-pulse) |
| [pinmux_strap_sampling.sv][pinmux-strap-sampling] applies a strict On test to `pinmux_hw_debug_en[HwDebugEnSample]` to qualify `rv_strap_sample_en` in both sampling paths. The `tap_strap_d[1]` mux selects the pad when qualified and otherwise feeds back `tap_strap_q[1]`. | [02a](#sampling-at-the-strap-pulse), [02b](#sampling-at-the-strap-pulse), [03b](#continuous-sampling) |
| [pinmux_strap_sampling.sv][pinmux-strap-sampling] resets both TAP straps to 0 with `tap_strap_q <= '0;`. | [06](#between-samples-and-after-reset) |
    % if topname == "earlgrey":
| [top_pkg.sv][top-pkg] | [08](#between-samples-and-after-reset) |
    % elif topname == "englishbreakfast":
| [top_englishbreakfast.sv][english-breakfast-top] defines the default for `SecPinmuxVolatileRawUnlockEn`. | [08](#between-samples-and-after-reset) |
    % endif

${"##"}# Latched debug enable sources

The numbers are the `REQ_DBG_` requirements.

**Documents**

| Section | Requirements |
| --- | --- |
| [Non-debug Module Reset][theory-non-debug-module-reset], "samples the `lc_hw_debug_en` state when the strap sampling pulse is asserted" | [01a](#setting-and-holding), [01b](#setting-and-holding) |
| [pinmux interfaces: Inter-Module Signals][interfaces-inter-module-signals] | [01a](#setting-and-holding), [01b](#setting-and-holding), [08a](#setting-and-holding), [08b](#setting-and-holding), [03a](#clearing) |
| [Non-debug Module Reset][theory-non-debug-module-reset], "the `lc_hw_debug_en` state needs to be memorized" | [02a1](#setting-and-holding) |
| [Non-debug Module Reset][theory-non-debug-module-reset], "not reset as part of a non-debug module (NDM) reset" | [02b](#setting-and-holding) |
| the reset manager's [system reset tree][theory-system-reset-tree] | [02b](#setting-and-holding) |
| [life cycle controller description][life-cycle-controller-description]: `inter_signal_list` entry `lc_hw_debug_en`, "This signal is Off while lc_ctrl is in reset." | [08a](#setting-and-holding), [08b](#setting-and-holding) |
| the reset tree under [full reset](#clock-and-reset-domains) | [08a](#setting-and-holding), [08b](#setting-and-holding) |
| [Non-debug Module Reset][theory-non-debug-module-reset], "clears the sampled `lc_hw_debug_en` whenever any of `lc_check_byp_en`, `lc_escalate_en` or `lc_hw_debug_clr` is not Off" | [03a](#clearing), [03b](#clearing) |
| [HW_DEBUG_CLR][theory-hw-debug-clr], "A module must clear the flop whenever HW_DEBUG_CLR is not OFF." | [03a](#clearing), [03b](#clearing) |
| [life cycle controller interfaces: Control Signal Propagation][interfaces-control-signal-propagation] | [03a](#clearing), [03b](#clearing) |
| [pinmux interfaces: Inter-Module Signals][interfaces-inter-module-signals], "This is the latched version of lc_hw_debug_en_i" | [07a](#output) |
| [register description][register-description]: `countermeasures` entry `PINMUX_HW_DEBUG_EN.INTERSIG.MUBI` | [07a](#output), [07b](#output) |

**RTL**

| File and line | Requirements |
| --- | --- |
| The [hardened OR][prim-lc-or-hardened] in [pinmux_strap_sampling.sv][pinmux-strap-sampling] sets `hw_debug_en_set` to Off when neither the masked strap pulse nor the stored enable is strictly On. [The life cycle AND][lc-ctrl-pkg] preserves Off through clear gating, and the [sender][prim-lc-sender] captures it at the next clock edge. | [02a2](#setting-and-holding), [03c](#clearing) |
| [The life cycle sender][prim-lc-sender] resets the stored value to Off. With stored Off, [the strap sampler][pinmux-strap-sampling] can set it On only when the masked debug input passes the hardened OR's strict On test and clear gating permits it. | [08a](#setting-and-holding), [08b](#setting-and-holding) |
| [pinmux_strap_sampling.sv][pinmux-strap-sampling], `assign pinmux_hw_debug_en_d = lc_tx_and_hi(hw_debug_en_set, hw_debug_en_gating);`. An Off operand of `lc_tx_and_hi` makes its result Off, even if the other operand is invalid. The RTL comment states that the result "may be different from OFF". | [03a](#clearing), [03b](#clearing) |
| An invalid clear makes `hw_debug_en_gating` non-On in [pinmux_strap_sampling.sv][pinmux-strap-sampling]. The [life cycle AND][lc-ctrl-pkg] can preserve an invalid encoding and cannot return On for that input. The [sender][prim-lc-sender] captures the result once and the `HwDebugEnRvDmOut` copy reaches `pinmux_hw_debug_en_o` without another register. | [07b](#output) |

${"##"}# TAP selection and the JTAG pads sources

The numbers are the `REQ_TAP_` requirements.

**Documents**

| Section | Requirements |
| --- | --- |
| [Strap Sampling and TAP Isolation][theory-strap-sampling-and-tap-isolation], "isolate the TAPs in certain life cycle states" | [01a](#tap-requests), [01b](#tap-requests), [01c](#tap-requests), [01d](#tap-requests) |
    % if topname == "earlgrey":
| [top configuration][top-configuration]: `inter_module.connect` for `pinmux.lc_jtag` and `pinmux.rv_jtag`, and `inter_module.top` for `pinmux.dft_jtag` | [01a](#tap-requests), [01b](#tap-requests), [01c](#tap-requests), [01d](#tap-requests) |
    % endif
    % if tap_pad_source:
| ${tap_pad_source} | [01a](#tap-requests), [01b](#tap-requests), [01c](#tap-requests), [01d](#tap-requests), [08a](#the-jtag-pads), [08b](#the-jtag-pads), [09](#the-jtag-pads) |
    % endif
| [register description][register-description]: `countermeasures` entry `TAP.MUX.LC_GATED` | [01b](#tap-requests), [01c](#tap-requests) |
| [Strap Sampling and TAP Isolation][theory-strap-sampling-and-tap-isolation], "which TAP should be multiplexed onto the JTAG IOs" | [06a1](#the-jtag-pads), [06a2](#the-jtag-pads) |
    % if tap_pad_source:
| ${tap_pad_source} entry `tdo` | [06a1](#the-jtag-pads), [06a2](#the-jtag-pads) |
    % endif
| [Retention Logic][theory-retention-logic] | [06a1](#the-jtag-pads), [06a2](#the-jtag-pads), [07a](#the-jtag-pads) |
    % if enable_rram_tap and topname == "earlgrey":
| The TAPs' JTAG port takes TCK, TMS, TRST_N and TDI as inputs and drives only TDO and its enable ([`rv_dm` interfaces: JTAG][interfaces-jtag]; [JTAG request and response fields][jtag-pkg]). The RRAM TAP's port has the same JTAG type ([pinmux interfaces: Inter-Module Signals][interfaces-inter-module-signals]). [top configuration][top-configuration]: `targets.asic.pinmux.special_signals` | [07a](#the-jtag-pads) |
    % endif
| [Strap Sampling and TAP Isolation][theory-strap-sampling-and-tap-isolation] specifies the attribute override, including the Schmitt trigger exception for TCK and TRST_N. | [08a](#the-jtag-pads), [08b](#the-jtag-pads) |
| [Strap Sampling and TAP Isolation][theory-strap-sampling-and-tap-isolation] states that the override leaves the pad attribute registers unchanged. | [09](#the-jtag-pads) |
| [life cycle controller interfaces: Control Signal Propagation][interfaces-control-signal-propagation], "all values different from ON must be interpreted as OFF in RTL" | [05a](#life-cycle-enables-and-the-ndm-reset), [05b](#life-cycle-enables-and-the-ndm-reset) |
| [register description][register-description]: `countermeasures` entry `LC_DFT_EN.INTERSIG.MUBI` | [05a](#life-cycle-enables-and-the-ndm-reset) |
| [register description][register-description]: `countermeasures` entry `LC_HW_DEBUG_EN.INTERSIG.MUBI` | [05b](#life-cycle-enables-and-the-ndm-reset) |
| [Non-debug Module Reset][theory-non-debug-module-reset] specifies that the RISC-V TAP uses sampled `lc_hw_debug_en`, and that `rv_dm` uses the live enable on its bus side. | [12a](#life-cycle-enables-and-the-ndm-reset), [12b](#life-cycle-enables-and-the-ndm-reset) |
| [`rv_dm` interfaces: Life Cycle Control][interfaces-life-cycle-control] | [12a](#life-cycle-enables-and-the-ndm-reset), [12b](#life-cycle-enables-and-the-ndm-reset) |
| [life cycle controller description][life-cycle-controller-description]: `inter_signal_list` entry `lc_hw_debug_en`, "this signal should be flopped outside the NDM reset domain" | [12a](#life-cycle-enables-and-the-ndm-reset), [12b](#life-cycle-enables-and-the-ndm-reset) |
    % if topname == "earlgrey":
| [top configuration][top-configuration]: `inter_module.connect` entry `pinmux.rv_jtag` | [12a](#life-cycle-enables-and-the-ndm-reset), [12b](#life-cycle-enables-and-the-ndm-reset) |
    % endif
| The NDM reset tree in [Clock and reset domains](#clock-and-reset-domains) | [12a](#life-cycle-enables-and-the-ndm-reset), [12b](#life-cycle-enables-and-the-ndm-reset) |

**RTL**

| File and line | Requirements |
| --- | --- |
| [pinmux_strap_sampling.sv][pinmux-strap-sampling] takes `jtag_req.tck` directly from `in_padring_i[TargetCfg.tck_idx]`. Each [JTAG buffer][pinmux-jtag-buf] gates that value with its registered TAP enable, independently of the scan-mode mux for TRST_N. | [01a](#tap-requests) |
| [pinmux_strap_sampling.sv][pinmux-strap-sampling], `rv_jtag_req.tms   = 1'b0;`. The TAP selection logic sets TMS and TDI of every request to 0 and passes the pads only to the enabled TAP. | [01b](#tap-requests), [01c](#tap-requests) |
| The [strap sampler's TRST_N mux][pinmux-strap-sampling] selects `in_padring_i[TargetCfg.trst_idx]` in functional mode. Each [JTAG buffer][pinmux-jtag-buf] gates the mux output with its registered TAP enable in either mode. | [01d](#tap-requests) |
| [The primary][pinmux-part-primary] connects `rst_sys_ni` to the strap sampler's `rst_ni`. In scan mode, the [strap sampler's TRST_N mux][pinmux-strap-sampling] selects that reset. The [JTAG buffer][pinmux-jtag-buf] gates the result with each TAP's registered enable. | [13](#tap-requests) |
| [pinmux_strap_sampling.sv][pinmux-strap-sampling], `assign out_padring_o[k] = (jtag_en) ? jtag_rsp.tdo    : out_core_i[k];` and `assign oe_padring_o[k]  = (jtag_en) ? jtag_rsp.tdo_oe : oe_core_i[k];`. [pinmux_part_primary.sv][pinmux-part-primary] applies sleep retention before the JTAG override, so on an asleep TDO pad `tdo` and `tdo_oe` replace the retained values. | [06a1](#the-jtag-pads), [06a2](#the-jtag-pads) |
| [pinmux_strap_sampling.sv][pinmux-strap-sampling] assigns `out_padring_o[k]` and `oe_padring_o[k]` to 0 while `jtag_en` is high on a JTAG input pad. [pinmux_part_primary.sv][pinmux-part-primary] applies retention before the JTAG override${" and selects bypass values after it when the pad's bypass enable is high" if enable_boundary_scan_bypass else ""}. | [07a](#the-jtag-pads), [07b](#the-jtag-pads) |

    % if enable_rram_tap:
${"##"}# RRAM TAP sources

The numbers are the `REQ_RRAM_` requirements.

**Register fields**

| Field | Requirements |
| --- | --- |
| [`RRAM_JTAG_SEL`][register-rram-jtag-sel] | [01a](#requests-to-the-rram-tap), [01b](#requests-to-the-rram-tap), [04](#enable-conditions), [06a](#enable-conditions), [06b](#enable-conditions) |
| [`RRAM_JTAG_SEL`][register-rram-jtag-sel], "A reset clears this register." | [05](#enable-conditions) |

**Documents**

| Section | Requirements |
| --- | --- |
| [Strap Sampling and TAP Isolation][theory-strap-sampling-and-tap-isolation], "the TAP strap value 0 selects the RRAM TAP" | [01a](#requests-to-the-rram-tap), [01b](#requests-to-the-rram-tap), [04](#enable-conditions) |
| [pinmux interfaces: Inter-Module Signals][interfaces-inter-module-signals] | [01a](#requests-to-the-rram-tap), [01b](#requests-to-the-rram-tap) |
| [register description][register-description]: `countermeasures` entry `TAP.MUX.LC_GATED` | [01a](#requests-to-the-rram-tap), [01b](#requests-to-the-rram-tap) |
        % if topname == "earlgrey":
| [top configuration][top-configuration]: `inter_module.connect` entry `pinmux.rram_jtag` | [01a](#requests-to-the-rram-tap), [01b](#requests-to-the-rram-tap) |
| [top configuration][top-configuration]: `targets.asic.pinmux.special_signals` | [01a](#requests-to-the-rram-tap), [01b](#requests-to-the-rram-tap), [09a](#requests-to-the-rram-tap), [09b](#requests-to-the-rram-tap) |
        % endif
| [Strap Sampling and TAP Isolation][theory-strap-sampling-and-tap-isolation], "When the RRAM TAP is deselected, TMS and TDI drop to 0 one clock cycle before TCK stops." | [09a](#requests-to-the-rram-tap) |
| [Strap Sampling and TAP Isolation][theory-strap-sampling-and-tap-isolation] | [05](#enable-conditions) |
| [life cycle controller interfaces: Control Signal Propagation][interfaces-control-signal-propagation], "all values different from ON must be interpreted as OFF in RTL" | [04](#enable-conditions) |
| [register description][register-description]: `countermeasures` entry `LC_NVM_DEBUG_EN.INTERSIG.MUBI` | [04](#enable-conditions) |
| [Strap Sampling and TAP Isolation][theory-strap-sampling-and-tap-isolation], "The other TAPs are not affected" | [06a](#enable-conditions), [06b](#enable-conditions) |
| [Strap Sampling and TAP Isolation][theory-strap-sampling-and-tap-isolation], "Unlike the RISC-V TAP, the RRAM TAP is not cut off during a life cycle transition." | [07](#enable-conditions) |
| [Non-debug Module Reset][theory-non-debug-module-reset] | [07](#enable-conditions) |

**RTL**

| File and line | Requirements |
| --- | --- |
| [pinmux_strap_sampling.sv][pinmux-strap-sampling] routes the TCK pad input to `rram_jtag_req.tck` regardless of whether scan mode is active. The [JTAG buffer][pinmux-jtag-buf] gates that clock with `rram_tap_en_q`. | [09a](#requests-to-the-rram-tap) |
| The [strap sampler's TRST_N mux][pinmux-strap-sampling] selects the TRST_N pad in functional mode. The [JTAG buffer][pinmux-jtag-buf] gates `rram_jtag_req.trst_n` with `rram_tap_en_q` in functional and scan modes. | [09b](#requests-to-the-rram-tap) |

    % endif
${"##"}# DFT straps sources

The numbers are the `REQ_DFT_` requirements.

**Documents**

| Section | Requirements |
| --- | --- |
| [Strap Sampling and TAP Isolation][theory-strap-sampling-and-tap-isolation], "Sampled once after life cycle initialization" | [01a](#sampling), [01b](#sampling) |
| [pinmux interfaces: Inter-Module Signals][interfaces-inter-module-signals] | [01a](#sampling), [01b](#sampling), [02b](#between-samples) |
| [Manufacturing States][device-life-cycle-manufacturing-states] | [01a](#sampling) |
    % if tap_pad_source:
| ${tap_pad_source} | [01b](#sampling), [03a](#between-samples), [03b](#between-samples) |
    % endif
| [Strap Sampling and TAP Isolation][theory-strap-sampling-and-tap-isolation], "Once at boot" | [02a](#between-samples), [02b](#between-samples) |
| [Non-debug Module Reset][theory-non-debug-module-reset] | [02a](#between-samples), [02b](#between-samples) |
| [top configuration][top-configuration]: `module.pinmux` | [02a](#between-samples), [02b](#between-samples) |
    % if has_chip_life_cycle_peer:
| [chip testplan](../../../../../top_earlgrey/data/chip_testplan.hjson#chip_sw_tap_strap_sampling): `chip_sw_tap_strap_sampling` | [03a](#between-samples), [03b](#between-samples) |
    % endif

**RTL**

| File and line | Requirements |
| --- | --- |
| [pinmux_strap_sampling.sv][pinmux-strap-sampling] buffers `dft_hold_tap_sel_i` with `prim_buf`. The DFT sample enable requires the registered strap pulse, strict On from the synchronized DFT enable, and the buffered hold signal at 0. | [01a](#sampling), [01b](#sampling) |
| [pinmux_strap_sampling.sv][pinmux-strap-sampling] resets `dft_strap_q` and `dft_strap_valid_q` to 0 and holds both until a sample. | [03a](#between-samples), [03b](#between-samples) |

% endif
% if enable_boundary_scan_bypass:
${"##"}# Boundary scan bypass sources

The numbers are the `REQ_BSCAN_` requirements.

**Documents**

| Source | Requirements |
| --- | --- |
| [Boundary Scan Bypass][theory-boundary-scan-bypass] | [01a](#boundary-scan-bypass-requirements), [01b](#boundary-scan-bypass-requirements), [01c](#boundary-scan-bypass-requirements), [02a](#boundary-scan-bypass-requirements), [04](#boundary-scan-bypass-requirements) |
    % if topname == "earlgrey":
| [Boundary Scan Bypass][theory-boundary-scan-bypass] describes the interconnect and isolation. | [02b](#boundary-scan-bypass-requirements), [02c](#boundary-scan-bypass-requirements), [03a](#boundary-scan-bypass-requirements) |
| The [secondary's DFT integration note][pinmux-part-secondary] assigns the reset behavior to the DFT drivers that replace the tie-offs. | [03b](#boundary-scan-bypass-requirements) |
    % endif
| [Life cycle control signal propagation][interfaces-control-signal-propagation] | [02a](#boundary-scan-bypass-requirements) |
    % if topname == "earlgrey":
| [Earl Grey top configuration][top-configuration], `enable_boundary_scan_bypass` and the `lc_ctrl.lc_dft_en` connection to `pinmux.lc_boundary_scan_en` | [02b](#boundary-scan-bypass-requirements) |
    % endif

**RTL**

| File and line | Requirements |
| --- | --- |
| [pinmux_part_primary.sv][pinmux-part-primary], `gen_bs_bypass` selects the final data, output enable and attributes. | [01a](#boundary-scan-bypass-requirements), [01b](#boundary-scan-bypass-requirements), [01c](#boundary-scan-bypass-requirements) |
| [pinmux_part_secondary.sv][pinmux-part-secondary], `u_prim_lc_sync_boundary_scan_en` and `u_prim_and2_bs_bypass_en` synchronize the life cycle enable and gate the pad requests. | [02a](#boundary-scan-bypass-requirements) |
    % if topname == "earlgrey":
| [top_earlgrey.sv][top-earlgrey-sv] connects `pinmux_s2p_o` and `pinmux_s2p_i` to the same `pinmux_s2p` interface. | [02c](#boundary-scan-bypass-requirements) |
    % endif
| [pinmux_part_secondary.sv][pinmux-part-secondary], `assign bs_bypass_attr_buf[io] = attr_raw & warl_mask;`. | [05a](#boundary-scan-bypass-requirements), [05b](#boundary-scan-bypass-requirements) |

% endif
${"##"} Sources

<%\
rtl_sources = ["[pinmux_part_primary.sv][pinmux-part-primary]"]
if (has_secondary_mio_inputs or has_secondary_mio_outputs
        or "secondary" in dio_route_partitions or enable_boundary_scan_bypass):
    rtl_sources.append("[pinmux_part_secondary.sv][pinmux-part-secondary]")
rtl_sources += [
    "[wakeup detector][pinmux-wkup]",
    "[pinmux_reg_top.sv][pinmux-reg-top]",
    "[tlul_adapter_reg.sv][tlul-adapter-reg]",
    "[tlul_err.sv][tlul-err]",
    "[prim_filter.sv][prim-filter]",
]
if enable_strap_sampling:
    rtl_sources.extend([
        "[strap sampling][pinmux-strap-sampling]",
        "[pinmux_jtag_buf.sv][pinmux-jtag-buf]",
        "[jtag_pkg.sv][jtag-pkg]",
    ])
if enable_usb_wakeup:
    rtl_sources.append("[usbdev_aon_wake.sv][usbdev-aon-wake]")

chip_testplan = ""
if topname == "earlgrey":
    chip_testplan = ", [chip testplan](../../../../data/chip_testplan.hjson)"
elif topname == "darjeeling":
    chip_testplan = ", [chip testplan][]"
%>\
| Source | Documents | Verification basis |
| --- | --- | --- |
| The pinmux specification | [theory of operation][theory-of-operation], [programmer's guide][programmer-s-guide], [interfaces][interfaces-4], [registers][register], [register description][register-description] | Specified feature and register behavior |
| RTL | ${", ".join(rtl_sources)} | Implementation behavior for requirements marked *RTL* |
| Top configuration | [top description][top-configuration], [pinmux configuration][pinmux-configuration]${", [top-level design document][design]" if topname == "earlgrey" else ""} | Pad roles and types, reset attributes, selector ranges, clocks and resets |
| Power and reset | [power manager][theory], [reset manager][theory-2] | Clock, reset and wakeup interfaces |
% if topname == "darjeeling":
| Alert protocol | [alert handler theory of operation][theory-6] | Alert sender and receiver protocol |
% elif topname == "earlgrey":
| Alert protocol | [alert handler theory of operation][theory-3] | Alert sender and receiver protocol |
% elif topname == "englishbreakfast":
| Alert protocol | [Shared alert sender][prim-alert-sender], [FPV plan][environment-assumptions] | Alert sender protocol and modeled receiver |
% endif
% if enable_strap_sampling:
| Test and debug interfaces | [life cycle controller][theory-4], [life cycle interfaces][interfaces], [programmer's guide][guide], [life cycle description][life-cycle-controller-description], [life cycle specification][device-life-cycle], [`rv_dm` interfaces][interfaces-2] | Life cycle controls and debug interfaces at the pinmux boundary |
% endif
% if enable_usb_wakeup:
| USB interfaces | [usbdev][theory-5], [usbdev interfaces][interfaces-3], [wake and resume][wake-resume], [usbdev register description][usb-device-description] | USB wakeup protocol and interface responsibilities |
% endif
| Common rules | [hardware interface conventions][comportability], [TL-UL][tilelink-uncached-lightweight], the TileLink specification 1.9.3, [register generator][register-generator], [Comportable IP (CIP) library][comportable-ip-cip-library] | Bus responses, register behavior and alerts |
| Existing testplans | ${pinmux_testplan}${chip_testplan}${", [usbdev testplan](../../../../../ip/usbdev/data/usbdev_testplan.hjson)" if enable_usb_wakeup else ""}${", [chip usbdev testplan][chip-usb-device-testplan]" if topname == "earlgrey" and enable_usb_wakeup else ""} | Existing assertions and tests used as evidence |

[pinmux-reg-pkg]: ../../rtl/pinmux_reg_pkg.sv
[pinmux-pkg]: ../../rtl/pinmux_pkg.sv
[pinmux-part-secondary]: ../../rtl/pinmux_part_secondary.sv
[theory-retention-logic]: ../theory_of_operation.md#retention-logic
[fpv-plan]: README.md
[verification-boundary]: README.md#verification-boundary
[out-of-scope]: README.md#out-of-scope
[clocks]: README.md#clocks
[register-mio-pad-attr]: ../registers.md#mio_pad_attr
[register-dio-pad-attr]: ../registers.md#dio_pad_attr
[guide-pad-attributes]: ../programmers_guide.md#pad-attributes
[pinmux-part-primary]: ../../rtl/pinmux_part_primary.sv
[reggen-type-rw-hwext]: ../../../../../../util/reggen/README.md#type-rw-hwext
[prim-pad-attr]: ../../../../../ip/prim_generic/rtl/prim_pad_attr.sv
[theory-generic-pad-wrapper]: ../theory_of_operation.md#generic-pad-wrapper
[register]: ../registers.md
[prim-alert-sender]: ../../../../../ip/prim/rtl/prim_alert_sender.sv
[checker-timing]: README.md#checker-timing
[pinmux-wkup]: ../../rtl/pinmux_wkup.sv
[environment-assumptions]: README.md#environment-assumptions
[register-wkup-detector]: ../registers.md#wkup_detector
[register-wkup-detector-cnt-th]: ../registers.md#wkup_detector_cnt_th
[guide-wakeup-features]: ../programmers_guide.md#wakeup-features
[interfaces-control-signal-propagation]: ../../../../../ip/lc_ctrl/doc/interfaces.md#control-signal-propagation
% if enable_strap_sampling:
[pinmux-strap-sampling]: ../../rtl/pinmux_strap_sampling.sv
% endif
[interfaces-inter-module-signals]: ../interfaces.md#inter-module-signals
[comportability-security-countermeasures]: ../../../../../../doc/contributing/hw/comportability/README.md#security-countermeasures
[register-mio-periph-insel]: ../registers.md#mio_periph_insel
[theory-muxing-matrix]: ../theory_of_operation.md#muxing-matrix
[guide-pinmux-configuration]: ../programmers_guide.md#pinmux-configuration
[theory-mio-and-dio-signal-categories]: ../theory_of_operation.md#mio-and-dio-signal-categories
[register-mio-outsel]: ../registers.md#mio_outsel
[register-mio-pad-sleep-mode]: ../registers.md#mio_pad_sleep_mode
[register-dio-pad-sleep-mode]: ../registers.md#dio_pad_sleep_mode
[reggen-simultaneous-sw-and-hw-access]: ../../../../../../util/reggen/README.md#simultaneous-sw-and-hw-access
[reggen-configuration-and-register-definition-file-format]: ../../../../../../util/reggen/README.md#configuration-and-register-definition-file-format
[tlul-source-id-requirements-for-device-elements]: ../../../../../ip/tlul/README.md#source-id-requirements-for-device-elements
[tlulprotocolchecker]: ../../../../../ip/tlul/doc/TlulProtocolChecker.md
[tlul-explicit-error-cases]: ../../../../../ip/tlul/README.md#explicit-error-cases
[tlul-usage-of-opcode-size-and-mask]: ../../../../../ip/tlul/README.md#usage-of-opcode-size-and-mask
[reggen-error-responses]: ../../../../../../util/reggen/README.md#error-responses
[tlul-usage-of-user-bits]: ../../../../../ip/tlul/README.md#usage-of-user-bits
[cip-lib-cip-base-vseq]: ../../../../../dv/sv/cip_lib/README.md#cip_base_vseq
[comportability-alerts-per-module]: ../../../../../../doc/contributing/hw/comportability/README.md#alerts-per-module
[comportability-test-alert-register-creation]: ../../../../../../doc/contributing/hw/comportability/README.md#test-alert-register-creation
[tlul-err]: ../../../../../ip/tlul/rtl/tlul_err.sv
[pinmux-reg-top]: ../../rtl/pinmux_reg_top.sv
[tlul-cmd-intg-chk]: ../../../../../ip/tlul/rtl/tlul_cmd_intg_chk.sv
[tlul-adapter-reg]: ../../../../../ip/tlul/rtl/tlul_adapter_reg.sv
[register-wkup-detector-mode]: ../registers.md#wkup_detector--mode
[register-wkup-cause]: ../registers.md#wkup_cause
[theory-retention-and-wakeup-features]: ../theory_of_operation.md#retention-and-wakeup-features
[theory-wakeup-detectors]: ../theory_of_operation.md#wakeup-detectors
[theory-wakeup-recording]: ../../../pwrmgr/doc/theory_of_operation.md#wakeup-recording
[opentitan-issue-19234]: https://github.com/lowRISC/opentitan/issues/19234
[prim-filter]: ../../../../../ip/prim/rtl/prim_filter.sv
[prim-flop-2sync]: ../../../../../ip/prim_generic/rtl/prim_flop_2sync.sv
[prim-reg-cdc-arb]: ../../../../../ip/prim/rtl/prim_reg_cdc_arb.sv
% if enable_usb_wakeup:
[usbdev-aon-wake]: ../../../../../ip/usbdev/rtl/usbdev_aon_wake.sv
    % if topname == "englishbreakfast":
[usbdev-rtl]: ../../../../../ip/usbdev/rtl/usbdev.sv
    % endif
% endif
% if enable_strap_sampling:
[jtag-pkg]: ../../../../../ip/rv_dm/rtl/jtag_pkg.sv
[pinmux-jtag-buf]: ../../rtl/pinmux_jtag_buf.sv
% endif
[theory]: ../../../pwrmgr/doc/theory_of_operation.md
[theory-2]: ../../../rstmgr/doc/theory_of_operation.md
[theory-4]: ../../../../../ip/lc_ctrl/doc/theory_of_operation.md
[interfaces]: ../../../../../ip/lc_ctrl/doc/interfaces.md
[guide]: ../../../../../ip/lc_ctrl/doc/programmers_guide.md
[device-life-cycle]: ../../../../../../doc/security/specs/device_life_cycle/README.md
[interfaces-2]: ../../../../../ip/rv_dm/doc/interfaces.md
% if enable_usb_wakeup:
[theory-5]: ../../../../../ip/usbdev/doc/theory_of_operation.md
[interfaces-3]: ../../../../../ip/usbdev/doc/interfaces.md
[wake-resume]: ../../../../../ip/usbdev/doc/wake_resume.md
% endif
[comportability]: ../../../../../../doc/contributing/hw/comportability/README.md
% if topname == "earlgrey":
[design]: ../../../../doc/design/README.md
[chip-earlgrey-asic]: ../../../../rtl/autogen/chip_earlgrey_asic.sv
[chip-earlgrey-cw340]: ../../../../rtl/autogen/chip_earlgrey_cw340.sv
[chip-earlgrey-verilator]: ../../../../rtl/autogen/chip_earlgrey_verilator.sv
[theory-block-diagram-and-overview]: ../theory_of_operation.md#block-diagram-and-overview
[design-i3c]: ../../../../../top_earlgrey/doc/design/README.md#i3c
[interfaces-jtag]: ../../../../../ip/rv_dm/doc/interfaces.md#jtag
% endif
% if enable_rram_tap:
[theory-nvm-debug-en]: ../../../../../ip/lc_ctrl/doc/theory_of_operation.md#nvm_debug_en
[register-rram-jtag-sel]: ../registers.md#rram_jtag_sel
% endif
% if enable_boundary_scan_bypass:
[theory-boundary-scan-bypass]: ../theory_of_operation.md#boundary-scan-bypass
% endif
% if topname != "englishbreakfast":
[scan-role-pkg]: ../../../../rtl/scan_role_pkg.sv
[top-pkg]: ../../../../rtl/top_pkg.sv
% endif
% if topname == "englishbreakfast":
[pinmux-fpv-testplan]: ../../data/pinmux_fpv_testplan.hjson
[english-breakfast-pinmux-integration]: ../../../../rtl/autogen/englishbreakfast_pd_main.sv
[english-breakfast-pwrmgr-integration]: ../../../../rtl/autogen/englishbreakfast_pd_aon.sv
[english-breakfast-top]: ../../../../rtl/autogen/top_englishbreakfast.sv
[chip-englishbreakfast-cw305]: ../../../../rtl/autogen/chip_englishbreakfast_cw305.sv
[chip-englishbreakfast-verilator]: ../../../../rtl/autogen/chip_englishbreakfast_verilator.sv
    % if enable_strap_sampling:
[english-breakfast-verilator-padring]: ../../../../rtl/padring_verilator.sv
    % endif
[english-breakfast-ast-aon]: ../../../../ip/ast/rtl/ast_aon.sv
[english-breakfast-verilator-core]: ../../../../chip_englishbreakfast_verilator.core
## Shared with the English Breakfast Verilator wrapper.
[scan-role-pkg]: ../../../../../top_earlgrey/rtl/scan_role_pkg.sv
[pinout-cw305]: ../pinout_cw305.md
[top-englishbreakfast-pkg]: ../../../../rtl/autogen/top_englishbreakfast_pkg.sv
% endif
% if enable_strap_sampling:
[theory-non-debug-module-reset]: ../theory_of_operation.md#non-debug-module-reset
[theory-strap-sampling-and-tap-isolation]: ../theory_of_operation.md#strap-sampling-and-tap-isolation
[theory-non-debug-module-reset-support]: ../../../../../ip/rv_dm/doc/theory_of_operation.md#non-debug-module-reset-support
[theory-hw-debug-clr]: ../../../../../ip/lc_ctrl/doc/theory_of_operation.md#hw_debug_clr
% endif
% if enable_usb_wakeup:
[theory-usb-wakeup-detection-module]: ../theory_of_operation.md#usb-wakeup-detection-module
[theory-aonwake-interface-pins]: ../../../../../ip/usbdev/doc/theory_of_operation.md#aonwake-interface-pins
[theory-aonwake-clocking]: ../../../../../ip/usbdev/doc/theory_of_operation.md#aonwake-clocking
[wake-resume-suspending]: ../../../../../ip/usbdev/doc/wake_resume.md#suspending
[interfaces-inter-module-signals-2]: ../../../../../ip/usbdev/doc/interfaces.md#inter-module-signals
[wake-resume-resuming]: ../../../../../ip/usbdev/doc/wake_resume.md#resuming
[wake-resume-overview]: ../../../../../ip/usbdev/doc/wake_resume.md#overview
[theory-optional-external-aonwake-functionality]: ../../../../../ip/usbdev/doc/theory_of_operation.md#optional-external-aonwake-functionality
[theory-usb-link-state]: ../../../../../ip/usbdev/doc/theory_of_operation.md#usb-link-state
% endif
% if enable_strap_sampling:
[theory-system-reset-tree]: ../../../rstmgr/doc/theory_of_operation.md#system-reset-tree
[prim-lc-or-hardened]: ../../../../../ip/prim/rtl/prim_lc_or_hardened.sv
[prim-lc-sender]: ../../../../../ip/prim/rtl/prim_lc_sender.sv
[lc-ctrl-pkg]: ../../../../../ip/lc_ctrl/rtl/lc_ctrl_pkg.sv
[interfaces-life-cycle-control]: ../../../../../ip/rv_dm/doc/interfaces.md#life-cycle-control
[device-life-cycle-manufacturing-states]: ../../../../../../doc/security/specs/device_life_cycle/README.md#manufacturing-states
% endif
% if topname == "earlgrey":
[theory-ping-testing]: ../../../../../top_earlgrey/ip_autogen/alert_handler/doc/theory_of_operation.md#ping-testing
[theory-3]: ../../../../../top_earlgrey/ip_autogen/alert_handler/doc/theory_of_operation.md
% elif topname == "darjeeling":
[theory-ping-testing-2]: ../../../alert_handler/doc/theory_of_operation.md#ping-testing
[theory-6]: ../../../alert_handler/doc/theory_of_operation.md
% endif

[input-select]: #input-selection-requirements
[output-select]: #output-selection-requirements
[pad-attr]: #pad-attribute-requirements
[sleep-retention]: #sleep-retention-requirements
[register-bus]: #register-block-and-bus-requirements
[register-locks]: #register-lock-requirements
[wakeup-detectors]: #wakeup-detector-requirements
% if enable_usb_wakeup:
[usb-wakeup]: #usb-wakeup-requirements
% endif
% if enable_strap_sampling:
[tap-straps]: #strap-sampling-requirements
[debug-enable]: #latched-debug-enable-requirements
[tap-jtag]: #tap-selection-and-jtag-pad-requirements
[dft-straps]: #dft-strap-requirements
% endif
% if enable_rram_tap:
[rram-tap]: #rram-tap-requirements
% endif
% if enable_boundary_scan_bypass:
[scan-bypass]: #boundary-scan-bypass-requirements
% endif

% if topname == "earlgrey":
[mio-pads]: ../pinout_asic.md
[ast-interface]: ../../../../ip/ast/doc/interfaces.md#table
[watch-the-bus-in-deep-sleep]: ../../../../doc/design/README.md#i3c
[top-earlgrey-pkg-sv]: ../../../../rtl/autogen/top_earlgrey_pkg.sv
[top-earlgrey-sv]: ../../../../rtl/autogen/top_earlgrey.sv
% elif topname == "darjeeling":
[chip testplan]: ../../../../data/chip_testplan.hjson
% endif
[top-configuration]: ../../../../data/top_${topname}.hjson
[pinmux-configuration]: ../../data/top_${topname}_pinmux.ipconfig.hjson
[tilelink-uncached-lightweight]: ../../../../../ip/tlul/README.md
[register-description]: ../../data/pinmux.hjson
[mio-pad-sleep-en-en]: ../registers.md#mio_pad_sleep_en
[sleep-features]: ../programmers_guide.md#sleep-features
[alert-test]: ../registers.md#alert_test
[mio-periph-insel-regwen-en]: ../registers.md#mio_periph_insel_regwen
[mio-pad-attr-regwen]: ../registers.md#mio_pad_attr_regwen
[wkup-detector-padsel-sel]: ../registers.md#wkup_detector_padsel
[wkup-detector-filter]: ../registers.md#wkup_detector--filter
[wkup-detector-en-en]: ../registers.md#wkup_detector_en
% if enable_usb_wakeup:
[usb-device-description]: ../../../../../ip/usbdev/data/usbdev.hjson
% endif
% if topname == "earlgrey" and enable_usb_wakeup:
[chip-usb-device-testplan]: ../../../../../top_earlgrey/data/ip/chip_usbdev_testplan.hjson
% endif
[life-cycle-controller-description]: ../../../../../ip/lc_ctrl/data/lc_ctrl.hjson
[theory-of-operation]: ../theory_of_operation.md
[programmer-s-guide]: ../programmers_guide.md
[interfaces-4]: ../interfaces.md
[register-generator]: ../../../../../../util/reggen/README.md
[comportable-ip-cip-library]: ../../../../../dv/sv/cip_lib/README.md
% if topname != "darjeeling":
[power-manager]: ../../../pwrmgr/rtl/pwrmgr_fsm.sv
% endif
