# Theory of Operation

${"##"} Block Diagram and Overview

The `pinmux` peripheral is a programmable module designed to wire peripheral inputs and outputs to multiplexable chip bidirectional pins.
It gives much flexibility at the top level of the device, allowing most data pins to be flexibly wired and controlled by many peripherals.
The top-level configuration defines which pins each peripheral input and output can be wired to.
The `pinmux` also implements retention, wakeup detectors, the HW strap sampling and TAP / JTAG muxing logic.

Even though the `pinmux` is referred to as one IP, it is logically split into two parts.
One part is the padring module which resides at chip-level and contains the actual pads.
The actual IP handling the muxing, etc., is instantiated at the top-level.

The `pinmux` is a split IP with a primary and a secondary partition, which can be placed in different power domains.
The primary partition is intended to be instantiated in an always-on power domain (AON) and contains the CSRs accessible via the TL-UL interface, the muxing matrix part which must always be active, retention registers, a set of programmable wakeup detectors, and the HW strap sampling and TAP / JTAG muxing logic.
The secondary partition is intended to be in a power domain which is powered off during sleep.
Thus it only contains the muxing logic used by peripherals instantiated in the same domain / which are not active when the chip is in sleep mode.

<!-- blank lines are required -->
<center>

![Pinmux Block Diagram](../doc/pinmux-overview.drawio.svg)

</center>

${"###"} MIO and DIO Signal Categories

The `pinmux` supports two different IO signal categories:
Muxed IO (MIO) signals that are routed through the `pinmux` matrix, and dedicated IO (DIO) signals that bypass the `pinmux` matrix.
This distinction is useful for accommodating IO signals that are timing critical or that must have a fixed IO mapping for another reason.
Note that although DIO signals are not routed through the `pinmux` matrix, they are still connected to the retention logic and, if wakeup capable, to the wakeup detectors (see next section below).

The number of available peripheral IOs, pads, and their assignment to the MIO / DIO categories is done at design time as part of the top-level configuration.
This configurability is achieved by representing inputs / outputs as packed arrays, in combination with the SystemVerilog parameters `NMioPeriphIn`, `NMioPeriphOut`, `NMioPads` and `NDioPads`.
Note however that the register file is also affected by this configuration and needs to be regenerated for each design instance.

It is assumed that all available pads that the `pinmux` connects to are bidirectional, controlled by logic within this module.
By default, all muxed peripheral inputs are tied to zero.
Further, all output enables are set to zero, which essentially causes all pads to be in high-Z state after reset.
The top-level configuration can override this with a reset muxing for individual signals, see [default muxing](#default-muxing).
In addition to wiring programmability, each muxed peripheral input can be set constantly to 0 or 1, and each muxed chip output can be set constantly to 0, 1 or high-Z.

See the [muxing matrix](#muxing-matrix) section for more details about the mux implementation.

${"###"} Retention and Wakeup Features

The retention logic allows SW to specify a certain behavior during sleep for each muxed and dedicated output.
Legal behaviors are tie low, tie high, high-Z, keeping the previous state, or driving the current value (useful for peripherals that are always on).

The wakeup detectors can detect patterns such as rising / falling edges and pulses of a certain width up to ${2**wkup_cnt_width - 1} AON clock cycles.
Each wakeup detector can listen on one of the MIO / DIO signals which the top-level configuration defines as wakeup capable, and if a pattern is detected, the power manager is informed of that event via a wakeup request.

If the primary partition resides in the always-on (AON) power domain, the `pinmux` does not lose configuration state when a sleep power cycle is performed.
However, the wakeup detector logic can be clocked by an AON-clock so all other parts can be clock gated during sleep in order to save power.

See the [retention logic](#retention-logic) and [wakeup detectors](#wakeup-detectors) sections for more details.

% if enable_usb_wakeup:
${"###"} USB Wakeup Detection Module

The USB device may not be in the always-on power domain, hence the associated wakeup detection module is placed inside the primary partition of the `pinmux`.
The module samples the USB_P and USB_N DIO inputs and the muxed USB sense input, and it sends the `usb_wkup_req` signal to the power manager.
It is not controlled by any `pinmux` CSRs.
See [USB device documentation](../../../../ip/usbdev/README.md) for more information on the USB wakeup mechanism.

% endif
% if enable_strap_sampling:
${"###"} Test and Debug Access

The hardware strap sampling and TAP isolation logic provides test and debug access to the chip during specific life cycle states.
This mechanism is explained in more detail in the [strap sampling and TAP isolation](#strap-sampling-and-tap-isolation) section.

% endif
${"###"} Pad Attributes

Additional pad-specific features such as input/output inversion, pull-up, pull-down, virtual open-drain and drive-strength etc. can be exercised via the pad attribute CSRs.
The `pinmux` module supports a comprehensive set of such pad attributes, but it is permissible that some of them may not be supported by the underlying pad implementation.
For example, certain ASIC libraries may not provide open-drain outputs, and FPGAs typically do not allow all of these attributes to be programmed dynamically at runtime.
See the [generic pad wrapper](#generic-pad-wrapper) section below for more details.
The top-level configuration can define the reset values of the pad attributes of each pad (the `attrs` key of the pads in the [top-level configuration](../../../data/top_${topname}.hjson)).
Note that static pad attributes for FPGAs are currently not covered in this specification.

${"##"} Muxing Matrix

The diagram below shows connectivity between four arbitrary chip pins, named `MIO0` .. `MIO3`, and several muxed peripheral inputs and outputs.
This shows the connectivity available in all directions, as well as the control registers described later in this document.
Two example peripherals (`uart` and `spidev`) are attached to the `pinmux` in this example, one with one input and one output, the other with three inputs and one output.
The diagram also shows the `padring` module which instantiates the bidirectional chip pads with output enable control.
For simplicity, the diagram neglects the IP partitioning which allows moving certain INSEL and/or OUTSEL into the other power domain.
For more details how the muxing can be split across the power domains see [here](#splitting-the-muxing-matrix-across-power-domains).

![Pinmux Block Diagram](../doc/pinmux_muxing_matrix.svg)

Note that apart from selecting a specific input pad, the `periph_insel[*]` signals can also be used to tie the peripheral input to 0 or 1.
Likewise, the output select signals `mio_outsel[*]` can also be used to constantly drive an output pin to 0/1 or to put it into high-Z state (default).
The output enable and the associated data signal (i.e. `periph_to_mio` and `periph_to_mio_oe`) are indexed with the same select signal to allow the peripheral hardware to determine the pad direction instead of demoting that control to SW.

${"###"} Sparse Muxing

The example above shows a dense muxing matrix, where each peripheral input can select each pad and each pad can select each peripheral output.
The pinmux IP however also supports a sparse muxing matrix.
For each muxed peripheral input and output, the top-level configuration can define to which pad it can be muxed.
This is defined in the [top-level configuration file](../../../data/top_${topname}.hjson) with the `pads` key.
- For a peripheral input, this list defines the pads its [`MIO_PERIPH_INSEL_0`](registers.md#mio_periph_insel) register can select.
- For a peripheral output, it defines the pads whose [`MIO_OUTSEL_0`](registers.md#mio_outsel) register can select this output.
An empty list means that the signal can be muxed to all pads.
The constant options are always legal.
See the [top-level configuration file](../../../data/top_${topname}.hjson) for a more detailed explanation.

The pinmux IP then only connects the legal options to the respective multiplexers.
The muxing is still controlled with the [`MIO_PERIPH_INSEL_0`](registers.md#mio_periph_insel) and [`MIO_OUTSEL_0`](registers.md#mio_outsel) CSRs which still accept all indices.
However, if SW selects a pad that is not legal for a peripheral input, the pinmux ties that input to a static 0.
Selecting a peripheral output that is not legal for a pad puts that pad into high-Z state.

${"###"} Default muxing

By default, the reset values of all [`MIO_PERIPH_INSEL_0`](registers.md#mio_periph_insel) and [`MIO_OUTSEL_0`](registers.md#mio_outsel) are such that each peripheral input is tied to 0 and each pad is in high-Z state.
The [top-level configuration](../../../data/top_${topname}.hjson) can define a different default muxing for individual muxed signals (the `default` key of the `pinmux` signals).
An input can be connected to a legal pad or tied to 0 or 1 after reset, and an output can drive a legal pad after reset.
See the [top-level configuration file](../../../data/top_${topname}.hjson) for a more detailed explanation.

${"###"} Followers

A follower is a muxed peripheral input which is always muxed to the same pad as its leader muxed peripheral input.
This allows, for example, that it is ensured by hardware that reset detector inputs of an I3C peripheral always see the same signal as the SCL and SDA inputs.
A follower has no [`MIO_PERIPH_INSEL_0`](registers.md#mio_periph_insel) register of its own.
A follower is defined with the `follower` key of the `pinmux` signals in the [top-level configuration](../../../data/top_${topname}.hjson).

${"##"} Splitting the muxing matrix across power domains

The muxing logic is distributed over the two partitions depending on the power domains of the muxable peripherals.
Topgen gathers this information from the [top-level configuration](../../../data/top_${topname}.hjson) and passes it as parameters to the pinmux template when rendering it.
As a reminder, for each muxable peripheral input there is one multiplexer controlled by the input's INSEL CSR, hereinafter referred to as INSEL mux.
For each muxable pad there is one multiplexer controlled by the pad's OUTSEL CSR, hereinafter referred to as OUTSEL mux.

The INSEL multiplexers are simply placed in the domain where the corresponding peripheral resides.
The location of the OUTSEL multiplexers depends on the possible sources.
They reside in the primary partition if at least one legal source, i.e., peripheral also resides in the same power domain.
Otherwise they are instantiated in the secondary partition / other power domain.

Given the following sparse muxing matrix for 4 peripherals and 4 pads,

| Peripheral | Pad 0 | Pad 1 | Pad 2 | Pad 3 |
|------------|-------|-------|-------|-------|
| A          |     X |       |       |       |
| B          |     X |     X |       |       |
| C          |       |     X |     X |     X |
| D          |       |       |     X |     X |

the diagram below illustrates how the OUTSEL muxing logic is distributed.

<!-- blank lines are required -->
<center>

![Pinmux OUTSEL split](../doc/pinmux-split-muxing-matrix-outsel.drawio.svg)

</center>

For more details how this splitting is implemented see the comments in `pinmux_part_primary.sv`.

The CSRs, the retention logic of all pads, the wakeup detectors and the strap sampling and TAP / JTAG muxing logic are always in the primary partition.

${"###"} Power domain isolation

Splitting the muxing requires some care in regards to power domain isolation.
In particular, the isolation behavior for OUTSEL muxing signals driving a pad must be properly defined (e.g., for pads 2 and 3 of the example above).
These will drive the pad output if no retention is configured by SW upon entering deep sleep.
The same applies for all peripheral output values which connect to an OUTSEL mux residing in the primary partition (e.g., output of peripheral C in the example above).

Isolating these signals (and the output enable for pads) to zero is usually a good choice as this will make the pads go into the high-Z state.
But this depends on the actual pad technology used.

${"##"} Retention Logic

As illustrated in the picture above, all muxing matrix and DIO outputs are routed through the retention logic, which essentially consists of a set of multiplexers and two retention registers per output (one register is for the output data and one for the output enable).
The retention logic is in the primary partition and also covers the pads muxed in the secondary partition.
This multiplexer can be configured to be automatically activated upon sleep entry in order to either drive the output low, high, high-Z or to the last seen value (keep).
The sleep behavior can be controlled with these CSRs:
[`MIO_PAD_SLEEP_EN`](registers.md#mio_pad_sleep_en), [`MIO_PAD_SLEEP_MODE`](registers.md#mio_pad_sleep_mode), [`MIO_PAD_SLEEP_REGWEN`](registers.md#mio_pad_sleep_regwen) (and similar for DIOs).
If no sleep behavior is specified, the retention logic will continue to drive out the value coming from the OUTSEL mux, which can be useful for peripherals that reside in the AON domain.

The sleep behavior of all outputs is activated in parallel via a trigger signal asserted by the power manager.
Once activated, it is the task of SW to disable the sleep behavior for each individual pin when waking up from sleep via the [`MIO_PAD_SLEEP_STATUS_0`](registers.md#mio_pad_sleep_status_0) CSRs.
This ensures that the output values remain stable until the system and its peripherals have been re-initialized.

${"##"} Wakeup Detectors

The `pinmux` contains ${n_wkup_detect} programmable wakeup detector modules that can listen on the MIO or DIO signals which the top-level configuration defines as wakeup capable.
These are the pads and manual DIOs with the `wakeup` key set in the [top-level configuration](../../../data/top_${topname}.hjson).
Selecting another signal via [`WKUP_DETECTOR_PADSEL_0`](registers.md#wkup_detector_padsel) ties the detector input to 0.
The detectors sample the pad inputs directly before the JTAG muxing.
Each detector contains a debounce filter and a counter of ${wkup_cnt_width} bits running on the AON clock domain.
The detectors can be programmed via the [`WKUP_DETECTOR_0`](registers.md#wkup_detector) and [`WKUP_DETECTOR_CNT_TH_0`](registers.md#wkup_detector_cnt_th) registers to detect the following patterns:

- rising edge
- falling edge
- rising or falling edge
- positive pulse up to ${2**wkup_cnt_width - 1} AON clock cycles in length
- negative pulse up to ${2**wkup_cnt_width - 1} AON clock cycles in length

Note that for all patterns listed above, the input signal is sampled with the AON clock.
This means that the input signal needs to remain stable for at least one AON clock cycle after a level change for the detector to recognize the event (depending on the debounce filter configuration, the signal needs to remain stable for multiple clock cycles).

If a pattern is detected, the wakeup detector will send a wakeup request to the power manager, and the cause bit corresponding to that detector will be set in the [`WKUP_CAUSE`](registers.md#wkup_cause) register.

Note that the wkup detector should be disabled by setting [`WKUP_DETECTOR_EN_0`](registers.md#wkup_detector_en) before changing the detection mode.
The reason for that is that the pulse width counter is NOT cleared upon a mode change while the detector is enabled.

${"##"} Strap Sampling and TAP Isolation

The `pinmux` contains a set of dedicated HW "straps", which are essentially signals that are multiplexed onto fixed MIO pad locations.
Depending on the life cycle state, these straps are either continuously sampled, or latched right after POR.

There are two groups of HW straps:
1. Two DFT straps that determine the DFT mode.
   These bits are output via the `dft_strap_test_o` signal such that they can be routed to the tool-inserted DFT controller.
2. Two TAP selection straps for determining which TAP should be multiplexed onto the JTAG IOs.

The conditions under which these two strap groups are sampled are listed in the tables below.
Note that the HW straps can be used just like regular GPIOs once they have been sampled.

Strap Group \ Life Cycle State  | TEST_UNLOCKED* | RMA          | DEV          | All Other States
--------------------------------|----------------|--------------|--------------|------------------
DFT straps                      | Once at boot   | Once at boot | -            | -
TAP strap 0                     | Continuously   | Continuously | Once at boot | Once at boot
TAP strap 1                     | Continuously   | Continuously | Once at boot | -

*Once at boot:* Sampled once after life cycle initialization (sampling event is initiated by pwrmgr).

*Continuously:* Sampled continuously after life cycle initialization.

The TAP muxing logic is further qualified by the life cycle state in order to isolate the TAPs in certain life cycle states.
The following table lists the TAP strap encoding and the life cycle states in which the associated TAPs can be selected and accessed.

TAP strap 1 | TAP strap 0  | Life Cycle State         | Selected TAP
------------|--------------|--------------------------|---------------
% if enable_rram_tap:
0           | 0            | See below                | RRAM
0           | 0            | All other cases          | -
% else:
0           | 0            | All states               | -
% endif
0           | 1            | All states               | Life Cycle
1           | 0            | TEST_UNLOCKED*, RMA, DEV | RISC-V
1           | 1            | TEST_UNLOCKED*, RMA      | DFT

% if enable_rram_tap:
This top also has an RRAM TAP.
It uses the TAP strap value 0, which selects no TAP otherwise.
While the [`RRAM_JTAG_SEL`](registers.md#rram_jtag_sel) register is set to `kMultiBitBool4True` and the life cycle signal `lc_nvm_debug_en` is On, the TAP strap value 0 selects the RRAM TAP.
The other TAPs are not affected, so a test can write the register through RV_DM and then switch between the TAPs with the straps alone.
A reset clears the register, and software can clear it as well.

When the RRAM TAP is deselected, TMS and TDI drop to 0 one clock cycle before TCK stops.
The RRAM TAP can therefore change its state, and a vendor RRAM TAP may ignore TRST.
After selecting the RRAM TAP, reset it through Test-Logic-Reset by holding TMS high for at least 5 TCK cycles.

Unlike the RISC-V TAP, the RRAM TAP is not cut off during a life cycle transition.
It must not be used while a life cycle transition is in progress.

% endif
When the RISC-V or DFT TAP is deselected, or its life cycle enable (`lc_hw_debug_en` or `lc_dft_en`) is no longer On, TMS and TDI drop to 0 in the clock cycle in which the `pinmux` sees the change, and TCK and TRST_N one clock cycle later: the TAP enables that gate TCK and TRST_N are registered, so that a change of the TAP straps cannot glitch them.

Note that the tool-inserted DFT controller may assert the `dft_hold_tap_sel_i` during a test (e.g. boundary scan) in which case the `pinmux` will temporarily pause sampling of the TAP selection straps.

It should be noted that the TAP straps are muxed with MIOs and that the pad attributes will take effect even in life cycles states that continuously sample the straps.
As a result, pad attributes can interfere or even disable tap selection entirely in those life cycle states.

Also, it should be noted that the pad attributes of all JTAG IOs will be gated to all-zero temporarily, while the JTAG is enabled (this does not affect the values in the CSRs).
This is to ensure that any functional attributes like inversion or pull-ups / pull-downs do not interfere with the JTAG while it is in use.

For more information about the life cycle states, see [Life Cycle Controller Specification](../../../../ip/lc_ctrl/README.md) and the [Life Cycle Definition Table](../../../../../doc/security/specs/device_life_cycle/README.md#manufacturing-states).
% if enable_strap_sampling:

${"###"} Non-debug Module Reset

The only parts of the system that are not reset as part of a non-debug module (NDM) reset are in this strap sampling and TAP selection module, and in the `rv_dm`, power, reset and clock managers.
Hence, in order to keep a `rv_dm` JTAG debug session alive during an NDM reset, the `lc_hw_debug_en` state needs to be memorized.

To that end, the TAP isolation logic in the pinmux samples the `lc_hw_debug_en` state when the strap sampling pulse is asserted by the power manager.
This pulse is asserted once during boot (and not after an NDM reset).

Note that DFT TAP selection is not affected by this since the TAP selection logic always consumes the live value for `lc_dft_en`.
The TAP selection logic also clears the sampled `lc_hw_debug_en` whenever any of `lc_check_byp_en`, `lc_escalate_en` or `lc_hw_debug_clr` is not Off.
`lc_check_byp_en` is asserted when a life cycle transition is initiated, and `lc_escalate_en` is asserted when an escalation is triggered.
This ensures that the sampled `lc_hw_debug_en` value does not survive a life cycle transition.
For `lc_hw_debug_clr`, see [HW_DEBUG_CLR](../../../../ip/lc_ctrl/doc/theory_of_operation.md#hw_debug_clr) in the life cycle controller documentation.

Finally, note that there is secondary gating on the DFT TAP that is always consuming the live `lc_dft_en` signal for added protection.
The `rv_dm` TAP only uses the sampled `lc_hw_debug_en`, and `rv_dm` gates its bus side with the live `lc_hw_debug_en`.

See also [rv_dm documentation](../../../../ip/rv_dm/doc/theory_of_operation.md#non-debug-module-reset-support).
% endif

${"##"} Generic Pad Wrapper

<center>
<img src="generic_pad_wrapper.svg" width="50%">
</center>

The generic pad wrapper is intended to abstract away implementation differences between the target technologies by providing a generic interface that is compatible with the `padring` module.
It is the task of the RTL build flow to select the appropriate pad wrapper implementation.

A specific implementation of a pad wrapper may choose to instantiate a technology primitive (as it is common in ASIC flows), or it may choose to model the functionality behaviorally such that it can be inferred by the technology mapping tool (e.g., in the case of an FPGA target).
It is permissible to omit the implementation of all IO attributes except input/output inversion.

The generic pad wrapper must expose the following IOs and parameters, even if they are not connected internally.
In particular, the pad attribute struct `attr_i` must contain all fields listed below, even if not all attributes are supported (it is permissible to just leave them unconnected in the pad wrapper implementation).

Parameter      | Default    | Description
---------------|------------|-----------------------------------------------------
`PadType`      | `BidirStd` | Pad variant to be instantiated (technology-specific)
`PadOrient`    | `OrientH`  | Pad orientation, can be `OrientH` or `OrientV` (technology-specific)
`ScanRole`     | `NoScan`   | Scan role, can be `NoScan`, `ScanIn`, `ScanOut` or `ScanClock`

Note that `PadType` is a technology-specific parameter.
The generic pad wrapper only distinguishes input-only, bidirectional (e.g. `BidirStd` and `BidirStr`) and analog variants, but for other target technologies, this parameter can be used to select among a variety of different pad flavors.

The `ScanRole` parameter determines the behavior when scanmode is enabled.
Depending on whether a given pad acts as a scan input or output, certain pad attributes and functionalities need to be bypassed.
This parameter is typically only relevant for ASIC targets and therefore not modeled in the generic pad model.

Also note that the pad wrapper may implement a "virtual" open-drain termination, where standard bidirectional pads are employed, but instead of driving the output high for a logic 1 the pad is put into tristate mode.

Signal               | Direction  | Type        | Description
---------------------|------------|-------------|-----------------------------------------------
`clk_scan_i`         | `input`    | `logic`     | Scan clock of the pad
`scanmode_i`         | `input`    | `logic`     | Scan mode enable of the pad
`pok_i`              | `input`    | `pad_pok_t` | Technology-specific power sequencing signals
`inout_io`           | `inout`    | `wire`      | Bidirectional inout of the pad
`in_o`               | `output`   | `logic`     | Input data signal
`in_raw_o`           | `output`   | `logic`     | Un-inverted input data signal
`ie_i`               | `input`    | `logic`     | Input enable
`out_i`              | `input`    | `logic`     | Output data signal
`oe_i`               | `input`    | `logic`     | Output data enable
`attr_i[0]`          | `input`    | `logic`     | Input/output inversion
`attr_i[1]`          | `input`    | `logic`     | Virtual open-drain enable
`attr_i[2]`          | `input`    | `logic`     | Pull enable
`attr_i[3]`          | `input`    | `logic`     | Pull select (0: pull-down, 1: pull-up)
`attr_i[4]`          | `input`    | `logic`     | Keeper enable
`attr_i[5]`          | `input`    | `logic`     | Schmitt trigger enable
`attr_i[6]`          | `input`    | `logic`     | Open drain enable
`attr_i[7]`          | `input`    | `logic`     | Input disable (0: input enabled, 1: input disabled)
`attr_i[9:8]`        | `input`    | `logic`     | Slew rate (0x0: slowest, 0x3: fastest)
`attr_i[13:10]`      | `input`    | `logic`     | Drive strength (0x0: weakest, 0xf: strongest)

Note that the corresponding pad attribute registers [`MIO_PAD_ATTR_0`](registers.md#mio_pad_attr) and [`DIO_PAD_ATTR_0`](registers.md#dio_pad_attr) have "writes-any-reads-legal" (WARL) behavior (see also [pad attributes](#pad-attributes)).
% if enable_boundary_scan_bypass:

${"##"} Boundary Scan Bypass

After the retention logic and the JTAG muxing, the output, output enable and attributes of each MIO and DIO pad pass through a boundary scan bypass mux in the primary partition.
The bypass values and one enable per pad come from the secondary partition, where DFT hooks up the tie-off cells.
This way, the boundary scan logic can reside in the power domain of the secondary partition.
The per-pad enables allow keeping individual pads out of the boundary scan.
In particular, the bypass must stay disabled on the JTAG IOs while the TAP controlling the boundary scan uses them, otherwise this TAP loses its own pins.
Each enable is gated with `lc_boundary_scan_en`, which should be connected to the life cycle DFT enable, so the bypass can only be enabled in life cycle states with DFT enabled.
While the secondary partition is powered down, the bypass enables must be isolated to 0 so the pad retention works as intended.
The DFT drivers of the bypass enables must also reset to 0, because the isolation is released before the reset of the secondary partition.
Otherwise they can drive the pads at power-up or wakeup.

<!-- blank lines are required -->
<center>

![Pinmux boundary scan bypass](../doc/pinmux-boundary-scan-bypass.drawio.svg)

</center>
% endif
