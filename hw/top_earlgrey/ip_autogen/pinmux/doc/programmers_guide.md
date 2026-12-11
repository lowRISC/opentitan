# Programmer's Guide

## Pad Attributes

Software should determine and program the pad attributes at startup, or reprogram the attributes when the functionality requirements change at runtime.

This can be achieved by writing to the [`MIO_PAD_ATTR_0`](registers.md#mio_pad_attr) and [`DIO_PAD_ATTR_0`](registers.md#dio_pad_attr) registers.
Note that the IO attributes should be configured before enabling muxed IOs going through the `pinmux` matrix in order to avoid undesired electrical behavior and/or contention at the pads.
The top-level configuration can define the reset values of these registers for individual pads.

The pad attributes configuration can be locked down individually for each pad via the [`MIO_PAD_ATTR_REGWEN_0`](registers.md#mio_pad_attr_regwen) and [`DIO_PAD_ATTR_REGWEN_0`](registers.md#dio_pad_attr_regwen) registers.
The configuration can then not be altered anymore until the next system reset.

The following pad attributes are supported by this register layout by default:

ATTR Bits | Description                                   | Access
----------|-----------------------------------------------|---------
0         | Input/output inversion                        | WARL
1         | Virtual open drain enable                     | WARL
2         | Pull enable                                   | WARL
3         | Pull select (0: down, 1: up)                  | WARL
4         | Keeper enable                                 | WARL
5         | Schmitt trigger enable                        | WARL
6         | Open drain enable                             | WARL
7         | Input disable                                 | WARL
17:16     | Slew rate (0x0: slowest, 0x3: fastest)        | WARL
23:20     | Drive strength (0x0: weakest, 0xf: strongest) | WARL

Since some of the pad attributes may not be implemented, SW can probe this capability by writing the CSRs and read them back to determine whether the value was legal.
This behavior is also referred to as "writes-any-reads-legal" or "WARL" in the RISC-V world.
For example, certain pads may only support two drive-strength bits, instead of four.
The unsupported drive-strength bits in the corresponding CSRs would then always read as zero, even if SW attempts to set them to 1.

## Pinmux Configuration

Upon POR, the `pinmux` state is such that all MIO pads are high-Z, and all MIO peripheral inputs are tied off to 0, unless the top-level defines a different reset muxing for a pad / signal.
Software should determine and program the `pinmux` mapping at startup, or reprogram it when the functionality requirements change at runtime.
This can be achieved by writing the following values to the [`MIO_PERIPH_INSEL_0`](registers.md#mio_periph_insel) and [`MIO_OUTSEL_0`](registers.md#mio_outsel) registers.

`periph_insel` Value  | Selected Input Signal
----------------------|-----------------------
0                     | Constant zero (default)
1                     | Constant one
2 + k                 | Corresponding MIO input signal at index k

The global default at reset is `0`, but the default of individual signals can be overridden at design time, if needed.

`mio_outsel` Value    | Selected Output signal
----------------------|-----------------------
0                     | Constant zero
1                     | Constant one
2                     | High-Z (default)
3 + k                 | Corresponding peripheral output signal at index k

The global default at reset is `2`, but the default of individual signals can be overridden at design time, if needed.

The muxing matrix can be sparse: the top-level configuration can restrict each muxed peripheral input to a subset of the pads, and each pad to a subset of the peripheral outputs.
The `pinmux` signals in the top-level configuration (`hw/top_*/data/top_*.hjson`) list the legal pads of each muxed peripheral IO.
Values that are not legal for a peripheral input or pad can still be written and read back.
An illegal `periph_insel` value ties the peripheral input to zero, and an illegal `mio_outsel` value puts the pad into high-Z state.
The constant options are always legal.

Note that the `pinmux` configuration should be sequenced after any IO attribute-specific configuration in the [`MIO_PAD_ATTR_0`](registers.md#mio_pad_attr) and [`DIO_PAD_ATTR_0`](registers.md#dio_pad_attr) registers to avoid any unwanted electric behavior and/or contention.
If needed, each select signal can be individually locked down via [`MIO_PERIPH_INSEL_REGWEN_0`](registers.md#mio_periph_insel_regwen) or [`MIO_OUTSEL_REGWEN_0`](registers.md#mio_outsel_regwen).
The configuration can then not be altered anymore until the next system reset.

## Followers

Some muxed peripheral inputs are followers of another input.
A follower always receives the same value as the input it follows, and it has no [`MIO_PERIPH_INSEL_0`](registers.md#mio_periph_insel) register and no peripheral input index of its own.
Software configures the input that is followed, which also selects the pad for the follower.
For example, the reset detector inputs of an I3C peripheral follow its SCL and SDA inputs, so software only selects the pads of SCL and SDA.
The followers are defined by the `follower` key of the `pinmux` signals in the top-level configuration.

## Sleep Features

The retention logic defines the behavior of each MIO and DIO output during sleep.
It is located after the `pinmux` matrix, hence the sleep configuration is per MIO pad and not per MIO peripheral.
Available sleep behaviors are:

`dio/mio_pad_sleep_en` Value  | `dio/mio_pad_sleep_mode` Value | Sleep Behavior
------------------------------|--------------------------------|-----------------------
0                             | -                              | Drive (default)
1                             | 0                              | Tie-low
1                             | 1                              | Tie-high
1                             | 2                              | High-Z
1                             | 3                              | Keep last value

If the behavior is set to "Drive", the sleep behavior is not activated upon sleep entry.
Rather, the retention logic continues to drive the value coming from the peripheral side.
This is useful for pads driven by peripherals that stay powered and active during sleep.

A typical sequence looks as follows:

1. Before sleep entry, SW configures the sleep behavior of the MIOs and DIOs via [`MIO_PAD_SLEEP_MODE_0`](registers.md#mio_pad_sleep_mode) and [`DIO_PAD_SLEEP_MODE_0`](registers.md#dio_pad_sleep_mode), and enables it via [`MIO_PAD_SLEEP_EN_0`](registers.md#mio_pad_sleep_en) and [`DIO_PAD_SLEEP_EN_0`](registers.md#dio_pad_sleep_en).
   This configuration can be optionally locked down via [`MIO_PAD_SLEEP_REGWEN_0`](registers.md#mio_pad_sleep_regwen) and [`DIO_PAD_SLEEP_REGWEN_0`](registers.md#dio_pad_sleep_regwen), in which case it cannot be modified again until the next system reset.

2. On each low power entry, the power manager activates the sleep mode of all enabled pads at once.
   This also happens if the power manager aborts the low power entry, for example because an interrupt is pending.
   The bits of the activated pads are set in [`MIO_PAD_SLEEP_STATUS_0`](registers.md#mio_pad_sleep_status_0) and [`DIO_PAD_SLEEP_STATUS`](registers.md#dio_pad_sleep_status).
   The "Keep last value" behavior captures the value of the pad at this point.

3. After wakeup, the pads keep their sleep state until SW clears their bits in [`MIO_PAD_SLEEP_STATUS_0`](registers.md#mio_pad_sleep_status_0) and [`DIO_PAD_SLEEP_STATUS`](registers.md#dio_pad_sleep_status).
   The rationale for this is that it may not be desirable to disable sleep behavior on all pads at once due to some additional book keeping / re-initialization that needs to be performed while waking up.

## Wakeup Features

The `pinmux` contains a configurable number of wakeup detectors (`n_wkup_detect`).
These detectors can be individually enabled and disabled regardless of the sleep state.
This ensures that SW can set them up before and disable them after sleep in order to ensure that no events are missed during sleep entry and exit.

For more information on the patterns supported by the wakeup detectors, see [wakeup detectors](theory_of_operation.md#wakeup-detectors).

The IP-template parameters `mio_pad_wakeup` and `dio_pad_wakeup` define which MIOs and DIOs the wakeup detectors can sample.
Topgen derives them from the wakeup keys in the top's hjson, and the pinout tables of each top list them in the Wakeup column.
Selecting a pad that is not wakeup capable is possible, but the detector then sees a constant 0.

A typical programming sequence for the wakeup detectors looks as follows:

1. Before initiating any sleep mode, SW should configure the wakeup detectors appropriately via the [`WKUP_DETECTOR_0`](registers.md#wkup_detector), [`WKUP_DETECTOR_CNT_TH_0`](registers.md#wkup_detector_cnt_th) and [`WKUP_DETECTOR_PADSEL_0`](registers.md#wkup_detector_padsel) registers and enable them via the [`WKUP_DETECTOR_EN_0`](registers.md#wkup_detector_en) registers.

2. Optionally, lock the wakeup detector configuration via the [`WKUP_DETECTOR_REGWEN_0`](registers.md#wkup_detector_regwen) registers.

3. During sleep, the wakeup detectors will trigger a wakeup request if a matching pattern has been observed.
   A bit corresponding to the wakeup detector that has observed the pattern will be set in the [`WKUP_CAUSE`](registers.md#wkup_cause) register.

4. When exiting sleep, SW should read the wake info register in the [power manager](../../pwrmgr/README.md) to determine the reason(s) for the wakeup request.

5. If the wakeup request was due to a pin wakeup pattern detector, SW should inspect the [`WKUP_CAUSE`](registers.md#wkup_cause) registers in order to determine the exact cause.

6. SW should in any case disable the wakeup detectors and clear the [`WKUP_CAUSE`](registers.md#wkup_cause) registers once it is safe to do so (in order to not miss any events).
   Note that the wakeup detector registers, except WKUP_DETECTOR_PADSEL, live in the slow always-on (AON) clock domain.
   Clearing them requires a write to cross into that domain, so the clear takes a few μs to take effect.
   If needed, a SW readback can be performed to ensure that the clear operation has completed successfully.

## Pinout and Pinmux Mapping

Please see the specific documentation for detailed pinout and pinmux mapping tables for [this top](../doc/targets.md).

## Device Interface Functions (DIFs)

- [Device Interface Functions](../../../../../sw/device/lib/dif/dif_pinmux.h)
