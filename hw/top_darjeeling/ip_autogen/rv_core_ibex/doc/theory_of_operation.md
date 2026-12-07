# Theory of Operation

## Simple Address Translation

The wrapper supports a simple address translation scheme.
The goal of the scheme is to provide hardware support for A/B software copies.

Each copy of the software is stored at a different location.
Depending upon which execution slot is active, a different copy is used.
This creates an issue because each copy of software has different addresses and thus must be linked differently.
Ideally, software should be able to assume one address all the time, and the hardware should remap to the appropriate physical location.

The translation scheme is based on NAPOT (natural alignment to power of two).
Software picks a matching region and also a remap address.
When an incoming transaction matches the selected power-of-2 region, it is redirected to the new address.
If a transaction does not match, then it is directly passed through.

This allows software to place the executable code at a virtual address in the system and re-map that to the appropriate physical block.

There are separate translations controls for instruction and data.
Each control contains 32 programmable regions (32 for instruction and 32 for data), set by the `num_regions` template parameter.
If a transaction matches multiple regions, the lowest indexed region has priority.

For details on how to program the related registers, please see [`IBUS_ADDR_MATCHING_0`](registers.md#ibus_addr_matching) and [`IBUS_REMAP_ADDR_0`](registers.md#ibus_remap_addr).

### Translation and Instruction Caching

The simple address translation scheme used in this design is not aware of the processor context, specifically, any instruction caching done in the core.
This means if the address translation scheme were to change, instructions that are already cached may not reflect the updated address setting.

In order to correctly utilize simple address translation along with instruction caching, it is recommended that after the address is updated a `FENCE.I` instruction is issued.
The `FENCE.I` instruction forces the instruction cache to flush, and this aligns the core to the new address setting.

## Random Number Generation

The wrapper has a connection to the [Entropy Distribution Network (EDN)](../../../../ip/edn/README.md) with a register based interface.
The [`RND_DATA`](registers.md#rnd_data) register provides 32-bits directly from the EDN.
[`RND_STATUS.RND_DATA_VALID`](registers.md#rnd_status) indicates if the data in [`RND_DATA`](registers.md#rnd_data) is valid or not.
A polling style interface is used to get new random data.
Any read to [`RND_DATA`](registers.md#rnd_data) when it is valid invalidates the data and triggers an EDN request for new data.
Software should poll [`RND_STATUS.RND_DATA_VALID`](registers.md#rnd_status) until it is valid and then read from [`RND_DATA`](registers.md#rnd_data) to get the new random data.
Either the data is valid or a request for new data is pending.
It is not possible to have a state where there is no valid data without new data being requested.

Upon reset [`RND_DATA`](registers.md#rnd_data) is invalid.
A request is made to the EDN immediately out of reset, this will not be answered until the EDN is enabled.
Software should take care not to enable the EDN until the entropy complex configuration is as desired.
When the entropy complex configuration is changed reading [`RND_DATA`](registers.md#rnd_data) when it is valid will suffice to flush any old random data to trigger a new request under the new configuration.
If a EDN request is pending when the entropy complex configuration is changed ([`RND_STATUS.RND_DATA_VALID`](registers.md#rnd_status) is clear), it is advisable to wait until it is complete and then flush out the data to ensure the fresh value was produced under the new configuration.

## Crash Dump Collection

In general, when the CPU encounters an error, it is software's responsibility to collect error status and supply it for debug.

However, there are situations where it may not be possible for software to collect any error logging.
These situations include but are not limited to:
* A hung transaction that causes watchdog to expire.
* A double fault that causes the processor to stop execution.
* An alert escalation that directly resets the system without any software intervention.

Under these situations, the software has no hints as to where the error occurred.
To mitigate this issue, Ibex provides crash dump information that can be directly captured in the `rstmgr` for last resort debug after the reset event.

The Ibex crash dump state contains 5 words of debug data:
* word 0: The last exception address (`mtval`)
* word 1: The last exception PC (`mepc`)
* word 2: The last data access address
* word 3: The next PC
* word 4: The current PC

The crash dump information transmitted to the `rstmgr` contains 7 words of debug data and a 1-bit valid indication:
* words 0-4: The current crash dump state
* word 5: The previous exception address (`mtval`)
* word 6: The previous exception PC (`mepc`)
* MSB: Previous state valid indication.

From an NMI until `MNRET` or the next regular trap, the current exception address and PC are those of the NMI (`mnval` and `mnepc`).

Under normal circumstances, only the current crash dump state is valid.
When the CPU encounters a double fault, the current crash dump is moved to previous, and the new crash dump is shown in current.

This allows the software to see both fault locations and debug accordingly.

In terms of how the crash state information can be used, the following are a few examples.

### Hung Transaction

Assuming the system has a watchdog counter setup, when a CPU transaction hangs the bus (accessing a device whose clock is not turned on or is under reset), the PC and bus access freeze in place until the watchdog resets the system.
Upon reset release, software can check the last PC and data access address to get an idea of what transaction might have caused the bus to hang.

### Double Exception

If the software has some kind of error and encounters two exceptions in a row, the previous exception PC and address show the location of the first exception, while the current exception address and PC show the location of the most recent exception.

## Non-Maskable Interrupts

The wrapper raises the non-maskable interrupt (NMI) of Ibex for two sources:
* The escalation signal from the alert handler on ``esc_tx_i``.
* The watchdog bark from the AON timer on ``nmi_wdog_i``.

An NMI is raised while a source is set in both [`NMI_STATE`](registers.md#nmi_state) and [`NMI_ENABLE`](registers.md#nmi_enable).

Ibex takes NMIs as resumable NMIs of the RISC-V Smrnmi extension, see the [Ibex documentation](https://ibex-core.readthedocs.io/en/latest/03_reference/exception_interrupts.html#resumable-non-maskable-interrupts).
The handler is at `mtvec` + 0x7C, and the Ibex-specific `mnval` CSR holds the fault address of an internal NMI.

No interrupt is taken until software sets `mnstatus.NMIE`.
The ROM sets it when it enables the watchdog NMI, so every later boot stage needs a valid NMI handler in slot 31 of its vector table.
Code that does not run through the ROM, such as a program loaded into SRAM over JTAG, must set it itself.

Software can both set and clear the bits of [`NMI_ENABLE`](registers.md#nmi_enable).
An enabled source is therefore only truly non-maskable once software also clears [`NMI_ENABLE_REGWEN`](registers.md#nmi_enable_regwen), which locks [`NMI_ENABLE`](registers.md#nmi_enable) until the next reset.
A boot stage that enables NMIs can leave the lock to a later stage, so that the owner of that stage decides which sources stay enabled.


## Fetch Enable

Ibex has a top-level fetch enable input (``fetch_enable_i``), which uses the same multi-bit encoding used by the lifecycle controller.
When Ibex fetch is disabled it will cease to execute, but will complete instructions currently in the pipeline.
Ibex fetch is enabled when all of the following conditions are met:
  - The lifecycle controller has enabled it
  - The power manager has enabled it
  - No fatal internal error has been seen ([`FATAL_CORE_ERR`](registers.md#err_status))

### Local Escalation Path

When a fatal internal error sets [`FATAL_CORE_ERR`](registers.md#err_status), which also raises the ``fatal_hw_err`` alert, Ibex fetch is disabled and will remain disabled until ``rv_core_ibex`` is reset.
The other causes of the ``fatal_hw_err`` alert, such as integrity errors, do not disable fetch locally; their escalation is left to the alert handler.

## Lockstep

When `SecureIbex` is set, Ibex runs a shadow core in lockstep with the main core, `LockstepOffset` cycles behind, and compares their outputs (see the [Ibex documentation](https://ibex-core.readthedocs.io/en/latest/03_reference/security.html#dual-core-lockstep)).
The wrapper extends this comparison to its bus logic.
The requests of the shadow core go through a second copy of the address translation and of the TL-UL adapters, which see the responses of the main core delayed by `LockstepOffset` cycles.
Their TL-UL requests are compared with the ones of the main core, delayed alike.
A mismatch is a fatal core error and raises the ``fatal_hw_err`` alert.
The comparison of the data and instruction interfaces pauses for `LockstepOffset` + 1 cycles from a write to the address translation registers.
