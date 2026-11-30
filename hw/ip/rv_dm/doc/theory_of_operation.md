# Theory of Operation

The register and memory maps in [Registers](registers.md) are generated from `rv_dm.hjson` and are authoritative.
Where this documentation and the vendored [PULP RISC-V Debug System Documentation](https://github.com/lowRISC/opentitan/blob/master/hw/vendor/pulp_riscv_dbg/doc/debug-system.md) differ, this documentation takes priority.

## Memory Maps

### TL-UL device
The memory map of the `mem` TL-UL device interface is listed in [Registers](registers.md), and the [Debug Memory](https://github.com/lowRISC/opentitan/blob/master/hw/vendor/pulp_riscv_dbg/doc/debug-system.md#debug-memory) section of the PULP documentation explains its regions.
The hart writes the following regions:

 - [`HALTED`](registers.md#halted), [`GOING`](registers.md#going), [`RESUMING`](registers.md#resuming) and [`EXCEPTION`](registers.md#exception) at ``0x100``, ``0x108``, ``0x110`` and ``0x118`` are write-only.
   A read of them returns stale data from an earlier read and no error.
 - [`DATAADDR`](registers.md#dataaddr) at ``0x380`` to ``0x387`` is read-write and holds the two 32-bit data registers `data0` and `data1`.

All other regions are read only, and full-word writes to them are ignored without an error, except for the ROM.
The following accesses return a TL-UL error:

 - sub-word writes to `DATAADDR` and to the read-only regions,
 - any write to the [`ROM`](registers.md#rom),
 - writes to an address that is not word-aligned, and reads that are not aligned to their size,
 - accesses to unmapped addresses, for example ``0x388`` to ``0x3ff``.

### Access outside debug mode

The debug memory is not restricted to debug mode in hardware.
rv_dm does not know whether the hart is in debug mode, and the Ibex PMP always allows debug memory accesses in debug mode but applies its normal rules outside it.
Accesses outside debug mode behave the same as in debug mode, including writes to `HALTED`, `GOING`, `RESUMING` and `EXCEPTION`, which change the state of the debug module.
In Earl Grey, a debugger can also reach the debug memory through SBA.
The protection in hardware is the [life cycle gating](#late-debug-enable-mechanism): rv_dm is disabled in the production life cycle states.

### Debug Module Registers

The [Debug Module Registers](https://github.com/lowRISC/opentitan/blob/master/hw/vendor/pulp_riscv_dbg/doc/debug-system.md#debug-module-registers) are only accessible via the Debug Module Interface (DMI), which is reached via JTAG or via the [TL-UL DMI window](#tl-ul-dmi-window).
There is no access to these via the `mem` TL-UL device interface.

### TL-UL DMI window

With `UseDmiInterface = 1`, as in Darjeeling, the debugger reaches the DMI through the TL-UL [`dbg`](registers.md#dbg) window from the SoC debug crossbar instead of through the JTAG TAP of rv_dm.
Earl Grey uses the JTAG TAP and ties the `dbg` window off.
The window is gated by LC_HW_DEBUG_EN, which `rv_dm_dmi_gate` samples together with the straps and latches, like the pinmux does for the JTAG side in Earl Grey.
The latched value is cleared when any of `lc_hw_debug_clr`, `lc_check_byp_en` or `lc_escalate_en` is not Off (see [HW_DEBUG_CLR](../../lc_ctrl/doc/theory_of_operation.md#hw_debug_clr)).
The late debug enable mechanism does not apply to this window.
While the window is gated, it returns all-zero responses without a TL-UL error.

## Abstract Commands

The debug module supports the Access Register abstract command for GPRs and CSRs, and for SCRs in [CHERIoT mode](#cheriot-mode).
The hart must be halted, otherwise the command fails with `cmderr = 4` (halt/resume).
Quick Access and Access Memory are not supported and fail with `cmderr = 2` (not supported).
rv_dm does not check whether a register exists.
Ibex traps on an unimplemented register, which fails the command with `cmderr = 3` (exception).

## CHERIoT Mode

The debug module supports RV32I and CHERIoT harts if the `CheriotSupport` parameter is set.
In that case, `cheriot_ena_i` selects the mode at runtime, CHERIoT with `MuBi4True` and RV32I with any other value.
The mode must not change while a hart is halted.
This is a rule for software and the debugger, and it is not enforced in hardware.
In Earl Grey, `rv_core_ibex` drives `cheriot_ena_i` from its [mode switch](../../../top_earlgrey/ip_autogen/rv_core_ibex/doc/theory_of_operation.md#execution-mode-switch) and switches from RV32I to CHERIoT once.
The mode switch registers are reachable over SBA and from the program buffer until they are locked.
rv_dm synchronises `cheriot_ena_i` with a two-flop `prim_mubi4_sync` and keeps no other mode-dependent state.
In CHERIoT mode:

- A separate CHERIoT debug ROM is used.
- Abstract commands save and restore their scratch registers with `CSpecialRW`, so borrowed capabilities keep their tags.
- `aarsize == 3` is supported and transfers a capability without its tag: address in `data0`, metadata in `data1`.

Register mapping in CHERIoT mode:

- A GPR (`regno` 0x1000 to 0x100f) with `aarsize == 3` transfers the address and metadata of the capability held in that register.
- A GPR write with `aarsize == 2` is a plain `lw`, so the register gets NULL metadata and a cleared tag.
- x16 to x31 (`regno` 0x1010 to 0x101f) do not exist in CHERIoT mode, so Ibex traps and the command fails with `cmderr = 3`.
- With `aarsize == 3`, `regno` 0x0 to 0x1f accesses the Special Capability Register (SCR).
  Higher `regno` values in the CSR range are rejected as unsupported (`cmderr = 2`).

Limitations of CHERIoT mode:

- Tags are not transported through `data0`/`data1` in either direction.
  A read does not return the tag and a capability written by the debugger is untagged.
  This includes GPRs written from GDB.
  To check a tag, the debugger can run `cgettag` in the program buffer and read the result back.
  This needs a scratch GPR for the result.
  Unlike the scratch registers of abstract commands, the debugger saves this one through `data0`/`data1` (as current OpenOCD does), not in an SCR, so it loses its own tag.
- SBA bypasses the CHERIoT tag filter and does not clear tags on writes.
- In debug mode, Ibex disables its CHERIoT bounds and permission checks, so it can access any memory.
- The debug module is currently not designed to protect capabilities and must never be used in a system that relies on capabilities to protect production assets.

An [NDM reset](#non-debug-module-reset-support) puts the switch in `rv_core_ibex` back to RV32I, and rv_dm follows.
If the debugger halts the hart on reset by keeping `dmcontrol.haltreq` set, the hart comes back halted in RV32I mode and stays in it until firmware switches again.
The debugger must therefore detect the mode again after an NDM reset.

This follows the abstract command interface of the CHERIoT-Platform `cheriot-dbg-module`, so the debugger must be CHERIoT-aware.
OpenTitan's host tooling (`util/openocd/`, `opentitanlib`) does not support CHERIoT mode yet.
Stock OpenOCD is not CHERIoT-aware: if it connects after the mode switch, its 64-bit probe read of `s0` succeeds, so it treats the hart as RV64.
Connecting it before the mode switch allows basic debugging with 32-bit register accesses, but only with `riscv set_mem_access sysbus`, as in `util/openocd/target/lowrisc-earlgrey.cfg`.
Otherwise, OpenOCD accesses memory through the program buffer and saves and restores `s0`, `s1` and `s2` with 32-bit accesses, which clears their tags.

## Late Debug Enable Mechanism

The RV_DM is gated by life cycle so that it is only usable during TEST_UNLOCKED*, DEV and RMA life cycle states where the LC_HW_DEBUG_EN signal is asserted.
In the DEV life cycle state, this gating mechanism supports "late enablement" via firmware in order to implement a debug policy where ROM or ROM_EXT first secures and locks critical regions, assets and mechanisms in the device before ungating the RV_DM completely.

The following truth table summarizes the behavior of this mechanism

LC State                     | DIS_RV_DM_LATE_DEBUG (OTP Fuse) | LATE_DEBUG_ENABLE (CSR) | RV_DM reachable via TAP | RV_DM fully ungated
-----------------------------|---------------------------------|-------------------------|-------------------------|--------------------
TEST_UNLOCKED* or RMA        | x                               | x                       | yes                     | yes
PROD*, RAW or invalid states | x                               | x                       | no                      | no
DEV                          | kMuBi8True                      | x                       | yes                     | yes
DEV                          | not kMuBi8True                  | not kMuBi32True         | yes                     | no
DEV                          | not kMuBi8True                  | kMuBi32True             | yes                     | yes

If the gating closes while bus accesses are in flight, requests that were already accepted complete normally.
New requests are held until those have completed and then get an error response: a TL-UL error on the debug memory and `sberror = 2` for SBA.
`debug_req_o` is cut at the same time.
The internal state of the debug module is not cleared.
If the gating closes while the hart is halted, its fetches from the debug memory fail.
In debug mode, Ibex handles that exception by jumping to its debug exception address, which is also in the debug memory, so the hart stays in debug mode and keeps faulting until the gating opens again or the hart is reset.

### Non-debug Module Reset Support

The life cycle gating mechanism explained in the previous section cuts the connection between the RV_DM and a JTAG attached debugger whenever the device is reset.
In order to prevent this from happening during a non-debug-module (NDM) reset request, the TAP/JTAG-side gating logic is modulated using a latched version of the debug enable signal.
When using the JTAG TAP in the debug module, as in Earl Grey, this is `pinmux_hw_debug_en_i`, which comes from the strap sampling logic inside the pinmux.
The pinmux latches that signal and keeps it stable while an NDM reset is taking place.
See also [pinmux documentation](../../../top_earlgrey/ip_autogen/pinmux/doc/theory_of_operation.md#strap-sampling-and-tap-isolation).
When using the debug module with the [TL-UL DMI window](#tl-ul-dmi-window), as in Darjeeling, `rv_dm_dmi_gate` latches the debug enable signal itself, and an NDM reset does not clear it.

The bus side (SBA, the debug memory, `debug_req_o` and `ndmreset_req_o`) has its own latch, which ORs a copy of LC_HW_DEBUG_EN taken at the start of the NDM reset into the gated debug enable.
The latch is cleared while `lc_init_done` is On.
`lc_init_done` turns On once the life cycle controller is initialised and stays On until the NDM reset resets the life cycle controller, so the clear overrides the set at the start of the NDM reset and the latch never holds On.
The bus side therefore follows the live gated debug enable: it closes while the life cycle controller is in reset, which also drops `ndmreset_req_o`, and opens again when the life cycle controller broadcasts the debug enable again.

During an NDM reset:

- Setting `dmcontrol.ndmreset` clears the halted state of the hart and returns the abstract command logic to idle.
- rv_dm requests the system reset only after outstanding debug memory accesses have completed.
- `data0`, `data1`, the program buffer and `cmderr` keep their values.
