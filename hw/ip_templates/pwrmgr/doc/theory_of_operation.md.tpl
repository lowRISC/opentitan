## The block and FSM diagrams are drawn for Earl Grey and Darjeeling only. English Breakfast has
## the same FSMs and clocks as Earl Grey, so it uses the Earl Grey FSM diagram. For other tops, the
## Block Diagram and Overall Sequencing sections say that there are currently none.
<%
  documented = topname in ("earlgrey", "darjeeling")
  fsm_top = {"earlgrey": "earlgrey", "darjeeling": "darjeeling",
             "englishbreakfast": "earlgrey"}.get(topname)
%>\
# Theory of Operation

The power manager performs the following functions:

- Turn on/off power domain(s).
- Control root resets with the reset manager.
- Control root clock enables with AST and clock manager.
- Sequence various power up activities such as OTP sensing, life cycle initiation and releasing software to execute.

${"##"} Block Diagram

% if documented:
The following block diagram shows the power manager in top_${topname} and its connections:

- The CSRs, the slow FSM and the fast FSM:
  - The slow FSM runs on the clock from the always-on source.
  - The CSRs and the fast FSM run on the power manager's clock.
- The AST, and the clock and reset managers, which the power manager sequences.
- The sources of the wakeups and reset requests, in the power domain of each.
- The modules in the Main power domain that the fast FSM sequences.

Each connection is labelled with the power manager's port, without `_i` or `_o`, or with its signal where the port carries only one.

![Power Manager Block Diagram](pwrmgr_block_diagram_${topname}.svg)
% else:
There is currently no block diagram for top_${topname}.
% endif

${"##"} Overall Sequencing

The power manager contains two state machines:

- The slow FSM controls the source clocks, the power of the Main power domain and the clamps, through the AST.
- The fast FSM sequences the resets, the clock gating, OTP, life cycle, the ROM check and the processor.

% if fsm_top:
The following diagram shows both state machines in top_${topname}:

- Each arrow is labelled with the condition of its transition.
- The dotted arrows are the handshakes between the FSMs.
- The signals of the handshakes are in bold in the conditions.
% if wait_for_external_reset:
- The term in red is present only with the `wait_for_external_reset` parameter set.
% endif

![Power Manager FSMs](pwrmgr_fsms_${fsm_top}.svg)
% else:
There is currently no FSM diagram for top_${topname}.
% endif

Most of the states are transitional, and only the following state combinations are resting states:

- Slow FSM `Idle` and fast FSM `Active`.
- Slow FSM `LowPower` and fast FSM `LowPower`.

The slow FSM `LowPower` and fast FSM `Active` states are described further in [Reset Request Handling](#reset-request-handling).

${"##"} Slow Clock Domain FSM

The slow clock domain FSM (referred to as the slow FSM from here on) resets to the `Reset` state on the Aon `por` root, which the [reset manager](../../rstmgr/README.md) generates from the AST's Aon POR.
From `Reset`, it starts the power-up without waiting.

The slow FSM controls the Main power domain through the [AST](../../../ip/ast/README.md) interface, `pwr_ast_o`, and the clock manager:

- `main_pd_n` requests the power of the Main power domain.
- `pwr_clamp` clamps the outputs of the Main power domain.
- `pwr_clamp_env`, the early clamp, changes one slow clock cycle before `pwr_clamp`, both when it asserts and when it releases.
- `main_pd_aon_clk_en` requests the [clock manager](../../clkmgr/README.md) to open or close its gate of the copy of the clock from the always-on source for Main, the Aon clock gate.
  The slow FSM requests the gate closed one slow clock cycle before the clamp asserts, and open one cycle after the clamp releases, so that the clock does not glitch at the clamp.

On power-up, the slow FSM:

1. Requests the power of the Main power domain, and waits for the AST's power good, `main_pok`.
2. Releases the early clamp, and then the clamp.
3. Enables the source clocks and requests the Aon clock gate open, and waits for the AST to report the source clocks valid.
4. Requests the [fast FSM](#fast-clock-domain-fsm) to power up, and moves to `Idle` once the fast FSM acknowledges.

The fast FSM requests a power down at a low power entry.
The slow FSM then:

1. Acknowledges the request.
2. Disables the source clocks, and waits for the AST to report them invalid.
   In a deep sleep it disables all of them.
   Otherwise it disables those that the clock enables in [`CONTROL`](registers.md#control) do not keep on.
3. In a deep sleep, it requests the Aon clock gate closed and asserts the early clamp, and then the clamp.
   It then removes the power of the Main power domain, and waits for `main_pok` to drop.
   Otherwise the Aon clock gate, the clamps and the power stay as they are.
4. Waits in `LowPower` for a wakeup or a reset request, either of which starts the power-up again.

${"####"} Sparse FSM

Since the slow FSM is sparsely encoded, it is possible for the FSM to end up in an undefined state if attacked.
When this occurs, the slow FSM sends an `invalid` indication to the fast FSM, and in the same cycle requests the Aon clock gate closed, asserts the clamps and removes the power of Main.

The source clocks are forced on, so that the fast FSM can still operate if it receives the `invalid` indication.
The slow FSM does not recover from this state until the system is reset by POR.

Unlike [escalation resets](#escalation-reset-request), the system does not self reset.
Instead the system goes into a terminal non-responsive state where a user or host must directly intervene by toggling the power or asserting an external reset input.

${"##"} Fast Clock Domain FSM

The fast clock domain FSM (referred to as fast FSM from here on) resets to `LowPower` state and waits for a power-up request from the slow FSM.

Once received, the fast FSM sequences the initialization of various units before the system is put in active state.
Depending on the system configuration some units may not be present and the sequence skips over.
This describes the default sequence assuming all the units are present.

The fast FSM notifies the clock manager to enable all second level clock gating.
The fast FSM notifies the reset manager to release the life cycle reset stage, which allows the otp controller (OTP) to begin sensing.
Once OTP sensing completes, the life cycle controller is initialized.
The fast FSM requests the sensing with `pwr_otp_o.otp_init` and waits for `pwr_otp_i.otp_done`.
It then requests the initialization of the life cycle controller with `pwr_lc_o.lc_init` and waits for `pwr_lc_i.lc_done`.
The initialization of the life cycle controller puts the device into its allowed operating state.

Once life cycle initialization is done, the fast FSM acknowledges the slow FSM request and initiates strap sampling.
Once strap sampling is complete, the sequence continues once the rom controller finishes its checks.
Note that the initialization of the non-volatile memory controller is not done here, see [Non-Volatile Memory Handling](#non-volatile-memory-handling).
The processor is allowed to start executing, the fast FSM transitions to `Active` state and waits for a software low power entry request.

A low power request is initiated by software through a combination of WFI and software low power hint in [`CONTROL`](registers.md#control).
Specifically, this means if software issues only WFI, the power manager does not treat it as a power down request.
The notion of WFI is exported from the processor.
For Ibex, this is currently in the form of `core_sleeping_o`.

In response to the low power entry request, the fast FSM disables all second level clock gating.
Before proceeding, the fast FSM explicitly separates the handling between a normal low power entry and a [reset request](#reset-request-handling).

For low power entry, there are two cases, [fall through handling](#fall-through-handling) and [abort handling](#abort-handling).
If none of these exception cases are matched for low power entry, the fast FSM then asserts appropriate resets as necessary and requests the slow FSM to take over.

For reset requests, fall through and aborts are not checked and the system simply resets directly.
Note in this scenario the slow FSM is not requested to take over.

For a reset request, the fast FSM requests the `life cycle` resets from the reset manager.
It also requests the `system` resets, except when the only request is a non-debug module reset and `lc_hw_debug_en` is On.
It then waits in `ResetWait` until:

- The reset manager reports the resets asserted.
- The Main power unstable reset request has cleared.
% if wait_for_external_reset:
- The external reset, `ext_rst_ack_i`, has asserted and released again.
% endif

The fast FSM then returns to `LowPower`, and powers up again as described above.

${"####"} Sparse FSM

Since the fast FSM is sparsely encoded, it is possible for the FSM to end up in an undefined state if attacked.
When this occurs, the fast FSM forcibly disables all clocks and holds the system in reset.

The fast FSM does not recover from this state until the system is reset by POR.

${"###"} ROM Integrity Checks

The power manager coordinates the [start up ROM check](../../../../ip/rom_ctrl/doc/theory_of_operation.md#the-startup-rom-check) with `rom_ctrl`.

`rom_ctrl` starts its check by itself whenever its reset is released; the power manager does not request it.
When the check is finished, `rom_ctrl` sends a `done` and a `good` indication to the power manager.
The power manager has `NumRomInputs` such inputs, see [Supported Parameter Sets](../README.md#supported-parameter-sets), and waits until all of them are `done` before the processor may execute.
% if topname == "darjeeling":
In top_darjeeling, the third input comes from `soc_dbg_ctrl` and does not check a ROM: its `good` is always true, and it holds the processor until debug allows the boot to continue.
% endif

If the device is in life cycle test states (`TEST_UNLOCKED` or `RMA`), the power manager still waits for `done` but ignores `good`, so the ROM is always allowed to execute.

Otherwise all inputs must be `good` for ROM execution to be allowed.
If any is not, the fast FSM stays in `RomCheckGood` and the processor never starts.

${"###"} Fall Through Handling

A low power entry fall through occurs when some condition occurs that immediately de-assert the entry conditions right after the software requests it.

This can happen if right after software asserts WFI, an interrupt is shown to the processor, thus breaking it out of its currently stopped state.
Whether this type of fall through happens is highly dependent on how the system handles interrupts during low power entry - some systems may choose to completely silence any interrupt not related to wakeup, others may choose to leave them all enabled.
The fall through handle is specifically catered to the latter category.

For a normal low power entry, the fast FSM first checks that the low power entry conditions are still true.
If the entry conditions are no longer true, the fast FSM "falls through" the entry handling and returns the system to active state, thus terminating the entry process.

${"###"} Abort Handling

If the entry conditions are still true, the fast FSM then checks there are no ongoing non-volatile activities from `otp_ctrl`, `lc_ctrl` and the non-volatile memory controller, if they are part of the system: `pwr_otp_i.otp_idle`, `pwr_lc_i.lc_idle` and `pwr_nvm_i.nvm_idle`.
If any module is active, the fast FSM "aborts" entry handling and returns the system to active state, thus terminating the entry process.

${"##"} Reset Request Handling

There are 4 reset requests in the system:

- peripheral requested reset such as watchdog.
- reset manager's software requested reset, which is functionally very similar to a peripheral requested reset.
- power manager's internal reset request.
- Non-debug module reset.

Note that the non-debug module reset is handled similarly to a peripheral requested reset, except that the non-debug module reset won't affect the debug module state and associated TAP muxing logic inside the pinmux.

The power manager observes reset requests in the slow FSM `LowPower` state, and in the fast FSM `Active` and `DisClks` states.
In `DisClks`, if a reset request is present once the clocks are off, the fast FSM goes to reset handling and the low power entry does not continue.
The escalation and Main power unstable reset requests do not wait for the clocks to be off, see [Escalation Reset Request](#escalation-reset-request).

When a reset request is received during slow FSM `LowPower` state, the system begins its usual power up sequence even if a wakeup has not been received.

When a reset request is received during fast FSM `Active` state, the fast FSM asserts resets and transitions back to its `LowPower` state.
The normal power-up process described [above](#fast-clock-domain-fsm) is then followed to release the resets.
Note in this case, the slow FSM is "not activated" and remains in its `Idle` state.

${"###"} Power Manager Internal Reset Requests

In addition to external requests, the power manager maintains 2 internal reset requests:

- Escalation reset request
- Main power domain unstable reset request

${"####"} Escalation Reset Request

Alert escalation resets behave like peripheral requested resets, except that software cannot mask them and they do not wait for the clock manager.

Like any reset request, an escalation is observed by the fast FSM in `Active` state.
In `DisClks`, the fast FSM then moves on to reset handling without waiting for the clock manager to confirm that the clocks are off.
The [main power unstable reset request](#main-power-unstable-reset-requests) takes the same path.

The escalation request is held until the reset it causes triggers (the only way to clear it).
An escalation that arrives in any other state is therefore handled later:

- During power-up, once the fast FSM reaches `Active`.
  If power-up never completes, for example because the ROM check fails, the escalation is not acted on, but the processor does not execute either.
- During a low power entry, at once if the fast FSM is still in `DisClks`.
  Otherwise once the device is back in `Active`, or as a wakeup from low power.

If an FSM is in its terminal state, the device is already held in reset or powered off (see the *Sparse FSM* sections of both FSMs above), so an escalation has no further effect.

${"####"} Escalation Clock Timeout

Under normal behavior, the power manager can receive escalation requests from the system and handle them [appropriately](#escalation-reset-request).
However, if the escalation clock or reset are non-functional for any reason, the escalation request would not be serviced.

To mitigate this, the power manager actively checks for escalation interface clock/reset timeout.
This is done by a continuous request / acknowledge interface between the power manager's local clock/reset and the escalate network's clock/reset.

If the request / acknowledge interface does not respond within 128 power manager clock cycles, the escalate domain is assumed to be off.
When this happens, the power manager creates a local escalation request that behaves identically to the global escalation request.

${"####"} Main Power Unstable Reset Requests
If the main power becomes unstable (the power okay indication drops while the main power is on), the power manager requests an internal reset.
Like the [escalation reset](#escalation-reset-request), software cannot mask it and it does not wait for the clock manager.
The request is held until the reset sequence clears it.
The glitch itself also drops the Main POR, so the reset resets Main entirely, see [Reset Information](../../rstmgr/doc/theory_of_operation.md#reset-information).

The main power may be turned off in low power, so the power okay indication is monitored only while the main power should be on and stable: from the time the power manager has seen it high after requesting power, until it requests power off.

A glitch also sets [`FAULT_STATUS.MAIN_PD_GLITCH`](registers.md#fault_status), which raises the `fatal_fault` alert.
The alert is a backup in case the reset is suppressed.
It is recorded only while the power manager has the main IP clocks enabled, which covers the whole time software runs.
A glitch seen while the clocks are off raises the alert once they are enabled again, unless the reset caused by it has already cleared it.

${"###"} Reset Requests Received During Other States

All other states in the slow / fast FSM are considered transitional states.
Apart from the fast FSM `DisClks` state (see [Reset Request Handling](#reset-request-handling)), resets are not observed in other states because the system will always be transitioning towards one of the steady states (the system is in the process of powering down or powering up).
Once a steady state is reached, reset requests are then observed and processed.

${"###"} Reset Recording

There are two ways in which the device is reset:

- The reset requests mentioned in [reset handling](#reset-request-handling)
- Low power entry (`low_power_entry` in the FSM diagram)

The power manager handles only one of these at a time (see state diagrams).
This means if reset request and low power entry collide, the power manager will handle them on a first come first served basis.
When the handling of the first is completed, the power manager handles the second pending request if it is still present.
The one exception is the fast FSM `DisClks` state, see [Reset Request Handling](#reset-request-handling).

This is done because low power resets and peripheral requested resets lead to different behaviors.
When the power manager commits to handling a specific request, it informs the reset manager why it has reset the processor.

For example, assume a low power entry request arrives slightly ahead of reset requests.
The power manager will:

- Transition the system into low power state.
- Inform the reset manager to record "low power exit" as the reset reason.
- Once in low state, transition the system to `Active` state by using the reset request as a wakeup indicator.
- Inform the reset manager to also record the peripheral that requested reset.
- Once in `Active` state, reset the system and begin normal power-up routines again.

If reset requests arrive slightly ahead of a low power entry request, then power manager will:

- Reset the system and begin normal power-up routines.
- Inform the reset manager to record the peripheral that requested reset.
- Once in `Active` state, if the low power entry request is still present, transition to low power state.
  - Inform the reset manager to also record "low power exit" as the reset reason.
- If the low power entry request was wiped out by reset, the system then stays in `Active` state and awaits software instructions.

Ultimately when control is returned to software, it may see two reset reasons and must handle them accordingly.

${"##"} Wakeup Recording

Similar to [reset handling](#reset-request-handling), wakeup signals are only observed during slow FSM `LowPower`; their recording in [`WAKE_INFO`](registers.md#wake_info) is separate.

Recording starts when the fast FSM leaves `Active` for a low power entry, and continues until software disables it through [`WAKE_INFO_CAPTURE_DIS`](registers.md#wake_info_capture_dis).
It records the enabled wakeups, and a fall through or abort of the entry.
This ensures wakeup events are not missed until software has set up the appropriate peripherals.
Recording needs clocks to be active, and during low power they are usually not.
For this reason, it is important for wakeups to be level and remain active until software clears them.

Software cannot start a recording, only stop or suppress one.
Writing 0 to `WAKE_INFO_CAPTURE_DIS` does not restart a recording; it lets the next low power entry start one.

${"##"} Non-Volatile Memory Handling

If the top has a non-volatile memory controller, the power manager checks that it is idle before a low power entry, through `pwr_nvm_i.nvm_idle`, see [Abort Handling](#abort-handling).
The power manager takes no other part in powering the non-volatile memory up or down, see the documentation of the top's non-volatile memory controller.

${"##"} Supported Low Power Modes

This section details the various low power modes supported by OpenTitan.

${"###"} Deep Sleep or Standby

This is the lowest power mode of the device (outside of full power down or device held in reset).
During this state:

- Software selects it with [`CONTROL.MAIN_PD_N`](registers.md#control) set to 0.
- All source clocks are turned off, whatever the clock enables in `CONTROL`; only the clock from the always-on source runs.
- Main is clamped, its copy of the Aon clock is gated, and it is powered off.
- I/O power domains may or may not be off.
  - The state of the IO power domain has no impact on the digital core's power budget, e.g. the IO power being off does not cause the accompanying digital logic in pads or elsewhere to leak more.

${"###"} Normal Sleep

This is a fast low power mode of the device that trades-off power consumption for resume latency.
During this state:

- Software selects it with `CONTROL.MAIN_PD_N` set to 1.
- The source clocks follow the clock enables in `CONTROL`: `CORE_CLK_EN`, `IO_CLK_EN`${', and `USB_CLK_EN_LP`' if 'usb' in src_clks else ''}.
- All power domains are kept on for fast resume.
- Sensor countermeasures can be opportunistically on.
- I/O power domains may or may not be off.
  - The state of the IO power domain has no impact on the digital core's power budget, e.g. the IO power being off does not cause the accompanying digital logic in pads or elsewhere to leak more.

${"##"} Debug

When performing TAP debug, it is important for the debugging software to prevent the system from going to low power.
If the system enters low power during live debug, the debug session will be broken.
There is currently no standardized way to do this, so it is up to the debugging agent to perform the correct steps.
