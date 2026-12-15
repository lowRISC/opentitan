<%!
  from ipgen.pinmux_gen import PART_BOTH
%>\
<%\
# Show the sparse testpoints only where pad selections are restricted.
# An empty pad list permits every MIO pad.
sparse_inputs = any(0 < len(port["pads"]) < n_mio_pads for port in mio_periph_ins)
sparse_outputs = any(0 < len(port["pads"]) < n_mio_pads for port in mio_periph_outs)

# Show the shared-selector check only when an input is routed to both partitions.
shared_inputs = any(port["partition"] == PART_BOTH for port in mio_periph_ins)

# Show the zero-input check when the wakeup configuration excludes any pad.
restricted_wakeup_pads = not (all(mio_pad_wakeup) and all(dio_pad_wakeup))

# The NDM reset explanation and strap assumptions describe Earl Grey's reset wiring.
earlgrey_ndm_reset = topname == "earlgrey" and enable_strap_sampling

# Link to the top's alert handler documentation where it exists.
# English Breakfast uses a model at the pinmux interface.
alert_doc = (
    f"../../../../../top_{topname}/ip_autogen/alert_handler/doc/theory_of_operation.md"
    if topname in ("earlgrey", "darjeeling")
    else None
)
%>\
# Pinmux FPV plan

This plan scopes block-level formal property verification (FPV) of the complete [pinmux][], including its register banks.
The [requirements][r-requirements] define the expected behavior, and the [environment FPV testplan](../../data/pinmux_env_fpv_testplan.hjson) maps each requirement to its checks.

${"##"} Verification boundary

The primary contains the single TL-UL interface, registers, sleep retention and wakeup logic.
% if enable_boundary_scan_bypass:
The secondary sends the boundary scan bypass signals to the primary.
The primary applies the bypass after sleep retention and any JTAG override.
% endif

![${topname} interfaces and FPV boundary](pinmux_fpv_system.svg)

% if topname == "earlgrey":
Domain A is the always-on (AON) power domain.
Domain B is the Main power domain.
% elif topname in ("darjeeling", "englishbreakfast"):
Domains A and B are both in the Main power domain.
% endif

Dashed blocks and connections in the diagram show optional features or routes.

## Explain the peer models for English Breakfast's tied-off or unused interfaces.
% if topname == "englishbreakfast":
English Breakfast ties the alert receiver to its idle value and leaves the alert sender output unused.
The plan models an alert handler at that interface.

The chip also ties the life cycle controls Off and leaves the life cycle and RISC-V TAP requests unconnected.
The plan models those peers at the pinmux ports.

% endif
The table lists the interfaces checked for this top.
The checks verify behavior at the pinmux top-level interfaces with input stimulus constrained by the [environment assumptions][assumptions].

| Interface                       | Environment                                                                                             | Behavior checked                                                                                                      |
| ------------------------------- | ------------------------------------------------------------------------------------------------------- | --------------------------------------------------------------------------------------------------------------------- |
| Peripherals                     | Output data and output enables are unconstrained.                                                       | Each peripheral input receives its selected multiplexed I/O (MIO) source or its fixed dedicated I/O (DIO) connection. |
| Pad ring                        | Each pad input changes independently.                                                                   | Output data, output enable and attributes of each pad.                                                                |
| TL-UL host                      | The [host assumptions][assumptions] apply, and request fields may be malformed.                         | The response to each request, including error responses for malformed requests.                                       |
| Alert handler                   | The [handshake assumptions][assumptions] apply.                                                         | Fatal alert signaling and the [ping response][r-fatal-alert].                                                                          |
% if enable_usb_wakeup:
| Power manager                   | The [power manager assumptions][assumptions] apply.                                                     | Pad and USB wakeup requests.                                                                                          |
% else:
| Power manager                   | The [power manager assumptions][assumptions] apply.                                                     | Pad wakeup requests.                                                                                                  |
% endif
% if enable_strap_sampling:
| Life cycle controller           | The model supplies any 4-bit life cycle control value.                                                  | JTAG to the life cycle test access port (TAP), when selected and when isolated.                                       |
| `rv_dm`                         | The model supplies the TAP response under the environment assumptions.                                  | The RISC-V TAP request and the [latched debug enable][r-latched-debug-enable].                                                                  |
| DFT and analog sensor top (AST) | The model drives scan mode and leaves the DFT TAP hold input unconstrained.                             | The DFT TAP request and the sampled DFT straps.                                                                       |
% endif
% if enable_boundary_scan_bypass:
| Life cycle controller           | `lc_boundary_scan_en_i` can take any 4-bit value.                                                       | The life cycle qualifier gates the secondary's per-pad bypass enables.                                                |
% endif
% if enable_rram_tap:
| RRAM macro                      | The macro returns any TAP response.                                                                     | The RRAM TAP request when access is enabled, and the values driven during isolation.                                  |
% endif
% if enable_usb_wakeup:
| usbdev and the USB PHY          | USB inputs are unconstrained except for the [pull-up enables][assumptions].                             | USB wakeup module connections and the response to USB wake events.                                                    |
% endif
| Clock and reset managers        | The [always-on clock](#clocks) runs at one fifth of `clk_i`, and each reset is applied once at startup. | Clock-domain crossing behavior at the modeled 5:1 ratio.                                                              |

${"##"} Verification scope

${"###"} Features in scope

% if sparse_inputs or sparse_outputs:
The sparse routing testpoints check what happens when software selects a connection that the muxing matrix does not support.

% endif
| Feature requirements                                                 | Testpoints                                                                    |
| -------------------------------------------------------------------- | ----------------------------------------------------------------------------- |
| [Input selection][r-input-selection]                                 | `input_select`, `reset_state`                                                 |
% if sparse_inputs:
| [Sparse input routing][r-sparse]                                     | `sparse_input_routing`                                                        |
% endif
| [Output selection][r-output-selection]                               | `output_select`, `reset_state`                                                |
% if sparse_outputs:
| [Sparse output routing][r-output-selection]                          | `output_pad_restriction`                                                      |
% endif
| [Pad attributes][r-pad-attributes]                                   | `pad_attr`                                                                    |
| [Sleep retention][r-sleep-retention]                                 | `sleep_retention`, `reset_state`                                              |
| [Register banks and bus][r-register-block-and-bus]                   | `register_block`, `tlul_bus`, `alert`, `reset_state`, `sleep_retention`, `wakeup_cause`, `wakeup_sync` |
| [Register locks][r-register-locks]                                   | `register_block`, `regwen`, `reset_state`                                     |
| [Wakeup detectors][r-wakeup-detectors]                               | `wakeup_detect`, `wakeup_cause`, `wakeup_sync`                                |
% if enable_usb_wakeup:
| [USB wakeup][r-usb-wakeup]                                           | `usb_wakeup_ports`, `usb_wakeup`                                              |
% endif
% if enable_strap_sampling:
| [Strap sampling][r-strap-sampling]                                   | `tap_strap_sampling`                                                          |
| [Latched debug enable][r-latched-debug-enable]                       | `debug_enable`                                                                |
| [TAP selection and the JTAG pads][r-tap-selection-and-the-jtag-pads] | `tap_select`, `jtag_pad`, `tap_strap_sampling`, `debug_enable`, `reset_state`, `dft_strap_sampling` |
| [DFT straps][r-dft-straps]                                           | `dft_strap_sampling`                                                          |
% endif
% if enable_rram_tap:
| [RRAM TAP][r-rram-tap]                                               | `rram_tap_select`, `tap_select`                                               |
% endif
% if enable_boundary_scan_bypass:
| [Boundary scan bypass][r-boundary-scan-bypass]                       | `boundary_scan_bypass`                                                        |
% endif

${"###"} Security countermeasures

The [register description][] declares the [security countermeasures][r-security].
The companion requirements will describe the expected behavior of each countermeasure.

% if enable_strap_sampling:
The [security countermeasure testplan][] lists a standard testpoint for each countermeasure except `LC_HW_DEBUG_CLR.INTERSIG.MUBI`, which the FPV testpoint `debug_enable` checks.
% else:
The [security countermeasure testplan][] lists a standard testpoint for each declared countermeasure.
% endif

${"###"} Out of scope

* **Wakeup with `clk_i` stopped.**
  The proofs keep `clk_i` running for pad${" and USB" if enable_usb_wakeup else ""} wakeup.
  This clock can stop during [sleep][].
* **Reset during operation.**
  The proofs apply reset only at startup.
  The [reset structure checks](#reset-structure-checks) cover part of that gap by tracing which resets reach the register state.
% if enable_strap_sampling:
  The same checks trace which resets reach the JTAG and DFT strap state.
% endif
% if enable_usb_wakeup:
  They also trace which resets reach the USB wakeup state.
% endif
* **Alert signaling faults.**
  The proofs never corrupt the alert ping and acknowledge pairs, so they do not check these faults or the ${"[in-band reset][]" if alert_doc else "in-band reset"}.
  The FPV testbenches of the alert primitives check them on `prim_alert_sender`, which the pinmux instantiates.

${"##"} Types of FPV checks

The companion testplan will use these types in the Kind column of its check tables.

| Check type                    | What the check establishes                                                                        |
| ----------------------------- | ------------------------------------------------------------------------------------------------- |
| `forward`                     | A trigger or a condition produces the required response.                                          |
| `backward`                    | A response occurs only after or together with its trigger or condition.                           |
| Forward and backward (`both`) | The observed value equals an expected value, in every cycle or whenever a stated condition holds. |
| `legal`                       | A value stays inside its permitted set.                                                           |
| `stable`                      | A value holds over a stated period or until a specified event.                                    |
| `structure`                   | The elaborated design has the required connections and none that are forbidden.                   |
% if enable_usb_wakeup:
| `gap`                         | An unresolved behavior contract blocks the check.                                                |
% endif

${"##"} Testbench architecture

Earl Grey, English Breakfast, and Darjeeling will share one FPV environment.
For each top, `ipgen` generates the Pinmux RTL and FPV environment from the same configuration.
That configuration determines which checkers the environment instantiates and connects, and which proof assumptions apply.

The formal wrapper will use `TargetCfg`, `AlertAsyncOn`, and `AlertSkewCycles` from the generated chip integration.

% if topname == "earlgrey":
${"###"} Earl Grey testbench

The planned Earl Grey testbench uses a formal top, `pinmux_fpv_top`, with both pinmux partitions.
It connects their intra-IP connections as the Earl Grey top does and uses the same pad configuration in both partitions.

The plan binds `pinmux_fpv_env` to the formal top and places the TL-UL and CSR checkers on the primary partition.
Earl Grey is the first top configured to run `pinmux_env_fpv` in [DVSim][].
`pinmux_env_fpv` will replace `pinmux_fpv` and `pinmux_chip_fpv` once the new testbench is ready.

![Earl Grey FPV testbench and its checkers](pinmux_fpv_tb.svg)

The default run uses Earl Grey's chip setting of `SecVolatileRawUnlockEn = 0`.
A separate strap-override run will set `SecVolatileRawUnlockEn = 1`.
With `strap_en_i` low and continuous sampling disabled, the check verifies that a rising `strap_en_override_i` causes the enabled straps to capture their pad values once.

% endif
${"###"} Feature checkers

| Checker              | What the checker verifies                                                                                                                                                                                                                                                                    |
| -------------------- | -------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| Input selection      | Each MIO peripheral input against its `MIO_PERIPH_INSEL` or [reset selection][r-reset] and each DIO peripheral input against its fixed connection.                                                                                                                                                      |
| Pad output           | Pad data and enables against their `MIO_OUTSEL` or [reset selections][r-output-selection], [sleep retention][r-sleep-retention] and fixed DIO routes. [Normal attributes][r-pad-attributes] against the pad registers with unsupported bits masked.                                                                                                         |
% if enable_boundary_scan_bypass:
| Boundary scan bypass | The final selection for each pad, the secondary's per-pad enable and supported attribute bits, and the tie-offs and connections in the complete wrapper.                                                                                                                                     |
% endif
| Locks, bus and alert | A valid write leaves a locked pad attribute unchanged, and the CSR checker expects the write to receive no error. For an incorrect command or data integrity code, the checker expects a fatal alert even without device acceptance and an error response if the device accepts the request. |
| Wakeup detectors     | The request of each enabled detector for its [cause bit][r-wakeup-detectors] on its programmed edge or timed condition, the priority of a software clear on the same `clk_aon_i` edge, and `pin_wkup_req_o` as the OR of the [cause bits][r-the-wakeup-request].                                                                           |
% if enable_usb_wakeup:
| USB wakeup           | The [module connections][r-connections], [wake events][r-the-wake-events] and [pull-up enables][r-the-pull-ups]. The pull-up checks cover usbdev control and active wakeup-module control before sense-lost. [Issue #18562][] tracks the expected pull-up behavior after VBUS/SENSE loss and before wake acknowledgment. |
% endif
% if enable_strap_sampling:
| Straps and TAPs      | The sampling of the [TAP straps][r-strap-sampling] and [DFT straps][r-dft-straps], the setting and clearing of the [latched debug enable][r-latched-debug-enable], and JTAG routing and isolation under the [TAP enable conditions][r-tap-terms]. The checker gives the expected TAP selection to the pad output and input selection checkers.                            |
% endif
% if shared_inputs or enable_strap_sampling or sparse_outputs or restricted_wakeup_pads:

    % if shared_inputs:
For an input shared by both partitions, the input selection checker compares both outputs against the source selected by the shared selector.
    % endif
    % if enable_strap_sampling:
The input selection checker verifies that the JTAG pad is masked while a TAP is enabled, and the pad output checker verifies the TAP override.
    % endif
    % if sparse_outputs:
The pad output checker covers sparse output selections.
    % endif
    % if restricted_wakeup_pads:

For a pad outside the configured wakeup list, the wakeup checker expects 0 at the detector input.
    % endif
% endif

${"###"} TL-UL ABVIP

The TL-UL ABVIP builds on the existing OpenTitan [TL-UL protocol checker][], `tlul_assert`, and checks each response against the TL-UL device protocol.
A shared bus monitor matches each accepted request to its response for the other checkers.

The bus and alert checker derives expected integrity codes from `tlul_pkg`.
Separate FPV testbenches cover the SECDED modules used by the register interface.

${"###"} CSR checker

The CSR checker builds on the CSR assertions that `reggen` generates for FPV (`pinmux_csr_assert_fpv`), which cover reads and writes of registers that hardware does not write.
The generated checker limits source IDs to 0 through 10.
The response-source check uses one outstanding request and runs without the generated assumption on `d_source`.

For the `register_block` testpoint, it checks [reset values][r-register-fields] and [reads and writes][r-register-fields] of fields that hardware can update.
It checks each field's update priority when software and hardware write on the same edge, including fields where a software clear wins.
It also covers [`ALERT_TEST`][r-bus-terms], [`REGWEN` locks][r-register-locks] and [error responses][r-error-conditions].

${"###"} Reset structure checks

These checks inspect the elaborated RTL during proof setup.
A missing flop is reported as an error, and a forbidden connection stops the setup.
% if earlgrey_ndm_reset:

In Earl Grey with hardware debug enabled, a non-debug module (NDM) reset on its own asserts `rst_ni` and `rst_aon_ni` and leaves `rst_sys_ni` deasserted.
The JTAG and DFT strap state must survive that reset.
% endif

| State      | Flops                                                                                                               | Reset rule                                                                                                                       |
| ---------- | ------------------------------------------------------------------------------------------------------------------- | -------------------------------------------------------------------------------------------------------------------------------- |
% if enable_strap_sampling:
| JTAG       | The [sampled TAP straps][r-between-samples-and-after-reset], the [latched debug enable][r-setting-and-holding] and the [registered enables][r-life-cycle-enables-and-the-ndm-reset] of the life cycle, RISC-V and DFT TAPs. | Neither `rst_ni` nor `rst_aon_ni` reaches the reset pin or the data logic.                                                       |
| DFT straps | The [sampled DFT straps][r-between-samples] `dft_strap_q` and their [valid bit][r-between-samples] `dft_strap_valid_q`.                                       | The same as for the JTAG state.                                                                                                  |
% endif
% if enable_usb_wakeup:
| USB wakeup | Every flop of the USB wakeup module.                                                                                | Each flop resets on the [always-on reset][r-connections] `rst_aon_ni`. Data inputs are not checked, because they can come from flops on `rst_ni`. |
% endif
| Registers  | The reggen fields and the pad attribute registers of the [primary clock domain][r-clock-and-reset-domains].                                      | Each flop resets on `rst_ni` through wires or buffers only.                                                                      |

${"##"} Assumptions and proof limits

${"###"} Clocks

Both partitions have a `clk_i` port, and the primary also uses `clk_aon_i`.
% if enable_boundary_scan_bypass:
The boundary scan bypass synchronizer uses the secondary's `clk_i`.
% endif

The proofs keep both partitions powered and run both clocks continuously at a 5:1 ratio of `clk_i` to `clk_aon_i`.
At this ratio, a configuration or threshold write and a later enable write can reach their [AON copies][r-wakeup-terms] on the same `clk_aon_i` edge.
The [write-ordering check][r-the-aon-copies] covers this case.

${"###"} Checker timing

The checks account for synchronization and startup delays.

| Check                          | Timing                                                                                                                 |
| ------------------------------ | ---------------------------------------------------------------------------------------------------------------------- |
% if enable_strap_sampling:
| DFT TAP selection              | After startup the checker compares each cycle against the expected synchronized `lc_dft_en_i`.                         |
% if enable_rram_tap:
| RRAM TAP selection             | After startup the checker compares each cycle against the expected synchronized `lc_nvm_debug_en_i`.                   |
| JTAG pad output and attributes | The pad checker uses synchronized `lc_dft_en_i` for the DFT TAP and synchronized `lc_nvm_debug_en_i` for the RRAM TAP. |
% else:
| JTAG pad output and attributes | The pad checker uses synchronized `lc_dft_en_i` for the DFT TAP.                                                       |
% endif
% endif
| Wakeup detection | The comparisons from the watched pad to the forwarded value allow synchronizer and filter startup. The checks of the filter, prior-sample register and detection logic apply from reset release. |
% if enable_strap_sampling:

RISC-V TAP selection uses the [latched debug enable][r-latched-debug-enable].
The TAP checks use the registered enable for TCK and TRST_N one `clk_i` cycle after the other request fields.
% endif

${"###"} Environment assumptions

**TL-UL host.**
The host keeps at most one request outstanding per source ID, as `tlul_assert` requires.
The proof also requires the host to hold `a_valid` and the request fields until acceptance.

The host may send instruction fetches or malformed requests with valid integrity codes during the [error condition][r-error-conditions] checks.
The malformed-mask checks relax the host mask-contiguity assumption while retaining the device response checks.
The integrity error checks allow incorrect command or data integrity codes.

**Alert handler.**
The proof assumes that the handler drives complementary pairs in the ${"[four-phase handshake][]" if alert_doc else "four-phase handshake"}.
The model allows up to eight `clk_i` cycles for a reply at each phase where the sender waits.
The alert run excludes the sender assumptions from `FPV_ALERT_NO_SIGINT_ERR` so the model can delay an acknowledgement.

% if alert_doc:
It sends the next ping at least four `clk_i` cycles after the previous ping response completes, based on the [ping timer][].
% else:
The model waits at least four `clk_i` cycles after the previous ping response completes before it sends another ping.
% endif

**Power manager.**
The power manager drives `sleep_en_i` [synchronously][] to `clk_i`.
% if enable_strap_sampling:
The model pulses `strap_en_i` for one `clk_i` cycle after each full reset.
% if earlgrey_ndm_reset:
The Earl Grey model sends no pulse after an [NDM reset][].
% endif

**Straps and TAPs.**
The pinmux ignores `strap_en_override_i` when `SecVolatileRawUnlockEn` is 0.
When the parameter is 1, the environment assumes that once `strap_en_override_i` rises, it stays high until reset.
The JTAG pad run disables the inherited assumptions that force RISC-V and DFT TAP responses to zero under their Off conditions.
% endif
% if enable_boundary_scan_bypass:

**Boundary scan bypass.**
The combined-wrapper run checks that the open-source DFT hooks are tied low.
The separate secondary run drives the DFT hooks before the life cycle gate and checks the gated per-pad enables.
The primary-only run drives the bypass fields at `s2p_i` and checks the final pad outputs on both mux paths.

While isolation clamps the bypass signals, the primary sees a bypass enable of 0 for every pad.
While the bypass logic is in reset, the DFT model keeps all bypass requests at 0.
The model also leaves bypass disabled on the JTAG pads used by the TAP that controls boundary scan.
% endif

**Detector programming.**
The detection checks assume that `MODE` and `CNT_TH` stay fixed while the detector remains enabled in the `clk_aon_i` domain.
The wakeup run excludes `PinmuxWkupStable_A` so the checker can detect a request that drops while a cause remains set.
% if enable_usb_wakeup:

**USB suspend.**
The proof holds both pull-up enables stable for four `clk_aon_i` cycles before a [suspend request][], so the wakeup module captures their synchronized values.
Exactly one enable is asserted in each cycle from the start of that window through the request, as on a connected [Suspended link][].
% if topname == "earlgrey":
After the request, the enables are unconstrained on purpose because usbdev may lose power [during deep sleep][].
% else:
After the request, the proof leaves the inputs unconstrained so the checker can verify that the active module uses the captured values before sense is lost.
% endif
% endif

[assumptions]: #environment-assumptions
[security countermeasure testplan]: ../../data/pinmux_sec_cm_testplan.hjson
[sleep]: ../theory_of_operation.md#retention-and-wakeup-features
[TL-UL protocol checker]: ../../../../../ip/tlul/doc/TlulProtocolChecker.md
% if alert_doc:
[in-band reset]: ${alert_doc}#employed-solution
[four-phase handshake]: ${alert_doc}#differential-alert-signaling
[ping timer]: ${alert_doc}#lfsr-timer
% endif
[synchronously]: ../../../../data/top_${topname}.hjson
% if earlgrey_ndm_reset:
[NDM reset]: ../theory_of_operation.md#non-debug-module-reset
% endif
% if enable_usb_wakeup:
[suspend request]: ../../../../../ip/usbdev/doc/theory_of_operation.md#optional-external-aonwake-functionality
[Suspended link]: ../../../../../ip/usbdev/doc/theory_of_operation.md#usb-link-state
[Issue #18562]: https://github.com/lowRISC/opentitan/issues/18562
% if topname == "earlgrey":
[during deep sleep]: ../../../../../ip/usbdev/doc/wake_resume.md#suspending
% endif
% endif

[pinmux]: ../theory_of_operation.md
[register description]: ../../data/pinmux.hjson
% if topname == "earlgrey":
[DVSim]: https://github.com/lowRISC/dvsim
% endif

[r-bus-terms]: requirements.md#terms-used-in-the-register-block-and-bus-requirements
[r-clock-and-reset-domains]: requirements.md#clock-and-reset-domains
[r-error-conditions]: requirements.md#error-conditions
[r-fatal-alert]: requirements.md#fatal-alert
[r-input-selection]: requirements.md#input-selection-requirements
[r-output-selection]: requirements.md#output-selection-requirements
[r-pad-attributes]: requirements.md#pad-attribute-requirements
[r-register-block-and-bus]: requirements.md#register-block-and-bus-requirements
[r-register-fields]: requirements.md#register-fields
[r-register-locks]: requirements.md#register-lock-requirements
[r-requirements]: requirements.md
[r-reset]: requirements.md#post-reset-selection
[r-security]: requirements.md#security-countermeasures
[r-sleep-retention]: requirements.md#sleep-retention-requirements
[r-the-aon-copies]: requirements.md#the-aon-copies
[r-the-wakeup-request]: requirements.md#the-wakeup-request
[r-wakeup-detectors]: requirements.md#wakeup-detector-requirements
[r-wakeup-terms]: requirements.md#terms-used-in-the-wakeup-requirements
% if sparse_inputs:
[r-sparse]: requirements.md#inputs-forced-to-zero
% endif
% if enable_usb_wakeup:
[r-connections]: requirements.md#connections
[r-the-pull-ups]: requirements.md#the-pull-ups
[r-the-wake-events]: requirements.md#the-wake-events
[r-usb-wakeup]: requirements.md#usb-wakeup-requirements
% endif
% if enable_strap_sampling:
[r-between-samples]: requirements.md#between-samples
[r-between-samples-and-after-reset]: requirements.md#between-samples-and-after-reset
[r-dft-straps]: requirements.md#dft-strap-requirements
[r-latched-debug-enable]: requirements.md#latched-debug-enable-requirements
[r-life-cycle-enables-and-the-ndm-reset]: requirements.md#life-cycle-enables-and-the-ndm-reset
[r-setting-and-holding]: requirements.md#setting-and-holding
[r-strap-sampling]: requirements.md#strap-sampling-requirements
[r-tap-selection-and-the-jtag-pads]: requirements.md#tap-selection-and-jtag-pad-requirements
[r-tap-terms]: requirements.md#terms-used-in-the-tap-selection-requirements
% endif
% if enable_rram_tap:
[r-rram-tap]: requirements.md#rram-tap-requirements
% endif
% if enable_boundary_scan_bypass:
[r-boundary-scan-bypass]: requirements.md#boundary-scan-bypass-requirements
% endif
