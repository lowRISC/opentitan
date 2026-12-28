# CHERIoT memory subsystem FPV plan

This plan covers block-level formal property verification (FPV) of the [CHERIoT memory subsystem](../theory_of_operation.md) in Earl Grey.
The [requirements](requirements.md) state the expected behavior, and the [testplan](../../data/cheriot_mem_sys_fpv_testplan.hjson) maps them to checks.

## Verification boundary

The environment models the blocks connected to the subsystem's ports.
The formal tool can choose any input sequence that satisfies the [environment assumptions](#environment-assumptions).
The checks also observe interfaces between submodules.

![CHERIoT memory subsystem interfaces and block-level FPV boundary](cheriot_mem_sys_fpv_system.svg)

| Interface | Environment | Subsystem behavior checked |
|---|---|---|
| Core data and tag sideband | [Ibex load-store unit](../../../../vendor/lowrisc_ibex/doc/03_reference/load_store_unit.rst) | [Tag filter](requirements.md#tag-filter-requirements) forwarding, lookups and tags returned to the core. |
| Core and revocation engine host ports | `xbar_main` | Core accesses, [capability stores to the NVM](requirements.md#nvm-capability-store-wtrc-requirements) and [revocation engine reads](requirements.md#the-sweep-reads). |
| Core TRVK port and software bitmap window | Ibex TRVK filter and software | [Bitmap access](requirements.md#legal-requests) and [refusal of illegal requests](requirements.md#refused-requests). |
| Register port | Software | [Register access and errors](requirements.md#register-block-and-bus-requirements) and [sweep configuration](requirements.md#sweep-configuration-register-requirements). |
| Meta SRAM port | `sram_ctrl_meta` | [Arbitration and response routing](requirements.md#meta-sram-access-requirements) and [tag updates](requirements.md#the-write-back). |
| Alert pairs and sweep interrupt | Alert handler and interrupt controller | [Alert signaling](requirements.md#alert-requirements) and the [sweep completion interrupt](requirements.md#the-interrupt). |
| CHERIoT mode enables | [Write-once mode switch](../../../../top_earlgrey/ip_autogen/rv_core_ibex/doc/theory_of_operation.md#execution-mode-switch) | [Requests before and after the mode switch](requirements.md#enable-and-mode-switch-requirements). |

## Verification scope

### Features in scope

| Feature requirements | Testpoints |
|---|---|
| [Enable and mode switch](requirements.md#enable-and-mode-switch-requirements) | [`ena_mode`](../../data/cheriot_mem_sys_fpv_testplan.hjson#ena_mode) |
| [Tag filter](requirements.md#tag-filter-requirements) | [`tf_forward`](../../data/cheriot_mem_sys_fpv_testplan.hjson#tf_forward), [`tf_lookup`](../../data/cheriot_mem_sys_fpv_testplan.hjson#tf_lookup), [`tf_tag`](../../data/cheriot_mem_sys_fpv_testplan.hjson#tf_tag), [`tf_join`](../../data/cheriot_mem_sys_fpv_testplan.hjson#tf_join) |
| [Capability stores to the NVM (WTRC)](requirements.md#nvm-capability-store-wtrc-requirements) | [`wtrc_store`](../../data/cheriot_mem_sys_fpv_testplan.hjson#wtrc_store), [`wtrc_faults`](../../data/cheriot_mem_sys_fpv_testplan.hjson#wtrc_faults) |
| [Tag arbiter](requirements.md#tag-arbiter-requirements) | [`arb_forward`](../../data/cheriot_mem_sys_fpv_testplan.hjson#arb_forward), [`arb_return`](../../data/cheriot_mem_sys_fpv_testplan.hjson#arb_return) |
| [RMW filter](requirements.md#rmw-filter-requirements) | [`rmw_read`](../../data/cheriot_mem_sys_fpv_testplan.hjson#rmw_read), [`rmw_write`](../../data/cheriot_mem_sys_fpv_testplan.hjson#rmw_write), [`rmw_integrity`](../../data/cheriot_mem_sys_fpv_testplan.hjson#rmw_integrity) |
| [Meta SRAM access](requirements.md#meta-sram-access-requirements) | [`meta_access`](../../data/cheriot_mem_sys_fpv_testplan.hjson#meta_access), [`meta_path`](../../data/cheriot_mem_sys_fpv_testplan.hjson#meta_path), [`meta_integrity`](../../data/cheriot_mem_sys_fpv_testplan.hjson#meta_integrity) |
| [Sweep configuration registers](requirements.md#sweep-configuration-register-requirements) | [`swp_regs`](../../data/cheriot_mem_sys_fpv_testplan.hjson#swp_regs), [`swp_shadow`](../../data/cheriot_mem_sys_fpv_testplan.hjson#swp_shadow) |
| [Revocation engine](requirements.md#revocation-engine-requirements) | [`tbre_start`](../../data/cheriot_mem_sys_fpv_testplan.hjson#tbre_start), [`tbre_done`](../../data/cheriot_mem_sys_fpv_testplan.hjson#tbre_done), [`tbre_sweep`](../../data/cheriot_mem_sys_fpv_testplan.hjson#tbre_sweep), [`tbre_revoke`](../../data/cheriot_mem_sys_fpv_testplan.hjson#tbre_revoke), [`tbre_watch`](../../data/cheriot_mem_sys_fpv_testplan.hjson#tbre_watch), [`tbre_errors`](../../data/cheriot_mem_sys_fpv_testplan.hjson#tbre_errors) |
| [Register block and bus](requirements.md#register-block-and-bus-requirements) | [`reg_bus`](../../data/cheriot_mem_sys_fpv_testplan.hjson#reg_bus), [`reg_integrity`](../../data/cheriot_mem_sys_fpv_testplan.hjson#reg_integrity), [`reg_fields`](../../data/cheriot_mem_sys_fpv_testplan.hjson#reg_fields) |
| [Alerts](requirements.md#alert-requirements) | [`alert_sender`](../../data/cheriot_mem_sys_fpv_testplan.hjson#alert_sender), [`alert_causes`](../../data/cheriot_mem_sys_fpv_testplan.hjson#alert_causes) |
| [End to end](requirements.md#end-to-end-requirements) | [`e2e_subsystem`](../../data/cheriot_mem_sys_fpv_testplan.hjson#e2e_subsystem) |


### Security countermeasures

The [security countermeasure testplan](../../data/cheriot_mem_sys_sec_cm_testplan.hjson) has a standard testpoint for each countermeasure in the [register description](../../data/cheriot_mem_sys.hjson).

| Countermeasure | Related FPV testpoints |
|---|---|
| `BUS.INTEGRITY` | [`tf_forward`](../../data/cheriot_mem_sys_fpv_testplan.hjson#tf_forward), [`tf_lookup`](../../data/cheriot_mem_sys_fpv_testplan.hjson#tf_lookup), [`tf_join`](../../data/cheriot_mem_sys_fpv_testplan.hjson#tf_join), [`wtrc_store`](../../data/cheriot_mem_sys_fpv_testplan.hjson#wtrc_store), [`wtrc_faults`](../../data/cheriot_mem_sys_fpv_testplan.hjson#wtrc_faults), [`rmw_integrity`](../../data/cheriot_mem_sys_fpv_testplan.hjson#rmw_integrity), [`meta_integrity`](../../data/cheriot_mem_sys_fpv_testplan.hjson#meta_integrity), [`tbre_sweep`](../../data/cheriot_mem_sys_fpv_testplan.hjson#tbre_sweep), [`tbre_revoke`](../../data/cheriot_mem_sys_fpv_testplan.hjson#tbre_revoke), [`tbre_errors`](../../data/cheriot_mem_sys_fpv_testplan.hjson#tbre_errors), [`reg_integrity`](../../data/cheriot_mem_sys_fpv_testplan.hjson#reg_integrity), [`alert_causes`](../../data/cheriot_mem_sys_fpv_testplan.hjson#alert_causes) |
| `TBRE.CONFIG.SHADOW` | [`swp_regs`](../../data/cheriot_mem_sys_fpv_testplan.hjson#swp_regs), [`swp_shadow`](../../data/cheriot_mem_sys_fpv_testplan.hjson#swp_shadow), [`alert_sender`](../../data/cheriot_mem_sys_fpv_testplan.hjson#alert_sender), [`alert_causes`](../../data/cheriot_mem_sys_fpv_testplan.hjson#alert_causes) |
| `MEM.SW_NOACCESS` | [`meta_access`](../../data/cheriot_mem_sys_fpv_testplan.hjson#meta_access), [`ena_mode`](../../data/cheriot_mem_sys_fpv_testplan.hjson#ena_mode) |
| `INTERSIG.MUBI` | [`ena_mode`](../../data/cheriot_mem_sys_fpv_testplan.hjson#ena_mode) |
| `CORED_TAG.INTERSIG.MUBI` | [`tf_lookup`](../../data/cheriot_mem_sys_fpv_testplan.hjson#tf_lookup), [`tf_tag`](../../data/cheriot_mem_sys_fpv_testplan.hjson#tf_tag), [`alert_sender`](../../data/cheriot_mem_sys_fpv_testplan.hjson#alert_sender), [`alert_causes`](../../data/cheriot_mem_sys_fpv_testplan.hjson#alert_causes) |

### Out of scope

* **Lockstep.**
  A separate lockstep FPV testbench can verify the second copy of the logic, its enables and the enable compare.
* **Scan mode.**
  The proofs hold `scanmode_i` at `MuBi4False` and `scan_rst_ni` at `1`.

## Types of FPV checks

| Check type | What the check establishes |
|---|---|
| `forward` | A trigger or condition produces the required response. |
| `backward` | A response occurs only after or together with its trigger or condition. |
| `legal` | A value stays inside its permitted set in every cycle. |
| `stable` | A value holds until the specified event. |
| `structure` | The elaborated design has the required connections and none that are forbidden. |
| `cover` | A trace reaches the specified scenario under the proof assumptions. |

## Testbench architecture

The testbench has two proposed modules.
The environment `cheriot_mem_sys_fpv_env` instantiates the subsystem and binds in `cheriot_mem_sys_fpv_checker`, which holds the TL-UL ABVIP, the control and status register (CSR) checker and the feature checkers.

![CHERIoT memory subsystem FPV testbench and its checkers](cheriot_mem_sys_fpv_tb.svg)

### Feature checkers

| Checker | What the checker verifies |
|---|---|
| Tag path | The checker compares the tag filter's [requests, lookups and answers](requirements.md#tag-filter-requirements) with the corresponding core access. It checks that the WTRC tags an NVM capability store only after [both words match](requirements.md#the-words-of-a-capability-store), the tag arbiter returns each answer to its requester, and the RMW filter writes back only the selected tag bit. |
| Meta access | From the four requester ports, the checker computes the [legal requests](requirements.md#legal-requests) and compares them with `meta_sram_tl_o`, including the port number in the source ID. It expects [refusal answers](requirements.md#refused-requests) for other requests. |
| Revocation engine | From a [taken start](requirements.md#taking-a-start), the checker tracks the sweep up to the configured count or the top of the tagged region, whichever comes first. It checks the revocation decision against the capability's base, permissions and bitmap result, and tracks core writes in each [watch window](requirements.md#the-core-write-watch). |
| Register and alert | The checker verifies the subsystem's error status and [alert requests](requirements.md#the-alert-senders). It checks the effect of [locked sweep writes](requirements.md#locking) and how register faults reach the status fields and alerts. |
| Subsystem | The checker tracks tags in the meta SRAM for the [end-to-end checks](requirements.md#end-to-end-requirements). It also checks the [mode switch](requirements.md#at-the-mode-switch) at each reader of `cheriot_ena_i`. |

### TL-UL ABVIP

OpenTitan checks TL-UL ports with [`tlul_assert`](../../../tlul/rtl/tlul_assert.sv), which the [SVA bind](../../dv/sva/cheriot_mem_sys_bind.sv) already places on `regs_tl_d`, `cored_tl_h`, `tbre_tl_h` and `meta_sram_tl`.
This plan proposes to extend it with four additions:

* **Every port and link.**
  Instances also cover `cored_tl_d`, `corerevbm_tl`, `revbm_tl_d` and every internal link.
  Each instance can act as a host or a device, and checks the module on the other end of the link.
* **Handshake and progress.**
  New rules: a request or answer holds until taken, and every request is eventually answered.
* **Malformed requests on `regs_tl_d`.**
  An option drops legality assumptions such as `contigMask_M`.
* **Monitor outputs.**
  Instances report accepted requests and answers to the feature checkers.

### CSR checker

This plan uses the reusable CSR checker under development for the features `reggen` generates from the [register description](../../data/cheriot_mem_sys.hjson).
It models stored fields from software accesses and hardware updates on `hw2reg`.
Phase 2 adds external fields, shadowed registers, register integrity and the write-enable field inside `ALERT_TEST`.

With those checks, the register-block proof covers reset, access rules, readback, write strobes, write-enable gates and shadow errors.
At subsystem level, proofs check what the engine drives and captures, and how register strobes and errors reach status fields, interrupts and alerts.

## Assumptions and proof limits

### Clock, reset, and configuration

At subsystem startup, the environment asserts `rst_ni` and `rst_shadowed_ni` together.
In the standalone CSR shadow checks, the resets can act independently.
With `clk_i` running continuously, every run uses the [Earl Grey parameter set](../interfaces.md#supported-parameter-sets).

### Environment assumptions

**Ibex.**
Until a request is accepted, the core holds it stable.
Ibex keeps at most two outstanding requests.
The [Ibex load-store unit](../../../../vendor/lowrisc_ibex/doc/03_reference/load_store_unit.rst) sends a capability as two consecutive words, lower word first.
Both requests carry a set tag sideband for a capability load or a tagged capability store.
For a [tagged NVM store](../theory_of_operation.md#write-to-read-and-compare-filter-wtrc), the model waits for the upper-word response before sending the next request.
The `wtrc_faults` run also allows malformed requests and requests out of sequence.

**TL-UL.**
The core TRVK filter and software bitmap window follow the [TL-UL host rules](../../../tlul/README.md).
At the register port the proof requires only the host handshake rules and allows malformed requests.
The TL-UL models follow the source ID rules for [hosts](../../../tlul/README.md#source-id-requirements-for-host-elements) and [devices](../../../tlul/README.md#source-id-requirements-for-device-elements).
Modeled requesters keep one high source ID bit clear at the tag arbiter and two at the meta SRAM arbiter.
Device models eventually accept and answer requests where the run requires progress.

**Host responses and meta SRAM.**
In both `xbar_main` and `sram_ctrl_meta` models, answers arrive in order in a later cycle and hold until accepted.
The host model assumes in-order responses, consistent with the [crossbar socket's restrictions on outstanding requests](../../../tlul/README.md#tlul_socket_1n).

**Alert handler.**
During the [four-phase handshake](../../../../top_earlgrey/ip_autogen/alert_handler/doc/theory_of_operation.md#differential-alert-signaling), the model drives valid differential pairs and completes the handshake within a fixed bound.
It spaces pings at least four cycles apart.
To check the sender's response to invalid pairs, a separate registers and alerts task allows invalid ping and acknowledge pairs.

**Mode switch.**
After reset, the model starts in ePMP mode and switches to CHERIoT mode at most once.
During the switch, it drives `cheriot_ena_i`, `cheriot_ena_shadow_i`, and `cheriot_ena_cmp_i` in the [specified order](../../../../top_earlgrey/ip_autogen/rv_core_ibex/doc/theory_of_operation.md#enable-distribution).
During the [write sequence](../../../../top_earlgrey/ip_autogen/rv_core_ibex/doc/theory_of_operation.md#write-sequence), the core sends no capability accesses.

## Proof runs

A single proof of the whole subsystem is difficult to model and to converge because of its large state space.
The plan therefore splits it into proof runs by assume-guarantee reasoning.
Each partitioned run keeps the RTL outlined in the figure below and black-boxes the other subsystem modules.

Contracts C1 to C7 describe what each partition guarantees at its interfaces.
The run that keeps the driving RTL proves the contract.
When another run black-boxes that RTL, it can assume the contract to constrain the black-box outputs.
For example, the tag path run proves that RMW filter requests obey TL-UL (contract C4).
The meta access run assumes that guarantee at the interface and leaves the tag filter RTL outside the proof.

![CHERIoT memory subsystem FPV proofs and the contracts between them](cheriot_mem_sys_fpv_proofs.svg)

| Proof run | Testpoints | Setup |
|---|---|---|
| Tag path | `tf_*`, `wtrc_store`, `arb_*`, `rmw_*`, and the tag-path checks in `alert_*` | Keeps the core tag filter, WTRC, tag arbiter and RMW filter. The alert checks follow faults from their source to the sender input. |
| Capability store faults | `wtrc_faults` | Keeps the tag path RTL. Checks ordinary matched pairs alongside partial writes, sequence errors and request or response integrity faults. |
| Meta access | `meta_*` | Keeps the four meta access checkers and the meta arbiter. |
| Revocation engine | `tbre_*`, the engine copy checks of `swp_regs` and the engine-driven reset values in `reg_fields` | Keeps the revocation engine, its tag and TRVK filters, the core write watch, the tag arbiter and their alert logic. |
| Registers and alerts | Register and sender checks in `reg_*`, `alert_*` and `swp_*` | Keeps the register block and alert senders. Checks register fault propagation, invalid alert pairs and the receiver’s response to a ping that overlaps an alert. |
| Shadow fault and sweep | Storage error checks in `swp_shadow` and `alert_causes` | Keeps the shadowed registers, revocation engine and alert path. Requires a reachable storage error to check status, alert and sweep continuation. |
| CSR register block | CSR checks in `reg_*`, `swp_*` and the `ALERT_TEST.regwen` checks in `alert_sender` | Keeps the generated register block and lets the tool choose hardware inputs on `hw2reg`. The planned shadow checks allow independent main and shadow resets in this run. |
| Mode | `ena_mode` and the mode-switch checks in `alert_sender` | Keeps the full subsystem RTL. The mode check tests main-path gating when all three enables take an invalid value, as in the [switch error state](../../../../top_earlgrey/ip_autogen/rv_core_ibex/doc/theory_of_operation.md#error-state). The alert check verifies that a legal switch raises no fatal alert. |
| Whole subsystem | `e2e_subsystem` | Keeps the full subsystem RTL. Runs the tag, progress and alert checks with their respective [response assumptions](#environment-assumptions). |
