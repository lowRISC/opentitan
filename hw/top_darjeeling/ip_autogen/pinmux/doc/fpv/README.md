# Pinmux FPV plan

This plan scopes block-level formal property verification (FPV) of the complete [pinmux][], including its register banks.
The companion requirements and testplan will define the expected behavior and map each requirement to its checks.

## Verification boundary

The primary contains the single TL-UL interface, registers, sleep retention and wakeup logic.

![darjeeling interfaces and FPV boundary](pinmux_fpv_system.svg)

Domains A and B are both in the Main power domain.

Dashed blocks and connections in the diagram show optional features or routes.

The table lists the interfaces checked for this top.
The checks verify behavior at the pinmux top-level interfaces with input stimulus constrained by the [environment assumptions][assumptions].

| Interface                       | Environment                                                                                             | Behavior checked                                                                                                      |
| ------------------------------- | ------------------------------------------------------------------------------------------------------- | --------------------------------------------------------------------------------------------------------------------- |
| Peripherals                     | Output data and output enables are unconstrained.                                                       | Each peripheral input receives its selected multiplexed I/O (MIO) source or its fixed dedicated I/O (DIO) connection. |
| Pad ring                        | Each pad input changes independently.                                                                   | Output data, output enable and attributes of each pad.                                                                |
| TL-UL host                      | The [host assumptions][assumptions] apply, and request fields may be malformed.                         | The response to each request, including error responses for malformed requests.                                       |
| Alert handler                   | The [handshake assumptions][assumptions] apply.                                                         | Fatal alert signaling and the ping response.                                                                          |
| Power manager                   | The [power manager assumptions][assumptions] apply.                                                     | Pad wakeup requests.                                                                                                  |
| Clock and reset managers        | The [always-on clock](#clocks) runs at one fifth of `clk_i`, and each reset is applied once at startup. | Clock-domain crossing behavior at the modeled 5:1 ratio.                                                              |

## Verification scope

### Features in scope

| Feature requirements            | Testpoints                                                                    |
| ------------------------------- | ----------------------------------------------------------------------------- |
| Input selection                 | `input_select`, `reset_state`                                                 |
| Output selection                | `output_select`, `reset_state`                                                |
| Pad attributes                  | `pad_attr`                                                                    |
| Sleep retention                 | `sleep_retention`, `reset_state`                                              |
| Register banks and bus          | `register_block`, `tlul_bus`, `alert`, `reset_state`, `sleep_retention`, `wakeup_cause`, `wakeup_sync` |
| Register locks                  | `register_block`, `regwen`, `reset_state`                                     |
| Wakeup detectors                | `wakeup_detect`, `wakeup_cause`, `wakeup_sync`                                |

### Security countermeasures

The [IP description][] declares the security countermeasures.
The companion requirements will describe the expected behavior of each countermeasure.

The [security countermeasure testplan][] lists a standard testpoint for each declared countermeasure.

### Out of scope

* **Wakeup with `clk_i` stopped.**
  The proofs keep `clk_i` running for pad wakeup.
  In [deep sleep][sleep], `clk_aon_i` still clocks the pad wakeup detectors and the cause bits that drive `pin_wkup_req_o`.
  When `clk_i` stops, registers such as `WKUP_DETECTOR_PADSEL` retain the settings the detectors use.
* **Reset during operation.**
  The proofs apply reset only at startup.
  The [reset structure checks](#reset-structure-checks) cover part of that gap by tracing which resets reach the register state.
* **Alert signaling faults.**
  The proofs never corrupt the alert ping and acknowledge pairs, so they do not check these faults or the [in-band reset][].
  The FPV testbenches of the alert primitives check them on `prim_alert_sender`, which the pinmux instantiates.

## Types of FPV checks

The companion testplan will use these types in the Kind column of its check tables.

| Check type                    | What the check establishes                                                                        |
| ----------------------------- | ------------------------------------------------------------------------------------------------- |
| `forward`                     | A trigger or a condition produces the required response.                                          |
| `backward`                    | A response occurs only after or together with its trigger or condition.                           |
| Forward and backward (`both`) | The observed value equals an expected value, in every cycle or whenever a stated condition holds. |
| `legal`                       | A value stays inside its permitted set.                                                           |
| `stable`                      | A value holds over a stated period or until a specified event.                                    |
| `structure`                   | The elaborated design has the required connections and none that are forbidden.                   |

## Testbench architecture

Earl Grey, English Breakfast, and Darjeeling will share one FPV environment.
For each top, `ipgen` generates the Pinmux RTL and FPV environment from the same configuration.
That configuration determines which checkers the environment instantiates and connects, and which proof assumptions apply.

The formal wrapper will use `TargetCfg`, `AlertAsyncOn`, and `AlertSkewCycles` from the generated chip integration.

### Feature checkers

| Checker              | What the checker verifies                                                                                                                                                                                                                                                                    |
| -------------------- | -------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| Input selection      | Each MIO peripheral input against its `MIO_PERIPH_INSEL` or reset selection and each DIO peripheral input against its fixed connection.                                                                                                                                                      |
| Pad output           | Pad data and enables against their `MIO_OUTSEL` or reset selections, sleep retention and fixed DIO routes. Normal attributes against the pad registers with unsupported bits masked.                                                                                                         |
| Locks, bus and alert | A valid write leaves a locked pad attribute unchanged, and the CSR checker expects the write to receive no error. For an incorrect command or data integrity code, the checker expects a fatal alert even without device acceptance and an error response if the device accepts the request. |
| Wakeup detectors     | The request of each enabled detector for its cause bit on its programmed edge or timed condition, the priority of a software clear on the same `clk_aon_i` edge, and `pin_wkup_req_o` as the OR of the cause bits.                                                                           |

### TL-UL ABVIP

The TL-UL ABVIP builds on the existing OpenTitan [TL-UL protocol checker][], `tlul_assert`, and checks each response against the TL-UL device protocol.
A shared bus monitor matches each accepted request to its response for the other checkers.

[Issue #33355][] tracks development of the TL-UL ABVIP.

The bus and alert checker derives expected integrity codes from `tlul_pkg`.
Separate FPV testbenches cover the SECDED modules used by the register interface.

### CSR checker

The CSR checker builds on the CSR assertions that `reggen` generates for FPV (`pinmux_csr_assert_fpv`), which cover reads and writes of registers that hardware does not write.
The generated checker limits source IDs to 0 through 10.
The response-source check uses one outstanding request and runs without the generated assumption on `d_source`.

For the `register_block` testpoint, it checks reset values and reads and writes of fields that hardware can update.
It checks each field's update priority when software and hardware write on the same edge, including fields where a software clear wins.
It also covers `ALERT_TEST`, `REGWEN` locks and error responses.

### Reset structure checks

These checks inspect the elaborated RTL during proof setup.
A missing flop is reported as an error, and a forbidden connection stops the setup.

| State      | Flops                                                                                                               | Reset rule                                                                                                                       |
| ---------- | ------------------------------------------------------------------------------------------------------------------- | -------------------------------------------------------------------------------------------------------------------------------- |
| Registers  | The reggen fields and the pad attribute registers of the primary clock domain.                                      | Each flop resets on `rst_ni` through wires or buffers only.                                                                      |

## Assumptions and proof limits

### Clocks

Both partitions have a `clk_i` port, and the primary also uses `clk_aon_i`.

The proofs keep both partitions powered and run both clocks continuously at a 5:1 ratio of `clk_i` to `clk_aon_i`.
At this ratio, a configuration or threshold write and a later enable write can reach their AON copies on the same `clk_aon_i` edge.
The write-ordering check covers this case.

### Checker timing

The checks account for synchronization and startup delays.

| Check                          | Timing                                                                                                                 |
| ------------------------------ | ---------------------------------------------------------------------------------------------------------------------- |
| Wakeup detection | The comparisons from the watched pad to the forwarded value allow synchronizer and filter startup. The checks of the filter, prior-sample register and detection logic apply from reset release. |

### Environment assumptions

**TL-UL host.**
The host keeps at most one request outstanding per source ID, as `tlul_assert` requires.
The proof also requires the host to hold `a_valid` and the request fields until acceptance.

The host may send instruction fetches or malformed requests with valid integrity codes during the error condition checks.
The malformed-mask checks relax the host mask-contiguity assumption while retaining the device response checks.
The integrity error checks allow incorrect command or data integrity codes.

**Alert handler.**
The proof assumes that the handler drives complementary pairs in the [four-phase handshake][].
The model allows up to eight `clk_i` cycles for a reply at each phase where the sender waits.
The alert run excludes the sender assumptions from `FPV_ALERT_NO_SIGINT_ERR` so the model can delay an acknowledgement.

It sends the next ping at least four `clk_i` cycles after the previous ping response completes, based on the [ping timer][].

**Power manager.**
The power manager drives `sleep_en_i` [synchronously][] to `clk_i`.

**Detector programming.**
The detection checks assume that `MODE` and `CNT_TH` stay fixed while the detector remains enabled in the `clk_aon_i` domain.
The wakeup run excludes `PinmuxWkupStable_A` so the checker can detect a request that drops while a cause remains set.

[assumptions]: #environment-assumptions
[security countermeasure testplan]: ../../data/pinmux_sec_cm_testplan.hjson
[sleep]: ../theory_of_operation.md#retention-and-wakeup-features
[TL-UL protocol checker]: ../../../../../ip/tlul/doc/TlulProtocolChecker.md
[in-band reset]: ../../../../../top_darjeeling/ip_autogen/alert_handler/doc/theory_of_operation.md#employed-solution
[four-phase handshake]: ../../../../../top_darjeeling/ip_autogen/alert_handler/doc/theory_of_operation.md#differential-alert-signaling
[ping timer]: ../../../../../top_darjeeling/ip_autogen/alert_handler/doc/theory_of_operation.md#lfsr-timer
[synchronously]: ../../../../data/top_darjeeling.hjson

[pinmux]: ../theory_of_operation.md
[IP description]: ../../data/pinmux.hjson
[Issue #33355]: https://github.com/lowRISC/opentitan/issues/33355
