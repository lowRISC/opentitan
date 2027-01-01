# I3C controller and target tests with cocotb

Use one Verilator build of `i3c_part_primary` for both roles. After reset, each
test enables at most one DUT role through TL-UL and selects an
external Python peer when needed. These tests complement the [SV/UVM environment](../README.md)
and run independently of DVSim.

## Run

Use Linux with Python 3.12, uv, curl, sha256sum, tar, GNU Make, a C++ compiler
and Verilator (tested with 5.050). Run the following from the repository root.

```sh
cd hw/ip/i3c/dv/cocotb
make setup
make check
make test
```

Setup downloads the pinned protocol model archive, checks its SHA-256 digest and
creates a private Python environment. The first setup needs access to GitHub
and PyPI. All dependencies and build products go under
`build/i3c-cocotb/` at the repository root.

`make check` runs Python unit tests for register lookup, descriptor handling and
the regression verdict. Choose a Verilator suite or run a single test by name.

| Command | Selection |
|---|---|
| `make test` | Five smoke tests |
| `make extended` | Eight additional target tests |
| `make target` | All 13 target tests |
| `make controller` | 32 controller tests |
| `make regression` | All 45 directed tests |
| `make faults` | Clean hosts and 23 deliberate fault cases |
| `make fault FAULT=<name>` | One deliberate fault run, see [Faults](#faults) |

Use `--test` with a name from any table below. The same selection works
with waveform tracing.

```sh
make test ARGS="--test smoke_sdr_write"
make test ARGS="--test rx_interrupt"
make waves ARGS="--test concurrent_rx"
make test ARGS="--test ctrl_addr_nack"
```

### Target smoke

| Test | Checks |
|---|---|
| `smoke_registers` | HCI version, control reset value, address readback and reset |
| `smoke_sdr_write` | Two private writes before software service, descriptor fields and payload order |
| `smoke_sdr_read` | Target ends each read on the final T-bit and returns the bytes queued over TL-UL |
| `smoke_wrong_address` | NACK, empty receive queues and a subsequent valid write |
| `smoke_reset_recovery` | Block reset with pending receive data, empty queues and successful reconfiguration |

### Target extended

| Test | Checks |
|---|---|
| `empty_then_ready` | An empty TX queue causes a NACK and a subsequent queued read succeeds |
| `wrong_read_preserves_data` | A read at an unconfigured address leaves VT0's queued reply intact |
| `repeated_start` | A write followed by a repeated START and read transfers both payloads |
| `tx_queue_order` | Two queued reads preserve order and do not leak padding bytes |
| `virtual_target_writes` | Shared RX descriptors identify the addressed virtual target and its payload |
| `virtual_target_reads` | Independent TX queues return data in reverse order of enqueueing |
| `rx_interrupt` | RX-ready status is visible while masked, unmasking raises the pin and service clears it |
| `concurrent_rx` | Firmware drains the first write and clears its interrupt while the second write is active |

### Controller

The DUT is the Active Controller, driven through HCI PIO by [hci.py](tests/hci.py).
The DUT target stays disabled. Most tests use the pinned Antmicro `I3CTarget`
at `0x1b`. DAT entry 1 holds `0x2b`. No model responds at that address.
Private SDR tests use SDR0 with `IBA_INCLUDE` set. The checker expects a broadcast
write header followed by a repeated START and the directed address. The local
[peer adapter](tests/peer.py) observes the full high phase after a write to
distinguish a repeated START from the first bit of another byte.

| Test | Checks |
|---|---|
| `ctrl_registers` | Version, PIO mode, command size, section offsets, buffer and DAT configuration, enable, Active Controller state, idle bus, reset |
| `ctrl_sdr_write` | Two queued writes with TID, status and length of each response in order, bus frames with parity, peer payload |
| `ctrl_sdr_read` | Peer-preloaded reads with response length, RX data, bus T-bits ending on the final byte |
| `ctrl_addr_nack` | Absent address and forced write NACK, untransferred length, empty RX, TX FIFO reset and recovery |
| `ctrl_resp_interrupt` | `RESP_READY` set while masked and not cleared by writing 1, pin on unmask, held with one response left, cleared after draining |
| `ctrl_imm_wroc` | Immediate and regular writes, with and without success responses |
| `ctrl_short_read` | Target ends after 5/8, 3/5, 4/9 or 1/12 bytes, each followed by a fresh read |
| `ctrl_word_boundaries` | Queued write/read pairs of three, four and five bytes and response ordering |
| `ctrl_repeated_start` | A write followed by a read without an intervening STOP |
| `ctrl_write_nack_retry` | Forced address NACK followed by software retry of the same write |
| `ctrl_wroc_error` | A failed write with WROC clear still responds, a successful one is silent and the next read responds |
| `ctrl_response_pressure` | 19 immediate writes, 16 response slots held full, slow drain, ID wrap, exact order and payloads |
| `ctrl_active_reset` | Reset both domains during a write with a pending IRQ and queued work, check the partial frame, reset state and fresh SDR traffic |
| `ctrl_queue_error` | Empty response read, sticky HCIQ_ERR, write-one-to-clear and valid traffic after recovery |
| `ctrl_read_nack_recovery` | Refused read, zero RX entries, fresh data on a subsequent read. Zero received length is checked. |
| `ctrl_halt_read` | Refused private read, transfer error interrupt, queued write held through W1C and released by RESUME |
| `ctrl_halt_write` | Refused WROC-clear write, both signal masks, TX flush and explicit resume of an immediate write |
| `ctrl_halt_reset` | Block reset during suspension with two pending commands, empty queues and a fresh write and read |
| `ctrl_halt_invalid` | Defer rejection of an invalid immediate read until software resumes after a write NACK |
| `ctrl_halt_masked` | Error status disabled, halt with a zero-length regular command queued, then block reset |
| `ctrl_read_nack_length` | Refused 1, 4 and 9 byte reads each report zero received bytes between successful reads. See HCI 1.2 Table 146 and TCRI 1.0 Table 11. |
| `ctrl_halt_retry` | A programmed hardware retry of an immediate write, two NACKs, one final halt and recovery |
| `ctrl_ibi_payload` | Accepted IBI, Mandatory Data Byte, status descriptor and interrupt threshold |
| `ctrl_ibi_no_payload` | Accepted IBI with no payload, STOP after ACK and a zero-length descriptor |
| `ctrl_ibi_full` | NACK a ninth empty IBI with eight status slots full, drain and retry |
| `ctrl_getpid` | Direct GETPID framing, six PID bytes in bus order and subsequent private write and read |
| `ctrl_setdasa` | Single-device address assignment, old address refusal and data readback at the new address |
| `ctrl_ccc_refusal` | GETPID address retries, SETDASA static refusal, error halt and recovery |
| `ctrl_getpid_retry_zero` | GETPID success after one refusal at DAT retry count zero |
| `ctrl_getpid_retry_two` | GETPID stops retrying after success at DAT retry count two |
| `ctrl_setdasa_invalid` | Reject malformed WROC, TOC and DWORD1 without bus traffic |
| `ctrl_hdr_write` | Default HDR-DDR write, preamble ownership, words, parity, CRC setup, Exit and return to SDR |

### What the checks establish

[monitor.py](tests/monitor.py) decodes the bus from line levels. For each bit it
records whether the DUT or the peer pulled SDA, and it checks START, Sr and STOP
framing, the ACK bit, write parity, read T-bits and drive direction. The pinned
target model does not verify parity, so the monitor provides that check. Each test
ends with no undecoded traffic, no pending responses or data and an idle peer.

Each example below addresses part of the corresponding testpoint.
These are directed tests with a fixed seed. No testpoint is closed here.

| Testplan item | Directed example | Remaining scope includes |
|---|---|---|
| `ctrl_smoke` | `ctrl_basic` group, preconfigured DAT | ENTDAA, randomized transfers |
| `ctrl_sdr_xfer` | Private SDR reads and writes | Other lengths and termination positions |
| `ctrl_pio_queues`, `ctrl_responses` | Response pressure, ordering and one empty read | Other queue limits and error combinations |
| `reset_config` | Block reset during a write | Other reset points and configurations |

### Faults

The automated campaigns first run the selected hosts without faults.
A failed host, wrong assertion, simulator error or undetected fault fails
the campaign. Each run writes a separate directory under
`build/i3c-cocotb/faults/` with a summary and per-case logs, manifests
and JUnit files.
These are tests of the verification environment. They inject no RTL faults.

`make fault FAULT=<name>` runs the selected test with a deliberate fault. The run
succeeds only when the intended check fails. Checker and peer faults require one
failing test with the matching assertion in `simulation.log` and no simulation
timeout. The inner test retains its failing verdict in `run.json` and JUnit. A skip fault must leave one
skipped case and a missing fault one missing case. See [faults.py](tests/faults.py).

| Kind | Faults |
|---|---|
| Checker mutation | `chk_payload`, `chk_parity`, `chk_tbit`, `chk_tid`, `chk_frame_count`, `x_wroc`, `x_pad`, `x_rs_stop`, `rec_nack_len`, `rec_nack_rx`, `rec_wroc_follow`, `x_resp_order`, `x_reset_queue`, `x_hciq_set`, `x_halt_nack`, `x_halt_reset_resume` |
| Protocol, through the peer | `peer_nack`, `peer_corrupt`, `peer_short`, `x_short_full`, `x_peer_ack` |
| Runner | `skip`, `missing` |

The queue and interrupt scenarios draw on the Caliptra
[target tests](https://github.com/chipsalliance/i3c-core/blob/92687619c517218daeb9b2a297b17201875c6ac7/verification/cocotb/top/lib_i3c_top/test_i3c_target.py)
and [interrupt tests](https://github.com/chipsalliance/i3c-core/blob/92687619c517218daeb9b2a297b17201875c6ac7/verification/cocotb/top/lib_i3c_top/test_interrupts.py).
The firmware uses OpenTitan's [TTI](../../doc/tti.md) register and descriptor
formats. Both target suites share [payload and descriptor checks](tests/checks.py).

## Debugging

Inspect `simulation.log` for the first failing assertion and `results.xml` for
JUnit results. Trace runs produce `dump.vcd`. Look at `bus_scl`, `bus_sda`,
`intr_hci`, `intr_targ` and the TL-UL request and response signals in the wrapper.
For a build failure, inspect `fusesoc.log` and `compile.log`.

The runner requires exactly one pass per selected test. It rejects skipped,
duplicate, missing or unexpected tests. Each test has a bounded
simulation timeout. The TL-UL driver also bounds each handshake.
`run.json` records the checkout revision and dirty state when available, the
installed tools and packages, the seed and the test selection.
`compile-fingerprint.json` records the resolved file hashes and build options.
Single runs reuse their output filenames. Copy the files before another run.
The pinned cocotb 1.9.2 runner API is experimental. Recheck discovery,
verdicts and peer adapters before upgrading. Inspect compiler diagnostics
in `compile.log` because Verilator warnings are nonfatal.

## Design and limits

FuseSoC resolves `lowrisc:ip:i3c` from this checkout using the Earl Grey and
generic primitive mappings. The wrapper generates TL-UL command integrity and
checks response integrity. The Python host issues one full-word request at a
time. Register and window offsets come from [i3c.hjson](../../data/i3c.hjson)
through reggen. The firmware helper in [tti.py](tests/tti.py) reads one
transfer at a time and returns the descriptors and bytes to the test.

The external controller is [Antmicro cocotbext-i3c](https://github.com/antmicro/cocotbext-i3c/tree/fcb59cf73580ee170b19e0bc34dff16883567a89),
at the revision selected by [CHIPS Alliance i3c-core](https://github.com/chipsalliance/i3c-core/tree/92687619c517218daeb9b2a297b17201875c6ac7/verification/cocotb).
[controller.py](tests/controller.py) adapts the Apache-2.0 address ACK method.
It preserves the configured 6 ns SDA hold time after SCL falls while keeping
the total low period unchanged. It also checks that the enabled target ACKs
the `0x7e/W` broadcast header, even when the following private address is
unconfigured.

The target-mode read check allows one byte beyond the queued length. This lets the target
signal the end of the transfer before the controller reaches its limit.
An early or late end fails the length check.

In target tests, software configures virtual target 0 (VT0) at dynamic address `0x1b`. The two
virtual target tests also enable VT1 at `0x2b`. The IP clock is 50 MHz, the
always-on clock is 5 MHz and the controller drives 12.5 MHz SDR.
Transfers fit in the configured buffers. The current RTL produces a combined
Start/Complete descriptor. Unit tests also exercise split descriptors.
The target reset case uses block reset with the bus idle. The controller reset case interrupts an active write.

Put shared helpers in ordinary Python modules. The structural unit test
rejects imports from runnable test files so individual suites can be
collected independently.

The wrapper models digital bus levels only. Its pull-up can make released
SDA indistinguishable from an active high on the resolved bus. During
the final low read T-bit, the target and controller can overlap at handoff.
The sampled levels cannot establish the precise ownership transition.
No analog or SDR timing conformance is inferred. Verilator is two-state and the
OpenTitan assertion macros select dummy implementations under `VERILATOR`.
The tests sample the alert output at completion. The suite does not cover pad
timing, electrical contention, combo commands, ENTDAA arbitration, HDR reads,
the secondary reset detector or full I3C compliance. The directed controller
suite uses preconfigured addresses.
