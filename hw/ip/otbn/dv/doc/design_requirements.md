# OTBN Design Requirements

> **Note:** This document currently covers only the Masking Accelerator Interface (MAI). Requirements for other OTBN features will be added over time.

This document lists the design requirements that must be verified by the [OTBN testplan](../../data/otbn_testplan.hjson).
It is the source from which the testpoints are derived.
The requirements are taken from the OTBN specification documents (see the [OTBN HWIP technical specification](../../README.md)).

Each requirement is listed under a feature area and is mapped to the testpoint(s) that verify it and the verification method.

## Conventions

- **ID**: unique identifier of the requirement, of the form `OTBN-<FEATURE>-<GROUP>-<NN>`, for example `OTBN-MAI-WIPE-01`.
- **Requirement**: the behaviour that must be verified.
- **Source**: where in the specification the requirement comes from, linked to the relevant section.
  The register descriptions in the README are tables without per-register anchors, so register sources link to the enclosing CSR or WSR section.
  The theory of operation describes the MAI operations without sub-headings, so operation sources link to the MAI section.
  `README` is the OTBN HWIP technical specification and `ToO` is the theory of operation.
  `(derived)` means the specification does not state the requirement explicitly and it is inferred from the cited text.
- **Testpoint**: name of the testpoint(s) in the testplan that verify the requirement.
  `TBD` means no mapping has been made yet.
- **Method**: how the requirement is verified, one of:
  - `SIM`: UVM simulation with the otbnsim co-simulation model.
  - `FPV`: formal property verification.
  - `BOTH`: both of the above.
  - `TBD`: not decided yet.

## Masking Accelerator Interface (MAI)

### Register Map / Interface (REG)

| ID | Requirement | Source | Testpoint | Method |
| --- | --- | --- | --- | --- |
| OTBN-MAI-REG-01 | MAI_CTRL is a RW CSR at address 0x7E0. Bit 0 = START, bits 5:1 = OPERATION, bits 31:6 = reserved (always reads 0). | [README §MAI_CTRL](../../README.md#control-and-status-registers-csrs) | `mai_fpv`, `mai_random_ops` | BOTH |
| OTBN-MAI-REG-02 | MAI_STATUS is a RO CSR at address 0xFCA. Bit 0 = BUSY, bit 1 = INPUT_READY, bits 31:2 = reserved (always reads 0). | [README §MAI_STATUS](../../README.md#control-and-status-registers-csrs) | `mai_fpv`, `mai_random_ops` | BOTH |
| OTBN-MAI-REG-03 | MAI WSRs (MAI_RES_S0, MAI_RES_S1, MAI_IN0_S0, MAI_IN0_S1, MAI_IN1_S0, MAI_IN1_S1) are 256-bit wide, interpreted as 8 first-order shared 32-bit elements. | [ToO §MAI](../../doc/theory_of_operation.md#masking-accelerator-interface) | `mai_random_ops` | SIM |
| OTBN-MAI-REG-04 | On OTBN execution start (CMD.start=1), all RW CSRs reset to 0 except MAI_CTRL.OPERATION, which defaults to secAdd (encoding 23), since 0 is not a valid operation. | [README §CSR](../../README.md#control-and-status-registers-csrs) | `mai_random_ops`, `mai_secure_wipe` | SIM |
| OTBN-MAI-REG-05 | A write to the RO CSR MAI_STATUS is ignored and does not signal an error. | [README §CSR](../../README.md#control-and-status-registers-csrs) | `mai_random_ops` | SIM |
| OTBN-MAI-REG-06 | The MAI WSRs (MAI_RES_S0, MAI_RES_S1, MAI_IN0_S0, MAI_IN0_S1, MAI_IN1_S0, MAI_IN1_S1) are cleared with randomness when OTBN starts an operation and have no deterministic reset value. | [README §WSR](../../README.md#wide-special-purpose-registers-wsrs) | `mai_random_ops` | SIM |

### Operations (OP)

| ID | Requirement | Source | Testpoint | Method |
| --- | --- | --- | --- | --- |
| OTBN-MAI-OP-01 | Valid OPERATION encodings: A2B=11, B2A=16, secAdd=23, secAddMod=12. All other values are invalid. | [README §MAI_CTRL](../../README.md#control-and-status-registers-csrs) | `mai_fpv`, `mai_errors`, `mai_random_ops` | BOTH |
| OTBN-MAI-OP-02 | secAdd: Boolean-to-Boolean addition mod 2^32. Uses IN0 and IN1 shares. Full vector takes 14 cycles; first result written after 7 cycles. | [ToO §secAdd](../../doc/theory_of_operation.md#masking-accelerator-interface) | `mai_fpv`, `mai_random_ops` | BOTH |
| OTBN-MAI-OP-03 | secAddMod: Boolean addition modulo MOD (bits 31:0 of MOD WSR). Full vector takes 22 cycles; first result written after 15 cycles. Pre-condition: inp1 + inp2 < MOD. | [ToO §secAddMod](../../doc/theory_of_operation.md#masking-accelerator-interface) | `mai_fpv`, `mai_random_ops` | BOTH |
| OTBN-MAI-OP-04 | A2B: Arithmetic-to-Boolean conversion. Uses IN0 shares only; IN1 shares are unused. Full vector takes 22 cycles; first result written after 15 cycles. | [ToO §A2B](../../doc/theory_of_operation.md#masking-accelerator-interface) | `mai_fpv`, `mai_random_ops` | BOTH |
| OTBN-MAI-OP-05 | B2A: Boolean-to-Arithmetic conversion. Uses IN0 shares only; IN1 shares are unused. Latency is nondeterministic (rejection sampling). If no samples are rejected, the full vector takes 23 cycles and the first result is written after 16 cycles. | [ToO §B2A](../../doc/theory_of_operation.md#masking-accelerator-interface) | `mai_random_ops` | SIM |
| OTBN-MAI-OP-06 | secAdd result: with `a = IN0_S0 XOR IN0_S1` and `b = IN1_S0 XOR IN1_S1` per element, the result shares satisfy `RES_S0 XOR RES_S1 = (a + b) mod 2^32`. | [ToO §secAdd](../../doc/theory_of_operation.md#masking-accelerator-interface) | `mai_random_ops` | SIM |
| OTBN-MAI-OP-07 | secAddMod inputs and result: the IN0 and IN1 Boolean sharings `(a0, a1)`, `(b0, b1)` of `inp1`/`inp2` satisfy `a + b = inp1 + inp2 + (2^32 - MOD)`, i.e. the two's-complement negation of MOD is absorbed into the XOR-sums. The result shares hold a Boolean sharing of `(inp1 + inp2) mod MOD`. | [ToO §secAddMod](../../doc/theory_of_operation.md#masking-accelerator-interface) | `mai_random_ops` | SIM |
| OTBN-MAI-OP-08 | A2B result: IN0 holds an Arithmetic sharing `(a0, a1)` of `a` where `a = a0 + a1 mod MOD`. The result shares `(b0, b1)` satisfy `b0 XOR b1 = a`. | [ToO §A2B](../../doc/theory_of_operation.md#masking-accelerator-interface) | `mai_random_ops` | SIM |
| OTBN-MAI-OP-09 | B2A result: IN0 holds a Boolean sharing `(a0, a1)` of `a` where `a = a0 XOR a1`. The result shares `(b0, b1)` form an Arithmetic sharing of `a` where `b0 + b1 mod MOD = a`. | [ToO §B2A](../../doc/theory_of_operation.md#masking-accelerator-interface) | `mai_random_ops` | SIM |

### Status Bit Behaviour (STS)

| ID | Requirement | Source | Testpoint | Method |
| --- | --- | --- | --- | --- |
| OTBN-MAI-STS-01 | BUSY is set to 1 when a MAI operation is in progress. | [README §MAI_STATUS](../../README.md#control-and-status-registers-csrs) | `mai_fpv`, `mai_random_ops` | BOTH |
| OTBN-MAI-STS-02 | BUSY is cleared to 0 when the operation completes. When BUSY=0, MAI accepts new configuration and a new execution can be started. | [README §MAI_STATUS](../../README.md#control-and-status-registers-csrs) | `mai_fpv`, `mai_random_ops` | BOTH |
| OTBN-MAI-STS-03 | INPUT_READY is set to 1 when the MAI has pushed all 8 input elements into the accelerator (the input WSRs are ready to accept new data). | [README §MAI_STATUS](../../README.md#control-and-status-registers-csrs); [ToO §usage](../../doc/theory_of_operation.md#mai-usage) | `mai_fpv`, `mai_random_ops` | BOTH |
| OTBN-MAI-STS-04 | INPUT_READY=1 does NOT indicate readiness to start the next execution; it only signals that input WSRs can be overwritten. | [ToO §usage](../../doc/theory_of_operation.md#mai-usage) | `mai_fpv`, `mai_random_ops` | BOTH |
| OTBN-MAI-STS-05 | A new START command may be issued as soon as BUSY=0, independently of whether INPUT_READY is set. | [ToO §usage](../../doc/theory_of_operation.md#mai-usage) (derived) | `mai_fpv`, `mai_random_ops` | BOTH |
| OTBN-MAI-STS-06 | MAI_CTRL.OPERATION must remain constant while BUSY=1. A different operation can be selected while BUSY=0, either before or together with the START command of the next execution. | [ToO §usage](../../doc/theory_of_operation.md#mai-usage) | `mai_fpv`, `mai_errors` | BOTH |

### Error Handling: MAI_SOFTWARE_ERROR Triggers (ERR)

| ID | Requirement | Source | Testpoint | Method |
| --- | --- | --- | --- | --- |
| OTBN-MAI-ERR-01 | A write to MAI_CTRL with an invalid OPERATION value raises MAI_SOFTWARE_ERROR, regardless of whether START is set. | [ToO §error](../../doc/theory_of_operation.md#mai-error-handling); [README §MAI_CTRL](../../README.md#control-and-status-registers-csrs) | `mai_fpv`, `mai_errors` | BOTH |
| OTBN-MAI-ERR-02 | Any write to MAI_CTRL while BUSY=1 raises MAI_SOFTWARE_ERROR. | [ToO §error](../../doc/theory_of_operation.md#mai-error-handling); [README §MAI_CTRL](../../README.md#control-and-status-registers-csrs) | `mai_fpv`, `mai_errors` | BOTH |
| OTBN-MAI-ERR-03 | A write to any input WSR (MAI_IN0_S0, MAI_IN0_S1, MAI_IN1_S0, MAI_IN1_S1) while INPUT_READY=0 raises MAI_SOFTWARE_ERROR. | [ToO §error](../../doc/theory_of_operation.md#mai-error-handling); [README §MAI_IN*](../../README.md#mai-in0-s0) | `mai_fpv`, `mai_errors` | BOTH |
| OTBN-MAI-ERR-04 | A write to MAI_CTRL with any reserved bit (31:6) set raises MAI_SOFTWARE_ERROR. | [ToO §error](../../doc/theory_of_operation.md#mai-error-handling); [README §MAI_CTRL](../../README.md#control-and-status-registers-csrs) | `mai_fpv`, `mai_errors` | BOTH |
| OTBN-MAI-ERR-05 | A write that triggers MAI_SOFTWARE_ERROR has NO effect on MAI state: it does not start an execution, change OPERATION, or update an input WSR. | [ToO §error](../../doc/theory_of_operation.md#mai-error-handling) | `mai_fpv`, `mai_errors` | BOTH |
| OTBN-MAI-ERR-06 | MAI_SOFTWARE_ERROR triggers abortion of OTBN execution with a secure wipe. | [ToO §error](../../doc/theory_of_operation.md#mai-error-handling) | `mai_errors` | SIM |

### Output WSR Behaviour (OUT)

| ID | Requirement | Source | Testpoint | Method |
| --- | --- | --- | --- | --- |
| OTBN-MAI-OUT-01 | A write to output WSRs (MAI_RES_S0, MAI_RES_S1) during an ongoing operation is explicitly NOT an error. | [ToO §error](../../doc/theory_of_operation.md#mai-error-handling) | `mai_fpv`, `mai_random_ops` | BOTH |
| OTBN-MAI-OUT-02 | Result WSRs contain valid data when BUSY=0. Results remain valid until the next operation writes its first result (latency-dependent). | [README §MAI_RES_S*](../../README.md#mai-res-s0); [ToO §usage](../../doc/theory_of_operation.md#mai-usage) (derived) | `mai_random_ops` | SIM |
| OTBN-MAI-OUT-03 | The accelerator writes results sequentially to the output WSRs, element-by-element, beginning after the per-operation first-result latency. | [ToO §usage](../../doc/theory_of_operation.md#mai-usage) (derived) | `mai_fpv`, `mai_random_ops` | BOTH |

### MOD WSR Constraint (MOD)

| ID | Requirement | Source | Testpoint | Method |
| --- | --- | --- | --- | --- |
| OTBN-MAI-MOD-01 | For secAddMod, A2B, and B2A: the MOD WSR must remain constant while the execution is ongoing; a violation is not detected in HW but produces invalid results. (secAdd does not use MOD.) | [ToO §operations](../../doc/theory_of_operation.md#masking-accelerator-interface) | TBD | TBD |

### Secure Wipe (WIPE)

| ID | Requirement | Source | Testpoint | Method |
| --- | --- | --- | --- | --- |
| OTBN-MAI-WIPE-01 | When a secure wipe starts, any ongoing MAI execution is allowed to finish (inputs still dispatched into the accelerator). | [ToO §wipe](../../doc/theory_of_operation.md#mai-secure-wipe-behaviour) | `mai_fpv`, `mai_secure_wipe` | BOTH |
| OTBN-MAI-WIPE-02 | During secure wipe, all results produced by the accelerator are discarded. | [ToO §wipe](../../doc/theory_of_operation.md#mai-secure-wipe-behaviour) | `mai_secure_wipe` | SIM |
| OTBN-MAI-WIPE-03 | B2A rejection sampling is disabled during secure wipe, making B2A latency deterministic (≤23 cycles) while wiping. | [ToO §wipe](../../doc/theory_of_operation.md#mai-secure-wipe-behaviour) | `mai_secure_wipe` | SIM |
| OTBN-MAI-WIPE-04 | Secure wipe clears MAI WSRs with randomness and resets MAI CSRs to default values after at least 32 cycles. | [ToO §wipe](../../doc/theory_of_operation.md#mai-secure-wipe-behaviour) | `mai_fpv`, `mai_secure_wipe` | BOTH |
| OTBN-MAI-WIPE-05 | The 32-cycle wipe minimum guarantees any ongoing MAI operation (max 23 cycles) finishes before the WSRs are cleared, so that it has a constant configuration and input data. | [ToO §wipe](../../doc/theory_of_operation.md#mai-secure-wipe-behaviour) | `mai_secure_wipe` | SIM |

### Overlapping / Pipelined Execution (PIPE)

| ID | Requirement | Source | Testpoint | Method |
| --- | --- | --- | --- | --- |
| OTBN-MAI-PIPE-01 | Input WSRs may be written with the next operation's data as soon as INPUT_READY=1, overlapping with the current accelerator computation. | [ToO §usage](../../doc/theory_of_operation.md#mai-usage) | `mai_fpv`, `mai_random_ops` | BOTH |
| OTBN-MAI-PIPE-02 | A new START command may be issued before the previous results are read back, because accelerator latency delays the first result write. | [ToO §usage](../../doc/theory_of_operation.md#mai-usage) | `mai_random_ops` | SIM |
| OTBN-MAI-PIPE-03 | For secAdd, secAddMod, and A2B: latency is deterministic; SW may replace polling with the exact number of intervening instructions. | [ToO §usage](../../doc/theory_of_operation.md#mai-usage) | `mai_fpv`, `mai_random_ops` | BOTH |
| OTBN-MAI-PIPE-04 | B2A latency is nondeterministic; polling is required. | [ToO §B2A](../../doc/theory_of_operation.md#masking-accelerator-interface) (derived) | `mai_random_ops` | SIM |

### URND Interaction (URND)

| ID | Requirement | Source | Testpoint | Method |
| --- | --- | --- | --- | --- |
| OTBN-MAI-URND-01 | URND_CTRL.STOP does not prevent the MAI from consuming URND bits: once stopped, the URND PRNG still updates its state when the MAI uses bits for its masking. | [README §URND_CTRL](../../README.md#control-and-status-registers-csrs) | `urnd_ctrl_random` | SIM |

## Open Items

- The value of `MAI_STATUS.INPUT_READY` when the MAI is idle and at the start of an OTBN operation is not stated explicitly in the specification.
  The usage flow implies it is 1, since input data is written before START.
  To be confirmed with the designers before a requirement is added.

- OTBN-MAI-REG-05 and OTBN-MAI-REG-06 are mapped to `mai_random_ops`, but the description of that testpoint does not mention them yet.
  The testpoint description must be aligned with these requirements.
- OTBN-MAI-MOD-01 is a software constraint that is not checked in HW.
  It is treated as a stimulus constraint in simulation and as an FPV assumption.
