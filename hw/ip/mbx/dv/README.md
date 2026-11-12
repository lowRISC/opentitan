# MBX DV document

This document is the block-level verification strategy for the mailbox.
It describes the testbench architecture, the origin of each component, the stimulus, the coverage model and the checking, and how to run the tests.
The [testplan][testplan section] holds the testpoints and the [vPlan][vplan section] holds the features to verify with their coverage, so neither is restated here.

## Goals

- Verify the mailbox through dynamic simulation with a UVM testbench built on the [CIP library][cip_lib].
- Run the tests of the [testplan][testplan section] towards closing the [vPlan][vplan section] items and code coverage.

No formal testbench is planned.

## Current status

This document is the specification of the complete DV environment, not a record of its current state.
Parts of it are not in the tree yet.
The stage reached is recorded in the [checklist], against the [development stages][stages].

## Design features

The [specification], its [register description][registers] and the [programmer's guide][programmers guide] describe the design, and this document does not restate them.

## Out of scope

- The integration of the mailbox in a top: the address map, the SoC-side interconnect, the SRAM, and the routing of the interrupts, alerts and DOE outputs.
  The top-level testplans cover them.
- The sub-modules on their own, which are verified through the mailbox ports.
- RACL.
  `EnableRacl` defaults to 0 and the testbench keeps that default, so the RACL policy checks on both device ports are not verified.
  A top that enables RACL needs a second build of this testbench with `EnableRacl = 1` that runs the common `racl_rw` testpoint.

## Testbench architecture

The environment is built on the [CIP testbench architecture][cip_lib].

### Block diagram

![Mailbox block-level testbench][tb diagram]

### Verification components

The components come from three sources:

- **Reuse**: taken as it is from the common DV library.
- **Build**: written for this environment.
- **Generated**: produced at build time from a description in this tree.

| Component | Origin | Location |
| :---- | :---- | :---- |
| `mbx_base_test` | Build | `tests/` |
| `mbx_env`, `mbx_env_cfg`, `mbx_virtual_sequencer` | Build | `env/` |
| `mbx_scoreboard` | Build | `env/` |
| `mbx_env_cov`, the functional coverage model | Build | `env/` |
| Virtual sequences and `mbx_tl_device_seq` | Build | `env/seq_lib/` |
| `doe_intr_agent` | Build | `doe_intr_agent/` |
| `mbx_assert`, bound by `mbx_bind` | Build | `sva/` |
| CIP base classes and the common CSR, TL-UL, alert, interrupt and countermeasure sequences | Reuse | [`cip_lib`][cip_lib] |
| `tl_agent`, one per port | Reuse | [`tl_agent`][tl_agent] |
| `alert_agent`, one per alert | Reuse | [`alert_agent`][alert_agent] |
| `mem_model` | Reuse | `hw/dv/sv/mem_model` |
| `clk_rst_if` and `pins_if` | Reuse | [`common_ifs`][common_ifs] |
| `tlul_assert` | Reuse | [`hw/ip/tlul`][tlul_assert] |
| Register models `mbx_core_ral_pkg` and `mbx_soc_ral_pkg` | Generated | [`ralgen`][ralgen] from [`mbx.hjson`][mbx.hjson] |
| CSR assertions for both register interfaces | Generated | `csr_assert_gen` from [`mbx.hjson`][mbx.hjson] |

### Top level testbench

`tb.sv` instantiates:

- `clk_rst_if`, the single clock and reset.
- The DUT `mbx` as `dut`, with the default parameters and the default RACL policies.
- `tl_core_if` and `tl_soc_if` for the host agents on `core_tl_d` and `soc_tl_d`, and `tl_sram_if` for the device agent on `sram_tl_h`.
- `intr_core_if`, a `pins_if` on the three core interrupts, published as `intr_vif`.
- `doe_intr_if` on `doe_intr_o` and `doe_intr_en_o`, and `intr_soc_if`, a `pins_if` that carries `doe_intr_o`.
- One alert interface per alert.

`sim_tops` adds `mbx_bind` and `sec_cm_prim_onehot_check_bind`.

### Environment configuration

`mbx_env_cfg` extends `cip_base_env_cfg`.
It holds:

- The two register models, one per register interface.
- `m_tl_agent_sram_cfg`, which makes the SRAM agent a device, and `m_doe_intr_agent_cfg`.
- `intr_soc_vif` and the DOE interrupt interface.
- `zero_delays`, which `+zero_delays=1` forces on, and the CIP knobs `en_scb` and `en_cov`.

### Agents and models

The core and SoC `tl_agent`s are active hosts.
The SRAM `tl_agent` is an active device.
`mbx_base_vseq` starts `mbx_tl_device_seq` on it, which answers the DUT's SRAM requests from a `mem_model` with random response delays.
On demand it returns error responses or responses with corrupted integrity.
The sequences play the RoT firmware by reading requests from that `mem_model` and writing responses into it.

`doe_intr_agent` is a passive agent that reports each change of `doe_intr_en_o` and `doe_intr_o` to the scoreboard.

### UVM RAL model

`ralgen` generates `mbx_core_ral_pkg` and `mbx_soc_ral_pkg` from [`mbx.hjson`][mbx.hjson] at build time.
They may also be created by hand with [`regtool`][regtool]:

```console
$REPO_TOP/util/regtool.py $REPO_TOP/hw/ip/mbx/data/mbx.hjson -s --outdir <path_to_directory>
```

The fields that alias another register, `ADDRESS_RANGE_VALID` and `SOC_STATUS.READY` carry exclusion tags in the description, and the CSR tests leave them out.
`ADDRESS_RANGE_REGWEN` and `SOC_CONTROL.GO` are only checked for their reset value, since writing them has side effects.

## Stimulus strategy

### Test sequences

The sequences live in `env/seq_lib`.
`mbx_base_test` runs the virtual sequence that `+UVM_TEST_SEQ` names.

`mbx_base_vseq` runs a number of transactions.
Each one randomizes the Inbox and Outbox ranges, sends a request through `WDATA` and sets `GO`, then waits for `mbx_ready` on the interrupt pin or in `INTR_STATE`.
It then compares the request in the `mem_model` with what it sent, writes a response there, sets `OUTBOUND_OBJECT_SIZE` and reads the response back through `RDATA`.

- `mbx_smoke_vseq` runs these transactions undisturbed.
- `mbx_stress_vseq` adds random SoC aborts, firmware errors and firmware resets at any point of a transaction, and random access and response delays.
  `mbx_stress_zero_delays` runs it with all delays at zero.
- `mbx_stress_all` runs the other sequences back to back, and `mbx_stress_all_with_rand_reset` adds random resets.
- Directed sequences cover the corner cases of the protocol: requests larger than the Inbox, requests before the ranges are valid, `GO` with no data, `WDATA` writes while busy and `WDATA` reads, `RDATA` accesses while `READY` is clear, and narrow writes to both windows.
- `mbx_range_lock_vseq` checks that `ADDRESS_RANGE_REGWEN` locks the address range registers.
- `mbx_doe_intr_vseq` and `mbx_doe_intr_msg_vseq` exercise the DOE interrupt and the DOE interrupt message registers.
  A core interrupt sequence exercises `mbx_ready`, `mbx_abort` and `mbx_error` with random interrupt enables.
- SRAM sequences return error responses and responses with corrupted integrity, and expect `recov_fault` and `fatal_fault`.

The CSR, TL-UL error, integrity, alert test, interrupt test and countermeasure tests come from the common CIP tests.

### Test list strategy

The [testplan] is the authority for the list of tests and their description.

Randomized:

- The Inbox and Outbox ranges, the request and response sizes and their data.
- Whether a transaction waits on the interrupt pins or polls `INTR_STATE`.
- The access and response delays on the three ports.
- When aborts, firmware errors and firmware resets hit a transaction.
- The DOE interrupt and asynchronous message enables, and when the firmware raises an asynchronous message.

Directed:

- The CSR tests, apart from their register order and values.
- The corner-case sequences, the range lock and the countermeasure tests.

Stage split:

- V1 covers the nominal path and the registers: `mbx_smoke` and the CSR tests, with the scoreboard and the assertions on.
- V2 covers every other functional testpoint, including `mbx_stress_all`.
- V2S covers the countermeasures: TL-UL and SRAM integrity errors and the address range lock.
- V3 adds `mbx_stress_all_with_rand_reset`, and closes coverage with every seed passing.

## Coverage

The [vPlan][vplan section] is the authority for the coverage expected.
Each vPlan feature links to its evidence: a covergroup, a code coverage metric, an assertion, or a test result.

### Functional coverage

`mbx_env_cov` holds the mailbox covergroups, and the scoreboard samples them once it has checked an access.
The vPlan maps each covergroup to the features it covers.

### Code coverage

DVSim collects code coverage with `--cov`, and the `nightly` regression enables it.
Exclusions sit in `cov/`, listed in `mbx_sim_cfg.hjson`, and each one carries a written justification and is reviewed.

## Self-checking strategy

Five mechanisms check the design:

1. The scoreboard checks the SRAM traffic, every register read on both register interfaces, the interrupts and the DOE outputs.
2. The sequences compare each request in the `mem_model` and each response read back with what they sent.
3. The register models check register values in the CSR tests.
4. Assertions check the TL-UL protocol on the three ports, the registers and known values on every output.
5. End-of-test checks catch transfers left unfinished.

### Scoreboard

`mbx_scoreboard` extends `cip_base_scoreboard` and models the Inbox and Outbox transfers from the traffic on the three TL-UL interfaces.
It checks each SRAM write against the DWORD the requester wrote to `WDATA` and the expected Inbox address, and each SRAM read against the expected Outbox address and range.
It checks `RDATA` read data against the Outbox DWORDs the DUT read from the SRAM.
It predicts every core and SoC register read, including `STATUS`, `SOC_STATUS` and the pointers, from the transfers, aborts, errors and firmware resets it has seen.
It predicts the three core interrupts in `INTR_STATE` and on their pins, `DOE_INTR_STATUS` and the `doe_intr_o` and `doe_intr_en_o` outputs, and the `recov_fault` alert on SRAM error responses.

### Assertions

- `mbx_bind` binds `mbx_assert` into each instance of `mbx`.
  It holds a [`tlul_assert`][tlul protocol checker] on each of the three ports and checks the static DOE support outputs.
- The generated CSR assertions check both register interfaces.
- The RTL carries known-value assertions on every output after reset.

`sec_cm_prim_onehot_check_bind` provides the fault injection proxies that `mbx_sec_cm` uses.

### End-of-test checks

At the end of the test the scoreboard reports any DWORD still waiting to reach the SRAM, any Outbox DWORD the requester never read, and any core interrupt it expected but did not see.

## Tools

Versions are pinned in [`tool_data.json`][tool_data.json] at the repository root.

| Tool | Role |
| :---- | :---- |
| Xcelium | Primary simulator |
| VCS | Second simulator |
| DVSim | Build, run, regressions and coverage reports |
| DVPlan | vPlan authoring and back-annotation of results |

## Building and running tests

Simulations are built and run with [DVSim] from `mbx_sim_cfg.hjson`.
The simulators are in the nix shell, which `nix develop` opens from the repository root.

Run the smoke test on Xcelium, then on VCS:

```console
dvsim hw/ip/mbx/dv/mbx_sim_cfg.hjson -i mbx_smoke
dvsim hw/ip/mbx/dv/mbx_sim_cfg.hjson -i mbx_smoke -t vcs
```

Run all the tests, or all of them with coverage:

```console
dvsim hw/ip/mbx/dv/mbx_sim_cfg.hjson -i all
dvsim hw/ip/mbx/dv/mbx_sim_cfg.hjson -i nightly
```

### Regressions

- `smoke`: `mbx_smoke`, `mbx_csr_hw_reset` and `mbx_csr_rw`.
- `stress`: `mbx_stress` and `mbx_stress_zero_delays`.
- `all`: every test, each on the `reseed` count `mbx_sim_cfg.hjson` gives it.
- `all_once`: every test once.
- `nightly`: the runs of `all`, with coverage.

## File tree

```
hw/ip/mbx/
  data/                Register description, testplans and vPlan.
  dv/
    mbx_sim_cfg.hjson  DVSim simulation configuration.
    mbx_sim.core       FuseSoC core for the sim target.
    tb.sv              Testbench top: DUT, clock and reset, interfaces.
    doc/               Block diagram.
    cov/               Code coverage exclusions, each with its justification.
    doe_intr_agent/    Passive agent on the DOE interrupt outputs.
    sva/               Bound assertions.
    tests/             Base test.
    env/               Environment, configuration, scoreboard and coverage.
      seq_lib/         Virtual sequences and the SRAM device sequence.
```

## Testplan

The [testplan] holds the simulation testpoints and the stage of each, and the [countermeasure testplan][sec_cm testplan] those of the countermeasures.
A testpoint lists its tests once they exist in `mbx_sim_cfg.hjson`.

## Verification plan

The [vPlan] holds the features to verify, grouped by where each is measured, with the requirement each one traces to.
Each feature links to its evidence: functional coverage, code coverage, assertions or test results.
It also gives the stage of each feature.

[testplan section]: #testplan
[vplan section]: #verification-plan
[checklist]: ../doc/checklist.md
[stages]: ../../../../doc/project_governance/development_stages.md
[specification]: ../README.md
[registers]: ../doc/registers.md
[programmers guide]: ../doc/programmers_guide.md
[cip_lib]: ../../../dv/sv/cip_lib/README.md
[tl_agent]: ../../../dv/sv/tl_agent/README.md
[alert_agent]: ../../../dv/sv/alert_agent/README.md
[common_ifs]: ../../../dv/sv/common_ifs/README.md
[tlul_assert]: ../../tlul/rtl/tlul_assert.sv
[tlul protocol checker]: ../../tlul/doc/TlulProtocolChecker.md
[ralgen]: ../../../dv/tools/ralgen/README.md
[regtool]: ../../../../util/reggen/doc/setup_and_use.md
[mbx.hjson]: ../data/mbx.hjson
[tb diagram]: doc/tb.svg
[tool_data.json]: ../../../../tool_data.json
[dvsim]: https://github.com/lowRISC/dvsim
[testplan]: ../data/mbx_testplan.hjson
[sec_cm testplan]: ../data/mbx_sec_cm_testplan.hjson
[vplan]: ../data/mbx_vplan.hjson
