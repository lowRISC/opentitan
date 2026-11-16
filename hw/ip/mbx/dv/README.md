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
The text and the class names call the register interfaces by their names in [`mbx.hjson`][mbx.hjson]: `core` for the interface of the RoT firmware, `soc` for the interface of the SoC.

### Block diagram

![Mailbox block-level testbench][tb diagram]

### Verification components

The components come from three sources:

- **Reuse**: taken as it is from the common DV library.
- **Build**: written for this environment.
- **Generated**: produced at build time from a description in this tree.

The last column says which components a passive environment keeps, as when it runs inside a top-level testbench.

| Component | Origin | Location | Kept in passive mode |
| :---- | :---- | :---- | :---- |
| `mbx_base_test`, the tests derived from it and their knob classes | Build | `tests/` | No |
| `mbx_seq_cfg`, the stimulus knobs, randomized once per run | Build | `seq_lib/` | No |
| `mbx_seq_item`, the address ranges and message sizes of one transaction | Build | `seq_lib/` | No |
| `mbx_env`, `mbx_env_cfg`, `mbx_virtual_sequencer` | Build | `env/` | Yes |
| `mbx_if`, the hierarchical interface of one mailbox | Build | `env/` | Yes |
| `mbx_bound_if`, bound into each `mbx`, with a passive `mbx_if` on its ports | Build | `env/` | Yes |
| `mbx_predictor` | Build | `env/` | Yes |
| `mbx_scoreboard` | Build | `env/` | Yes |
| `mbx_env_cov`, the functional coverage model | Build | `env/` | Yes |
| Steps of the SoC and core interfaces, `mbx_requester_seq` and `mbx_responder_seq` | Build | `seq_lib/` | No |
| Virtual sequences, test sequences and `mbx_tl_device_seq` | Build | `seq_lib/` | No |
| `doe_intr_agent` | Build | `doe_intr_agent/` | Yes |
| `mbx_assert`, bound by `mbx_bind` | Build | `sva/` | Yes |
| CIP base classes and the common CSR, TL-UL, alert, interrupt and countermeasure sequences | Reuse | [`cip_lib`][cip_lib] | Base classes only |
| `tl_agent`, one per port | Reuse | [`tl_agent`][tl_agent] | Monitor only |
| `alert_agent`, one per alert | Reuse | [`alert_agent`][alert_agent] | Monitor only |
| `mem_model` | Reuse | `hw/dv/sv/mem_model` | No |
| `clk_rst_if` and `pins_if` | Reuse | [`common_ifs`][common_ifs] | Yes |
| `tlul_assert` | Reuse | [`hw/ip/tlul`][tlul_assert] | Yes |
| Register models `mbx_core_ral_pkg` and `mbx_soc_ral_pkg` | Generated | [`ralgen`][ralgen] from [`mbx.hjson`][mbx.hjson] | Yes |
| CSR assertions for both register interfaces | Generated | `csr_assert_gen` from [`mbx.hjson`][mbx.hjson] | Yes |

### Top level testbench

`tb.sv` instantiates:

- `clk_rst_if`, the single clock and reset.
- The DUT `mbx` as `dut`, with the default parameters and the default RACL policies.
- `tl_core_if` and `tl_soc_if` for the host agents on `core_tl_d` and `soc_tl_d`, and `tl_sram_if` for the device agent on `sram_tl_h`.
- `intr_core_if`, a `pins_if` on the core interrupts, published as `intr_vif`.
- `doe_intr_if` on `doe_intr_o` and `doe_intr_en_o`, and `intr_soc_if`, a `pins_if` that carries `doe_intr_o`.
- One alert interface per alert.
- `mbx_if`, which gathers all the interfaces above apart from `clk_rst_if`, for the active environment.

`mbx_sim_cfg.hjson` also compiles the bind modules listed in `sim_tops`: `mbx_bind` and `sec_cm_prim_onehot_check_bind`.
`mbx_bind` adds the assertion module `mbx_assert` and the interface `mbx_bound_if` to every instance of `mbx`.
`mbx_bound_if` holds a second `mbx_if`, connected to the ports of that mailbox.
Nothing drives this second `mbx_if`, so an environment connected to it only observes the mailbox.
The shadow environment described in [Reuse at top level][reuse section] runs on it.
A top-level testbench gets the same interface in each of its mailboxes from the same bind, which keeps the environment reusable at top and system level.

### Environment configuration

`mbx_env_cfg` extends `cip_base_env_cfg`.
It holds:

- The two register models, one per register interface.
- `m_tl_agent_sram_cfg`, which makes the SRAM agent a device, and `m_doe_intr_agent_cfg`.
- `intr_soc_vif` and the DOE interrupt interface.
- `is_active`, which sets whether the environment is active or passive.
- `zero_delays`, which `+zero_delays=1` forces on, and the CIP knobs `en_scb` and `en_cov`.
- `en_scb_eot_chk`, which enables the end-of-test checks of the scoreboard, independently of `en_scb`.

The knobs of the stimulus are not part of the environment configuration.
They sit in `mbx_seq_cfg`, which the test creates and hands to the virtual sequence.

### Agents and models

The core and SoC `tl_agent`s are active hosts.
The SRAM `tl_agent` is an active device.
`mbx_base_vseq` starts `mbx_tl_device_seq` on it, which answers the DUT's SRAM requests from a `mem_model` with random response delays.
On demand it returns error responses or responses with corrupted integrity.
The core steps write each response into that `mem_model`.
They do it in one virtual task, so that a top-level testbench, where the mailbox uses the real SRAM, can override it.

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

All the sequences live in `seq_lib/`, next to `env/` and `tests/`, in the package `mbx_seq_pkg`.
That package depends on the environment and not the other way round, so a top-level testbench that only reuses the passive environment compiles no sequence.
The sequences come in layers, from the lowest:

- **Steps**: one sequence per step on a register interface, named after that interface as in `mbx.hjson`.
  `mbx_soc_*_seq` are the steps of the basic read and write sequence of the theory of operation: wait until `SOC_STATUS.BUSY` is clear, write the request to `WDATA`, set `GO`, wait for `READY`, read the response from `RDATA`, abort.
  `mbx_core_*_seq` are the steps of the programmer's guide, which the firmware makes through the core interface: program the address ranges, wait for an interrupt on the pins or in `INTR_STATE`, answer a request, acknowledge an abort, raise an error, reset the mailbox, write an asynchronous message.
- **Transactions**: `mbx_requester_seq` calls the SoC steps in order to run one transaction, and `mbx_responder_seq` calls the core steps to serve it.
- **Scenarios**: `mbx_main_vseq` runs a requester and a responder at the same time for each transaction, so that they meet only through the mailbox.
  Alongside them it changes the DOE interrupt from both sides and tries to write locked address ranges, and at the start of an iteration it checks the range lock with the mailbox idle.
- **Test sequences**: a directed scenario that one test runs, such as the DOE interrupt message registers or the SRAM integrity errors, is a sequence too, so that `mbx_stress_all` can run it and a reset can stop it.

The steps and the transactions only access the mailbox through a register model.
A top-level testbench can therefore run them through its own buses: the SoC steps through the top's SoC bus, the core steps with a stub CPU.
Each step is a separate sequence, so that the caller can stop a step between two accesses and land an abort or a firmware reset there.
A top-level sequence can also use the steps on their own, for example to write a request and abort it.
No sequence in `seq_lib/` checks the mailbox behaviour: the scoreboard does.

`mbx_seq_cfg` holds the knobs of a run: the number of iterations and transactions, the request and response sizes, the weights of SoC aborts, firmware errors and firmware resets, how often the firmware waits on the pins, the requests larger than the Inbox, the range locks, the DOE interrupt changes, the TL-UL delays, and the illegal configurations and accesses.
`mbx_base_test` creates it through the factory, randomizes it once and hands it to the sequence that the test runs.
`mbx_seq_item` holds one transaction and keeps only the constraints that make it legal, and `mbx_main_vseq` randomizes it from the knobs.

`tests/` only holds test classes and their knob classes.
A test names the sequence it runs and sets the knobs.
`mbx_main` uses `mbx_seq_cfg` as it is.
Each other functional test of the [testplan] runs `mbx_main_vseq` with a class that overrides `mbx_seq_cfg`.
That class narrows some knobs to reach a corner more often, and can widen a knob beyond the range of `mbx_main`, such as the number of iterations.

`mbx_stress_all` runs the functional sequences back to back, handing each one the knobs and sequencers it was given, and `mbx_stress_all_with_rand_reset` adds random resets.
Every sequence stops cleanly at a reset and its caller starts it again, so the resets can land anywhere.

The CSR, TL-UL error, integrity, alert test, interrupt test and countermeasure tests come from the common CIP tests.

### Test list strategy

The [testplan] is the authority for the list of tests and their description.

Randomized:

- The knobs of a run, then each transaction from them.
- The Inbox and Outbox ranges, the request and response sizes and their data.
- Whether a transaction waits on the interrupt pins or polls `INTR_STATE`.
- The access and response delays on the three ports.
- When aborts, firmware errors and firmware resets hit a transaction.
- When the SoC changes the DOE interrupt enables or clears `DOE_INTR_STATUS`, and when the firmware writes an asynchronous message.
- The illegal configurations and accesses, and when they happen.

Directed:

- The CSR tests, apart from their register order and values.
- The DOE interrupt message test and the countermeasure tests.

Stage split:

- V1 covers the nominal path and the registers: `mbx_smoke` and the CSR tests, with the scoreboard and the assertions on.
- V2 covers every other functional testpoint, including `mbx_main` and `mbx_stress_all`.
- V2S covers the countermeasures: TL-UL and SRAM integrity errors and the address range lock.
- V3 adds `mbx_stress_all_with_rand_reset`, and closes coverage with every seed passing.

## Coverage

The [vPlan][vplan section] is the authority for the coverage expected.
Each vPlan feature links to its evidence: a covergroup, a code coverage metric, an assertion, or a test result.

### Functional coverage

`mbx_env_cov` holds the mailbox covergroups.
It samples them from what the predictor publishes: each register access on both register interfaces and each mailbox event, with the state of the transfer it lands in.
Neither the sequences nor the scoreboard sample coverage, so the coverage measures what the mailbox saw, and it works the same in passive mode.
The covergroups sample whether or not the checks pass: a run that fails does not count.
When `en_scb` is clear, nothing checks what the covergroups would count, so they do not sample.
The vPlan maps each covergroup to the features it covers.

### Code coverage

DVSim collects code coverage with `--cov`, and the `nightly` regression enables it.
Exclusions sit in `cov/`, listed in `mbx_sim_cfg.hjson`, and each one carries a written justification and is reviewed.

## Self-checking strategy

Four mechanisms check the design:

1. The scoreboard compares the SRAM traffic, every register read on both register interfaces, the interrupts and the DOE outputs with what the predictor expects.
2. The register models check register values in the CSR tests.
3. Assertions check the TL-UL protocol on the three ports, the registers and known values on every output.
4. End-of-test checks catch transfers left unfinished.

### Predictor

`mbx_predictor` is the reference model of the mailbox, kept apart from the comparisons.
It receives the traffic of the TL-UL ports through analysis implementation ports (`uvm_analysis_imp`) connected to the monitors, never from a sequence or a driver.
From the transfers, aborts, errors and firmware resets it has seen, it predicts:

- Each SRAM write, with its address and the DWORD the requester wrote to `WDATA`, and each SRAM read, with its address in the Outbox range.
- The `RDATA` read data, from the Outbox DWORDs the DUT read from the SRAM.
- Every field of the core and SoC registers, including `STATUS`, `SOC_STATUS` and the pointers, in the register models.
- The core interrupts in `INTR_STATE` and on their pins, `DOE_INTR_STATUS`, the `doe_intr_o` and `doe_intr_en_o` outputs, and the `recov_fault` alert on SRAM error responses.

The predictor builds every expected value from the events it has seen.
It never copies the data that the DUT returns on a read into its model, since the check of that read would then compare the DUT with itself.
When a register read and an event that changes the register fall on the same clock edge, the read returns the value from before the event, and the predictor expects the same.

The [specification] does not say what some events do to some fields, for example what a SoC abort does to `READY`.
For these fields only, the predictor takes the behaviour of the RTL as the reference.
TODO: confirm each of them, then align the specification or the RTL.
The one exception is a clear and a set of `DOE_INTR_STATUS` on the same clock edge: the scoreboard reports it as an error rather than follow the RTL, so that the case stays visible until it is settled.

### Scoreboard

`mbx_scoreboard` extends `cip_base_scoreboard` and holds the predictor.
It compares each SRAM access, each register read, the core interrupt pins and the DOE outputs with the prediction, and reports the alerts the predictor does not expect.
`en_scb` turns the comparisons off, while the predictor keeps running, so that sequences that read the register models still work.

### Assertions

- `mbx_bind` binds `mbx_assert` into each instance of `mbx`.
  It holds a [`tlul_assert`][tlul protocol checker] on each of the three ports and checks the static DOE support outputs.
- The generated CSR assertions check both register interfaces.
- The RTL carries known-value assertions on every output after reset.

`sec_cm_prim_onehot_check_bind` provides the fault injection proxies that `mbx_sec_cm` uses.

### End-of-test checks

At the end of the test the scoreboard reports any DWORD still waiting to reach the SRAM, any Outbox DWORD the requester never read, and any core interrupt it expected but did not see.
`en_scb_eot_chk` turns these checks off, and the scoreboard then reports what it found as a warning that names the knob.
A top-level test turns them off, since it may end in the middle of a transfer.

## Reuse at top level

The environment is built to run passive inside a top-level testbench:

- One passive `mbx_env` per mailbox brings the predictor, the scoreboard, the coverage and the assertions into the top.
  The top-level testbench adds `mbx_bind` to its `sim_tops` and hands each environment, by hierarchical path, the `mbx_if` inside the `mbx_bound_if` of its mailbox.
  In passive mode no component raises an objection, and the scoreboard reports as an error any illegal access that it reports as a warning in active mode, where the stimulus makes it on purpose.
- The SoC steps and `mbx_requester_seq` run at top level through a SoC register model mapped on the top's SoC bus, with a knob class derived from `mbx_seq_cfg` that keeps the ranges in the mailbox SRAM and the messages short.
- The core steps and `mbx_responder_seq` run at top level only with a stub CPU.
  With the real CPU, the software test plays the firmware.
- The TL-UL delays, the SRAM error responses and the iterations with a reset stay at block level.

The block testbench checks the passive mode itself.
With `+en_shadow_env=1`, `mbx_base_test` also builds a second `mbx_env`, passive and without coverage, on the `mbx_if` inside `mbx_bound_if`, the interface a top-level testbench uses.
`mbx_smoke_shadow` is `mbx_smoke` with `+en_shadow_env=1`, and no other test builds the shadow environment.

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
    tests/             Test classes and their knob classes.
    env/               Environment, configurations, mbx_if, mbx_bound_if, predictor, scoreboard and coverage.
    seq_lib/           Sequences of every layer, in mbx_seq_pkg.
```

## Testplan

The [testplan] holds the simulation testpoints and the stage of each, and the [countermeasure testplan][sec_cm testplan] those of the countermeasures.
A testpoint lists its tests once they exist in `mbx_sim_cfg.hjson`.

## Verification plan

The [vPlan] holds the features to verify, grouped by where each is measured, with the requirement each one traces to.
Each feature links to its evidence: functional coverage, code coverage, assertions or test results.
It also gives the stage of each feature.

[testplan section]: #testplan
[reuse section]: #reuse-at-top-level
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
