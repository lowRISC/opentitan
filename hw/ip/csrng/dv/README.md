# CSRNG DV document

## Goals
* **DV**
  * Verify all CSRNG IP features by running dynamic simulations with a SV/UVM based testbench
  * Develop and run all tests based on the [testplan](#testplan) below towards closing code and functional coverage on the IP and all of its sub-modules
* **FPV**
  * Verify TileLink device protocol compliance with an SVA based testbench

## Current status
* [Design & verification stage](../../../README.md)
* [HW development stages](../../../../doc/project_governance/development_stages.md)
* [Simulation results](https://dashboard.reports.lowrisc.org/opentitan/earlgrey/dashboard.html)

## Design features
For detailed information on CSRNG design features, please see the [CSRNG HWIP technical specification](../README.md).

## Testbench architecture
CSRNG testbench has been constructed based on the [CIP testbench architecture](../../../dv/sv/cip_lib/README.md).

### Block diagram
![Block diagram](./doc/csrng_tb.svg)

### Top level testbench
Top level testbench is located at `hw/ip/csrng/dv/tb.sv`. It instantiates the CSRNG DUT module `hw/ip/csrng/rtl/csrng.sv`.
In addition, it instantiates the following interfaces, connects them to the DUT and sets their handle into `uvm_config_db`:
* [Clock and reset interface](../../../dv/sv/common_ifs/README.md)
* [TileLink host interface](../../../dv/sv/tl_agent/README.md)
* One `csrng_if` per HW instance, connected to the application interface of that instance
* A `push_pull_if` connected to the entropy source interface
* Interrupts ([`pins_if`](../../../dv/sv/common_ifs/README.md))
* `lc_hw_debug_en` ([`pins_if`](../../../dv/sv/common_ifs/README.md))
* Alerts ([`alert_if`](../../../dv/sv/alert_agent/README.md))

### Common DV utility components
The following utilities provide generic helper tasks and functions to perform activities that are common across the project:
* [common_ifs](../../../dv/sv/common_ifs/README.md)
* [dv_utils_pkg](../../../dv/sv/dv_utils/README.md)
* [csr_utils_pkg](../../../dv/sv/csr_utils/README.md)

### TL_agent
CSRNG testbench instantiates (already handled in CIP base env) [tl_agent](../../../dv/sv/tl_agent/README.md)
which provides the ability to drive and independently monitor random traffic via
TL host interface into CSRNG device.

###  Entropy_src_agent
CSRNG testbench instantiates this [push_pull_agent](../../../dv/sv/push_pull_agent/README.md) which models the ENTROPY_SRC module.

###  Csrng_agent
CSRNG testbench instantiates this [agent](../../../dv/sv/csrng_agent/README.md) which models the EDN module.

### UVM RAL Model
The CSRNG RAL model is created with the [`ralgen`](../../../dv/tools/ralgen/README.md) FuseSoC generator script automatically when the simulation is at the build stage.

It can be created manually by invoking [`regtool`](../../../../util/reggen/doc/setup_and_use.md).

### Stimulus strategy
#### Test sequences
All test sequences reside in `hw/ip/csrng/dv/env/seq_lib`.
The `csrng_base_vseq` virtual sequence is extended from `cip_base_vseq` and serves as a starting point.
All test sequences are extended from `csrng_base_vseq`.
It provides commonly used handles, variables, functions and tasks that the test sequences can simple use / call.
Some of the most commonly used tasks / functions are as follows:
* csrng_init:     Initialize the CSRNG module from the randomized environment variables in the config.

#### Functional coverage
To ensure high quality constrained random stimulus, it is necessary to develop a functional coverage model.
The following covergroups have been developed to prove that the test intent has been adequately met:
* common covergroup for interrupts `hw/dv/sv/cip_lib/cip_base_env_cov.sv`: Cover interrupt value, interrupt enable, intr_test, interrupt pin

The CSRNG covergroups are listed in the [testplan](#testplan).
Most are implemented in `hw/ip/csrng/dv/cov/csrng_cov_if.sv`.
The Generate abort cross in `dv/env/csrng_env_cov.sv` uses the configured number of applications.

### Self-checking strategy
#### Scoreboard
The `csrng_scoreboard` is primarily used for end to end checking.
It creates the following analysis ports to retrieve the data monitored by corresponding interface agents:
* tl_a_chan_fifo, tl_d_chan_fifo:  These 2 FIFOs provide transaction items at the end of Tilelink address channel and data channel respectively
* entropy_src_fifo: provides the seeds returned to CSRNG on the entropy source interface
* csrng_cmd_fifo[]: one per application (the HW instances and the SW app), provides the commands sent by that application and the genbits CSRNG returned to it.

The Generate abort sequence controls backpressure and the number of words read by software.
The scoreboard compares every transferred hardware block and every software word against the reference model.
A software read can stop partway through a block, including while an abort is pending on a halted instance.
The scoreboard checks the consumed prefix before discarding unread output.
It observes command acknowledgement independently of software polling and checks the sticky abort status at the time of the read request.

The abort cross counts complete blocks consumed strictly before the acceptance edge.
The sequence tests both sides of the final hardware transfer with and without software polling the reseed counter.
It also drains all output while the final state update is still in progress.
The simultaneous transfer and the distinction between acknowledgement and software consumption reflect the current implementation.
See [#31972](https://github.com/lowRISC/opentitan/issues/31972) for the open timing questions.

The restore cases use an unchanged saved state with zero blocks left to generate.
They check cancellation on the final word using both 26 writes and a read followed by 25 writes.
The scoreboard tracks the shared word pointer across permitted reads and writes.

#### Assertions
* TLUL assertions: The `sva/csrng_bind.sv` binds the `tlul_assert` [assertions](../../tlul/doc/TlulProtocolChecker.md) to the IP to ensure TileLink interface protocol compliance.
* Unknown checks on DUT outputs: The RTL has assertions to ensure all outputs are initialized to known values after coming out of reset.

## Building and running tests
The [dvsim](https://github.com/lowRISC/dvsim) tool is used for building and running our tests and regressions.
Please take a look at the link for detailed information on the usage, capabilities, features and known issues.
Here's how to run a smoke test:
```console
$ dvsim $REPO_TOP/hw/ip/csrng/dv/csrng_sim_cfg.hjson -i csrng_smoke
```

## Testplan
[Testplan](../data/csrng_testplan.hjson)
