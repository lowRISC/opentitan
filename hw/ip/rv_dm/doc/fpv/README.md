# Debug Module FPV

This page describes the formal property verification (FPV) environment of the debug module, `rv_dm`.
FPV uses a formal tool to prove that properties of the design hold in every reachable state.
This is a V1 draft: it covers the testbench, its main assumptions and how to run it.
The FPV testplan, `data/rv_dm_fpv_testplan.hjson`, comes in its own pull request and lists the checks planned for V2.

## Scope of the V1 sign-off
The V1 sign-off is for the Earl Grey configuration only: the JTAG transport (`UseDmiInterface` = 0), CHERIoT support, one hart, no RACL, and Earl Grey's `top_pkg` and `top_racl_pkg`.

V1 proves that:

* the testbench elaborates and every bound checker connects,
* the TL-UL rules hold on `regs_tl_d`, `mem_tl_d` and `sba_tl_h` (`tlul_assert`),
* the assertions inside `rv_dm` and its prim cells hold,
* `LATE_DEBUG_ENABLE_REGWEN` and `LATE_DEBUG_ENABLE`, the registers that the generated CSR checker covers, read back their reset value or the last value they accepted, and an unmapped address gets an error,
* once neither `lc_hw_debug_en` nor `lc_dft_en` is On and `lc_init_done` is On for 8 cycles in a row, before any NDM reset, the bus side is closed: `debug_req` and `ndmreset_req` stay 0 and nothing leaves `sba_tl_h`,
* the alert leaves differentially encoded once the alert handler's pairs have been differential for four cycles.

The 8 cycles allow for the time `rv_dm` takes to act on the enables, which the documents leave open, and `lc_init_done` On clears the latch that `rv_dm` keeps for an NDM reset ([Theory of Operation](../theory_of_operation.md)).
The V2 testpoints `en_closed` and `ndm_latch` check the rest, including the debug memory answers.

The block DV's enable checker (`dv/sva/rv_dm_enable_checker.sv`) is not bound in V1.
It compares each request with the enables in the same cycle, while `rv_dm` acts on them a few cycles later, and it does not need `lc_init_done` On.

A check of the cone of influence of these assertions shows that every input and output that `rv_dm` uses in the Earl Grey configuration takes part in at least one assertion, apart from the TL-UL fields `a_param`, `a_source`, `d_param`, `d_sink` and `d_source`, which only the assumptions of the bus checkers read.
The inputs that Earl Grey ties off take part in none, and neither do `dbg_tl_d_o`, the output of the unused DMI bus port, `jtag_i`, which goes to the black-boxed JTAG transport, and `lc_hw_debug_clr_i`, which only the DMI variant uses.

## Testbench
The testbench, `rv_dm_tb`, instantiates `rv_dm` with the Earl Grey parameters.
Every port of `rv_dm` is a port of the testbench, and `clk_lc_i` is tied to `clk_i`, as in Earl Grey.
The JTAG transport, `dmi_jtag`, is black-boxed, so the DMI request, its valid, the response ready and the DMI reset are free inputs that the testbench constrains.
The checkers are bound in, so the design stays unchanged.

| File (under [`fpv`](../../fpv)) | What it is |
|---|---|
| [`rv_dm_fpv.core`](../../fpv/rv_dm_fpv.core) | The FuseSoC core. It lists the testbench files and generates the CSR checker from `rv_dm.hjson` |
| [`rv_dm_formal_cfg.hjson`](../../fpv/rv_dm_formal_cfg.hjson) | The dvsim configuration, which the FPV regression of Earl Grey imports |
| [`tb/rv_dm_tb.sv`](../../fpv/tb/rv_dm_tb.sv) | The testbench |
| [`tb/rv_dm_bind_fpv.sv`](../../fpv/tb/rv_dm_bind_fpv.sv) | The binds of `rv_dm_assert_fpv`, `tlul_assert` on the three bus ports and the CSR checker on `regs_tl_d` |
| [`vip/rv_dm_assert_fpv.sv`](../../fpv/vip/rv_dm_assert_fpv.sv) | The environment's assumptions and the smoke checks |

## Main assumptions
Each assumption narrows what the proofs explore, and its last sentence says what it leaves unchecked.

* **One clock drives `clk_i` and `clk_lc_i`.**
  The proofs do not show two separate clocks.
* **Every reset starts asserted.**
  After that, `rst_lc_ni` is free, so an NDM reset can come at any time, and the DMI reset follows `rst_ni` (`Env_DmiRstFollowsRst_M`).
  The proofs do not show a DMI reset on its own.
* **The JTAG transport sends one DMI request at a time**, holds it until the debug module takes it, takes every response, and uses 7-bit addresses (`Env_DmiOneAtATime_M`, `Env_DmiHeld_M`, `Env_DmiRspTaken_M`, `Env_DmiAddr7_M`).
  The proofs do not show a transport that breaks these rules.
* **Scan mode is off** (`Env_NoScan_M`).
  The proofs do not show scan mode.
* **The inputs that Earl Grey ties off keep their tied values**, and `dbg_tl_d`, the bus port of the DMI variant, stays idle (`Env_TieOffs_M`, `Env_DbgTlIdle_M`).
  The proofs do not show the other parameter sets.
* **The alert handler follows the alert protocol** (`FPV_ALERT_NO_SIGINT_ERR`).
  The define adds the alert sender's own assumptions, which model the alert handler, and switches off the alert sender's checks of signal integrity errors, which the alert sender's own FPV testbench covers.
  The proofs do not show how `rv_dm` answers a signal integrity error after the alert init handshake.
* **Every TL-UL host and device follows the TL-UL handshake**, which `tlul_assert` assumes.
  Its requests are otherwise free, so they can be legal or illegal.

Every other input is free, the life cycle, OTP and late debug enables included.

## Expected unproven results
Some of the design's own assertions guard against faults, such as a sparse state machine in an illegal state or two write enables at once.
Without an injected fault their trigger cannot happen, so their precondition covers are unreachable.
The same holds for the alert sender's checks of signal integrity errors, which `FPV_ALERT_NO_SIGINT_ERR` rules out.
The covers of `tlul_assert` on `sba_tl_h` that need a response to wait are unreachable too, because `rv_dm` takes every response in the cycle it arrives.

## Running
The environment runs in JasperGold through dvsim.
The FPV regression of Earl Grey has the entry `rv_dm_fpv`, and the FPV lint of Earl Grey has the entry `rv_dm_fpv`.
A full proof takes about two and a half hours, longer than dvsim's default limit of 60 minutes for a job, so the commands below raise the limit.

To run the proofs from the FPV regression, from the top of the repository:

```console
dvsim hw/top_earlgrey/formal/top_earlgrey_fpv_ip_cfgs.hjson --select-cfgs rv_dm_fpv --build-timeout-mins 180
```

To run this environment on its own:

```console
dvsim hw/ip/rv_dm/fpv/rv_dm_formal_cfg.hjson --build-timeout-mins 180
```

To lint the testbench:

```console
dvsim hw/top_earlgrey/lint/top_earlgrey_fpv_lint_cfgs.hjson --tool veriblelint --select-cfgs rv_dm_fpv
```

The results are written to `scratch/<branch>/rv_dm_fpv-formal-fpv-jaspergold/default/results.hjson`.
