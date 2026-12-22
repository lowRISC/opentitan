# RRAM macro HWIP Technical Specification

# Overview

This document specifies the RRAM macro hardware IP functionality.
The RRAM macro is a comportable IP that emulates a real RRAM macro.
This block is expected to be used in conjunction with the RRAM controller and cannot be used standalone.

## Features

The RRAM macro supports read and write commands to the RRAM.
Each RRAM word is protected by ECC, configurable per request via `ecc_en`.
In the open-source version, the RRAM is emulated with prim_ram_1p modules, and the ECC is two independent Hamming(72,64) SECDED codes (one per 64-bit half of the 128-bit word).
In the closed-source version, the real RRAM is instantiated and additional signals for production testing and scan isolation are connected.
The open-source version has a plain TAP on the `jtag` port, so that the RRAM TAP chain can be tested without a vendor macro.
It implements IDCODE (`0x5252414D`) and BYPASS.
The DTMCSR and DMIACCESS instructions shift a constant 0.
Like the closed-source version, it is gated with a synchronized copy of `lc_nvm_debug_en` from `lc_ctrl`.

The interface to the RRAM controller (`rram_macro_req_t`/`rram_macro_rsp_t`) is described in [RRAM Controller - Macro Interface](../rram_ctrl/README.md#rram-controller---macro-interface).
The macro contains a CSR block for vendor-specific operations.
Its layout matches the closed-source version, but the registers have generic names.
The open-source version does not use them.

## Replacing the macro

`rram_macro` is a FuseSoC virtual core (`lowrisc:virtual_ip:rram_macro`).
No core maps it, so each flow that builds it selects an implementation with `--mapping`.
The dvsim configs select this open-source implementation with `--mapping=lowrisc:ip:rram_macro:0.1`.
A partner replaces it with their own implementation without changing any file:

```sh
dvsim --fusesoc-mapping lowrisc:ip:rram_macro:0.1=partner:ip:rram_macro \
      --fusesoc-mapping lowrisc:dv:rram_ctrl_bkdr_util:0.1=partner:dv:rram_ctrl_bkdr_util \
      --fusesoc-extra-cores-root /path/to/partner_rram_macro \
      hw/top_earlgrey/dv/chip_sim_cfg.hjson
```

The second mapping replaces the backdoor access, which depends on the macro's internal memory arrays.

Since `earlgrey_pd_main.sv` instantiates `rram_macro` with a fixed parameter and port list, a replacement must match the open-source model exactly.


## Simulation

A pre-dv environment exists that allows to perform basic read and write transactions to the RRAM macro.
It can be started with dvsim:

`./util/dvsim/dvsim.py hw/ip/rram_macro/pre_dv/rram_macro_sim_cfg.hjson -i smoke`
