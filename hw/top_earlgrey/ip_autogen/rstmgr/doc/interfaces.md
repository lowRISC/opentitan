# Hardware Interfaces

## Parameters

The following table lists the instantiation parameters of `rstmgr`.
Both partitions take them, since both generate leaf resets.

Parameter                   | Default       | Description
----------------------------|---------------|---------------
`SecCheck`                  | 1             | Enables reset consistency checks on the leaf reset.  Each check contains a small FSM.
`SecMaxSyncDelay`           | 2             | The default synchronization delay assumptions used in reset consistency checks.  If a design uses a sync cell with more stages of delay, that value should be supplied.

## Clocks and Resets

The primary partition:

- `clk_i` and `rst_ni` clock and reset the register interface and the CSRs.
  In top_earlgrey, `clk_i` is `io_div4`, and `rst_ni` is the Main variant of `lc_io_div4`.
- `clk_por_i` and `rst_por_ni` are the POR clock and the POR reset, of the crash dump storage.
  In top_earlgrey, `clk_por_i` is `io_div4`, the same clock as `clk_i`.
- `clk_aon_i`, `clk_io_div4_i`, `clk_main_i`, `clk_io_i` and `clk_usb_i` are the clocks of the leaf resets.
  Every clock enters the primary partition only, except the clock from the always-on source, which enters both partitions:
  - The primary partition receives the gated copy.
  - The secondary partition receives the ungated one.
- The primary partition forwards `clk_i`, `clk_por_i` and `clk_io_div4_i` to the secondary partition, in `intraip_p2s`.

The secondary partition:

- `clk_aon_i` is the clock from the always-on source, on which the partition generates the `por` roots.
- `rst_aon_ni` completes the partition's primary clocking pair, and is not used.
  The partition's own logic uses these leaf resets that it generates:
  - The Aon variant of the POR, on the POR clock, which resets `RESET_INFO` and the crash dump controls.
  - The Aon variant of `life cycle`, on the bus clock, which resets `RESET_REQ`, the locks of the crash dump controls and the record of `ERR_CODE`.
- The partition gets the bus clock, the POR clock and the clocks of its other leaf resets from the primary partition, in `intraip_p2s`.

The crossings between these clocks use the following synchronization primitives:

- `prim_flop_2sync`
- `prim_mubi4_sync`
- `prim_rst_sync`
- `prim_sync_reqack`

<!-- BEGIN CMDGEN util/regtool.py --interfaces ./hw/top_earlgrey/ip_autogen/rstmgr/data/rstmgr.hjson -->
Referring to the [Comportable guideline for peripheral device functionality](https://opentitan.org/book/doc/contributing/hw/comportability), the module **`rstmgr`** has the following hardware interfaces defined
- Primary Clock: **`clk_i`**
- Other Clocks: **`clk_aon_i`**, **`clk_io_div4_i`**, **`clk_main_i`**, **`clk_io_i`**, **`clk_usb_i`**, **`clk_por_i`**
- Bus Device Interfaces (TL-UL): **`tl`**
- Bus Host Interfaces (TL-UL): *none*
- Peripheral Pins for Chip IO: *none*
- Interrupts: *none*

## [Inter-Module Signals](https://opentitan.org/book/doc/contributing/hw/comportability/index.html#inter-signal-handling)

| Port Name        | Package::Struct                    | Type    | Act   |   Width | Description                                                                                                                                                                                                                                    |
|:-----------------|:-----------------------------------|:--------|:------|--------:|:-----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------|
| por_n            | logic                              | uni     | rcv   |       2 | Secondary partition: from the AST, the POR of each power domain, indexed by DomainAonSel and DomainMainSel.                                                                                                                                    |
| pwr              | pwr_rst                            | req_rsp | rsp   |       1 | Secondary partition: from the power manager, the requests of the life cycle and system resets of each power domain, their cause and the hardware reset requests, and to it, the state of the life cycle and system roots of each power domain. |
| resets           | rstmgr_pkg::rstmgr_out_primary     | uni     | req   |       1 | Primary partition: the Main variants of the resets that it outputs.                                                                                                                                                                            |
| resets_secondary | rstmgr_pkg::rstmgr_out_secondary   | uni     | req   |       1 | Secondary partition: the Aon variants of the resets, and the Main variants that it outputs for modules in Aon.                                                                                                                                 |
| rst_en           | rstmgr_pkg::rstmgr_rst_en_primary  | uni     | req   |       1 | Primary partition: the reset asserted indications of the resets of both partitions.                                                                                                                                                            |
| alert_dump       | alert_handler_pkg::alert_crashdump | uni     | rcv   |       1 | Primary partition: from the alert handler, its crash dump information, which the primary partition stores.                                                                                                                                     |
| cpu_dump         | rv_core_ibex_pkg::cpu_crash_dump   | uni     | rcv   |       1 | Primary partition: from the main processing element, its crash dump information, which the primary partition stores.                                                                                                                           |
| sw_rst_req       | prim_mubi_pkg::mubi4               | uni     | req   |       1 | Secondary partition: to the power manager, the software reset request of RESET_REQ.                                                                                                                                                            |
| intraip_s2p      | rstmgr_pkg::intraip_s2p            | uni     | req   |       1 | Secondary partition: to the primary partition, the roots, the registers kept in Aon, the dump captures, the record of ERR_CODE, the reset asserted indications of the secondary partition, and the scan signals.                               |
| intraip_s2p      | rstmgr_pkg::intraip_s2p            | uni     | rcv   |       1 | Primary partition: receives `intraip_s2p` from the secondary partition. See the `req` end of `intraip_s2p` for its content.                                                                                                                    |
| intraip_p2s      | rstmgr_pkg::intraip_p2s            | uni     | req   |       1 | Primary partition: to the secondary partition, the clocks, the software writes to the registers kept in Aon, the errors of the primary partition, and the resets that cross to Aon.                                                            |
| intraip_p2s      | rstmgr_pkg::intraip_p2s            | uni     | rcv   |       1 | Secondary partition: receives `intraip_p2s` from the primary partition. See the `req` end of `intraip_p2s` for its content.                                                                                                                    |
| tl               | tlul_pkg::tl                       | req_rsp | rsp   |       1 |                                                                                                                                                                                                                                                |

## Security Alerts

| Alert Name        | Description                                                                                                                                                    |
|:------------------|:---------------------------------------------------------------------------------------------------------------------------------------------------------------|
| fatal_fault       | This fatal alert is triggered when a fatal structural fault is detected. Structural faults include errors such as sparse fsm errors and tlul integrity errors. |
| fatal_cnsty_fault | This fatal alert is triggered when a reset consistency fault is detected. It is separated from the category above for clearer error collection and debug.      |

## Security Countermeasures

| Countermeasure ID              | Description                                                                                                                |
|:-------------------------------|:---------------------------------------------------------------------------------------------------------------------------|
| RSTMGR.BUS.INTEGRITY           | End-to-end bus integrity scheme.                                                                                           |
| RSTMGR.SCAN.INTERSIG.MUBI      | scan control signals are multibit                                                                                          |
| RSTMGR.LEAF.RST.BKGN_CHK       | Background consistency checks for each leaf reset.                                                                         |
| RSTMGR.LEAF.RST.SHADOW         | Leaf resets to blocks containing shadow registers are shadowed                                                             |
| RSTMGR.LEAF.FSM.SPARSE         | Sparsely encoded fsm for each leaf rst check. The Hamming delta is only 3 as there are a significant number of leaf resets |
| RSTMGR.SW_RST.CONFIG.REGWEN    | Software reset controls are protected by regwen                                                                            |
| RSTMGR.DUMP_CTRL.CONFIG.REGWEN | Crash dump controls are protected by regwen                                                                                |


<!-- END CMDGEN -->

## Signals Between the Partitions

The reset manager has a primary and a secondary partition, connected inside the reset manager by `intraip_s2p`, from the secondary to the primary, and `intraip_p2s`, from the primary to the secondary.
The fields of these bundles, and of the reset outputs, in top_earlgrey are as follows.

### Reset Outputs

| Port               | Fields |
| ------------------ | ------ |
| `resets`           | `rst_por_n`, `rst_por_io_n`, `rst_por_io_div4_n`, `rst_por_usb_n`, `rst_lc_n`, `rst_lc_shadowed_n`, `rst_lc_aon_n`, `rst_lc_io_n`, `rst_lc_io_div4_n`, `rst_lc_io_div4_shadowed_n`, `rst_lc_usb_n`, `rst_sys_n`, `rst_spi_device_n`, `rst_spi_host0_n`, `rst_spi_host1_n`, `rst_usb_n`, `rst_usb_aon_n`, `rst_i2c0_n`, `rst_i2c1_n`, `rst_i2c2_n`, `rst_i3c0_n` and `rst_i3c1_n` |
| `resets_secondary` | `rst_por_aon_n`, `rst_por_io_div4_n`, `rst_lc_aon_n`, `rst_lc_io_div4_n`, `rst_lc_io_div4_shadowed_n` and `rst_sys_io_div4_n` |

A field that a partition outputs for both power domains is an array, indexed by `DomainAonSel` and `DomainMainSel`.

### `intraip_s2p`

| Field | Description |
| ----- | ----------- |
| `rst_por_aon_n_main` | The Main `por` root, the parent of leaf resets that the primary partition generates. |
| `rst_lc_src_n_main` | The Main `life cycle` root, the parent of leaf resets that the primary partition generates. |
| `rst_sys_src_n_main` | The Main `system` root, the parent of leaf resets that the primary partition generates. |
| `scanmode`, `scan_rst_n` | The scan mode and the scan reset, which enter the secondary partition only. |
| `reset_req_q` | The software reset request of `RESET_REQ`. |
| `reset_info_q` | The reset reasons of `RESET_INFO`. |
| `alert_regwen_q`, `cpu_regwen_q` | The locks `ALERT_REGWEN` and `CPU_REGWEN`. |
| `alert_info_en_q`, `alert_info_idx_q`, `cpu_info_en_q`, `cpu_info_idx_q` | The `EN` and `INDEX` fields of `ALERT_INFO_CTRL` and `CPU_INFO_CTRL`. |
| `alert_dump_capture`, `cpu_dump_capture` | The captures of the alert and CPU dumps, which the primary partition stores. |
| `reg_intg_err_q`, `cnsty_chk_err_q`, `fsm_err_q` | The record of `ERR_CODE`: the integrity error of the register file, and the consistency and FSM errors of the leaf resets of both partitions. |
| `rst_en_por_aon_main` | The reset asserted indication of the Main variant of `por_aon`. The primary partition outputs it in `rst_en`. |
| `rst_en_por_aon_aon` | The reset asserted indication of the Aon variant of `por_aon`. The primary partition outputs it in `rst_en`. |
| `rst_en_por_io_div4_aon` | The reset asserted indication of the Aon variant of `por_io_div4`. The primary partition outputs it in `rst_en`. |
| `rst_en_lc_aon_aon` | The reset asserted indication of the Aon variant of `lc_aon`. The primary partition outputs it in `rst_en`. |
| `rst_en_lc_io_div4_aon` | The reset asserted indication of the Aon variant of `lc_io_div4`. The primary partition outputs it in `rst_en`. |
| `rst_en_lc_io_div4_shadowed_aon` | The reset asserted indication of the Aon variant of `lc_io_div4_shadowed`. The primary partition outputs it in `rst_en`. |
| `rst_en_sys_io_div4_aon` | The reset asserted indication of the Aon variant of `sys_io_div4`. The primary partition outputs it in `rst_en`. |

### `intraip_p2s`

| Field | Description |
| ----- | ----------- |
| `clk` | The bus clock, for the consistency checks of the secondary partition's leaf resets, `RESET_REQ`, the locks of the crash dump controls, and the record of `ERR_CODE`. |
| `clk_por` | The POR clock, for the `life cycle` and `system` roots, `RESET_INFO` and the crash dump controls. |
| `clk_io_div4` | The clock of leaf resets that the secondary partition generates. |
| `reset_req_we`, `reset_req_wd` | A software write to `RESET_REQ`. |
| `por_clr`, `low_power_exit_clr`, `sw_reset_clr`, `hw_req_clr` | The software clears of the reasons of `RESET_INFO`, one for each bit. |
| `alert_regwen_clr`, `cpu_regwen_clr` | A software write of 0 to `ALERT_REGWEN` or `CPU_REGWEN`, which clears it. |
| `alert_info_en_set`, `alert_info_en_clr`, `cpu_info_en_set`, `cpu_info_en_clr` | A software write of 1 or of 0 to the `EN` field of `ALERT_INFO_CTRL` or `CPU_INFO_CTRL`. |
| `alert_info_idx_we`, `alert_info_idx_wd`, `cpu_info_idx_we`, `cpu_info_idx_wd` | A software write to the `INDEX` field of `ALERT_INFO_CTRL` or `CPU_INFO_CTRL`. |
| `reg_intg_err`, `cnsty_chk_err`, `fsm_err` | The errors of the primary partition, for the record of `ERR_CODE`. |
| `rst_lc_io_div4_n_main` | A reset that the primary partition generates and the secondary partition outputs, for a module in Aon. |

Where the primary partition is in Main, the clamp of Main must hold each field of `intraip_p2s` at a safe value while Main is powered down.
A safe value writes nothing, records no error, stops each clock and asserts each reset.
