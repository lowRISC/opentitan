# Hardware Interfaces

## Clocks and Resets

The primary partition:

- `clk_i`, `rst_ni` and `rst_shadowed_ni` clock and reset the register interface and the CSRs.
  In top_earlgrey, `clk_i` is `io_div4`.
- `clk_main_i`, `clk_io_i` and `clk_usb_i` are the source clocks from the AST.
  `rst_main_ni`, `rst_io_ni`, `rst_usb_ni` and `rst_io_div4_ni` are the `life cycle` resets of the logic on each clock.
- `rst_root_main_ni`, `rst_root_io_ni`, `rst_root_io_div4_ni` and `rst_root_usb_ni` are the root (`por`) resets of the root gates and dividers.
- `rst_root_ni` is the root (`por`) reset of the status of the root gates, on `clk_i`.
- `rst_aon_ni` is the reset of the measurements' reference logic, on the clock from the always-on source.
- `io_div4` is derived inside the clock manager, by dividing `io`, so it has resets but no clock port.
  The interface list below shows `clk_io_div4_i`, but it is not a port.

The secondary partition:

- `clk_aon_i` and `rst_aon_ni` are the clock from the always-on source and its reset.
  The partition has no state: its one synchronizer, the `prim_mubi4_sync` of the scan mode, has `AsyncOn(0)`, so it has no flops.
  Its reset is used only by its assertions.

The crossings between these clocks use the following synchronization primitives:

- `prim_flop_2sync`
- `prim_mubi4_sync`
- `prim_lc_sync`
- `prim_pulse_sync`
- `prim_sync_reqack`
- `prim_reg_cdc`
- `prim_clock_gating_sync`

<!-- BEGIN CMDGEN util/regtool.py --interfaces ./hw/top_earlgrey/ip_autogen/clkmgr/data/clkmgr.hjson -->
Referring to the [Comportable guideline for peripheral device functionality](https://opentitan.org/book/doc/contributing/hw/comportability), the module **`clkmgr`** has the following hardware interfaces defined
- Primary Clock: **`clk_i`**
- Other Clocks: **`clk_main_i`**, **`clk_io_i`**, **`clk_usb_i`**, **`clk_io_div4_i`**
- Bus Device Interfaces (TL-UL): **`tl`**
- Bus Host Interfaces (TL-UL): *none*
- Peripheral Pins for Chip IO: *none*
- Interrupts: *none*

## [Inter-Module Signals](https://opentitan.org/book/doc/contributing/hw/comportability/index.html#inter-signal-handling)

| Port Name          | Package::Struct                  | Type    | Act   |   Width | Description                                                                                                                                                                                                                                                                                                                                                                                                                                               |
|:-------------------|:---------------------------------|:--------|:------|--------:|:----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------|
| clocks             | clkmgr_pkg::clkmgr_out_primary   | uni     | req   |       1 | Primary partition: the clocks that it outputs. See [Signals Between the Partitions](#signals-between-the-partitions) for the fields.                                                                                                                                                                                                                                                                                                                      |
| clocks_secondary   | clkmgr_pkg::clkmgr_out_secondary | uni     | req   |       1 | Secondary partition: the clocks that it outputs. See [Signals Between the Partitions](#signals-between-the-partitions) for the fields.                                                                                                                                                                                                                                                                                                                    |
| cg_en              | clkmgr_pkg::clkmgr_cg_en_primary | uni     | req   |       1 | Primary partition: the clock gating indication of every clock, named after the clock without `clk_`. True means the clock is gated.                                                                                                                                                                                                                                                                                                                       |
| main_pd_aon_clk_en | logic                            | uni     | rcv   |       1 | Secondary partition: from the power manager. Gates the copy of the clock from the always-on source for the primary partition. The power manager closes the gate one slow clock cycle before the Main power domain is clamped, and only when the domain powers down. It opens the gate one cycle after the clamp releases. The clock therefore does not glitch at the clamp. See the pwrmgr interface definition for more details of main_pd_aon_clk_en_o. |
| intraip_s2p        | clkmgr_pkg::intraip_s2p          | uni     | req   |       1 | Secondary partition: the signals that it sends to the primary partition. See [Signals Between the Partitions](#signals-between-the-partitions) for the fields.                                                                                                                                                                                                                                                                                            |
| intraip_s2p        | clkmgr_pkg::intraip_s2p          | uni     | rcv   |       1 | Primary partition: the signals that it receives from the secondary partition. See [Signals Between the Partitions](#signals-between-the-partitions) for the fields.                                                                                                                                                                                                                                                                                       |
| intraip_p2s        | clkmgr_pkg::intraip_p2s          | uni     | req   |       1 | Primary partition: the signals that it sends to the secondary partition. See [Signals Between the Partitions](#signals-between-the-partitions) for the fields.                                                                                                                                                                                                                                                                                            |
| intraip_p2s        | clkmgr_pkg::intraip_p2s          | uni     | rcv   |       1 | Secondary partition: the signals that it receives from the primary partition. See [Signals Between the Partitions](#signals-between-the-partitions) for the fields.                                                                                                                                                                                                                                                                                       |
| lc_hw_debug_en     | lc_ctrl_pkg::lc_tx               | uni     | rcv   |       1 | Primary partition: from the life cycle controller. Allows the software request for the external clock, in [`EXTCLK_CTRL.SEL`](registers.md#extclk_ctrl).                                                                                                                                                                                                                                                                                                  |
| io_clk_byp_req     | prim_mubi_pkg::mubi4             | uni     | req   |       1 | Primary partition: to the AST. Requests that the io source clock is switched to the external clock, for the request of the life cycle controller.                                                                                                                                                                                                                                                                                                         |
| io_clk_byp_ack     | prim_mubi_pkg::mubi4             | uni     | rcv   |       1 | Primary partition: from the AST. Acknowledges `io_clk_byp_req`.                                                                                                                                                                                                                                                                                                                                                                                           |
| all_clk_byp_req    | prim_mubi_pkg::mubi4             | uni     | req   |       1 | Primary partition: to the AST. Requests that every source clock is switched to the external clock, for the request of software in [`EXTCLK_CTRL.SEL`](registers.md#extclk_ctrl), while `lc_hw_debug_en` allows it.                                                                                                                                                                                                                                        |
| all_clk_byp_ack    | prim_mubi_pkg::mubi4             | uni     | rcv   |       1 | Primary partition: from the AST. Acknowledges `all_clk_byp_req`. Software reads it in [`EXTCLK_STATUS`](registers.md#extclk_status).                                                                                                                                                                                                                                                                                                                      |
| hi_speed_sel       | prim_mubi_pkg::mubi4             | uni     | req   |       1 | Primary partition: to the AST. Whether the external clock is high speed, from [`EXTCLK_CTRL.HI_SPEED_SEL`](registers.md#extclk_ctrl). True only while `all_clk_byp_req` is True, and in reset.                                                                                                                                                                                                                                                            |
| div_step_down_req  | prim_mubi_pkg::mubi4             | uni     | rcv   |       1 | Primary partition: from the AST. Requests that the dividers halve their divisor, which doubles the divided clocks' frequency, while the external clock runs at half speed.                                                                                                                                                                                                                                                                                |
| lc_clk_byp_req     | lc_ctrl_pkg::lc_tx               | uni     | rcv   |       1 | Primary partition: from the life cycle controller. Requests that the io source clock is switched to the external clock.                                                                                                                                                                                                                                                                                                                                   |
| lc_clk_byp_ack     | lc_ctrl_pkg::lc_tx               | uni     | req   |       1 | Primary partition: to the life cycle controller. Acknowledges `lc_clk_byp_req` once the AST has acknowledged `io_clk_byp_req` and the dividers have stepped down.                                                                                                                                                                                                                                                                                         |
| jitter_en          | prim_mubi_pkg::mubi4             | uni     | req   |       1 | Primary partition: to the AST. Enables clock jitter, from [`JITTER_ENABLE`](registers.md#jitter_enable).                                                                                                                                                                                                                                                                                                                                                  |
| pwr                | pwr_clk                          | req_rsp | rsp   |       1 | Secondary partition: from the power manager, the clock enable request of each source clock that is not always-on, and to it, the status of each of their root gates.                                                                                                                                                                                                                                                                                      |
| idle               | prim_mubi_pkg::mubi4             | uni     | rcv   |       4 | Primary partition: from the units with hinted clocks, one per unit, in the order of `clkmgr_pkg::hint_names_e`. True means the unit is idle, so its clock can be gated.                                                                                                                                                                                                                                                                                   |
| calib_rdy          | prim_mubi_pkg::mubi4             | uni     | rcv   |       1 | Primary partition: from the AST. Indicates clocks are calibrated and frequencies accurate. While False, the measurements are disabled.                                                                                                                                                                                                                                                                                                                    |
| tl                 | tlul_pkg::tl                     | req_rsp | rsp   |       1 |                                                                                                                                                                                                                                                                                                                                                                                                                                                           |

## Security Alerts

| Alert Name   | Description                                                                       |
|:-------------|:----------------------------------------------------------------------------------|
| recov_fault  | This recoverable alert is triggered when there are measurement errors.            |
| fatal_fault  | This fatal alert is triggered when a fatal TL-UL bus integrity fault is detected. |

## Security Countermeasures

| Countermeasure ID                          | Description                                                                                    |
|:-------------------------------------------|:-----------------------------------------------------------------------------------------------|
| CLKMGR.BUS.INTEGRITY                       | End-to-end bus integrity scheme.                                                               |
| CLKMGR.TIMEOUT.CLK.BKGN_CHK                | Background check for clock timeout.                                                            |
| CLKMGR.MEAS.CLK.BKGN_CHK                   | Background check for clock frequency.                                                          |
| CLKMGR.MEAS.CONFIG.SHADOW                  | Measurement configurations are shadowed.                                                       |
| CLKMGR.IDLE.INTERSIG.MUBI                  | Idle inputs are multibit encoded.                                                              |
| CLKMGR.LC_CTRL.INTERSIG.MUBI               | The life cycle control signals are multibit encoded.                                           |
| CLKMGR.LC_CTRL_CLK_HANDSHAKE.INTERSIG.MUBI | The life cycle clock req/ack signals are multibit encoded.                                     |
| CLKMGR.CLK_HANDSHAKE.INTERSIG.MUBI         | The external clock req/ack signals are multibit encoded.                                       |
| CLKMGR.DIV.INTERSIG.MUBI                   | Divider step down request is multibit encoded.                                                 |
| CLKMGR.JITTER.CONFIG.MUBI                  | The jitter enable configuration is multibit encoded.                                           |
| CLKMGR.IDLE.CTR.REDUN                      | Idle counter is duplicated.                                                                    |
| CLKMGR.MEAS.CONFIG.REGWEN                  | The measurement controls protected with regwen.                                                |
| CLKMGR.CLK_CTRL.CONFIG.REGWEN              | Software controlled clock requests are proteced with regwen.                                   |
| CLKMGR.MAIN_CLK_DIV.CONFIG.REGWEN          | The divider value of the main clock is protected with regwen.                                  |
| CLKMGR.MAIN_CLK_DIV.CONFIG.MUBI            | The divider value of the main clock is multibit encoded.                                       |
| CLKMGR.MAIN_CLK_DIV.CTR.REDUN              | The divider of the main clock is duplicated, and the cycle counts of both copies are compared. |


<!-- END CMDGEN -->

## Signals Between the Partitions

The clock manager has a primary and a secondary partition, connected inside the clock manager by `intraip_s2p`, from the secondary to the primary, and `intraip_p2s`, from the primary to the secondary.
The fields of these bundles, and of the clock outputs, in top_earlgrey are as follows.

### Clock Outputs

| Port               | Fields |
| ------------------ | ------ |
| `clocks`           | `clk_io_div4_powerup`, `clk_aon_gated_powerup`, `clk_main_powerup`, `clk_io_powerup`, `clk_usb_powerup`, `clk_aon_gated_peri`, `clk_main_aes`, `clk_main_hmac`, `clk_main_kmac`, `clk_main_otbn`, `clk_io_div4_infra`, `clk_main_infra`, `clk_usb_infra`, `clk_io_infra`, `clk_io_div4_secure`, `clk_main_secure`, `clk_io_div4_timers`, `clk_io_div4_peri`, `clk_io_peri`, `clk_usb_peri` and `clk_io_spi_host1` |
| `clocks_secondary` | `clk_io_div4_powerup`, `clk_aon_powerup`, `clk_aon_secure`, `clk_aon_peri`, `clk_aon_timers`, `clk_io_div4_infra`, `clk_io_div4_secure`, `clk_io_div4_timers` and `clk_io_div4_peri` |

Each field of `cg_en` is the clock gating indication of one of these clocks, named after the clock without `clk_`.

### `intraip_s2p`

| Field | Description |
| ----- | ----------- |
| `scanmode` | The scan mode, which enters the secondary partition only and passes through it unchanged to the primary partition. |
| `clk_aon` | The clock from the always-on source, gated. It stops while the Main power domain is powered down. |
| `cg_en_aon_powerup` | The clock gating indication of `clk_aon_powerup`, which the secondary partition generates. The primary partition outputs it in `cg_en`. |
| `cg_en_aon_secure` | The clock gating indication of `clk_aon_secure`, which the secondary partition generates. The primary partition outputs it in `cg_en`. |
| `cg_en_aon_peri` | The clock gating indication of `clk_aon_peri`, which the secondary partition generates. The primary partition outputs it in `cg_en`. |
| `cg_en_aon_timers` | The clock gating indication of `clk_aon_timers`, which the secondary partition generates. The primary partition outputs it in `cg_en`. |
| `main_ip_clk_en` | The power manager's clock enable request for the main source clock. |
| `io_ip_clk_en` | The power manager's clock enable request for the io source clock. |
| `usb_ip_clk_en` | The power manager's clock enable request for the usb source clock. |

### `intraip_p2s`

| Field | Description |
| ----- | ----------- |
| `clk_io_div4` | Used in the Aon power domain as `clk_io_div4_powerup`. |
| `clk_io_div4_root` | Used in the Aon power domain as `clk_io_div4_infra`, `clk_io_div4_secure` and `clk_io_div4_timers`. |
| `clk_io_div4_peri` | Used in the Aon power domain as `clk_io_div4_peri`. |
| `main_status` | The status of the main root gate, for the power manager. |
| `io_status` | The status of the io root gate, for the power manager. |
| `usb_status` | The status of the usb root gate, for the power manager. |
