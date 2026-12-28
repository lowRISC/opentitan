# Pinmux FPV requirements

The pinmux connects peripherals to chip pads over software-selected routes for multiplexed I/O (MIO) and fixed routes for dedicated I/O (DIO).
The requirements cover pad routing and attributes, sleep retention, wakeup, and register access.

The [formal property verification (FPV) plan][fpv-plan] defines the proof boundary and assumptions.
The [environment testplan](../../data/pinmux_env_fpv_testplan.hjson) maps each testpoint to the requirements it checks.

The [source tables](#sources-of-each-requirement) cite register descriptions, design documents, top configurations, and implementation sources.
The (RTL) tag marks a requirement or detail derived from the cited RTL.

## Requirements by feature

- [Input selection][input-select]
- [Output selection][output-select]
- [Pad attributes][pad-attr]
- [Sleep retention][sleep-retention]
- [Register block and bus][register-bus]
- [Register locks][register-locks]
- [Wakeup detectors][wakeup-detectors]

## Configuration and notation

Through the muxing matrix, a multiplexed I/O (MIO) peripheral input can select a pad input, and an MIO pad can select a peripheral output.
Dedicated I/O (DIO) connects the peripheral directly to the pads along fixed routes that bypass the matrix.

The parameters come from [pinmux_reg_pkg.sv][pinmux-reg-pkg], [pinmux_pkg.sv][pinmux-pkg] and the [Darjeeling pinmux configuration][pinmux-configuration].

### Parameters

| Parameter | Meaning | Defined in | Darjeeling value |
| --- | --- | --- | --- |
| `NMioPeriphIn` | MIO peripheral input selectors | `pinmux_reg_pkg` | 4 |
| `NMioPeriphOut` | MIO peripheral outputs | `pinmux_reg_pkg` | 5 |
| `NMioPads` | MIO pads | `pinmux_reg_pkg` | 12 |
| `NDioPads` | DIO pads | `pinmux_reg_pkg` | 73 |
| `n_dio_periph_in` | DIO peripheral inputs | pinmux configuration | 58 |
| `n_dio_periph_out` | DIO peripheral outputs | pinmux configuration | 57 |
| `NWkupDetect` | Wakeup detectors | `pinmux_reg_pkg` | 8 |
| `WkupCntWidth` | Width of the wakeup detector counters | `pinmux_reg_pkg` | 8 |

### Indexes

| Index | What it selects                | Range of values                |
| ---   | ---                            | ---                            |
| `n`   | MIO peripheral input selection | 0 to `NMioPeriphIn` &minus; 1  |
| `k`   | MIO peripheral output          | 0 to `NMioPeriphOut` &minus; 1 |
| `p`   | MIO pad                        | 0 to `NMioPads` &minus; 1      |
| `d`   | DIO pad                        | 0 to `NDioPads` &minus; 1      |
| `w`   | Wakeup detector                | 0 to `NWkupDetect` &minus; 1   |

## Clock and reset domains

The [Darjeeling configuration][top-configuration] places both partitions in Main.

The primary holds the configuration registers and handles routing, sleep retention and wakeup.

| Clock | Reset | Pinmux logic |
| --- | --- | --- |
| `clk_i` | Primary `rst_ni` | [TileLink Uncached Lightweight][tilelink-uncached-lightweight] (TL-UL) register interface and pad retention registers |
| `clk_aon_i` | Primary `rst_aon_ni` | Wakeup detectors |

## Input selection requirements

The [Pinmux configuration][pinmux-configuration] places all peripheral input muxes in the primary partition.

The routing rules apply while the partition that contains the mux is powered and out of isolation.
A pad can still supply an input while asleep because sleep retention affects only its outputs.

Testpoints: `input_select`, `reset_state`.

### Constant and pad selections

`MIO_PERIPH_INSEL_n` selects 0, 1 or pad input `mio_in_i[p]` for MIO peripheral input [`n`](#configuration-and-notation) (`mio_to_periph_o[n]`).
The signal's `pads` entry in the [top configuration][top-configuration] lists its **allowed pads**.
An empty list allows every MIO pad, and constants are always allowed.

| ID | Requirement |
| --- | --- |
| REQ_IN_01 | While `MIO_PERIPH_INSEL_n` is 0, MIO peripheral input `n` shall be 0. |
| REQ_IN_02 | While `MIO_PERIPH_INSEL_n` is 1, MIO peripheral input `n` shall be 1. |
| REQ_IN_03a | While `MIO_PERIPH_INSEL_n` is 2 + `p`, MIO peripheral input `n` shall equal the input of MIO pad `p` if the pad is an [allowed pad](#constant-and-pad-selections) for input `n`. |

### Inputs forced to zero

| ID | Requirement |
| --- | --- |
| REQ_IN_04 *(RTL)* | MIO peripheral input `n` shall be 0 while `MIO_PERIPH_INSEL_n` is greater than `NMioPads` + 1. |

### DIO inputs

| ID | Requirement |
| --- | --- |
| REQ_IN_05 | While the primary is powered and out of isolation, its DIO input lane `dio_to_periph_o[d]` shall equal pad input `dio_in_i[d]` in the primary in the same cycle, regardless of the pinmux registers. |

### Post-reset selection

Each selector (`MIO_PERIPH_INSEL_n`, `MIO_OUTSEL_p`) and pad attribute register (`MIO_PAD_ATTR_p`, `DIO_PAD_ATTR_d`) has its own **post-reset period**.
A register's period starts when the primary's `rst_ni` asserts and runs through the cycle of the first [accepted write](#register-updates) to that register.

The [top configuration][top-configuration] defines no MIO input reset selections, so every `MIO_PERIPH_INSEL_n` resets to the encoding for constant 0.
The mux uses the written value starting one cycle after the first accepted write.

| ID | Requirement |
| --- | --- |
| REQ_IN_06c | During its [post-reset period](#post-reset-selection), an MIO peripheral input with no reset selection shall be 0. |
## Output selection requirements

Under [normal routing](#terms-used-in-the-output-selection-requirements), `MIO_OUTSEL_p` selects both the data and output enable for MIO pad `p` in the same cycle.
Every MIO pad can select 0, 1 or high-Z even if the top configuration restricts which peripherals can drive it.

Testpoints: `output_select`, `reset_state`.

### Terms used in the output selection requirements

| Term | Meaning |
| --- | --- |
| **Output data** | The value that the output driver of a pad receives: `mio_out_o[p]` for MIO pad `p`, `dio_out_o[d]` for DIO pad `d`. |
| **Output enable** | The control of the output driver of a pad: `mio_oe_o[p]` for MIO pad `p`, `dio_oe_o[d]` for DIO pad `d`. A value of 1 asks the pad wrapper to drive the pin, and [virtual open drain][theory-generic-pad-wrapper] can still release it. |
| **High-Z** | A pad is high-Z at the pinmux interface while its output enable is 0, whatever its output data. |
| **Normal routing** | Normal routing applies to an [awake](#terms-used-in-the-sleep-retention-requirements) MIO pad while its mux partition is powered and out of isolation. |
| **Permitted** | MIO pad `p` may select peripheral output `k` if that output's `pads` list is empty or includes `p`. If the list is nonempty and omits `p`, the selection is **restricted**. |

The primary applies sleep retention to the selected signals.


#### Output selection encoding

| `MIO_OUTSEL_p` set to            | MIO pad `p` selects   |
| ---                              | ---                   |
| 0                                | Constant 0            |
| 1                                | Constant 1            |
| 2                                | High-Z                |
| 3 + `k`                          | Peripheral output `k` |

### MIO pad outputs

These rules apply to MIO pads under [normal routing](#terms-used-in-the-output-selection-requirements).

| ID | Requirement |
| --- | --- |
| REQ_OUT_01a1 | While `MIO_OUTSEL_p` is 0, the output enable of MIO pad `p` shall be 1. |
| REQ_OUT_01a2 | While `MIO_OUTSEL_p` is 0, the output data of MIO pad `p` shall be 0. |
| REQ_OUT_01b1 | While `MIO_OUTSEL_p` is 1, the output enable of MIO pad `p` shall be 1. |
| REQ_OUT_01b2 | While `MIO_OUTSEL_p` is 1, the output data of MIO pad `p` shall be 1. |
| REQ_OUT_01c1 | While `MIO_OUTSEL_p` is 2, MIO pad `p` shall be [high-Z](#terms-used-in-the-output-selection-requirements) with output enable 0. |
| REQ_OUT_01c2 | While `MIO_OUTSEL_p` is 2, the output data of MIO pad `p` shall be 0. |
| REQ_OUT_01d1 | While `MIO_OUTSEL_p` is 3 + `k` and the selection is [permitted](#terms-used-in-the-output-selection-requirements), the output enable of MIO pad `p` shall equal that of peripheral output `k` (`periph_to_mio_oe_i[k]`). |
| REQ_OUT_01d2 | While `MIO_OUTSEL_p` is 3 + `k` and the selection is permitted, the output data of MIO pad `p` shall equal that of peripheral output `k` (`periph_to_mio_i[k]`). |

### DIO pad outputs

On the normal path, the primary routes data and output enable to the pad from the DIO lane while the pad is awake and from the [retention logic](#sleep-retention-requirements) while it is asleep.

| ID | Requirement |
| --- | --- |
| REQ_OUT_03a | While DIO pad `d` is awake and the primary is powered and out of isolation, the pad's output enable shall equal `periph_to_dio_oe_i[d]` at that partition. |
| REQ_OUT_03b | While DIO pad `d` is awake and the primary is powered and out of isolation, the pad's output data shall equal `periph_to_dio_i[d]` at that partition. |

### Post-reset output selection

The [top configuration][top-configuration] defines no MIO output reset selections, so every `MIO_OUTSEL_p` resets to the high-Z encoding.

During the [post-reset period](#post-reset-selection) of `MIO_OUTSEL_p`, these rules apply to MIO pads under [normal routing](#terms-used-in-the-output-selection-requirements).

| ID           | Requirement                                                                                      |
| ---          | ---                                                                                              |
| REQ_OUT_04b1 | MIO pad `p` with no reset selection shall be high-Z with output enable 0.                        |
| REQ_OUT_04b2 | The output data of MIO pad `p` with no reset selection shall be 0.                               |

## Pad attribute requirements

The settings available for attributes such as pull-up and drive strength depend on the pad type.
Software uses the field layout in [`MIO_PAD_ATTR`][register-mio-pad-attr] for MIO pads and the layout in [`DIO_PAD_ATTR`][register-dio-pad-attr] for DIO pads.

With [write any, read legal (WARL)][guide-pad-attributes] behavior, software can write any attribute value to either register while it is unlocked.
On read-back, the pinmux returns the stored value in supported bits and 0 in unsupported bits.

Testpoint: `pad_attr`.

### Terms used in the pad attribute requirements

| Term | Meaning |
| --- | --- |
| **Supported bit** | An attribute bit set in the read-back mask that the pinmux reads from `attr_warl_o` of the pad's `prim_pad_attr` instance ([pinmux_part_primary.sv][pinmux-part-primary]). The mask can enable single bits of `slew_rate` and `drive_strength`. |
| **Read-back** | The attribute value that software reads: the stored setting, masked by the supported bits. The attribute registers are [hardware-external][reggen-type-rw-hwext], so the pinmux stores the setting outside the register block. |
| **Reset value** | The entry of the pad in `mio_pad_attr_resvals` or `dio_pad_attr_resvals` of the [pinmux configuration][pinmux-configuration]. A field the entry omits resets to 0. |

`attr_warl_o` identifies the supported attribute bits for pads from both the [generic pad library][prim-pad-attr] and a target library.
The attribute requirements still apply while a pad is [asleep](#terms-used-in-the-sleep-retention-requirements) because sleep retention affects only output data and enable.

### Attribute outputs

The pinmux passes the supported settings from the [pad attribute registers][register-mio-pad-attr] to the pad wrapper.
For inversion and open-drain support by pad, see the [generic pad wrapper][theory-generic-pad-wrapper].

| Register field  | Meaning                                                            |
| ---             | ---                                                                |
| `virtual_od_en` | Enables virtual open drain.                                        |
| `od_en`         | Enables true open drain.                                           |
| `pull_en`       | Enables the pull resistor.                                         |
| `pull_select`   | Selects pull-down (0) or pull-up (1).                              |
| `keeper_en`     | Weakly holds the previous pad value when the output driver is off. |
| `schmitt_en`    | Enables the Schmitt trigger.                                       |
| `input_disable` | Disables the input driver.                                         |


| ID | Requirement |
| --- | --- |
| REQ_ATTR_01a | `mio_attr_o[p].invert` shall equal the [read-back](#terms-used-in-the-pad-attribute-requirements) of `MIO_PAD_ATTR_p.invert`. |
| REQ_ATTR_01b | `mio_attr_o[p].virt_od_en` shall equal the read-back of `MIO_PAD_ATTR_p.virtual_od_en`. |
| REQ_ATTR_01c | `mio_attr_o[p].pull_en` shall equal the read-back of `MIO_PAD_ATTR_p.pull_en`. |
| REQ_ATTR_01d | `mio_attr_o[p].pull_select` shall equal the read-back of `MIO_PAD_ATTR_p.pull_select`. |
| REQ_ATTR_01e | `mio_attr_o[p].keep_en` shall equal the read-back of `MIO_PAD_ATTR_p.keeper_en`. |
| REQ_ATTR_01f | `mio_attr_o[p].schmitt_en` shall equal the read-back of `MIO_PAD_ATTR_p.schmitt_en`. |
| REQ_ATTR_01g | `mio_attr_o[p].od_en` shall equal the read-back of `MIO_PAD_ATTR_p.od_en`. |
| REQ_ATTR_01h | `mio_attr_o[p].input_disable` shall equal the read-back of `MIO_PAD_ATTR_p.input_disable`. |
| REQ_ATTR_01i | `mio_attr_o[p].slew_rate` shall equal the read-back of `MIO_PAD_ATTR_p.slew_rate`. |
| REQ_ATTR_01j | `mio_attr_o[p].drive_strength` shall equal the read-back of `MIO_PAD_ATTR_p.drive_strength`. |
| REQ_ATTR_02a | `dio_attr_o[d].invert` shall equal the read-back of `DIO_PAD_ATTR_d.invert`. |
| REQ_ATTR_02b | `dio_attr_o[d].virt_od_en` shall equal the read-back of `DIO_PAD_ATTR_d.virtual_od_en`. |
| REQ_ATTR_02c | `dio_attr_o[d].pull_en` shall equal the read-back of `DIO_PAD_ATTR_d.pull_en`. |
| REQ_ATTR_02d | `dio_attr_o[d].pull_select` shall equal the read-back of `DIO_PAD_ATTR_d.pull_select`. |
| REQ_ATTR_02e | `dio_attr_o[d].keep_en` shall equal the read-back of `DIO_PAD_ATTR_d.keeper_en`. |
| REQ_ATTR_02f | `dio_attr_o[d].schmitt_en` shall equal the read-back of `DIO_PAD_ATTR_d.schmitt_en`. |
| REQ_ATTR_02g | `dio_attr_o[d].od_en` shall equal the read-back of `DIO_PAD_ATTR_d.od_en`. |
| REQ_ATTR_02h | `dio_attr_o[d].input_disable` shall equal the read-back of `DIO_PAD_ATTR_d.input_disable`. |
| REQ_ATTR_02i | `dio_attr_o[d].slew_rate` shall equal the read-back of `DIO_PAD_ATTR_d.slew_rate`. |
| REQ_ATTR_02j | `dio_attr_o[d].drive_strength` shall equal the read-back of `DIO_PAD_ATTR_d.drive_strength`. |

### Read-back

| ID | Requirement |
| --- | --- |
| REQ_ATTR_03a | A successful software read of a pad's attribute register shall return 0 in every unsupported bit. |
| REQ_ATTR_03b | A successful software read of a pad's attribute register shall return the configured reset value in supported bits during the [post-reset period](#post-reset-selection). After that period, the supported bits shall report the most recent [accepted write](#register-updates). |

### Reset value

| ID | Requirement |
| --- | --- |
| REQ_ATTR_04a | During the [post-reset period](#post-reset-selection) of a pad's attribute register, the pad's attribute output shall equal the configured reset value in every supported bit. |
| REQ_ATTR_04b | During the [post-reset period](#post-reset-selection) of a pad's attribute register, the pad's attribute output shall be 0 in every unsupported bit. |

## Sleep retention requirements

Each pad has a sleep enable (`MIO_PAD_SLEEP_EN_p` or `DIO_PAD_SLEEP_EN_d`) and a mode (`MIO_PAD_SLEEP_MODE_p` or `DIO_PAD_SLEEP_MODE_d`).
When the power manager signals [sleep entry](#terms-used-in-the-sleep-retention-requirements) on `sleep_en_i`, the mode selects output data and enable for each pad with sleep enabled.

An [accepted write](#register-updates) of 0 clears the [sleep status bit](#terms-used-in-the-sleep-retention-requirements) in the next cycle, even while the pad's sleep configuration is locked.
The retention logic then takes its output data and enable from output selection.

Testpoints: `sleep_retention`, `reset_state`.

### Terms used in the sleep retention requirements

| Term | Meaning |
| --- | --- |
| **Status bit** | The bit for a pad in the [sleep status registers][register]. An enabled sleep entry sets the bit in the next cycle. An [accepted write](#register-updates) of 0 clears it in the next cycle, even when both events occur together. |
| **Asleep**, **awake** | A pad is asleep while its status bit is 1 and awake while it is 0. |
| **Sleep entry** | A rising edge of `sleep_en_i` on `clk_i`. |
| **Enabled sleep entry** | A sleep entry while the pad's sleep enable is 1. |
| **Entry cycle** | For an asleep pad, the cycle of its most recent enabled sleep entry. |
| **Retention output** | The data and enable from the retention logic. They come from [output selection](#output-selection-requirements) while the pad is awake and from the retention registers ([Retention Logic][theory-retention-logic]) while it is asleep. |
| **Entry mode** | The sleep mode of an asleep pad in its entry cycle, which selects the retention output ([Sleep modes](#sleep-modes)). |
| **Retained** | A pad is retained while it is asleep. |

Use `MIO_PAD_SLEEP_STATUS` for an MIO pad and `DIO_PAD_SLEEP_STATUS` for a DIO pad.
With one register, the pad index is the bit index.
When the status registers have multiple banks, divide the pad index by 32 to select the bank.
The remainder is the bit index.

#### Sleep modes

The sleep mode is the `OUT` field of `MIO_PAD_SLEEP_MODE` or `DIO_PAD_SLEEP_MODE`.

| Entry mode     | Retention output while asleep                                                  |
| ---            | ---                                                                            |
| `Tie-Low` (0)  | Data 0, enable 1                                                               |
| `Tie-High` (1) | Data 1, enable 1                                                               |
| `High-Z` (2)   | Data 0, enable 0                                                               |
| `Keep` (3)     | Data and enable in the entry cycle from the retention output                   |

### Setting the status bit

| ID | Requirement |
| --- | --- |
| REQ_SLP_01 | At each [enabled sleep entry](#terms-used-in-the-sleep-retention-requirements) of a pad, its [status bit](#terms-used-in-the-sleep-retention-requirements) shall become 1 in the next cycle, unless an [accepted write](#register-updates) of 0 to the bit occurs in the same cycle ([REQ_SLP_06](#clearing-the-status-bit)). |
| REQ_SLP_02 | A status bit shall change from 0 to 1 only in the cycle after an enabled sleep entry of its pad. |

### Output while retained

These requirements hold while a pad is [retained](#terms-used-in-the-sleep-retention-requirements).

| ID | Requirement |
| --- | --- |
| REQ_SLP_03a1 | With [entry mode](#terms-used-in-the-sleep-retention-requirements) `Tie-Low`, the pad's [output enable](#terms-used-in-the-output-selection-requirements) shall be 1. |
| REQ_SLP_03a2 | With entry mode `Tie-Low`, the pad's [output data](#terms-used-in-the-output-selection-requirements) shall be 0. |
| REQ_SLP_03b1 | With entry mode `Tie-High`, the pad's output enable shall be 1. |
| REQ_SLP_03b2 | With entry mode `Tie-High`, the pad's output data shall be 1. |
| REQ_SLP_03c1 | With entry mode `High-Z`, the pad's output enable shall be 0. |
| REQ_SLP_03c2 | With entry mode `High-Z`, the pad's output data shall be 0. |
| REQ_SLP_03d1 | With entry mode `Keep`, the pad's output enable shall equal that of the [retention output](#terms-used-in-the-sleep-retention-requirements) in the [entry cycle](#terms-used-in-the-sleep-retention-requirements). |
| REQ_SLP_03d2 | With entry mode `Keep`, the pad's output data shall equal that of the retention output in the entry cycle. |

### Clearing the status bit

| ID | Requirement |
| --- | --- |
| REQ_SLP_05a | A [status bit](#terms-used-in-the-sleep-retention-requirements) that is 1 shall stay 1 until an [accepted write](#register-updates) of 0 to it or a reset that asserts `rst_ni`, regardless of `sleep_en_i` and of the pad's sleep enable. |
| REQ_SLP_05b | An accepted write of 0 to a status bit shall make the bit 0 in the next cycle. |
| REQ_SLP_06 | If an accepted write of 0 to a pad's status bit occurs in the cycle of its enabled sleep entry, the bit shall be 0 in the next cycle. |

### Sleep mode writes while retained

| ID | Requirement |
| --- | --- |
| REQ_SLP_07a | While a pad stays retained, a [software write](#register-updates) to its sleep mode shall not change its [output enable](#terms-used-in-the-output-selection-requirements) before the `clk_i` cycle after its next [enabled sleep entry](#terms-used-in-the-sleep-retention-requirements). |
| REQ_SLP_07b | While a pad stays retained, a [software write](#register-updates) to its sleep mode shall not change its [output data](#terms-used-in-the-output-selection-requirements) before the `clk_i` cycle after its next [enabled sleep entry](#terms-used-in-the-sleep-retention-requirements). |

## Register block and bus requirements

Software reads and writes the primary partition's registers through one TL-UL device interface (`tl_i`, `tl_o`).
To implement [`BUS.INTEGRITY`](#security-countermeasures) from the [register description][register-description], the register block checks the integrity codes on incoming commands and data and adds codes to its responses.
"TileLink 1.9.3" refers to the SiFive TileLink Specification, version 1.9.3.

Testpoints: `register_block`, `tlul_bus`, `alert`, `reset_state`, `sleep_retention`, `wakeup_cause`, `wakeup_sync`.
The `sleep_retention`, `wakeup_cause` and `wakeup_sync` testpoints also check register updates.

### Register updates

| Term | Meaning |
| --- | --- |
| **Software write** | A write that arrives through TL-UL. |
| **Hardware write** | A write that comes from the pinmux logic. Software and hardware writes can both update `WKUP_CAUSE`. |
| **Accepted write** | A software write is accepted on the TL-UL A-channel handshake if the target register is [unlocked](#terms-used-in-the-register-lock-requirements) on that edge and the matching response reports no error. |

A software write changes a register or starts an alert test only if it is an accepted write.

### Terms used in the register block and bus requirements

| Term | Meaning |
| --- | --- |
| **Failed request** | A request whose command or data integrity code differs from the recomputed code. The command code covers `a_user.instr_type`, `a_address`, `a_opcode` and `a_mask`. The data code covers `a_data`, even on reads (*RTL*). |
| **Alert event** | One full handshake between the alert sender on `alert_tx_o` and the alert handler, which acknowledges on the pair (`ack_p`, `ack_n`) of `alert_rx_i`. The handler sends pings on the other pair (`ping_p`, `ping_n`) of that port. |
| **Idle** | The alert sender is idle outside a handshake and its two `clk_i` pause cycles. |
| **Alert testing** | Enabled after each reset that asserts `rst_ni`. An [accepted write](#register-updates) of 0 to `ALERT_TEST.regwen` disables it until the next such reset. |
| **Alert test** | An accepted write of 1 to `ALERT_TEST.fatal_fault` while alert testing is enabled. |
| **Pending alert test** | An alert test becomes pending in the next cycle unless it arrives in the final cycle of a handshake for a fatal alert or alert test. It stays pending until such a handshake completes or `rst_ni` asserts. A pending test survives completion of a ping response. |
| **Fatal alert** | A fatal alert is pending from the cycle that follows its cause until the next reset that asserts `rst_ni`. A failed request or the register block's write-enable error (`reg_we_err`) causes a fatal alert. |

The alert time bound runs from the event that causes the alert through completion of the handshake.
It includes the time to synchronize the alert and acknowledgment pairs ([prim_alert_sender.sv][prim-alert-sender]).

### Register fields

| ID | Requirement |
| --- | --- |
| REQ_REG_01a | After a reset that asserts `rst_ni` and `rst_aon_ni`, each stored register field shall equal its reset value in the register description. |
| REQ_REG_01b1 | Each stored register field targeted by an [accepted write](#register-updates) shall take the value its access type specifies for that write when no [hardware write](#register-updates) targets the field in the same cycle. |
| REQ_REG_01b2 | An [accepted write](#register-updates) to a field with an [AON copy](#terms-used-in-the-wakeup-requirements) shall reach the copy within a bounded number of `clk_aon_i` cycles. This bound applies while both clocks run and neither `rst_ni` nor `rst_aon_ni` interrupts the transfer. |
| REQ_REG_01b3 | When an [accepted write](#register-updates) reaches a field's [AON copy](#terms-used-in-the-wakeup-requirements), the copy's value on that edge shall follow the field's access type and its update priority for a simultaneous [hardware write](#register-updates). |
| REQ_REG_01b4 | When an [accepted write](#register-updates) and a [hardware write](#register-updates) reach the same stored field on the same update edge, the field shall take the value set by its access type and update priority. For a field with an [AON copy](#terms-used-in-the-wakeup-requirements), the update edge is the edge on which both writes reach the AON copy. |
| REQ_REG_01c | A successful software read shall return the value specified by each field's access type. |
| REQ_REG_01d | While the primary's `rst_ni` stays deasserted, each stored field in its `clk_i` domain shall keep its value when `rst_aon_ni` asserts, unless an accepted write or a hardware write changes the field. |
|  | The [detector enable, configuration and threshold registers](#terms-used-in-the-wakeup-requirements) and `WKUP_CAUSE` have AON copies. `WKUP_DETECTOR_PADSEL_w` and the other registers use `clk_i`. |

### TL-UL responses

| ID | Requirement |
| --- | --- |
| REQ_BUS_01a | The pinmux shall answer each request that completes its A-channel handshake (`a_valid` and `a_ready` both 1) with exactly one response. |
| REQ_BUS_01c | Every response to a request that completed its A-channel handshake shall follow the TL-UL device rules. |
| REQ_BUS_01d | Every response to a request that completed its A-channel handshake shall carry the source ID of that request. |
| REQ_BUS_02a *(RTL)* | A request shall receive an error response only if it is a [failed request](#terms-used-in-the-register-block-and-bus-requirements) or meets one of the [error conditions](#error-conditions). |
| REQ_BUS_02b *(RTL)* | For a `PutPartialData` request with a noncontiguous byte mask, the pinmux shall return a successful response if the mask covers the target register's required byte lanes, the request passes its integrity checks, and none of the [error conditions](#error-conditions) applies. |
| REQ_BUS_03a | Every response shall carry the integrity code of its opcode, size and error bit in `d_user.rsp_intg`, computed with the TL-UL response integrity function. |
| REQ_BUS_03b | Every response shall carry the integrity code of its data in `d_user.data_intg`, computed with the TL-UL data integrity function. |
| REQ_BUS_04 | A failed request that completes its A-channel handshake shall receive an error response. |
| REQ_BUS_05 | A write that is a [failed request](#terms-used-in-the-register-block-and-bus-requirements) shall cause no software update of any register. |

### Fatal alert

| ID | Requirement |
| --- | --- |
| REQ_BUS_06a *(RTL)* | Under the [alert handshake assumptions][environment-assumptions] while `rst_ni` stays deasserted, a [failed request](#terms-used-in-the-register-block-and-bus-requirements) shall cause a `fatal_fault` [alert event](#terms-used-in-the-register-block-and-bus-requirements) on `alert_tx_o` within a bounded number of `clk_i` cycles. The bound starts in the request's first cycle with `a_valid` at 1, even if its A-channel handshake never completes. |
| REQ_BUS_06b | The pinmux shall repeat the `fatal_fault` [alert event](#terms-used-in-the-register-block-and-bus-requirements) caused by a [failed request](#terms-used-in-the-register-block-and-bus-requirements) until `rst_ni` is asserted. |
| REQ_BUS_07a1 | While `rst_ni` stays deasserted, the sender shall respond to each [alert test](#terms-used-in-the-register-block-and-bus-requirements) received while [idle](#terms-used-in-the-register-block-and-bus-requirements) with an alert event on `alert_tx_o` within a bounded number of `clk_i` cycles. |
| REQ_BUS_07a2 | From the last reset that asserts `rst_ni`, the number of alert events caused by alert tests shall never exceed the number of alert tests. |
| REQ_BUS_07b | While [alert testing](#terms-used-in-the-register-block-and-bus-requirements) is disabled, a software write of 1 to `ALERT_TEST.fatal_fault` that is not a [failed request](#terms-used-in-the-register-block-and-bus-requirements) shall cause no alert event. |
| REQ_BUS_08 | While `rst_ni` stays deasserted, the pinmux shall answer each ping on `alert_rx_i` with exactly one alert event on `alert_tx_o` within a bounded number of `clk_i` cycles, unless the alert sender gives a new or [pending](#terms-used-in-the-register-block-and-bus-requirements) fatal alert or alert test priority over that ping. |
| REQ_BUS_09 | The pinmux shall send an alert event on `alert_tx_o` only in response to a failed request, an alert test, a ping from the alert handler or the register block's write-enable error `reg_we_err`. |

### Error conditions

These rules apply after a request passes its [integrity checks](#terms-used-in-the-register-block-and-bus-requirements) and completes its A-channel handshake.
An invalid operation, address, size, byte mask or instruction type can still cause an error response.

The register block decodes `BlockAw` address bits, with the low two selecting byte lanes.
[pinmux_reg_pkg.sv][pinmux-reg-pkg] defines `BlockAw` and the register offsets.

| ID | Requirement |
| --- | --- |
| REQ_BUS_10a | A request whose `a_opcode` is neither a read (`Get`) nor a write (`PutFullData` or `PutPartialData`) shall receive an error response. |
| REQ_BUS_10b1 | The pinmux shall report an error if `a_size` is greater than 2 or if `a_address` is misaligned for a transfer of 2 to the power of `a_size` bytes. |
| REQ_BUS_10b2 | A request shall receive an error response when a bit in `a_mask` is set for a byte that the address and size do not select. |
| REQ_BUS_10b3 | A `PutFullData` request shall receive an error response when a bit in `a_mask` is 0 for a byte selected by the address and size. |
| REQ_BUS_10c | A write of 8 or 16 bits to an address that is not aligned to a four-byte word shall receive an error response. |
| REQ_BUS_10d *(RTL)* | A write shall receive an error response if any `a_mask` bit is 0 from byte 0 through the byte that contains the target register's highest field bit. |
| REQ_BUS_10e | A request whose address bits [`BlockAw` − 1:2] select a word at which no register is mapped shall receive an error response. |
| REQ_BUS_10f *(RTL)* | A request whose `a_user.instr_type` is not [`MuBi4False`](#life-cycle-control-values), the value for a data read or write, shall receive an error response. |
| REQ_BUS_10g | The register block shall select the register word from address bits [`BlockAw` − 1:2], regardless of the higher address bits. |

### Writes with an error response

| ID | Requirement |
| --- | --- |
| REQ_BUS_11 | A write that is not a [failed request](#terms-used-in-the-register-block-and-bus-requirements) and receives an error response shall cause no software update of any register. |

## Register lock requirements

Software blocks further writes to a protected configuration register by clearing its register write enable (REGWEN).
The primary clocks each REGWEN with [`clk_i`](#clock-and-reset-domains) and resets it with `rst_ni`.

Testpoints: `register_block`, `regwen`, `reset_state`.

### Terms used in the register lock requirements

| Term | Meaning |
| --- | --- |
| **REGWEN** | The `*_REGWEN` register that protects a register. `WKUP_CAUSE` has no REGWEN. The separate `regwen` field in `ALERT_TEST` controls [alert testing](#terms-used-in-the-register-block-and-bus-requirements). |
| **Unlocked**, **locked down** | A register is locked down while the `EN` bit of its REGWEN is 0, and unlocked otherwise or if it has no REGWEN. |

#### Protected registers

| REGWEN | Protects |
| --- | --- |
| `MIO_PERIPH_INSEL_REGWEN_n` | `MIO_PERIPH_INSEL_n` |
| `MIO_OUTSEL_REGWEN_p` | `MIO_OUTSEL_p` |
| `MIO_PAD_ATTR_REGWEN_p`, `DIO_PAD_ATTR_REGWEN_d` | The attribute register of the pad |
| `MIO_PAD_SLEEP_REGWEN_p`, `DIO_PAD_SLEEP_REGWEN_d` | The sleep enable and sleep mode of the pad |
| `WKUP_DETECTOR_REGWEN_w` | `WKUP_DETECTOR_EN_w`, `WKUP_DETECTOR_w`, `WKUP_DETECTOR_CNT_TH_w`, `WKUP_DETECTOR_PADSEL_w` |

### REGWENs

| ID | Requirement |
| --- | --- |
| REQ_LOCK_01a | After a reset that asserts `rst_ni`, the `EN` bit of every REGWEN shall be 1. |
| REQ_LOCK_01b | An [accepted write](#register-updates) of 0 to a REGWEN's `EN` bit shall lock down its protected registers until the next reset that asserts `rst_ni`. |
| REQ_LOCK_01c | A [software write](#register-updates) of 1 to a REGWEN whose `EN` bit is 0 shall leave that bit at 0. |

### Locked-down registers

| ID | Requirement |
| --- | --- |
| REQ_LOCK_02 | A [software write](#register-updates) shall leave its target register unchanged while that register is [locked down](#terms-used-in-the-register-lock-requirements). |
| REQ_LOCK_03a | While a pad's attribute register is locked down, its attribute output shall stay constant despite [software writes](#register-updates) to the register. |
| REQ_LOCK_03b | While a pad's attribute register is locked down, its [read-back](#terms-used-in-the-pad-attribute-requirements) shall stay constant regardless of [software writes](#register-updates) to that register. |

## Wakeup detector requirements

Each of the `NWkupDetect` detectors watches a pad input or a constant through a synchronizer and an optional filter.
While enabled, a detector writes 1 to its [cause bit](#terms-used-in-the-wakeup-requirements) on the programmed edge or after the programmed level holds for the required number of cycles.

The detectors count in `clk_aon_i` cycles and use `rst_aon_ni` for reset.
They read `WKUP_DETECTOR_PADSEL` directly from the `clk_i` domain and use [AON copies](#terms-used-in-the-wakeup-requirements) of the enable, configuration, threshold and cause registers.

Sampling and detection rules apply from reset release.
The [checker timing][checker-timing] allows startup time for watched-pad comparisons.

Testpoints: `wakeup_detect`, `wakeup_cause`, `wakeup_sync`.

### Terms used in the wakeup requirements

| Term | Meaning |
| --- | --- |
| **Wakeup-capable pad** | An MIO pad or DIO channel marked as capable in `mio_pad_wakeup` or `dio_pad_wakeup` in the [pinmux configuration][pinmux-configuration]. |
| **Watched signal** | The pad input or constant selected by `MIODIO` and `PADSEL`. The signal is constant 0 as specified by [REQ_WKUP_03](#the-watched-signal). |
| **Forwarded value** | The value the pattern matcher receives. It comes from the filter when `FILTER` is on and from the two-flop synchronizer when `FILTER` is off ([pinmux_wkup.sv][pinmux-wkup], `.AsyncOn(1)`). |
| **Enabled cycle** | A cycle in which the AON copy of the detector's enable is 1. |
| **Detection conditions** | The detector's AON enable is 1. The AON copies of `MODE` and `CNT_TH` remain at the values they held when that enable became 1. These requirements also apply while `clk_i` is stopped and regardless of `sleep_en_i`. The plan [assumes][environment-assumptions] that software disables a detector before it changes `MODE` or `CNT_TH`. |
| **Cause bit** | Detector `w` uses bit `w` of `WKUP_CAUSE`. A **software clear** is an [accepted write](#register-updates) of 0 to it. |
| **Detector registers with AON copies** | `WKUP_DETECTOR_EN_w`, `WKUP_DETECTOR_w` and `WKUP_DETECTOR_CNT_TH_w`, which `WKUP_DETECTOR_REGWEN_w` [protects](#protected-registers). |
| **AON copy** | The detectors and wakeup request logic use the `clk_aon_i` copy of a detector register or of `WKUP_CAUSE`. Software reads the `clk_i` copies. |

#### Detector fields

The fields belong to [`WKUP_DETECTOR`][register-wkup-detector] and [`WKUP_DETECTOR_CNT_TH`][register-wkup-detector-cnt-th].

| Field | Value | Meaning |
| --- | --- | --- |
| `MIODIO` | `MIO` (0) | `WKUP_DETECTOR_PADSEL.SEL` (`PADSEL`) selects constant 0 (0), constant 1 (1) or MIO pad `p` (2 + `p`). |
| `MIODIO` | `DIO` (1) | `PADSEL` = `d` selects DIO pad `d`. |
| `MODE` | `Posedge` (0), `Negedge` (1), `Edge` (2) | Detect a rise, a fall, or either edge of the forwarded value, respectively. |
| `MODE` | `TimedHigh` (3), `TimedLow` (4) | Detect a forwarded value of 1 or 0, respectively, held for `CNT_TH` enabled cycles. With `CNT_TH` at least 1 and the [detection conditions](#terms-used-in-the-wakeup-requirements) met, the detector makes the [hardware write](#register-updates) in the cycle when the registered count reaches `CNT_TH`. For `CNT_TH` = 0, see [REQ_WKUP_22](#the-timed-modes). |
| `FILTER` | off (0), on (1) | Setting `FILTER` to 0 bypasses the filter. With `FILTER` set to 1, the filter passes a new value only after four consecutive equal samples. |
| `WKUP_DETECTOR_CNT_TH.TH` (`CNT_TH`) | 0 to 255 | A threshold of 8 bits (`WkupCntWidth`), measured in enabled cycles. |

### The watched signal

| ID | Requirement |
| --- | --- |
| REQ_WKUP_01a | Detector `w` shall watch [wakeup-capable](#terms-used-in-the-wakeup-requirements) MIO pad `p` when `MIODIO` is `MIO` and `PADSEL` is 2 + `p`, regardless of `sleep_en_i`. |
| REQ_WKUP_01b | With `MIODIO` set to `MIO`, detector `w` shall watch constant 0 for `PADSEL` = 0 and constant 1 for `PADSEL` = 1. |
| REQ_WKUP_02 | Detector `w` shall watch [wakeup-capable](#terms-used-in-the-wakeup-requirements) DIO channel `d` when `MIODIO` is `DIO` and `PADSEL` is `d`, regardless of `sleep_en_i`. |
| REQ_WKUP_03 | Detector `w` shall watch constant 0 if `PADSEL` is greater than `NMioPads` + 1 in `MIO` mode or at least `NDioPads` in `DIO` mode, as selected by `MIODIO`. |


### The forwarded value

| ID | Requirement |
| --- | --- |
| REQ_WKUP_04 *(RTL)* | While the [AON copy](#terms-used-in-the-wakeup-requirements) of `FILTER` is off, detector `w` shall forward its [watched signal](#terms-used-in-the-wakeup-requirements) with a fixed, bounded delay in `clk_aon_i` cycles. The [forwarded value](#terms-used-in-the-wakeup-requirements) shall follow this rule within a bounded number of `clk_aon_i` cycles after `rst_aon_ni` is deasserted. |
| REQ_WKUP_05a | When the [AON copy](#terms-used-in-the-wakeup-requirements) of `FILTER` turns on, detector `w` shall forward the stored filter value. |
| REQ_WKUP_05b | While the [AON copy](#terms-used-in-the-wakeup-requirements) of `FILTER` remains on, detector `w` shall forward a new level when four consecutive synchronized samples agree on it. Until then it shall keep forwarding its current level. |
| REQ_WKUP_05d *(RTL)* | Detector `w` shall store 0 in the filter after `rst_aon_ni` is asserted. It shall store the synchronized watched value when four consecutive samples agree. |
| REQ_WKUP_13a | In each [enabled cycle](#terms-used-in-the-wakeup-requirements), detector `w` shall feed its pattern matcher from the filter when the AON copy of `FILTER` is on and from the two-flop synchronizer when it is off. |
| REQ_WKUP_13b *(RTL)* | Detector `w`'s synchronizer and filter shall sample on every `clk_aon_i` cycle outside reset, even while the detector is disabled. |
| REQ_WKUP_13c *(RTL)* | With `rst_aon_ni` deasserted, detector `w` shall store the forwarded value at each rising edge of `clk_aon_i`, even while disabled. In the [edge modes](#the-edge-modes), it shall count a change from the last disabled cycle to the first enabled cycle as a rise or fall if AON reset stays deasserted across both cycles. |

### The edge modes

| ID | Requirement |
| --- | --- |
| REQ_WKUP_06 | With `MODE` set to `Posedge` and the [detection conditions](#terms-used-in-the-wakeup-requirements) met, detector `w` shall [write](#register-updates) 1 to its cause bit once per rise of its forwarded value, and at no other time. It shall make the hardware write within a bounded number of `clk_aon_i` cycles after the rise. |
| REQ_WKUP_07 | With `MODE` set to `Negedge` and the [detection conditions](#terms-used-in-the-wakeup-requirements) met, detector `w` shall [write](#register-updates) 1 to its cause bit once per fall of its forwarded value, and at no other time. It shall make the hardware write within a bounded number of `clk_aon_i` cycles after the fall. |
| REQ_WKUP_08 | With `MODE` set to `Edge` and the [detection conditions](#terms-used-in-the-wakeup-requirements) met, detector `w` shall [write](#register-updates) 1 to its cause bit once per change of its forwarded value, and at no other time. It shall make the hardware write within a bounded number of `clk_aon_i` cycles after the change. |
| REQ_WKUP_11 | Detector `w` shall use `Posedge` behavior for undefined `MODE` values (5, 6 or 7). |

### The timed modes

Under the [detection conditions](#terms-used-in-the-wakeup-requirements), a `TimedLow` detector with a positive threshold can set its cause bit once the forwarded value stays low for `CNT_TH` consecutive enabled cycles.

| ID | Requirement |
| --- | --- |
| REQ_WKUP_09a *(RTL)* | With `MODE` set to `TimedHigh` and `CNT_TH` at least 1, detector `w` shall make exactly one [hardware write](#register-updates) of 1 to its cause bit in the cycle after each completed run of `CNT_TH` consecutive [enabled cycles](#terms-used-in-the-wakeup-requirements) with a forwarded value of 1, and at no other time. This rule applies while the [detection conditions](#terms-used-in-the-wakeup-requirements) hold and `rst_aon_ni` stays deasserted through the write edge. |
|  | A change in the forwarded value during the write cycle shall leave the write in force. |
| REQ_WKUP_09d *(RTL)* | Under the [detection conditions](#terms-used-in-the-wakeup-requirements) with `MODE` set to `TimedHigh` and `CNT_TH` at least 1, the detector shall restart the count at 0 after each [hardware write](#register-updates) to the cause bit. The next run shall start after the write cycle. |
| REQ_WKUP_10a *(RTL)* | With `MODE` set to `TimedLow` and `CNT_TH` at least 1, detector `w` shall make exactly one [hardware write](#register-updates) of 1 to its cause bit in the cycle after each completed run of `CNT_TH` consecutive [enabled cycles](#terms-used-in-the-wakeup-requirements) with a forwarded value of 0, and at no other time. This rule applies while the [detection conditions](#terms-used-in-the-wakeup-requirements) hold and `rst_aon_ni` stays deasserted through the write edge. |
|  | A change in the forwarded value during the write cycle shall leave the write in force. |
| REQ_WKUP_10d *(RTL)* | Under the [detection conditions](#terms-used-in-the-wakeup-requirements) with `MODE` set to `TimedLow` and `CNT_TH` at least 1, the detector shall restart the count at 0 after each [hardware write](#register-updates) to the cause bit. The next run shall start after the write cycle. |
| REQ_WKUP_22 *(RTL)* | With `CNT_TH` set to 0 and `MODE` set to `TimedHigh` or `TimedLow`, detector `w` shall make a [hardware write](#register-updates) of 1 to its cause bit every cycle while the detection conditions hold, regardless of the forwarded value. |

### The enable

| ID          | Requirement                                                                                      |
| ---         | ---                                                                                              |
| REQ_WKUP_12 | Detector `w` shall make no [hardware writes](#register-updates) to its cause bit while disabled. |

### The cause bit

The cause bit follows the same rules regardless of detector mode, enable, watched signal or `sleep_en_i`.

| ID | Requirement |
| --- | --- |
| REQ_WKUP_14 | A [hardware write](#register-updates) of 1 from detector `w` shall set its [cause bit](#terms-used-in-the-wakeup-requirements) in the [AON copy](#terms-used-in-the-wakeup-requirements) of `WKUP_CAUSE` at the next `clk_aon_i` edge, unless a [software clear](#terms-used-in-the-wakeup-requirements) of the same bit reaches AON at that edge ([REQ_WKUP_17](#the-cause-bit)). |
|  | The cause bit shall become 1 at no other time. |
| REQ_WKUP_16a | A set cause bit shall stay set until a software clear reaches the bit in the AON copy of `WKUP_CAUSE` or `rst_aon_ni` is asserted. |
| REQ_WKUP_16b1 | A [software clear](#terms-used-in-the-wakeup-requirements) shall leave its [cause bit](#terms-used-in-the-wakeup-requirements) at 0 after the `clk_aon_i` edge on which it reaches the [AON copy](#terms-used-in-the-wakeup-requirements) of `WKUP_CAUSE`. |
| REQ_WKUP_16b2 | Asserting `rst_aon_ni` shall clear the [cause bit](#terms-used-in-the-wakeup-requirements) in the [AON copy](#terms-used-in-the-wakeup-requirements) of `WKUP_CAUSE`. |
| REQ_WKUP_17 | When a [hardware write](#register-updates) of 1 and a software clear of the same cause bit reach the AON copy of `WKUP_CAUSE` at the same `clk_aon_i` edge, the software clear shall win and the cause bit shall be 0 after the edge. |

### The wakeup request

| ID | Requirement |
| --- | --- |
| REQ_WKUP_18 | `pin_wkup_req_o` shall be high exactly while any cause bit in the AON copy of `WKUP_CAUSE` is set, regardless of detector state or `sleep_en_i`. |

### The AON copies

An enabled detector can keep watching its selected signal while `clk_i` is stopped.
Writes need both `clk_i` and `clk_aon_i` to cross into AON, so the [register transfer checks][clocks] keep both clocks running.
The [plan][out-of-scope] excludes stopped-clock runs.

For a wakeup register with an AON copy, a later access to the same register waits for a pending write to complete in AON.
Software can [read back `WKUP_CAUSE`][guide-wakeup-features] to check that the cause bit is 0.

| ID | Requirement |
| --- | --- |
| REQ_WKUP_19a1 | An [accepted write](#register-updates) to a detector's enable, configuration or threshold register shall reach its [AON copy](#terms-used-in-the-wakeup-requirements) within a bounded number of `clk_aon_i` cycles while both clocks run and neither `rst_ni` nor `rst_aon_ni` interrupts the transfer. |
| REQ_WKUP_19a2 | The [AON copy](#terms-used-in-the-wakeup-requirements) of a detector's enable, configuration or threshold register shall change only when an [accepted write](#register-updates) to that register reaches it or when `rst_aon_ni` resets it. |
| REQ_WKUP_19b1 | Each [software clear](#terms-used-in-the-wakeup-requirements) of a [cause bit](#terms-used-in-the-wakeup-requirements) shall reach the [AON copy](#terms-used-in-the-wakeup-requirements) of `WKUP_CAUSE` within a bounded number of `clk_aon_i` cycles while both clocks run and `rst_ni` and `rst_aon_ni` stay deasserted. |
| REQ_WKUP_19b2 | A [cause bit](#terms-used-in-the-wakeup-requirements) in the [AON copy](#terms-used-in-the-wakeup-requirements) of `WKUP_CAUSE` shall be cleared from the `clk_i` domain only by a [software clear](#terms-used-in-the-wakeup-requirements) of that bit. |
| REQ_WKUP_20 | If the register block accepts a write to `WKUP_DETECTOR_w` or `WKUP_DETECTOR_CNT_TH_w` before it accepts a write to `WKUP_DETECTOR_EN_w`, the earlier write shall reach its AON copy by the time the enable write reaches its own AON copy. |

## Life cycle control values

| Term | Meaning |
| --- | --- |
| **`MuBi4True`**, **`MuBi4False`** | The `prim_mubi_pkg` encodings `4'b0110` and `4'b1001`, respectively. Other multi-bit controls such as `scanmode_i` use these values. |

## Security countermeasures

The [pinmux specification][register-description] declares the countermeasures in the table.

| Countermeasure | Requirements |
| --- | --- |
| `BUS.INTEGRITY` | [REQ_BUS_03a](#tl-ul-responses), [REQ_BUS_03b](#tl-ul-responses), [REQ_BUS_04](#tl-ul-responses), [REQ_BUS_05](#tl-ul-responses), [REQ_BUS_06a](#fatal-alert), [REQ_BUS_06b](#fatal-alert) |

## Sources of each requirement

Each feature lists its sources by register field, document or RTL.
The requirement numbers in each table link to the subsections where those requirements are stated.

### Input selection sources

The numbers are the `REQ_IN_` requirements.

**Register fields**

| Field | Requirements |
| --- | --- |
| [`MIO_PERIPH_INSEL.IN`][register-mio-periph-insel]: "0: tie constantly to zero" | [01](#constant-and-pad-selections) |
| [`MIO_PERIPH_INSEL.IN`][register-mio-periph-insel]: "1: tie constantly to 1" | [02](#constant-and-pad-selections) |
| [`MIO_PERIPH_INSEL.IN`][register-mio-periph-insel]: ">=2: MIO pads (i.e., add 2 to the native MIO pad index)" | [03a](#constant-and-pad-selections) |
| [`MIO_PERIPH_INSEL.IN`][register-mio-periph-insel] | [06c](#post-reset-selection) |

**Documents**

| Section | Requirements |
| --- | --- |
| [Muxing Matrix][theory-muxing-matrix]: "the top-level configuration can restrict which pads a peripheral input can select" | [03a](#constant-and-pad-selections) |
| [pinmux configuration][pinmux-configuration]: `mio_periph_ins` | [03a](#constant-and-pad-selections) |
| [Pinmux Configuration][guide-pinmux-configuration]: "all MIO peripheral inputs are tied off to 0, unless the top-level defines a different reset muxing for a pad / signal" | [06c](#post-reset-selection) |
| [MIO and DIO Signal Categories][theory-mio-and-dio-signal-categories] | [06c](#post-reset-selection) |
| [top configuration][top-configuration]: `pinmux` | [06c](#post-reset-selection) |
| [MIO and DIO Signal Categories][theory-mio-and-dio-signal-categories]: DIO signals "bypass the `pinmux` matrix" | [05](#dio-inputs) |

**RTL**

| File and line | Requirements |
| --- | --- |
| In [the primary][pinmux-part-primary], the `AlignedMioInMuxSize` cast fills unused inputs with 0. | [04](#inputs-forced-to-zero) |
| [The primary][pinmux-part-primary] forwards its fixed-pad inputs to `dio_to_periph_o`. | [05](#dio-inputs) |

### Output selection sources

The numbers are the `REQ_OUT_` requirements.

**Register fields**

| Field | Requirements |
| --- | --- |
| [`MIO_OUTSEL.OUT`][register-mio-outsel]: "0: tie constantly to zero" | [01a1](#mio-pad-outputs), [01a2](#mio-pad-outputs) |
| [`MIO_OUTSEL.OUT`][register-mio-outsel]: "1: tie constantly to 1" | [01b1](#mio-pad-outputs), [01b2](#mio-pad-outputs) |
| [`MIO_OUTSEL.OUT`][register-mio-outsel]: "2: high-Z" | [01c1](#mio-pad-outputs), [01c2](#mio-pad-outputs) |
| [`MIO_OUTSEL.OUT`][register-mio-outsel]: ">=3: peripheral outputs" | [01d1](#mio-pad-outputs), [01d2](#mio-pad-outputs) |
| [`MIO_OUTSEL.OUT`][register-mio-outsel], "OUT reset" `0x2` in the Instances table | [04b1](#post-reset-output-selection), [04b2](#post-reset-output-selection) |

**Documents**

| Section | Requirements |
| --- | --- |
| [Muxing Matrix][theory-muxing-matrix]: "which peripheral outputs a pad can select" | [01d1](#mio-pad-outputs), [01d2](#mio-pad-outputs) |
| [MIO and DIO Signal Categories][theory-mio-and-dio-signal-categories]: DIO signals "bypass the `pinmux` matrix" | [03a](#dio-pad-outputs), [03b](#dio-pad-outputs) |
| [Pinmux Configuration][guide-pinmux-configuration]: "unless the top-level defines a different reset muxing for a pad / signal" | [04b1](#post-reset-output-selection), [04b2](#post-reset-output-selection) |

**RTL**

| File and line | Requirements |
| --- | --- |
| Each output mux in [the primary][pinmux-part-primary] sets input 2 to data 0 and enable 0. | [01c2](#mio-pad-outputs), [04b2](#post-reset-output-selection) |
| The [primary][pinmux-part-primary] uses its local DIO data and output enables for the DIO pads routed in that partition. | [03a](#dio-pad-outputs), [03b](#dio-pad-outputs) |

### Pad attributes sources

The numbers are the `REQ_ATTR_` requirements.

**Register fields**

| Field | Requirements |
| --- | --- |
| [`MIO_PAD_ATTR`][register-mio-pad-attr], field `invert` | [01a](#attribute-outputs) |
| [`MIO_PAD_ATTR`][register-mio-pad-attr], field `virtual_od_en` | [01b](#attribute-outputs) |
| [`MIO_PAD_ATTR`][register-mio-pad-attr], field `pull_en` | [01c](#attribute-outputs) |
| [`MIO_PAD_ATTR`][register-mio-pad-attr], field `pull_select` | [01d](#attribute-outputs) |
| [`MIO_PAD_ATTR`][register-mio-pad-attr], field `keeper_en` | [01e](#attribute-outputs) |
| [`MIO_PAD_ATTR`][register-mio-pad-attr], field `schmitt_en` | [01f](#attribute-outputs) |
| [`MIO_PAD_ATTR`][register-mio-pad-attr], field `od_en` | [01g](#attribute-outputs) |
| [`MIO_PAD_ATTR`][register-mio-pad-attr], field `input_disable` | [01h](#attribute-outputs) |
| [`MIO_PAD_ATTR`][register-mio-pad-attr], field `slew_rate` | [01i](#attribute-outputs) |
| [`MIO_PAD_ATTR`][register-mio-pad-attr], field `drive_strength` | [01j](#attribute-outputs) |
| [`DIO_PAD_ATTR`][register-dio-pad-attr], field `invert` | [02a](#attribute-outputs) |
| [`DIO_PAD_ATTR`][register-dio-pad-attr], field `virtual_od_en` | [02b](#attribute-outputs) |
| [`DIO_PAD_ATTR`][register-dio-pad-attr], field `pull_en` | [02c](#attribute-outputs) |
| [`DIO_PAD_ATTR`][register-dio-pad-attr], field `pull_select` | [02d](#attribute-outputs) |
| [`DIO_PAD_ATTR`][register-dio-pad-attr], field `keeper_en` | [02e](#attribute-outputs) |
| [`DIO_PAD_ATTR`][register-dio-pad-attr], field `schmitt_en` | [02f](#attribute-outputs) |
| [`DIO_PAD_ATTR`][register-dio-pad-attr], field `od_en` | [02g](#attribute-outputs) |
| [`DIO_PAD_ATTR`][register-dio-pad-attr], field `input_disable` | [02h](#attribute-outputs) |
| [`DIO_PAD_ATTR`][register-dio-pad-attr], field `slew_rate` | [02i](#attribute-outputs) |
| [`DIO_PAD_ATTR`][register-dio-pad-attr], field `drive_strength` | [02j](#attribute-outputs) |
| [`MIO_PAD_ATTR`][register-mio-pad-attr], "This register has WARL behavior since not each pad type may support all attributes." | [03a](#read-back), [03b](#read-back) |
| [`DIO_PAD_ATTR`][register-dio-pad-attr] | [03a](#read-back), [03b](#read-back), [04a](#reset-value), [04b](#reset-value) |
| [`MIO_PAD_ATTR`][register-mio-pad-attr] | [04a](#reset-value), [04b](#reset-value) |

**Documents**

| Section | Requirements |
| --- | --- |
| [hardware-external register interface][reggen-type-rw-hwext] | [01a](#attribute-outputs), [01b](#attribute-outputs), [01c](#attribute-outputs), [01d](#attribute-outputs), [01e](#attribute-outputs), [01f](#attribute-outputs), [01g](#attribute-outputs), [01h](#attribute-outputs), [01i](#attribute-outputs), [01j](#attribute-outputs), [02a](#attribute-outputs), [02b](#attribute-outputs), [02c](#attribute-outputs), [02d](#attribute-outputs), [02e](#attribute-outputs), [02f](#attribute-outputs), [02g](#attribute-outputs), [02h](#attribute-outputs), [02i](#attribute-outputs), [02j](#attribute-outputs) |
| [Pad Attributes][guide-pad-attributes] | [03a](#read-back), [03b](#read-back) |
| [pinmux_part_primary.sv][pinmux-part-primary], `p_regs` loads `MioPadAttrResval` and `DioPadAttrResval`. The `warl_mask` assignments mask software read-back. | [03a](#read-back), [03b](#read-back) |
| [top configuration][top-configuration]: `pinout` | [04a](#reset-value), [04b](#reset-value) |
| [pinmux configuration][pinmux-configuration]: `mio_pad_attr_resvals` and `dio_pad_attr_resvals` | [04a](#reset-value) |

### Sleep retention sources

The numbers are the `REQ_SLP_` requirements.

**Register fields**

| Field | Requirements |
| --- | --- |
| [`MIO_PAD_SLEEP_EN.EN`][mio-pad-sleep-en-en], "the corresponding bit in MIO_PAD_SLEEP_STATUS will be set to 1" | [01](#setting-the-status-bit) |
| [`MIO_PAD_SLEEP_STATUS.EN`][register], "This register is set to 1 if the deep sleep mode of the corresponding pad has been enabled (MIO_PAD_SLEEP_EN) upon deep sleep entry." | [02](#setting-the-status-bit) |
| [`MIO_PAD_SLEEP_MODE.OUT`][register-mio-pad-sleep-mode], "The pad is driven actively to zero in deep sleep mode." | [03a1](#output-while-retained), [03a2](#output-while-retained) |
| [`DIO_PAD_SLEEP_MODE.OUT`][register-dio-pad-sleep-mode] | [03a1](#output-while-retained), [03a2](#output-while-retained), [03b1](#output-while-retained), [03b2](#output-while-retained), [03c1](#output-while-retained) |
| [`MIO_PAD_SLEEP_MODE.OUT`][register-mio-pad-sleep-mode], "The pad is driven actively to one in deep sleep mode." | [03b1](#output-while-retained), [03b2](#output-while-retained) |
| [`MIO_PAD_SLEEP_MODE.OUT`][register-mio-pad-sleep-mode], "The pad is left undriven in deep sleep mode." | [03c1](#output-while-retained) |
| [`MIO_PAD_SLEEP_MODE.OUT`][register-mio-pad-sleep-mode] | [03c2](#output-while-retained) |
| [`DIO_PAD_SLEEP_MODE.OUT`][register-dio-pad-sleep-mode]. For DIO output data, see the assignment to `dio_out_retreg_d` in [pinmux_part_primary.sv][pinmux-part-primary]. | [03c2](#output-while-retained), [03d2](#output-while-retained) |
| [`MIO_PAD_SLEEP_MODE.OUT`][register-mio-pad-sleep-mode], "Keep last driven value (including high-Z)." | [03d1](#output-while-retained), [03d2](#output-while-retained) |
| [`DIO_PAD_SLEEP_MODE.OUT`][register-dio-pad-sleep-mode]. For DIO output enable, see the assignment to `dio_oe_retreg_d` in [pinmux_part_primary.sv][pinmux-part-primary]. | [03d1](#output-while-retained) |
| [`MIO_PAD_SLEEP_STATUS.EN`][register] and [`DIO_PAD_SLEEP_STATUS.EN`][register]. All fields clear on a write of 0 (`rw0c`). | [05a](#clearing-the-status-bit), [05b](#clearing-the-status-bit) |
| [`MIO_PAD_SLEEP_STATUS`][register] and [`DIO_PAD_SLEEP_STATUS`][register] | [06](#clearing-the-status-bit) |

**Documents**

| Section | Requirements |
| --- | --- |
| [Sleep Features][sleep-features] | [01](#setting-the-status-bit), [02](#setting-the-status-bit), [07a](#sleep-mode-writes-while-retained), [07b](#sleep-mode-writes-while-retained) |
| [Existing pinmux FPV testplan](../../data/pinmux_fpv_testplan.hjson): output data 0 for MIO in `MioSleepMode2_A` and for DIO in `DioSleepMode2_A`. | [03c2](#output-while-retained) |
| [Retention Logic][theory-retention-logic] | [03d1](#output-while-retained), [03d2](#output-while-retained), [05a](#clearing-the-status-bit) |
| [reggen: Simultaneous SW and HW access][reggen-simultaneous-sw-and-hw-access], "the software has precedence" | [06](#clearing-the-status-bit) |
| [Retention Logic][theory-retention-logic], "This multiplexor can be configured to be automatically activated upon sleep entry" | [07a](#sleep-mode-writes-while-retained), [07b](#sleep-mode-writes-while-retained) |

**RTL**

| File and line | Requirements |
| --- | --- |
| [pinmux_part_primary.sv][pinmux-part-primary], `(reg2hw.mio_pad_sleep_mode[k].q == 2) ? 1'b0 : mio_out[k];`. This line loads output data 0 into the retention register in `High-Z` mode. | [03c2](#output-while-retained) |
| [pinmux_part_primary.sv][pinmux-part-primary], `(reg2hw.mio_pad_sleep_mode[k].q == 2) ? 1'b0 : mio_oe[k];`. This line loads the retention output enable into the retention register in `Keep` mode. | [03d1](#output-while-retained) |
| [pinmux_part_primary.sv][pinmux-part-primary], `(reg2hw.mio_pad_sleep_mode[k].q == 2) ? 1'b0 : mio_out[k];`. This line loads the retention output data into the retention register in `Keep` mode. | [03d2](#output-while-retained) |

### Register block and bus sources

Each number is a `REQ_BUS_` or `REQ_REG_` ID without its `REQ_` prefix.

**Register fields**

| Field | Requirements |
| --- | --- |
| [`ALERT_TEST`][alert-test], bit 0: "Write 1 to trigger one alert event of this kind." | [BUS_07a1](#fatal-alert), [BUS_07a2](#fatal-alert) |
| [`ALERT_TEST`][alert-test], bit 31: "Write 0 to disable alert testing until the next reset." | [BUS_07b](#fatal-alert) |
| [`WKUP_CAUSE`][register-wkup-cause] | [BUS_10e](#error-conditions) |

**Documents**

| Section | Requirements |
| --- | --- |
| Each field's reset value in the register description, for example [`MIO_PAD_SLEEP_STATUS`][register] | [REG_01a](#register-fields) |
| [reggen: Configuration and Register Definition File Format][reggen-configuration-and-register-definition-file-format] | [REG_01a](#register-fields), [REG_01b1](#register-fields), [REG_01b3](#register-fields), [REG_01c](#register-fields), [BUS_05](#tl-ul-responses) |
| each field's access type in the register description | [REG_01b1](#register-fields), [REG_01b3](#register-fields), [REG_01c](#register-fields) |
| [reggen: Simultaneous SW and HW access][reggen-simultaneous-sw-and-hw-access] specifies the priority when software and hardware target a field together. | [REG_01b3](#register-fields), [REG_01b4](#register-fields) |
| [register description][register-description]: `async: "clk_aon_i"` only on `WKUP_DETECTOR_EN`, `WKUP_DETECTOR`, `WKUP_DETECTOR_CNT_TH` and `WKUP_CAUSE`, and `clocking` entry `{clock: "clk_i", reset: "rst_ni", primary: true}` | [REG_01d](#register-fields) |
| [Wakeup Features][guide-wakeup-features], "the wakeup detector registers, except WKUP_DETECTOR_PADSEL, live in the slow always-on (AON) clock domain" | [REG_01d](#register-fields) |
| [reggen: Configuration and Register Definition File Format][reggen-configuration-and-register-definition-file-format], `async`: "indicates the register must cross to a different clock domain before use" | [REG_01b2](#register-fields), [REG_01d](#register-fields) |
| [TL-UL: Source ID requirements for device elements][tlul-source-id-requirements-for-device-elements], "All bus devices must simply return the associated `a_source` on the response `d_source` bus." | [BUS_01d](#tl-ul-responses) |
| TileLink 1.9.3, page 39, "Receipt of request messages must result in the eventual receipt of a response message by the requestor." | [BUS_01a](#tl-ul-responses) |
| [TL-UL protocol checker][tlulprotocolchecker] tracks pending requests and checks device responses. | [BUS_01a](#tl-ul-responses), [BUS_01c](#tl-ul-responses) |
| [TL-UL: Explicit Error Cases][tlul-explicit-error-cases] and [Usage of Opcode, Size and Mask][tlul-usage-of-opcode-size-and-mask] describe protocol error cases. The Pinmux-specific list comes from the RTL below. | [BUS_02a](#tl-ul-responses) |
| [reggen: Error responses][reggen-error-responses] describes register-access error cases and the effects of an error response. | [BUS_02a](#tl-ul-responses), [BUS_10a](#error-conditions), [BUS_11](#writes-with-an-error-response) |
| [TL-UL: Usage of User Bits][tlul-usage-of-user-bits], "This is the calculated integrity of the response op code, response size and response error." | [BUS_03a](#tl-ul-responses) |
| [TL-UL: Usage of User Bits][tlul-usage-of-user-bits] specifies the integrity of the response read data. | [BUS_03b](#tl-ul-responses) |
| [register description][register-description]: `countermeasures` entry `BUS.INTEGRITY` | [BUS_03a](#tl-ul-responses), [BUS_03b](#tl-ul-responses) |
| [TL-UL: Usage of User Bits][tlul-usage-of-user-bits] | [BUS_04](#tl-ul-responses) |
| [cip_base_vseq][cip-lib-cip-base-vseq], "verifies that the DUT not only returns an error response (with `d_error` = 1)" | [BUS_04](#tl-ul-responses) |
| [TL-UL: Usage of User Bits][tlul-usage-of-user-bits], "The integrity is checked by downstream consumers to ensure the transaction has not been tampered." | [BUS_05](#tl-ul-responses) |
| [register description][register-description]: `alert_list` entry `fatal_fault`, "This fatal alert is triggered when a fatal TL-UL bus integrity fault is detected." | [BUS_06a](#fatal-alert), [BUS_09](#fatal-alert) |
| [Alerts per Module][comportability-alerts-per-module], "The alert sender continuously transmits alert events until the system is reset." | [BUS_06b](#fatal-alert) |
| [Test Alert Register Creation][comportability-test-alert-register-creation] | [BUS_07a1](#fatal-alert), [BUS_07a2](#fatal-alert) |
| [Ping Testing][theory-ping-testing-2], the receiver "waits until the sender responds with a full handshake" | [BUS_08](#fatal-alert) |
| [Ping Testing][theory-ping-testing-2] | [BUS_09](#fatal-alert) |
| [TL-UL: Usage of Opcode, Size and Mask][tlul-usage-of-opcode-size-and-mask], "All other opcodes are undefined. Bus devices should return an error." | [BUS_10a](#error-conditions) |
| [TL-UL: Explicit Error Cases][tlul-explicit-error-cases]; TileLink 1.9.3 pp. 49–51, "a_address must be aligned to a_size." | [BUS_10b1](#error-conditions), [BUS_10b2](#error-conditions), [BUS_10b3](#error-conditions) |
| [reggen: Error responses][reggen-error-responses], "writes of size 8b or 16b that are not to an address that is 4B aligned return in error." | [BUS_10c](#error-conditions) |
| [reggen: Error responses][reggen-error-responses], "TL-UL writes of size smaller than register size" | [BUS_10d](#error-conditions) |
| [reggen: Error responses][reggen-error-responses], "Accesses to unmapped target addresses that can be fully represented with the internally used address bits typically return an error." | [BUS_10e](#error-conditions) |
| [reggen: Error responses][reggen-error-responses] states that excess address bits are stripped during decoding. | [BUS_10g](#error-conditions) |
| [cip_base_vseq][cip-lib-cip-base-vseq], "will trigger d_error and won't change the CSR/memory value." | [BUS_11](#writes-with-an-error-response) |

**RTL**

| File and line | Requirements |
| --- | --- |
| [tlul_adapter_reg.sv][tlul-adapter-reg] drives `d_error` from the accepted request's `err_internal` and the `error_i` input. In the Pinmux instance, `err_internal` checks write alignment, `tlul_err` and instruction-fetch permission. [pinmux_reg_top.sv][pinmux-reg-top] supplies the integrity result through `reg_error = addrmiss \| wr_err \| intg_err` on `error_i`. | [BUS_02a](#tl-ul-responses) |
| [tlul_err.sv][tlul-err] accepts a partial-write mask that selects only addressed bytes. [pinmux_reg_top.sv][pinmux-reg-top] sets `wr_err` when a byte enable required by the addressed register is missing. Neither mask check tests contiguity. | [BUS_02b](#tl-ul-responses) |
| [tlul_cmd_intg_chk.sv][tlul-cmd-intg-chk] qualifies the integrity error with `a_valid`. [pinmux_reg_top.sv][pinmux-reg-top] includes the result in `reg_error` and latches it in `err_q` for `intg_err_o`. | [BUS_04](#tl-ul-responses), [BUS_06a](#fatal-alert) |
| [pinmux_part_primary.sv][pinmux-part-primary] connects `intg_err_o` to the fatal [alert sender][prim-alert-sender]. The sender latches the fatal request and progresses through `AlertHsPhase1` and `AlertHsPhase2` on the modeled acknowledgments. | [BUS_06a](#fatal-alert) |
| [prim_alert_sender.sv][prim-alert-sender], `assign alert_test_set_d = (alert_clr) ? 1'b0 : alert_test_trigger;`. An alert test during an alert handshake merges into that handshake, and one in the last cycle is dropped. An alert test during a ping handshake stays pending until the next alert handshake. | [BUS_07a2](#fatal-alert) |
| [prim_alert_sender.sv][prim-alert-sender], `state_d = (alert_trigger) ? AlertHsPhase1 : PingHsPhase1;`. An alert test, a cause of a fatal alert, or a pending fatal alert or alert test makes an idle sender start an alert handshake instead. Asserting `rst_ni` clears both pending requests. | [BUS_08](#fatal-alert) |
| [pinmux_reg_top.sv][pinmux-reg-top], `assign intg_err_o = err_q \| intg_err \| reg_we_err;`. This line raises `fatal_fault` on an error of the write-enable one-hot check, as the common TL-UL device-access testplan expects. | [BUS_09](#fatal-alert) |
| In [pinmux_reg_pkg.sv][pinmux-reg-pkg], each `PINMUX_PERMIT` mask includes every byte from byte 0 through the byte containing the register's highest field bit. For a write to the selected register, [pinmux_reg_top.sv][pinmux-reg-top] sets `wr_err` when the corresponding mask ANDed with `~reg_be` has any bit set. | [BUS_10d](#error-conditions) |
| [pinmux_reg_top.sv][pinmux-reg-top], `.en_ifetch_i(prim_mubi_pkg::MuBi4False),`. This line disables instruction fetches, so [tlul_adapter_reg.sv][tlul-adapter-reg] rejects them. RTL: [tlul_err.sv][tlul-err], `assign instr_type_err = prim_mubi_pkg::mubi4_test_invalid(tl_i.a_user.instr_type);`. | [BUS_10f](#error-conditions) |

### Register locks sources

The numbers are the `REQ_LOCK_` requirements.

**Register fields**

| Field | Requirements |
| --- | --- |
| [`MIO_PERIPH_INSEL_REGWEN.EN`][mio-periph-insel-regwen-en], "If this is cleared to 0, the corresponding MIO_PERIPH_INSEL is not writable anymore." | [02](#locked-down-registers) |
| [`MIO_PAD_ATTR_REGWEN`][mio-pad-attr-regwen], "If this is cleared to 0, the corresponding MIO_PAD_ATTR is not writable anymore." | [03a](#locked-down-registers), [03b](#locked-down-registers) |

**Documents**

| Section | Requirements |
| --- | --- |
| the `EN` field of each register write enable in the register description, for example [`MIO_PAD_ATTR_REGWEN.EN`][mio-pad-attr-regwen], reset value 1 | [01a](#regwens) |
| [reggen: Configuration and Register Definition File Format][reggen-configuration-and-register-definition-file-format], "The default value should be true" | [01a](#regwens) |
| [reggen: Configuration and Register Definition File Format][reggen-configuration-and-register-definition-file-format], "until at some point software disables future modifications by clearing REGWEN" | [01b](#regwens) |
| [Pad Attributes][guide-pad-attributes], "The configuration can then not be altered anymore until the next system reset." | [01b](#regwens), [03a](#locked-down-registers), [03b](#locked-down-registers) |
| the access type `rw0c` of each `REGWEN` register in the register description | [01c](#regwens) |
| [reggen: Configuration and Register Definition File Format][reggen-configuration-and-register-definition-file-format], `rw0c`: "Read, Write with 0 clears" | [01c](#regwens) |
| [Pinmux Configuration][guide-pinmux-configuration] | [01c](#regwens) |
| [reggen: Configuration and Register Definition File Format][reggen-configuration-and-register-definition-file-format] | [02](#locked-down-registers) |

### Wakeup detectors sources

The numbers are the `REQ_WKUP_` requirements.

**Register fields**

| Field | Requirements |
| --- | --- |
| [`WKUP_DETECTOR.MIODIO`][register-wkup-detector] | [01a](#the-watched-signal), [02](#the-watched-signal) |
| [`WKUP_DETECTOR_PADSEL.SEL`][wkup-detector-padsel-sel] | [01a](#the-watched-signal), [01b](#the-watched-signal), [02](#the-watched-signal) |
| [`WKUP_DETECTOR.FILTER`][wkup-detector-filter] | [05b](#the-forwarded-value) |
| [`WKUP_DETECTOR.MODE`][register-wkup-detector-mode] | [06](#the-edge-modes), [07](#the-edge-modes), [08](#the-edge-modes), [10a](#the-timed-modes), [10d](#the-timed-modes) |
| [`WKUP_DETECTOR_EN.EN`][wkup-detector-en-en] | [06](#the-edge-modes), [07](#the-edge-modes), [08](#the-edge-modes), [12](#the-enable) |
| [`WKUP_DETECTOR.MODE`][register-wkup-detector-mode]: "Out of range values default to Posedge." | [11](#the-edge-modes) |
| [`WKUP_DETECTOR.MODE`][register-wkup-detector-mode], "when pin is driven HIGH for a certain amount of always-on clock cycles" | [09a](#the-timed-modes) |
| [`WKUP_DETECTOR_CNT_TH.TH`][register-wkup-detector-cnt-th] | [09a](#the-timed-modes), [10a](#the-timed-modes) |
| [`WKUP_CAUSE.CAUSE`][register-wkup-cause] | [14](#the-cause-bit), [17](#the-cause-bit) |
| [`WKUP_CAUSE.CAUSE`][register-wkup-cause], "Write 0 to clear." | [16b1](#the-cause-bit) |
| [Register description][register-description], reset value of `WKUP_CAUSE.CAUSE` | [16b2](#the-cause-bit) |
| The [register description][register-description] assigns `rw0c` to `WKUP_CAUSE.CAUSE`. The [reggen access table][reggen-configuration-and-register-definition-file-format] defines `rw0c` as a write of 0 to clear. | [19b2](#the-aon-copies) |
| [`WKUP_DETECTOR_EN`][wkup-detector-en-en], [`WKUP_DETECTOR`][register-wkup-detector] and [`WKUP_DETECTOR_CNT_TH`][register-wkup-detector-cnt-th], each of which states that the register is synchronized to the always-on clock | [19a1](#the-aon-copies) |
| [`WKUP_CAUSE`][register-wkup-cause], which states that the register is synchronized to the always-on clock | [19b1](#the-aon-copies) |

**Documents**

| Section | Requirements |
| --- | --- |
| [Retention and Wakeup Features][theory-retention-and-wakeup-features] | [01a](#the-watched-signal) |
| [MIO and DIO Signal Categories][theory-mio-and-dio-signal-categories] | [02](#the-watched-signal) |
| [Wakeup Detectors][theory-wakeup-detectors] describes the programmable edge and timed detection modes, the cause bit and the wakeup request. | [06](#the-edge-modes), [07](#the-edge-modes), [08](#the-edge-modes), [09a](#the-timed-modes), [10a](#the-timed-modes), [14](#the-cause-bit), [18](#the-wakeup-request) |
| [Wakeup Features][guide-wakeup-features] | [16b1](#the-cause-bit), [19a1](#the-aon-copies), [19a2](#the-aon-copies) |
| [Wakeup Recording][theory-wakeup-recording], which requires each wakeup to stay active until software clears it. | [16a](#the-cause-bit) |
| [reggen: Simultaneous SW and HW access][reggen-simultaneous-sw-and-hw-access], "the software has precedence" | [17](#the-cause-bit) |
| [pinmux interfaces: Inter-Module Signals][interfaces-inter-module-signals] | [18](#the-wakeup-request) |
| [Wakeup Recording][theory-wakeup-recording] | [18](#the-wakeup-request) |
| [Wakeup Features][guide-wakeup-features] describes the clock crossing for a cause clear. | [19b1](#the-aon-copies) |
| [OpenTitan issue #19234][opentitan-issue-19234] records the design clarification that writes to synchronized registers may arrive on the same AON edge, in software order otherwise. The [clock assumptions][clocks] apply to the check. | [20](#the-aon-copies) |
| [Wakeup Features][guide-wakeup-features], which directs software to configure the detectors and then enable them | [20](#the-aon-copies) |

**RTL**

| File and line | Requirements |
| --- | --- |
| The `AlignedWkupMuxSize` casts in [pinmux_part_primary.sv][pinmux-part-primary] fill unused MIO and DIO mux inputs with 0. | [03](#the-watched-signal) |
| [prim_filter.sv][prim-filter], `assign filter_o = enable_i ? stored_value_q : filter_synced;`, and [prim_flop_2sync.sv][prim-flop-2sync]. While the filter is bypassed, the forwarded value is the synchronizer output, two flops in series outside simulation. | [04](#the-forwarded-value) |
| [prim_filter.sv][prim-filter], `assign filter_o = enable_i ? stored_value_q : filter_synced;`. The filter also updates its stored value while it is bypassed, so turning the filter on passes that stored value. | [05a](#the-forwarded-value), [05d](#the-forwarded-value) |
| [pinmux_reg_top.sv][pinmux-reg-top] connects the synchronized software write strobes and AON reset to the detector registers. | [19a2](#the-aon-copies) |
| [prim_filter.sv][prim-filter], history comparison and reset of `stored_value_q` | [05b](#the-forwarded-value), [05d](#the-forwarded-value) |
| [pinmux_wkup.sv][pinmux-wkup], `filter_out_q <= filter_out_d;` and `if (wkup_en_i) begin`. The sample register and the filter ([prim_filter.sv][prim-filter]) sample in every cycle, and the enable acts only on the pattern match. | [13a](#the-forwarded-value), [13b](#the-forwarded-value), [13c](#the-forwarded-value) |
| [pinmux_wkup.sv][pinmux-wkup] counts the qualifying forwarded levels in `cnt_q`. In either enabled timed mode, `cnt_eq_th` drives `aon_wkup_pulse_o` independently of the input level in the write cycle. [pinmux_part_primary.sv][pinmux-part-primary] wires the pulse to the cause field's `de`. | [09a](#the-timed-modes), [10a](#the-timed-modes) |
| The `cnt_d` assignment in [pinmux_wkup.sv][pinmux-wkup] restarts the count after each cause-bit write. If the forwarded value stays at the programmed level, the detector writes the cause bit again after another full count. | [09d](#the-timed-modes), [10d](#the-timed-modes) |
| [pinmux_wkup.sv][pinmux-wkup], `assign cnt_eq_th = (cnt_q >= wkup_cnt_th_i);`. With a zero threshold this comparison is always true, and the `HighTimed` and `LowTimed` cases drive `aon_wkup_pulse_o` from it whenever `wkup_en_i` is set. | [22](#the-timed-modes) |
| A clear can wait in [prim_reg_cdc_arb.sv][prim-reg-cdc-arb] for a hardware update to complete its handshake across both clocks. | [19b1](#the-aon-copies) |

## Sources

| Source | Documents | Verification basis |
| --- | --- | --- |
| The pinmux specification | [theory of operation][theory-of-operation], [programmer's guide][programmer-s-guide], [interfaces][interfaces-4], [registers][register], [register description][register-description] | Specified feature and register behavior |
| RTL | [pinmux_part_primary.sv][pinmux-part-primary], [wakeup detector][pinmux-wkup], [pinmux_reg_top.sv][pinmux-reg-top], [tlul_adapter_reg.sv][tlul-adapter-reg], [tlul_err.sv][tlul-err], [prim_filter.sv][prim-filter] | Implementation behavior for requirements marked *RTL* |
| Top configuration | [top description][top-configuration], [pinmux configuration][pinmux-configuration] | Pad roles and types, reset attributes, selector ranges, clocks and resets |
| Power and reset | [power manager][theory], [reset manager][theory-2] | Clock, reset and wakeup interfaces |
| Alert protocol | [alert handler theory of operation][theory-6] | Alert sender and receiver protocol |
| Common rules | [hardware interface conventions][comportability], [TL-UL][tilelink-uncached-lightweight], the TileLink specification 1.9.3, [register generator][register-generator], [Comportable IP (CIP) library][comportable-ip-cip-library] | Bus responses, register behavior and alerts |
| Existing testplans | [Existing pinmux FPV testplan](../../data/pinmux_fpv_testplan.hjson), [chip testplan][] | Existing assertions and tests used as evidence |

[pinmux-reg-pkg]: ../../rtl/pinmux_reg_pkg.sv
[pinmux-pkg]: ../../rtl/pinmux_pkg.sv
[pinmux-part-secondary]: ../../rtl/pinmux_part_secondary.sv
[theory-retention-logic]: ../theory_of_operation.md#retention-logic
[fpv-plan]: README.md
[verification-boundary]: README.md#verification-boundary
[out-of-scope]: README.md#out-of-scope
[clocks]: README.md#clocks
[register-mio-pad-attr]: ../registers.md#mio_pad_attr
[register-dio-pad-attr]: ../registers.md#dio_pad_attr
[guide-pad-attributes]: ../programmers_guide.md#pad-attributes
[pinmux-part-primary]: ../../rtl/pinmux_part_primary.sv
[reggen-type-rw-hwext]: ../../../../../../util/reggen/README.md#type-rw-hwext
[prim-pad-attr]: ../../../../../ip/prim_generic/rtl/prim_pad_attr.sv
[theory-generic-pad-wrapper]: ../theory_of_operation.md#generic-pad-wrapper
[register]: ../registers.md
[prim-alert-sender]: ../../../../../ip/prim/rtl/prim_alert_sender.sv
[checker-timing]: README.md#checker-timing
[pinmux-wkup]: ../../rtl/pinmux_wkup.sv
[environment-assumptions]: README.md#environment-assumptions
[register-wkup-detector]: ../registers.md#wkup_detector
[register-wkup-detector-cnt-th]: ../registers.md#wkup_detector_cnt_th
[guide-wakeup-features]: ../programmers_guide.md#wakeup-features
[interfaces-control-signal-propagation]: ../../../../../ip/lc_ctrl/doc/interfaces.md#control-signal-propagation
[interfaces-inter-module-signals]: ../interfaces.md#inter-module-signals
[comportability-security-countermeasures]: ../../../../../../doc/contributing/hw/comportability/README.md#security-countermeasures
[register-mio-periph-insel]: ../registers.md#mio_periph_insel
[theory-muxing-matrix]: ../theory_of_operation.md#muxing-matrix
[guide-pinmux-configuration]: ../programmers_guide.md#pinmux-configuration
[theory-mio-and-dio-signal-categories]: ../theory_of_operation.md#mio-and-dio-signal-categories
[register-mio-outsel]: ../registers.md#mio_outsel
[register-mio-pad-sleep-mode]: ../registers.md#mio_pad_sleep_mode
[register-dio-pad-sleep-mode]: ../registers.md#dio_pad_sleep_mode
[reggen-simultaneous-sw-and-hw-access]: ../../../../../../util/reggen/README.md#simultaneous-sw-and-hw-access
[reggen-configuration-and-register-definition-file-format]: ../../../../../../util/reggen/README.md#configuration-and-register-definition-file-format
[tlul-source-id-requirements-for-device-elements]: ../../../../../ip/tlul/README.md#source-id-requirements-for-device-elements
[tlulprotocolchecker]: ../../../../../ip/tlul/doc/TlulProtocolChecker.md
[tlul-explicit-error-cases]: ../../../../../ip/tlul/README.md#explicit-error-cases
[tlul-usage-of-opcode-size-and-mask]: ../../../../../ip/tlul/README.md#usage-of-opcode-size-and-mask
[reggen-error-responses]: ../../../../../../util/reggen/README.md#error-responses
[tlul-usage-of-user-bits]: ../../../../../ip/tlul/README.md#usage-of-user-bits
[cip-lib-cip-base-vseq]: ../../../../../dv/sv/cip_lib/README.md#cip_base_vseq
[comportability-alerts-per-module]: ../../../../../../doc/contributing/hw/comportability/README.md#alerts-per-module
[comportability-test-alert-register-creation]: ../../../../../../doc/contributing/hw/comportability/README.md#test-alert-register-creation
[tlul-err]: ../../../../../ip/tlul/rtl/tlul_err.sv
[pinmux-reg-top]: ../../rtl/pinmux_reg_top.sv
[tlul-cmd-intg-chk]: ../../../../../ip/tlul/rtl/tlul_cmd_intg_chk.sv
[tlul-adapter-reg]: ../../../../../ip/tlul/rtl/tlul_adapter_reg.sv
[register-wkup-detector-mode]: ../registers.md#wkup_detector--mode
[register-wkup-cause]: ../registers.md#wkup_cause
[theory-retention-and-wakeup-features]: ../theory_of_operation.md#retention-and-wakeup-features
[theory-wakeup-detectors]: ../theory_of_operation.md#wakeup-detectors
[theory-wakeup-recording]: ../../../pwrmgr/doc/theory_of_operation.md#wakeup-recording
[opentitan-issue-19234]: https://github.com/lowRISC/opentitan/issues/19234
[prim-filter]: ../../../../../ip/prim/rtl/prim_filter.sv
[prim-flop-2sync]: ../../../../../ip/prim_generic/rtl/prim_flop_2sync.sv
[prim-reg-cdc-arb]: ../../../../../ip/prim/rtl/prim_reg_cdc_arb.sv
[theory]: ../../../pwrmgr/doc/theory_of_operation.md
[theory-2]: ../../../rstmgr/doc/theory_of_operation.md
[theory-4]: ../../../../../ip/lc_ctrl/doc/theory_of_operation.md
[interfaces]: ../../../../../ip/lc_ctrl/doc/interfaces.md
[guide]: ../../../../../ip/lc_ctrl/doc/programmers_guide.md
[device-life-cycle]: ../../../../../../doc/security/specs/device_life_cycle/README.md
[interfaces-2]: ../../../../../ip/rv_dm/doc/interfaces.md
[comportability]: ../../../../../../doc/contributing/hw/comportability/README.md
[scan-role-pkg]: ../../../../rtl/scan_role_pkg.sv
[top-pkg]: ../../../../rtl/top_pkg.sv
[theory-ping-testing-2]: ../../../alert_handler/doc/theory_of_operation.md#ping-testing
[theory-6]: ../../../alert_handler/doc/theory_of_operation.md

[input-select]: #input-selection-requirements
[output-select]: #output-selection-requirements
[pad-attr]: #pad-attribute-requirements
[sleep-retention]: #sleep-retention-requirements
[register-bus]: #register-block-and-bus-requirements
[register-locks]: #register-lock-requirements
[wakeup-detectors]: #wakeup-detector-requirements

[chip testplan]: ../../../../data/chip_testplan.hjson
[top-configuration]: ../../../../data/top_darjeeling.hjson
[pinmux-configuration]: ../../data/top_darjeeling_pinmux.ipconfig.hjson
[tilelink-uncached-lightweight]: ../../../../../ip/tlul/README.md
[register-description]: ../../data/pinmux.hjson
[mio-pad-sleep-en-en]: ../registers.md#mio_pad_sleep_en
[sleep-features]: ../programmers_guide.md#sleep-features
[alert-test]: ../registers.md#alert_test
[mio-periph-insel-regwen-en]: ../registers.md#mio_periph_insel_regwen
[mio-pad-attr-regwen]: ../registers.md#mio_pad_attr_regwen
[wkup-detector-padsel-sel]: ../registers.md#wkup_detector_padsel
[wkup-detector-filter]: ../registers.md#wkup_detector--filter
[wkup-detector-en-en]: ../registers.md#wkup_detector_en
[life-cycle-controller-description]: ../../../../../ip/lc_ctrl/data/lc_ctrl.hjson
[theory-of-operation]: ../theory_of_operation.md
[programmer-s-guide]: ../programmers_guide.md
[interfaces-4]: ../interfaces.md
[register-generator]: ../../../../../../util/reggen/README.md
[comportable-ip-cip-library]: ../../../../../dv/sv/cip_lib/README.md
