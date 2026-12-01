# Registers

<!-- BEGIN CMDGEN util/regtool.py -d ./hw/ip/csrng/data/csrng.hjson -->
## Summary

| Name                                                                    | Offset   |   Length | Description                                                                |
|:------------------------------------------------------------------------|:---------|---------:|:---------------------------------------------------------------------------|
| csrng.[`INTR_STATE`](#intr_state)                                       | 0x0      |        4 | Interrupt State Register                                                   |
| csrng.[`INTR_ENABLE`](#intr_enable)                                     | 0x4      |        4 | Interrupt Enable Register                                                  |
| csrng.[`INTR_TEST`](#intr_test)                                         | 0x8      |        4 | Interrupt Test Register                                                    |
| csrng.[`ALERT_TEST`](#alert_test)                                       | 0xc      |        4 | Alert Test Register                                                        |
| csrng.[`REGWEN`](#regwen)                                               | 0x10     |        4 | Register write enable for all control registers                            |
| csrng.[`CTRL`](#ctrl)                                                   | 0x14     |        4 | Control register                                                           |
| csrng.[`CMD_REQ`](#cmd_req)                                             | 0x18     |        4 | Command request register                                                   |
| csrng.[`RESEED_INTERVAL`](#reseed_interval)                             | 0x1c     |        4 | CSRNG maximum number of generate requests allowed between reseeds register |
| csrng.[`RESEED_COUNTER_0`](#reseed_counter)                             | 0x20     |        4 | Reseed counter.                                                            |
| csrng.[`RESEED_COUNTER_1`](#reseed_counter)                             | 0x24     |        4 | Reseed counter.                                                            |
| csrng.[`RESEED_COUNTER_2`](#reseed_counter)                             | 0x28     |        4 | Reseed counter.                                                            |
| csrng.[`SW_CMD_STS`](#sw_cmd_sts)                                       | 0x2c     |        4 | Application interface command status register                              |
| csrng.[`GENBITS_VLD`](#genbits_vld)                                     | 0x30     |        4 | Generate bits returned valid register                                      |
| csrng.[`GENBITS`](#genbits)                                             | 0x34     |        4 | Generate bits returned register                                            |
| csrng.[`INT_STATE_READ_ENABLE_REGWEN`](#int_state_read_enable_regwen)   | 0x38     |        4 | Internal state read enable REGWEN register                                 |
| csrng.[`INT_STATE_READ_ENABLE`](#int_state_read_enable)                 | 0x3c     |        4 | Internal state read enable register                                        |
| csrng.[`INT_STATE_NUM_REGWEN`](#int_state_num_regwen)                   | 0x40     |        4 | Internal state instance index REGWEN register                              |
| csrng.[`INT_STATE_NUM`](#int_state_num)                                 | 0x44     |        4 | Internal state instance index register                                     |
| csrng.[`INT_STATE_VAL`](#int_state_val)                                 | 0x48     |        4 | Internal state read/write access register                                  |
| csrng.[`FIPS_FORCE`](#fips_force)                                       | 0x4c     |        4 | FIPS/CC compliance flag forcing register                                   |
| csrng.[`GEN_ABORT_REGWEN`](#gen_abort_regwen)                           | 0x50     |        4 | Register write enable for [`GEN_ABORT`](#gen_abort)                        |
| csrng.[`GEN_ABORT_0`](#gen_abort)                                       | 0x54     |        4 | Generate command abort request register                                    |
| csrng.[`GEN_ABORT_1`](#gen_abort)                                       | 0x58     |        4 | Generate command abort request register                                    |
| csrng.[`GEN_ABORT_2`](#gen_abort)                                       | 0x5c     |        4 | Generate command abort request register                                    |
| csrng.[`GEN_ABORT_STATUS_0`](#gen_abort_status)                         | 0x60     |        4 | Generate command abort completion status register                          |
| csrng.[`GEN_ABORT_STATUS_1`](#gen_abort_status)                         | 0x64     |        4 | Generate command abort completion status register                          |
| csrng.[`GEN_ABORT_STATUS_2`](#gen_abort_status)                         | 0x68     |        4 | Generate command abort completion status register                          |
| csrng.[`HW_EXC_STS`](#hw_exc_sts)                                       | 0x6c     |        4 | Hardware instance exception status register                                |
| csrng.[`RECOV_ALERT_STS`](#recov_alert_sts)                             | 0x70     |        4 | Recoverable alert status register                                          |
| csrng.[`ERR_CODE`](#err_code)                                           | 0x74     |        4 | Hardware detection of error conditions status register                     |
| csrng.[`ERR_CODE_TEST`](#err_code_test)                                 | 0x78     |        4 | Test error conditions register                                             |
| csrng.[`MAIN_SM_STATE`](#main_sm_state)                                 | 0x7c     |        4 | Main state machine state debug register                                    |
| csrng.[`INT_STATE_WRITE_ENABLE_REGWEN`](#int_state_write_enable_regwen) | 0x80     |        4 | Internal state write enable REGWEN register                                |
| csrng.[`INT_STATE_WRITE_ENABLE`](#int_state_write_enable)               | 0x84     |        4 | Internal state write enable register                                       |
| csrng.[`INT_STATE_HALT_ENABLE_REGWEN`](#int_state_halt_enable_regwen)   | 0x88     |        4 | Internal state halt enable REGWEN register                                 |
| csrng.[`INT_STATE_HALT_ENABLE`](#int_state_halt_enable)                 | 0x8c     |        4 | Internal state halt enable register                                        |
| csrng.[`INT_STATE_HALT`](#int_state_halt)                               | 0x90     |        4 | Internal state halt register                                               |
| csrng.[`INT_STATE_STS`](#int_state_sts)                                 | 0x94     |        4 | Internal state halt status register                                        |
| csrng.[`SEED_CLEAR`](#seed_clear)                                       | 0x98     |        4 | Seed clear register                                                        |

## INTR_STATE
Interrupt State Register
- Offset: `0x0`
- Reset default: `0x0`
- Reset mask: `0xf`

### Fields

```wavejson
{"reg": [{"name": "cs_cmd_req_done", "bits": 1, "attr": ["rw1c"], "rotate": -90}, {"name": "cs_entropy_req", "bits": 1, "attr": ["rw1c"], "rotate": -90}, {"name": "cs_hw_inst_exc", "bits": 1, "attr": ["rw1c"], "rotate": -90}, {"name": "cs_fatal_err", "bits": 1, "attr": ["rw1c"], "rotate": -90}, {"bits": 28}], "config": {"lanes": 1, "fontsize": 10, "vspace": 170}}
```

|  Bits  |  Type  |  Reset  | Name            | Description                                                                                                             |
|:------:|:------:|:-------:|:----------------|:------------------------------------------------------------------------------------------------------------------------|
|  31:4  |        |         |                 | Reserved                                                                                                                |
|   3    |  rw1c  |   0x0   | cs_fatal_err    | Asserted when a FIFO error or a fatal alert occurs. Check the [`ERR_CODE`](#err_code) register to get more information. |
|   2    |  rw1c  |   0x0   | cs_hw_inst_exc  | Asserted when a hardware-attached CSRNG instance encounters a command exception                                         |
|   1    |  rw1c  |   0x0   | cs_entropy_req  | Asserted when an instantiate or reseed command requiring entropy is blocked because no seed is available.               |
|   0    |  rw1c  |   0x0   | cs_cmd_req_done | Asserted when a command request is completed, or when a CSRNG instance halted via INT_STATE_HALT has quiesced.          |

## INTR_ENABLE
Interrupt Enable Register
- Offset: `0x4`
- Reset default: `0x0`
- Reset mask: `0xf`

### Fields

```wavejson
{"reg": [{"name": "cs_cmd_req_done", "bits": 1, "attr": ["rw"], "rotate": -90}, {"name": "cs_entropy_req", "bits": 1, "attr": ["rw"], "rotate": -90}, {"name": "cs_hw_inst_exc", "bits": 1, "attr": ["rw"], "rotate": -90}, {"name": "cs_fatal_err", "bits": 1, "attr": ["rw"], "rotate": -90}, {"bits": 28}], "config": {"lanes": 1, "fontsize": 10, "vspace": 170}}
```

|  Bits  |  Type  |  Reset  | Name            | Description                                                               |
|:------:|:------:|:-------:|:----------------|:--------------------------------------------------------------------------|
|  31:4  |        |         |                 | Reserved                                                                  |
|   3    |   rw   |   0x0   | cs_fatal_err    | Enable interrupt when [`INTR_STATE.cs_fatal_err`](#intr_state) is set.    |
|   2    |   rw   |   0x0   | cs_hw_inst_exc  | Enable interrupt when [`INTR_STATE.cs_hw_inst_exc`](#intr_state) is set.  |
|   1    |   rw   |   0x0   | cs_entropy_req  | Enable interrupt when [`INTR_STATE.cs_entropy_req`](#intr_state) is set.  |
|   0    |   rw   |   0x0   | cs_cmd_req_done | Enable interrupt when [`INTR_STATE.cs_cmd_req_done`](#intr_state) is set. |

## INTR_TEST
Interrupt Test Register
- Offset: `0x8`
- Reset default: `0x0`
- Reset mask: `0xf`

### Fields

```wavejson
{"reg": [{"name": "cs_cmd_req_done", "bits": 1, "attr": ["wo"], "rotate": -90}, {"name": "cs_entropy_req", "bits": 1, "attr": ["wo"], "rotate": -90}, {"name": "cs_hw_inst_exc", "bits": 1, "attr": ["wo"], "rotate": -90}, {"name": "cs_fatal_err", "bits": 1, "attr": ["wo"], "rotate": -90}, {"bits": 28}], "config": {"lanes": 1, "fontsize": 10, "vspace": 170}}
```

|  Bits  |  Type  |  Reset  | Name            | Description                                                        |
|:------:|:------:|:-------:|:----------------|:-------------------------------------------------------------------|
|  31:4  |        |         |                 | Reserved                                                           |
|   3    |   wo   |   0x0   | cs_fatal_err    | Write 1 to force [`INTR_STATE.cs_fatal_err`](#intr_state) to 1.    |
|   2    |   wo   |   0x0   | cs_hw_inst_exc  | Write 1 to force [`INTR_STATE.cs_hw_inst_exc`](#intr_state) to 1.  |
|   1    |   wo   |   0x0   | cs_entropy_req  | Write 1 to force [`INTR_STATE.cs_entropy_req`](#intr_state) to 1.  |
|   0    |   wo   |   0x0   | cs_cmd_req_done | Write 1 to force [`INTR_STATE.cs_cmd_req_done`](#intr_state) to 1. |

## ALERT_TEST
Alert Test Register
- Offset: `0xc`
- Reset default: `0x80000000`
- Reset mask: `0x80000003`

### Fields

```wavejson
{"reg": [{"name": "recov_alert", "bits": 1, "attr": ["wo"], "rotate": -90}, {"name": "fatal_alert", "bits": 1, "attr": ["wo"], "rotate": -90}, {"bits": 29}, {"name": "regwen", "bits": 1, "attr": ["rw0c"], "rotate": -90}], "config": {"lanes": 1, "fontsize": 10, "vspace": 130}}
```

|  Bits  |  Type  |  Reset  | Name        | Description                                            |
|:------:|:------:|:-------:|:------------|:-------------------------------------------------------|
|   31   |  rw0c  |   0x1   | regwen      | Write 0 to disable alert testing until the next reset. |
|  30:2  |        |         |             | Reserved                                               |
|   1    |   wo   |   0x0   | fatal_alert | Write 1 to trigger one alert event of this kind.       |
|   0    |   wo   |   0x0   | recov_alert | Write 1 to trigger one alert event of this kind.       |

## REGWEN
Register write enable for all control registers
- Offset: `0x10`
- Reset default: `0x1`
- Reset mask: `0x1`

### Fields

```wavejson
{"reg": [{"name": "REGWEN", "bits": 1, "attr": ["rw0c"], "rotate": -90}, {"bits": 31}], "config": {"lanes": 1, "fontsize": 10, "vspace": 80}}
```

|  Bits  |  Type  |  Reset  | Name   | Description                                                                            |
|:------:|:------:|:-------:|:-------|:---------------------------------------------------------------------------------------|
|  31:1  |        |         |        | Reserved                                                                               |
|   0    |  rw0c  |   0x1   | REGWEN | When true, all writeable registers can be modified. When false, they become read-only. |

## CTRL
Control register
- Offset: `0x14`
- Reset default: `0x99999`
- Reset mask: `0xfffff`
- Register enable: [`REGWEN`](#regwen)

### Fields

```wavejson
{"reg": [{"name": "ENABLE", "bits": 4, "attr": ["rw"], "rotate": 0}, {"name": "SW_APP_ENABLE", "bits": 4, "attr": ["rw"], "rotate": -90}, {"name": "READ_INT_STATE", "bits": 4, "attr": ["rw"], "rotate": -90}, {"name": "WRITE_INT_STATE", "bits": 4, "attr": ["rw"], "rotate": -90}, {"name": "FIPS_FORCE_ENABLE", "bits": 4, "attr": ["rw"], "rotate": -90}, {"bits": 12}], "config": {"lanes": 1, "fontsize": 10, "vspace": 190}}
```

|  Bits  |  Type  |  Reset  | Name              | Description                                                                                                                                                                                                                                                 |
|:------:|:------:|:-------:|:------------------|:------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------|
| 31:20  |        |         |                   | Reserved                                                                                                                                                                                                                                                    |
| 19:16  |   rw   |   0x9   | FIPS_FORCE_ENABLE | Setting this field to kMultiBitBool4True enables forcing the FIPS/CC compliance flag to true via the [`FIPS_FORCE`](#fips_force) register.                                                                                                                  |
| 15:12  |   rw   |   0x9   | WRITE_INT_STATE   | Setting this field to kMultiBitBool4True will enable writing the internal state via [`INT_STATE_VAL.`](#int_state_val) Also, the [`INT_STATE_WRITE_ENABLE`](#int_state_write_enable) bit of the selected instance needs to be set to true for this to work. |
|  11:8  |   rw   |   0x9   | READ_INT_STATE    | Setting this field to kMultiBitBool4True will enable reading the internal state via [`INT_STATE_VAL.`](#int_state_val) Also, the [`INT_STATE_READ_ENABLE`](#int_state_read_enable) bit of the selected instance needs to be set to true for this to work.   |
|  7:4   |   rw   |   0x9   | SW_APP_ENABLE     | Setting this field to kMultiBitBool4True will enable reading from the [`GENBITS`](#genbits) register.                                                                                                                                                       |
|  3:0   |   rw   |   0x9   | ENABLE            | Setting this field to kMultiBitBool4True will enable the CSRNG module. The modules of the entropy complex may only be enabled and disabled in a specific order, see Programmers Guide for details.                                                          |

## CMD_REQ
Command request register
- Offset: `0x18`
- Reset default: `0x0`
- Reset mask: `0xffffffff`

### Fields

```wavejson
{"reg": [{"name": "CMD_REQ", "bits": 32, "attr": ["wo"], "rotate": 0}], "config": {"lanes": 1, "fontsize": 10, "vspace": 80}}
```

|  Bits  |  Type  |  Reset  | Name                         |
|:------:|:------:|:-------:|:-----------------------------|
|  31:0  |   wo   |   0x0   | [CMD_REQ](#cmd_req--cmd_req) |

### CMD_REQ . CMD_REQ
Writing this request with defined CSRNG commands will initiate all
possible CSRNG actions. The application interface must wait for the
"ack" to return before issuing new commands.
Before writing each word of a command, [`SW_CMD_STS.CMD_RDY`](#sw_cmd_sts) needs to be polled.

## RESEED_INTERVAL
CSRNG maximum number of generate requests allowed between reseeds register
- Offset: `0x1c`
- Reset default: `0xffffffff`
- Reset mask: `0xffffffff`

### Fields

```wavejson
{"reg": [{"name": "RESEED_INTERVAL", "bits": 32, "attr": ["rw"], "rotate": 0}], "config": {"lanes": 1, "fontsize": 10, "vspace": 80}}
```

|  Bits  |  Type  |   Reset    | Name                                                 |
|:------:|:------:|:----------:|:-----------------------------------------------------|
|  31:0  |   rw   | 0xffffffff | [RESEED_INTERVAL](#reseed_interval--reseed_interval) |

### RESEED_INTERVAL . RESEED_INTERVAL
Setting this field will set the number of generate requests that can be
made to CSRNG before a reseed request needs to be made.
This register supports a maximum of 2^32 requests between reseeds.
This register will be compared to a counter, which counts the number of
generate commands between reseed or instantiate commands.
If the counter reaches the value of this register, the violating command
will be acknowledged with a status error.
If the violating command was issued by a HW instance, an interrupt will
be triggered.

## RESEED_COUNTER
Reseed counter.

The per-instance reseed counter indicates the number of Generate requests that have been completed since new entropy input has been obtained with an Instantiate or a Reseed command.
- Reset default: `0x0`
- Reset mask: `0xffffffff`

### Instances

| Name             | Offset   |
|:-----------------|:---------|
| RESEED_COUNTER_0 | 0x20     |
| RESEED_COUNTER_1 | 0x24     |
| RESEED_COUNTER_2 | 0x28     |


### Fields

```wavejson
{"reg": [{"name": "RESEED_COUNTER", "bits": 32, "attr": ["ro"], "rotate": 0}], "config": {"lanes": 1, "fontsize": 10, "vspace": 80}}
```

|  Bits  |  Type  |  Reset  | Name           | Description                                                                                                       |
|:------:|:------:|:-------:|:---------------|:------------------------------------------------------------------------------------------------------------------|
|  31:0  |   ro   |   0x0   | RESEED_COUNTER | Reseed Counter indicating the number of completed Generate requests since the last Instantiate or Reseed command. |

## SW_CMD_STS
Application interface command status register
- Offset: `0x2c`
- Reset default: `0x0`
- Reset mask: `0x3e`

### Fields

```wavejson
{"reg": [{"bits": 1}, {"name": "CMD_RDY", "bits": 1, "attr": ["ro"], "rotate": -90}, {"name": "CMD_ACK", "bits": 1, "attr": ["ro"], "rotate": -90}, {"name": "CMD_STS", "bits": 3, "attr": ["ro"], "rotate": -90}, {"bits": 26}], "config": {"lanes": 1, "fontsize": 10, "vspace": 90}}
```

|  Bits  |  Type  |  Reset  | Name                            |
|:------:|:------:|:-------:|:--------------------------------|
|  31:6  |        |         | Reserved                        |
|  5:3   |   ro   |   0x0   | [CMD_STS](#sw_cmd_sts--cmd_sts) |
|   2    |   ro   |   0x0   | [CMD_ACK](#sw_cmd_sts--cmd_ack) |
|   1    |   ro   |   0x0   | [CMD_RDY](#sw_cmd_sts--cmd_rdy) |

### SW_CMD_STS . CMD_STS
This field represents the status code returned with the application command ack.
It is updated each time a command ack is asserted on the internal application
interface for software use.
To check whether a command was successful, wait for [`INTR_STATE.CS_CMD_REQ_DONE`](#intr_state) or
[`SW_CMD_STS.CMD_ACK`](#sw_cmd_sts) to be high and then check the value of this field.

| Value   | Name                | Description                                                                                                                                                                                                                                                                                                                              |
|:--------|:--------------------|:-----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------|
| 0x0     | SUCCESS             | Request completed successfully.                                                                                                                                                                                                                                                                                                          |
| 0x1     | INVALID_ACMD        | Request completed with an invalid application command error. This error indicates that the issued application command doesn't represent a valid operation.                                                                                                                                                                               |
| 0x2     | INVALID_GEN_CMD     | Request completed with an invalid Generate command error. This error indicates that a Generate command was issued with a `glen` field of zero. The command is ignored and no entropy is generated.                                                                                                                                       |
| 0x3     | INVALID_CMD_SEQ     | This error indicates that the last command was issued out of sequence. This happens when a Reseed, Generate or Update command is issued without sending an Instantiate command first, or when an Instantiate command is issued for an instance that is already instantiated. An Uninstantiate command is always accepted.                |
| 0x4     | RESEED_CNT_EXCEEDED | This error indicates that the number of generate requests between reseeds exceeded the maximum number allowed (see [`RESEED_INTERVAL`](#reseed_interval)). This happens only for Generate commands.                                                                                                                                      |
| 0x5     | GEN_ABORTED         | This bit indicates that a Generate command for this instance was aborted via [`GEN_ABORT`](#gen_abort) before returning all requested genbits. The instance has been uninstantiated as a result and must be instantiated again before further Reseed, Generate or Update commands will succeed. This happens only for Generate commands. |

Other values are reserved.

### SW_CMD_STS . CMD_ACK
This one bit field indicates when a SW command has been acknowledged by the CSRNG.
It is set to low each time a new command is written to [`CMD_REQ.`](#cmd_req)
The field is set to high once a SW command request has been acknowledged by the CSRNG.
0b0: The last SW command has not been acknowledged yet.
0b1: The last SW command has been acknowledged.
In case of a generate command the acknowledgement goes high after all of the requested entropy is consumed.

### SW_CMD_STS . CMD_RDY
This bit indicates when the command interface is ready to accept the next command word.
Before writing each word of a command to [`CMD_REQ`](#cmd_req), this field needs to be polled.
Words written while this field is low are dropped, set [`ERR_CODE.SFIFO_CMD_ERR`](#err_code) and
[`ERR_CODE.FIFO_WRITE_ERR`](#err_code), and trigger a fatal alert.
0b0: CSRNG is not ready to accept the next command word or the last command hasn't been acked yet.
0b1: CSRNG is ready to accept the next command word.

## GENBITS_VLD
Generate bits returned valid register
- Offset: `0x30`
- Reset default: `0x0`
- Reset mask: `0x3`

### Fields

```wavejson
{"reg": [{"name": "GENBITS_VLD", "bits": 1, "attr": ["ro"], "rotate": -90}, {"name": "GENBITS_FIPS", "bits": 1, "attr": ["ro"], "rotate": -90}, {"bits": 30}], "config": {"lanes": 1, "fontsize": 10, "vspace": 140}}
```

|  Bits  |  Type  |  Reset  | Name         | Description                                                                                                        |
|:------:|:------:|:-------:|:-------------|:-------------------------------------------------------------------------------------------------------------------|
|  31:2  |        |         |              | Reserved                                                                                                           |
|   1    |   ro   |    x    | GENBITS_FIPS | This bit is set when genbits are FIPS/CC compliant.                                                                |
|   0    |   ro   |    x    | GENBITS_VLD  | This bit is set when genbits are available on this application interface after a generate command has been issued. |

## GENBITS
Generate bits returned register
- Offset: `0x34`
- Reset default: `0x0`
- Reset mask: `0xffffffff`

### Fields

```wavejson
{"reg": [{"name": "GENBITS", "bits": 32, "attr": ["ro"], "rotate": 0}], "config": {"lanes": 1, "fontsize": 10, "vspace": 80}}
```

|  Bits  |  Type  |  Reset  | Name                         |
|:------:|:------:|:-------:|:-----------------------------|
|  31:0  |   ro   |    x    | [GENBITS](#genbits--genbits) |

### GENBITS . GENBITS
Reading this register will get the generated bits that were requested with
the generate request. This register must be read four times for each request
made. For example, an application command generate request with
a `clen` value of 4 requires this register to be read 16 times to get all
of the data out of the FIFO path.
Note that for [`GENBITS`](#genbits) to be able to deliver random numbers, also [`CTRL.SW_APP_ENABLE`](#ctrl) needs to be set to `kMultiBitBool4True`.
Otherwise, the register reads as 0 and the generated bits are not consumed.

## INT_STATE_READ_ENABLE_REGWEN
Internal state read enable REGWEN register
- Offset: `0x38`
- Reset default: `0x1`
- Reset mask: `0x1`

### Fields

```wavejson
{"reg": [{"name": "INT_STATE_READ_ENABLE_REGWEN", "bits": 1, "attr": ["rw0c"], "rotate": -90}, {"bits": 31}], "config": {"lanes": 1, "fontsize": 10, "vspace": 300}}
```

|  Bits  |  Type  |  Reset  | Name                         | Description                                                                                                                                     |
|:------:|:------:|:-------:|:-----------------------------|:------------------------------------------------------------------------------------------------------------------------------------------------|
|  31:1  |        |         |                              | Reserved                                                                                                                                        |
|   0    |  rw0c  |   0x1   | INT_STATE_READ_ENABLE_REGWEN | INT_STATE_READ_ENABLE register configuration enable bit. If this is cleared to 0, the INT_STATE_READ_ENABLE register cannot be written anymore. |

## INT_STATE_READ_ENABLE
Internal state read enable register
- Offset: `0x3c`
- Reset default: `0x7`
- Reset mask: `0x7`
- Register enable: [`INT_STATE_READ_ENABLE_REGWEN`](#int_state_read_enable_regwen)

### Fields

```wavejson
{"reg": [{"name": "INT_STATE_READ_ENABLE", "bits": 3, "attr": ["rw"], "rotate": -90}, {"bits": 29}], "config": {"lanes": 1, "fontsize": 10, "vspace": 230}}
```

|  Bits  |  Type  |  Reset  | Name                                                                   |
|:------:|:------:|:-------:|:-----------------------------------------------------------------------|
|  31:3  |        |         | Reserved                                                               |
|  2:0   |   rw   |   0x7   | [INT_STATE_READ_ENABLE](#int_state_read_enable--int_state_read_enable) |

### INT_STATE_READ_ENABLE . INT_STATE_READ_ENABLE
Per-instance internal state read enable.
Defines whether the internal state of the corresponding instance can be read via [`INT_STATE_VAL.`](#int_state_val)
Reads for an instance whose bit is cleared return 0.
Note that reading additionally requires [`CTRL.READ_INT_STATE`](#ctrl) to be set to `kMultiBitBool4True`.

## INT_STATE_NUM_REGWEN
Internal state instance index REGWEN register
- Offset: `0x40`
- Reset default: `0x1`
- Reset mask: `0x1`

### Fields

```wavejson
{"reg": [{"name": "INT_STATE_NUM_REGWEN", "bits": 1, "attr": ["ro"], "rotate": -90}, {"bits": 31}], "config": {"lanes": 1, "fontsize": 10, "vspace": 220}}
```

|  Bits  |  Type  |  Reset  | Name                 | Description                                                                                                                                                                                                 |
|:------:|:------:|:-------:|:---------------------|:------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------|
|  31:1  |        |         |                      | Reserved                                                                                                                                                                                                    |
|   0    |   ro   |   0x1   | INT_STATE_NUM_REGWEN | INT_STATE_NUM register configuration enable bit. This bit is cleared while [`INT_STATE_HALT`](#int_state_halt) is set to kMultiBitBool4True, so the selected instance cannot be changed while it is halted. |

## INT_STATE_NUM
Internal state instance index register
- Offset: `0x44`
- Reset default: `0x0`
- Reset mask: `0xf`
- Register enable: [`INT_STATE_NUM_REGWEN`](#int_state_num_regwen)

### Fields

```wavejson
{"reg": [{"name": "INT_STATE_NUM", "bits": 4, "attr": ["rw"], "rotate": -90}, {"bits": 28}], "config": {"lanes": 1, "fontsize": 10, "vspace": 150}}
```

|  Bits  |  Type  |  Reset  | Name                                           |
|:------:|:------:|:-------:|:-----------------------------------------------|
|  31:4  |        |         | Reserved                                       |
|  3:0   |   rw   |    x    | [INT_STATE_NUM](#int_state_num--int_state_num) |

### INT_STATE_NUM . INT_STATE_NUM
Index of the CSRNG instance whose internal state is targeted via [`INT_STATE_VAL.`](#int_state_val)
Valid indices are 0 to NumApps-1 (number of HW interfaces plus one for the SW interface).
Writes of a larger index are ignored and set [`RECOV_ALERT_STS.INT_STATE_NUM_INVALID_ALERT.`](#recov_alert_sts)
This register cannot be written while [`INT_STATE_NUM_REGWEN`](#int_state_num_regwen) is cleared.
Writing this register also resets the read/write pointer of [`INT_STATE_VAL`](#int_state_val) to the first word of the selected state.
This field also selects the instance targeted by [`INT_STATE_HALT`](#int_state_halt) and [`INT_STATE_STS.`](#int_state_sts)

## INT_STATE_VAL
Internal state read/write access register
- Offset: `0x48`
- Reset default: `0x0`
- Reset mask: `0xffffffff`

### Fields

```wavejson
{"reg": [{"name": "INT_STATE_VAL", "bits": 32, "attr": ["rw"], "rotate": 0}], "config": {"lanes": 1, "fontsize": 10, "vspace": 80}}
```

|  Bits  |  Type  |  Reset  | Name                                           |
|:------:|:------:|:-------:|:-----------------------------------------------|
|  31:0  |   rw   |    x    | [INT_STATE_VAL](#int_state_val--int_state_val) |

### INT_STATE_VAL . INT_STATE_VAL
Reading this register will dump out the contents of the selected instance's internal state.
Writing this register overwrites the state word by word as the writes arrive.
Stopping before all 26 words have been written leaves the instance with a mix of restored and previous state words.
The internal state comprises the CTR_DRBG state (key/V/reseed counter/fips/instantiated) as well as the state of a Generate command paused mid-sequence (remaining block count, Generate flag and additional data).
Since this field is 816 bits wide, it will require 26 reads or writes of this register to access the entire field.
Every read and every write advances the internal read/write pointer (selects 32 bits of the 816 bit field), which wraps around to zero after 26 accesses.
Reads and writes share this pointer.
Writing [`INT_STATE_NUM`](#int_state_num) resets the pointer to zero, so every read or write sequence should be started by writing [`INT_STATE_NUM.`](#int_state_num)

Reserved bits are ignored on writes and read as 0.

Reads are accepted regardless of whether the instance is halted.
Restoring the state is only possible while the instance is halted.
If the state is internally updated while an access sequence is in progress, [`RECOV_ALERT_STS.INT_STATE_OVERWRITE_ALERT`](#recov_alert_sts) is raised.
To get a consistent snapshot, halt the instance via [`INT_STATE_HALT`](#int_state_halt) first.

Note that for [`INT_STATE_VAL`](#int_state_val) to provide read access to the internal state, [`CTRL.READ_INT_STATE`](#ctrl) needs to be set to `kMultiBitBool4True` and the [`INT_STATE_READ_ENABLE`](#int_state_read_enable) bit of the selected instance needs to be set.
For write access, [`CTRL.WRITE_INT_STATE`](#ctrl) needs to be set to `kMultiBitBool4True`, the [`INT_STATE_WRITE_ENABLE`](#int_state_write_enable) bit of the selected instance needs to be set and [`INT_STATE_STS.HALTED`](#int_state_sts) needs to be set.
Otherwise, the register reads as 0, writes are dropped and the pointer does not advance.

## FIPS_FORCE
FIPS/CC compliance flag forcing register
- Offset: `0x4c`
- Reset default: `0x0`
- Reset mask: `0x7`
- Register enable: [`REGWEN`](#regwen)

### Fields

```wavejson
{"reg": [{"name": "FIPS_FORCE", "bits": 3, "attr": ["rw"], "rotate": -90}, {"bits": 29}], "config": {"lanes": 1, "fontsize": 10, "vspace": 120}}
```

|  Bits  |  Type  |  Reset  | Name                                  |
|:------:|:------:|:-------:|:--------------------------------------|
|  31:3  |        |         | Reserved                              |
|  2:0   |   rw   |   0x0   | [FIPS_FORCE](#fips_force--fips_force) |

### FIPS_FORCE . FIPS_FORCE
Force the FIPS/CC compliance flag of individual instances to true.
This allows CSRNG to set the output FIPS/CC compliance flag to true despite running in fully deterministic mode (flag0 being true).
This can be useful e.g. for known-answer testing through entropy consumers accepting FIPS/CC compliant entropy only, or when firmware is used to derive FIPS/CC compliant entropy seeds.
After setting a particular bit to 1, the FIPS/CC compliance flag of the corresponding instance will be forced to true upon the next Instantiate or Reseed command.

Note that for this to work, [`CTRL.FIPS_FORCE_ENABLE`](#ctrl) needs to be set to kMultiBitBool4True.

## GEN_ABORT_REGWEN
Register write enable for [`GEN_ABORT`](#gen_abort)
- Offset: `0x50`
- Reset default: `0x1`
- Reset mask: `0x1`

### Fields

```wavejson
{"reg": [{"name": "GEN_ABORT_REGWEN", "bits": 1, "attr": ["rw0c"], "rotate": -90}, {"bits": 31}], "config": {"lanes": 1, "fontsize": 10, "vspace": 180}}
```

|  Bits  |  Type  |  Reset  | Name             | Description                                                                                                              |
|:------:|:------:|:-------:|:-----------------|:-------------------------------------------------------------------------------------------------------------------------|
|  31:1  |        |         |                  | Reserved                                                                                                                 |
|   0    |  rw0c  |   0x1   | GEN_ABORT_REGWEN | When true, the [`GEN_ABORT`](#gen_abort) register can be written. When false, it becomes read-only until the next reset. |

## GEN_ABORT
Generate command abort request register
- Reset default: `0x9`
- Reset mask: `0xf`
- Register enable: [`GEN_ABORT_REGWEN`](#gen_abort_regwen)

### Instances

| Name        | Offset   |
|:------------|:---------|
| GEN_ABORT_0 | 0x54     |
| GEN_ABORT_1 | 0x58     |
| GEN_ABORT_2 | 0x5c     |


### Fields

```wavejson
{"reg": [{"name": "GEN_ABORT", "bits": 4, "attr": ["rw1s"], "rotate": -90}, {"bits": 28}], "config": {"lanes": 1, "fontsize": 10, "vspace": 110}}
```

|  Bits  |  Type  |  Reset  | Name                               |
|:------:|:------:|:-------:|:-----------------------------------|
|  31:4  |        |         | Reserved                           |
|  3:0   |  rw1s  |   0x9   | [GEN_ABORT](#gen_abort--gen_abort) |

### GEN_ABORT . GEN_ABORT
Setting this field to kMultiBitBool4True requests aborting a Generate command that is currently in progress for this instance.
The instance is zeroed as a result.
It must be instantiated again before further Reseed, Update, or Generate commands can succeed.

This request is only accepted while a Generate command is actually in progress for this instance.
If no Generate command is in progress, the write is ignored and [`RECOV_ALERT_STS.GEN_ABORT_INVALID_ALERT`](#recov_alert_sts) is set instead.
If the instance is halted via [`INT_STATE_HALT`](#int_state_halt), the abort only takes effect once the instance is resumed.

## GEN_ABORT_STATUS
Generate command abort completion status register
- Reset default: `0x0`
- Reset mask: `0x1`

### Instances

| Name               | Offset   |
|:-------------------|:---------|
| GEN_ABORT_STATUS_0 | 0x60     |
| GEN_ABORT_STATUS_1 | 0x64     |
| GEN_ABORT_STATUS_2 | 0x68     |


### Fields

```wavejson
{"reg": [{"name": "GEN_ABORT_STATUS", "bits": 1, "attr": ["rw1c"], "rotate": -90}, {"bits": 31}], "config": {"lanes": 1, "fontsize": 10, "vspace": 180}}
```

|  Bits  |  Type  |  Reset  | Name             | Description                                                                                                                              |
|:------:|:------:|:-------:|:-----------------|:-----------------------------------------------------------------------------------------------------------------------------------------|
|  31:1  |        |         |                  | Reserved                                                                                                                                 |
|   0    |  rw1c  |   0x0   | GEN_ABORT_STATUS | This bit is set when a Generate command abort requested via [`GEN_ABORT`](#gen_abort) for this instance has completed. Write 1 to clear. |

## HW_EXC_STS
Hardware instance exception status register
- Offset: `0x6c`
- Reset default: `0x0`
- Reset mask: `0xffff`

### Fields

```wavejson
{"reg": [{"name": "HW_EXC_STS", "bits": 16, "attr": ["rw0c"], "rotate": 0}, {"bits": 16}], "config": {"lanes": 1, "fontsize": 10, "vspace": 80}}
```

|  Bits  |  Type  |  Reset  | Name                                  |
|:------:|:------:|:-------:|:--------------------------------------|
| 31:16  |        |         | Reserved                              |
|  15:0  |  rw0c  |   0x0   | [HW_EXC_STS](#hw_exc_sts--hw_exc_sts) |

### HW_EXC_STS . HW_EXC_STS
Reading this register indicates whether one of the CSRNG HW instances has
encountered an exception.  Each bit corresponds to a particular hardware
instance, with bit 0 corresponding to instance HW0, bit 1 corresponding
to instance HW1, and so forth. (To monitor the status of requests made
to the SW instance, check the [`SW_CMD_STS`](#sw_cmd_sts) register). Writing a zero to this register
resets the status bits.

## RECOV_ALERT_STS
Recoverable alert status register
- Offset: `0x70`
- Reset default: `0x0`
- Reset mask: `0x1f7ff`

### Fields

```wavejson
{"reg": [{"name": "ENABLE_FIELD_ALERT", "bits": 1, "attr": ["rw0c"], "rotate": -90}, {"name": "SW_APP_ENABLE_FIELD_ALERT", "bits": 1, "attr": ["rw0c"], "rotate": -90}, {"name": "READ_INT_STATE_FIELD_ALERT", "bits": 1, "attr": ["rw0c"], "rotate": -90}, {"name": "WRITE_INT_STATE_FIELD_ALERT", "bits": 1, "attr": ["rw0c"], "rotate": -90}, {"name": "FIPS_FORCE_ENABLE_FIELD_ALERT", "bits": 1, "attr": ["rw0c"], "rotate": -90}, {"name": "ACMD_FLAG0_FIELD_ALERT", "bits": 1, "attr": ["rw0c"], "rotate": -90}, {"name": "GEN_ABORT_INVALID_ALERT", "bits": 1, "attr": ["rw0c"], "rotate": -90}, {"name": "GEN_ABORT_FIELD_ALERT", "bits": 1, "attr": ["rw0c"], "rotate": -90}, {"name": "INT_STATE_HALT_FIELD_ALERT", "bits": 1, "attr": ["rw0c"], "rotate": -90}, {"name": "INT_STATE_OVERWRITE_ALERT", "bits": 1, "attr": ["rw0c"], "rotate": -90}, {"name": "INT_STATE_NUM_INVALID_ALERT", "bits": 1, "attr": ["rw0c"], "rotate": -90}, {"bits": 1}, {"name": "CS_BUS_CMP_ALERT", "bits": 1, "attr": ["rw0c"], "rotate": -90}, {"name": "CMD_STAGE_INVALID_ACMD_ALERT", "bits": 1, "attr": ["rw0c"], "rotate": -90}, {"name": "CMD_STAGE_INVALID_GEN_CMD_ALERT", "bits": 1, "attr": ["rw0c"], "rotate": -90}, {"name": "CMD_STAGE_INVALID_CMD_SEQ_ALERT", "bits": 1, "attr": ["rw0c"], "rotate": -90}, {"name": "CMD_STAGE_RESEED_CNT_ALERT", "bits": 1, "attr": ["rw0c"], "rotate": -90}, {"bits": 15}], "config": {"lanes": 1, "fontsize": 10, "vspace": 330}}
```

|  Bits  |  Type  |  Reset  | Name                                                                                 |
|:------:|:------:|:-------:|:-------------------------------------------------------------------------------------|
| 31:17  |        |         | Reserved                                                                             |
|   16   |  rw0c  |   0x0   | [CMD_STAGE_RESEED_CNT_ALERT](#recov_alert_sts--cmd_stage_reseed_cnt_alert)           |
|   15   |  rw0c  |   0x0   | [CMD_STAGE_INVALID_CMD_SEQ_ALERT](#recov_alert_sts--cmd_stage_invalid_cmd_seq_alert) |
|   14   |  rw0c  |   0x0   | [CMD_STAGE_INVALID_GEN_CMD_ALERT](#recov_alert_sts--cmd_stage_invalid_gen_cmd_alert) |
|   13   |  rw0c  |   0x0   | [CMD_STAGE_INVALID_ACMD_ALERT](#recov_alert_sts--cmd_stage_invalid_acmd_alert)       |
|   12   |  rw0c  |   0x0   | [CS_BUS_CMP_ALERT](#recov_alert_sts--cs_bus_cmp_alert)                               |
|   11   |        |         | Reserved                                                                             |
|   10   |  rw0c  |   0x0   | [INT_STATE_NUM_INVALID_ALERT](#recov_alert_sts--int_state_num_invalid_alert)         |
|   9    |  rw0c  |   0x0   | [INT_STATE_OVERWRITE_ALERT](#recov_alert_sts--int_state_overwrite_alert)             |
|   8    |  rw0c  |   0x0   | [INT_STATE_HALT_FIELD_ALERT](#recov_alert_sts--int_state_halt_field_alert)           |
|   7    |  rw0c  |   0x0   | [GEN_ABORT_FIELD_ALERT](#recov_alert_sts--gen_abort_field_alert)                     |
|   6    |  rw0c  |   0x0   | [GEN_ABORT_INVALID_ALERT](#recov_alert_sts--gen_abort_invalid_alert)                 |
|   5    |  rw0c  |   0x0   | [ACMD_FLAG0_FIELD_ALERT](#recov_alert_sts--acmd_flag0_field_alert)                   |
|   4    |  rw0c  |   0x0   | [FIPS_FORCE_ENABLE_FIELD_ALERT](#recov_alert_sts--fips_force_enable_field_alert)     |
|   3    |  rw0c  |   0x0   | [WRITE_INT_STATE_FIELD_ALERT](#recov_alert_sts--write_int_state_field_alert)         |
|   2    |  rw0c  |   0x0   | [READ_INT_STATE_FIELD_ALERT](#recov_alert_sts--read_int_state_field_alert)           |
|   1    |  rw0c  |   0x0   | [SW_APP_ENABLE_FIELD_ALERT](#recov_alert_sts--sw_app_enable_field_alert)             |
|   0    |  rw0c  |   0x0   | [ENABLE_FIELD_ALERT](#recov_alert_sts--enable_field_alert)                           |

### RECOV_ALERT_STS . CMD_STAGE_RESEED_CNT_ALERT
This bit is set when the maximum number of generate requests between reseeds is
exceeded.
The invalid generate command is ignored and CSRNG continues to operate.
Writing a zero resets this status bit.

### RECOV_ALERT_STS . CMD_STAGE_INVALID_CMD_SEQ_ALERT
This bit is set when an out of order command is received by the main state machine.
This happens when an instantiate command is sent for a state that was already
instantiated or when a reseed, generate or update command is sent for a state that
wasn't instantiated yet.
An uninstantiate command is always accepted.
The invalid command is ignored and CSRNG continues to operate.
Writing a zero resets this status bit.

### RECOV_ALERT_STS . CMD_STAGE_INVALID_GEN_CMD_ALERT
This bit is set when a Generate command is received with a `glen` field of zero.
The invalid command is ignored and CSRNG continues to operate.
Writing a zero resets this status bit.

### RECOV_ALERT_STS . CMD_STAGE_INVALID_ACMD_ALERT
This bit is set when an unsupported/illegal CSRNG command is received by the
main state machine.
The invalid command is ignored and CSRNG continues to operate.
Writing a zero resets this status bit.

### RECOV_ALERT_STS . CS_BUS_CMP_ALERT
This bit is set when the software application port genbits bus value is equal
to the prior valid value on the bus, indicating a possible attack.
Writing a zero resets this status bit.

### RECOV_ALERT_STS . INT_STATE_NUM_INVALID_ALERT
This bit is set when [`INT_STATE_NUM`](#int_state_num) is written with the index of a reserved instance.
The write is ignored and CSRNG continues to operate.
This bit is also set if the selected instance is invalid, which can only be caused by a fault.
Writing a zero resets this status bit.

### RECOV_ALERT_STS . INT_STATE_OVERWRITE_ALERT
This bit is set when CSRNG internally updates the state of the instance selected by [`INT_STATE_NUM`](#int_state_num) while an access sequence via [`INT_STATE_VAL`](#int_state_val) is in progress.
A sequence starts with the first access to [`INT_STATE_VAL`](#int_state_val) and ends with the 26th access, or earlier when it is aborted, e.g., when [`INT_STATE_NUM`](#int_state_num) is written.
The words read or written in that sequence may therefore be inconsistent.
Writing a zero resets this status bit.

### RECOV_ALERT_STS . INT_STATE_HALT_FIELD_ALERT
This bit is set when the [`INT_STATE_HALT`](#int_state_halt) register is set to a value other than
kMultiBitBool4True or kMultiBitBool4False.
Writing a zero resets this status bit.

### RECOV_ALERT_STS . GEN_ABORT_FIELD_ALERT
This bit is set when a field of the [`GEN_ABORT`](#gen_abort) register is set to a value other than kMultiBitBool4True or kMultiBitBool4False.
Writing a zero resets this status bit.

### RECOV_ALERT_STS . GEN_ABORT_INVALID_ALERT
This bit is set when a field of the [`GEN_ABORT`](#gen_abort) register is set to kMultiBitBool4True for an instance that does not currently have a Generate command in progress.
The write is ignored and CSRNG continues to operate.
Writing a zero resets this status bit.

### RECOV_ALERT_STS . ACMD_FLAG0_FIELD_ALERT
This bit is set when the FLAG0 field in the Application Command is set to
a value other than kMultiBitBool4True or kMultiBitBool4False.
Writing a zero resets this status bit.

### RECOV_ALERT_STS . FIPS_FORCE_ENABLE_FIELD_ALERT
This bit is set when the FIPS_FORCE_ENABLE field in the [`CTRL`](#ctrl) register is set to a value other than kMultiBitBool4True or kMultiBitBool4False.
Writing a zero resets this status bit.

### RECOV_ALERT_STS . WRITE_INT_STATE_FIELD_ALERT
This bit is set when the WRITE_INT_STATE field in the [`CTRL`](#ctrl) register is set to
a value other than kMultiBitBool4True or kMultiBitBool4False.
Writing a zero resets this status bit.

### RECOV_ALERT_STS . READ_INT_STATE_FIELD_ALERT
This bit is set when the READ_INT_STATE field in the [`CTRL`](#ctrl) register is set to
a value other than kMultiBitBool4True or kMultiBitBool4False.
Writing a zero resets this status bit.

### RECOV_ALERT_STS . SW_APP_ENABLE_FIELD_ALERT
This bit is set when the SW_APP_ENABLE field in the [`CTRL`](#ctrl) register is set to
a value other than kMultiBitBool4True or kMultiBitBool4False.
Writing a zero resets this status bit.

### RECOV_ALERT_STS . ENABLE_FIELD_ALERT
This bit is set when the ENABLE field in the [`CTRL`](#ctrl) register is set to
a value other than kMultiBitBool4True or kMultiBitBool4False.
Writing a zero resets this status bit.

## ERR_CODE
Hardware detection of error conditions status register
- Offset: `0x74`
- Reset default: `0x0`
- Reset mask: `0x76700003`

### Fields

```wavejson
{"reg": [{"name": "SFIFO_CMD_ERR", "bits": 1, "attr": ["ro"], "rotate": -90}, {"name": "SFIFO_GENBITS_ERR", "bits": 1, "attr": ["ro"], "rotate": -90}, {"bits": 18}, {"name": "CMD_STAGE_SM_ERR", "bits": 1, "attr": ["ro"], "rotate": -90}, {"name": "MAIN_SM_ERR", "bits": 1, "attr": ["ro"], "rotate": -90}, {"name": "CTR_DRBG_SM_ERR", "bits": 1, "attr": ["ro"], "rotate": -90}, {"bits": 2}, {"name": "AES_CIPHER_SM_ERR", "bits": 1, "attr": ["ro"], "rotate": -90}, {"name": "CTR_ERR", "bits": 1, "attr": ["ro"], "rotate": -90}, {"bits": 1}, {"name": "FIFO_WRITE_ERR", "bits": 1, "attr": ["ro"], "rotate": -90}, {"name": "FIFO_READ_ERR", "bits": 1, "attr": ["ro"], "rotate": -90}, {"name": "FIFO_STATE_ERR", "bits": 1, "attr": ["ro"], "rotate": -90}, {"bits": 1}], "config": {"lanes": 1, "fontsize": 10, "vspace": 190}}
```

|  Bits  |  Type  |  Reset  | Name                                              |
|:------:|:------:|:-------:|:--------------------------------------------------|
|   31   |        |         | Reserved                                          |
|   30   |   ro   |   0x0   | [FIFO_STATE_ERR](#err_code--fifo_state_err)       |
|   29   |   ro   |   0x0   | [FIFO_READ_ERR](#err_code--fifo_read_err)         |
|   28   |   ro   |   0x0   | [FIFO_WRITE_ERR](#err_code--fifo_write_err)       |
|   27   |        |         | Reserved                                          |
|   26   |   ro   |   0x0   | [CTR_ERR](#err_code--ctr_err)                     |
|   25   |   ro   |   0x0   | [AES_CIPHER_SM_ERR](#err_code--aes_cipher_sm_err) |
| 24:23  |        |         | Reserved                                          |
|   22   |   ro   |   0x0   | [CTR_DRBG_SM_ERR](#err_code--ctr_drbg_sm_err)     |
|   21   |   ro   |   0x0   | [MAIN_SM_ERR](#err_code--main_sm_err)             |
|   20   |   ro   |   0x0   | [CMD_STAGE_SM_ERR](#err_code--cmd_stage_sm_err)   |
|  19:2  |        |         | Reserved                                          |
|   1    |   ro   |   0x0   | [SFIFO_GENBITS_ERR](#err_code--sfifo_genbits_err) |
|   0    |   ro   |   0x0   | [SFIFO_CMD_ERR](#err_code--sfifo_cmd_err)         |

### ERR_CODE . FIFO_STATE_ERR
This bit will be set to one when any of the source bits (bits 0 through 15 of this
this register) are asserted as a result of an error pulse generated from
any FIFO where both the empty and full status bits are set.
This bit will stay set until the next reset.

### ERR_CODE . FIFO_READ_ERR
This bit will be set to one when any of the source bits (bits 0 through 15 of this
this register) are asserted as a result of an error pulse generated from
any empty FIFO that has received a read pulse.
This bit will stay set until the next reset.

### ERR_CODE . FIFO_WRITE_ERR
This bit will be set to one when any of the source bits (bits 0 through 15 of this
this register) are asserted as a result of an error pulse generated from
any full FIFO that has received a write pulse, or from a word written to
[`CMD_REQ`](#cmd_req) while [`SW_CMD_STS.CMD_RDY`](#sw_cmd_sts) is low.
This bit will stay set until the next reset.

### ERR_CODE . CTR_ERR
This bit will be set to one when a mismatch in any of the hardened counters
has been detected.
This error will signal a fatal alert, and also an interrupt if enabled.
This bit will stay set until the next reset.

### ERR_CODE . AES_CIPHER_SM_ERR
This bit will be set to one when an AES fatal error has been detected.
This error will signal a fatal alert, and also an interrupt if enabled.
This bit will stay set until the next reset.

### ERR_CODE . CTR_DRBG_SM_ERR
This bit will be set to one when an illegal state has been detected for the
ctr_drbg state machine. This error will signal a fatal alert, and also
an interrupt if enabled.
This bit will stay set until the next reset.

### ERR_CODE . MAIN_SM_ERR
This bit will be set to one when an illegal state has been detected for the
main state machine. This error will signal a fatal alert, and also
an interrupt if enabled.
This bit will stay set until the next reset.

### ERR_CODE . CMD_STAGE_SM_ERR
This bit will be set to one when an illegal state has been detected for the
command stage state machine. This error will signal a fatal alert, and also
an interrupt if enabled.
This bit will stay set until the next reset.

### ERR_CODE . SFIFO_GENBITS_ERR
This bit will be set to one when an error has been detected for the
command stage genbits FIFO. The type of error is reflected in the type status
bits (bits 28 through 30 of this register).
This bit will stay set until the next reset.

### ERR_CODE . SFIFO_CMD_ERR
This bit will be set to one when an error has been detected for the
command stage command FIFO. The type of error is reflected in the type status
bits (bits 28 through 30 of this register).
This includes words written to [`CMD_REQ`](#cmd_req) while [`SW_CMD_STS.CMD_RDY`](#sw_cmd_sts) is low.
This bit will stay set until the next reset.

## ERR_CODE_TEST
Test error conditions register
- Offset: `0x78`
- Reset default: `0x0`
- Reset mask: `0x1f`
- Register enable: [`REGWEN`](#regwen)

### Fields

```wavejson
{"reg": [{"name": "ERR_CODE_TEST", "bits": 5, "attr": ["rw"], "rotate": -90}, {"bits": 27}], "config": {"lanes": 1, "fontsize": 10, "vspace": 150}}
```

|  Bits  |  Type  |  Reset  | Name                                           |
|:------:|:------:|:-------:|:-----------------------------------------------|
|  31:5  |        |         | Reserved                                       |
|  4:0   |   rw   |   0x0   | [ERR_CODE_TEST](#err_code_test--err_code_test) |

### ERR_CODE_TEST . ERR_CODE_TEST
Setting this field will set the bit number for which an error
will be forced in the hardware. This bit number is that same one
found in the [`ERR_CODE`](#err_code) register. The action of writing this
register will force an error pulse. The sole purpose of this
register is to test that any error properly propagates to either
an interrupt or an alert.

## MAIN_SM_STATE
Main state machine state debug register
- Offset: `0x7c`
- Reset default: `0x17`
- Reset mask: `0x3f`

### Fields

```wavejson
{"reg": [{"name": "MAIN_SM_STATE", "bits": 6, "attr": ["ro"], "rotate": -90}, {"bits": 26}], "config": {"lanes": 1, "fontsize": 10, "vspace": 150}}
```

|  Bits  |  Type  |  Reset  | Name          | Description                                                                                                        |
|:------:|:------:|:-------:|:--------------|:-------------------------------------------------------------------------------------------------------------------|
|  31:6  |        |         |               | Reserved                                                                                                           |
|  5:0   |   ro   |  0x17   | MAIN_SM_STATE | This is the state of the CSRNG main state machine. See the RTL file `csrng_main_sm` for the meaning of the values. |

## INT_STATE_WRITE_ENABLE_REGWEN
Internal state write enable REGWEN register
- Offset: `0x80`
- Reset default: `0x1`
- Reset mask: `0x1`

### Fields

```wavejson
{"reg": [{"name": "INT_STATE_WRITE_ENABLE_REGWEN", "bits": 1, "attr": ["rw0c"], "rotate": -90}, {"bits": 31}], "config": {"lanes": 1, "fontsize": 10, "vspace": 310}}
```

|  Bits  |  Type  |  Reset  | Name                          | Description                                                                                                                                       |
|:------:|:------:|:-------:|:------------------------------|:--------------------------------------------------------------------------------------------------------------------------------------------------|
|  31:1  |        |         |                               | Reserved                                                                                                                                          |
|   0    |  rw0c  |   0x1   | INT_STATE_WRITE_ENABLE_REGWEN | INT_STATE_WRITE_ENABLE register configuration enable bit. If this is cleared to 0, the INT_STATE_WRITE_ENABLE register cannot be written anymore. |

## INT_STATE_WRITE_ENABLE
Internal state write enable register
- Offset: `0x84`
- Reset default: `0x7`
- Reset mask: `0x7`
- Register enable: [`INT_STATE_WRITE_ENABLE_REGWEN`](#int_state_write_enable_regwen)

### Fields

```wavejson
{"reg": [{"name": "INT_STATE_WRITE_ENABLE", "bits": 3, "attr": ["rw"], "rotate": -90}, {"bits": 29}], "config": {"lanes": 1, "fontsize": 10, "vspace": 240}}
```

|  Bits  |  Type  |  Reset  | Name                                                                      |
|:------:|:------:|:-------:|:--------------------------------------------------------------------------|
|  31:3  |        |         | Reserved                                                                  |
|  2:0   |   rw   |   0x7   | [INT_STATE_WRITE_ENABLE](#int_state_write_enable--int_state_write_enable) |

### INT_STATE_WRITE_ENABLE . INT_STATE_WRITE_ENABLE
Per-instance internal state write enable.
Defines whether the internal state of the corresponding instance can be written via [`INT_STATE_VAL.`](#int_state_val)
Writes for an instance whose bit is cleared are dropped.
Note that writing additionally requires [`CTRL.WRITE_INT_STATE`](#ctrl) to be set to `kMultiBitBool4True`.

## INT_STATE_HALT_ENABLE_REGWEN
Internal state halt enable REGWEN register
- Offset: `0x88`
- Reset default: `0x1`
- Reset mask: `0x1`

### Fields

```wavejson
{"reg": [{"name": "INT_STATE_HALT_ENABLE_REGWEN", "bits": 1, "attr": ["rw0c"], "rotate": -90}, {"bits": 31}], "config": {"lanes": 1, "fontsize": 10, "vspace": 300}}
```

|  Bits  |  Type  |  Reset  | Name                         | Description                                                                                                                                     |
|:------:|:------:|:-------:|:-----------------------------|:------------------------------------------------------------------------------------------------------------------------------------------------|
|  31:1  |        |         |                              | Reserved                                                                                                                                        |
|   0    |  rw0c  |   0x1   | INT_STATE_HALT_ENABLE_REGWEN | INT_STATE_HALT_ENABLE register configuration enable bit. If this is cleared to 0, the INT_STATE_HALT_ENABLE register cannot be written anymore. |

## INT_STATE_HALT_ENABLE
Internal state halt enable register
- Offset: `0x8c`
- Reset default: `0x7`
- Reset mask: `0x7`
- Register enable: [`INT_STATE_HALT_ENABLE_REGWEN`](#int_state_halt_enable_regwen)

### Fields

```wavejson
{"reg": [{"name": "INT_STATE_HALT_ENABLE", "bits": 3, "attr": ["rw"], "rotate": -90}, {"bits": 29}], "config": {"lanes": 1, "fontsize": 10, "vspace": 230}}
```

|  Bits  |  Type  |  Reset  | Name                  | Description                                                                                                                                                                                                                               |
|:------:|:------:|:-------:|:----------------------|:------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------|
|  31:3  |        |         |                       | Reserved                                                                                                                                                                                                                                  |
|  2:0   |   rw   |   0x7   | INT_STATE_HALT_ENABLE | Per-instance internal state halt enable. Defines whether the corresponding instance can be halted via [`INT_STATE_HALT.`](#int_state_halt) Setting [`INT_STATE_HALT`](#int_state_halt) has no effect on an instance whose bit is cleared. |

## INT_STATE_HALT
Internal state halt register
- Offset: `0x90`
- Reset default: `0x9`
- Reset mask: `0xf`

### Fields

```wavejson
{"reg": [{"name": "INT_STATE_HALT", "bits": 4, "attr": ["rw"], "rotate": -90}, {"bits": 28}], "config": {"lanes": 1, "fontsize": 10, "vspace": 160}}
```

|  Bits  |  Type  |  Reset  | Name                                              |
|:------:|:------:|:-------:|:--------------------------------------------------|
|  31:4  |        |         | Reserved                                          |
|  3:0   |   rw   |   0x9   | [INT_STATE_HALT](#int_state_halt--int_state_halt) |

### INT_STATE_HALT . INT_STATE_HALT
While this field is set to kMultiBitBool4True, the instance selected by [`INT_STATE_NUM`](#int_state_num) halts and [`INT_STATE_NUM`](#int_state_num) cannot be written.
The instance first completes the command in progress and any commands already queued for it.
A Generate command is instead halted as soon as the block currently being generated is complete.
If this is the final block, the command is acknowledged after resuming, once the block has been read out.
While halted, the instance accepts no new commands: EDN requests are back-pressured and [`SW_CMD_STS.CMD_RDY`](#sw_cmd_sts) is low for the software instance.
This requires the bit of the selected instance in [`INT_STATE_HALT_ENABLE`](#int_state_halt_enable) to be set, otherwise the instance is not halted.
Poll [`INT_STATE_STS.HALTED`](#int_state_sts), or wait for [`INTR_STATE.CS_CMD_REQ_DONE`](#intr_state), to know when the instance has halted.
Setting this field to kMultiBitBool4False resumes the command processing of the instance.

## INT_STATE_STS
Internal state halt status register
- Offset: `0x94`
- Reset default: `0x0`
- Reset mask: `0x7`

### Fields

```wavejson
{"reg": [{"name": "HALTED", "bits": 1, "attr": ["ro"], "rotate": -90}, {"name": "GENBITS_VLD", "bits": 1, "attr": ["ro"], "rotate": -90}, {"name": "GEN_IN_PROGRESS", "bits": 1, "attr": ["ro"], "rotate": -90}, {"bits": 29}], "config": {"lanes": 1, "fontsize": 10, "vspace": 170}}
```

|  Bits  |  Type  |  Reset  | Name                                               |
|:------:|:------:|:-------:|:---------------------------------------------------|
|  31:3  |        |         | Reserved                                           |
|   2    |   ro   |   0x0   | [GEN_IN_PROGRESS](#int_state_sts--gen_in_progress) |
|   1    |   ro   |   0x0   | [GENBITS_VLD](#int_state_sts--genbits_vld)         |
|   0    |   ro   |   0x0   | [HALTED](#int_state_sts--halted)                   |

### INT_STATE_STS . GEN_IN_PROGRESS
Reflects whether a Generate command is in progress for the instance selected by [`INT_STATE_NUM.`](#int_state_num)
While the instance is halted, this bit stays constant and indicates whether a Generate command can be aborted via [`GEN_ABORT.`](#gen_abort)

### INT_STATE_STS . GENBITS_VLD
Reflects whether generated bits of the instance selected by [`INT_STATE_NUM`](#int_state_num) are waiting to be read by the consumer.
The consumer can still read these bits while the instance is halted.
Restoring the internal state via [`INT_STATE_VAL`](#int_state_val) discards any generated bits that have not been read yet.

### INT_STATE_STS . HALTED
Reflects whether the instance selected by [`INT_STATE_NUM`](#int_state_num) has quiesced following [`INT_STATE_HALT`](#int_state_halt), such that its internal state stays constant while it is read/written via [`INT_STATE_VAL.`](#int_state_val)
Also see [`INTR_STATE.CS_CMD_REQ_DONE`](#intr_state), which fires when an instance has halted.

## SEED_CLEAR
Seed clear register
- Offset: `0x98`
- Reset default: `0x0`
- Reset mask: `0x1`

### Fields

```wavejson
{"reg": [{"name": "SEED_CLEAR", "bits": 1, "attr": ["rw1s"], "rotate": -90}, {"bits": 31}], "config": {"lanes": 1, "fontsize": 10, "vspace": 120}}
```

|  Bits  |  Type  |  Reset  | Name                                  |
|:------:|:------:|:-------:|:--------------------------------------|
|  31:1  |        |         | Reserved                              |
|   0    |  rw1s  |   0x0   | [SEED_CLEAR](#seed_clear--seed_clear) |

### SEED_CLEAR . SEED_CLEAR
Writing 1 discards the seed held by CSRNG, after which CSRNG requests a new seed from ENTROPY_SRC if CSRNG is enabled.
This is needed after reconfiguring ENTROPY_SRC while CSRNG stays enabled, as the held seed was produced with the old configuration.
A seed that has already been granted to an instantiate or reseed command is not discarded and is used by that command.
If CSRNG holds no seed, the write has no effect.


<!-- END CMDGEN -->
