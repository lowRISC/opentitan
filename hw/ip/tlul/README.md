# TileLink-UL Bus Specification

# Overview

This document specifies the bus functionality within a Comportable top level system.
This includes the TileLink Uncached Lightweight (TL-UL) bus protocol and all hardware IP that supports creating the network on chip within that framework.

## Features

- Support for multiple bus hosts and bus devices<sup>1</sup>
- Support for multiple clock domains
- Support for multiple outstanding requests
- Support for pipeline stages incl. optional passthrough behavior separately controllable for request and response side on a per-port basis
- Support for end-to-end bus integrity
- Extendability for 32b or 64b data widths
- Extendability for flexible address widths
- Low pin-count / area overhead
- Support for transaction sizes up to bus width (byte, 2B, 4B); no
  support for bursts
- Suite of bus primitives to aid in fast fabric generation
- Memory adapter primitives with optional security features:
  - Readback mode (runtime configurable)
  - Per-word XOR address infection of data
  - Sub-word writes via read-modify-write operations
  - Integrity checking for reads of read-modify-write operations (runtime configurable)
  - Register Access Control List (RACL)

<sup>1</sup>lowRISC is avoiding the fraught terms master/slave and defaulting
to host/device where applicable.

## Supported Parameter Sets

The bus fabric is highly parameterizable which results in TL-UL crossbars implementations which are very specific to the Comportable top level at hand.
See the [tlgen reference manual](../../../util/tlgen/README.md) for details.
Therefore, not only the crossbars but also their verification collateral is generated on a per-instantiation and top-level basis.
Each crossbar instantiation needs to be verified and signed off separately.

In contrast, other TL-UL primitives such as the memory adapter primitives are verified and signed off as part of the Comportable hardware IP blocks instantiating them.

## Description

For chip-level interconnect, Comportable devices are using
[TileLink](https://static.dev.sifive.com/docs/tilelink/tilelink-spec-1.7-draft.pdf)
as its bus fabric protocol. For the purposes of our performance
requirement needs, the Uncached Lightweight (TL-UL) variant is
sufficient. There is one minor modification to add the user extensions. This
is highlighted below, but otherwise all functionality follows the official
specification. The main signal names are kept the same as TL-UL and the
user extension signal groups follow the same timing and naming conventions
used in the TL-UL specification. Existing TL-UL IP blocks may be used
directly in devices that do not need the additional sideband signals,
or can be straightforwardly adapted to use the added features.

TL-UL is a lightweight bus that combines the point-to-point
split-transaction features of the powerful TileLink (or AMBA AXI)
5-channel bus without the high pin-count overhead. It is intended to be
about on par of pincount with APB but with the transaction performance of
AXI-4, modulo the following assumptions.

- Only one request (read or write) per cycle
- Only one response (read or write) per cycle
- No burst transactions

Bus primitives are provided in the lowRISC IP library. These are
described later in this document. These primitives can be combined to form
a flexible crossbar of any M hosts to any N devices. As of this writing,
these crossbars are generated programmatically through usage of configuration files.
See the [tlgen reference manual](../../../util/tlgen/README.md) for more details.

## Compatibility

With the exception of the user extensions, the bus is
compliant with TileLink-UL. The bus primitives, hosts and peripherals
developed using the extended specification can be used with
blocks using the base specification. As a receiver baseline blocks
ignore the user signals and as a
source will generate a project-specific default value. Alternatively,
the blocks can be easily modified to make use of the user extensions.

# Theory of Operations

## Signals

The table below lists all of the TL-UL signals. "Direction" is
w.r.t. a bus host, signals marked as output will be in the verilog
`typedef struct` tagged as host-to-device (`tl_h2d_t`) and those marked
as input will be in the device-to-host struct (`tl_d2h_t`). The literal
`typedef structs` follow. Size qualifiers are described below. The table
and structs include the additional (non-TL-UL standard) user extension
signals per direction to carry chip specific user bits.

The function of the user bits are separately described in a separate table.

| Signal Name | Direction | Description |
| --- | --- | --- |
| `a_valid`           | output | Request from host is valid |
| `a_ready`           | input  | Request from host is accepted by device |
| `a_opcode[2:0]`     | output | Request opcode (read, write, or partial write) |
| `a_param[2:0]`      | output | unused |
| `a_address[AW-1:0]` | output | Request address of configurable width |
| `a_data[DW-1:0]`    | output | Write request data of configurable width |
| `a_source[AIW-1:0]` | output | Request identifier of configurable width |
| `a_size[SZW-1:0]`   | output | Request size (requested size is 2^`a_size`, thus 0 = byte, 1 = 16b, 2 = 32b, 3 = 64b, etc) |
| `a_mask[DBW-1:0]`   | output | Read/write strobe, one bit per byte indicating which lanes of data are valid for this read/write request |
| `a_user[AUW-1:0]`   | output | Request attributes of configurable width; includes `cmd_intg` and `data_intg` for end-to-end bus integirty scheme. **This is an augmentation to the TL-UL specification.** |
| `d_valid`           | input  | Response from device is valid |
| `d_ready`           | output | Response from device is accepted by host |
| `d_opcode[2:0]`     | input  | Response opcode (Ack or Data) |
| `d_error`           | input  | Response is in error |
| `d_param[2:0]`      | input  | Response parameter (unused) |
| `d_size[SZW-1:0]`   | input  | Response data size |
| `d_data[DW-1:0]`    | input  | Response data of configurable width |
| `d_source[AIW-1:0]` | input  | Bouncing of request ID of configurable width |
| `d_sink[DIW-1:0]`   | input  | Response ID of configurable width (currently always driven to 0) |
| `d_user[DUW-1:0]`   | input  | Response attributes of configurable width; includes `rsp_intg` and `data_intg` for the end-to-end bus integrity scheme. **This is an augmentation to the TL-UL specification.** |

The `a_user` bus contains several signals
- `rsvd`       - a field of configurable width reserved for integrators, can be used to e.g. transport RACL-related parameters
- `instr_type` - controls whether the transaction is an instruction fetch type
- `cmd_intg`   - carries the command integrity of the transaction
- `data_intg`  - carries the write data integrity of the transaction

The `d_user` bus contains several signals
- `rsp_intg`   - carries the response integrity of the transaction
- `data_intg`  - carries the read data integrity of the transaction

The user bus is primarily used to distinguish data / instruction transactions while also supporting the end-to-end bus integrity scheme.

There are eight bus width parameters, defined here. Some are generated
widths based upon the other parameter sizes.

- `AW`: width of address bus, default 32
- `DW`: width of data bus, default 32
- `AIW`: width of address source (ID) bus, default 8
- `DIW`: width of sink bits, default 1
- `AUW`: width of `a_user` bus, default 23
- `DUW`: width of `d_user` bus, default 14
- `DBW`: number of data bytes, generated == `DW/8`
- `SZW`: size width, covers 2^(x) <= `DBW`; (2 bit for 4B)

All widths are expected to be fixed for an entire top level design and referred
to in (what is currently called) `top_pkg`. The contents of `top_pkg`
(to define the widths) and `tlul_pkg` (to define the bus structs) are
given below.

### Reset Timing

Section 3.2.2 of the
[TileLink specification (1.7.1)](https://sifive.cdn.prismic.io/sifive%2F57f93ecf-2c42-46f7-9818-bcdd7d39400a_tilelink-spec-1.7.1.pdf)
has a requirement on TL-UL hosts ("masters" in TileLink terminology) that "`valid` signals must be driven LOW for at least 100 cycles while reset is asserted."
The TL-UL collateral within this library does **not** have this requirement on its TL-UL host drivers.
TL-UL devices within the library can tolerate shorter reset windows.
(See the reset section of the [Comportability Specification](../../../doc/contributing/hw/comportability/README.md)
for details on reset requirements.)

### Signal and Struct Definitions

The following shows Verilog structs to define the above parameters
and signals.

```systemverilog
package top_pkg;
  localparam int TL_AW=32;
  localparam int TL_DW=32;    // = TL_DBW * 8; TL_DBW must be a power-of-two
  localparam int TL_AIW=8;    // a_source, d_source
  localparam int TL_DIW=1;    // d_sink
  localparam int TL_AUW=23;   // a_user
  localparam int TL_DUW=14;   // d_user
  localparam int TL_DBW=(TL_DW>>3);
  localparam int TL_SZW=$clog2($clog2(TL_DBW)+1);
endpackage
```

```systemverilog
package tlul_pkg;
  typedef enum logic [2:0] {
    PutFullData    = 3'h 0,
    PutPartialData = 3'h 1,
    Get            = 3'h 4
  } tl_a_op_e;
  typedef enum logic [2:0] {
    AccessAck     = 3'h 0,
    AccessAckData = 3'h 1
  } tl_d_op_e;

  typedef struct packed {
    logic [RsvdWidth-1:0]       rsvd;
    prim_mubi_pkg::mubi4_t      instr_type;
    logic [H2DCmdIntgWidth-1:0] cmd_intg;
    logic [DataIntgWidth-1:0]   data_intg;
  } tl_a_user_t;

  typedef struct packed {
    prim_mubi_pkg::mubi4_t        instr_type;
    logic   [top_pkg::TL_AW-1:0]  addr;
    tl_a_op_e                     opcode;
    logic  [top_pkg::TL_DBW-1:0]  mask;
  } tl_h2d_cmd_intg_t;

  typedef struct packed {
    logic                         a_valid;
    tl_a_op_e                     a_opcode;
    logic                  [2:0]  a_param;
    logic  [top_pkg::TL_SZW-1:0]  a_size;
    logic  [top_pkg::TL_AIW-1:0]  a_source;
    logic   [top_pkg::TL_AW-1:0]  a_address;
    logic  [top_pkg::TL_DBW-1:0]  a_mask;
    logic   [top_pkg::TL_DW-1:0]  a_data;
    tl_a_user_t                   a_user;

    logic                         d_ready;
  } tl_h2d_t;

  typedef struct packed {
    logic [D2HRspIntgWidth-1:0]    rsp_intg;
    logic [DataIntgWidth-1:0]      data_intg;
  } tl_d_user_t;

  typedef struct packed {
    tl_d_op_e                     opcode;
    logic  [top_pkg::TL_SZW-1:0]  size;
    logic                         error;
  } tl_d2h_rsp_intg_t;

  typedef struct packed {
    logic                         d_valid;
    tl_d_op_e                     d_opcode;
    logic                  [2:0]  d_param;
    logic  [top_pkg::TL_SZW-1:0]  d_size;   // Bouncing back a_size
    logic  [top_pkg::TL_AIW-1:0]  d_source;
    logic  [top_pkg::TL_DIW-1:0]  d_sink;
    logic   [top_pkg::TL_DW-1:0]  d_data;
    tl_d_user_t                   d_user;
    logic                         d_error;

    logic                         a_ready;
  } tl_d2h_t;

endpackage
```

### Usage of Signals

#### Usage of Address

All signaling for host-request routing is encapsulated in the `a_address` signal.
(See section 5.3 of the TileLink specification).
For a bus host to designate which device it is talking to, it only needs to indicate the correct device register/memory address.
The other host signals (namely `a_source` and `a_user`) do not enter into the address calculation.
All request steering must thus be made as a function of the address.
The TL-UL hosts within the project always emit addresses aligned to the bus width.

#### Usage of Source and Sink ID Bits

The `a_source` and `d_source` signals are used to steer the response from
a device back to a host through bus primitives. (See primitives section
that follows). It can also be used to ascribe request identifiers by a
host when response reordering is required (since TL-UL does not guarantee
in-order responses). For permission detection, static host identifiers
will be transmitted in the user field (see below).

Some bus primitives, such as `M:1` sockets, need to add source bits
during request routing in order to be able to correctly route the
response. For instance, if one destination is addressed by N potential
hosts, log<sub>2</sub>N more source ID bits need to be added to the
outgoing request. The fabric architect needs to ensure that the attribute
`AIW` is big enough to cover the number of outstanding requests hosts
can make and the maximum source ID growth that could be added by bus
primitives. At this time, `AIW` is assumed to be 8 bits, but
this is likely overkill. The fabric also needs to allow for how many host
ID bits are needed, for instance if converting from an AXI host that uses
`RID` or `WID`, enough bits must be provided to maintain those ID values.

##### Source ID growth

When a bus primitive needs to add source ID bits, it shifts left the
incoming `a_source` and post-pends its necessary sub-source bits. For
instance, if a 5:1 socket is needed, 3 sub-source bits are generated to
distinguish between hosts 0 through 4. So an 8-bit outgoing `a_source`
would be `{a_source_inbound[4:0],subsource[2:0]}`. When the response
returns, those 3 sub-source bits are shifted off, with `'0'` bits
shifted into the top, and returned to the originator's `d_source`. It
is recommended to have assertions in place to ensure no significant bits
of `a_source` are lost in `M:1` sockets. See the `M:1` socket primitive
for more details.

##### Source ID requirements for host elements

The potential for source ID growth (and contraction in the response)
implies that hosts may only use the low bits of the identifier and cannot
assume the entire `AIW` bits will be returned intact. If there are any hosts
that need more source bits returned than the host's maximum number of
outstanding transactions (for example the host uses some source bits as
internal sub-unit identifiers and some bits as transaction IDs from that
subunit) then the `AIW` value needs to be set accordingly.

##### Source ID requirements for device elements

All bus devices must simply return the associated `a_source` on the
response `d_source` bus.

##### Source ID requirements for bus primitives

Most bus primitives simply pass source ID bits opaquely from host end to
device end. The exception is for `M:1` sockets (see ID growth above). Other
elements (`1:N` sockets, domain crossing FIFOs, etc) should not modify
the `a_source` and `d_source` values, but pass them along.

##### Sink ID Usage

At this time there is no defined use for `d_sink`, but the TileLink-UL
protocol allows configurable bits to be passed back to the host to
indicate who responded. In theory this could be used as a security
guarantee, to ensure that the appropriate responder was targeted. At
this time the configurable width for sink is turned down to one bit.

#### Usage of User Bits

User bits are added to the TileLink-UL specification in order to prepare
for command and response modification in future IP. These are effectively
modifiers to the transactions that can qualify the request and the
response. The user bits follow the same timing as the source ID bits:
`a_user` matches `a_source` and `d_user` matches `d_source`. Usage of
user bits within a project must be assigned project-wide, but the bus
fabric does not rely on them for transport, and should pass the user
bits on blindly. Bus hosts and devices must understand their usage and
apply them appropriately.

The following list gives examples of future usage for `a_user` and
`d_user` bits.

- `a_user` modifications
  - Instruction Type
    - This indicates whether the transaction originates from a code fetch or data fetch.
    - This attribute is used by downstream consumers to provide separate privilege control based on transaction type.
  - Command Integrity
    - This is the calculated integrity of the instruction type, transaction address, transaction op code and mask.
    - The integrity is checked by downstream consumers to ensure the transaction has not been tampered.

  - Data Integrity
    - This is calculated integrity of the write data.
    - The integrity is checked by downstream consumers to ensure the transaction has not been tampered.

- `d_user` modifications
  - Response Integrity
    - This is the calculated integrity of the response op code, response size and response error.
    - This integrity is checked by the transaction originator to ensure the response has not been tampered.

  - Data Integrity
    - This is the calculated integrity of the response read data.
    - This integrity is checked by the transaction originator to ensure the response has not been tampered.

#### Usage of Opcode, Size and Mask

The request opcode (`a_opcode`) can designate between a write (`'Put'`)
and a read (`'Get'`) transaction. Writes can be designated as full
(`'PutFullData'`) or partial (`'PutPartialData'`) within the opcode
space. The request size (`a_size`) and mask (`a_mask`) is defined for
all read and write operations.
The TL-UL hosts within the project always emit addresses aligned to the bus width and define a static request size equal to one bus word (`a_size`).
More specifically, `a_size` is fixed to `'h2` to indicate 32-bit transactions.
They use the mask (`a_mask`) to define which bytes of the transaction are valid.

Opcode (`a_opcode`) definitions are
shown below. Responses also have opcodes (`d_opcode`) to indicate read
response (`'AccessAckData'`) and write response (`'AccessAck'`). Error
indications are available on either with the `d_error` bit. Each bus
device has an option to support or not support the full variety of
bus transaction sizes. Their support will be documented in the device
specification.

It should be noted that, even though non-contiguous `a_mask` values like
`0b1001` are permitted by the TL-UL spec, the TL-UL hosts within this project
**do not leverage non-contiguous masks**. I.e., the TL-UL hosts will only assert
`a_mask` values from the following restricted set for 32-bit transfers:
```
{'b0000, 'b0001, 'b0010, 'b0100, 'b1000, 'b0011, 'b0110, 'b1100, 'b0111, 'b1110, 'b1111}.
```
The TL-UL devices within the project may or may not support certain subword
masks (both non-contiguous or contiguous ones), and they have the right to
assert `d_error` if they don't.

| `a_opcode[2:0]` value | Name | Definition |
| :---: | :---: | --- |
| `3'b000` | `PutFullData` | Write of full bus width. `a_mask` is `'b1111` to indicate a full 32-bit write. |
| `3'b001` | `PutPartialData` | Write of partial bus width. The bits of `a_mask[DBW-1:0]` indicate which bytes are written. |
| `3'b100` | `Get` | Read of full bus width. `a_mask` is `'b1111` to indicate a full 32-bit read. |
| `3'b01x, 3'b101, 3'b11x` | `undefined` | All other opcodes are undefined. Bus devices should return an error. |

| `d_opcode[2:0]` value | Name | Definition |
| :---: | :---: | --- |
| `3'b000` | `AccessAck` | Write command acknowledgement, no data |
| `3'b001` | `AccessAckData` | Read command acknowledgement, data valid on `d_data` |
| `3'b01x, 3'b1xx` | `undefined` | All other opcodes are undefined and should return an error. |

#### Explicit Error Cases

The TL-UL devices in this project contain a set of HW protocol checkers that raise a runtime error (`d_error`) if the request is in violation.
For details on the performed checks, please refer to the [Error Responses section in the Register Tool manual](../../../util/reggen/README.md#error-responses).

In addition, errors are also generated if the `instr_type` field of the `a_user` bus:
- Is set to `Mubi4True` for a write transaction.
- Is set to `Mubi4True` for a device that hasn't instruction fetch support enabled.
- Carries a value different than `Mubi4True` or `Mubi4False`.

Furthermore, devices also return errors for:
- Command or write-data integrity failures.
- Writes to read-only memory locations.
- Register Access Control List (RACL) denials.

Note that some of these checks also cover cases which are in principle allowed by the TL-UL spec, but are not supported by the hosts and devices within this project.
Further, devices and hosts may implement additional more restrictive checks, if needed.

On the host side, orphaned responses (i.e. responses that do not have a valid request counterpart) and responses with the wrong opcode are discarded and/or trigger a fatal error.
However, some of this functionality may not implemented in the `tlul_adapter_host` module but higher up in the host implementation.
For example, Ibex only writes back load data into the register file when it actually waits for a load response.
An opcode that gets manipulated in transit is caught either by the command integrity check on the device side, or by the response integrity check on the host side.

The remaining, basic properties as specified in the TL-UL spec are enforced at design time using assertions, and hence no additional hardware checkers are implemented to check for those properties (see also [TL-UL Protocol Checker Specification](./doc/TlulProtocolChecker.md)).

The interconnect does not possess additional hardware mechanisms to detect and handle interconnect deadlocks due to malicious tampering attempts.
The reasons for this are that
1. the space of potential errors and resolutions would be very large, thus unnecessarily complicating the design,
2. any tampering attempt leading to an unresponsive system will eventually be detected by other subsystems within the top level system.

### Bus Integrity Scheme

The bus integrity scheme detects accidental or malicious modification of TL-UL transactions between a host and a device.
The sender computes check bits over the payload and sends them in the `a_user` and `d_user` fields.
The receiver verifies them before it uses the payload.

The bus fabric carries the check bits along with the payload, but it neither checks nor corrects them.
Where possible, the data check bits are also stored next to the data, so that the data stays protected while it is held in memory, and to enable end-to-end data integrity.

#### Protected Payloads

| Check bits | Payload | Code |
| --- | --- | --- |
| `a_user.cmd_intg[6:0]`  | `a_user.instr_type`, `a_address`, `a_opcode`, `a_mask` | Inverted (64,57) SECDED |
| `a_user.data_intg[6:0]` | `a_data` | Inverted (39,32) SECDED |
| `d_user.rsp_intg[6:0]`  | `d_opcode`, `d_size`, `d_error` | Inverted (64,57) SECDED |
| `d_user.data_intg[6:0]` | `d_data` | Inverted (39,32) SECDED |

The command and response payloads are zero-extended to 57 bits before encoding.
They are defined by `tl_h2d_cmd_intg_t` and `tl_d2h_rsp_intg_t` in `tlul_pkg`.

The codes are used for error detection only.
Errors are never corrected, because correction could turn a multi-bit fault into a different, seemingly valid payload.
Used in this way, both codes detect any error that affects up to three bits of a codeword.
"Inverted" means that some of the check bits are inverted, so that an all-zero codeword is invalid.
For the data code, an all-one codeword is invalid as well.

Both data fields must carry valid check bits in every transaction, even if the data itself is not used:
- A host must drive a matching `a_data` and `a_user.data_intg` for `Get` requests, since the command checker does not take the opcode into account.
- A device must return a matching `d_data` and `d_user.data_intg` for write acknowledgements and error responses, since hosts may check them.
  For write acknowledgements (`AccessAck`), `d_data` must be all-zero or all-one.
  The reason is that `tlul_fifo_sync` replaces the data of these responses with zeros, but leaves `d_user.data_intg` unchanged.
  This is only consistent because all-zero and all-one data words have the same check bits.

#### Generation and Checking

The following modules implement the scheme:

| Module | Function |
| --- | --- |
| `tlul_cmd_intg_gen` | Generates `cmd_intg` and, optionally, `data_intg` for requests |
| `tlul_cmd_intg_chk` | Checks `cmd_intg` and `data_intg` of requests |
| `tlul_rsp_intg_gen` | Generates `rsp_intg` and `data_intg` for responses, each of them optionally |
| `tlul_rsp_intg_chk` | Checks `rsp_intg` and, optionally, `data_intg` of responses |
| `tlul_data_integ_enc`, `tlul_data_integ_dec` | Encode and check a single data word |

**Hosts** typically connect to the bus through `tlul_adapter_host`, which always generates `cmd_intg` and always checks `rsp_intg`.
Data integrity is configurable:
- `EnableDataIntgGen` selects whether the adapter generates the write data check bits or forwards those supplied by the host.
- `EnableRspDataIntgCheck` selects whether the adapter checks the read data.
  It is disabled by default, in which case the host is responsible for checking `rdata_o` against `rdata_intg_o`.

In the case of Ibex, the load-store unit generates the check bits for write data, and the load-store unit and the instruction fetch stage check the returned data.
Just like the core itself, this integrity handling is protected by the lockstep countermeasure.

**Register blocks** generated by the [Register Tool](../../../util/reggen/README.md) check all incoming requests and generate the response check bits in the `*_reg_top` module.
If the block contains registers, this check also covers requests to its windows.
A request that fails the check is steered to the register interface instead of a window, and is answered with an error.
Register blocks that consist only of windows do not check requests, so the logic behind the window has to do so.

**Memories** connect to the bus through `tlul_adapter_sram`, where the following parameters control the scheme:

| Parameter | Function |
| --- | --- |
| `CmdIntgCheck` | Check the integrity of incoming requests |
| `EnableRspIntgGen` | Generate `rsp_intg` |
| `EnableDataIntgGen` | Generate `data_intg` from the read data |
| `EnableDataIntgPt` | Pass `data_intg` through to and from the memory |

`EnableDataIntgGen` and `EnableDataIntgPt` are mutually exclusive.
Both can be disabled if the check bits are generated elsewhere, for example in the `*_reg_top` module.

Note that memories may implement error correction beyond error detection which can break up the end-to-end data integrity.
For example, the [SRAM_CTRL HWIP block](../sram_ctrl/doc/interfaces.md#parameters) features a parameter `EccCorrection` to enable this.
This parameter is however experimental and not verified.
In contrast, the [RRAM_CTRL HWIP block](../rram_ctrl/doc/theory_of_operation.md#rram-ecc-error-handling) leverages the ECC protection (detection and correction) of the internal vendor RRAM macro but then performs shadow read operations to establish end-to-end data integrity between its read buffers and Ibex.
Corrections are flagged to software for inspection.

#### Data Integrity Passthrough

With `EnableDataIntgPt`, the memory interface is widened by 7 bits per 32-bit word and the memory stores the check bits received from the bus.
On a read, the stored check bits are returned unmodified.
The host's check therefore covers the time the data spent in the memory as well as both bus transfers.

- The SRAM controller stores the check bits and scrambles them together with the data.
- The ROM controller does the same with check bits that are part of the ROM image.
- OTBN stores the check bits in its instruction and data memories.
  The corresponding windows are marked with `data-intg-passthru` in the register description.
- The [RRAM_CTRL HWIP block](../rram_ctrl/doc/theory_of_operation.md#rram-ecc-error-handling) uses the passthrough configuration but leverages the ECC protection (detection and correction) of the internal vendor RRAM macro.
  The bus integrity check bits are generated within the RRAM read pipeline and stored in the read buffer.
  To establish end-to-end data integrity, the shadow read operations are used.

Since the check bits cover a full 32-bit word, a partial write to such a memory requires a read-modify-write operation.
If `ByteAccess` is set, [`tlul_sram_byte`](#tlul_adapter_sram) performs this operation.
Otherwise, as in OTBN, partial writes are answered with an error.
The check bits are recomputed over the merged word.
A fault in the previously stored word could thus go unnoticed, unless the read data is checked first.
See the [SRAM_CTRL HWIP block documentation](../sram_ctrl/doc/theory_of_operation.md#read-modify-write-integrity-check) for this optional check.

#### Bus Fabric

The bus primitives forward the check bits of valid transactions unmodified.
Two of them take additional measures:
- `tlul_fifo_sync` holds the check bits in a separate FIFO with buffered control signals, so that a fault on the control signals of one FIFO leads to a mismatch between payload and check bits.
- `tlul_socket_1n` drives deliberately incorrect check bits to all devices that are not selected.
  If a fault causes such a device to accept the request, its integrity check fails.

Responses generated by the fabric, such as the error response for an unmapped address, carry valid check bits.

#### Error Handling

An integrity error has two effects:

1. **The affected transaction fails.**
   A device does not perform the access and responds with `d_error` set.
   `tlul_adapter_host` reports the error to the host together with the response on `err_o`.
   This indication is not latched, so that later transactions are not affected.
2. **The error is reported.**
   `*_reg_top`, `tlul_adapter_sram` and `tlul_adapter_host` provide a separate integrity error output that remains asserted until reset.
   The surrounding IP block is expected to connect it to a fatal alert.

There can be justified exceptions to the second point.
For example, the system bus access host in `rv_dm` reports integrity errors to the debugger instead of raising an alert.

IP blocks can take further local action.
For example, the SRAM controller blocks accesses to the memory after an integrity error.

IP blocks that implement the scheme list it as the `BUS.INTEGRITY` countermeasure, as described in the [Comportability Specification](../../../doc/contributing/hw/comportability/README.md).

## Timing Diagrams

This section shows the timing relationship on the bus for writes with
response, and reads with response. This shows a few transactions, see
the TileLink specification for more examples.

```wavejson
{
  signal: [
    { name: 'clk_i',      wave: 'p...................' },
    { name: 'a_valid',    wave: '0.1....0101...0.....' },
    { name: 'a_ready',    wave: '0.1..01010...10.....' },
    { name: 'a_source',   wave: '0.3333.0303...0.....', data: ['I0','I1','I2','I3','I4','I5'] },
    { name: 'a_opcode',   wave: '0.3..3.0303...0.....', data: ['put-full','put-partial','pf','put-partial'] },
    { name: 'a_address',  wave: '0.3333.0303...0.....', data: ['A0','A1','A2','A3','A4','A5'] },
    { name: 'a_data',     wave: '0.3333.0303...0.....', data: ['D0','D1','D2','D3','D4','D5'] },
    { name: 'a_size',     wave: '2...................', data: ['WordSize'] },
    { name: 'a_mask',     wave: '0.3..3.0303...0.....', data: ['full','partial', 'full', 'partial'] },
    { name: 'a_user',     wave: '0.3333.0303...0.....', data: ['AU0','AU1','AU2','AU3','AU4','AU5'] },
    {},
    { name: 'd_valid',   wave: '0....1....0101....0.' },
    { name: 'd_ready',   wave: '0......1..010...1.0.' },
    { name: 'd_source',  wave: '0....3..330304...30.', data: ['I0','I1','I2','I3','I4','I5'] },
    { name: 'd_opcode',  wave: '0....3....0304...30.', data: ['ACK','ACK','ACK','ACK'] },
    { name: 'd_user',    wave: '0....3..330304...30.', data: ['DU0','DU1','DU2','DU3','DU4','DU5'] },
    { name: 'd_error',   wave: '0............1...0..' },
  ],
  head: {
    text: 'TileLink-UL write transactions',
  },
  foot: {
    text: 'six write transactions (four full, two partial) with various req/ready delays, error on I4 response',
    }
}
```

```wavejson
{
  signal: [
    { name: 'clk_i',    wave: 'p...................' },
    { name: 'a_valid',  wave: '0.1....0101...0.....' },
    { name: 'a_ready',  wave: '0.1..01010...10.....' },
    { name: 'a_source', wave: '0.3333.0303...0.....', data: ['I0','I1','I2','I3','I4','I5'] },
    { name: 'a_opcode', wave: '0.3....0303...0.....', data: ['get','get', 'get'] },
    { name: 'a_address',wave: '0.3333.0303...0.....', data: ['A0','A1','A2','A3','A4','A5'] },
    { name: 'a_size',     wave: '2...................', data: ['WordSize'] },
    { name: 'a_mask',     wave: '0.3....0303...0.....', data: ['full', 'full','full'] },
    { name: 'a_user',   wave: '0.3333.0303...0.....', data: ['AU0','AU1','AU2','AU3','AU4','AU5'] },
    {},
    { name: 'd_valid',  wave: '0....1....0101....0.' },
    { name: 'd_ready',  wave: '0......1..010...1.0.' },
    { name: 'd_source', wave: '0....3..330304...30.', data: ['I0', 'I1','I2','I3','I4','I5'] },
    { name: 'd_data',   wave: '0....3..330304...30.', data: ['D0', 'D1','D2','D3','D4','D5'] },
    { name: 'd_opcode', wave: '0....3....0304...30.', data: ['DATA', 'DATA','DATA','DATA'] },
    { name: 'd_user',   wave: '0....3..330304...30.', data: ['DU0', 'DU1','DU2','DU3','DU4','DU5'] },
    { name: 'd_error',  wave: '0............1...0..', data: ['ACK', 'ACK','ACK','ACK','ERR','ACK'] },
  ],
  head: {
    text: 'TileLink-UL read transactions',
  },
  foot: {
    text: 'six read transactions with various req/ready delays, error on I4 response',
    }
}
```

## Bus Primitives

The bus primitives are defined in the following table and described in
detail below.

| Element | Description |
| :---: | --- |
| `tlul_fifo_sync` | FIFO connecting one TL-UL host to one TL-UL device in a synchronous manner. Used to create elasticity in the bus, or as a sub-element within other elements. TL-UL protocol is maintained on both sides of the device. Parameters control many features of the FIFO (see detailed description that follows). |
| `tlul_fifo_async` | FIFO connecting one TL-UL host to one TL-UL device in an asynchronous manner. Used to create elasticity in the bus, or to cross clock domains, or as a sub-element within other elements. TL-UL protocol is maintained on both sides of the device. Parameters control many features of the FIFO (see detailed description that follows). |
| `tlul_socket_1n` | Demultiplexing element that connects 1 TL-UL host to N TL-UL devices. TL-UL protocol is maintained on the host side and with all devices. Parameter settings control many of the features of the socket (see detailed description that follows). |
| `tlul_socket_m1` | Multiplexing element that connects M TL-UL hosts to 1 TL-UL device. TL-UL protocol is maintained with all hosts and on the device side. Parameter settings control many of the features of the socket (see detailed description that follows). |
| `xbar_<name>` | TL-UL crossbar that connects M TL-UL hosts with N TL-UL devices. The connectivity matrix may be sparse, and not all nodes are required to be the same clock or reset domain.  TL-UL protocol is maintained with all hosts and with all devices. Parameters and configuration settings control many of the features of the switch. |
| `tlul_adapter_sram` | Adapter that connects a TL-UL host to an SRAM type interface. |
| `tlul_adapter_reg` | Adapter that connects a TL-UL host to a register interface. |
| `tlul_adapter_host` | Adapter that connects a host with a simple request / grant / response interface to TL-UL. |
| `tlul_lc_gate` | Gate between one TL-UL host and one TL-UL device that blocks access to the device depending on a life cycle signal. The TL-UL protocol is maintained on both sides. |
| `tlul_adapter_dmi` | Adapter that connects a TL-UL host to the debug module interface (DMI) of a RISC-V debug module. |
| `tlul_jtag_dtm` | JTAG debug transport module (DTM) that acts as a TL-UL host. It gives a debugger access to RISC-V debug modules over TL-UL. |
| `tlul_adapter_vh` | Adapter that connects a Caliptra Valid-Hold (VH) host to a TL-UL device. Accesses to an internal address range are forwarded to a second VH interface instead. |
| `tlul_err_resp` | TL-UL device that answers every request itself, by default with an error, or optionally with all-zero data and no error. Used within other elements, for example by `tlul_socket_1n` for requests to unmapped addresses. |
| `tlul_request_loopback` | Element between one TL-UL host and one TL-UL device that can block individual requests. If `squash_req_i` is set, the request is not forwarded to the device but answered with all-zero data, by default together with an error. Used by the RACL adapters to deny accesses. |

#### A Note on Directions

In each of these devices, ports are named with respect to their usage,
not their direction. For instance, a `1:N` socket connects one host to
N devices. Thus the TL-UL port coming in is called the "host bus",
and the N device ports are called "device bus" 0 through N-1. Within
the Verilog module, the "host bus" is actually a device in the sense
that it receives requests and returns responses. This terminology can be
confusing within the bus element itself but should maintain consistency
in naming at the higher levels.

### `tlul_fifo_sync`

The TL-UL FIFO is a `1:1` bus element that provides elasticity (the
ability for transactions to stall on one side without affecting the other
side) on the bus. It is also used as a sub-element in other elements, like
sockets. Parameterization of the module is described in the table below.

| name | description |
| :---: | --- |
| `ReqPass` | If 1, allow requests to pass through the FIFO with no clock delay if the request FIFO is empty (this may have timing implications). If false, at least one clock cycle of latency is created. Default is 1. |
| `RspPass` | If 1, allow responses to pass through the FIFO with no clock delay if the response FIFO is empty (this may have timing implications). If false, at least one clock cycle of latency is created. Default is 1. |
| `ReqDepth` | Depth of request FIFO. Depth of zero is allowed only if `ReqPass` is 1. Default is 2. |
| `RspDepth` | Depth of response FIFO. Depth of zero is allowed only if `RspPass` is 1. Default is 2. |
| `SpareReqW` | The FIFO has spare bits in the request direction for auxiliary use by other bus elements. This parameter defines the size, default 1, must be >= 1 to avoid compilation errors. If the bit is not needed, the spare input should be tied to zero, and the spare output ignored. |
| `SpareRspW` | The FIFO has spare bits in the response direction for auxiliary use by other bus elements. This parameter defines the size, default 1, must be >= 1 to avoid compilation error. If the bit is not needed, the spare input should be tied to zero, and the spare output ignored. |

Note that internally, the FIFO uses separate FIFO primitives for the payload and the check bits for fault injection hardening.

When `Pass` is 1 and its corresponding `Depth` is 0, the FIFO feeds through the signals completely (except that it replaces the `d_data` with 0 for write acknowledgements).
This allows more flexible control at compile-time on the FIFO overhead / latency trade-off without needing to re-code the design.

The IO of the module are given in this table. See the struct above for
TL-UL typedef definitions.

| direction | type / size | name | description |
| :---: | :---: | :---: | --- |
| `input`  | | `clk_i` | clock |
| `input`  | | `rst_ni` | active low reset |
| `input`  | `tl_h2d_t` | `tl_h_i` | Incoming host request struct |
| `output` | `tl_d2h_t` | `tl_h_o` | Outgoing host response struct |
| `output` | `tl_h2d_t` | `tl_d_o` | Outgoing device request struct |
| `input`  | `tl_d2h_t` | `tl_d_i` | Incoming device response struct |
| `input`  | `[SpareReqW-1:0]` | `spare_req_i` | Spare request bits in|
| `output` | `[SpareReqW-1:0]` | `spare_req_o` | Spare request bits out |
| `input`  | `[SpareRspW-1:0]` | `spare_rsp_i` | Spare response bits in |
| `output` | `[SpareRspW-1:0]` | `spare_rsp_o` | Spare response bits out |

### `tlul_fifo_async`

The TL-UL asynchronous FIFO is a `1:1` bus element that can be used to
cross clock domains. Parameterization of the module is described in the
table below.

| name | description |
| :---: | --- |
| `ReqDepth` | Depth of request FIFO. ReqDepth must be >= 2, and a power of 2. Default is 2. |
| `RspDepth` | Depth of response FIFO. RspDepth must be >= 2, and a power of 2. Default is 4.|

The IO of the module are given in this table. See the struct above for
TL-UL typedef definitions.

| direction | type / size | name | description |
| :---: | :---: | :---: | --- |
| `input`  | | `clk_h_i` | Host side clock |
| `input`  | | `rst_h_ni` | Host side active low reset |
| `input`  | | `clk_d_i` | Device side clock |
| `input`  | | `rst_d_ni` | Device side active low reset |
| `input`  | `tl_h2d_t` | `tl_h_i` | Incoming host request struct |
| `output` | `tl_d2h_t` | `tl_h_o` | Outgoing host response struct |
| `output` | `tl_h2d_t` | `tl_d_o` | Outgoing device request struct |
| `input`  | `tl_d2h_t` | `tl_d_i` | Incoming device response struct |

### `tlul_socket_1n`

The TL-UL socket `1:N` is a bus element that connects 1 TL-UL host
to N TL-UL devices. It is a fundamental building block of the TL-UL
switch, and uses `tlul_fifo_sync` as its building block. It has a
several parameterization settings available, summarized here. Note
`tlul_socket_1n` is always synchronous. If asynchronous behavior is
desired, an `tlul_fifo_async` should be placed on the desired bus.

| name | description |
| :---: | --- |
| `N` | Number of devices the socket communicates with, 2 <= N <= 63. |
| `HReqPass` | If 1, allow requests to pass through the host-side FIFO with no clock delay if the request FIFO is empty. If 0, at least one clock cycle of latency is created. Default is 1. |
| `HRspPass` | If 1, allow responses to pass through the host-side FIFO with no clock delay if the response FIFO is empty. If 0, at least one clock cycle of latency is created. Default is 1. |
| `HReqDepth[4]` | Depth of host-side request FIFO. Depth of zero is allowed if `HReqPass` is 1. A maximum value of 15 is allowed, default is 1. |
| `HRspDepth[4]` | Depth of host-side response FIFO. Depth of zero is allowed if `HRspPass` is 1. A maximum value of 15 is allowed, default is 1. |
| `DReqPass[N]` | If 1, allow requests to pass through device i FIFO with no clock delay if the request FIFO is empty. If false, at least one clock cycle of latency is created. Default is 1. |
| `DRspPass[N]` | If 1, allow responses to pass through the device i FIFO with no clock delay if the response FIFO is empty. If 0, at least one clock cycle of latency is created. Default is 1. |
| `DReqDepth[N*4]` | Depth of device i request FIFO. Depth of zero is allowed if `DReqPass` is 1. A maximum value of 15 is allowed, default is 1. |
| `DRspDepth[N*4]` | Depth of device i response FIFO. Depth of zero is allowed if `DRspPass` is 1. A maximum value of 15 is allowed, default is 1. |
| `ExplicitErrs` | If set, then the width of the `dev_select_i` signal will be chosen to make sure the signal can be in the range 0..N such that the module can return a request error when the signal is set to N. |

The diagram below shows the dataflow of the `tlul_socket_1n` and how
the `tlul_fifo_sync` modules are allocated.

![tlul_socket_1n block diagram](./doc/tlul_socket_1n.svg)

In this diagram, the full socket (`1:4` in this case) is shown, with
its single host port and four device ports. Also shown is the critical
device select input, which controls the transaction steering. To allow
flexibility the address decoding is done outside the socket. The TL-UL
specification requires that the decode only use the address bits, but no
other constraints are placed on how the external decode logic converts
the address to the output device selection signal (`dev_select_i`). The
timing of `dev_select_i` is such that it must be valid whenever `a_valid`
is true in order to steer the associated request.
In contrast, the un-selected devices get blanked data and deliberately bad check bits.

The address decoder can trigger an error response: if the value of
`dev_select_i` is not between 0 and N-1, then `tlul_socket_1n` will provide
the error response to the request. This is implemented with a separate
piece of logic inside the socket which handles all requests to `dev_select_i >=
N` and replies with an error.

The IO of the socket are given in this table. See the struct above for
TL-UL `typedef` definitions.

| direction | type / size | name | description |
| :---: | :---: | :---: | --- |
| `input`  | | `clk_i` | clock |
| `input`  | | `rst_ni` | active low reset |
| `input`  | `tl_h2d_t` | `tl_h_i` | incoming host request struct |
| `output` | `tl_d2h_t` | `tl_h_o` | outgoing host response struct |
| `output` | `tl_h2d_t` | `tl_d_o[N]` | Outgoing device request struct for device port *i* (where *i* is from 0 to *N-1*) |
| `input`  | `tl_d2h_t` | `tl_d_i[N]` | Incoming device response struct for device port *i* (where *i* is from 0 to *N-1*) |
| `input`  | `[log2(N+1)-1:0]` | `dev_select_i` | Device select for the current transaction provided in `tl_h_i` bus. Legal values from 0 to N-1 steer to the corresponding device port. Any other value returns an automatic error response.  |

In the current implementation, outstanding requests are tracked so that
no new requests can go to a device port if there already are outstanding
requests to a different device. This ensures that all transactions are
returned in order.

### `tlul_socket_m1`

The TL-UL socket `M:1` is a bus element that connects `M` TL-UL
hosts to 1 TL-UL device. Along with a `tlul_socket_1n`, this could
be used to build the TL-UL fabric, and uses `tlul_fifo_sync` as its
building block. `tlul_socket_m1` has several parameterization settings
available. The `tlul_socket_m1` is synchronous, so a `tlul_fifo_async`
must be instantiated on any ports that run asynchronously.

| name | description |
| :---: | --- |
| `M` | Number of hosts the socket communicates with, 2 <= M <= 15. |
| `HReqPass[M]` | `M` bit array to allow requests to pass through the host i FIFO with no clock delay if the request FIFO is empty. If `1'b0`, at least one clock cycle of latency is created. Default is `1'b1`. |
| `HRspPass[M]` | `M` bit array. If `bit[i]=1`, allow responses to pass through the host *i* FIFO with no clock delay if the response FIFO is empty. If false, at least one clock cycle of latency is created. Default is 1. |
| `HReqDepth[4*M]` | `Mx4` bit array. `bit[i*4+:4]` is depth of host *i* request FIFO. Depth of zero is allowed if `HReqPass` is true. A maximum value of 15 is allowed, default is 1. |
| `HRspDepth[4*M]` | `Mx4` bit array. `bit[i*4+:4]` is depth of host *i* response FIFO. Depth of zero is allowed if HRspPass is true. A maximum value of 15 is allowed, default is 1. |
| `DReqPass` | If 1, allow requests to pass through device FIFO with no clock delay if the request FIFO is empty. If false, at least one clock cycle of latency is created. Default is 1. |
| `DRspPass` | If 1, allow responses to pass through the device FIFO with no clock delay if the response FIFO is empty. If false, at least one clock cycle of latency is created. Default is 1. |
| `DReqDepth[4]` | Depth of device request FIFO. Depth of zero is allowed if `DReqPass` is true. A maximum value of 15 is allowed, default is 1. |
| `DRspDepth[4]` | Depth of device response FIFO. Depth of zero is allowed if `DRspPass` is true. A maximum value of 15 is allowed, default is 1. |

The diagram below shows the dataflow of `tlul_socket_m1` for `4:1`
case and how the `tlul_fifo_sync` modules are allocated.

![tlul_socket_m1 block diagram](./doc/tlul_socket_m1.svg)

Requests coming from each host ports are arbitrated in the socket based
on round-robin scheme. `tlul_socket_m1`, unlike the `1:N` socket, doesn't
require the `dev_select_i` input. As the request is forwarded, the request ID
(`a_source`) is modified as described in the ID Growth section. The ID
returned with a response (`d_source`) can thus be directly used to steer
the response to the appropriate host.

The IO of `M:1` socket are given in this table. See the struct above for
TL `typedef` definitions.

| direction | type / size | name | description |
| :---: | :---: | :---: | --- |
| `input`  |            | `clk_i`     | clock |
| `input`  |            | `rst_ni`    | active low reest |
| `input`  | `tl_h2d_t` | `tl_h_i[M]` | unpacked array of incoming host request structs |
| `output` | `tl_d2h_t` | `tl_h_o[M]` | unpacked array of outgoing host response structs |
| `output` | `tl_h2d_t` | `tl_d_o`    | outgoing device request struct |
| `input`  | `tl_d2h_t` | `tl_d_i`    | incoming device response struct |

### `xbar_<name>`

For details of the actual TL-UL `xbar` implementation, please refer to the [tlgen reference manual](../../../util/tlgen/README.md).
In general, tlgen stitches together various components described in the previous sections to create a full blown fabric switch.
Specifically, it implements the address to `dev_select_i` steering logic and ensures the right connections are made from host to device.


### `tlul_adapter_sram`

The TL-UL sram adapter is a bus element that connects a TL-UL interface to a memory like interface.
The memory interface is defined as follows:

| name    | direction | description                            |
| :---:   | :---:     | :---:                                  |
| req     | `output`  | Memory interface transaction request   |
| gnt     | `input`   | Memory interface transaction grant     |
| we      | `output`  | Transaction write enable               |
| addr    | `output`  | Transaction address                    |
| wdata   | `output`  | Transaction write data                 |
| wmask   | `output`  | Transaction write mask                 |
| rvalid  | `input`   | Transaction read valid from downstream |
| rdata   | `input`   | Transaction read data from downstream  |
| rerror  | `input`   | Transaction read error from downstream |

The diagram below is a block diagram that shows the construction of the adapter.
![tlul_adapter_sram_block diagram](./doc/tlul_adapter_sram.svg)

All incoming transactions are checked for protocol errors and integrity.
The transactions are then forwarded to the `tlul_sram_byte` module, which determines whether the incoming transaction is a write, and whether the write transaction must be transformed to a read-modified-write.

The transformation is done when integrity is enabled on the downstream storage and the incoming transaction is a legal partial write.
During this scenario, in order to correctly compute the storage integrity, the adapter must first read back whatever is present in memory so that the full integrity can be computed.
If an error is present during the protocol and integrity checks, or if the transaction is not a partial write (read or full write), then the transaction is passed through directly to the TL-UL-sram conversion.
If the transaction is a legal partial write, the `tlul_sram_byte` instead transforms the transaction into two: a full read followed by a full write for a read-modified-write of the intended address, see [Read-Modify-Write Transactions](#read-modify-write-transactions) for details.

Once past the `tlul_sram_byte`, a transaction accepted by downstream consumers has some of its attributes (type of operation, presence of error, size, source) stored in the `request fifo`.
This is needed to correctly construct the TL-UL d-channel response when the transaction is complete.

The internally computed "read mask" is also stored in the `sramreqfifo` for read transactions.
This is needed to correctly mask off uninteresting bytes during a partial read.

Any returning read data from downstream is stored inside the `rspfifo`.
This is needed in case the upstream TL-UL host back pressures the d-channel.

#### Life of a Write Transaction
When a write transaction is received, the above steps are followed; however, nothing is stored in the `sramreqfifo`.
When downstream completes the write transaction, the stored `reqfifo` entry is used to construct the TL-UL response.
When the response is accepted by an upstream TL-UL host, the `reqfifo` entry popped.

#### Life of a Read Transaction
When a read transaction is received, both the `reqfifo` and the `sramreqfifo` store a new entry.
The former stores transaction attributes, while the latter stores the read mask and read offset (in case the downstream read is larger than TL-UL bus width).
When downstream completes the read transaction through `rvalid_i`, the relevant data, as determined by the stored read mask and offset in `sramreqfifo`, is stored in the `rspfifo`.
The act of storing into the `rspfifo` also pops `sramreqfifo` entry.

The `reqfifo` entry is used to construct the TL-UL response.
When the response is accepted by an upstream TL-UL host, the `reqfifo` and `rspfifo` entries are both popped.

#### XOR Address Infection

The data integrity bits do not depend on the address.
If a fault changes the address of a read on its way to the memory, the memory returns a valid word from the wrong location, and the integrity check passes.
The `DataXorAddr` parameter enables a countermeasure against this:

1. The adapter stores the word address of the read in the `sramreqfifo`.
2. The memory controller XORs the address it has received into the read data, but leaves the integrity bits unchanged.
3. The adapter XORs the stored address into the returned data, which removes the address again.

If both addresses are the same, the original data is restored.
Otherwise, the data no longer matches its integrity bits, and the integrity check at the host fails.
The adapter itself does not perform this check.

The parameter only has an effect if `EnableDataIntgPt` is set, and the memory controller must support the scheme.
Only the lower `SramBusBankAW` bits of the word address are covered, and only reads are protected.
The RRAM_CTRL HWIP block uses this countermeasure for host reads.

The two addresses must be independent of each other, since a fault that affects both of them would cancel out.
If `CmdIntgCheck` is set and `tlul_sram_byte` does not modify requests, the adapter therefore takes them from two separately buffered copies of the incoming address.
The copy that is sent to the memory is also the one that is checked by `tlul_cmd_intg_chk`.

#### Read-Modify-Write Transactions

If the memory stores the integrity bits (`EnableDataIntgPt`), they always cover a full word.
A write that does not cover all bytes of a word is therefore converted to a read-modify-write transaction by `tlul_sram_byte`.
This requires `ByteAccess` to be set, otherwise partial writes are answered with an error.

1. The request is stored, and the full word is read from the memory.
   The response to this read is not visible to the host.
2. The bytes selected by `a_mask` are replaced with the write data, and new integrity bits are computed for the merged word.
3. The merged word is written to the memory, and the host receives a single write response.

The host is stalled until the write has been issued.

It is important to note that read-modify-write transactions break the end-to-end data integrity.
Since the new integrity bits are computed for the merged word, an integrity error in the bytes that are not overwritten can be concealed: the corrupted data is written back with valid integrity bits.

To detect this case, the optional integrity check of the read part of the read-modify-write transaction can explicitly be the enabled with the [`SRAM_CTRL.RMW_INTG_CHECK`](../sram_ctrl/doc/registers.md#rmw_intg_check) register.
On an integrity failure, a fatal alert is raised and the alert register [`STATUS.RMW_INTG_ERROR`](../sram_ctrl/doc/registers.md#status--rmw_intg_error) is set.
The scrambling key is reset and the merged write is performed using the reset scrambling key.
The host receives a regular write response.

The check should only be enabled after reset once the memory has been entirely initialized.
Otherwise, a partial write to an uninitialized word can cause an integrity error.

#### Readback Mode
When enabled using the [`SRAM_CTRL.READBACK`](../sram_ctrl/doc/registers.md#readback) register, the `tlul_sram_byte` module is capable of reading back and checking each issued read and write.
On an integrity failure, for example caused by a fault injection attack, a fatal alert is raised and the alert register [`STATUS.READBACK_ERROR`](../sram_ctrl/doc/registers.md#status--readback_error) is set.
When the host issues a read, the `tlul_sram_byte` module performs the read, internally stores the received data from the memory, issues a second read, and compares the values of the first and second reads.
Similarily, on a write, the module temporarily stores the data to write, performs the write, issues a readback, and compares the read back value to the temporarily stored write data to ensure that the data correctly got written into the memory.

### `tlul_adapter_reg`

The TL-UL register adapter is a device that converts TL-UL requests to accesses on a register interface.
It is part of the register blocks generated by [the Register Tool](../../../util/reggen/README.md), but can also be used on its own.
Parameterization of the module is described in the table below.

| name | description |
| :---: | --- |
| `CmdIntgCheck` | If 1, check the integrity of incoming requests. Default is 0. |
| `EnableRspIntgGen` | If 1, generate the response integrity bits, otherwise they are zero. Default is 0. |
| `EnableDataIntgGen` | If 1, generate the integrity bits of the response data, otherwise they are zero. Default is 0. |
| `RegAw` | Width of the register address. Higher bits of `a_address` are ignored. Default is 8. |
| `RegDw` | Width of the register data, must be equal to `TL_DW`. Default is 32. |
| `AccessLatency` | Number of cycles between a request on the register interface and `rdata_i` / `error_i`, either 0 or 1. Default is 0. |

The integrity parameters are disabled by default, because register blocks generated by reggen check requests and generate most of the response integrity bits outside of the adapter.
If the adapter is used on its own, they need to be enabled to support the [bus integrity scheme](#bus-integrity-scheme).

The IO of the module are given in this table.
See the struct above for TL-UL typedef definitions.

| direction | type / size | name | description |
| :---: | :---: | :---: | --- |
| `input`  | | `clk_i` | clock |
| `input`  | | `rst_ni` | active low reset |
| `input`  | `tl_h2d_t` | `tl_i` | Incoming request struct |
| `output` | `tl_d2h_t` | `tl_o` | Outgoing response struct |
| `input`  | `mubi4_t` | `en_ifetch_i` | Allow instruction fetches if `MuBi4True` |
| `output` | | `intg_error_o` | A request failed the integrity check, remains asserted until reset. Tied to 0 if `CmdIntgCheck` is 0. |
| `output` | | `re_o` | Read enable |
| `output` | | `we_o` | Write enable |
| `output` | `[RegAw-1:0]` | `addr_o` | Register address, always word-aligned |
| `output` | `[RegDw-1:0]` | `wdata_o` | Write data |
| `output` | `[RegDw/8-1:0]` | `be_o` | Byte enables, equal to `a_mask` |
| `input`  | | `busy_i` | If 1, do not accept new requests |
| `input`  | `[RegDw-1:0]` | `rdata_i` | Read data |
| `input`  | | `error_i` | Read or write error |

The adapter handles one request at a time.
A request is forwarded to the register interface in the cycle in which it is accepted, and the response is sent in the next cycle.
If `AccessLatency` is 0, `rdata_i` and `error_i` are registered in the adapter.
If it is 1, they are combinationally forwarded to the TL-UL response.
A new request can be accepted in the cycle after the response has been accepted.

The following requests are not forwarded to the register interface, and are answered with an error:
- Requests that violate the rules in [Explicit Error Cases](#explicit-error-cases), as detected by `tlul_err`.
- Writes to an address that is not word-aligned.
  Reads only need to be aligned to their size.
- Instruction fetches, unless they are allowed by `en_ifetch_i`.
- Requests that fail the integrity check, if `CmdIntgCheck` is 1.

An error is also returned if the register interface asserts `error_i`.
The adapter itself neither checks whether a register exists at the given address, nor whether a partial write covers the register.
In register blocks generated by reggen, the surrounding logic performs these checks and reports them through `error_i`.

Error responses and write acknowledgements return all-one data.

### `tlul_adapter_host`

The TL-UL host adapter converts a simple request / grant / response interface to TL-UL.
It is used by hosts such as Ibex to access the bus.
Parameterization of the module is described in the table below.

| name | description |
| :---: | --- |
| `MAX_REQS` | Maximum number of outstanding requests. The host must not exceed this number, the adapter only checks it with an assertion. If 1, the request path is purely combinational. Default is 2. |
| `EnableDataIntgGen` | If 1, generate the integrity bits of the write data. If 0, use `wdata_intg_i`. Default is 0. |
| `EnableRspDataIntgCheck` | If 1, check the integrity of the response data. If 0, the host is responsible for checking `rdata_o` against `rdata_intg_o`. Default is 0. |

The IO of the module are given in this table.
See the struct above for TL-UL typedef definitions.

| direction | type / size | name | description |
| :---: | :---: | :---: | --- |
| `input`  | | `clk_i` | clock |
| `input`  | | `rst_ni` | active low reset |
| `input`  | | `req_i` | Request valid |
| `output` | | `gnt_o` | Request accepted, a request is transferred if both `req_i` and `gnt_o` are high |
| `input`  | `[TL_AW-1:0]` | `addr_i` | Request address, the byte offset within the word is ignored |
| `input`  | | `we_i` | 1 for a write, 0 for a read |
| `input`  | `[TL_DW-1:0]` | `wdata_i` | Write data |
| `input`  | `[DataIntgWidth-1:0]` | `wdata_intg_i` | Integrity bits of `wdata_i`, only used if `EnableDataIntgGen` is 0 |
| `input`  | `[TL_DBW-1:0]` | `be_i` | Byte enables for writes, ignored for reads |
| `input`  | `mubi4_t` | `instr_type_i` | `MuBi4True` for an instruction fetch, `MuBi4False` for a data access |
| `input`  | `[RsvdWidth-1:0]` | `user_rsvd_i` | Value for `a_user.rsvd` |
| `output` | | `valid_o` | Response valid, for both reads and writes |
| `output` | `[TL_DW-1:0]` | `rdata_o` | Read data |
| `output` | `[DataIntgWidth-1:0]` | `rdata_intg_o` | Integrity bits received with the response |
| `output` | | `err_o` | The current response has `d_error` set or failed the integrity check, only valid together with `valid_o` |
| `output` | | `intg_err_o` | A response failed the integrity check, remains asserted until reset |
| `output` | `tl_h2d_t` | `tl_o` | Outgoing request struct |
| `input`  | `tl_d2h_t` | `tl_i` | Incoming response struct |

All requests are word-sized and word-aligned.
Reads use `Get` with all bits of `a_mask` set.
Writes use `PutFullData` if all bits of `be_i` are set, and `PutPartialData` with `be_i` as mask otherwise.

The adapter always accepts responses (`d_ready` is tied to 1), so the host must be able to take a response in any cycle.
If `MAX_REQS` is larger than 1, consecutive requests use different values for `a_source`.
However, `d_source` is not evaluated and responses are not reordered.
The host must therefore only have multiple outstanding requests to devices that respond in order, or it must not depend on the order.
The adapter does not detect unexpected responses either.

The adapter always generates the command integrity bits and always checks the response integrity.
If `EnableDataIntgGen` is 0, `wdata_intg_i` must match `wdata_i` for reads as well.
See the [bus integrity scheme](#bus-integrity-scheme) for details.

### `tlul_lc_gate`

The TL-UL life cycle gate is a `1:1` bus element that connects a host to a device only while the life cycle signal `lc_en_i` is `On`.
Otherwise, it isolates the device and responds to all requests itself, so that the bus does not lock up.
Parameterization of the module is described in the table below.

| name | description |
| :---: | --- |
| `NumGatesPerDirection` | Number of gates connected in series in each of the two directions. More than one gate makes it harder to bypass the gating with a fault. The recommended value is 2, which is also the default. |
| `ReturnBlankResp` | If 0, requests are answered with an error while the gate is closed. If 1, they are answered with all-zero data and without an error. Default is 0. |
| `Outstanding` | Maximum number of outstanding requests. The gate does not enforce this number, it only checks it with an assertion. Default is 3. |

The IO of the module are given in this table.
See the struct above for TL-UL typedef definitions.

| direction | type / size | name | description |
| :---: | :---: | :---: | --- |
| `input`  | | `clk_i` | clock |
| `input`  | | `rst_ni` | active low reset |
| `input`  | `tl_h2d_t` | `tl_h2d_i` | Incoming host request struct |
| `output` | `tl_d2h_t` | `tl_d2h_o` | Outgoing host response struct |
| `output` | `tl_h2d_t` | `tl_h2d_o` | Outgoing device request struct |
| `input`  | `tl_d2h_t` | `tl_d2h_i` | Incoming device response struct |
| `input`  | | `flush_req_i` | Request to complete all outstanding requests and to stop accepting new ones |
| `output` | | `flush_ack_o` | The flush is complete, no requests are outstanding |
| `output` | | `resp_pending_o` | The device has not yet responded to all requests |
| `input`  | `lc_tx_t` | `lc_en_i` | Life cycle signal, the gate is open if `On` |
| `output` | | `err_o` | The state machine is in an invalid state |

`lc_en_i` must be synchronized and buffered outside of the module with `prim_lc_sync`.
Any value other than `On` closes the gate.

After reset, the gate is closed.
The gate changes state only when no requests are outstanding:
- When `lc_en_i` is no longer `On`, the gate stops accepting requests and waits for all outstanding responses from the device before it closes.
  A device that does not respond therefore keeps the gate from closing.
- When `lc_en_i` becomes `On`, the gate likewise stops accepting requests until its own responses have been accepted, and then opens.

A device can be flushed without closing the gate, for example before it is reset.
When `flush_req_i` is asserted, the gate stops accepting requests, waits for all outstanding responses and then asserts `flush_ack_o`.
Requests remain blocked until `flush_req_i` is deasserted.
A flush is only acknowledged while the gate is open.
If it is not needed, `flush_req_i` should be tied to zero.

The state machine uses a sparse encoding.
If a fault moves it to an invalid state, the gate closes and `err_o` is asserted, which should be connected to a fatal alert.
The gate does not check the integrity of requests, but its own responses carry valid integrity bits.

### `tlul_adapter_dmi`

The TL-UL DMI adapter converts TL-UL requests to requests on the debug module interface (DMI) of the RISC-V debug module.
It is used in `rv_dm` to make the debug module accessible over TL-UL, for example by [`tlul_jtag_dtm`](#tlul_jtag_dtm).
Parameterization of the module is described in the table below.

| name | description |
| :---: | --- |
| `CmdIntgCheck` | If 1, check the integrity of incoming requests. Default is 1. |
| `EnableRspIntgGen` | If 1, generate the response integrity bits. Default is 1. |
| `EnableDataIntgGen` | If 1, generate the integrity bits of the response data. Default is 1. |

The IO of the module are given in this table.
See the struct above for TL-UL typedef definitions.

| direction | type / size | name | description |
| :---: | :---: | :---: | --- |
| `input`  | | `clk_i` | clock |
| `input`  | | `rst_ni` | active low reset |
| `input`  | `tl_h2d_t` | `tl_h2d_i` | Incoming request struct |
| `output` | `tl_d2h_t` | `tl_d2h_o` | Outgoing response struct |
| `output` | | `intg_error_o` | A request failed the integrity check, remains asserted until reset |
| `output` | | `dmi_req_valid_o` | DMI request valid |
| `input`  | | `dmi_req_ready_i` | DMI request ready |
| `output` | `dm::dmi_req_t` | `dmi_req_o` | DMI request |
| `input`  | | `dmi_resp_valid_i` | DMI response valid |
| `output` | | `dmi_resp_ready_o` | DMI response ready |
| `input`  | `dm::dmi_resp_t` | `dmi_resp_i` | DMI response |

The DMI uses word addresses, so the adapter drops the lower two bits of `a_address`.
The adapter supports one outstanding request.
Hosts must only issue a request after they have received the response to the previous one.

The following requests are not forwarded to the DMI, and are answered with an error:
- Requests that violate the rules in [Explicit Error Cases](#explicit-error-cases), as detected by `tlul_err`.
- Writes that are not word-aligned or do not cover the full word.
  Reads can be smaller than a word and always return the full word.
- Requests that fail the integrity check, if `CmdIntgCheck` is 1.

An error is also returned if the debug module responds with `DTM_ERR`, but not if it responds with `DTM_BUSY`.
Error responses and write acknowledgements return all-one data.

### `tlul_jtag_dtm`

The TL-UL JTAG DTM is a debug transport module according to the RISC-V debug specification 0.13.
It converts DMI requests received over JTAG to TL-UL requests.
In contrast to a DTM that is directly connected to a debug module, it can access several debug modules on a common bus.
Parameterization of the module is described in the table below.

| name | description |
| :---: | --- |
| `IdcodeValue` | JTAG ID code. Default is `32'h00000001`. |
| `NumDmiByteAbits` | Width of the DMI byte address. The address that is transferred over JTAG is a word address, and therefore 2 bits shorter. Default is 18. |

The IO of the module are given in this table.
See the struct above for TL-UL typedef definitions.

| direction | type / size | name | description |
| :---: | :---: | :---: | --- |
| `input`  | | `clk_i` | clock |
| `input`  | | `rst_ni` | active low reset |
| `input`  | `jtag_req_t` | `jtag_i` | JTAG inputs |
| `output` | `jtag_rsp_t` | `jtag_o` | JTAG outputs |
| `input`  | | `scan_rst_ni` | Active low reset of the JTAG logic in scan mode |
| `input`  | `mubi4_t` | `scanmode_i` | Scan mode enable, clocks the JTAG logic with `clk_i` instead of the JTAG clock |
| `output` | `tl_h2d_t` | `tl_h2d_o` | Outgoing request struct |
| `input`  | `tl_d2h_t` | `tl_d2h_i` | Incoming response struct |

The module consists of a JTAG DTM with a DMI interface (`dmi_jtag`) and a [`tlul_adapter_host`](#tlul_adapter_host).
All requests are word-sized data accesses, and only one request is outstanding at a time.

If a response has `d_error` set or fails the response integrity check, the error is reported to the debugger through the DMI status.
The integrity of the read data is not checked, and integrity errors do not trigger an alert.

### `tlul_adapter_vh`

The TL-UL VH adapter connects a host with a Calipta Valid-Hold (VH) interface to a TL-UL device.

Depending on the address, an access is sent to one of two destinations:
- Addresses below `VH_REGISTER_ADDRESS_OFFSET` are converted to TL-UL requests.
- All other addresses are considered internal and are forwarded to a second VH interface (`int_*`), which connects to an internal register file.

Parameterization of the module is described in the table below.

| name | description |
| :---: | --- |
| `ADDR_WIDTH` | Address width, must be equal to `TL_AW`. |
| `DATA_WIDTH` | Data width, must be equal to `TL_DW`. |
| `MASK_WIDTH` | Width of the byte enables, must be equal to `TL_DBW`. |
| `USER_WIDTH` | Width of `user_i`. Default is 32. |
| `ID_WIDTH` | Width of `id_i`, must be equal to `TL_AIW`. |
| `VH_REGISTER_ADDRESS_OFFSET` | First address of the internal range. Default is `32'h0000_0100`. |
| `EnableDataIntgGen` | If 1, generate the integrity bits of the write data. The host cannot supply them, so this should not be disabled if the device checks them. Default is 1. |
| `EnableRspDataIntgCheck` | If 1, check the integrity of the response data. Default is 1. |

The IO of the module are given in this table.
See the struct above for TL-UL typedef definitions.

| direction | type / size | name | description |
| :---: | :---: | :---: | --- |
| `input`  | | `clk_i` | clock |
| `input`  | | `rst_ni` | active low reset |
| `output` | `tl_h2d_t` | `tl_o` | Outgoing request struct |
| `input`  | `tl_d2h_t` | `tl_i` | Incoming response struct |
| `input`  | | `dv_i` | Request valid |
| `output` | | `hld_o` | Hold, the access is complete if this is low while `dv_i` is high |
| `input`  | `[ADDR_WIDTH-1:0]` | `addr_i` | Address |
| `input`  | | `write_i` | 1 for a write, 0 for a read |
| `input`  | `[DATA_WIDTH-1:0]` | `wdata_i` | Write data |
| `input`  | `[MASK_WIDTH-1:0]` | `wstrb_i` | Byte enables, used as `a_mask` for both reads and writes |
| `input`  | `[2:0]` | `size_i` | Access size, uses the same encoding as `a_size` |
| `output` | `[DATA_WIDTH-1:0]` | `rdata_o` | Read data |
| `output` | | `error_o` | Error, only valid when the access completes |
| `input`  | | `last_i` | Last transfer of a burst, only forwarded to `int_last_o` |
| `input`  | `[USER_WIDTH-1:0]` | `user_i` | User bits, only forwarded to `int_user_o` |
| `input`  | `[ID_WIDTH-1:0]` | `id_i` | Request identifier, used as `a_source` |
| | | `int_*` | VH interface for internal accesses, with the same signals as above in the opposite direction |

The adapter supports one outstanding request.
Since `wstrb_i` is used as the mask of reads as well, the host must also set the bits of all requested bytes for reads.
All TL-UL requests are marked as data accesses.

The adapter generates the command integrity bits and checks the response integrity.
An integrity error is reported on `error_o` together with the errors of the device.
