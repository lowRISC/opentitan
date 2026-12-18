# CHERIoT memory subsystem FPV requirements

The CHERIoT memory subsystem sits between the Ibex core and the main crossbar in Earl Grey.
It uses a separate meta SRAM to hold capability tags and the revocation bitmap for the heap in main SRAM.
The read-modify-write (RMW) filter reads and updates tags for main SRAM and non-volatile memory (NVM).

The [formal property verification (FPV) plan](README.md) defines the proof boundary and assumptions.

The [FPV testplan](../../data/cheriot_mem_sys_fpv_testplan.hjson) lists the requirements checked by each testpoint.
The (*RTL*) tag marks behavior taken from the implementation.

## Requirements by feature

| Feature                                                                       |      V1 |      V2 |    V2S |   Total |
| ----------------------------------------------------------------------------- | ------: | ------: | -----: | ------: |
| [Enable and mode switch requirements][enable-and-mode-switch-requireme]       |       – |       7 |      – |       7 |
| [Tag filter requirements][tag-filter-requirements]                            |      29 |       – |      – |      29 |
| [NVM capability store (WTRC) requirements][nvm-capability-store-wtrc-requir]  |      30 |       – |      – |      30 |
| [Tag arbiter requirements][tag-arbiter-requirements]                          |      11 |       – |      – |      11 |
| [RMW filter requirements][rmw-filter-requirements]                            |      17 |       – |      4 |      21 |
| [Meta SRAM access requirements][meta-sram-access-requirements]                |      16 |       – |      2 |      18 |
| [Sweep configuration register requirements][sweep-configuration-register-req] |       – |      10 |      9 |      19 |
| [Revocation engine requirements][revocation-engine-requirements]              |       – |      45 |     11 |      56 |
| [Register block and bus requirements][register-block-and-bus-requireme]       |       – |      22 |      5 |      27 |
| [Alert requirements][alert-requirements]                                      |       – |      16 |      4 |      20 |
| [End-to-end requirements][end-to-end-requirements]                            |       – |       9 |      – |       9 |
| **Total**                                                                     | **103** | **109** | **35** | **247** |

## Configuration and notation

The requirements use the [Earl Grey parameter set][earl-grey-parameter-set] from the [register description][register-description].
See the [meta SRAM address map][meta-sram-address-map] for the bitmap and tags of each region.

### Parameters

| Parameter          | Meaning                                                                  | Earl Grey value |
| ------------------ | ------------------------------------------------------------------------ | --------------- |
| `MainSramBaseAddr` | Base address of the main SRAM region                                     | `32'h1000_0000` |
| `MainSramTopAddr`  | Top address of the main SRAM region, exclusive                           | `32'h1003_0000` |
| `NvmBaseAddr`      | Base address of the NVM region                                           | `32'h3000_0000` |
| `NvmTopAddr`       | Top address of the NVM region, exclusive                                 | `32'h3020_0000` |
| `MetaSramBaseAddr` | Base address of the meta SRAM region                                     | `32'h1100_0000` |
| `MemSizeRevbm`     | Size in bytes of the software revocation bitmap window on `revbm_tl_d_i` | 3072 |

### Multi-bit encoding

A `mubi4_t` signal is true at `MuBi4True`, false at `MuBi4False`, and invalid at every other value.

## Clock and reset domains

The subsystem runs on `clk_i`.

| Reset             | Logic it resets |
| ----------------- | --------------- |
| `rst_ni`          | All subsystem logic outside the sweep register shadow copies. |
| `rst_shadowed_ni` | The shadow copies of `TBRE_BASE_ADDR_SHADOWED` and `TBRE_NUM_CAPS_SHADOWED`. |

The [FPV plan](README.md#clock-reset-and-configuration) sets the reset assumptions for the subsystem and standalone register proofs.

## Enable and mode switch requirements

After reset, Ibex runs base RV32 with ePMP, and the write-once switch in `rv_core_ibex` drives `cheriot_ena_i` to `MuBi4False`.
A software lock holds either mode until reset.
When software locks CHERIoT mode, Ibex switches instruction sets before the switch drives `MuBi4True` on `cheriot_ena_i`.

If a faulty lock sequence or corrupted switch state puts the switch in its terminal error state, it drives an invalid enable value.

The enable reaches the tag filter, [write-to-read-and-compare filter (WTRC)](#nvm-capability-store-wtrc-requirements), meta SRAM access checkers and revocation engine through buffers with no added flops.
The revocation engine uses it to gate [sweep starts](#revocation-engine-requirements).

Testpoints: [`ena_mode`](../../data/cheriot_mem_sys_fpv_testplan.hjson#ena_mode).

**Requirements**

[Outside CHERIoT mode](#outside-cheriot-mode), [At the mode switch](#at-the-mode-switch).

### Terms used in the enable and mode switch requirements

| Term                | Meaning |
| ------------------- | ------- |
| **CHERIoT mode**    | Any `clk_i` cycle in which `cheriot_ena_i` equals `MuBi4True`. All other values are **outside CHERIoT mode**, including an invalid value after software locks CHERIoT mode. |
| **Mode switch**     | The sole transition of `cheriot_ena_i` from `MuBi4False` to `MuBi4True` after reset. Locking ePMP mode leaves `cheriot_ena_i` at `MuBi4False`. |
| **Four requesters** | The RMW filter for tag reads and writes, the core's tag revocation (TRVK) filter on `corerevbm_tl_i` and the engine's TRVK filter for bitmap reads, and software on `revbm_tl_d_i` for bitmap accesses. |

### Outside CHERIoT mode

| ID         | Requirement |
| ---------- | ----------- |
| REQ_ENA_01 | Outside CHERIoT mode, the core's tag filter shall forward each request from `cored_tl_d_i` to `cored_tl_h_o` without a meta SRAM lookup. |
| REQ_ENA_02 | Outside CHERIoT mode, the WTRC shall pass each NVM write with a [request tag](#terms-used-in-the-tag-filter-requirements) of `MuBi4True` to `cored_tl_h_o` unchanged. |
| REQ_ENA_03 | Outside CHERIoT mode, no request from any of the [four requesters](#terms-used-in-the-enable-and-mode-switch-requirements) shall reach `meta_sram_tl_o`. |
| REQ_ENA_04 | For each request the subsystem accepts outside CHERIoT mode on `revbm_tl_d_i` or `corerevbm_tl_i`, it shall set `d_error` in the response. |
| REQ_ENA_05 | Before the mode switch, `cored_tag_d2h_o` shall be `MuBi4False` in the `clk_i` cycle of each response on `cored_tl_d_o`. |

### At the mode switch

| ID         | Requirement |
| ---------- | ----------- |
| REQ_ENA_06 | From the `clk_i` cycle of the mode switch onward, the tag filter, WTRC, access checkers and revocation engine shall apply CHERIoT rules to each request first presented while `cheriot_ena_i` remains `MuBi4True`. The rule for a request held across the switch without full acceptance is open. |
| REQ_ENA_07 | For each core request accepted before the mode switch, the tag filter shall answer without a lookup and return `MuBi4False` on `cored_tag_d2h_o`. For those requests, the tag filter shall keep the pre-switch behavior even when it presents the answer on or after the switch cycle (*RTL*). |

## Tag filter requirements

The core's tag filter forwards requests from `cored_tl_d_i` to `cored_tl_h_o` and sends tag lookups on its meta port.
For an NVM capability store, the [WTRC](#nvm-capability-store-wtrc-requirements) turns each word into a read at the same address.

The filter records the access kind and lookup decision in a metadata FIFO so it can join host and meta responses.
Request and response beats can pass through without a register stage.
The [revocation engine](#revocation-engine-requirements) has its own tag filter.

Testpoints: [`tf_forward`](../../data/cheriot_mem_sys_fpv_testplan.hjson#tf_forward), [`tf_lookup`](../../data/cheriot_mem_sys_fpv_testplan.hjson#tf_lookup), [`tf_tag`](../../data/cheriot_mem_sys_fpv_testplan.hjson#tf_tag), [`tf_join`](../../data/cheriot_mem_sys_fpv_testplan.hjson#tf_join).

**Requirements**

[Forwarding to the host port](#forwarding-to-the-host-port), [Lookups](#lookups), [The lookup request](#the-lookup-request), [The answer to the core](#the-answer-to-the-core), [Joining the answers](#joining-the-answers), [The tag of the answer](#the-tag-of-the-answer), [Flow control](#flow-control).

### Terms used in the tag filter requirements

| Term                            | Meaning |
| ------------------------------- | ------- |
| **Tagged region**               | Main SRAM from `MainSramBaseAddr` to just below `MainSramTopAddr`, or NVM from `NvmBaseAddr` to just below `NvmTopAddr`. |
| **Request tag**                 | The value on `cored_tag_h2d_i`. Only `MuBi4True` denotes a tagged value. On a read, `MuBi4True` is the core's capability-load hint. |
| **Response tag**                | The value on `cored_tag_d2h_o`. Only `MuBi4True` denotes a tagged value. |
| **Aligned read**                | A `Get` at a 64-bit-aligned address that reads the lower word of an 8-byte capability. For the core's word-aligned bus reads, bit 2 clear identifies the lower word. The [tag filter][tag-filter] also uses bit 2 alone for addresses that are not word-aligned (*RTL*). |
| **Unaligned read**              | A `Get` with address bit 2 set, at the upper-word position of an 8-byte capability. |
| **Capability store to the NVM** | A write to the NVM in CHERIoT mode with request tag `MuBi4True`. |
| **Meta request**                | A request on a tag filter's meta port. For the core's tag filter, it is either a **lookup** for a core access or the WTRC tag write for a verified capability store. |
| **Meta word**                   | The 32-bit word in the meta SRAM that holds the tag of the 8-byte capability at the access address. For an access at offset `o` in its tagged region, the word is `4 * floor(o / 256)` bytes into that region's capability tag area. |
| **Bit select**                  | The five-bit sideband that selects the tag bit in the meta word. |
| **Tag to write**                | The one-bit sideband that supplies the new tag value on a write. |
| **Forwarded request**           | The request on `cored_tl_h_o` for a core access other than a capability store to the NVM. A forwarded request or lookup **keeps** a field when it carries the same value as the core request. |
| **Answer**                      | For a core access other than a capability store to the NVM, the response on `cored_tl_d_o` and its response tag. The answer **passes on** a field when it carries the same value as the host answer. |
| **Host answer**                 | The response on `cored_tl_h_i`. |
| **Meta answer**                 | The response to a lookup. The RMW filter returns the tag selected by the bit select with the response. |
| **Captured tag**                | The register that holds the last aligned read answer's tag for the following unaligned read answer. |
| **Ready neighbours**            | The host and meta ports accept and answer requests, and the core accepts answers. Each action occurs within a bounded number of `clk_i` cycles. |

### Forwarding to the host port

| ID        | Requirement |
| --------- | ----------- |
| REQ_TF_01 | The tag filter shall forward each core access once on `cored_tl_h_o`, except for capability stores to the NVM. It shall forward no request that the core did not present. |
| REQ_TF_02 | Except for capability stores to the NVM, the tag filter shall present each access on `cored_tl_h_o` in the `clk_i` cycle the core first presents it. |
| REQ_TF_03 | A [forwarded request](#terms-used-in-the-tag-filter-requirements) shall keep `a_address`, `a_opcode`, `a_size`, `a_mask`, `a_data`, `a_source`, and `a_user`. |

### Lookups

| ID        | Requirement |
| --------- | ----------- |
| REQ_TF_10 | In [CHERIoT mode](#terms-used-in-the-enable-and-mode-switch-requirements), the tag filter shall make one lookup for each aligned read to a tagged region with request tag `MuBi4True`. |
| REQ_TF_11 | In [CHERIoT mode](#terms-used-in-the-enable-and-mode-switch-requirements), the tag filter shall make one lookup for each write to a tagged region other than a capability store to the NVM. |
| REQ_TF_12 | The tag filter shall make lookups only for the accesses specified in [REQ_TF_10](#lookups) and [REQ_TF_11](#lookups). |
| REQ_TF_13 | The tag filter shall present the lookup on its meta port in the `clk_i` cycle the core first presents the access, unless that port carries a [WTRC tag write](#terms-used-in-the-wtrc-requirements). |

### The lookup request

| ID                | Requirement |
| ----------------- | ----------- |
| REQ_TF_14         | A lookup shall address the [meta word](#terms-used-in-the-tag-filter-requirements) of its core access. |
| REQ_TF_15 *(RTL)* | The lookup's bit select shall equal bits 7 to 3 of the access address offset from the tagged region's base. |
| REQ_TF_16         | For a write lookup, the tag to write shall be 1 for a request tag of `MuBi4True` and 0 for every other request tag. For a write lookup with `MuBi4True`, the tag to write is 1 even with a subword size or a partial byte mask (*RTL*). |
| REQ_TF_17         | Each lookup shall carry valid command integrity. |
| REQ_TF_18         | A read lookup shall use the `Get` opcode of the core access. A write lookup shall keep the exact `a_opcode` of the core access, including `PutPartialData` (*RTL*). |

### The answer to the core

| ID        | Requirement |
| --------- | ----------- |
| REQ_TF_19 | An answer shall pass on `d_opcode`, `d_size`, `d_source`, `d_data`, and `d_user.data_intg`. |
| REQ_TF_24 | The core answer shall keep the host answer's `d_user.rsp_intg` unless the meta answer has `d_error` set and the host answer has `d_error` clear. |

### Joining the answers

| ID        | Requirement |
| --------- | ----------- |
| REQ_TF_25 | Without a lookup, the tag filter shall present the core answer in the `clk_i` cycle the host port first presents its answer. With a lookup, the tag filter shall present the core answer in the first `clk_i` cycle by which both the host and meta ports have presented their answers. |
| REQ_TF_26 | An answer shall have `d_error` set if the host or meta answer for the same access has `d_error` set. Otherwise, `d_error` shall be clear. |
| REQ_TF_27 | When only the meta answer carries `d_error`, the joined answer's response integrity shall be valid if and only if the host answer's response integrity is valid. |

### The tag of the answer

| ID                 | Requirement |
| ------------------ | ----------- |
| REQ_TF_28a         | The answer to an aligned read that made a lookup shall carry the tag of its meta answer. |
| REQ_TF_28b         | When the tag filter answers an aligned read that made a lookup, it shall capture the tag of the meta answer. |
| REQ_TF_29a         | The answer to an aligned read that made no lookup shall be untagged. |
| REQ_TF_29b *(RTL)* | When the tag filter answers an aligned read that made no lookup, it shall clear the captured tag. |
| REQ_TF_30a         | The answer to an unaligned read with a valid request tag shall carry the captured tag. Current RTL also returns the captured tag when the request tag is invalid (*RTL*). The expected behavior for an invalid request tag remains open. |
| REQ_TF_30b         | With the answer to an unaligned read, the tag filter shall clear the captured tag. |
| REQ_TF_31a         | The answer to a write shall be untagged. |
| REQ_TF_31b         | With the answer to a write, the tag filter shall leave the captured tag unchanged. |
| REQ_TF_32          | In the `clk_i` cycle of each answer, `cored_tag_d2h_o` shall be `MuBi4True` when the answer is tagged and `MuBi4False` when it is untagged. |

### Flow control

| ID        | Requirement |
| --------- | ----------- |
| REQ_TF_33 | The tag filter shall accept each meta answer in the `clk_i` cycle it arrives at the meta port. |
| REQ_TF_34 | With ready neighbours and fewer than two earlier core accesses awaiting an answer, the tag filter shall accept each core access within a bounded number of `clk_i` cycles. |
| REQ_TF_35 | With ready neighbours, the tag filter shall answer each accepted core access once, within a bounded number of `clk_i` cycles, and shall present no other answer. |

## NVM capability store (WTRC) requirements

Since the interconnect cannot write the NVM, the write-to-read-and-compare filter (WTRC) verifies both words against the NVM before setting the capability tag.
The core sends the lower word (W0) before the upper word (W1).
It waits for W1's answer before sending another request.

The WTRC tracks that order and holds each word's data and data integrity in its expect FIFO until the read returns.
A mismatch returns a bus error and leaves the tag unchanged.

Testpoints: [`wtrc_store`](../../data/cheriot_mem_sys_fpv_testplan.hjson#wtrc_store), [`wtrc_faults`](../../data/cheriot_mem_sys_fpv_testplan.hjson#wtrc_faults).

**Requirements**

[The words of a capability store](#the-words-of-a-capability-store), [The WTRC tag write](#the-wtrc-tag-write), [Answers to capability store words](#answers-to-capability-store-words), [Faults, sequence errors and recovery](#faults-sequence-errors-and-recovery), [Other accesses](#other-accesses).

### Terms used in the WTRC requirements

| Term                       | Meaning |
| -------------------------- | ------- |
| **Capability store word**  | Either W0 or W1 of a capability store to the NVM. |
| **NVM answer**             | The response on `cored_tl_h_i` to the WTRC's `Get` for a capability store word. |
| **Takes a request**        | The WTRC takes a request in the `clk_i` cycle that the tag filter accepts it from the core. |
| **Opens a capability**     | Taking W0 opens a capability, even if W0 is out of sequence. |
| **Closes a capability**    | The answer to the next W1 the WTRC takes closes the capability. The WTRC can take another W0 in the same `clk_i` cycle as that answer. |
| **Faulty word**            | A capability store word that is out of sequence, uses a request other than a full-word `PutFullData`, carries bad command or data integrity, or receives an NVM answer with bad response integrity. |
| **Matched word**           | A fault-free capability store word whose NVM answer has `d_error` clear and matches the request in both data and data integrity. |
| **Store answer**           | The response on `cored_tl_d_o` to a capability store word and its tag on `cored_tag_d2h_o`. |
| **WTRC tag write**         | The meta request that sets the capability's tag after W1 and its opening W0 both match. |
| **Clean capability store** | A capability store that starts with an in-sequence W0 and has no other capability store word between W0 and W1. |

The WTRC state determines whether a request is **out of sequence**.

| State      | Meaning                                                                | Out of sequence |
| ---------- | ---------------------------------------------------------------------- | --------------- |
| `CapIdle`  | No capability is open.                                                 | A W1 |
| `CapW0`    | The WTRC has taken W0 and waits for its W1.                            | Any request other than the W1 of the same capability |
| `CapW1`    | The WTRC has taken W1 and has yet to answer it or issue its tag write. | A W1, or any request that the core presents before W1 is answered |
| `CapTagWr` | The WTRC has issued W1's tag write and waits for the answer.           | A W1, or a W0 before W1 is answered |

In `CapW1`, the tag filter can send a new request's lookup to the meta port before W1's tag write.
The WTRC therefore checks the sequence as soon as the core presents a request in that state.

The core does not issue partial or out-of-sequence capability store words or send them with bad integrity.
The WTRC reports faulty words and other out-of-sequence requests to the `fatal_fault` sender, which signals the alert through a handshake.

### The words of a capability store

| ID           | Requirement |
| ------------ | ----------- |
| REQ_WTRC_01  | The WTRC shall forward each capability store word to `cored_tl_h_o` only as a `Get` of the addressed NVM word. |
| REQ_WTRC_02  | Each `Get` that the WTRC issues for a capability store word shall carry valid command integrity. |
| REQ_WTRC_03a | The tag filter shall send no lookup for a capability store word. |
| REQ_WTRC_03b | The tag filter shall make no [meta request](#terms-used-in-the-tag-filter-requirements) for W1 except its WTRC tag write. |
| REQ_WTRC_10  | The WTRC shall issue one [WTRC tag write](#terms-used-in-the-wtrc-requirements) for a W1 if W1 and its opening W0 both matched. It shall issue no tag write otherwise. |

### The WTRC tag write

| ID                  | Requirement |
| ------------------- | ----------- |
| REQ_WTRC_11         | The WTRC tag write shall address the [meta word](#terms-used-in-the-tag-filter-requirements) that holds the tag of its capability. |
| REQ_WTRC_12 *(RTL)* | The [bit select](#terms-used-in-the-tag-filter-requirements) of the WTRC tag write shall equal bits 7 to 3 of the opening W0's offset from `NvmBaseAddr`. |
| REQ_WTRC_13         | The WTRC tag write shall carry tag 1 on the tag sideband of the meta port. |
| REQ_WTRC_14 *(RTL)* | The WTRC tag write shall be a full-word `PutFullData`. |
| REQ_WTRC_15         | The WTRC tag write shall carry valid command integrity. |
| REQ_WTRC_16         | The WTRC tag write shall carry valid data integrity for its payload. |
| REQ_WTRC_17         | The WTRC shall present W1's tag write on the meta port in the `clk_i` cycle the NVM presents its answer to W1 or in a later cycle. |
| REQ_WTRC_18         | While the WTRC presents a tag write, the tag filter shall carry only that tag write on its meta port. |

### Answers to capability store words

| ID           | Requirement |
| ------------ | ----------- |
| REQ_WTRC_04  | The [store answer](#terms-used-in-the-wtrc-requirements) to W0 shall have `d_error` set if and only if W0 did not match. |
| REQ_WTRC_05  | The WTRC shall return at most one store answer per capability store word. |
| REQ_WTRC_06  | A [store answer](#terms-used-in-the-wtrc-requirements) shall be an `AccessAck`. |
| REQ_WTRC_07  | A store answer shall be untagged. |
| REQ_WTRC_08  | A store answer shall carry the `a_source` of its word as `d_source`. |
| REQ_WTRC_09  | A store answer shall carry valid response integrity. |
| REQ_WTRC_19a | If W1 or its opening W0 did not match, the store answer to W1 shall carry `d_error`. |
| REQ_WTRC_19b | If W1 and its opening W0 both matched, W1's store answer shall copy `d_error` from the meta port response to the WTRC tag write. |

### Faults, sequence errors and recovery

| ID           | Requirement |
| ------------ | ----------- |
| REQ_WTRC_20  | The store answer to each [faulty word](#terms-used-in-the-wtrc-requirements) shall carry `d_error`, whatever requests came before it. |
| REQ_WTRC_21a | The subsystem shall raise `fatal_fault` within a bounded number of `clk_i` cycles after the WTRC takes a faulty word. If bad response integrity on the NVM answer is the word's only fault, the bound counts from the `clk_i` cycle that answer arrives. |
| REQ_WTRC_21b | The subsystem shall raise `fatal_fault` within a bounded number of `clk_i` cycles after any out-of-sequence request other than a capability store word. |
| REQ_WTRC_21c | The WTRC shall report no fault for a fault-free capability store word, even if it did not match. |
| REQ_WTRC_25a | For a [clean capability store](#terms-used-in-the-wtrc-requirements) with two matched words, the WTRC shall issue the WTRC tag write regardless of requests before W0. The WTRC shall also answer W1 of that store while the tag filter has [ready neighbours](#terms-used-in-the-tag-filter-requirements). |
| REQ_WTRC_25b | For a clean capability store with an unmatched W0 or W1, W1's store answer shall carry `d_error` regardless of requests before W0. With [ready neighbours](#terms-used-in-the-tag-filter-requirements), the tag filter shall return W1's store answer. |

### Other accesses

| ID          | Requirement |
| ----------- | ----------- |
| REQ_WTRC_22 | For each access other than a capability store word, the WTRC shall present the request unchanged on `cored_tl_h_o` in the `clk_i` cycle it receives the request. |
| REQ_WTRC_23 | For each access other than a capability store word, the WTRC shall forward the [host answer](#terms-used-in-the-tag-filter-requirements) to the tag filter unchanged. This includes accesses made while a capability is open and out-of-sequence accesses. |
| REQ_WTRC_24 | The tag filter shall answer in core request order, including while a capability is open and after an out-of-sequence request. |

## Tag arbiter requirements

The tag arbiter lets the core and revocation engine tag filters share one RMW filter through their meta ports.
It uses `cheriot_socket_m1`, an adaptation of the TL-UL M:1 socket `tlul_socket_m1` that carries the tag and bit-select sidebands.

Testpoints: [`arb_forward`](../../data/cheriot_mem_sys_fpv_testplan.hjson#arb_forward), [`arb_return`](../../data/cheriot_mem_sys_fpv_testplan.hjson#arb_return).

**Requirements**

[Forwarded requests](#forwarded-requests), [Answers](#answers), [Arbitration and timing](#arbitration-and-timing).

### Terms used in the tag arbiter requirements

| Term                                 | Meaning |
| ------------------------------------ | ------- |
| **Inputs**                           | The core tag filter's meta port (0) and the revocation engine tag filter's meta port (1). Each carries a [meta request](#terms-used-in-the-tag-filter-requirements) with its [tag to write](#terms-used-in-the-tag-filter-requirements) and [bit select](#terms-used-in-the-tag-filter-requirements). |
| **Arbitrated request**               | A request on the arbiter's output to the RMW filter. The arbiter shifts `a_source` left one bit, dropping the high bit, and puts the input number in bit 0. It uses bit 0 of `d_source` to route the answer and removes that bit before returning the answer. |
| **Answer tag**                       | The tag the RMW filter returns with its response. |
| **Passes the tag arbiter unchanged** | The request field or sideband has the same value at the output as at acceptance. |
| **Reaches the input unchanged**      | The answer field or sideband has the same value at the receiving input as in the RMW filter's response. |
| **Held request**                     | A request that its input port presents unchanged until the arbiter accepts it. |

### Forwarded requests

| ID         | Requirement |
| ---------- | ----------- |
| REQ_ARB_01 | The tag arbiter shall forward each request it accepts on either input to the RMW filter exactly once. It shall forward only requests it accepts. |
| REQ_ARB_02 | `a_address`, `a_opcode`, `a_size`, `a_mask`, `a_data`, and `a_user` shall [pass the tag arbiter unchanged](#terms-used-in-the-tag-arbiter-requirements). |
| REQ_ARB_08 | The [tag to write](#terms-used-in-the-tag-filter-requirements) and [bit select](#terms-used-in-the-tag-filter-requirements) shall [pass the tag arbiter unchanged](#terms-used-in-the-tag-arbiter-requirements). |
| REQ_ARB_21 | For each [arbitrated request](#terms-used-in-the-tag-arbiter-requirements) from the core's tag filter, the request at the RMW filter's input shall match the request at the tag arbiter's output. |

### Answers

| ID         | Requirement |
| ---------- | ----------- |
| REQ_ARB_10 | The tag arbiter shall return each RMW filter answer only to the input that supplied the request. |
| REQ_ARB_11 | If the high bit of the request's `a_source` is 0, the tag arbiter shall return the original `a_source` to the input as `d_source`. |
| REQ_ARB_12 | `d_opcode`, `d_size`, `d_data`, `d_error`, and `d_user` shall [reach the input unchanged](#terms-used-in-the-tag-arbiter-requirements). |
| REQ_ARB_17 | The [answer tag](#terms-used-in-the-tag-arbiter-requirements) shall [reach the input unchanged](#terms-used-in-the-tag-arbiter-requirements). |

### Arbitration and timing

| ID                 | Requirement |
| ------------------ | ----------- |
| REQ_ARB_18 *(RTL)* | From the first `clk_i` cycle of a [held request](#terms-used-in-the-tag-arbiter-requirements) on one input, the tag arbiter shall accept at most one request from the other input before accepting the held request. |
| REQ_ARB_19         | When only one input presents a request, the tag arbiter shall present that request to the RMW filter in the same `clk_i` cycle. |
| REQ_ARB_20         | In the `clk_i` cycle the RMW filter presents an answer, the tag arbiter shall return the answer to the input that supplied the request. |

## RMW filter requirements

The read-modify-write (RMW) filter reads or updates one tag bit per [arbitrated request](#terms-used-in-the-tag-arbiter-requirements).
The request's `a_address` selects the [meta word](#terms-used-in-the-tag-filter-requirements).
For an update, the filter reads the whole word and writes it back only if the selected tag changes.

Testpoints: [`rmw_read`](../../data/cheriot_mem_sys_fpv_testplan.hjson#rmw_read), [`rmw_write`](../../data/cheriot_mem_sys_fpv_testplan.hjson#rmw_write), [`rmw_integrity`](../../data/cheriot_mem_sys_fpv_testplan.hjson#rmw_integrity).

**Requirements**

[Requests to the meta SRAM](#requests-to-the-meta-sram), [Read answers](#read-answers), [The write-back](#the-write-back), [Write answers](#write-answers), [Integrity of the requests that the filter sends](#integrity-of-the-requests-that-the-filter-sends), [Request acceptance](#request-acceptance), [Answer fields and completion](#answer-fields-and-completion).

### Terms used in the RMW filter requirements

| Term                | Meaning |
| ------------------- | ------- |
| **Read**            | A request with opcode `Get`. |
| **Write**           | A request with opcode `PutFullData` or `PutPartialData`. |
| **Stored tag bit**  | The bit at the write's [bit select](#terms-used-in-the-tag-filter-requirements) in the word returned by its `Get`. |
| **Write-back**      | The request that updates the meta word after the write's `Get`. |
| **Operation**       | The interval from the `clk_i` cycle after request acceptance through the cycle when the requester takes the answer. |
| **Meta side**       | The RMW filter's port toward the meta SRAM. |
| **Fresh integrity** | Command integrity matches the TL-UL code computed from the request's `a_address`, `a_opcode`, `a_mask` and `a_user.instr_type`. Data integrity matches the TL-UL code computed from the request's `a_data`. |

### Requests to the meta SRAM

| ID         | Requirement |
| ---------- | ----------- |
| REQ_RMW_01 | The RMW filter shall send one `Get` on its [meta side](#terms-used-in-the-rmw-filter-requirements) for each accepted request. It shall send no other `Get`. |
| REQ_RMW_02 | The RMW filter shall forward each accepted read as a `Get` of the read's [meta word](#terms-used-in-the-tag-filter-requirements). |
| REQ_RMW_03 | For a write, the RMW filter shall issue a `Get` of the write's full [meta word](#terms-used-in-the-tag-filter-requirements) with `a_size` set to 2. The `Get` shall have every bit of `a_mask` set. |
| REQ_RMW_04 | For each write, the RMW filter shall use the write's `a_source` in every request it sends on its meta side. |

### Read answers

| ID                 | Requirement |
| ------------------ | ----------- |
| REQ_RMW_05         | If the answer to a read's `Get` has `d_error` clear, the RMW filter shall return the tag at the read's [bit select](#terms-used-in-the-tag-filter-requirements) in the [meta word](#terms-used-in-the-tag-filter-requirements) from the meta SRAM. |
| REQ_RMW_06 *(RTL)* | If the meta SRAM answers a read's `Get` with `d_error` set, the RMW filter shall return 0 as the tag. |

### The write-back

| ID         | Requirement |
| ---------- | ----------- |
| REQ_RMW_07 | The RMW filter shall send exactly one [write-back](#terms-used-in-the-rmw-filter-requirements) if the write's `Get` returns without `d_error` and the [tag to write](#terms-used-in-the-tag-filter-requirements) differs from the [stored tag bit](#terms-used-in-the-rmw-filter-requirements). It shall send no write-back otherwise. |
| REQ_RMW_08 | In the write-back data, the bit selected by the write's [bit select](#terms-used-in-the-tag-filter-requirements) shall equal the [tag to write](#terms-used-in-the-tag-filter-requirements). Every other bit shall equal the corresponding bit of the [meta word](#terms-used-in-the-tag-filter-requirements) returned by the write's `Get`. |
| REQ_RMW_10 | Each write-back shall be a `PutFullData` to the same [meta word](#terms-used-in-the-tag-filter-requirements) as the write's `Get`. The write-back shall have `a_size` set to 2 and every bit of `a_mask` set. |

### Write answers

| ID         | Requirement |
| ---------- | ----------- |
| REQ_RMW_11 | The RMW filter shall answer a write with an `AccessAck` if it sends no write-back. |
| REQ_RMW_12 | If the RMW filter sends a write-back, it shall return the meta SRAM's answer to the write-back with all fields unchanged. |

### Integrity of the requests that the filter sends

| ID         | Requirement |
| ---------- | ----------- |
| REQ_RMW_13 | The `Get` that the RMW filter forwards for each read shall carry its [fresh](#terms-used-in-the-rmw-filter-requirements) command integrity in `cmd_intg`. |
| REQ_RMW_14 | Each `Get` the RMW filter sends for a write shall carry its fresh command integrity in `cmd_intg`. |
| REQ_RMW_15 | Each write-back shall carry its fresh command integrity in `cmd_intg`. |
| REQ_RMW_16 | The `data_intg` of each write-back shall be fresh. |

### Request acceptance

| ID         | Requirement |
| ---------- | ----------- |
| REQ_RMW_17 | The RMW filter shall accept a new request only while it has no [operation](#terms-used-in-the-rmw-filter-requirements), or in the `clk_i` cycle in which the requester takes the answer to a read. |
| REQ_RMW_18 | While the RMW filter has no operation in progress, it shall accept each [arbitrated request](#terms-used-in-the-tag-arbiter-requirements) in the same `clk_i` cycle that its [meta side](#terms-used-in-the-rmw-filter-requirements) accepts the request's `Get`. |
| REQ_RMW_19 | If the requester takes a read answer in the same `clk_i` cycle that the [meta side](#terms-used-in-the-rmw-filter-requirements) accepts the next read's `Get`, the RMW filter shall also accept the next read in that cycle. |

### Answer fields and completion

| ID         | Requirement |
| ---------- | ----------- |
| REQ_RMW_20 | The RMW filter shall set `d_error` in its answer if and only if the meta SRAM sets `d_error` in the initial `Get` answer or in a write-back answer for the same operation. |
| REQ_RMW_21 | If the meta SRAM accepts and answers every meta-side request, the RMW filter shall answer each request it accepts exactly once and send no other answer. |
| REQ_RMW_22 | If the meta SRAM echoes `a_source` as `d_source` for all meta-side requests, the RMW filter shall set `d_source` in each answer to the `a_source` of the corresponding accepted request. |

## Meta SRAM access requirements

An access checker on each [meta SRAM requester port](#terms-used-in-the-meta-sram-access-requirements) forwards legal requests and returns a local TL-UL error for illegal requests.
The `tlul_socket_m1` arbitrates the four checked streams onto `meta_sram_tl`.

Testpoints: [`meta_access`](../../data/cheriot_mem_sys_fpv_testplan.hjson#meta_access), [`meta_path`](../../data/cheriot_mem_sys_fpv_testplan.hjson#meta_path), [`meta_integrity`](../../data/cheriot_mem_sys_fpv_testplan.hjson#meta_integrity).

**Requirements**

[Legal requests](#legal-requests), [Refused requests](#refused-requests), [Requests forwarded to the meta SRAM](#requests-forwarded-to-the-meta-sram), [Answers from the meta SRAM](#answers-from-the-meta-sram), [Meta SRAM arbitration and timing](#meta-sram-arbitration-and-timing).

### Terms used in the meta SRAM access requirements

| Term                                     | Meaning |
| ---------------------------------------- | ------- |
| **Requester ports**                      | The core TRVK filter on `corerevbm_tl` (0), the RMW filter's [meta side](#terms-used-in-the-rmw-filter-requirements) (1), the software window `revbm_tl_d` (2), and the revocation engine's TRVK filter on `revbm_tl_o` (3). |
| **Region**                               | The address range assigned to a requester port in the [meta SRAM address map][meta-sram-address-map]. |
| **Legal request**                        | A `Get` or `PutFullData` presented in a `clk_i` cycle with `cheriot_ena_i` at `MuBi4True`. The request has a word-aligned address in the port's region and `a_size` of 2 (32 bits). |
| **Refusal answer**                       | The access checker's local `tlul_err_resp` response to an illegal request. |
| **Meta arbiter**                         | The `tlul_socket_m1` after the access checkers. On a request, it shifts `a_source` left by two bits, dropping the two high bits and filling the two low bits with the port number. On an answer, it routes by the port number in `d_source`, then removes that number and fills the two high bits with 0. |
| **Meta path**                            | A requester port's access checker and the meta arbiter. |
| **Passes the meta path unchanged**       | The request field has the same value on `meta_sram_tl` as on the requester port. |
| **Reaches the requester port unchanged** | The answer field has the same value on the requester port as on `meta_sram_tl`. |
| **Unblocked**                            | The requester port has no refusal answer pending for an earlier request. |

A [held request](#terms-used-in-the-tag-arbiter-requirements) stays on its requester port until the meta path accepts it.

| Requesters                            | Start address               | End address (exclusive) |
| ------------------------------------- | --------------------------- | ----------------------- |
| RMW filter (capability tags)          | `MetaSramBaseAddr + 0x0C00` | `MetaSramBaseAddr + 0x9800` |
| Other three ports (revocation bitmap) | `MetaSramBaseAddr`          | `MetaSramBaseAddr + 0x0C00` |

### Legal requests

| ID          | Requirement |
| ----------- | ----------- |
| REQ_META_01 | The meta path shall forward each [legal request](#terms-used-in-the-meta-sram-access-requirements) to `meta_sram_tl` once. Every request on `meta_sram_tl` shall come from a requester port. A request that the access checker refuses shall not reach `meta_sram_tl`. |
| REQ_META_02 | Each request that reaches `meta_sram_tl` shall address a location in its requester port's [region](#terms-used-in-the-meta-sram-access-requirements). |
| REQ_META_03 | Each request that reaches `meta_sram_tl` shall access a full 32-bit word at a word-aligned address with `a_size` set to 2. |
| REQ_META_04 | The opcode of each request that reaches `meta_sram_tl` shall be `Get` or `PutFullData`. |

### Refused requests

| ID          | Requirement |
| ----------- | ----------- |
| REQ_META_05 | For each illegal request on its port, an access checker shall return exactly one [refusal answer](#terms-used-in-the-meta-sram-access-requirements). |
| REQ_META_06 | Each refusal answer shall have `d_error` set. |
| REQ_META_07 | Each refusal answer's `rsp_intg` shall equal the TL-UL response integrity code computed from the answer's `d_opcode`, `d_size` and `d_error`. |
| REQ_META_08 | For a refusal answer to a `Get`, `data_intg` shall equal the TL-UL data integrity code computed from the answer's read data. |

### Requests forwarded to the meta SRAM

| ID          | Requirement |
| ----------- | ----------- |
| REQ_META_09 | `a_opcode`, `a_address`, `a_data`, `a_size`, `a_mask`, and `a_user` shall [pass the meta path unchanged](#terms-used-in-the-meta-sram-access-requirements). |
| REQ_META_10 | `a_param` shall [pass the meta path unchanged](#terms-used-in-the-meta-sram-access-requirements). The path shall preserve the value even if it forwards a request with nonzero `a_param` (*RTL*). |

### Answers from the meta SRAM

| ID          | Requirement |
| ----------- | ----------- |
| REQ_META_16 | The meta path shall return each answer from `meta_sram_tl` only to the port that sent the request. |
| REQ_META_17 | If the two most significant bits of the requester's original `a_source` are zero, the [meta arbiter](#terms-used-in-the-meta-sram-access-requirements) shall return that `a_source` as `d_source` on the same requester port. |
| REQ_META_18 | `d_opcode`, `d_error`, `d_size`, `d_data`, `d_sink`, and `d_user` shall [reach the requester port unchanged](#terms-used-in-the-meta-sram-access-requirements). |
| REQ_META_20 | `d_param` shall [reach the requester port unchanged](#terms-used-in-the-meta-sram-access-requirements). A nonzero `d_param` from `meta_sram_tl` shall also reach the requester port unchanged (*RTL*). |

### Meta SRAM arbitration and timing

| ID          | Requirement |
| ----------- | ----------- |
| REQ_META_25 | If a [held request](#terms-used-in-the-tag-arbiter-requirements) on an [unblocked](#terms-used-in-the-meta-sram-access-requirements) port stays [legal](#terms-used-in-the-meta-sram-access-requirements), the meta arbiter shall accept at most one request from each other port before accepting the held request. The count starts in the first `clk_i` cycle of the held request on the unblocked port. |
| REQ_META_26 | If the meta SRAM answers every request and the requester ports take every answer, the meta path shall answer each accepted request exactly once on its original port. Under those conditions, it shall give no other answer. |
| REQ_META_27 | If no other port presents a request, a legal request from an [unblocked](#terms-used-in-the-meta-sram-access-requirements) port shall reach `meta_sram_tl` in the same `clk_i` cycle that the requester port presents it. |
| REQ_META_28 | An answer from `meta_sram_tl` shall reach its requester port in the `clk_i` cycle in which it arrives. |

## Sweep configuration register requirements

Before writing 1 to `TBRE_START`, software sets the sweep's start address in `TBRE_BASE_ADDR_SHADOWED` and its capability count in `TBRE_NUM_CAPS_SHADOWED`.
Shadow copies protect both settings against fault injection.

At a [taken start](#terms-used-in-the-revocation-engine-requirements), the engine captures the committed configuration.
While the engine is [active](#terms-used-in-the-revocation-engine-requirements), `TBRE_REGWEN` locks the two configuration registers and `TBRE_START`.

The [control and status register (CSR) checker](README.md#csr-checker) checks the generated registers.
The subsystem checker checks which configuration the engine uses and how shadow errors reach status fields and alerts.

Testpoints: [`swp_regs`](../../data/cheriot_mem_sys_fpv_testplan.hjson#swp_regs), [`swp_shadow`](../../data/cheriot_mem_sys_fpv_testplan.hjson#swp_shadow).

**Requirements**

[Sweep register layout](#sweep-register-layout), [Updating a shadowed register](#updating-a-shadowed-register), [Storage errors](#storage-errors), [Reading back](#reading-back), [Locking](#locking), [The engine's copy of the configuration](#the-engines-copy-of-the-configuration).

### Sweep register layout

| Register                  | Offset | Software access                                     | Reset value |
| ------------------------- | ------ | --------------------------------------------------- | ----------- |
| `TBRE_REGWEN`             | `0x18` | Read-only, bit 0                                    | 1 |
| `TBRE_BASE_ADDR_SHADOWED` | `0x1c` | Read and write, field `addr` in bits 31:3, shadowed | 0 |
| `TBRE_NUM_CAPS_SHADOWED`  | `0x20` | Read and write, field `num` in bits 30:0, shadowed  | 0 |
| `TBRE_START`              | `0x24` | Write-only, bit 0                                   | 0 |

| ID         | Requirement |
| ---------- | ----------- |
| REQ_SWP_16 | After both resets, the committed base address and capability count shall be 0. |

### Terms used in the sweep configuration requirements

| Term                         | Meaning |
| ---------------------------- | ------- |
| **Shadowed sweep registers** | `TBRE_BASE_ADDR_SHADOWED` and `TBRE_NUM_CAPS_SHADOWED`. Each [shadow register][shadow-register] has a committed value and a shadow copy. |
| **Committed value**          | The value the engine reads and software can read back. |
| **First phase**              | The next eligible write is the **first write**. It loads the shadow copy and starts the second phase. |
| **Second phase**             | The next eligible write is the **second write**. It returns the register to the first phase. |
| **Matching second write**    | A second write with the same data as the first. A **mismatching second write** carries different data. |
| **Storage error**            | The committed value and shadow copy differ while the register is in its first phase. The copies normally agree when the register returns to the first phase, so a difference indicates a storage fault. |
| **Intact**                   | The register has had no storage error since reset. |
| **Locked write**             | A software write to `TBRE_BASE_ADDR_SHADOWED`, `TBRE_NUM_CAPS_SHADOWED` or `TBRE_START` while `TBRE_REGWEN` is 0. |

A write on `regs_tl_d` qualifies as a first or second write only if `TBRE_REGWEN` is 1 and the write receives no error ([cheriot_mem_sys_regs_reg_top.sv][cheriot-mem-sys-regs-reg-top-sv]).

### Updating a shadowed register

| ID          | Requirement |
| ----------- | ----------- |
| REQ_SWP_01a | For each [intact](#terms-used-in-the-sweep-configuration-requirements) sweep configuration register, a matching second write shall commit the written field value in the next cycle. In each intact register, the committed field shall otherwise hold its value. |
| REQ_SWP_02  | A software read of a shadowed sweep register shall return the register to its first phase so the next eligible write starts a new pair. |
| REQ_SWP_03  | `RECOV_ERR_CODE.shadow_update_err` shall be 1 within a bounded number of cycles after each mismatching second write to a shadowed sweep register. Only a mismatching second write shall cause the field to change from 0 to 1. |
| REQ_SWP_04  | Once set, `RECOV_ERR_CODE.shadow_update_err` shall stay 1 until reset or a successful software write of 1 to the field. A software write of 1 to the field shall clear it. |

### Storage errors

| ID          | Requirement |
| ----------- | ----------- |
| REQ_SWP_01c | After a storage error in `TBRE_BASE_ADDR_SHADOWED`, the register shall keep its committed `addr` field until reset, regardless of software writes. |
| REQ_SWP_01d | From the cycle of a storage error in `TBRE_NUM_CAPS_SHADOWED` until reset, the register shall keep its committed `num` field, regardless of software writes. |
| REQ_SWP_05  | `FATAL_ERR_CODE.shadow_storage_err` shall be 1 within a bounded number of cycles after the first cycle of each storage error in a shadowed sweep register. Only a storage error shall cause the field to change from 0 to 1. |
| REQ_SWP_06  | Only a reset shall clear `FATAL_ERR_CODE.shadow_storage_err`. |
| REQ_SWP_07  | Each [taken start](#terms-used-in-the-revocation-engine-requirements) shall start a sweep even if a shadowed sweep register reports a storage error. The sweep shall reach its [end](#terms-used-in-the-revocation-engine-requirements) despite the storage error if the requests in [REQ_TBRE_19](#status-and-completion-of-a-sweep) are all accepted and answered. |
| REQ_SWP_14  | With reset released, each shadowed sweep register shall signal an update error on a mismatching second write and only on such a write. |
| REQ_SWP_15  | With reset released, each shadowed sweep register shall signal a storage error exactly when its two copies disagree in the first phase. |

### Reading back

| ID          | Requirement |
| ----------- | ----------- |
| REQ_SWP_08  | A software read of `TBRE_BASE_ADDR_SHADOWED` shall return the committed value of `TBRE_BASE_ADDR_SHADOWED.addr` in bits 31:3, which is 0 after reset. |
| REQ_SWP_09  | Bits 2:0 of `TBRE_BASE_ADDR_SHADOWED` shall read as 0. |
| REQ_SWP_10a | Bits 30:0 of a software read of `TBRE_NUM_CAPS_SHADOWED` shall equal the committed capability count, which is 0 after reset. |
| REQ_SWP_10b | Bit 31 of `TBRE_NUM_CAPS_SHADOWED` shall read as 0. |

### Locking

| ID          | Requirement |
| ----------- | ----------- |
| REQ_SWP_11a | For any write data, a [locked write](#terms-used-in-the-sweep-configuration-requirements) to either shadowed sweep register shall preserve the register's committed field and write phase. The locked write shall also preserve `RECOV_ERR_CODE.shadow_update_err`. |
| REQ_SWP_12  | A locked write of 1 to `TBRE_START` shall start no sweep and set no `TBRE_STATUS.start_err`. |

### The engine's copy of the configuration

| ID         | Requirement |
| ---------- | ----------- |
| REQ_SWP_13 | The engine shall use the committed start address and capability count in the cycle of the [taken start](#terms-used-in-the-revocation-engine-requirements) to determine the [swept capabilities](#terms-used-in-the-revocation-engine-requirements). Later changes to either register shall have no effect on that sweep. |

## Revocation engine requirements

The revocation engine reads the swept capabilities on `tbre_tl_h` through its TRVK and tag filters.
Each sweep stays within one tagged region.
The TRVK filter checks the revocation bitmap.

The engine sends tag clears through the 2:1 tag arbiter to the RMW filter.
The subsystem tracks core writes so a clear cannot overwrite a tag the core writes while the engine resolves the capability.

Testpoints: [`tbre_start`](../../data/cheriot_mem_sys_fpv_testplan.hjson#tbre_start), [`tbre_done`](../../data/cheriot_mem_sys_fpv_testplan.hjson#tbre_done), [`tbre_sweep`](../../data/cheriot_mem_sys_fpv_testplan.hjson#tbre_sweep), [`tbre_revoke`](../../data/cheriot_mem_sys_fpv_testplan.hjson#tbre_revoke), [`tbre_watch`](../../data/cheriot_mem_sys_fpv_testplan.hjson#tbre_watch), [`tbre_errors`](../../data/cheriot_mem_sys_fpv_testplan.hjson#tbre_errors).

**Requirements**

[Taking a start](#taking-a-start), [Status and completion of a sweep](#status-and-completion-of-a-sweep), [The interrupt](#the-interrupt), [The sweep reads](#the-sweep-reads), [The revocation decision](#the-revocation-decision), [The clears](#the-clears), [The tag filter of the engine](#the-tag-filter-of-the-engine), [The core write watch](#the-core-write-watch), [Sweep errors and status](#sweep-errors-and-status), [Fatal sweep faults](#fatal-sweep-faults).

### Terms used in the revocation engine requirements

| Term                         | Meaning |
| ---------------------------- | ------- |
| **Taken start**              | A write of 1 to `TBRE_START` while `TBRE_REGWEN` is 1, `TBRE_NUM_CAPS_SHADOWED` is nonzero, `TBRE_BASE_ADDR_SHADOWED` lies in a tagged region, and `cheriot_ena_i` is `MuBi4True`. |
| **Ignored start**            | Any other write of 1 to `TBRE_START` while `TBRE_REGWEN` is 1. |
| **Active**                   | `TBRE_REGWEN` is 0. A **sweep** is a continuous run of active cycles. The **end of a sweep** is the first cycle after that run. |
| **Swept capabilities**       | The `N` capabilities starting at address `B` and spaced 8 bytes apart. At a taken start, `B` and the requested count come from the [committed values](#terms-used-in-the-sweep-configuration-requirements) of `TBRE_BASE_ADDR_SHADOWED` and `TBRE_NUM_CAPS_SHADOWED`. `N` is the smaller of the requested count and (`top` − `B`) / 8, where `top` is the top address of the tagged region containing `B`. |
| **Sweep read**               | The engine's read of one word of a swept capability on `tbre_tl_h`. |
| **Capability-load hint**     | Marks a read as a capability load and makes the [tag filter][tag-filter-2] look up the tag for a 64-bit-aligned read. |
| **Base**                     | The lowest address a capability grants access to. A **sealing capability** has permission to seal or unseal. |
| **Bitmap word**              | A 32-bit word in the revocation bitmap. The bitmap starts at offset 0 in the meta SRAM. |
| **Revocation bit**           | Bit `b` in bitmap word `w` covers base address `MainSramBaseAddr` + (`w` × 32 + `b`) × 8 ([meta SRAM address map][meta-sram-address-map]). |
| **Bitmap lookup**            | A full-word `Get` that the engine's TRVK filter sends for a bitmap word. |
| **Revoked**                  | A swept capability is tagged, lacks sealing permission, has its base in main SRAM, and has either a set revocation bit or a fault on its bitmap lookup. |
| **Clear**                    | A write of tag 0 that the engine presents to its tag filter for one capability. |
| **Stale window**             | From the cycle the engine first presents the clear through the cycle before the clear is first presented at the RMW filter ([cheriot_mem_sys_core.sv][cheriot-mem-sys-core-sv]). |
| **Watch window**             | From the first cycle the engine presents the lower-word read through the cycle before it first presents the clear. If the engine presents no clear, the window ends when the capability resolves ([Revocation Engine][revocation-engine]). |
| **Touches**                  | A core write to any of the capability's 8 bytes is presented on `cored_tl_d` or is already accepted there and awaiting an answer. |
| **Integrity fault**          | An answer's response or data integrity does not match its contents. |
| **Malformed**                | An answer with a size other than one word or the wrong opcode: `AccessAckData` for a read and `AccessAck` for a write ([TRVK filter RTL][trvk-filter-rtl], [mover RTL][mover-rtl]). |
| **Resolved**                 | The engine no longer counts either word of a swept capability as in flight ([cheriot_tbre_mover.sv][mover-rtl]). This occurs within a bounded number of `clk_i` cycles after both sweep-read answers and the answer to the clear, if the engine presented one (*RTL*). |
| **First read after a start** | The first software read that the register interface accepts when software issues the read immediately after a taken start ([programmer's guide][programmer-s-guide]). |
| **Sticky field**             | Stays 1 from the cycle after it is set until reset or a software write of 1 to the field. |

The engine records starts, errors, and sweep completions before it reports them.
The timing bounds count `clk_i` cycles from the triggering event to the register update or `fatal_fault` request.

A **clean sweep** is a sweep in which none of the following **sweep errors** occurs.

| Sweep error          | Event |
| -------------------- | ----- |
| **Read error**       | An answer with `d_error` to a sweep read |
| **Response fault**   | An answer to a sweep read or a clear that has an integrity fault or is malformed, or an answer to a clear with `d_error` |
| **Lookup fault**     | A bitmap lookup answer with `d_error` set or an integrity fault, or a malformed lookup answer |
| **RMW filter fault** | A meta SRAM response to the RMW filter with `d_error` or an integrity fault, while the engine is active |

### Taking a start

| ID           | Requirement |
| ------------ | ----------- |
| REQ_TBRE_01  | Each [taken start](#terms-used-in-the-revocation-engine-requirements) shall start a [sweep](#terms-used-in-the-revocation-engine-requirements) over its swept capabilities. Only a taken start shall start a sweep. |
| REQ_TBRE_02a | In the cycle after an [ignored start](#terms-used-in-the-revocation-engine-requirements), `TBRE_REGWEN` shall be 1. |
| REQ_TBRE_02b | In the cycle after each ignored start, `TBRE_STATUS.busy` shall be 0. |
| REQ_TBRE_02c | In the cycle after each ignored start, `TBRE_EPOCH` shall equal its value in the cycle of the ignored start. |
| REQ_TBRE_03  | Each ignored start shall set `TBRE_STATUS.start_err` within a bounded number of `clk_i` cycles. Only an ignored start shall set this field. |
| REQ_TBRE_04  | `TBRE_STATUS.start_err` shall be a [sticky field](#terms-used-in-the-revocation-engine-requirements). |

### Status and completion of a sweep

| ID           | Requirement |
| ------------ | ----------- |
| REQ_TBRE_05  | `TBRE_REGWEN` shall go low in the cycle after a taken start and stay low through the last cycle before all swept capabilities are [resolved](#terms-used-in-the-revocation-engine-requirements). `TBRE_REGWEN` shall be high at all other times. |
| REQ_TBRE_06  | `TBRE_STATUS.busy` shall equal the inverse of `TBRE_REGWEN` from the previous `clk_i` cycle. |
| REQ_TBRE_07  | In every `clk_i` cycle, `TBRE_EPOCH.active` shall equal the inverse of `TBRE_REGWEN`. |
| REQ_TBRE_08a | If the [first read after a start](#terms-used-in-the-revocation-engine-requirements) is to `TBRE_REGWEN`, the read shall return 0. |
| REQ_TBRE_08b | If the first read after a start is to `TBRE_EPOCH`, the read shall return 1 in `TBRE_EPOCH.active`. |
| REQ_TBRE_08c | If the first read after a start is to `TBRE_STATUS`, the read shall return 1 in `TBRE_STATUS.busy`. |
| REQ_TBRE_09  | At the end of a [clean sweep](#terms-used-in-the-revocation-engine-requirements), `TBRE_EPOCH.count` shall increment by 1 modulo 2^31 in the cycle `TBRE_EPOCH.active` clears. `TBRE_EPOCH.count` shall change only when `TBRE_EPOCH.active` clears at the end of a clean sweep. |
| REQ_TBRE_19  | Every sweep shall end if its requests on `tbre_tl_h`, its bitmap lookups to the meta SRAM and its requests to the RMW filter are all accepted and answered. |

### The interrupt

| ID          | Requirement |
| ----------- | ----------- |
| REQ_TBRE_10 | `INTR_STATE.tbre_done` shall be 1 within a bounded number of `clk_i` cycles after a sweep ends or software writes 1 to `INTR_TEST.tbre_done`. The field shall rise only in response to one of those events. If the register interface accepts a software write of 1 to `INTR_STATE.tbre_done` in the cycle a sweep ends, that sweep shall not set the field ([REQ_TBRE_12](#the-interrupt)). |
| REQ_TBRE_11 | `INTR_STATE.tbre_done` shall be a sticky field. |
| REQ_TBRE_12 | If the register interface accepts a software write of 1 to `INTR_STATE.tbre_done` in the cycle a sweep ends, the field shall be 0 in the next cycle. |
| REQ_TBRE_13 | `intr_tbre_done_o` shall be 1 if both `INTR_STATE.tbre_done` and `INTR_ENABLE.tbre_done` were 1 in the previous `clk_i` cycle, and 0 otherwise. |

### The sweep reads

| ID           | Requirement |
| ------------ | ----------- |
| REQ_TBRE_14  | The engine shall issue one full-word `Get` on `tbre_tl_h` for each word of each swept capability. It shall issue no other requests on that port. |
| REQ_TBRE_15  | The engine shall have at most two sweep reads outstanding on `tbre_tl_h`. |
| REQ_TBRE_16  | No two outstanding sweep reads shall share an `a_source`. |
| REQ_TBRE_17  | The engine shall set the capability-load hint on the sweep reads of both words of each capability. |
| REQ_TBRE_18a | Each sweep read's `a_user.cmd_intg` shall equal the TL-UL command integrity code for that read. |
| REQ_TBRE_18b | On each sweep read, `a_user.data_intg` shall encode the read's `a_data` per TL-UL. |

### The revocation decision

| ID           | Requirement |
| ------------ | ----------- |
| REQ_TBRE_20  | For each tagged, non-sealing swept capability with a base in main SRAM, the engine shall issue a bitmap lookup. That lookup shall read the word containing the revocation bit for the capability's base address. |
| REQ_TBRE_21  | The engine shall make no bitmap lookup for a swept capability whose base lies outside the main SRAM. |
| REQ_TBRE_22a | Each bitmap lookup from the engine's TRVK filter shall carry the TL-UL command integrity code for that lookup. |
| REQ_TBRE_22b | For bitmap lookups, the engine shall derive `a_user.data_intg` from `a_data` using the TL-UL data integrity code. |
| REQ_TBRE_23  | The engine shall present exactly one clear per revoked swept capability unless a sweep read returns a read error or response fault, or a core write touches the capability during its watch window ([REQ_TBRE_33](#the-core-write-watch)). The engine shall present no clear for an unrevoked swept capability. |

### The clears

| ID          | Requirement |
| ----------- | ----------- |
| REQ_TBRE_24 | The [meta request](#terms-used-in-the-tag-filter-requirements) of each clear shall be one write with 0 as its [tag to write](#terms-used-in-the-tag-filter-requirements). |
| REQ_TBRE_25 | The [meta request](#terms-used-in-the-tag-filter-requirements) of each clear shall address the [meta word](#terms-used-in-the-tag-filter-requirements) of its capability. |
| REQ_TBRE_26 | The [bit select](#terms-used-in-the-tag-filter-requirements) in each clear's [meta request](#terms-used-in-the-tag-filter-requirements) shall identify the capability's tag bit. |
| REQ_TBRE_27 | Each clear shall reach the RMW filter through the engine tag filter's input to the 2:1 tag arbiter. |

### The tag filter of the engine

For the tag filter rules below, the engine's TRVK filter is the requester, and `tbre_tl_h` is the host port.
A set capability-load hint has the same meaning as a [request tag](#terms-used-in-the-tag-filter-requirements) of `MuBi4True`.

| Operation           | Tag filter rules that apply |
| ------------------- | --------------------------- |
| Sweep read requests | [REQ_TF_01](#forwarding-to-the-host-port), [REQ_TF_02](#forwarding-to-the-host-port), [REQ_TF_03](#forwarding-to-the-host-port), [REQ_TF_10](#lookups), [REQ_TF_12](#lookups), [REQ_TF_13](#lookups), [REQ_TF_14](#the-lookup-request), [REQ_TF_15](#the-lookup-request), [REQ_TF_17](#the-lookup-request), [REQ_TF_18](#the-lookup-request) |
| Sweep read answers  | [REQ_TF_19](#the-answer-to-the-core), [REQ_TF_24](#the-answer-to-the-core), [REQ_TF_25](#joining-the-answers), [REQ_TF_26](#joining-the-answers), [REQ_TF_27](#joining-the-answers), [REQ_TF_28a](#the-tag-of-the-answer), [REQ_TF_28b](#the-tag-of-the-answer), [REQ_TF_29a](#the-tag-of-the-answer), [REQ_TF_29b](#the-tag-of-the-answer), [REQ_TF_30a](#the-tag-of-the-answer), [REQ_TF_30b](#the-tag-of-the-answer) |
| Flow control        | [REQ_TF_33](#flow-control), [REQ_TF_34](#flow-control), [REQ_TF_35](#flow-control) |
| Answers to clears   | [REQ_TF_31b](#the-tag-of-the-answer) |

[REQ_TBRE_24](#the-clears) and [REQ_TBRE_30](#the-tag-filter-of-the-engine) specify the [meta request](#terms-used-in-the-tag-filter-requirements) for a clear, so [REQ_TF_11](#lookups) and [REQ_TF_16](#the-lookup-request) do not apply.
The engine discards the response tag from a clear, and its tag filter has no `cored_tag_d2h_o` port, so [REQ_TF_31a](#the-tag-of-the-answer) and [REQ_TF_32](#the-tag-of-the-answer) do not apply.

| ID                  | Requirement |
| ------------------- | ----------- |
| REQ_TBRE_28a        | The engine's tag filter shall follow the forwarding and lookup rules in the table for sweep read requests. |
| REQ_TBRE_28b        | The engine's tag filter shall follow the response and tag capture rules in the table for sweep read answers. |
| REQ_TBRE_28c        | The engine's tag filter shall follow the flow-control rules in the table. |
| REQ_TBRE_28d        | A clear answer shall leave the captured tag unchanged, including when it arrives between the two sweep read answers for a capability. |
| REQ_TBRE_29         | The engine's tag filter shall forward no write to `tbre_tl_h`. |
| REQ_TBRE_30         | In [CHERIoT mode](#terms-used-in-the-enable-and-mode-switch-requirements), the engine's tag filter shall send a [meta request](#terms-used-in-the-tag-filter-requirements) for each write it receives. It shall send exactly one meta request per write (*RTL*). |
| REQ_TBRE_31         | The engine's tag filter shall answer each write it receives exactly once, without an answer from `tbre_tl_h`. |
| REQ_TBRE_32 *(RTL)* | When a write to the engine's tag filter produces a [meta request](#terms-used-in-the-tag-filter-requirements), the filter shall return the meta answer's `d_error` in the write answer. |

### The core write watch

| ID           | Requirement |
| ------------ | ----------- |
| REQ_TBRE_33  | The engine shall present no clear for a swept capability that a core write [touches](#terms-used-in-the-revocation-engine-requirements) in its watch window. |
| REQ_TBRE_34  | If a core write touches the capability during a clear's stale window, the clear shall reach the RMW filter as a `Get` of the capability's [meta word](#terms-used-in-the-tag-filter-requirements). Otherwise, the clear shall reach the RMW filter as a write of tag 0. |
| REQ_TBRE_35a | Once a clear is presented at the RMW filter, it shall stay presented until the filter accepts it. |
| REQ_TBRE_35b | All fields and sidebands of a clear at the RMW filter's input shall stay stable from the first cycle the clear appears there until the filter accepts it. |

### Sweep errors and status

| ID           | Requirement |
| ------------ | ----------- |
| REQ_TBRE_36  | The engine shall present no clear for a swept capability with a [read error](#terms-used-in-the-revocation-engine-requirements) on one of its sweep reads. |
| REQ_TBRE_38a | Within a bounded number of `clk_i` cycles after each [read error](#terms-used-in-the-revocation-engine-requirements), the engine shall set `TBRE_STATUS.sweep_err`. |
| REQ_TBRE_38b | A response fault shall set `TBRE_STATUS.sweep_err` within a bounded number of `clk_i` cycles. |
| REQ_TBRE_38c | For each lookup fault, the engine shall set `TBRE_STATUS.sweep_err` within a bounded number of `clk_i` cycles. |
| REQ_TBRE_38d | The engine shall set `TBRE_STATUS.sweep_err` within a bounded number of `clk_i` cycles after each RMW filter fault. |
| REQ_TBRE_38e | `TBRE_STATUS.sweep_err` shall rise only within a bounded number of `clk_i` cycles after a [sweep error](#terms-used-in-the-revocation-engine-requirements). |
| REQ_TBRE_40  | `TBRE_STATUS.sweep_err` shall be a sticky field. |

### Fatal sweep faults

| ID           | Requirement |
| ------------ | ----------- |
| REQ_TBRE_39a | A read error on a well-formed answer with valid integrity shall not by itself cause the engine to raise `fatal_fault`. |
| REQ_TBRE_39b | Each response fault of the engine shall raise `fatal_fault` within a bounded number of `clk_i` cycles. |
| REQ_TBRE_39c | Within a bounded number of `clk_i` cycles after each lookup fault, the engine shall raise `fatal_fault`. |
| REQ_TBRE_39d | An RMW filter fault shall make the engine raise `fatal_fault` within a bounded number of `clk_i` cycles. |

## Register block and bus requirements

Software accesses the control and status registers (CSRs) through the TL-UL device port `regs_tl_d`.
`reggen` generates the register block from the [register description][register-description].
The block checks request integrity and rejects illegal accesses.

The [CSR checker](README.md#csr-checker) checks access rules, stored fields and hardware-external fields in the generated block.
The [sweep configuration requirements](#sweep-configuration-register-requirements) cover the two shadowed registers.

Testpoints: [`reg_bus`](../../data/cheriot_mem_sys_fpv_testplan.hjson#reg_bus), [`reg_integrity`](../../data/cheriot_mem_sys_fpv_testplan.hjson#reg_integrity), [`reg_fields`](../../data/cheriot_mem_sys_fpv_testplan.hjson#reg_fields).

**Requirements**

[Answers on the register interface](#answers-on-the-register-interface), [Integrity of the answers](#integrity-of-the-answers), [Illegal register accesses](#illegal-register-accesses), [Error responses and rejected writes](#error-responses-and-rejected-writes), [Registers that hardware writes](#registers-that-hardware-writes), [The integrity error code](#the-integrity-error-code).

### Terms used in the register block and bus requirements

| Term                           | Meaning |
| ------------------------------ | ------- |
| **Register request**           | A request the register interface accepts on `regs_tl_d_i`. |
| **Answer**                     | A response on `regs_tl_d_o`. |
| **Error answer**               | An answer with `d_error` set. |
| **Failed request**             | A request whose `cmd_intg` disagrees with the command fields or whose `data_intg` disagrees with `a_data`. The register block checks both codes in each cycle the request appears on `regs_tl_d_i`, even if the interface does not accept it. |
| **Illegal access**             | A register request that violates a rule from [REQ_REG_08a](#illegal-register-accesses) through [REQ_REG_12](#illegal-register-accesses). |
| **Hardware-written registers** | Registers with fields that the subsystem sets or drives. |
| **Software precedence**        | If software writes 1 to a field in the same cycle that hardware sets it, the field is 0 in the next cycle. |

The revocation engine drives `TBRE_REGWEN` and `TBRE_EPOCH` directly.
The register block exposes these hardware-external (`hwext`) fields in the same cycle.

| Register         | Offset | Reset value | Fields set or driven by hardware |
| ---------------- | ------ | ----------- | -------------------------------- |
| `INTR_STATE`     | `0x0`  | `0x0`       | `tbre_done` |
| `RECOV_ERR_CODE` | `0x10` | `0x0`       | `shadow_update_err` |
| `FATAL_ERR_CODE` | `0x14` | `0x0`       | `reg_intg`, `shadow_storage_err` |
| `TBRE_REGWEN`    | `0x18` | `0x1`       | `en` |
| `TBRE_STATUS`    | `0x28` | `0x0`       | `busy`, `start_err`, `sweep_err` |
| `TBRE_EPOCH`     | `0x2c` | `0x0`       | `active`, `count` |

### Answers on the register interface

| ID         | Requirement |
| ---------- | ----------- |
| REQ_REG_01 | The register interface shall answer each [register request](#terms-used-in-the-register-block-and-bus-requirements) exactly once. Every answer shall correspond to an accepted request. |
| REQ_REG_02 | In each answer, `d_source` shall equal the request's `a_source`. The answer's `d_size` shall equal the request's `a_size`. |
| REQ_REG_03 | The register interface shall answer a `Get` with `AccessAckData` and every other register request with `AccessAck`. |
| REQ_REG_05 | The register interface shall accept at most one register request in any two consecutive `clk_i` cycles. |

### Integrity of the answers

| ID         | Requirement |
| ---------- | ----------- |
| REQ_REG_06 | Each answer on `regs_tl_d_o` shall carry the TL-UL response integrity code for `d_opcode`, `d_size` and `d_error` in `rsp_intg`. |
| REQ_REG_07 | Each read answer shall carry the TL-UL integrity code for `d_data` in `data_intg`. Each write acknowledgment shall also carry that code (*RTL*). |

### Illegal register accesses

| ID          | Requirement |
| ----------- | ----------- |
| REQ_REG_08a | The register interface shall give an [error answer](#terms-used-in-the-register-block-and-bus-requirements) to each register request whose `a_opcode` is not `Get`, `PutFullData` or `PutPartialData`. |
| REQ_REG_08b | The register interface shall give an error answer to writes marked with `instr_type` of `MuBi4True`. It shall also return an error for a `Get` marked as an instruction fetch and for any request with an invalid `instr_type` encoding (*RTL*). An encoding other than `MuBi4True` or `MuBi4False` is invalid. |
| REQ_REG_09a | The register interface shall give an error answer to each register request whose `a_size` is greater than 2. |
| REQ_REG_09b | The register interface shall give an error answer to each register request whose `a_address` is not aligned to a boundary of `1 << a_size` bytes. |
| REQ_REG_09c | The register interface shall give an error answer to each register request whose `a_mask` marks a byte lane outside the lanes that `a_address` and `a_size` select. |
| REQ_REG_09d | The register interface shall give an error answer to each `PutFullData` register request with a 0 in `a_mask` for any active byte lane. |
| REQ_REG_10  | The register interface shall give an error answer to each write of 8 or 16 bits to an address that is not 4-byte aligned. |
| REQ_REG_11  | The register interface shall give an error answer if a write's `a_mask` omits a byte lane that the addressed register requires (*RTL*). The required lanes run from byte lane 0 through the lane containing the register's highest field bit. |
| REQ_REG_12  | If a register request's `a_address[5:2]` selects no register, the register interface shall return an error answer. The register block decodes only `a_address[5:2]`, so address bits outside that slice do not affect which register the block selects. |

### Error responses and rejected writes

| ID         | Requirement |
| ---------- | ----------- |
| REQ_REG_13 | The register interface shall give an error answer to each [failed request](#terms-used-in-the-register-block-and-bus-requirements) that it accepts. This includes reads with a `data_intg` mismatch and valid command integrity (*RTL*). |
| REQ_REG_14 | The register interface shall give an error answer only for a failed request or an [illegal access](#terms-used-in-the-register-block-and-bus-requirements). The byte-lane rule in [REQ_REG_11](#illegal-register-accesses) applies only to writes. A subword read that meets the remaining access rules shall return `d_error` equal to 0. |
| REQ_REG_15 | A write that receives an error answer shall make no software update to any register field. A failed write request shall also make no software update. The register block records that failure in `FATAL_ERR_CODE.reg_intg` ([REQ_REG_21](#the-integrity-error-code)). |

### Registers that hardware writes

| ID         | Requirement |
| ---------- | ----------- |
| REQ_REG_16 | In the first `clk_i` cycle after reset, each field of the [hardware-written registers](#terms-used-in-the-register-block-and-bus-requirements) shall hold its reset value. |
| REQ_REG_17 | For a successful software read of a hardware-written register, `d_data` shall report each field's value from the cycle in which the register interface accepted the read (*RTL*). On any successful register read, write-only bits shall return 0. Reserved bits shall also return 0 (*RTL*). |
| REQ_REG_18 | Software writes shall leave fields of software access type `ro` unchanged, regardless of the write data. The `ro` fields of the register block are `FATAL_ERR_CODE.reg_intg`, `FATAL_ERR_CODE.shadow_storage_err`, `TBRE_REGWEN.en`, `TBRE_STATUS.busy`, `TBRE_EPOCH.active` and `TBRE_EPOCH.count`, and hardware sets or drives each of them. |
| REQ_REG_19 | `TBRE_STATUS.start_err` and `TBRE_STATUS.sweep_err` shall each follow [software precedence](#terms-used-in-the-register-block-and-bus-requirements). |
| REQ_REG_23 | After reset, `INTR_ENABLE.tbre_done` shall be 0. Each successful write to `INTR_ENABLE` shall update the field with bit 0 of the write data. The field shall hold its value otherwise, and each successful read shall return it in bit 0. |
| REQ_REG_24 | Each non-shadowed field stored in the register block shall take the hardware data on the next `clk_i` edge when hardware enables an update without a concurrent software write to that field. |
| REQ_REG_25 | The write strobes for `INTR_TEST.tbre_done`, the write-only fields of `ALERT_TEST` and `TBRE_START.start` shall assert for each accepted, error-free write while the corresponding write enable, if any, is set. Each asserted strobe shall carry the corresponding data bit, including a written 0 (*RTL*). A failed or locked write shall assert none of these strobes. |

### The integrity error code

| ID         | Requirement |
| ---------- | ----------- |
| REQ_REG_21 | For each cycle in which `regs_tl_d_i` presents a [failed request](#terms-used-in-the-register-block-and-bus-requirements), `FATAL_ERR_CODE.reg_intg` shall be 1 within a bounded number of `clk_i` cycles. The bound starts at presentation, even without acceptance (*RTL*). The field shall also be 1 within a bounded number of `clk_i` cycles after each cycle in which the register block asserts multiple write enables or asserts one without a register write (*RTL*). The field shall rise only in response to these faults. |
| REQ_REG_22 | Once set, `FATAL_ERR_CODE.reg_intg` shall hold 1 until reset, regardless of software writes. |

## Alert requirements

The subsystem uses separate `prim_alert_sender` instances for `fatal_fault` and `recov_ctrl_update_err`.
Each sender drives its own `alert_tx_o` entry and receives pings and acknowledgments on the matching `alert_rx_i` entry.
The fatal sender latches a fatal request and [repeats the alert until reset](#the-alert-senders).

Testpoints: [`alert_sender`](../../data/cheriot_mem_sys_fpv_testplan.hjson#alert_sender), [`alert_causes`](../../data/cheriot_mem_sys_fpv_testplan.hjson#alert_causes).

**Requirements**

[The alert senders](#the-alert-senders), [The alert test](#the-alert-test), [Causes of the fatal alert](#causes-of-the-fatal-alert), [Causes of the recoverable alert](#causes-of-the-recoverable-alert).

### Terms used in the alert requirements

| Term               | Meaning |
| ------------------ | ------- |
| **Alert event**    | One full handshake between an alert pair on `alert_tx_o` and its acknowledgment pair on `alert_rx_i`. |
| **Raise an alert** | Request an alert from its sender. |
| **Ping**           | A change of level on the ping pair of `alert_rx_i` that requests a full handshake from the corresponding sender. |
| **Test write**     | A software write of 1 to the alert's `ALERT_TEST` field that receives no error on `regs_tl_d_o`. |

`AlertAsyncOn` enables the handshake synchronizers for both senders.

| **Fatal cause** | Requirement |
| --------------- | ----------- |
| A cycle in which a [failed request](#terms-used-in-the-register-block-and-bus-requirements) is presented on `regs_tl_d_i` | [REQ_ALT_06](#causes-of-the-fatal-alert) |
| A fault of the one-hot write enables of the register block | [REQ_ALT_06](#causes-of-the-fatal-alert), [REQ_REG_21](#the-integrity-error-code) |
| A meta SRAM answer with `d_error` to the RMW filter | [REQ_ALT_07](#causes-of-the-fatal-alert) |
| A meta SRAM answer to the RMW filter whose `rsp_intg` or `data_intg` does not match | [REQ_ALT_08](#causes-of-the-fatal-alert) |
| A request on `cored_tl_d_i` whose `cored_tag_h2d_i` is not a valid `mubi4_t` value | [REQ_ALT_09](#causes-of-the-fatal-alert) |
| A [storage error](#terms-used-in-the-sweep-configuration-requirements) of a shadowed sweep register | [REQ_ALT_10](#causes-of-the-fatal-alert) |
| A [faulty word](#terms-used-in-the-wtrc-requirements) that the WTRC takes, or a request [out of sequence](#terms-used-in-the-wtrc-requirements) that is not a capability store word | [REQ_WTRC_21a](#faults-sequence-errors-and-recovery), [REQ_WTRC_21b](#faults-sequence-errors-and-recovery) |
| A response fault, a lookup fault or an RMW filter fault of the revocation engine | [REQ_TBRE_39b](#fatal-sweep-faults), [REQ_TBRE_39c](#fatal-sweep-faults), [REQ_TBRE_39d](#fatal-sweep-faults) |
| A mismatch between the two lockstep copies, a fatal error of the second copy, or a fault of its reset counter | Lockstep is out of scope |
| Mode enables of the two lockstep copies that differ or are not valid while their comparison is on | Lockstep is out of scope |

### The alert senders

| ID          | Requirement |
| ----------- | ----------- |
| REQ_ALT_01a | When `fatal_fault` is raised, its sender shall start a fatal alert event within a bounded number of `clk_i` cycles. |
| REQ_ALT_01b | After a `fatal_fault` request, the sender shall repeat the fatal alert event until reset. The sender shall start each repeat within a bounded number of `clk_i` cycles of the preceding event. |
| REQ_ALT_01c | On a `recov_ctrl_update_err` request, the sender shall start a recoverable alert event within a bounded number of `clk_i` cycles. |
| REQ_ALT_02  | Each sender shall complete a handshake that the receiver accepts as the response to its [ping](#terms-used-in-the-alert-requirements) within a bounded number of `clk_i` cycles of the ping. If a native alert overlaps the ping, the receiver can accept a native alert handshake as the ping response. |
| REQ_ALT_02a | If a sender receives a non-complementary ping or acknowledgment pair on `alert_rx_i`, it shall drive both wires of its `alert_tx_o` pair to the same value within a bounded number of `clk_i` cycles. While the input pair remains non-complementary, the sender shall toggle both output wires together every `clk_i` cycle. |

### The alert test

| ID          | Requirement |
| ----------- | ----------- |
| REQ_ALT_03  | `ALERT_TEST.regwen` shall be 1 after reset. `ALERT_TEST.regwen` shall clear on the next `clk_i` edge after an error-free software write of 0. Only that write shall clear the field, and the field shall stay 0 until reset. |
| REQ_ALT_04a | While `ALERT_TEST.regwen` is 1 and no fatal alert event is in progress, each [test write](#terms-used-in-the-alert-requirements) to `ALERT_TEST.fatal_fault` shall start one fatal alert event within a bounded number of `clk_i` cycles. |
| REQ_ALT_04b | While `ALERT_TEST.regwen` is 0, a test write to `ALERT_TEST.fatal_fault` shall trigger no fatal alert event. |
| REQ_ALT_04c | While `ALERT_TEST.regwen` is 1 and no `fatal_fault` alert event is in progress, a test write to `ALERT_TEST.fatal_fault` that also writes 0 to `ALERT_TEST.regwen` shall start one event within a bounded number of `clk_i` cycles. |
| REQ_ALT_05a | While `ALERT_TEST.regwen` is 1 and no recoverable alert event is in progress, each test write to `ALERT_TEST.recov_ctrl_update_err` shall start one recoverable alert event within a bounded number of `clk_i` cycles. |
| REQ_ALT_05b | While `ALERT_TEST.regwen` is 0, a test write to `ALERT_TEST.recov_ctrl_update_err` shall trigger no recoverable alert event. |
| REQ_ALT_05c | While `ALERT_TEST.regwen` is 1 and no `recov_ctrl_update_err` alert event is in progress, a test write to `ALERT_TEST.recov_ctrl_update_err` that also writes 0 to `ALERT_TEST.regwen` shall start one event within a bounded number of `clk_i` cycles. |

### Causes of the fatal alert

| ID         | Requirement |
| ---------- | ----------- |
| REQ_ALT_06 | For every cycle that `regs_tl_d_i` presents a [failed request](#terms-used-in-the-register-block-and-bus-requirements), the subsystem shall request `fatal_fault` within a bounded number of `clk_i` cycles of that presentation. This applies even if the interface does not accept the request (*RTL*). The subsystem shall also request `fatal_fault` within a bounded number of `clk_i` cycles for each register write-enable fault defined by [REQ_REG_21](#the-integrity-error-code). |
| REQ_ALT_07 | After each meta SRAM response to the RMW filter with `d_error` set, the subsystem shall raise `fatal_fault` within a bounded number of `clk_i` cycles. |
| REQ_ALT_08 | The subsystem shall raise `fatal_fault` within a bounded number of `clk_i` cycles of a meta SRAM response to the RMW filter if the response fields fail the `rsp_intg` check or `d_data` fails the `data_intg` check. |
| REQ_ALT_09 | For each cycle with a request presented on `cored_tl_d_i` and an invalid `cored_tag_h2d_i`, the subsystem shall raise `fatal_fault` within a bounded number of `clk_i` cycles. A `cored_tag_h2d_i` value is invalid if it is neither `MuBi4True` nor `MuBi4False`. An invalid tag shall cause no alert request while `cored_tl_d_i` presents no request. |
| REQ_ALT_10 | For each [storage error](#terms-used-in-the-sweep-configuration-requirements) in a shadowed sweep register, the subsystem shall raise `fatal_fault` within a bounded number of `clk_i` cycles from the first cycle of the error. |
| REQ_ALT_12 | Before the first [fatal cause](#terms-used-in-the-alert-requirements) since reset, the subsystem shall send a `fatal_fault` event only in response to a ping or a test write to `ALERT_TEST.fatal_fault`. A [mode switch](#terms-used-in-the-enable-and-mode-switch-requirements) in the [enable order][enable-order] of `rv_core_ibex` shall not itself cause a `fatal_fault` request. A [meta SRAM refusal](#terms-used-in-the-meta-sram-access-requirements) shall not itself cause an alert request. An [NVM capability store](#terms-used-in-the-tag-filter-requirements) that fails only its compare or NVM read shall not itself cause an alert request. A sweep read error without a [response fault](#terms-used-in-the-revocation-engine-requirements) shall not itself cause an alert request. |

### Causes of the recoverable alert

| ID         | Requirement |
| ---------- | ----------- |
| REQ_ALT_11 | The subsystem shall raise `recov_ctrl_update_err` within a bounded number of `clk_i` cycles after each [mismatching second write](#terms-used-in-the-sweep-configuration-requirements) to a shadowed sweep register. |
| REQ_ALT_13 | The subsystem shall send a `recov_ctrl_update_err` event only in response to a ping, a [mismatching second write](#terms-used-in-the-sweep-configuration-requirements) to a shadowed sweep register, or a test write to `ALERT_TEST.recov_ctrl_update_err` while `ALERT_TEST.regwen` is 1. A recoverable event shall follow a mismatching second write within a bounded number of `clk_i` cycles. That bound also applies to [a test write on the idle, enabled sender](#the-alert-test). |

## End-to-end requirements

The core and revocation engine tag filters share a read-modify-write (RMW) filter through the tag arbiter.
The RMW filter reads and writes meta SRAM tag words through the meta access checkers.

These requirements apply in [CHERIoT mode](#terms-used-in-the-enable-and-mode-switch-requirements) from the [mode switch](#terms-used-in-the-enable-and-mode-switch-requirements).

Testpoints: [`e2e_subsystem`](../../data/cheriot_mem_sys_fpv_testplan.hjson#e2e_subsystem).

**Requirements**

[Tags that software reads and writes](#tags-that-software-reads-and-writes), [Progress of the core](#progress-of-the-core), [Revocation](#revocation).

### Terms used in the end-to-end requirements

| Term                       | Meaning |
| -------------------------- | ------- |
| **Capability**             | A pair of words at an 8-byte-aligned address in main SRAM or NVM. Its **tag** is the corresponding bit in the meta SRAM. |
| **Hinted capability load** | A core read on `cored_tl_d_i` at a 64-bit-aligned address with `cored_tag_h2d_i` set to `MuBi4True`. Its **returned tag** is the response tag on `cored_tag_d2h_o`. |
| **Tag update**             | A request the RMW filter accepts to set or clear a capability's tag, from a core write, a [WTRC tag write](#terms-used-in-the-wtrc-requirements) or a revocation engine clear. The filter accepts updates and lookups one at a time, which orders them. |
| **Memory conditions**      | The meta SRAM answers every request with valid integrity and without `d_error`. Each read returns the last value written to its word. |
| **Untouched**              | No core write touches the swept capability during its [watch window](#terms-used-in-the-revocation-engine-requirements) or its clear's [stale window](#terms-used-in-the-revocation-engine-requirements). A core write in either window makes it **touched**. |

### Tags that software reads and writes

| ID          | Requirement |
| ----------- | ----------- |
| REQ_E2E_01  | While the [memory conditions](#terms-used-in-the-end-to-end-requirements) hold, a CHERIoT-mode [hinted capability load](#terms-used-in-the-end-to-end-requirements) to a [tagged region](#terms-used-in-the-tag-filter-requirements) shall return the tag from that capability's last [tag update](#terms-used-in-the-end-to-end-requirements) before the lookup. If that capability has had no tag update since reset, the load shall return its tag as held in meta SRAM at the [mode switch](#terms-used-in-the-enable-and-mode-switch-requirements). |
| REQ_E2E_02  | While the memory conditions hold, every core write to main SRAM in [CHERIoT mode](#terms-used-in-the-enable-and-mode-switch-requirements) shall trigger a tag update for the addressed capability. The update shall write 1 for a [request tag](#terms-used-in-the-tag-filter-requirements) of `MuBi4True` and 0 for any other value. |
| REQ_E2E_03a | While the memory conditions hold, each core write to NVM in [CHERIoT mode](#terms-used-in-the-enable-and-mode-switch-requirements) with a [request tag](#terms-used-in-the-tag-filter-requirements) other than `MuBi4True` shall trigger a tag update that clears the addressed capability's tag. |
| REQ_E2E_03b | While the memory conditions hold, a [capability store to NVM](#terms-used-in-the-tag-filter-requirements) shall set the capability's tag through its [WTRC tag write](#terms-used-in-the-wtrc-requirements) if [W0 and W1](#terms-used-in-the-wtrc-requirements) both match. |
| REQ_E2E_04  | While the memory conditions hold, a tag update shall leave the tags of all other capabilities unchanged. |

### Progress of the core

| ID         | Requirement |
| ---------- | ----------- |
| REQ_E2E_05 | While `xbar_main` and the meta SRAM answer every request they accept, the subsystem shall answer every core access it accepts on `cored_tl_d_i`, regardless of requests from the revocation engine. |

### Revocation

| ID         | Requirement |
| ---------- | ----------- |
| REQ_E2E_06 | While the memory conditions hold, the clear for each revoked, [untouched](#terms-used-in-the-end-to-end-requirements) capability in a [clean sweep](#terms-used-in-the-revocation-engine-requirements) shall update that capability's tag to 0. The tag shall stay 0 until the capability's next tag update. |
| REQ_E2E_07 | While the memory conditions hold, the tag installed by a completed core update to a [touched](#terms-used-in-the-end-to-end-requirements) capability shall stay unchanged until a later independent tag update. The clear from the same sweep shall not override the core tag update. |
| REQ_E2E_08 | While the memory conditions hold, the engine shall advance `TBRE_EPOCH.count` only after every [revoked capability](#terms-used-in-the-revocation-engine-requirements) in the sweep has either been cleared or superseded by a completed core tag update. The core update shall come from a write that touched the capability during its watch or stale window. |

## Security countermeasures

The [`INTERSIG.MUBI` suffix][intersig-mubi-suffix] marks multi-bit encoding on inter-IP signals outside the bus interface.

| Countermeasure            | Requirements |
| ------------------------- | ------------ |
| `BUS.INTEGRITY`           | [REQ_TF_17](#the-lookup-request), [REQ_TF_19](#the-answer-to-the-core), [REQ_TF_24](#the-answer-to-the-core), [REQ_TF_27](#joining-the-answers), [REQ_WTRC_02](#the-words-of-a-capability-store), [REQ_WTRC_09](#answers-to-capability-store-words), [REQ_WTRC_15](#the-wtrc-tag-write), [REQ_WTRC_16](#the-wtrc-tag-write), [REQ_WTRC_21a](#faults-sequence-errors-and-recovery), [REQ_RMW_13](#integrity-of-the-requests-that-the-filter-sends), [REQ_RMW_14](#integrity-of-the-requests-that-the-filter-sends), [REQ_RMW_15](#integrity-of-the-requests-that-the-filter-sends), [REQ_RMW_16](#integrity-of-the-requests-that-the-filter-sends), [REQ_META_07](#refused-requests), [REQ_META_08](#refused-requests), [REQ_TBRE_18a](#the-sweep-reads), [REQ_TBRE_18b](#the-sweep-reads), [REQ_TBRE_22a](#the-revocation-decision), [REQ_TBRE_22b](#the-revocation-decision), [REQ_TBRE_39b](#fatal-sweep-faults), [REQ_REG_06](#integrity-of-the-answers), [REQ_REG_07](#integrity-of-the-answers), [REQ_REG_13](#error-responses-and-rejected-writes), [REQ_REG_21](#the-integrity-error-code), [REQ_ALT_06](#causes-of-the-fatal-alert), [REQ_ALT_08](#causes-of-the-fatal-alert) |
| `TBRE.CONFIG.SHADOW`      | [REQ_SWP_01a](#updating-a-shadowed-register), [REQ_SWP_01c](#storage-errors), [REQ_SWP_01d](#storage-errors), [REQ_SWP_02](#updating-a-shadowed-register), [REQ_SWP_03](#updating-a-shadowed-register), [REQ_SWP_04](#updating-a-shadowed-register), [REQ_SWP_05](#storage-errors), [REQ_SWP_06](#storage-errors), [REQ_SWP_07](#storage-errors), [REQ_SWP_11a](#locking), [REQ_SWP_14](#storage-errors), [REQ_SWP_15](#storage-errors), [REQ_SWP_16](#sweep-register-layout), [REQ_ALT_10](#causes-of-the-fatal-alert), [REQ_ALT_11](#causes-of-the-recoverable-alert), [REQ_ALT_13](#causes-of-the-recoverable-alert) |
| `MEM.SW_NOACCESS`         | [REQ_META_01](#legal-requests), [REQ_META_02](#legal-requests), [REQ_META_03](#legal-requests), [REQ_META_04](#legal-requests), [REQ_ENA_03](#outside-cheriot-mode) |
| `INTERSIG.MUBI`           | [REQ_ENA_01](#outside-cheriot-mode), [REQ_ENA_02](#outside-cheriot-mode), [REQ_ENA_03](#outside-cheriot-mode), [REQ_ENA_04](#outside-cheriot-mode), [REQ_ENA_05](#outside-cheriot-mode), [REQ_ENA_06](#at-the-mode-switch) |
| `CORED_TAG.INTERSIG.MUBI` | [REQ_TF_10](#lookups), [REQ_TF_16](#the-lookup-request), [REQ_TF_32](#the-tag-of-the-answer), [REQ_ALT_09](#causes-of-the-fatal-alert) |

The [FPV plan](README.md#out-of-scope) places the lockstep countermeasures `LOGIC.SHADOW` and `CHERIOT_ENABLE.CTRL.REDUN` out of scope.

## Sources of each requirement

Each feature lists its sources by register field, document or RTL.
The IDs in the Requirements column link to the subsections that state each requirement.

### Enable and mode switch sources

**Documents**

| Section | Requirements |
| ------- | ------------ |
| [Tag Filter][tag-filter-2]: "A meta lookup is needed when CHERIoT mode is enabled" | [REQ_ENA_01](#outside-cheriot-mode) |
| [Revocation Engine][revocation-engine]: "the subsystem is in CHERIoT mode (a strict `MuBi4True` on `cheriot_ena_i`)" | [REQ_ENA_01](#outside-cheriot-mode) |
| [Register description][register-description]: "In ePMP mode the entire meta SRAM is inaccessible" ... "No tag lookups are issued." | [REQ_ENA_01](#outside-cheriot-mode) |
| [WTRC][]: "A capability store to the NVM (a write in strict CHERIoT mode to the NVM with the tag sideband set)" ... "Every other access passes through the WTRC unchanged" | [REQ_ENA_02](#outside-cheriot-mode) |
| [Access Checkers][access-checkers]: "any `cheriot_ena_i` value other than a strict `MuBi4True` - including a strict `MuBi4False` - makes the entire meta SRAM inaccessible from all four ports." | [REQ_ENA_03](#outside-cheriot-mode) |
| [Register description][register-description]: "In ePMP mode the entire meta SRAM is inaccessible through all four ports" | [REQ_ENA_03](#outside-cheriot-mode) |
| [Meta SRAM Address Map][meta-sram-address-map]: "the window returns a TL-UL error while the system is in ePMP mode." | [REQ_ENA_04](#outside-cheriot-mode) |
| [Access Checkers][access-checkers]: "Each of the four requesters passes an access checker" ... "`cheriot_ena_i` is `MuBi4True`." ... "Everything else is steered to a `tlul_err_resp` instance and answered with a TL-UL error." | [REQ_ENA_04](#outside-cheriot-mode) |
| [Tag Filter][tag-filter-2]: "the tag read from the meta SRAM is presented and captured" | [REQ_ENA_05](#outside-cheriot-mode) |
| [Ibex CHERIoT extension][ibex-cheriot-extension]: "Must be IbexMuBiOn if and only if the loaded word has a stored/valid capability tag and the request was a capability load, else IbexMuBiOff." | [REQ_ENA_05](#outside-cheriot-mode) |
| [`rv_core_ibex` enable distribution][enable-order]: "none of them adds a flop, so Ibex and the memory subsystem see the enables in the switch's order." | [REQ_ENA_06](#at-the-mode-switch) |
| [Lockstep][]: each copy receives its enable with one buffered copy per consumer. | [REQ_ENA_06](#at-the-mode-switch) |
| [Access Checkers][access-checkers]: the access checks use the current value of `cheriot_ena_i`. | [REQ_ENA_06](#at-the-mode-switch) |
| [`rv_core_ibex` error state][rv-core-ibex-error-state]: "every step into it writes an invalid multi-bit value into all enables of the switch." | [REQ_ENA_06](#at-the-mode-switch) |
| [`rv_core_ibex` write sequence][rv-core-ibex-write-sequence]: "A capability access that reached the memory subsystem before its enable would lose the tag of a stored capability, or load a capability untagged." | [REQ_ENA_07](#at-the-mode-switch) |

**RTL**

| File and line | Requirements |
| ------------- | ------------ |
| RTL: [cheriot_tag_filter.sv][tag-filter], `lookup: require_lookup,` and `assign require_join = meta_rsp.lookup \|\| cap_tag_wr;`. The tag filter stores the lookup decision of each access in its metadata FIFO when it accepts the access and joins the answer by that stored decision. No document states how the subsystem answers a core access that is in flight at the mode switch. | [REQ_ENA_07](#at-the-mode-switch) |

### Tag filter sources

**Documents**

| Section | Requirements |
| ------- | ------------ |
| [Block Diagram][block-diagram]: "The data half of the access, forwarded to SRAM, NVM and peripherals." | [REQ_TF_01](#forwarding-to-the-host-port) |
| [Tag Filter][tag-filter-2]: "The tag filter forks each core data access into up to three streams, the host port" | [REQ_TF_01](#forwarding-to-the-host-port) |
| [Timing][]: "a request propagates combinationally from `cored_tl_d` through the tag filter" | [REQ_TF_02](#forwarding-to-the-host-port), [REQ_TF_13](#lookups) |
| [Tag Filter][tag-filter-2]: "forks each core data access into up to three streams" | [REQ_TF_03](#forwarding-to-the-host-port) |
| [WTRC][]: "Every other access passes through the WTRC unchanged" | [REQ_TF_03](#forwarding-to-the-host-port) |
| [Tag Filter][tag-filter-2]: "A meta lookup is needed when CHERIoT mode is enabled, the access targets memory capable of holding capabilities" ... "the access is a 64-bit-aligned read that the core hints as a capability load." | [REQ_TF_10](#lookups) |
| [Ibex load-store unit][ibex-load-store-unit], `data_tag_o`: "on both beats of a" ... "capability load to request tag data from" ... "memory, else" | [REQ_TF_10](#lookups) |
| [Tag Filter][tag-filter-2]: "the access is a write, of any kind." ... "Writes always look up because a non-capability store must clear the tag of the location it overwrites." | [REQ_TF_11](#lookups) |
| [Tag Filter][tag-filter-2]: "A meta lookup is needed when" ... "The exception is a capability store to the NVM, which the WTRC verifies (below): it is not looked up" | [REQ_TF_12](#lookups) |
| [WTRC][]: "towards the meta port (ahead of any lookup)" | [REQ_TF_13](#lookups) |
| [Metadata Encoding][metadata-encoding]: "Capability tag  \| one 8-byte capability \| 256 bytes of data" | [REQ_TF_14](#the-lookup-request) |
| [Meta SRAM Address Map][meta-sram-address-map]: "NVM capability tags" ... "Main SRAM capability tags" | [REQ_TF_14](#the-lookup-request) |
| [Metadata Encoding][metadata-encoding]: "both at bit granularity, both packed into 32-bit words" | [REQ_TF_15](#the-lookup-request) |
| [Block Diagram][block-diagram]: "the request tag is the tag of a store" ... "Decoding is strict: only `MuBi4True` reads as tagged" | [REQ_TF_16](#the-lookup-request) |
| [Error Handling][error-handling]: "Tag read as clear (a store clears the tag, a load returns untagged)" | [REQ_TF_16](#the-lookup-request) |
| [Overview][]: "Requests that the subsystem generates or rewrites get command and data integrity" | [REQ_TF_17](#the-lookup-request) |
| [TL-UL][]: "This is the calculated integrity of the instruction type, transaction address, transaction op code and mask." | [REQ_TF_17](#the-lookup-request) |
| [RMW Filter][rmw-filter]: "A read is forwarded and the tag bit is picked out of the response word" ... "A write is turned into a `Get` of the meta word" The RMW filter receives each lookup and turns the lookup of a write into its `Get` itself, so it tells a read from a write by the opcode of the lookup. | [REQ_TF_18](#the-lookup-request) |
| [Tag Filter][tag-filter-2]: "the streams are joined together and the data response is returned to the core." | [REQ_TF_19](#the-answer-to-the-core), [REQ_TF_24](#the-answer-to-the-core) |
| [TL-UL][]: "All bus devices must simply return the associated `a_source` on the response `d_source` bus." | [REQ_TF_19](#the-answer-to-the-core), [REQ_TF_35](#flow-control) |
| [Tag Filter][tag-filter-2]: "A meta error on an error-free host response sets `d_error` and updates the response integrity" | [REQ_TF_24](#the-answer-to-the-core) |
| [Timing][]: "and the response propagates back the same way." | [REQ_TF_25](#joining-the-answers) |
| [Tag Filter][tag-filter-2]: "After receiving the responses, the streams are joined together and the data response is returned to the core." | [REQ_TF_25](#joining-the-answers), [REQ_TF_35](#flow-control) |
| [Tag Filter][tag-filter-2]: "Error responses from either the host or the meta path are merged into `d_error` towards the core." | [REQ_TF_26](#joining-the-answers) |
| [Tag Filter][tag-filter-2]: "A meta error on an error-free host response sets `d_error` and updates the response integrity by the difference that makes" ... "a correct integrity stays correct and a broken one stays broken." | [REQ_TF_27](#joining-the-answers) |
| [Tag Filter][tag-filter-2]: "on a response whose FIFO entry was marked aligned, the tag read from the meta SRAM is presented" | [REQ_TF_28a](#the-tag-of-the-answer) |
| [Tag Filter][tag-filter-2]: "the tag read from the meta SRAM is presented and captured" | [REQ_TF_28b](#the-tag-of-the-answer) |
| [Ibex CHERIoT extension][ibex-cheriot-extension]: "Must be IbexMuBiOn if and only if the loaded word has a stored/valid capability tag and the request was a capability load" | [REQ_TF_29a](#the-tag-of-the-answer) |
| [Block Diagram][block-diagram]: "an invalid encoding reads as untagged" | [REQ_TF_29a](#the-tag-of-the-answer) |
| [Tag Filter][tag-filter-2]: "on the following unaligned response the captured value is presented again" | [REQ_TF_30a](#the-tag-of-the-answer) |
| [Tag Filter][tag-filter-2]: "the captured value is presented again and then cleared" | [REQ_TF_30b](#the-tag-of-the-answer) |
| [Tag Filter][tag-filter-2]: "a write answered between the two words of a capability is returned untagged" | [REQ_TF_31a](#the-tag-of-the-answer) |
| [Tag Filter][tag-filter-2]: "Only read responses take part" ... "and leaves the captured value alone." | [REQ_TF_31b](#the-tag-of-the-answer) |
| [Block Diagram][block-diagram]: "encodes the response tag there, without a flop, so the tag stays in the cycle of its TL-UL beat" | [REQ_TF_32](#the-tag-of-the-answer) |
| [Ibex CHERIoT extension][ibex-cheriot-extension]: "the request was a capability load, else IbexMuBiOff" | [REQ_TF_32](#the-tag-of-the-answer) |
| [`rv_core_ibex` capability tag sideband][rv-core-ibex-capability-tag-side]: "The wrapper converts between `ibex_mubi_t` and `mubi4_t` by swapping bits 1 and 0" | [REQ_TF_32](#the-tag-of-the-answer) |
| [Tag Filter][tag-filter-2]: "so it never refuses a response (`MetaRspAlwaysAccepted_A`)" | [REQ_TF_33](#flow-control) |
| [Tag Filter][tag-filter-2]: "The FIFO depth sets the number of outstanding transactions the filter supports" ... "It is two for the core's tag filter" | [REQ_TF_34](#flow-control) |

**RTL**

| File and line | Requirements |
| ------------- | ------------ |
| RTL: [cheriot_tag_filter.sv][tag-filter], `logic [7:3] bit_sel;`, `addr_stem = tl_d_i.a_address - MainSramBaseAddr;` and `addr_stem = tl_d_i.a_address - NvmBaseAddr;`. The bit select is the address offset in the region, divided by 8 and taken modulo 32. No document states which bit of a meta word holds the tag of which capability. | [REQ_TF_15](#the-lookup-request) |
| RTL: [cheriot_tag_filter.sv][tag-filter], `assign tag_m_o =` the decoded request tag `tag_d_i` outside a WTRC tag write. The tag of a lookup is the decoded request tag, for a `PutPartialData` as for a `PutFullData`. No document states the tag that a tagged write narrower than a word sets. | [REQ_TF_16](#the-lookup-request) |
| RTL: [cheriot_tag_filter.sv][tag-filter], `tl_m_o = tl_d_i;` followed by the address and integrity fields only. The lookup takes every field but the address and the command integrity from its core access. No document states the opcode of a lookup. | [REQ_TF_18](#the-lookup-request) |
| RTL: [cheriot_tag_filter.sv][tag-filter], `tag_d_d = require_join && meta_buf_tag;`. Without a lookup `require_join` is 0, so the answer to such an aligned read writes 0 into the captured tag. No document states what an aligned read without a lookup leaves in the captured tag. | [REQ_TF_29b](#the-tag-of-the-answer) |
| RTL: [cheriot_tag_filter.sv][tag-filter], `(meta_rsp.aligned ? (require_join && meta_buf_tag) : tag_d_q);`. The answer to an unaligned read presents the captured tag without a reference to its own request tag. [Error Handling][error-handling] says a load with an invalid request tag returns untagged. The [Tag Filter][tag-filter-2] section repeats the captured tag on the following unaligned response and does not specify which rule takes precedence when its request tag is invalid. | [REQ_TF_30a](#the-tag-of-the-answer) |

### NVM capability store (WTRC) sources

**Documents**

| Section | Requirements |
| ------- | ------------ |
| [WTRC][]: "is not written: it is turned into a `Get` of the word it targets" | [REQ_WTRC_01](#the-words-of-a-capability-store) |
| [WTRC][]: "with recomputed command integrity" | [REQ_WTRC_02](#the-words-of-a-capability-store) |
| [WTRC][]: "It does no lookup." | [REQ_WTRC_03a](#the-words-of-a-capability-store) |
| [Tag Filter][tag-filter-2]: "The exception is a capability store to the NVM, which the WTRC verifies (below): it is not looked up" | [REQ_WTRC_03a](#the-words-of-a-capability-store) |
| [Tag Filter][tag-filter-2]: "it is not looked up, and only its second word writes the tag, once the store is verified." | [REQ_WTRC_03b](#the-words-of-a-capability-store) |
| [WTRC][]: "If W1 and W0 both matched, W1's NVM response turns into the capability's tag write" ... "Otherwise `AccessAck` with `d_error`, and no tag write." | [REQ_WTRC_10](#the-words-of-a-capability-store) |
| [WTRC][]: "so that W1 is only verified together with the W0 of the same capability" | [REQ_WTRC_10](#the-words-of-a-capability-store) |
| [Error Handling][error-handling]: "a bad NVM response integrity, not a full-word `PutFullData`, or out of the W0-W1 sequence" ... "tag unchanged" | [REQ_WTRC_10](#the-words-of-a-capability-store) |
| [Metadata Encoding][metadata-encoding]: "Capability tag  \| one 8-byte capability \| 256 bytes of data" | [REQ_WTRC_11](#the-wtrc-tag-write) |
| [Meta SRAM Address Map][meta-sram-address-map]: "NVM capability tags" | [REQ_WTRC_11](#the-wtrc-tag-write) |
| [Register description][register-description]: "It sets the tag of the capability only if the NVM already holds the stored capability." | [REQ_WTRC_13](#the-wtrc-tag-write) |
| [RMW Filter][rmw-filter]: "A write is turned into a `Get` of the meta word" | [REQ_WTRC_14](#the-wtrc-tag-write) |
| [Overview][]: "Requests that the subsystem generates or rewrites get command and data integrity" | [REQ_WTRC_15](#the-wtrc-tag-write), [REQ_WTRC_16](#the-wtrc-tag-write) |
| [TL-UL][]: "This is calculated integrity of the write data." | [REQ_WTRC_16](#the-wtrc-tag-write) |
| [Timing][]: "W1's tag write is only issued once W1's NVM read has returned" | [REQ_WTRC_17](#the-wtrc-tag-write) |
| [WTRC][]: "towards the meta port (ahead of any lookup)" | [REQ_WTRC_18](#the-wtrc-tag-write) |
| [WTRC][]: "`d_error` if the NVM read failed, the store is not a full-word `PutFullData`, is out of sequence, or its data or data integrity differ from the NVM's." | [REQ_WTRC_04](#answers-to-capability-store-words) |
| [Error Handling][error-handling]: "Capability store to the NVM with a bad command or data integrity, a bad NVM response integrity" ... "`d_error` towards the core, tag unchanged" | [REQ_WTRC_04](#answers-to-capability-store-words) |
| [WTRC][]: "A W0 taken always opens a capability, and W1's answer closes it" | [REQ_WTRC_05](#answers-to-capability-store-words) |
| [TL-UL][]: "All bus devices must simply return the associated `a_source` on the response `d_source` bus." | [REQ_WTRC_05](#answers-to-capability-store-words), [REQ_WTRC_08](#answers-to-capability-store-words) |
| [WTRC][]: "the tag filter joins a local `AccessAck` with the tag write's response" ... "Otherwise `AccessAck` with `d_error`, and no tag write." | [REQ_WTRC_06](#answers-to-capability-store-words) |
| [Tag Filter][tag-filter-2]: "Only read responses take part: a write answered between the two words of a capability is returned untagged" | [REQ_WTRC_07](#answers-to-capability-store-words) |
| [WTRC][]: "a bad response integrity of the NVM's answer to one (checked before the WTRC builds its own answer)" | [REQ_WTRC_09](#answers-to-capability-store-words) |
| [Usage of User Bits][usage-of-user-bits]: "This is the calculated integrity of the response op code, response size and response error." | [REQ_WTRC_09](#answers-to-capability-store-words) |
| [WTRC][]: "Otherwise `AccessAck` with `d_error`, and no tag write" | [REQ_WTRC_19a](#answers-to-capability-store-words) |
| [WTRC][]: "the tag filter joins a local `AccessAck` with the tag write's response, so W1 carries its error" | [REQ_WTRC_19b](#answers-to-capability-store-words) |
| [Error Handling][error-handling]: "Capability store to the NVM with a bad command or data integrity, a bad NVM response integrity, not a full-word `PutFullData`, or out of the W0-W1 sequence" ... "`d_error` towards the core, tag unchanged, and `fatal_fault` alert" | [REQ_WTRC_20](#faults-sequence-errors-and-recovery) |
| [WTRC][]: "The WTRC raises `fatal_fault` only for what the core cannot produce" | [REQ_WTRC_21a](#faults-sequence-errors-and-recovery) |
| [Error Handling][error-handling]: "`d_error` towards the core, tag unchanged, and `fatal_fault` alert" | [REQ_WTRC_21a](#faults-sequence-errors-and-recovery) |
| [Error Handling][error-handling]: "Any other request out of the W0-W1 sequence of a capability store to the NVM \| `fatal_fault` alert" | [REQ_WTRC_21b](#faults-sequence-errors-and-recovery), [REQ_WTRC_23](#other-accesses) |
| [WTRC][]: "Its answer is a bus error, never an alert: software can store anything to the NVM." | [REQ_WTRC_21c](#faults-sequence-errors-and-recovery) |
| [Error Handling][error-handling]: "Capability store to the NVM that does not match the NVM contents, or whose NVM read fails \| `d_error` towards the core, tag unchanged" | [REQ_WTRC_21c](#faults-sequence-errors-and-recovery) |
| [WTRC][]: "A W0 taken always opens a capability, and W1's answer closes it; the next W0 may be taken in the cycle W1 is answered." | [REQ_WTRC_25a](#faults-sequence-errors-and-recovery) |
| [WTRC][]: "A W0 taken always opens a capability" ... "Otherwise `AccessAck` with `d_error`, and no tag write." | [REQ_WTRC_25b](#faults-sequence-errors-and-recovery) |
| [WTRC][]: "Every other access passes through the WTRC unchanged and with unchanged timing" | [REQ_WTRC_22](#other-accesses) |
| [WTRC][]: "Every other access passes through the WTRC unchanged" | [REQ_WTRC_23](#other-accesses), [REQ_WTRC_24](#other-accesses) |
| [Ibex load-store unit][ibex-load-store-unit]: "it is assumed that the memory requests will be kept in-order" | [REQ_WTRC_24](#other-accesses) |

**RTL**

| File and line | Requirements |
| ------------- | ------------ |
| RTL: [cheriot_wtrc.sv][cheriot-wtrc-sv], `assign tag_stem = meta_addr_t'({cap_q, 3'b000} - NvmBaseAddr);` and `assign bit_sel_m_o = tag_stem.bit_sel;`. The bit select is the capability's offset in the NVM, divided by 8 and taken modulo 32. No document states which bit of a meta word holds the tag of which capability. | [REQ_WTRC_12](#the-wtrc-tag-write) |
| RTL: [cheriot_wtrc.sv][cheriot-wtrc-sv], `tl_m_o.a_opcode = tlul_pkg::PutFullData;` with `tl_m_o.a_mask = '1;`. The WTRC presents its tag write as a full-word write, and the RMW filter then changes only the tag bit that the bit select names. No document states the opcode of the WTRC tag write. | [REQ_WTRC_14](#the-wtrc-tag-write) |
| RTL: [cheriot_wtrc.sv][cheriot-wtrc-sv], `tlul_rsp_intg_gen` with `.EnableRspIntgGen (1'b1)`. The WTRC computes the response integrity of each answer that it builds. | [REQ_WTRC_09](#answers-to-capability-store-words) |

### Tag arbiter sources

**Documents**

| Section | Requirements |
| ------- | ------------ |
| [RMW Filter][rmw-filter]: "a `cheriot_socket_m1` arbitrates their meta ports, carrying the tag and bit select sideband, onto the single RMW filter", "so every tag update of the subsystem goes through one read-modify-write" | [REQ_ARB_01](#forwarded-requests) |
| [RMW Filter][rmw-filter]: "arbitrates their meta ports, carrying the tag and bit select sideband, onto the single RMW filter" | [REQ_ARB_02](#forwarded-requests) |
| [Usage of User Bits][usage-of-user-bits]: "carries the command integrity of the transaction" | [REQ_ARB_02](#forwarded-requests) |
| [RMW Filter][rmw-filter]: "carrying the tag and bit select sideband" | [REQ_ARB_08](#forwarded-requests), [REQ_ARB_17](#answers) |
| [Timing][]: "the `cheriot_socket_m1` in front of the RMW filter, the RMW filter" | [REQ_ARB_21](#forwarded-requests) |
| [Revocation Engine][revocation-engine]: "a core write to the same capability marks the clear stale, and the RMW filter then only reads the tag word" | [REQ_ARB_21](#forwarded-requests) |
| [RMW Filter][rmw-filter]: "so every answer returns to the tag filter that sent the request" | [REQ_ARB_10](#answers) |
| [Source ID growth][source-id-growth]: "need to add source bits during request routing in order to be able to correctly route the response", "returned to the originator's `d_source`", "ensure no significant bits of `a_source` are lost in `M:1` sockets" | [REQ_ARB_11](#answers) |
| [Timing][]: "and the response propagates back the same way" | [REQ_ARB_12](#answers), [REQ_ARB_20](#arbitration-and-timing) |
| [Usage of User Bits][usage-of-user-bits]: "carries the response integrity of the transaction" | [REQ_ARB_12](#answers) |
| [RMW Filter][rmw-filter]: "arbitrates their meta ports" | [REQ_ARB_18](#arbitration-and-timing) |
| [`tlul_socket_m1`][tlul-socket-m1], from which the RTL derives the tag arbiter: "Requests coming from each host ports are arbitrated in the socket based on round-robin scheme." | [REQ_ARB_18](#arbitration-and-timing) |
| [Timing][]: "a request propagates combinationally from `cored_tl_d` through the tag filter, the `cheriot_socket_m1` in front of the RMW filter" | [REQ_ARB_19](#arbitration-and-timing) |

**RTL**

| File and line | Requirements |
| ------------- | ------------ |
| RTL: [cheriot_mem_sys_core.sv][cheriot-mem-sys-core-sv], `rmw_tl_h2d = rmw_sock_tl_h2d;`, which passes each arbitrated request to the RMW filter. The logic after that line changes the opcode of one kind of request only, to `Get`: a clear of the revocation engine, on input 1, that a core write has marked stale. | [REQ_ARB_21](#forwarded-requests) |
| RTL: [cheriot_socket_m1.sv][cheriot-socket-m1-sv], `prim_arbiter_ppc #(`, and [tlul_pkg.sv][tlul-pkg-sv], `parameter ArbiterImpl = "PPC";`. The [selected arbiter][selected-arbiter] advances its priority mask after an accepted request, so the tag arbiter grants its two inputs in round-robin order. No document states the arbitration policy of `cheriot_socket_m1` itself. | [REQ_ARB_18](#arbitration-and-timing) |

### RMW filter sources

**Documents**

| Section | Requirements |
| ------- | ------------ |
| [RMW Filter][rmw-filter]: "A read is forwarded and the tag bit is picked out of the response word", "A write is turned into a `Get` of the meta word", "it costs one meta SRAM read per 32-bit store" | [REQ_RMW_01](#requests-to-the-meta-sram) |
| [RMW Filter][rmw-filter]: "A read is forwarded and the tag bit is picked out of the response word" | [REQ_RMW_02](#requests-to-the-meta-sram) |
| [RMW Filter][rmw-filter]: "A write is turned into a `Get` of the meta word" | [REQ_RMW_03](#requests-to-the-meta-sram) |
| [Metadata Encoding][metadata-encoding] specifies 32-bit meta words. | [REQ_RMW_03](#requests-to-the-meta-sram) |
| [TL-UL Protocol Checker][tl-ul-protocol-checker]: the number of set mask bits equals the transfer size in bytes. | [REQ_RMW_03](#requests-to-the-meta-sram) |
| [RMW Filter][rmw-filter]: "The meta SRAM reads and writes it issues for a write carry the requester's `a_source`" | [REQ_RMW_04](#requests-to-the-meta-sram) |
| [RMW Filter][rmw-filter]: "the tag bit is picked out of the response word" | [REQ_RMW_05](#read-answers) |
| [RMW Filter][rmw-filter]: "and separately reports `d_error`" | [REQ_RMW_06](#read-answers) |
| [RMW Filter][rmw-filter]: "If the stored tag bit already equals the tag to be written", "Otherwise the word is captured, the bit is modified, and the FSM advances.", "a read plus a write only when the tag actually changes" | [REQ_RMW_07](#the-write-back) |
| [Error Handling][error-handling]: "Device error on the tag path", "Read-modify-write aborted" | [REQ_RMW_07](#the-write-back), [REQ_RMW_11](#write-answers) |
| [RMW Filter][rmw-filter]: "Otherwise the word is captured, the bit is modified" | [REQ_RMW_08](#the-write-back) |
| [RMW Filter][rmw-filter]: "A write is turned into a `Get` of the meta word", "The modified word is written back with `PutFullData`" | [REQ_RMW_10](#the-write-back) |
| [Usage of Opcode, Size and Mask][usage-of-opcode-size-and-mask]: "`a_size` should be `'h2` to indicate 32b write" | [REQ_RMW_10](#the-write-back) |
| [Explicit Error Cases][explicit-error-cases]: "`PutFullData` must mark all active lanes with a `'b1` in `a_mask`" | [REQ_RMW_10](#the-write-back) |
| [RMW Filter][rmw-filter]: "the read response is converted into an `AccessAck` towards the core" | [REQ_RMW_11](#write-answers) |
| [Usage of Opcode, Size and Mask][usage-of-opcode-size-and-mask]: "Write command acknowledgement, no data" | [REQ_RMW_11](#write-answers) |
| [RMW Filter][rmw-filter]: "The write response is forwarded to the core" | [REQ_RMW_12](#write-answers), [REQ_RMW_20](#answer-fields-and-completion) |
| [RMW Filter][rmw-filter]: the filter forwards the read of the meta word. | [REQ_RMW_13](#integrity-of-the-requests-that-the-filter-sends) |
| [Usage of User Bits][usage-of-user-bits]: command integrity covers the outgoing address and the other command fields. | [REQ_RMW_13](#integrity-of-the-requests-that-the-filter-sends) |
| [Description][]: "Requests that the subsystem generates or rewrites get command and data integrity" | [REQ_RMW_13](#integrity-of-the-requests-that-the-filter-sends), [REQ_RMW_14](#integrity-of-the-requests-that-the-filter-sends), [REQ_RMW_15](#integrity-of-the-requests-that-the-filter-sends) |
| [Usage of User Bits][usage-of-user-bits]: "This is the calculated integrity of the instruction type, transaction address, transaction op code and mask." | [REQ_RMW_14](#integrity-of-the-requests-that-the-filter-sends) |
| [RMW Filter][rmw-filter]: "written back with `PutFullData` and freshly computed command and data integrity" | [REQ_RMW_15](#integrity-of-the-requests-that-the-filter-sends), [REQ_RMW_16](#integrity-of-the-requests-that-the-filter-sends) |
| [Usage of User Bits][usage-of-user-bits]: "This is calculated integrity of the write data." | [REQ_RMW_16](#integrity-of-the-requests-that-the-filter-sends) |
| [RMW Filter][rmw-filter]: "it takes a new request only while no operation is unanswered, or in the cycle a read is answered" | [REQ_RMW_17](#request-acceptance) |
| [RMW Filter][rmw-filter]: "it takes a new request only while no operation is unanswered" | [REQ_RMW_18](#request-acceptance) |
| [Timing][]: "a request propagates combinationally from `cored_tl_d` through the tag filter, the `cheriot_socket_m1` in front of the RMW filter, the RMW filter" | [REQ_RMW_18](#request-acceptance) |
| [RMW Filter][rmw-filter]: "This keeps back-to-back reads at one per cycle" | [REQ_RMW_19](#request-acceptance) |
| [Error Handling][error-handling]: "Device error on the tag path", "`d_error` towards the core" | [REQ_RMW_20](#answer-fields-and-completion) |
| [RMW Filter][rmw-filter]: "The filter holds the state of a single operation", "The write response is forwarded to the core", "the read response is converted into an `AccessAck` towards the core" | [REQ_RMW_21](#answer-fields-and-completion) |
| [RMW Filter][rmw-filter]: "so every answer returns to the tag filter that sent the request" | [REQ_RMW_22](#answer-fields-and-completion) |
| [TL-UL source ID rules][tl-ul-source-id-rules]: "All bus devices must simply return the associated `a_source` on the response `d_source` bus." | [REQ_RMW_22](#answer-fields-and-completion) |

**RTL**

| File and line | Requirements |
| ------------- | ------------ |
| RTL: [cheriot_rmw_filter.sv][cheriot-rmw-filter-sv], `tag_h_o = tl_d_i.d_data[bit_sel_q] && !tl_d_i.d_error;`, which masks the tag bit with the error of the answer. No document states the tag of a read answer that carries `d_error`. | [REQ_RMW_06](#read-answers) |

### Meta SRAM access sources

**Documents**

| Section | Requirements |
| ------- | ------------ |
| [Access Checkers][access-checkers]: "An access is forwarded only if all of the following hold" | [REQ_META_01](#legal-requests) |
| [Arbitration][]: "A `tlul_socket_m1` arbitrates the four checked streams onto `meta_sram_tl`." | [REQ_META_01](#legal-requests) |
| [Access Checkers][access-checkers]: "The address is inside the allowable region for the requester." | [REQ_META_02](#legal-requests) |
| [Meta SRAM Address Map][meta-sram-address-map]: "Reachable from" | [REQ_META_02](#legal-requests) |
| [register description][register-description]: "Every meta SRAM access is checked against the region and the operations permitted for its originating port.", "The capability tag store is not memory mapped." | [REQ_META_02](#legal-requests) |
| [Access Checkers][access-checkers]: "The address is word-aligned and the access is a full 32-bit word." | [REQ_META_03](#legal-requests) |
| [Access Checkers][access-checkers]: "The opcode is `Get` or `PutFullData`." | [REQ_META_04](#legal-requests) |
| [Error Handling][error-handling]: "`PutPartialData` to the meta SRAM", "TL-UL error response" | [REQ_META_04](#legal-requests) |
| [Access Checkers][access-checkers]: "Everything else is steered to a `tlul_err_resp` instance and answered with a TL-UL error." | [REQ_META_05](#refused-requests) |
| [Error Handling][error-handling]: "Any meta SRAM access while in ePMP mode", "Access outside the region owned by the requesting port" | [REQ_META_05](#refused-requests) |
| [Access Checkers][access-checkers]: "answered with a TL-UL error" | [REQ_META_06](#refused-requests) |
| [Usage of User Bits][usage-of-user-bits]: "This is the calculated integrity of the response op code, response size and response error." | [REQ_META_07](#refused-requests), [REQ_META_18](#answers-from-the-meta-sram) |
| [Access Checkers][access-checkers]: the access checker answers refusals with a TL-UL error. | [REQ_META_07](#refused-requests), [REQ_META_08](#refused-requests) |
| [Usage of User Bits][usage-of-user-bits]: "This is the calculated integrity of the response read data." | [REQ_META_08](#refused-requests), [REQ_META_18](#answers-from-the-meta-sram) |
| [Arbitration][]: "Arbitration sits behind the checkers, on transactions that are already integrity-protected end to end." | [REQ_META_09](#requests-forwarded-to-the-meta-sram) |
| [Access Checkers][access-checkers]: "An access is forwarded only if all of the following hold", "the access is a full 32-bit word" | [REQ_META_09](#requests-forwarded-to-the-meta-sram) |
| [Usage of Opcode, Size and Mask][usage-of-opcode-size-and-mask]: "`a_size` should be `'h2` to indicate 32b write" | [REQ_META_09](#requests-forwarded-to-the-meta-sram) |
| [`tlul_socket_m1`][tlul-socket-m1]: "As the request is forwarded, the request ID (`a_source`) is modified as described in the ID Growth section." | [REQ_META_10](#requests-forwarded-to-the-meta-sram) |
| [`tlul_socket_m1`][tlul-socket-m1]: "The ID returned with a response (`d_source`) can thus be directly used to steer the response to the appropriate host." | [REQ_META_16](#answers-from-the-meta-sram), [REQ_META_26](#meta-sram-arbitration-and-timing) |
| [Source ID growth][source-id-growth]: "shifts left the incoming `a_source` and post-pends its necessary sub-source bits", "with `'0'` bits shifted into the top, and returned to the originator's `d_source`", "ensure no significant bits of `a_source` are lost in `M:1` sockets" | [REQ_META_17](#answers-from-the-meta-sram) |
| [TL-UL source ID rules][tl-ul-source-id-rules]: "All bus devices must simply return the associated `a_source` on the response `d_source` bus." | [REQ_META_17](#answers-from-the-meta-sram), [REQ_META_26](#meta-sram-arbitration-and-timing) |
| [Arbitration][]: "on transactions that are already integrity-protected end to end" | [REQ_META_18](#answers-from-the-meta-sram) |
| [Sink ID Usage][sink-id-usage]: "the TileLink-UL protocol allows configurable bits to be passed back to the host to indicate who responded" | [REQ_META_18](#answers-from-the-meta-sram) |
| [Timing][]: "and the response propagates back the same way" | [REQ_META_18](#answers-from-the-meta-sram), [REQ_META_20](#answers-from-the-meta-sram) |
| [`tlul_socket_m1`][tlul-socket-m1]: "Requests coming from each host ports are arbitrated in the socket based on round-robin scheme." | [REQ_META_25](#meta-sram-arbitration-and-timing) |
| [`tlul_socket_1n`][tlul-socket-1n] documents the hold while a request to another destination remains outstanding. | [REQ_META_25](#meta-sram-arbitration-and-timing), [REQ_META_27](#meta-sram-arbitration-and-timing) |
| [Access Checkers][access-checkers]: "An access is forwarded only if all of the following hold", "Everything else is steered to a `tlul_err_resp` instance and answered with a TL-UL error." | [REQ_META_26](#meta-sram-arbitration-and-timing) |
| [Timing][]: "All internal sockets and the socket towards the meta SRAM are instantiated with zero-depth FIFOs" | [REQ_META_27](#meta-sram-arbitration-and-timing) |
| [Timing][]: "All internal sockets and the socket towards the meta SRAM are instantiated with zero-depth FIFOs", "and the response propagates back the same way" | [REQ_META_28](#meta-sram-arbitration-and-timing) |

**RTL**

| File and line | Requirements |
| ------------- | ------------ |
| RTL: [tlul_socket_1n.sv][tlul-socket-1n-sv], `assign tl_u_o[i].a_param   = tl_t_o.a_param;`, and [tlul_socket_m1.sv][tlul-socket-m1-sv], `a_param:   arb_data.a_param,`. The access checker and the meta arbiter copy `a_param` from the request that they forward. [TL-UL Protocol Checker][tl-ul-protocol-checker] specifies zero for conforming traffic. | [REQ_META_10](#requests-forwarded-to-the-meta-sram) |
| RTL: [tlul_socket_1n.sv][tlul-socket-1n-sv], `assign tl_t_i.d_param  = tl_t_p.d_param ;`, and [tlul_socket_m1.sv][tlul-socket-m1-sv], `d_param:  drsp_fifo_o.d_param,`. The access checker and the meta arbiter copy `d_param` from the answer that they return. [TL-UL Protocol Checker][tl-ul-protocol-checker-2] specifies zero for conforming traffic. | [REQ_META_20](#answers-from-the-meta-sram) |
| RTL: [prim_arbiter_ppc.sv][selected-arbiter], `mask <= mask_next;` and `mask <= ppc_out;`, in the arbiter that the meta arbiter instantiates. After each accepted request, the arbiter gives priority to the ports above the accepted port, and while `meta_sram_tl` accepts no request, the arbiter keeps its current choice, so the order holds for any acceptance pattern of `meta_sram_tl`. | [REQ_META_25](#meta-sram-arbitration-and-timing) |
| RTL: [cheriot_access_check.sv][cheriot-access-check-sv], `.dev_select_i( !allow_forward )`, and [tlul_socket_1n.sv][tlul-socket-1n-sv], `assign dev_select = dev_select_t == NWD'(i) & ~hold_all_requests;`. The access checker routes each request through a socket that holds a request for one destination while a request to the other destination is unanswered. | [REQ_META_25](#meta-sram-arbitration-and-timing), [REQ_META_27](#meta-sram-arbitration-and-timing) |

### Sweep configuration register sources

**Register fields**

| Field | Requirements |
| ----- | ------------ |
| [`TBRE_BASE_ADDR_SHADOWED`][tbre-base-addr-shadowed] and [`TBRE_NUM_CAPS_SHADOWED`][tbre-num-caps-shadowed] list a reset default of 0. | [REQ_SWP_16](#sweep-register-layout) |
| [`RECOV_ERR_CODE`][recov-err-code]: "The second write of a shadow register update did not match the first" | [REQ_SWP_03](#updating-a-shadowed-register) |
| [`RECOV_ERR_CODE`][recov-err-code]: "Stays set until software writes 1 to it" | [REQ_SWP_04](#updating-a-shadowed-register) |
| [`FATAL_ERR_CODE`][fatal-err-code]: "The two stored copies of a shadow register differed" ... "Stays set until reset" | [REQ_SWP_06](#storage-errors) |
| [`TBRE_BASE_ADDR_SHADOWED`][tbre-base-addr-shadowed]: "Offset: `0x1c`" and "Reset default: `0x0`" | [REQ_SWP_08](#reading-back) |
| [`TBRE_NUM_CAPS_SHADOWED`][tbre-num-caps-shadowed]: "Offset: `0x20`" and "Reset default: `0x0`" | [REQ_SWP_10a](#reading-back) |
| [`TBRE_NUM_CAPS_SHADOWED`][tbre-num-caps-shadowed]: "Reset mask: `0x7fffffff`" | [REQ_SWP_10b](#reading-back) |
| [`TBRE_REGWEN`][tbre-regwen]: "Low while the revocation engine is active, locking" | [REQ_SWP_11a](#locking) |
| [`TBRE_NUM_CAPS_SHADOWED`][tbre-num-caps-shadowed]: "Register enable" | [REQ_SWP_11a](#locking) |
| [`TBRE_REGWEN`][tbre-regwen]: "locking `TBRE_BASE_ADDR_SHADOWED`, `TBRE_NUM_CAPS_SHADOWED` and `TBRE_START`" | [REQ_SWP_12](#locking) |
| [`TBRE_STATUS.start_err`][tbre-status-start-err]: "A start was ignored because the subsystem was not in CHERIoT mode" ... "was zero or" ... "was outside the tagged regions" | [REQ_SWP_12](#locking) |

**Documents**

| Section | Requirements |
| ------- | ------------ |
| [Revocation Engine][revocation-engine]: "only a second write that matches the first updates the register" and "A mismatching second write leaves the register unchanged" | [REQ_SWP_01a](#updating-a-shadowed-register) |
| [Shadow Registers][shadow-register]: "If the data of the second write matches the value in the shadow register, the committed register is updated." | [REQ_SWP_01a](#updating-a-shadowed-register) |
| [Revocation Engine][revocation-engine]: "software writes each value twice" | [REQ_SWP_01a](#updating-a-shadowed-register) |
| [Revoking Capabilities][revoking-capabilities]: "write each value twice in a row, and read it back to check it was taken" | [REQ_SWP_01a](#updating-a-shadowed-register) |
| [Shadow Registers][shadow-register]: "software can put the shadow register back into the first phase by performing a read operation" | [REQ_SWP_02](#updating-a-shadowed-register) |
| [Revocation Engine][revocation-engine]: "sets `RECOV_ERR_CODE.shadow_update_err` and raises `recov_ctrl_update_err`" | [REQ_SWP_03](#updating-a-shadowed-register) |
| [Register description][register-description]: `resval: "0"` for `RECOV_ERR_CODE.shadow_update_err`. | [REQ_SWP_04](#updating-a-shadowed-register) |
| [Revoking Capabilities][revoking-capabilities]: "which software clears by writing 1 to it" | [REQ_SWP_04](#updating-a-shadowed-register) |
| [Revoking Capabilities][revoking-capabilities]: "After a storage error" ... "the register takes no update until reset." | [REQ_SWP_01c](#storage-errors) |
| [Revoking Capabilities][revoking-capabilities]: "takes no update until reset" | [REQ_SWP_01d](#storage-errors) |
| [Revocation Engine][revocation-engine]: "a difference between the two stored copies of a register sets `FATAL_ERR_CODE.shadow_storage_err`" | [REQ_SWP_05](#storage-errors) |
| [Shadow Registers][shadow-register]: "If the value of the shadow register and the committed register are **ever** mismatched in the first phase, a storage error is signaled" | [REQ_SWP_05](#storage-errors) |
| [Error Handling][error-handling]: "A shadow register storage error does not stop the revocation engine" | [REQ_SWP_07](#storage-errors) |
| [Shadow Registers][shadow-register] defines the update error signal. | [REQ_SWP_14](#storage-errors) |
| [Shadow Registers][shadow-register] defines the storage error signal and the complement encoding of the shadow copy. | [REQ_SWP_15](#storage-errors) |
| [Register description][register-description]: "Bits 31:3 of the address" | [REQ_SWP_08](#reading-back) |
| [Register description][register-description]: "The sweep starts at a capability boundary; bits 2:0 read as zero" | [REQ_SWP_09](#reading-back) |
| [Register description][register-description]: "A sweep reaching past the top of its tagged region ends at its top; the register keeps the value written." | [REQ_SWP_10a](#reading-back) |
| [Register tool][register-tool]: reggen treats unassigned bits as reserved. The shared [register generator template][register-generator-template] leaves reserved read bits at zero. | [REQ_SWP_10b](#reading-back) |
| [Revoking Capabilities][revoking-capabilities]: "writes to the sweep registers are ignored" | [REQ_SWP_11a](#locking) |
| [Register description][register-description]: `regwen: "TBRE_REGWEN"` | [REQ_SWP_11a](#locking) |
| [Revocation Engine][revocation-engine]: "The engine works from a copy of the start address and of this capability count made when the start is taken, not from the registers." | [REQ_SWP_13](#the-engines-copy-of-the-configuration) |
| [Revocation Engine][revocation-engine]: "the engine sweeps `min(TBRE_NUM_CAPS_SHADOWED, (top - TBRE_BASE_ADDR_SHADOWED) / 8)` capabilities, with `top` the" ... "made when the start is taken" | [REQ_SWP_13](#the-engines-copy-of-the-configuration) |

### Revocation engine sources

**Register fields**

| Field | Requirements |
| ----- | ------------ |
| [`TBRE_STATUS.start_err`][tbre-status-start-err]: "Stays set until software writes 1 to it" | [REQ_TBRE_04](#taking-a-start) |
| [`TBRE_REGWEN`][tbre-regwen]: "follows the same state one cycle later" | [REQ_TBRE_06](#status-and-completion-of-a-sweep) |
| [`TBRE_EPOCH`][tbre-epoch]: "The revocation engine is active; the inverse of" | [REQ_TBRE_07](#status-and-completion-of-a-sweep) |
| [`TBRE_EPOCH`][tbre-epoch]: "It is odd from the cycle a start is taken" | [REQ_TBRE_08b](#status-and-completion-of-a-sweep) |
| [`TBRE_EPOCH`][tbre-epoch]: "Sweeps that ended without an error, modulo 2^31" | [REQ_TBRE_09](#status-and-completion-of-a-sweep) |
| [`INTR_TEST`][intr-test]: "Write 1 to force" | [REQ_TBRE_10](#the-interrupt) |
| [`TBRE_STATUS.sweep_err`][tbre-status-sweep-err]: "A response to the revocation engine was an error, failed its integrity check or was malformed" | [REQ_TBRE_38b](#sweep-errors-and-status) |
| [`TBRE_STATUS.sweep_err`][tbre-status-sweep-err]: "or the RMW filter reported a fault, during a sweep" | [REQ_TBRE_38d](#sweep-errors-and-status) |
| [`TBRE_STATUS.sweep_err`][tbre-status-sweep-err]: "A response to the revocation engine was an error, failed its integrity check or was malformed, or the RMW filter reported a fault, during a sweep" | [REQ_TBRE_38e](#sweep-errors-and-status) |
| [`TBRE_STATUS.sweep_err`][tbre-status-sweep-err]: "Stays set until software writes 1 to it" | [REQ_TBRE_40](#sweep-errors-and-status) |
| [`TBRE_STATUS.sweep_err`][tbre-status-sweep-err]: "Except for an error response to a read of the swept memory" | [REQ_TBRE_39a](#fatal-sweep-faults) |

**Documents**

| Section | Requirements |
| ------- | ------------ |
| [Revocation Engine][revocation-engine]: "A write of 1 to `TBRE_START` starts a sweep over `TBRE_NUM_CAPS_SHADOWED` capabilities from `TBRE_BASE_ADDR_SHADOWED`" and "Any other start is ignored" | [REQ_TBRE_01](#taking-a-start) |
| [Revocation Engine][revocation-engine]: "leaves `TBRE_STATUS.busy` and `TBRE_REGWEN` unchanged" | [REQ_TBRE_02a](#taking-a-start) |
| [Revocation Engine][revocation-engine]: "Any other start is ignored and leaves `TBRE_STATUS.busy`" | [REQ_TBRE_02b](#taking-a-start) |
| [Tracking Completed Sweeps][programmer-s-guide]: "`TBRE_STATUS.busy` follows the other two one cycle later" | [REQ_TBRE_02b](#taking-a-start) |
| [Revocation Engine][revocation-engine]: "Ignored starts and starts written while the engine is active leave the epoch unchanged." | [REQ_TBRE_02c](#taking-a-start) |
| [Tracking Completed Sweeps][programmer-s-guide]: "a start written while a sweep runs, or ignored, leaves the epoch unchanged" | [REQ_TBRE_02c](#taking-a-start) |
| [Revocation Engine][revocation-engine]: "Any other start is ignored and leaves" ... "and sets `TBRE_STATUS.start_err`" | [REQ_TBRE_03](#taking-a-start) |
| [Errors][]: "`TBRE_STATUS.start_err` only reports ignored starts." | [REQ_TBRE_03](#taking-a-start) |
| [Revocation Engine][revocation-engine]: "until every capability of the sweep is resolved, `TBRE_REGWEN` is low" | [REQ_TBRE_05](#status-and-completion-of-a-sweep) |
| [Revocation Engine][revocation-engine]: "`TBRE_STATUS.busy` follows one cycle later" | [REQ_TBRE_06](#status-and-completion-of-a-sweep) |
| [Revocation Engine][revocation-engine]: "bit 0 is set while the engine is active, in the same cycle as `TBRE_REGWEN` is low" | [REQ_TBRE_07](#status-and-completion-of-a-sweep) |
| [Revocation Engine][revocation-engine]: "so a read issued right after a start already sees the sweep in both" | [REQ_TBRE_08a](#status-and-completion-of-a-sweep) |
| [Tracking Completed Sweeps][programmer-s-guide]: "`TBRE_EPOCH`, `TBRE_REGWEN` and `TBRE_STATUS.busy` are all safe to read right after the start, as the first read the register interface accepts already shows the sweep" | [REQ_TBRE_08b](#status-and-completion-of-a-sweep) |
| [Tracking Completed Sweeps][programmer-s-guide]: "as the first read the register interface accepts already shows the sweep" | [REQ_TBRE_08c](#status-and-completion-of-a-sweep) |
| [Revocation Engine][revocation-engine]: "The register interface takes a request at most every other cycle" | [REQ_TBRE_08c](#status-and-completion-of-a-sweep) |
| [Revocation Engine][revocation-engine]: "bits 31:1 count the sweeps that ended without an error, incremented in the cycle bit 0 clears" and "A sweep during which any error sets `TBRE_STATUS.sweep_err` is not counted" | [REQ_TBRE_09](#status-and-completion-of-a-sweep) |
| [Interrupts][]: "Raised when the revocation engine has resolved every capability of a sweep." | [REQ_TBRE_19](#status-and-completion-of-a-sweep) |
| [Revoking Capabilities][revoking-capabilities]: "Both happen once every capability of the sweep has been resolved." | [REQ_TBRE_19](#status-and-completion-of-a-sweep) |
| [Revocation Engine][revocation-engine]: "When the engine stops being active, the `tbre_done` interrupt is raised." | [REQ_TBRE_10](#the-interrupt) |
| [Tracking Completed Sweeps][programmer-s-guide]: "since a sweep ending in the cycle" | [REQ_TBRE_10](#the-interrupt) |
| [Tracking Completed Sweeps][programmer-s-guide]: "The `tbre_done` interrupt is a level interrupt: `INTR_STATE` stays set until software writes 1 to it." | [REQ_TBRE_11](#the-interrupt) |
| [Tracking Completed Sweeps][programmer-s-guide]: "a sweep ending in the cycle `INTR_STATE` is cleared does not set it again" | [REQ_TBRE_12](#the-interrupt) |
| [Interrupt Handling][interrupt-handling]: "enables/masks the output of INTR_STATE to create the wired interrupt signal" and "Event-Type Interrupt Latching and Clearing (output flop enabled)" | [REQ_TBRE_13](#the-interrupt) |
| [Revocation Engine][revocation-engine]: "The engine reads both words of every capability" and "A sweep therefore never leaves the tagged region it starts in." | [REQ_TBRE_14](#the-sweep-reads) |
| [Revoking Capabilities][revoking-capabilities]: "It never modifies memory data" | [REQ_TBRE_14](#the-sweep-reads) |
| [Block Diagram][block-diagram]: "Read-only port of the revocation engine" | [REQ_TBRE_14](#the-sweep-reads) |
| [Revocation Engine][revocation-engine]: "Up to two words are in flight" | [REQ_TBRE_15](#the-sweep-reads) |
| [Tag Filter][tag-filter-2]: "the revocation engine's number of words in flight for its tag filter" | [REQ_TBRE_15](#the-sweep-reads) |
| [Revocation Engine][revocation-engine]: "each read with a source ID of its own" | [REQ_TBRE_16](#the-sweep-reads) |
| [Revocation Engine][revocation-engine]: "The engine reads both words of every capability with the capability-load hint" | [REQ_TBRE_17](#the-sweep-reads) |
| [Description][]: "Requests that the subsystem generates or rewrites get command and data integrity" | [REQ_TBRE_18a](#the-sweep-reads), [REQ_TBRE_22b](#the-revocation-decision) |
| [Usage of User Bits][usage-of-user-bits] defines the command fields covered by the code. | [REQ_TBRE_18a](#the-sweep-reads), [REQ_TBRE_22a](#the-revocation-decision) |
| [Description][]: "get command and data integrity" | [REQ_TBRE_18b](#the-sweep-reads) |
| [Usage of User Bits][usage-of-user-bits] defines the data integrity field. The subsystem applies it to every request it generates. | [REQ_TBRE_18b](#the-sweep-reads), [REQ_TBRE_22b](#the-revocation-decision) |
| [Revocation Engine][revocation-engine]: "The TRVK filter applies the load barrier" | [REQ_TBRE_20](#the-revocation-decision) |
| [Meta SRAM Address Map][meta-sram-address-map]: "bit `b` of word `w` covers the eight heap bytes starting at" | [REQ_TBRE_20](#the-revocation-decision) |
| [Revocation Engine][revocation-engine] uses the TRVK load barrier. | [REQ_TBRE_21](#the-revocation-decision) |
| The [meta SRAM address map][meta-sram-address-map] defines the bitmap for main SRAM. | [REQ_TBRE_21](#the-revocation-decision) |
| [Revoking Capabilities][revoking-capabilities]: "capabilities whose base lies outside the main SRAM region are never revoked" | [REQ_TBRE_21](#the-revocation-decision) |
| [Ibex CHERIoT extension][ibex-cheriot-extension]: "Capabilities with a base address outside this range bypass the revocation lookup entirely." | [REQ_TBRE_21](#the-revocation-decision) |
| [Description][]: "end-to-end bus integrity is intended to hold" | [REQ_TBRE_22a](#the-revocation-decision) |
| [Revocation Engine][revocation-engine]: "For every revoked capability the engine clears the tag through its tag filter" | [REQ_TBRE_23](#the-revocation-decision) |
| [Revoking Capabilities][revoking-capabilities]: "clears the tag of each tagged, non-sealing capability whose base has its revocation bit set" | [REQ_TBRE_23](#the-revocation-decision) |
| [Revocation Engine][revocation-engine]: "the engine clears the tag through its tag filter" | [REQ_TBRE_24](#the-clears) |
| [RMW Filter][rmw-filter]: "so every tag update of the subsystem goes through one read-modify-write" | [REQ_TBRE_24](#the-clears) |
| [Metadata Encoding][metadata-encoding]: "one 8-byte capability" | [REQ_TBRE_25](#the-clears) |
| [Meta SRAM Address Map][meta-sram-address-map]: "Main SRAM capability tags" | [REQ_TBRE_25](#the-clears) |
| [RMW Filter][rmw-filter]: "carrying the tag and bit select sideband, onto the single RMW filter" | [REQ_TBRE_26](#the-clears) |
| [RMW Filter][rmw-filter]: "The RMW filter serves two tag filters, the core's and the revocation engine's" | [REQ_TBRE_27](#the-clears) |
| [Revocation Engine][revocation-engine]: "through a TRVK filter of its own and a tag filter of its own" | [REQ_TBRE_28a](#the-tag-filter-of-the-engine), [REQ_TBRE_28b](#the-tag-filter-of-the-engine), [REQ_TBRE_28c](#the-tag-filter-of-the-engine), [REQ_TBRE_28d](#the-tag-filter-of-the-engine) |
| [Tag Filter][tag-filter-2]: "the access is a 64-bit-aligned read that the core hints as a capability load" | [REQ_TBRE_28a](#the-tag-filter-of-the-engine) |
| [Tag Filter][tag-filter-2]: "After receiving the responses, the streams are joined together and the data response is returned to the core." | [REQ_TBRE_28b](#the-tag-filter-of-the-engine) |
| [Tag Filter][tag-filter-2]: "The FIFO depth sets the number of outstanding transactions the filter supports." | [REQ_TBRE_28c](#the-tag-filter-of-the-engine) |
| [Tag Filter][tag-filter-2]: "a write answered between the two words of a capability is returned untagged and leaves the captured value alone." | [REQ_TBRE_28d](#the-tag-filter-of-the-engine) |
| [Revocation Engine][revocation-engine]: "which never forwards a write to `tbre_tl_h`: the engine does not modify memory data" | [REQ_TBRE_29](#the-tag-filter-of-the-engine) |
| [Revocation Engine][revocation-engine] specifies that clears never send a write to `tbre_tl_h`. | [REQ_TBRE_31](#the-tag-filter-of-the-engine) |
| [TL-UL Protocol Checker][tl-ul-protocol-checker-2] pairs each accepted write with its `AccessAck`. | [REQ_TBRE_31](#the-tag-filter-of-the-engine) |
| [Revocation Engine][revocation-engine]: "The watch starts when the engine presents the read of the capability's lower word, and a capability written from then on until its clear is presented is not cleared." | [REQ_TBRE_33](#the-core-write-watch) |
| [Register description][register-description]: "A capability the core writes while the revocation engine resolves it keeps the tag the core wrote." | [REQ_TBRE_33](#the-core-write-watch) |
| [Revocation Engine][revocation-engine]: "a core write to the same capability marks the clear stale, and the RMW filter then only reads the tag word instead of clearing the tag" | [REQ_TBRE_34](#the-core-write-watch) |
| [Revocation Engine][revocation-engine]: "Once the clear is at the RMW filter, the socket in front of the RMW filter holds it there" | [REQ_TBRE_35a](#the-core-write-watch) |
| [Revocation Engine][revocation-engine]: "so no core write reaches the RMW filter before it" | [REQ_TBRE_35b](#the-core-write-watch) |
| [Error Handling][error-handling]: "Error response to a read of the revocation engine \| Word not cleared" | [REQ_TBRE_36](#sweep-errors-and-status) |
| [Errors][]: "leaves that word's tag alone" | [REQ_TBRE_36](#sweep-errors-and-status) |
| [Error Handling][error-handling]: "Error response to a read of the revocation engine \| Word not cleared, `TBRE_STATUS.sweep_err`" | [REQ_TBRE_38a](#sweep-errors-and-status) |
| [Error Handling][error-handling]: "Any other error, or an integrity fault, on a response to the revocation engine" | [REQ_TBRE_38b](#sweep-errors-and-status) |
| [Error Handling][error-handling]: "Error, integrity fault or malformed response on a revocation engine bitmap lookup" | [REQ_TBRE_38c](#sweep-errors-and-status) |
| [Error Handling][error-handling]: "RMW filter fault while the revocation engine is active" | [REQ_TBRE_38d](#sweep-errors-and-status) |
| [Error Handling][error-handling]: "only fails the sweep; none of them raises an alert" | [REQ_TBRE_39a](#fatal-sweep-faults) |
| [Error Handling][error-handling]: "on a response to the revocation engine \| `TBRE_STATUS.sweep_err` and `fatal_fault` alert" | [REQ_TBRE_39b](#fatal-sweep-faults) |
| [Error Handling][error-handling]: "Error, integrity fault or malformed response on a revocation engine bitmap lookup \| Capability counted as revoked, `TBRE_STATUS.sweep_err` and `fatal_fault` alert" | [REQ_TBRE_39c](#fatal-sweep-faults) |
| [Errors][]: "or a fault of the RMW filter during a sweep, raises the `fatal_fault` alert" | [REQ_TBRE_39d](#fatal-sweep-faults) |

**RTL**

| File and line | Requirements |
| ------------- | ------------ |
| RTL: [cheriot_tbre_mover.sv][mover-rtl], `assign busy_o = (state_q == Running) \|\| (inflight_q != '0);`. This line keeps the engine active while it counts a word as in flight, and the term resolved follows that count. No document states when a capability counts as resolved. | [REQ_TBRE_05](#status-and-completion-of-a-sweep) |
| RTL: [cheriot_tbre_mover.sv][mover-rtl], `tl_r_o.a_user.cmd_intg  = tlul_pkg::get_cmd_intg(tl_r_o);`, which encodes the command integrity of each sweep read. | [REQ_TBRE_18a](#the-sweep-reads) |
| RTL: [cheriot_tbre_mover.sv][mover-rtl], `tl_r_o.a_user.data_intg = tlul_pkg::get_data_intg(tl_r_o.a_data);`, which encodes the data integrity of each sweep read. | [REQ_TBRE_18b](#the-sweep-reads) |
| RTL: [cheriot_trvk_core.sv][cheriot-trvk-core-sv], `assign revbm_out_of_range = revbm_bit_addr >= RevBitmapSizeBytes * 32'd8;`, which marks a base outside the revocation bitmap, and `revbm_req_required` makes no lookup for such a base. The bitmap of the engine has `MemSizeRevbm` bytes, one bit for each 8 bytes of the main SRAM, and the offset of a base below `MainSramBaseAddr` wraps to a value above that range. | [REQ_TBRE_21](#the-revocation-decision) |
| RTL: [cheriot_trvk_tlul.sv][trvk-filter-rtl], `revbm_tl_o.a_user.cmd_intg  = tlul_pkg::get_cmd_intg(revbm_tl_o);`, which encodes the command integrity of each lookup. | [REQ_TBRE_22a](#the-revocation-decision) |
| RTL: [cheriot_trvk_tlul.sv][trvk-filter-rtl], `revbm_tl_o.a_user.data_intg = tlul_pkg::get_data_intg(revbm_tl_o.a_data);`, which sets the data integrity of each lookup. | [REQ_TBRE_22b](#the-revocation-decision) |
| RTL: [cheriot_tag_filter.sv][tag-filter], "Writes only update the capability tag and are never forwarded to the host port". The engine builds its tag filter with `TagOnlyWrites` set, so the meta request of a write is its only request. No document states how many meta requests a clear makes. | [REQ_TBRE_30](#the-tag-filter-of-the-engine) |
| RTL: [cheriot_tag_filter.sv][tag-filter], `assign require_lookup = prim_mubi_pkg::mubi4_test_true_strict(cheriot_ena_i) ?`, which makes a meta request for a write only in CHERIoT mode and only to a tagged region. Each clear addresses a swept capability, and the swept capabilities lie in one tagged region, so the mode is the only condition that a clear can miss. | [REQ_TBRE_30](#the-tag-filter-of-the-engine) |
| RTL: [cheriot_tag_filter.sv][tag-filter], `assign host_fork = !(TagOnlyWrites && tl_d_is_write);`, which keeps a write off the host port, so the filter answers the write itself. | [REQ_TBRE_31](#the-tag-filter-of-the-engine) |
| RTL: [cheriot_tag_filter.sv][tag-filter], `local_rsp.d_error  = require_join ? meta_buf_err : 1'b1;`. When a clear has a meta response to join, the answer returns the error from that response. | [REQ_TBRE_32](#the-tag-filter-of-the-engine) |
| RTL: [cheriot_mem_sys_core.sv][cheriot-mem-sys-core-sv], `assign tbre_clear_stale_set = tbre_clear_valid && !tbre_clear_at_rmw && !tbre_clear_rmw_q &&`, which lets a core write mark a clear stale only before the clear is at the RMW filter, so the opcode of a held clear stays as it was first presented. | [REQ_TBRE_35b](#the-core-write-watch) |

### Register block and bus sources

**Register fields**

| Field | Requirements |
| ----- | ------------ |
| [`INTR_STATE`][intr-state]: "Reset default: `0x0`" | [REQ_REG_16](#registers-that-hardware-writes) |
| [`RECOV_ERR_CODE`][recov-err-code], [`FATAL_ERR_CODE`][fatal-err-code], [`TBRE_REGWEN`][tbre-regwen], [`TBRE_STATUS`][tbre-status] and [`TBRE_EPOCH`][tbre-epoch]: each register's Reset default line | [REQ_REG_16](#registers-that-hardware-writes) |
| [Registers][]: the Fields table of each register, which marks the bits without a field as reserved | [REQ_REG_17](#registers-that-hardware-writes) |
| [`FATAL_ERR_CODE`][fatal-err-code], [`TBRE_REGWEN`][tbre-regwen], [`TBRE_STATUS`][tbre-status] and [`TBRE_EPOCH`][tbre-epoch]: the Type `ro` of these fields | [REQ_REG_18](#registers-that-hardware-writes) |
| [`TBRE_STATUS`][tbre-status]: the Type `rw1c` of `start_err` | [REQ_REG_19](#registers-that-hardware-writes) |
| [`TBRE_STATUS`][tbre-status]: the Type `rw1c` of `sweep_err` | [REQ_REG_19](#registers-that-hardware-writes) |
| [`INTR_ENABLE`][intr-enable]: bit 0, reset value 0, software access type `rw`. | [REQ_REG_23](#registers-that-hardware-writes) |
| [`FATAL_ERR_CODE`][fatal-err-code]: "A request to the register interface failed its integrity check." | [REQ_REG_21](#the-integrity-error-code) |
| [`FATAL_ERR_CODE`][fatal-err-code]: "Stays set until reset." | [REQ_REG_22](#the-integrity-error-code) |

**Documents**

| Section | Requirements |
| ------- | ------------ |
| [TL-UL Protocol Checker][tl-ul-protocol-checker-3]: "For each response, there must have been a corresponding request with the same source ID value." | [REQ_REG_01](#answers-on-the-register-interface) |
| [TL-UL Protocol Checker][tl-ul-protocol-checker-3]: "Make sure that there are no outstanding requests at the end of the simulation." | [REQ_REG_01](#answers-on-the-register-interface) |
| [Source ID requirements for device elements][tl-ul-source-id-rules]: "All bus devices must simply return the associated `a_source` on the response `d_source` bus." | [REQ_REG_02](#answers-on-the-register-interface) |
| [TL-UL Protocol Checker][tl-ul-protocol-checker-3]: "The response must have the same size as the original request." | [REQ_REG_02](#answers-on-the-register-interface) |
| [TL-UL Protocol Checker][tl-ul-protocol-checker-3]: "If the original request was Get, then the corresponding response must be AccessAckData" ... "Otherwise, the response must be AccessAck" | [REQ_REG_03](#answers-on-the-register-interface) |
| [Revocation Engine][revocation-engine]: "The register interface takes a request at most every other cycle" | [REQ_REG_05](#answers-on-the-register-interface) |
| [Usage of User Bits][usage-of-user-bits]: "This is the calculated integrity of the response op code, response size and response error." | [REQ_REG_06](#integrity-of-the-answers) |
| [Usage of User Bits][usage-of-user-bits]: "This is the calculated integrity of the response read data." | [REQ_REG_07](#integrity-of-the-answers) |
| The shared [register generator template][register-generator-template] enables data integrity generation for this generated register interface, including write acknowledgments. | [REQ_REG_07](#integrity-of-the-answers) |
| [Usage of Opcode, Size and Mask][usage-of-opcode-size-and-mask]: "Bus devices should return an error." | [REQ_REG_08a](#illegal-register-accesses) |
| [Error responses][error-responses]: "TL-UL `a_opcode` illegal value" | [REQ_REG_08a](#illegal-register-accesses) |
| [Usage of User Bits][usage-of-user-bits]: "This indicates whether the transaction originates from a code fetch or data fetch." | [REQ_REG_08b](#illegal-register-accesses) |
| [Common TL-UL access testplan][common-tl-ul-access-testplan]: an instruction-marked write is an error case. The CSR endpoint's instruction read and invalid encoding cases come from the adapter configuration and error checks. | [REQ_REG_08b](#illegal-register-accesses) |
| [Explicit Error Cases][explicit-error-cases]: "`a_size` must not be greater than `2`" | [REQ_REG_09a](#illegal-register-accesses) |
| [Explicit Error Cases][explicit-error-cases]: "Wrong combination of `a_addr[1:0]`, `a_size`, `a_mask`" | [REQ_REG_09b](#illegal-register-accesses) |
| [TL-UL Protocol Checker][tl-ul-protocol-checker-3]: "a_address must be aligned to a_size: a_address & ((1 << a_size) - 1) == 0." | [REQ_REG_09b](#illegal-register-accesses) |
| [Explicit Error Cases][explicit-error-cases]: "Inactive lanes must be marked with `'b0` in `a_mask`" | [REQ_REG_09c](#illegal-register-accesses) |
| [Explicit Error Cases][explicit-error-cases]: "`PutFullData` must mark all active lanes with a `'b1` in `a_mask`" | [REQ_REG_09d](#illegal-register-accesses) |
| [Error responses][error-responses]: "writes of size 8b or 16b that are not to an address that is 4B aligned return in error." | [REQ_REG_10](#illegal-register-accesses) |
| [Error responses][error-responses]: "The width of the register is determined by the location of its fields." | [REQ_REG_11](#illegal-register-accesses) |
| [Error responses][error-responses]: "Accesses to unmapped target addresses that can be fully represented with the internally used address bits typically return an error." | [REQ_REG_12](#illegal-register-accesses) |
| [Explicit Error Cases][explicit-error-cases]: "Accesses to non-existent addresses." | [REQ_REG_12](#illegal-register-accesses) |
| [Error responses][error-responses]: "Since excess address bits are stripped off during address decoding, other accesses are mapped to the internally available address space." | [REQ_REG_12](#illegal-register-accesses) |
| [Usage of User Bits][usage-of-user-bits]: "The integrity is checked by downstream consumers to ensure the transaction has not been tampered." | [REQ_REG_13](#error-responses-and-rejected-writes) |
| [Explicit Error Cases][explicit-error-cases]: "raise a runtime error (`d_error`) if the request is in violation" | [REQ_REG_14](#error-responses-and-rejected-writes) |
| [Error responses][error-responses]: "Reads of size smaller than full word (32b) return the full register content and do not signal error." | [REQ_REG_14](#error-responses-and-rejected-writes) |
| [Configuration and Register Definition File Format][register-tool]: "This register may update on a TL write that causes an error response." The register description sets `writes_ignore_errors` for no register. | [REQ_REG_15](#error-responses-and-rejected-writes) |
| [Register tool][error-responses]: the ordinary generated register write path rejects an errored write. The subsystem enables no exception for its CSRs. | [REQ_REG_15](#error-responses-and-rejected-writes) |
| [Error responses][error-responses]: "Reads of size smaller than full word (32b) return the full register content" | [REQ_REG_17](#registers-that-hardware-writes) |
| The shared [register generator template][register-generator-template] leaves reserved read bits at zero. | [REQ_REG_17](#registers-that-hardware-writes) |
| [Write-only registers][write-only-registers] omit write-only data from the read multiplexer. | [REQ_REG_17](#registers-that-hardware-writes) |
| [Alert Hardware Implementation][alert-hardware-implementation]: "Cause registers for fatal alerts must not be clearable in any way and must hence be read-only." | [REQ_REG_18](#registers-that-hardware-writes) |
| [Simultaneous SW and HW access][simultaneous-sw-and-hw-access]: "As is true with the RW type, the software has precedence" | [REQ_REG_19](#registers-that-hardware-writes) |
| [Simultaneous SW and HW access][simultaneous-sw-and-hw-access]: "if the event is still true (the HW `d` input is still `1`) then the clear should still have effect for one cycle" | [REQ_REG_19](#registers-that-hardware-writes) |
| [Simultaneous SW and HW access][simultaneous-sw-and-hw-access] | [REQ_REG_24](#registers-that-hardware-writes) |
| and the [register description][register-description] define the field access types. | [REQ_REG_24](#registers-that-hardware-writes) |
| [Register description][register-description]: `TBRE_START` sets `hwext`, `hwqe` and `regwen`. | [REQ_REG_25](#registers-that-hardware-writes) |
| [Register generation][register-generation]: the software write enable and write data reach external fields. | [REQ_REG_25](#registers-that-hardware-writes) |
| [Error Handling][error-handling]: "Integrity fault on the CSR interface \| `FATAL_ERR_CODE.reg_intg` and `fatal_fault` alert" | [REQ_REG_21](#the-integrity-error-code) |

**RTL**

| File and line | Requirements |
| ------------- | ------------ |
| RTL: [tlul_rsp_intg_gen.sv][tlul-rsp-intg-gen-sv], `assign rsp = extract_d2h_rsp_intg(tl_i);`, the fields that the response integrity generator of the register block encodes. | [REQ_REG_06](#integrity-of-the-answers) |
| RTL: [tlul_rsp_intg_gen.sv][tlul-rsp-intg-gen-sv], `prim_secded_inv_64_57_enc u_rsp_gen (`, the encoder that computes the response integrity code from these fields. The shared TL-UL encoder gives the exact code value. | [REQ_REG_06](#integrity-of-the-answers) |
| RTL: [tlul_rsp_intg_gen.sv][tlul-rsp-intg-gen-sv], `.data_i(DataMaxWidth'(tl_i.d_data)),`, the input of the data integrity encoder `tlul_data_integ_enc`, which the register block enables for its answers with `.EnableDataIntgGen(1)`. | [REQ_REG_07](#integrity-of-the-answers) |
| RTL: [tlul_adapter_reg.sv][tlul-adapter-reg-sv], `assign err_internal = addr_align_err \| tl_err \| instr_error \| intg_error;`, where `instr_error` flags an instruction fetch because the register block ties `en_ifetch_i` to `MuBi4False`. | [REQ_REG_08b](#illegal-register-accesses) |
| RTL: [tlul_err.sv][tlul-err-sv], `assign instr_type_err = prim_mubi_pkg::mubi4_test_invalid(tl_i.a_user.instr_type);`, which flags an invalid instruction type. | [REQ_REG_08b](#illegal-register-accesses) |
| RTL: [tlul_adapter_reg.sv][tlul-adapter-reg-sv] passes `a_mask` to the generated block. [The generated register block][cheriot-mem-sys-regs-reg-top-sv] checks `CHERIOT_MEM_SYS_REGS_PERMIT` against the resulting byte enables. | [REQ_REG_11](#illegal-register-accesses) |
| RTL: [tlul_adapter_reg.sv][tlul-adapter-reg-sv], `assign addr_o  = {tl_i.a_address[RegAw-1:2], 2'b00};`, the word address that the register block decodes, with `RegAw` set to its `AW` of 6. | [REQ_REG_12](#illegal-register-accesses) |
| RTL: [cheriot_mem_sys_regs_reg_top.sv][cheriot-mem-sys-regs-reg-top-sv], `assign reg_error = addrmiss \| wr_err \| intg_err;`, which turns a failed integrity check into the error of the answer. [tlul_cmd_intg_chk.sv][tlul-cmd-intg-chk-sv] checks the data integrity of every request, a read included. The shared TL-UL data integrity rule describes write data. It does not specify rejection of a read based on request data integrity. | [REQ_REG_13](#error-responses-and-rejected-writes) |
| RTL: [cheriot_mem_sys_regs_reg_top.sv][cheriot-mem-sys-regs-reg-top-sv], `assign alert_test_we = addr_hit[3] & reg_we & !reg_error;`, which shows how the error of a failed request blocks each write enable. | [REQ_REG_15](#error-responses-and-rejected-writes) |
| RTL: [tlul_adapter_reg.sv][tlul-adapter-reg-sv], `rdata_q <= (error_i \|\| err_internal \|\| wr_req) ? '1 : rdata_i;`, which takes the read data in the cycle in which the adapter accepts the request (`a_ack`). No document states the cycle whose field values a read returns. | [REQ_REG_17](#registers-that-hardware-writes) |
| RTL: [cheriot_mem_sys_regs_reg_top.sv][cheriot-mem-sys-regs-reg-top-sv], `reg_rdata_next = '0;`, the default of the read data before the field values are placed, so each reserved bit reads 0. | [REQ_REG_17](#registers-that-hardware-writes) |
| RTL: [generated register block][cheriot-mem-sys-regs-reg-top-sv] instantiates `prim_subreg_ext` for all four write-only fields. The [external field primitive][external-field-primitive] passes write data and write enable to hardware. | [REQ_REG_25](#registers-that-hardware-writes) |
| RTL: [cheriot_mem_sys_regs_reg_top.sv][cheriot-mem-sys-regs-reg-top-sv], `assign intg_err_o = err_q \| intg_err \| reg_we_err;`, which also reports the write-enable check `prim_reg_we_check`. No document states that a write-enable fault sets this field. | [REQ_REG_21](#the-integrity-error-code) |
| RTL: [tlul_cmd_intg_chk.sv][tlul-cmd-intg-chk-sv], `assign err_o = tl_i.a_valid & (\|err \| (\|data_err));`, which flags a failed request in each cycle in which it is presented. No document states whether a failed request counts before it is accepted. | [REQ_REG_21](#the-integrity-error-code) |

### Alert sources

**Register fields**

| Field | Requirements |
| ----- | ------------ |
| [`ALERT_TEST`][alert-test]: `regwen` in bit 31, "Write 0 to disable alert testing until the next reset." and "Reset default: `0x80000000`" | [REQ_ALT_03](#the-alert-test) |
| [`ALERT_TEST`][alert-test]: "Write 1 to trigger one alert event of this kind." | [REQ_ALT_04a](#the-alert-test), [REQ_ALT_04c](#the-alert-test) |
| [`ALERT_TEST`][alert-test]: "Write 0 to disable alert testing until the next reset." | [REQ_ALT_04b](#the-alert-test), [REQ_ALT_05b](#the-alert-test) |
| [`ALERT_TEST`][alert-test]: `recov_ctrl_update_err` in bit 1, Type `wo`, "Write 1 to trigger one alert event of this kind." | [REQ_ALT_05a](#the-alert-test) |

**Documents**

| Section | Requirements |
| ------- | ------------ |
| [Alerts per Module][alerts-per-module]: "*Fatal* alerts that are continuously triggered until reset." | [REQ_ALT_01a](#the-alert-senders) |
| [Differential Alert Signaling][differential-alert-signaling]: "Alerts are encoded differentially and signaled using a full handshake" | [REQ_ALT_01a](#the-alert-senders) |
| [Alerts per Module][alerts-per-module]: "The alert sender continuously transmits alert events until the system is reset." | [REQ_ALT_01b](#the-alert-senders) |
| [Error Handling][error-handling]: "The others latch the fatal alert until reset" | [REQ_ALT_01b](#the-alert-senders) |
| [Alerts per Module][alerts-per-module]: "The alert sender transmits one single alert event when the corresponding error condition is asserted." | [REQ_ALT_01c](#the-alert-senders), [REQ_ALT_13](#causes-of-the-recoverable-alert) |
| [Ping Testing][ping-testing]: "waits until the sender responds with a full handshake" and "the receiver will treat the alert as a ping response." | [REQ_ALT_02](#the-alert-senders) |
| [Monitoring of Signal Integrity Issues][monitoring-of-signal-integrity-i]: "The `alert_rx_i.ping_p/n` or the `alert_rx_i.ack_p/n` pairs are not correctly encoded on the sender side" ... "setting the `alert_tx_o.alert_p/n` wires to the same value, and that value will be continuously toggled" | [REQ_ALT_02a](#the-alert-senders) |
| [Configuration and Register Definition File Format][register-tool]: "This register may update on a TL write that causes an error response." The register description sets `writes_ignore_errors` for no register, so a write with an error answer leaves `regwen` alone. | [REQ_ALT_03](#the-alert-test) |
| [alert_test_testplan.hjson][alert-test-testplan-hjson]: "If `alert_test` writes to current ongoing alert handshake, the `alert_test` request will be ignored." | [REQ_ALT_04a](#the-alert-test), [REQ_ALT_04c](#the-alert-test), [REQ_ALT_05a](#the-alert-test), [REQ_ALT_05c](#the-alert-test) |
| [Register tool][register-tool]: `inregwen` gates the other fields' write enable with the stored field. | [REQ_ALT_04c](#the-alert-test), [REQ_ALT_05c](#the-alert-test) |
| [Test Alert Register Creation][test-alert-register-creation]: "allows software to test the reporting of alerts in the alert handler" | [REQ_ALT_05a](#the-alert-test) |
| [Test Alert Register Creation][test-alert-register-creation]: "Every alert of a peripheral has one field bit inside the `ALERT_TEST` register" | [REQ_ALT_05b](#the-alert-test) |
| [Error Handling][error-handling]: "Integrity fault on the CSR interface \| `FATAL_ERR_CODE.reg_intg` and `fatal_fault` alert" | [REQ_ALT_06](#causes-of-the-fatal-alert) |
| The [subsystem testplan](../../data/cheriot_mem_sys_testplan.hjson) imports the [common TL-UL device testplan][common-tl-ul-device-testplan], which checks for a fatal alert on a register write-enable fault. | [REQ_ALT_06](#causes-of-the-fatal-alert) |
| [Error Handling][error-handling]: "Device error on the tag path \| Read-modify-write aborted, `d_error` towards the core, and `fatal_fault` alert" | [REQ_ALT_07](#causes-of-the-fatal-alert) |
| [Security Alerts][security-alerts]: "when the meta SRAM path returns a device error" | [REQ_ALT_07](#causes-of-the-fatal-alert) |
| [Error Handling][error-handling]: "Integrity fault on a meta SRAM response (`rsp_intg` or `data_intg`) \| `fatal_fault` alert" | [REQ_ALT_08](#causes-of-the-fatal-alert) |
| [RMW Filter][rmw-filter]: "The filter checks the response integrity and response data integrity of every meta SRAM response" | [REQ_ALT_08](#causes-of-the-fatal-alert) |
| [Block Diagram][block-diagram]: "A request with an invalid encoding also raises the `fatal_fault` alert." | [REQ_ALT_09](#causes-of-the-fatal-alert) |
| [Register description][register-description]: "a core data request with an invalid encoding raises the fatal_fault alert." | [REQ_ALT_09](#causes-of-the-fatal-alert) |
| [Interfaces][] places the capability tag on the request channel. | [REQ_ALT_09](#causes-of-the-fatal-alert) |
| [TL-UL][] defines when a request is valid. | [REQ_ALT_09](#causes-of-the-fatal-alert) |
| [Revocation Engine][revocation-engine]: "a difference between the two stored copies of a register sets `FATAL_ERR_CODE.shadow_storage_err` and raises `fatal_fault`" | [REQ_ALT_10](#causes-of-the-fatal-alert) |
| [Configuration and Register Definition File Format][register-tool]: "alert that will be triggered if this shadowed register has storage error" | [REQ_ALT_10](#causes-of-the-fatal-alert) |
| [Security Alerts][security-alerts]: "This fatal alert is triggered when the two copies of the lockstep disagree, when an integrity fault is detected" | [REQ_ALT_12](#causes-of-the-fatal-alert) |
| [Error Handling][error-handling]: "The first three, and a capability store to the NVM that does not match or whose NVM read fails, are reachable by software" ... "none of them raises an alert." | [REQ_ALT_12](#causes-of-the-fatal-alert) |
| [Features][]: "Fatal alert on a lockstep mismatch, a mismatching or invalid mode enable of the two copies" | [REQ_ALT_12](#causes-of-the-fatal-alert) |
| [`CHERIOT_ENABLE.CTRL.REDUN`][cheriot-enable-ctrl-redun]: "in which the mode switch turns the compare enable off" This countermeasure calls the write-once switch in `rv_core_ibex` the mode switch. | [REQ_ALT_12](#causes-of-the-fatal-alert) |
| [Enable Distribution][enable-order]: "it turns the compare enable off together with the core's enable, and on again one cycle after the last one" ... "two cycles before the memory subsystem's" | [REQ_ALT_12](#causes-of-the-fatal-alert) |
| [Error Handling][error-handling]: "Second write of a shadow register update that does not match the first \| Register unchanged, `RECOV_ERR_CODE.shadow_update_err`, and `recov_ctrl_update_err` alert" | [REQ_ALT_11](#causes-of-the-recoverable-alert) |
| [Security Alerts][security-alerts]: "This recoverable alert is triggered when the two writes of an update to a shadow register disagree." | [REQ_ALT_11](#causes-of-the-recoverable-alert) |
| [Error Handling][error-handling]: "A mismatching shadow register update is reachable by software too and raises only the recoverable alert." | [REQ_ALT_13](#causes-of-the-recoverable-alert) |

**RTL**

| File and line | Requirements |
| ------------- | ------------ |
| RTL: [prim_alert_receiver.sv][prim-alert-receiver-sv] reports `ping_ok_o` when a handshake starts while a ping is pending. | [REQ_ALT_02](#the-alert-senders) |
| RTL: [cheriot_mem_sys_regs_reg_top.sv][cheriot-mem-sys-regs-reg-top-sv], `assign alert_test_gated_we = alert_test_we && alert_test_regwen_qs;`, which gates the test fields with the value of `regwen` before the write. | [REQ_ALT_04c](#the-alert-test) |
| RTL: [cheriot_mem_sys.sv][cheriot-mem-sys-sv], `assign alert_test[AlertRecovCtrlUpdateErrIdx] = reg2hw.alert_test.recov_ctrl_update_err.q &`, the test input of the recoverable sender, which the gated write enable of the register block feeds. The recoverable field shares that gated write enable. | [REQ_ALT_05c](#the-alert-test) |
| RTL: [the register block][cheriot-mem-sys-regs-reg-top-sv] combines the write-enable fault with the register integrity error and [the subsystem][cheriot-mem-sys-sv] routes that error to the fatal sender. | [REQ_ALT_06](#causes-of-the-fatal-alert) |
| RTL: [cheriot_mem_sys_core.sv][cheriot-mem-sys-core-sv], `// The tag only carries a value with a request, so only then is an invalid encoding a fault.`, the comment on the line that counts an invalid tag as a fault only in a cycle with a request. | [REQ_ALT_09](#causes-of-the-fatal-alert) |

### End-to-end sources

**Documents**

| Section | Requirements |
| ------- | ------------ |
| [Register description][register-description]: "On a hinted capability load, the tag bit of the addressed capability is looked up in the meta SRAM and returned." | [REQ_E2E_01](#tags-that-software-reads-and-writes) |
| [Tag Filter][tag-filter-2]: "the tag read from the meta SRAM is presented and captured" | [REQ_E2E_01](#tags-that-software-reads-and-writes) |
| [Initialization][]: "the hardware clears all tags and the revocation bitmap by zero-initializing the meta SRAM before the switch to CHERIoT mode" | [REQ_E2E_01](#tags-that-software-reads-and-writes) |
| [Register description][register-description]: "Any non-capability write clears the tag bit of the addressed location, so that data stores cannot modify a valid capability." | [REQ_E2E_02](#tags-that-software-reads-and-writes) |
| [Block Diagram][block-diagram]: "the request tag is the tag of a store" | [REQ_E2E_02](#tags-that-software-reads-and-writes) |
| [Tag Filter][tag-filter-2]: "Writes always look up because a non-capability store must clear the tag of the location it overwrites." | [REQ_E2E_02](#tags-that-software-reads-and-writes) |
| [Storing Capabilities in the NVM][storing-capabilities-in-the-nvm]: "A plain store to the NVM, or a `csc` of an untagged capability, is refused by the NVM and clears the tag of the capability it targets." | [REQ_E2E_03a](#tags-that-software-reads-and-writes) |
| [Register description][register-description]: "It sets the tag of the capability only if the NVM already holds the stored capability." | [REQ_E2E_03b](#tags-that-software-reads-and-writes) |
| [Storing Capabilities in the NVM][storing-capabilities-in-the-nvm]: "It sets the capability's tag if the NVM already holds exactly the 64 bits being stored" | [REQ_E2E_03b](#tags-that-software-reads-and-writes) |
| [WTRC][]: "If W1 and W0 both matched, W1's NVM response turns into the capability's tag write" | [REQ_E2E_03b](#tags-that-software-reads-and-writes) |
| [Register description][register-description]: "Because tags are stored at bit granularity, a write performs a read-modify-write on the addressed meta SRAM word." | [REQ_E2E_04](#tags-that-software-reads-and-writes) |
| [Metadata Encoding][metadata-encoding]: "Capability tag  \| one 8-byte capability \| 256 bytes of data" | [REQ_E2E_04](#tags-that-software-reads-and-writes) |
| [Tag Filter][tag-filter-2]: "The meta path therefore never waits for a data response: with two tag filters sharing the RMW filter" | [REQ_E2E_05](#progress-of-the-core) |
| [RMW Filter][rmw-filter]: "a `cheriot_socket_m1` arbitrates their meta ports" | [REQ_E2E_05](#progress-of-the-core) |
| [Arbitration][]: "A `tlul_socket_m1` arbitrates the four checked streams onto `meta_sram_tl`." | [REQ_E2E_05](#progress-of-the-core) |
| [TL-UL][tlul-socket-m1] specifies round-robin arbitration for the meta SRAM socket. | [REQ_E2E_05](#progress-of-the-core) |
| The progress check relies on the custom tag arbiter's separate held-request guarantee in [REQ_ARB_18](#arbitration-and-timing). | [REQ_E2E_05](#progress-of-the-core) |
| [Register description][register-description]: "clears the tag of every tagged, non-sealing capability whose base has its revocation bit set, without modifying memory data." | [REQ_E2E_06](#revocation) |
| [Tracking Completed Sweeps][programmer-s-guide]: "reuses the memory once a sweep of each tagged region that started later has ended without an error" | [REQ_E2E_06](#revocation), [REQ_E2E_08](#revocation) |
| [Register description][register-description]: "A capability the core writes while the revocation engine resolves it keeps the tag the core wrote." | [REQ_E2E_07](#revocation) |
| [Revocation Engine][revocation-engine]: "a capability written from then on until its clear is presented is not cleared" | [REQ_E2E_07](#revocation) |
| [Revocation Engine][revocation-engine]: "From the presentation of the clear until it reaches the RMW filter, a core write to the same capability marks the clear stale" | [REQ_E2E_07](#revocation) |
| [Revoking Capabilities][revoking-capabilities]: "clears the tag of each tagged, non-sealing capability whose base has its revocation bit set" and "A capability the core writes while the engine resolves it keeps the tag the core wrote" | [REQ_E2E_08](#revocation) |

## Sources

| Source                             | Documents | Verification basis |
| ---------------------------------- | --------- | ------------------ |
| The subsystem specification        | [overview][], [theory of operation][theory-of-operation], [interfaces][interfaces-2], [programmer's guide][programmer-s-guide-2], [registers][], [register description][register-description] | Specified feature and register behavior |
| The core and its write-once switch | [Ibex CHERIoT extension][ibex-cheriot-extension], [Ibex load-store unit][ibex-load-store-unit], [`rv_core_ibex` theory of operation][rv-core-ibex-theory-of-operation] | What the core sends, and the order in which the write-once switch drives the enables |
| RTL                                | The subsystem [RTL][] and the [TL-UL][tl-ul-2] and [primitive][] modules that it instantiates | Implementation behavior for requirements marked *RTL* |
| Common rules                       | [hardware interface conventions][hardware-interface-conventions], [TL-UL][] and its [protocol checker][tl-ul-protocol-checker-3], the TileLink specification 1.9.3, [register generator][register-generator], [alert handler][alert-handler], [alert test testplan][alert-test-testplan-hjson] | Bus responses, register behavior and alerts |

[enable-and-mode-switch-requireme]: #enable-and-mode-switch-requirements
[tag-filter-requirements]: #tag-filter-requirements
[nvm-capability-store-wtrc-requir]: #nvm-capability-store-wtrc-requirements
[tag-arbiter-requirements]: #tag-arbiter-requirements
[rmw-filter-requirements]: #rmw-filter-requirements
[meta-sram-access-requirements]: #meta-sram-access-requirements
[sweep-configuration-register-req]: #sweep-configuration-register-requirements
[revocation-engine-requirements]: #revocation-engine-requirements
[register-block-and-bus-requireme]: #register-block-and-bus-requirements
[alert-requirements]: #alert-requirements
[end-to-end-requirements]: #end-to-end-requirements
[earl-grey-parameter-set]: ../interfaces.md#supported-parameter-sets
[register-description]: ../../data/cheriot_mem_sys.hjson
[meta-sram-address-map]: ../theory_of_operation.md#meta-sram-address-map
[tag-filter]: ../../rtl/cheriot_tag_filter.sv
[shadow-register]: ../../../../../util/reggen/README.md#shadow-registers
[cheriot-mem-sys-regs-reg-top-sv]: ../../rtl/cheriot_mem_sys_regs_reg_top.sv
[tag-filter-2]: ../theory_of_operation.md#tag-filter
[cheriot-mem-sys-core-sv]: ../../rtl/cheriot_mem_sys_core.sv
[revocation-engine]: ../theory_of_operation.md#revocation-engine
[trvk-filter-rtl]: ../../rtl/cheriot_trvk_tlul.sv
[mover-rtl]: ../../rtl/cheriot_tbre_mover.sv
[programmer-s-guide]: ../programmers_guide.md#tracking-completed-sweeps
[enable-order]: ../../../../top_earlgrey/ip_autogen/rv_core_ibex/doc/theory_of_operation.md#enable-distribution
[intersig-mubi-suffix]: ../../../../../doc/contributing/hw/comportability/README.md#security-countermeasures
[wtrc]: ../theory_of_operation.md#write-to-read-and-compare-filter-wtrc
[access-checkers]: ../theory_of_operation.md#access-checkers
[ibex-cheriot-extension]: ../../../../vendor/lowrisc_ibex/doc/03_reference/cheriot.rst
[lockstep]: ../theory_of_operation.md#lockstep
[rv-core-ibex-error-state]: ../../../../top_earlgrey/ip_autogen/rv_core_ibex/doc/theory_of_operation.md#error-state
[rv-core-ibex-write-sequence]: ../../../../top_earlgrey/ip_autogen/rv_core_ibex/doc/theory_of_operation.md#write-sequence
[block-diagram]: ../theory_of_operation.md#block-diagram
[timing]: ../theory_of_operation.md#timing
[ibex-load-store-unit]: ../../../../vendor/lowrisc_ibex/doc/03_reference/load_store_unit.rst
[metadata-encoding]: ../theory_of_operation.md#metadata-encoding
[error-handling]: ../theory_of_operation.md#error-handling
[overview]: ../../README.md
[tl-ul]: ../../../tlul/README.md
[rmw-filter]: ../theory_of_operation.md#rmw-filter
[rv-core-ibex-capability-tag-side]: ../../../../top_earlgrey/ip_autogen/rv_core_ibex/doc/theory_of_operation.md#capability-tag-sideband
[usage-of-user-bits]: ../../../tlul/README.md#usage-of-user-bits
[cheriot-wtrc-sv]: ../../rtl/cheriot_wtrc.sv
[source-id-growth]: ../../../tlul/README.md#source-id-growth
[tlul-socket-m1]: ../../../tlul/README.md#tlul_socket_m1
[cheriot-socket-m1-sv]: ../../rtl/cheriot_socket_m1.sv
[tlul-pkg-sv]: ../../../tlul/rtl/tlul_pkg.sv
[selected-arbiter]: ../../../prim/rtl/prim_arbiter_ppc.sv
[tl-ul-protocol-checker]: ../../../tlul/doc/TlulProtocolChecker.md#request-channel-channel-a
[usage-of-opcode-size-and-mask]: ../../../tlul/README.md#usage-of-opcode-size-and-mask
[explicit-error-cases]: ../../../tlul/README.md#explicit-error-cases
[description]: ../../README.md#description
[tl-ul-source-id-rules]: ../../../tlul/README.md#source-id-requirements-for-device-elements
[cheriot-rmw-filter-sv]: ../../rtl/cheriot_rmw_filter.sv
[arbitration]: ../theory_of_operation.md#arbitration
[sink-id-usage]: ../../../tlul/README.md#sink-id-usage
[tlul-socket-1n]: ../../../tlul/README.md#tlul_socket_1n
[tlul-socket-1n-sv]: ../../../tlul/rtl/tlul_socket_1n.sv
[tlul-socket-m1-sv]: ../../../tlul/rtl/tlul_socket_m1.sv
[tl-ul-protocol-checker-2]: ../../../tlul/doc/TlulProtocolChecker.md#response-channel-channel-d
[cheriot-access-check-sv]: ../../rtl/cheriot_access_check.sv
[tbre-base-addr-shadowed]: ../registers.md#tbre_base_addr_shadowed
[tbre-num-caps-shadowed]: ../registers.md#tbre_num_caps_shadowed
[recov-err-code]: ../registers.md#recov_err_code
[fatal-err-code]: ../registers.md#fatal_err_code
[tbre-regwen]: ../registers.md#tbre_regwen
[tbre-status-start-err]: ../registers.md#tbre_status--start_err
[revoking-capabilities]: ../programmers_guide.md#revoking-capabilities
[register-tool]: ../../../../../util/reggen/README.md#configuration-and-register-definition-file-format
[register-generator-template]: ../../../../../util/reggen/reg_top.sv.tpl
[tbre-epoch]: ../registers.md#tbre_epoch
[intr-test]: ../registers.md#intr_test
[tbre-status-sweep-err]: ../registers.md#tbre_status--sweep_err
[errors]: ../programmers_guide.md#errors
[interrupts]: ../interfaces.md#interrupts
[interrupt-handling]: ../../../../../doc/contributing/hw/comportability/README.md#interrupt-handling
[cheriot-trvk-core-sv]: ../../rtl/cheriot_trvk_core.sv
[intr-state]: ../registers.md#intr_state
[tbre-status]: ../registers.md#tbre_status
[registers]: ../registers.md
[intr-enable]: ../registers.md#intr_enable
[tl-ul-protocol-checker-3]: ../../../tlul/doc/TlulProtocolChecker.md
[error-responses]: ../../../../../util/reggen/README.md#error-responses
[common-tl-ul-access-testplan]: ../../../../dv/tools/dvsim/testplans/tl_device_access_types_wo_intg_testplan.hjson
[write-only-registers]: ../../../../../util/reggen/README.md#type-wo
[alert-hardware-implementation]: ../../../../../doc/contributing/hw/comportability/README.md#alert-hardware-implementation
[simultaneous-sw-and-hw-access]: ../../../../../util/reggen/README.md#simultaneous-sw-and-hw-access
[register-generation]: ../../../../../util/reggen/README.md#type-rw-hwext
[tlul-rsp-intg-gen-sv]: ../../../tlul/rtl/tlul_rsp_intg_gen.sv
[tlul-adapter-reg-sv]: ../../../tlul/rtl/tlul_adapter_reg.sv
[tlul-err-sv]: ../../../tlul/rtl/tlul_err.sv
[tlul-cmd-intg-chk-sv]: ../../../tlul/rtl/tlul_cmd_intg_chk.sv
[external-field-primitive]: ../../../prim/rtl/prim_subreg_ext.sv
[alert-test]: ../registers.md#alert_test
[alerts-per-module]: ../../../../../doc/contributing/hw/comportability/README.md#alerts-per-module
[differential-alert-signaling]: ../../../../top_earlgrey/ip_autogen/alert_handler/doc/theory_of_operation.md#differential-alert-signaling
[ping-testing]: ../../../../top_earlgrey/ip_autogen/alert_handler/doc/theory_of_operation.md#ping-testing
[monitoring-of-signal-integrity-i]: ../../../../top_earlgrey/ip_autogen/alert_handler/doc/theory_of_operation.md#monitoring-of-signal-integrity-issues
[alert-test-testplan-hjson]: ../../../../dv/tools/dvsim/testplans/alert_test_testplan.hjson
[test-alert-register-creation]: ../../../../../doc/contributing/hw/comportability/README.md#test-alert-register-creation
[common-tl-ul-device-testplan]: ../../../../dv/tools/dvsim/testplans/tl_device_access_types_testplan.hjson
[security-alerts]: ../interfaces.md#security-alerts
[interfaces]: ../interfaces.md#inter-module-signals
[features]: ../../README.md#features
[cheriot-enable-ctrl-redun]: ../interfaces.md#security-countermeasures
[prim-alert-receiver-sv]: ../../../prim/rtl/prim_alert_receiver.sv
[cheriot-mem-sys-sv]: ../../rtl/cheriot_mem_sys.sv
[initialization]: ../programmers_guide.md#initialization
[storing-capabilities-in-the-nvm]: ../programmers_guide.md#storing-capabilities-in-the-nvm
[theory-of-operation]: ../theory_of_operation.md
[interfaces-2]: ../interfaces.md
[programmer-s-guide-2]: ../programmers_guide.md
[rv-core-ibex-theory-of-operation]: ../../../../top_earlgrey/ip_autogen/rv_core_ibex/doc/theory_of_operation.md
[rtl]: ../../rtl
[tl-ul-2]: ../../../tlul/rtl
[primitive]: ../../../prim/rtl
[hardware-interface-conventions]: ../../../../../doc/contributing/hw/comportability/README.md
[register-generator]: ../../../../../util/reggen/README.md
[alert-handler]: ../../../../top_earlgrey/ip_autogen/alert_handler/doc/theory_of_operation.md
