# Theory of Operation

## Block Diagram

![CHERIoT memory subsystem block diagram](cheriot_mem_sys_blockdiag.svg)

| Port | Direction | Peer | Purpose |
|------|-----------|------|---------|
| `cored_tl_d`   | device | `rv_core_ibex`   | Core data accesses with the capability tag support. |
| `cored_tl_h`   | host   | `xbar_main`      | The data half of the access, forwarded to SRAM, NVM and peripherals. |
| `tbre_tl_h`    | host   | `xbar_main`      | Read-only port of the revocation engine towards the memories holding capabilities, the SRAMs and the NVM. |
| `corerevbm_tl` | device | `rv_core_ibex`   | Revocation bitmap reads from the core's TRVK filter. |
| `revbm_tl_d`   | device | `xbar_main`      | Memory window through which software reads and writes the revocation bitmap. |
| `regs_tl_d`    | device | `xbar_main`      | CSR interface. |
| `meta_sram_tl` | host   | `sram_ctrl_meta` | The single port into the unified meta SRAM. |

The host on `cored_tl_d` (`rv_core_ibex` in Earl Grey) must hold a request and its `cored_tag_h2d` stable until `a_ready` accepts it.
OpenTitan does not require this of TL-UL hosts in general, but the [tag filter](#tag-filter) forks a request into streams that may each take it in a different cycle, and the [revocation engine](#revocation-engine) watches a core write on this port from the moment it is presented.

`cheriot_ena_i` selects the execution mode. It is a `mubi4_t` driven by the write-once mode switch in
`rv_core_ibex`. The switch also drives `cheriot_ena_shadow_i`, the enable of the second copy of the
[lockstep](#lockstep), one cycle after `cheriot_ena_i`, and `cheriot_ena_cmp_i`, which turns on the
comparison of the two enables and which the switch turns off while it changes them.

`scanmode_i` and `scan_rst_ni` only bypass the reset of the second copy of the
[lockstep](#lockstep).

`cored_tag_h2d_i` and `cored_tag_d2h_o` carry the capability validity tag next to `cored_tl_d`: the
request tag is the tag of a store, or on a load the hint that it loads a capability, and the
response tag is the tag of the loaded capability. Both are `mubi4_t`, encoded and decoded in
`rv_core_ibex` right at the data interface of Ibex. The subsystem decodes the request tag at its
port and encodes the response tag there, without a flop, so the tag stays in the cycle of its TL-UL
beat. Decoding is strict: only `MuBi4True` reads as tagged, so an invalid encoding reads as
untagged. A request with an invalid encoding also raises the `fatal_fault` alert. Inside the
subsystem the tag is a single bit, whose protection relies on the [lockstep](#lockstep) operation of
the subsystem.

## Metadata Encoding

Two kinds of metadata are stored, both at bit granularity, both packed into 32-bit words:

| Metadata | Covered by one bit | Covered by one 32-bit word |
|----------|--------------------|----------------------------|
| Capability tag  | one 8-byte capability | 256 bytes of data |
| Revocation bit  | 8 heap bytes          | 256 heap bytes    |


## Meta SRAM Address Map

The map is derived from the address-map parameters, so it changes with the covered region sizes.
For Earl Grey - 192 KiB main SRAM at `0x1000_0000`, 2 MiB NVM at `0x3000_0000`, meta SRAM at
`0x1100_0000` - it is:

| Offset  | Size   | Region                             | Reachable from |
|---------|--------|------------------------------------|----------------|
| `0x0000` | 3 KiB  | Main SRAM revocation bitmap        | `revbm_tl_d`, `corerevbm_tl`, revocation engine |
| `0x0C00` | 32 KiB | NVM capability tags                | RMW filter |
| `0x8C00` | 3 KiB  | Main SRAM capability tags          | RMW filter |
| `0x9800` | -      | top                                | - |

The revocation bitmap is situated at the base of the meta SRAM.
The `revbm` window and the meta SRAM's own RAM interface consequently share a base address; the
window is the software-visible view of the first region, the RAM interface is only reachable from
`meta_sram_tl`.

In the `revbm` window, bit `b` of word `w` covers the eight heap bytes starting at
`MainSramBaseAddr + (w * 32 + b) * 8`, setting it marks that granule as revoked. Accesses must be
full 32-bit words, and the window returns a TL-UL error while the system is in ePMP mode.
Byte and half-word loads of the core still work, because the core reads full words from the bus, but its byte and half-word stores receive an error and raise a store access fault.


## Datapath

### Tag Filter

The tag filter forks each core data access into up to three streams, the host port, the meta port,
and a small metadata FIFO that carries information from the request to the response channel. After
receiving the responses, the streams are joined together and the data response is returned to the
core.

A meta lookup is needed when CHERIoT mode is enabled, the access targets memory capable of
holding capabilities, and either:

- the access is a 64-bit-aligned read that the core hints as a capability load.
- the access is a write, of any kind.

Writes always look up because a non-capability store must clear the tag of the location it
overwrites. The exception is a capability store to the NVM, which the WTRC verifies (below): it is
not looked up, and only its second word writes the tag, once the store is verified.

The returned tag is sticky across the two words of a capability: on a response whose FIFO entry was
marked aligned, the tag read from the meta SRAM is presented and captured; on the following unaligned
response the captured value is presented again and then cleared. This is what lets a 65-bit
capability arrive over two 32-bit responses with one combined validity tag bit. Only read responses
take part: a write answered between the two words of a capability is returned untagged and leaves
the captured value alone.

The FIFO depth sets the number of outstanding transactions the filter supports. It is two for the
core's tag filter, matching Ibex's LSU, which never issues more than two outstanding split-access
halves, and the revocation engine's number of words in flight for its tag filter. Error
responses from either the host or the meta path are merged into `d_error` towards the core. A
meta error on an error-free host response sets `d_error` and updates the response integrity by the
difference that makes; the code is linear, so a correct integrity stays correct and a broken one
stays broken.

The meta response is accepted into a buffer, and the join consumes it from there. The fork hands
out its three streams independently, so it can issue one lookup while the metadata FIFO is full.
At most one lookup more than the FIFO depth is therefore unjoined, and the buffer is one entry
deeper than the FIFO, so it never refuses a response (`MetaRspAlwaysAccepted_A`). The meta path
therefore never waits for a data response: with two tag filters sharing the RMW filter, and the
data paths of both reaching the same in-order SRAMs, a meta response held until its data response
arrives could wait on a data response that is itself queued behind the other tag filter's.

A write forks into its data write and its tag update independently. If one of them fails, the core
receives `d_error`, but the other half is not undone: a failed data write still updates the tag, and
a failed tag update leaves the old tag next to the new data. Software must treat a location whose
store was answered with an error as holding a stale tag. A capability store to the NVM is the
exception: its tag is only written once the store is verified.

### Write-to-Read-and-Compare Filter (WTRC)

The NVM cannot be written through the interconnect, but a capability held in the NVM must be able to
carry a valid tag. The core's tag filter is therefore built with `NvmCapStores`, which places
`cheriot_wtrc` on its host port. A capability store to the NVM (a write in strict CHERIoT mode to
the NVM with the tag sideband set) is not written: it is turned into a `Get` of the word it targets,
with recomputed command integrity, and succeeds only if the NVM already holds its data and data
integrity. It does no lookup. Every other access passes through the WTRC unchanged and with
unchanged timing; the revocation engine's tag filter has no WTRC.

The core stores a capability as two words, W0 at the lower and then W1 at the upper address, and
issues nothing else until W1 is answered. The WTRC keeps each request's data and data integrity in
an expect FIFO, which is written when the tag filter takes the request, and compares them with the
NVM's response:

| Word | Answer |
|------|--------|
| W0 | `AccessAck`; `d_error` if the NVM read failed, the store is not a full-word `PutFullData`, is out of sequence, or its data or data integrity differ from the NVM's. |
| W1 | If W1 and W0 both matched, W1's NVM response turns into the capability's tag write towards the meta port (ahead of any lookup); the tag filter joins a local `AccessAck` with the tag write's response, so W1 carries its error. Otherwise `AccessAck` with `d_error`, and no tag write. |

A capability store that fails leaves the tag as it was and changes nothing else. Its answer is a
bus error, never an alert: software can store anything to the NVM.

A four-state FSM tracks the capability being stored and its address, so that W1 is only verified
together with the W0 of the same capability:

| State | Meaning | Out of sequence |
|-------|---------|-----------------|
| `CapIdle`  | no capability open | a W1 |
| `CapW0`    | W0 taken, waiting for its W1 | anything but the W1 of the same capability |
| `CapW1`    | W1 taken, neither answered nor turned into a tag write yet | a W1, or any request before W1 is answered |
| `CapTagWr` | W1's tag write issued, waiting for its answer | a W1, or a W0 before W1 is answered |

A W0 taken always opens a capability, and W1's answer closes it; the next W0 may be taken in the
cycle W1 is answered.

The WTRC raises `fatal_fault` only for what the core cannot produce: a bad command or data
integrity of a capability store (checked before the WTRC recomputes the command integrity), a bad
response integrity of the NVM's answer to one (checked before the WTRC builds its own answer), a
partial capability store, and a request out of the capability sequence. In `CapW1` a request is
out of sequence as soon as it is presented: the tag filter hands its lookup to the meta port when it
is presented, so the lookup could reach the meta port before W1's tag write. Ibex cannot present
one, and `NoReqBeforeTagWr_A` asserts it.

### RMW Filter

Because tags are bit-granular, a tag write cannot be a plain TL-UL write. The RMW filter turns each
access into meta SRAM traffic with a four-state FSM:

| State | Behaviour |
|-------|-----------|
| `Passthrough`  | A read is forwarded and the tag bit is picked out of the response word. A write is turned into a `Get` of the meta word and the FSM advances to `Fill`. |
| `Fill`         | The meta word arrives. If the stored tag bit already equals the tag to be written, the read response is converted into an `AccessAck` towards the core and the FSM returns to `Passthrough`. Otherwise the word is captured, the bit is modified, and the FSM advances. |
| `WriteBackReq` | The modified word is written back with `PutFullData` and freshly computed command and data integrity. |
| `WriteBackAck` | The write response is forwarded to the core and the FSM returns to `Passthrough`. |

Skipping the write-back is the common case and keeps pressure off the shared meta SRAM: it costs one
meta SRAM read per 32-bit store, and a read plus a write only when the tag actually changes.

The filter checks the response integrity and response data integrity of every meta SRAM response
and separately reports `d_error`.

The filter holds the state of a single operation, so it takes a new request only while no
operation is unanswered, or in the cycle a read is answered. This keeps back-to-back reads at one
per cycle, at the cost of a combinational path from a meta SRAM response to the acceptance of the
next request. The meta SRAM reads and writes it issues for a write carry the requester's
`a_source`, so every answer returns to the tag filter that sent the request.

The RMW filter serves two tag filters, the core's and the revocation engine's: a `cheriot_socket_m1`
arbitrates their meta ports, carrying the tag and bit select sideband, onto the single RMW filter,
so every tag update of the subsystem goes through one read-modify-write.

### Revocation Engine

A write of 1 to `TBRE_START` starts a sweep over `TBRE_NUM_CAPS_SHADOWED` capabilities from
`TBRE_BASE_ADDR_SHADOWED`, if `TBRE_NUM_CAPS_SHADOWED` is not zero, `TBRE_BASE_ADDR_SHADOWED` lies
in a tagged region (`MainSramBaseAddr` up to `MainSramTopAddr`, or `NvmBaseAddr` up to
`NvmTopAddr`), and the subsystem is in CHERIoT mode (a strict
`MuBi4True` on `cheriot_ena_i`). Any other start is ignored and leaves `TBRE_STATUS.busy` and
`TBRE_REGWEN` unchanged and sets `TBRE_STATUS.start_err`, which stays set until software writes 1 to
it.
While the engine is active, from the cycle after a taken start until every capability of the sweep
is resolved, `TBRE_REGWEN` is low and locks the three registers; `TBRE_STATUS.busy` follows one
cycle later. The register interface takes a request at most every other cycle, so a read issued
right after a start already sees the sweep in both. When the engine stops being active, the
`tbre_done` interrupt is raised.

`TBRE_BASE_ADDR_SHADOWED` and `TBRE_NUM_CAPS_SHADOWED` are
[shadow registers](../../../../util/reggen/README.md#shadow-registers) (`TBRE.CONFIG.SHADOW`):
software writes each value twice, and only a second write that matches the first updates the
register. A mismatching second write leaves the register unchanged, sets
`RECOV_ERR_CODE.shadow_update_err` and raises `recov_ctrl_update_err`; a difference between the two
stored copies of a register sets `FATAL_ERR_CODE.shadow_storage_err` and raises `fatal_fault`. The
shadow copies of the two registers are reset by `rst_shadowed_ni`, separately from `rst_ni`.

`TBRE_EPOCH`: bit 0 is set while the engine is active, in the same cycle as `TBRE_REGWEN` is low,
and bits 31:1 count the sweeps that ended without an error, incremented in the cycle bit 0 clears,
so the epoch goes straight from the odd value to the next even one. A sweep during which any error
sets `TBRE_STATUS.sweep_err` is not counted, so the epoch returns to the even value it had before
that start: software that releases memory once the epoch shows a completed sweep never does so on a
sweep that may have left a revoked capability tagged.
Ignored starts and starts written while the engine is active leave the epoch unchanged.

The engine reads both words of every capability with the capability-load hint, through a TRVK
filter of its own and a tag filter of its own, over `tbre_tl_h`. Up to two words are in flight,
each read with a source ID of its own. The TRVK filter only sees these reads: a socket merges its
downstream port with the engine's tag clears in front of the tag filter. The TRVK filter
applies the load barrier: a tagged capability that is not a sealing capability and whose base has
its revocation bit set is revoked, and so is one whose bitmap lookup fails. For every revoked
capability the engine clears the tag through its tag filter, which never forwards a write to
`tbre_tl_h`: the engine does not modify memory data.

The core may write a capability while the engine resolves it. The subsystem watches every write the
core presents on `cored_tl_d`, and every write it accepted there until the write is answered, as the
data of an accepted write may still be on its way to memory. It compares them with the capabilities
the engine has in flight, at capability granularity; a clear for a capability the core wrote in the
meantime would remove the tag of what the core wrote. The watch starts when the engine presents the
read of the capability's lower word, and a capability written from then on until its clear is
presented is not cleared.
From the presentation of the clear until it reaches the RMW filter, a core write to the same
capability marks the clear stale, and the RMW filter then only reads the tag word instead of
clearing the tag. Once the clear is at the RMW filter, the socket in front of the RMW filter holds
it there, so no core write reaches the RMW filter before it. Writes of other crossbar hosts, such as
the debug module's system bus access, are not watched.

A sweep that would reach past the top of its region ends there: the engine sweeps
`min(TBRE_NUM_CAPS_SHADOWED, (top - TBRE_BASE_ADDR_SHADOWED) / 8)` capabilities, with `top` the
`MainSramTopAddr` or `NvmTopAddr` of the region `TBRE_BASE_ADDR_SHADOWED` lies in, and
`TBRE_NUM_CAPS_SHADOWED` keeps the value software wrote. A sweep therefore never leaves the tagged
region it starts in. The engine works from a copy of the start address and of this capability count
made when the start is taken, not from the registers.


### Access Checkers

Each of the four requesters passes an access checker parameterized with the region it owns. An
access is forwarded only if all of the following hold:

- `cheriot_ena_i` is `MuBi4True`.
- The address is inside the allowable region for the requester.
- The address is word-aligned and the access is a full 32-bit word.
- The opcode is `Get` or `PutFullData`.

Everything else is steered to a `tlul_err_resp` instance and answered with a TL-UL error. In
particular, any `cheriot_ena_i` value other than a strict `MuBi4True` - including a strict
`MuBi4False` - makes the entire meta SRAM inaccessible from all four ports.

### Arbitration

A `tlul_socket_m1` arbitrates the four checked streams onto `meta_sram_tl`. Arbitration sits behind
the checkers, on transactions that are already integrity-protected end to end.

## System Bus Access

The debug module's system bus access (SBA) port is a crossbar host of its own and does not pass through the tag filter, so none of the datapath above applies to it.
SBA remains available in CHERIoT mode if the life cycle state allows debug, but:

- reads and writes go straight to memory without any CHERIoT checks.
- writes do not clear the capability tag of the location they overwrite.

Debug accesses in CHERIoT-mode ***MUST*** therefore be performed through Ibex and not through SBA.

## Lockstep

`cheriot_mem_sys` keeps the CSRs, the interrupt and the alert senders; all other logic is in
`cheriot_mem_sys_core`. With the `SecLockstep` parameter set (the default),
`cheriot_mem_sys_lockstep` runs a second copy of `cheriot_mem_sys_core` `LockstepOffset` cycles (one
by default) behind the main copy, the same scheme as the Ibex lockstep:

- The inputs of the main copy reach the second copy through `LockstepOffset` flops, except the sweep
  configuration (`TBRE_BASE_ADDR_SHADOWED`, `TBRE_NUM_CAPS_SHADOWED`) and the CHERIoT mode enable.
  The second copy reads the sweep configuration from the registers when its delayed start arrives,
  so each copy samples it on a different clock edge and a transient on these nets reaches only one
  copy. `TBRE_REGWEN` keeps the registers unchanged in between.
- The second copy has its own CHERIoT mode enable, `cheriot_ena_shadow_i`, which arrives one cycle
  after `cheriot_ena_i` and passes `LockstepOffset - 1` flops. Each copy of `cheriot_mem_sys_core`
  receives its enable itself, with one buffered copy for each of its seven consumers.
- While `cheriot_ena_cmp_i` is any value other than `MuBi4False`, the enables of the main and the
  second copy must be valid and equal. `cheriot_ena_cmp_i` passes `LockstepOffset - 1` flops as
  well, so it turns the comparison on only after the second copy's enable has settled. It also turns
  the comparison off only `LockstepOffset - 1` cycles after it changes, so it must turn off at least
  that long before `cheriot_ena_i` changes; the mode switch turns it off two cycles before, which
  limits `LockstepOffset` to 3.
- The outputs of the main copy other than its alert are delayed by `LockstepOffset + 1` cycles and
  compared with the registered outputs of the second copy. All bits of these outputs are compared,
  including the payload of TL-UL channels that are not valid.
- After reset, the second copy leaves reset `LockstepOffset` cycles after the main copy, and the
  comparison starts one cycle later. In scan mode, `scan_rst_ni` resets the second copy.
- An output mismatch, an enable mismatch, a fatal error of the second copy, or a fault of the
  reset counter (for `LockstepOffset > 1`) raises `fatal_fault`.

Only the main copy drives the ports, so the lockstep adds no latency.

The lockstep detects faults; it does not correct them:

- A fault is flagged `LockstepOffset + 1` cycles after the main copy produced the wrong output,
  which has left the subsystem by then.
- What both copies share is not covered: the CSRs, the clock, the reset, the comparators, the
  interrupt and the alert senders. For the sweep configuration, `TBRE.CONFIG.SHADOW` protects the
  stored registers, and each copy reads them in the cycle its own start is taken, into its own copy
  for the sweep, so only a fault on the read-out that lasts from one read to the other reaches both
  copies; `TBRE_START` remains shared.
- A fault that changes no output raises no alert, and no output is compared before the comparison
  starts after reset.

Setting `SecLockstep` to 0 removes the second copy and the enable comparison, and with them
`LOGIC.SHADOW` and the protection that `BUS.INTEGRITY` and the unencoded FIFO pointers rely on;
`cheriot_ena_shadow_i` and `cheriot_ena_cmp_i` are then unused. `SecLockstep` and `LockstepOffset`
are top-level parameters.

## Error Handling

The subsystem distinguishes a denied access from a fault:

| Cause | Result |
|-------|--------|
| Any meta SRAM access while in ePMP mode | TL-UL error response, merged into `d_error` towards the core |
| Access outside the region owned by the requesting port | TL-UL error response |
| `PutPartialData` to the meta SRAM | TL-UL error response |
| Device error on the tag path | Read-modify-write aborted, `d_error` towards the core, and `fatal_fault` alert |
| Integrity fault on a meta SRAM response (`rsp_intg` or `data_intg`) | `fatal_fault` alert |
| Integrity fault on the CSR interface | `FATAL_ERR_CODE.reg_intg` and `fatal_fault` alert |
| The enables of the main and the second copy differ, or one is not a valid `mubi4_t` value, while `cheriot_ena_cmp_i` is not `MuBi4False` | `fatal_fault` alert |
| Second write of a shadow register update that does not match the first | Register unchanged, `RECOV_ERR_CODE.shadow_update_err`, and `recov_ctrl_update_err` alert |
| Storage error of a shadow register (its two copies differ) | `FATAL_ERR_CODE.shadow_storage_err` and `fatal_fault` alert |
| Core data request with an invalid encoding of the capability tag (`cored_tag_h2d_i`) | Tag read as clear (a store clears the tag, a load returns untagged), and `fatal_fault` alert |
| Capability store to the NVM that does not match the NVM contents, or whose NVM read fails | `d_error` towards the core, tag unchanged |
| Capability store to the NVM with a bad command or data integrity, a bad NVM response integrity, not a full-word `PutFullData`, or out of the W0-W1 sequence | `d_error` towards the core, tag unchanged, and `fatal_fault` alert |
| Any other request out of the W0-W1 sequence of a capability store to the NVM | `fatal_fault` alert |
| Error response to a read of the revocation engine | Word not cleared, `TBRE_STATUS.sweep_err` |
| Any other error, or an integrity fault, on a response to the revocation engine | `TBRE_STATUS.sweep_err` and `fatal_fault` alert |
| Error, integrity fault or malformed response on a revocation engine bitmap lookup | Capability counted as revoked, `TBRE_STATUS.sweep_err` and `fatal_fault` alert |
| RMW filter fault while the revocation engine is active | `TBRE_STATUS.sweep_err` and `fatal_fault` alert |
| Lockstep mismatch, a fatal error of the second copy, or a fault of its reset counter | `fatal_fault` alert |

The first three, and a capability store to the NVM that does not match or whose NVM read fails,
are reachable by software and surface as a bus fault in the core, and an error response to a read
of the revocation engine, e.g. of a read-protected NVM page, only fails the sweep; none of them
raises an alert. A mismatching shadow register update is reachable by software too and raises only
the recoverable alert. The others latch the fatal alert until reset; a sweep that could not be
completed correctly must not look successful. A shadow register storage error does not stop the
revocation engine: a sweep started after it runs on the committed value, which may be the corrupted
one, and the subsystem relies on the escalation of `fatal_fault`, as for a lockstep mismatch.


## Timing

All internal sockets and the socket towards the meta SRAM are instantiated with zero-depth FIFOs, so
a request propagates combinationally from `cored_tl_d` through the tag filter, the
`cheriot_socket_m1` in front of the RMW filter, the RMW filter, access checker and arbiter to
`meta_sram_tl`, and the response propagates back the same way. The revocation engine's tag filter
joins the same path at the `cheriot_socket_m1`, and its TRVK filter reaches `meta_sram_tl` through
its own access checker. This keeps the latency overhead of CHERIoT mode at zero cycles for reads,
but places the meta SRAM path on the critical path.

The design provisions optional pipeline cuts in front of the access checkers to break that path, at
the cost of two extra cycles per meta SRAM access. They are not implemented yet.

A capability store to the NVM takes longer than one to the SRAM: W1's tag write is only issued once
W1's NVM read has returned, instead of in parallel with the data write, so W1 is answered one NVM
read latency later.

## Block Interfaces

The blocks exchange memory transactions over TL-UL. A transfer takes place when valid and ready
are both high. The sweep request has a separate valid/ready handshake. Tags, bit selects and
core write addresses travel on sideband signals. See [Reset](#reset) for the reset domains.

### TRVK Filter

The TRVK filter (`cheriot_trvk_tlul`) sits only on the revocation engine's read path.
It assumes that a tagged capability arrives as two consecutive, uninterrupted 32-bit read responses
of a single in-order requester. The 64-bit-aligned word comes first, then the word above.

- A request completes its input handshake once both the downstream port and the alignment FIFO
  have accepted their parts. They can do so in different cycles. The FIFO records address bit 2
  and is `NumOutstanding` entries deep, set here to two. The FIFO has no bypass. The responder
  must allow the alignment entry to become valid before returning the corresponding response
  (`AlignValidOnRsp_A`).
- The response of the aligned word is passed through. If it is tagged and has no `d_error`, its
  data is kept as the capability's address.
- The response of the upper word starts a bitmap lookup if the kept address is valid, the upper
  word is tagged, the capability is not a sealing capability, and its base lies inside the bitmap.
  The upper word's response is then held on the downstream port until the bitmap response arrives,
  and both are accepted together. The upper word is returned with its tag cleared if the bitmap
  marks its base revoked.
- At most one bitmap lookup is in flight. Its response may arrive in the same cycle as its request,
  and the filter must never see a bitmap response without a request
  (`RevbmRspOnlyWhenOutstanding_A`). The lookup request is derived from the held downstream
  response, so it stays stable only while the downstream port holds its response
  (`RevbmReqStable_A`).
- A bitmap response with `d_error`, bad response or data integrity, or that is not a full-word
  `AccessAckData` counts as revoked and is reported as an error.
- A downstream response with `d_error` carries no capability. It is neither kept nor looked up, and
  it is returned untagged.
- The heap base must be 64-bit aligned (`HeapBaseAligned_A`).

### Tag Filter Interfaces

The tag filter (`cheriot_tag_filter`) has a device port towards the requester, a host port towards
memory and a meta port towards the RMW filter.
It matches responses by position and assumes that the host and meta ports each respond in order.

- The input handshake completes when the last selected branch accepts its part. Every request
  enters the metadata FIFO. The host port takes requests that need an external response, and the
  meta port takes requests that need a lookup. Each selected branch accepts its part just once.
- The metadata FIFO holds `NumOutstanding` entries (two in each instance). The fork can issue one
  further lookup while this FIFO is full.
- The filter presents a response once it has the registered metadata entry, any required host
  response, and the meta response for a lookup or verified capability store. The join is
  combinational. The transfer waits for the requester to be ready.
- The meta response buffer has three entries and supports pass-through. It stores only the tag
  and `d_error`. It must have space whenever a response arrives (`MetaRspAlwaysAccepted_A`).
- The tag write of a verified capability store to the NVM takes the meta port ahead of any new
  lookup.
- The tag on the device port is only meaningful on read responses. It is zero on every write
  response.

### WTRC Interfaces

The WTRC (`cheriot_wtrc`) sits on the core tag filter's host port. The tag filter
indicates which requests are capability stores to NVM and when it accepts each request.
The WTRC sends verified tag writes through the tag filter's meta port.

- The requester stores a capability as W0 followed by W1 of the same capability. It must wait
  until the cycle W1 is answered before presenting the next request.
- It assumes the tag filter takes at most `NumOutstanding` requests before it answers the first
  (`ExpFifoNeverFull_A`), that the NVM answers in request order, and that every NVM response has a
  request in flight (`ExpFifoValidOnRsp_A`). Only writes are marked as capability stores
  (`CapStoreIsWrite_A`).
- Every access that is not a capability store passes through unchanged and adds no cycle, in both
  directions.
- The WTRC issues a `Get` for each capability-store word. It presents an `AccessAck` for W0 and
  for a failed W1 in the cycle the NVM responds. It regenerates response and data integrity.
  An NVM read error or a mismatch in the data or its integrity bits fails verification.
- If both words match, the WTRC offers a tag write on the meta port. It accepts the W1 read
  response when the meta port accepts this write. In the next cycle it asserts `tag_wr_o` and
  holds off further NVM responses. The tag filter joins the acknowledgement, with the saved W1
  size and source, with the tag write's response.
- `err_o` feeds `fatal_fault`. It reports command or write-data integrity errors on capability
  stores, partial capability stores, bad NVM response integrity on those reads and sequence
  violations. A data mismatch alone produces a bus error.
  `NoReqBeforeTagWr_A` forbids presenting another request in `CapW1` unless W1 completes in that
  cycle. In `CapTagWr` the WTRC checks the sequence on accepted requests.
- The sequence state and the expect FIFO are cleared by `rst_ni`.

### RMW Filter Interfaces

The RMW filter (`cheriot_rmw_filter`) has a host port towards the socket that merges the two tag
filters' meta ports, with the tag to be written and its bit select as sideband, and a device port
towards the meta SRAM.

- It handles one operation at a time. A request is taken only in `Passthrough`
  (`NoRequestDuringRmw_A`), and while no read is unanswered or in the cycle a read is answered
  (`SingleOutstandingRead_A`). It assumes the meta SRAM answers each request.
- When the read slot is available in `Passthrough`, the filter forwards a read combinationally
  and recomputes command integrity. Once the read is outstanding, the response passes through
  combinationally. The returned tag is the selected bit of the response word, or zero on `d_error`.
- A write becomes a `Get` of the meta word. If that read has `d_error` or the tag is already
  correct, the write is answered in the cycle the read returns, with the read's error status.
  Otherwise the word is written back from the next cycle with a `PutFullData` that carries the
  request's `a_source`, and the write's response is forwarded.
- On each accepted meta SRAM response, `d_error`, a response integrity error or a data integrity
  error raises `fatal_fault` and fails any sweep in progress.
- Its state is cleared by `rst_ni`. An operation in flight at reset is dropped.

### Access Checker Interfaces

Each access checker (`cheriot_access_check`) has a host port towards its requester and a device
port towards the meta SRAM socket.

- The checker forwards an allowed access combinationally when the destination is available.
  It passes the response back without buffering. The downstream device must return responses
  in order if the requester requires that ordering.
- A refused access is answered by the checker's own error responder with `d_error`, one cycle after
  it is taken at the earliest. The error responder takes one refused access at a time.
- Allowed and refused accesses cannot be in flight together. The checker waits for the previous
  destination to drain before switching. Its counter is sized for 256 outstanding transactions
  with eight source bits. The four-way socket reserves two bits, leaving at most 64 distinct
  forwarded source IDs per input. Individual requesters can have lower limits.
- The check, including `cheriot_ena_i`, is combinational on the presented request. A change of
  `cheriot_ena_i` does not affect accesses already forwarded.
- The error responder is cleared by `rst_ni`.

### Socket Interfaces

Three M:1 sockets merge requesters. In `cheriot_mem_sys_core`, a `cheriot_socket_m1` merges the meta
ports of the core's and the revocation engine's tag filters onto the RMW filter, and a
`tlul_socket_m1` merges the four checked streams onto `meta_sram_tl`. Inside `cheriot_tbre`, a
second `cheriot_socket_m1` merges the TRVK filter's reads and the engine's tag clears in front of
the engine's tag filter. A `cheriot_socket_m1` carries the tag and bit select with each request and
the tag with each response.

- All three are built without FIFOs, so they add no cycle in either direction.
- Requests are arbitrated round-robin, one per cycle. Each request leaves with the requester's
  index in the low bits of `a_source`, and its response is returned to that requester by those bits.
  A requester must therefore leave the top bits of its `a_source` zero.
- The revocation engine is requester 1 of the core's `cheriot_socket_m1`, which the tag clear squash
  relies on to recognise the engine's tag clear at the RMW filter.
- `rst_ni` clears the round-robin arbitration mask. The arbiter retains its selection while
  the destination stalls.

### Revocation Engine Interfaces

The revocation engine (`cheriot_tbre`) takes a sweep from `cheriot_mem_sys_core` with a valid/ready
handshake, reads memory over `tbre_tl_h` through its own TRVK filter and tag filter, looks up the
revocation bitmap through its own access checker, and clears tags with writes to its tag filter,
which turns them into tag writes on its meta port.

- The subsystem latches the start address and word count and holds them stable until the engine
  accepts the sweep (`TbreReqStable_A`). The count must be nonzero (`TbreReqNonZero_A`).
  The engine can offer its first read as soon as the sweep is presented. It accepts the sweep
  once both the final read and its address FIFO entry have been accepted. The subsystem reports
  busy while the sweep request is pending or the mover is busy.
- The mover issues up to one full-word read per cycle. With `MaxInflight` (two) words in flight
  it stops issuing reads. A word remains in flight until the mover retires it without a clear
  or receives the clear acknowledgement. Read and clear source counters advance independently
  across sweeps. The internal socket distinguishes the two streams.
- It always accepts read responses, into a buffer that holds one for every word in flight, and
  always accepts the answers to its clears. A read response is registered before it is used, so a
  clear can first appear one cycle after the upper word response.
- The mover can offer a clear when the lower word was tagged, the upper word returned untagged,
  neither word had a read error, and the capability has not been marked stale. The clear is a
  `PutFullData` to the upper word with the tag sideband clear. Its data never reaches memory.
  Once presented, the clear stays stable. A subsequent conflicting core write detected before
  the clear reaches the RMW filter can turn the clear into a metadata read.
- The engine checks up to three core write addresses per cycle (`NumSnoop`). These are the write
  currently presented and up to two previously accepted writes awaiting responses. Comparisons
  use the capability address.
- A well-formed read response with valid integrity and `d_error` fails the sweep and leaves
  that capability's tag untouched. A bad opcode, size or integrity on either response stream,
  a clear response with `d_error`, or a bitmap lookup error fails the sweep and raises
  `fatal_fault`.
- `rst_ni` clears the mover state and both source counters.

### Reset

- `rst_ni` clears transaction state and discards pending responses. The subsystem assumes that
  its hosts and devices reset with it so that no response arrives for an earlier request.
  Reset does not undo writes already accepted by memory.
- `rst_shadowed_ni` resets the shadow storage of `TBRE_BASE_ADDR_SHADOWED` and
  `TBRE_NUM_CAPS_SHADOWED`. The committed values use `rst_ni`. Register access waits for the
  register block to observe release of both resets.
- In normal lockstep operation, the second copy leaves reset `LockstepOffset` cycles after the main
  copy, as described in [Lockstep](#lockstep).
