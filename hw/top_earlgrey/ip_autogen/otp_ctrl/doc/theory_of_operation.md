# Theory of Operation

Conceptually speaking, the OTP functionality is at a high level split into "front-end" and "back-end".
The "front-end" contains the logical partitions that feed the hardware and software consumer interfaces of the system.
The "back-end" represents the programming interface used by hardware and software components to stage the upcoming values.
The diagram below illustrates this behavioral model.

![OTP Controller Block Diagram](otp_ctrl_behavioral_model.svg)

Note that the front-end contains both buffered and unbuffered partitions.
Buffered partitions are sensed once per power cycle and their contents are stored in registers, whereas unbuffered partitions are read on-demand.
The former are typically partitions that contain data like hardware configuration bits, key material and the life cycle state that need to be always available to the hardware, whereas the latter are large partitions that are accessed infrequently, such as the software configurations.
Values that are programmed into a buffered partition via the programming interface (coupled with read verification) are merely "staged", and do not take effect until the next power cycle.

The sections below describe the operation of various pieces of the OTP controller and how it supports the described functionality.

## Logical Partitions

The OTP is logically separated into partitions that represent different functions.
This means the isolation is virtual and maintained by the OTP controller instead of the underlying OTP IP.

Within each logical partition, there are specific enforceable properties

- Confidentiality via secret partitions
  - This controls whether a particular partition contains secret data.
  - If secret, a partition is not readable by software once locked, and is scrambled in storage.
- Read lockability
  - This controls whether a particular partition disables software readability for later stage software.
  - Some partitions can be locked statically (by computing and storing an associated digest in OTP), others can be read locked at runtime via CSRs.
- Write lockability
  - This controls whether a partition is locked and prevented from future updates.
  - Most partitions are locked permanently by storing a digest alongside the data, which is used later for integrity verification.
  - Some SW partitions have no digest and are instead write-locked via CSRs so that they remain updatable in the field until locked by SW.
- Integrity Verification
  - Once a partition is write-locked by calculating and writing a non-zero [digest](#locking-a-partition) to it, it can undergo periodic verification (time-scale configurable by software).
This verification takes two forms, partition integrity checks, and storage consistency checks.
- Zeroizability
  - This controls whether a particular partition can be subject to zeroization in line with FIPS and [OCP L.O.C.K.](https://www.opencompute.org/documents/ocp-l-o-c-k-0-8-1-pdf-1) requirements.
  - A zeroized partition has all its fuses (including the digest field) blown. The macro interface backend also zeroizes the redundant ECC bits of each partition word.

Since the OTP is memory-like in nature (it only outputs a certain number of bits per address location), some of the logical partitions are buffered in registers for instantaneous and parallel access by hardware.
This is a critical point, since after power-up, these particular OTP contents are stored in flip flops and sourced to the system.
I.e., buffered partitions are **NOT** directly sourced from the OTP macro itself.
Thus the security of both volatile (OTP controller) and non-volatile (OTP IP) storage becomes important.

### Partition Listing and Description

The OTP controller for this OpenTitan top-level contains the logical partitions shown below.

{{#include otp_ctrl_partitions.md}}

Generally speaking, the production life cycle of a device is split into 5 stages "Manufacturing" -> "Calibration and Testing" -> "Provisioning" -> "Mission" -> "RMA".
OTP values are usually programmed during "Calibration and Testing", "Provisioning" and "RMA" stages, as explained below.
A detailed listing of all the items and the corresponding memory map can be found in the [Programmer's Guide](programmers_guide.md).

### Calibration and Test

During this stage, the device is tested for functionality and calibrated to ensure uniformity.
The calibration can focus on a number of things, but usually is centered around adjusting clock, voltage and timing sources to remove process variation.
These calibration values are programmed into the CREATOR_SW_CFG partition, as they are non-secret values meant to be read out by software and programmed into respective peripherals.

Early on during this stage, the various tokens are also programmed into the secret partitions and harvested by the silicon creator.

### Provisioning

During this stage, the device is provisioned with the final firmware and a "unique" seed or identity.
The secret partitions are populated with root secrets and keys that are critical to establishing the device identity.

As part of injecting the final firmware, the stock-keeping-unit-specific hardware and software configurations are also programmed.

### Life Cycle Partition

The life cycle partition is active throughout all stages and hence it is the **ONLY** partition that cannot be locked.
After the device finishes provisioning and goes into production, it must retain the ability to transition back to RMA in case of unexpected failures.

In order to support this transition, the [life cycle state](../../../../ip/lc_ctrl/README.md) and counters must always be update-able.

## Locking a Partition

Write access to a partition can be permanently locked when software determines it will no longer make any updates to that partition.
To lock, an integrity constant is calculated and programmed alongside the other data of that partition.
The size of that integrity constant depends on the partition size granule, and is either 32bit or 64bit.
The memory map detailing these can be found in the [Programmer's Guide](programmers_guide.md#direct-access-memory-map).

Once the "integrity digest" is non-zero, no further updates are allowed.
If the partition is secret, software is in addition no longer able to read its contents (see [Secret vs Non-Secret Partitions](#secret-vs-non-secret-partitions)).

In hardware partitions, the digest itself is **ALWAYS** readable.
In partitions where read access is controlled by a READ_LOCK CSR the digest is only readable if that CSR is set.
This gives software an opportunity to confirm that the locking operation has proceeded correctly, and if not, scrap the part immediately.

Partitions with a WRITE_LOCK CSR have no digest and cannot be locked permanently.
Write access to them is locked via that CSR until the next reset.

Calculation of the integrity digest depends on whether the partition requires periodic background verification.

### Vendor Test Partition

The vendor test partition is intended to be used for OTP programming smoke checks during the manufacturing flow.
The silicon creator may implement these checks inside the proprietary version of the `otp_macro` backend.
Whether such checks are available depends on the [macro interface backend](#macro-interface-and-backends) of this top.
This partition behaves like any other SW partition, with the exception that ECC uncorrectable errors will not lead to fatal errors / alerts as they do in all other partitions.
This is due to the nature of the OTP programming smoke checks, which may leave certain OTP words in a state inconsistent with the ECC polynomial employed upon OTP readout.

### Software Configuration Partitions

The software configuration partitions are used as non-volatile storage for flags, configuration and calibration data.
As such, the contents of this partition are usually consumed once as part of code execution, or moved to another storage compartment somewhere in the design.
For example, the clock calibration values and the LDO calibration values are programmed to the analog sensor top (AST) at startup.

As such, it is not necessary to check periodically at the OTP source.
Instead, software can simply check as part of secure boot and take other measures when these values are programmed into peripherals.

For this partition it is thus the responsibility of software to calculate the integrity digest and program it into the OTP.
It is also reasonable to shadow (parts of) this partition in main memory, and there is not an immediate impact from OTP contents to hardware.

### Hardware Configuration and Secret Partitions

The hardware and secret partitions directly affect downstream hardware.
The contents must go through periodic integrity checks and therefore the stored digest is calculated by hardware when software provides the intent to lock (as opposed to the software partitions where the digest has to be calculated by software).

### Life Cycle Partition

The life cycle partition cannot be locked and will therefore not contain a stored digest.
Note however that only the life cycle controller has access to this partition, i.e., the Direct Access Interface (DAI) cannot read nor write from/to the life cycle partition.

## Zeroizing a Partition

When a partition is configured as zeroizable, software can zeroize each word in a partition individually through the Direct-Access Interface (DAI).
In order to efficiently identify already (or in the process of being) zeroized partitions, they are equipped with a dedicated 64-bit zeroization marker field that is inserted at the end of every zeroizable partition (see [Zeroization Detection](#zeroization-detection)).
These marker fields can be inspected in the memory as part of the [Programmer's Guide](programmers_guide.md#direct-access-memory-map).
The zeroization flow needs to be supported by the macro interface backend with a dedicated `Zeroize` command.
Zeroizing a word in a partition is semantically different from an ordinary write request due to its side-effects related to background checks and ECC handling of subsequent reads.
Furthermore, as software needs to verify for each word that it was successfully zeroized, the backend has to return the zeroized word back to the OTP controller which will further process it before releasing it to software for inspection.
Note that every word in a zeroizable partition is always erasable, whereas writes to locked partitions or the digest field in hardware partitions are not permitted.

Zeroizing a partition affects its behavior during initialization and with respect to consistency and integrity checks (see [Partition Checks](#partition-checks) and [Design Details](#design-details)) .

Note that all partition types except the `LIFE_CYCLE` partition can be configured as zeroizable.

### Zeroization Detection

There are two distinct cases when the OTP controller performs a zeroization detection by counting the number of set bits in a word and comparing the resulting value against predefined thresholds that account for potentially stuck-at-0 bits.

  1. _Initialization_: As explained in [Checks on Zeroized Partitions](#checks-on-zeroized-partitions) the periodic consistency and integrity checks need to be disabled for a zeroized partition.
  Furthermore when reading out the content of buffered partitions, the ECC checks need to be disabled as well.
  This means that the zeroization marker field has to be checked first before performing the remaining initialization steps.
  A partition is said to be in a zeroized state if and only if the number of set bits in the zeroization marker is greater or equal the macro-specific value `ZeroizationValidBound`.
  This bound should include a margin that accounts for defects where certain fuse bits are perpetually stuck at 0.
  2. _During Zeroization_: For compliance with OCP L.O.C.K., software needs to verify whether a word has been successfully zeroized.
  In order to avoid releasing scrambled data to software in case of an error, the DAI releases the number of set bits in a zeroized word.
  If a zeroized word does not meet the criterion, then firmware should continue erasing the remaining parts of a partition and retry the faulty erasure at a later point.
  Software should trigger an escalation if repeated zeroizations fall below the `ZeroizationValidBound`.
  The `ZeroizationValidBound` should be chosen such that the probability that a scrambled word is accidentally recognized as zeroized is as small as possible while still accounting for potentially stuck-at-0 bits.

## Secret vs Non-Secret Partitions

Non-secret OTP partitions hold data that can be public; or data that has no impact on security.
For example, the current value of lock bits or clock calibration values.
These values are stored in OTP as plaintext.

Secret partitions contain data that are critical to security, for example NVM scrambling keys, device root secret and unlock tokens.
These values are stored scrambled in OTP, and are descrambled upon read.
The currently employed cipher is PRESENT, as it lends itself well to iterative decomposition, and it is a proven lightweight block cipher (see also [PRESENT Scrambling Primitive](../../../../ip/prim/doc/prim_present.md).
The usage of a block cipher however implies that the secret partitions can only be written in 64bit chunks.

Further, the contents of a particular secret partition are not readable by software once locked (other than the digest which must be always readable); while non-secret partitions are always readable unless read accessibility is explicitly removed by software.

Unfortunately, secret partitions must utilize a global netlist key for the scrambling operation, as there is no other non-volatile storage to store a unique key.

## Partition Checks

### Integrity

Once the appropriate partitions have been locked, the hardware integrity checker employs two integrity checks to verify the content of the volatile buffer registers:

1. All buffered partitions have additional ECC protection (8bit ECC for each 64bit block) that is concurrently monitored.
2. The digest of the partition is recomputed at semi-random intervals and compared to the digest stored alongside the partition.

The purpose of this check is NOT to check between the storage flops and the OTP, but whether the buffer register contents remain consistent with the calculated digest.
This verification is primarily concerned with whether the storage flops have experienced fault attacks.
This check applies to only the HW_CFG* and SECRET* partitions.
If a failure is encountered, the OTP controller will send out a `fatal_check_error` alert and reset all of its hardware outputs to their defaults.

### Storage Consistency

This verification ensures the value stored in the buffer registers remain consistent with those in the OTP.
This process re-reads the OTP at semi-random intervals and confirms the value read is the same as the value stored.
Note, given there are integrity checks in parallel, it is not necessary for some partitions to check ALL read contents for consistency.
If there is an integrity digest, only the digest needs to be read; otherwise, all values must be read.


This check applies to LIFE_CYCLE, HW_CFG* and SECRET* partitions.
If a failure is encountered, the OTP controller will send out a `fatal_check_error` alert and reset all of its hardware outputs to their defaults.

Note that checks applied to life cycle could cause a failure if life cycle is updated, because life cycle is the only partition that may contain live updates.
The controller hence detects this condition based on the `lc_check_byp_en_i` signal coming from the life cycle controller, and pauses background checks on this partition in order to prevent false positives.

### Secret Partition Integrity Checks

Since the secret partitions are stored scrambled, this also implies the integrity digest is calculated over the scrambled form.
In order to balance the amount of buffer registers needed, only the decrypted form of the secret partitions is held in buffer registers.
Hardware calculates the digest by re-scrambling the data before passing it through the digest.

### Checks on Zeroized Partitions

The OTP controller detects the first successful zeroization of a word in a partition and disables any further periodic or manually triggered consistency checks.
The integrity checks can proceed as they only act on already buffered data.
After the OTP controller is reset both integrity and consistency checks are disabled for partitions that are marked as zeroized by way of the zeroization marker field.
This includes the initial integrity check that is performed during the initialization procedure.

## Power-up and Sense

The OTP controller partition storage must output a specified safe default (it is not always 0 like a blank OTP) upon reset release.
This default output must remain until the OTP controller completes all checks.

The OTP controller reads from the OTP IP.
If the reads pass OTP IP internal checks (for example ECC or redundancy), the partition storage is updated; however the output is still held at the default state via an output mux.
After all read is complete, the OTP controller performs integrity checks on the HW_CFG* and SECRET* partitions.
If a partition fails the integrity checks at this point it would signal an initialization error in the status CSR and abort further initialization.

After all integrity checks are complete, the OTP controller releases the output gating and marks outputs as valid.
However, any partition marked with "error" continues to hold its output in the default state.

Once the above steps are complete, the partition storage in buffered registers is not updated again (except for updates to the life cycle partition through the life cycle interface).
I.e., values programmed to OTP via the programming interface will not be visible in buffered registers until after the next power cycle.

At this point, outputs of the partition storage are NOT expected to change unless a periodic check suddenly fails.
When this failure occurs, all outputs are reverted to their default state, and an alert is immediately triggered to the alert handler.
For timing purposes, OTP outputs can be treated as semi-static, as this error event should be rare and exceptional.


## Partition Defaults

Partition defaults are context specific.
For example, a hardware configuration item that locks down specific access should default to "no access".
This ensures that a glitch attack on the OTP cannot easily revert the design to an insecure state.

This hence suggests that when an OTP is all 0's and all 1's, it should, whenever possible, reflect an invalid or inert state in the encoding space of the affected item.
This also implies the reset state of consuming agents (for example key manager and life cycle), should default to invalid / inert state as well.


## Program and Read Ports

As shown previously, the OTP is split into a front and back end.
The back-end interface is primarily used to update OTP contents, and read back for debug and verification purposes.
Despite being a separate functional access port from the logical partitions, the program and read ports are subjected to the same access controls.

When a partition is write-locked, programming accesses are disallowed.
If the partition is secret, read accesses by the back-end interface are also disallowed (except for the digest which must always be readable).
Software can also disable any read accesses to the software configuration partitions via CSR settings to prevent later stage software from reading any content.

The exception to the above is the life cycle partition.
The life cycle controller interface also acts as a "back-end" interface that always has programming access to ensure life cycle state can be advanced.

Note, the program and read ports can conflict with ongoing background storage checks, and the OTP controller arbitrates between these two sides.
An in-progress operation will always be completed.
Afterwards, or when two requests arrive at the same time, the priority is life cycle > programming interface > on-demand read accesses via CSR windows > background checks.


## Programming the OTP

The OTP controller has two programming paths:

1. a functional programming path through software (the program port),
2. Life cycle programming path through hardware.

The functional interface is used to update all partitions except for life cycle.
As mentioned previously, any updates made during the current power cycle are **NOT** reflected in the buffered partitions until the next reboot.

The life cycle interface is used to update the life cycle state and transition counter only.
The commands are issued from the [life cycle controller](../../../../ip/lc_ctrl/README.md), and similarly, successful or failed indications are also sent back to the life cycle controller.
Similar to the functional interface, the life cycle controller allows only one update per power cycle, and after a requested transition reverts to an inert state until reboot.

For more details on how the software programs the OTP, please refer to the [Programmer's Guide](programmers_guide.md).


## Design Details

### Block Diagram

The following is a high-level block diagram of the OTP controller that illustrates everything that has been discussed.

![OTP Controller Block Diagram](otp_ctrl_blockdiag.svg)

Each partition has its [own controller FSM](#partition-controllers) that interacts with the [macro interface](#macro-interface-and-backends) and the [scrambling datapath](#scrambling-datapath) to fulfil its tasks.
The partitions expose the address ranges and access control information to the Direct Access Interface (DAI) in order to block accesses that go to locked address ranges.
Further, the only two blocks that have (conditional) write access to the OTP are the DAI and the Life Cycle Interface (LCI) blocks.
The partitions can only issue read transactions to the backend.
Note that the access ranges of the DAI and the LCI are mutually exclusive.
I.e., the DAI cannot read from nor write to the life cycle partition.
The LCI cannot read the OTP, but is allowed to write to the life cycle partition.

The CSR node on the left side of this diagram connects to the DAI and the OTP partitions.
All connections from the partitions to the CSR node are read-only, and typically only carry a subset of the information available.
E.g., the secret partitions only expose their digest value via the CSRs.

The Key Derivation Interface (KDI) on the bottom right side interacts with the scrambling datapath, the EDN and the partition holding the scrambling root keys in order to derive static and ephemeral scrambling keys for NVM and SRAM scrambling.

In addition to the blocks mentioned so far, the OTP controller also contains an LFSR timer that creates pseudo-randomly distributed partition check requests, and provides pseudo random data at high bandwidth in the event of a secure erase request due to chip-wide alert escalation.
For security reasons, the LFSR is periodically reseeded with entropy coming from EDN.

### Data Allocation and Packing
#### Software View

The effective word width of an OTP IP typically depends on a couple of factors, including the redundancy scheme employed.
For this the design at hand, it is assumed that this native OTP word-width is 16bit.
For software convenience, however, these details are abstracted and the open-source OTP controller exposes the OTP storage as a linear address space of 32bit words, which is aligned with the machine word size of the Ibex processor.
Since the OTP IP employs a redundancy mechanism similar to ECC, this implies however that write operations take place at a granularity of 32bit blocks for non-secret and 64bit blocks for secret partitions (due to the scrambling).
Hence, software is responsible to appropriately pack and program items, since each 32bit location can only be programmed once.

#### Life Cycle View

Since the life cycle partition is the only partition that needs live updates in-field, proper care must be taken to properly encode data in this partition such that incremental updates are possible.
The life cycle state is hence encoded such that incremental updates to the state are always carried out at the granularity of a 16bit word.
Further, the life cycle transition counter is encoded such that each stroke consumes a full 16bit word for the same reason.

See the [life cycle controller documentation](../../../../ip/lc_ctrl/README.md) for more details on the life cycle encoding.

### Partition Controllers

In RTL, we distinguish between buffered and unbuffered partition modules.
These are parameterized, such that we can assemble the array of OTP partitions with these two modules only.
The corresponding controller FSMs are explained in more detail below.

#### Unbuffered Partition

![Unbuffered Partition FSM](otp_ctrl_unbuf_part_fsm.svg)

As shown above, the unbuffered partition module has a relatively simple controller FSM that first, if the partition is configured as zeroizable, reads out the zeroization marker.
It then proceeds to reading out the digest value (if available and without ECC checks if zeroized) of the partition upon initialization, and then basically waits for TL-UL read transactions to its corresponding window in the CSR space.

Write access through the DAI will be locked in case the digest is set to a non-zero value or for partitions with a write lock CSR.
Also, read access through the DAI and the CSR window can be locked at runtime via a CSR.
Read transactions through the CSR window will error out if they are out of bounds, or if read access is locked.

Note that unrecoverable OTP errors, ECC failures in the digest register or external escalation via `lc_escalate_en` will move the partition controller into a terminal error state.

#### Buffered Partition

![Buffered Partition FSM](otp_ctrl_buf_part_fsm.svg)

The controller FSM of the buffered partition module is more complex than the unbuffered counterpart, since it has to account for scrambling and digest calculation.

Upon initialization, if the partition is configured as zeroizable, it first reads out the zeroization marker.
It then proceeds to reading out the whole partition (without ECC checks if zeroized) and descrambles it on the fly if needed.

Then, right after the initial readout, the partition controller jumps into the first integrity check if the partition is not zeroized, which behaves somewhat differently, depending on whether the partition is digest protected (or not) and/or scrambled (or not).
If the partition is not digest protected, or if the digest has not yet been computed, the check completes right away, and the buffered values are released for hardware broadcast.
Otherwise, the partition contents in the buffer registers are re-scrambled if needed, and a digest is computed on the fly.
If the computed digest matches with the one that has been read out before, the buffered registers are released for hardware broadcast.
Otherwise, the buffered values are gated to their default, and an alert is triggered through the error handling logic.

After initialization, the integrity check (as described above) and the consistency check can be triggered by the LFSR timer mechanism on a periodic basis.

The consistency check behaves differently, depending on whether the partition is digest protected or not.
If it is, the consistency check will read out the digest stored in OTP and compare it with the value stored in the buffer register.
Otherwise, if no digest is available, the controller will read out the whole partition from OTP, and compare it to the contents stored in the buffer registers.
In case of a mismatch, the buffered values are gated to their default, and an alert is triggered through the error handling logic.

Note that in case of unrecoverable OTP errors or ECC failures in the buffer registers, the partition controller FSM is moved into a terminal error state, which locks down all access through DAI and clamps the values that are broadcast in hardware to their defaults.

External escalation via the `lc_escalate_en` signal will move the partition controller FSM into the terminal error state as well.
See the [life cycle controller documentation](../../../../ip/lc_ctrl/README.md) for more details.

### Direct Access Interface Control

![Direct Access Interface FSM](otp_ctrl_dai_fsm.svg)

Upon reset release, the DAI controller first sends an initialization command to the OTP macro.
Once the OTP macro becomes operational, an initialization request is sent to all partition controllers, which will read out and initialize the corresponding buffer registers.
The DAI then becomes operational once all partitions have initialized, and supports read, write and digest calculation commands.
More information about how to interact with the DAI through the CSRs can be found in the [Programmer's Guide](programmers_guide.md#direct-access-interface).

Read and write commands transfer either 32bit or 64bit of data from the OTP to the corresponding CSR and vice versa. The access size is determined automatically, depending on whether the partition is scrambled or not. Also, (de)scrambling is performed transparently, depending on whether the partition is scrambled or not.

Digest calculation commands read out the complete contents of a particular partition, compute a digest and write that digest value to the predefined location at the end of the partition.

Note that any unrecoverable OTP error will move the DAI into a terminal error state, where all access through the DAI will be locked.
Also, the DAI consumes the read and write access information provided by the partition controller, and if a certain read or write access is not permitted, a recoverable error will be flagged in the status / error CSRs.

Zeroization is a separate command and resembles a write followed by a read, where first the fuse bits are blown, then returned to the DAI for further processing.

### Life Cycle Interface Control

![Life Cycle Interface FSM](otp_ctrl_lci_fsm.svg)

Upon reset release the LCI FSM waits until the OTP controller has initialized and the LCI gets enabled.
Once it is in the idle state, life cycle state updates can be initiated via the life cycle interface (described in the [Hardware Interfaces](interfaces.md#state-transitions)).
The LCI controller takes the life cycle state to be programmed and writes all 16bit words to OTP.
In case of unrecoverable OTP errors, the FSM signals an error to the life cycle controller and moves into a terminal error state.

### Key Derivation Interface

![Key Derivation Interface FSM](otp_ctrl_kdi_fsm.svg)

Upon reset release the KDI FSM waits until the OTP controller has initialized and the KDI gets enabled.
Once it is in the idle state, key derivation can be requested via the [nvm](interfaces.md#interface-to-nvm-scrambler) and [sram](interfaces.md#interface-to-sram-and-otbn-scramblers) interfaces.
Based on which interface makes the request, the KDI controller will evaluate a variant of the PRESENT digest mechanism as described in more detail below.

### Scrambling Datapath

![OTP Digest Mechanism](otp_ctrl_digest_mechanism.svg)

The scrambling datapath is built around an iterative implementation of the [PRESENT lightweight cipher](../../../../ip/prim/doc/prim_present.md) that performs one round per cycle.
The datapath contains some additional multiplexing circuitry to enable the DAI, KDI and partition controllers to evaluate different functions with the same datapath.
The algorithmic steps of these functions are explained in more detail below.

#### Scrambling

As illustrated in subfigure a) in the diagram above, the standard 128bit-key PRESENT configuration with 31 rounds is used for scrambling operations.
The key used for scrambling is a global netlist constant chosen by the silicon creator, and all secret partitions are encrypted using the their own distinct netlist constant.
Note that the amount of data that is being scrambled is small (160byte = 20 x 64bit blocks) and the scrambled data remains constant.
Hence, no additional masking or diversification scheme is applied since only a very limited amount of information can be gathered by observing the scrambling operation via side-channels.

#### Digest Calculation

The integrity digests used in the [partition checks](#partition-checks) are computed using a custom [Merkle-Damgard](https://en.wikipedia.org/wiki/Merkle%E2%80%93Damg%C3%A5rd_construction) scheme, where the employed one-way compression function F is constructed by using PRESENT in a [Davies-Meyer arrangement](https://en.wikipedia.org/wiki/One-way_compression_function#Davies%E2%80%93Meyer).
This is illustrated in subfigure b).

At the beginning of the digest calculation the 64bit state is initialized with an initialization vector (IV).
Then, the data to be digested is split into 128bit chunks, each of which is used as a 128bit key input for updating the 64bit state with the compression function F.
If a chunk is not an even number of 64bit blocks, its length is aligned to a multiple of 128 bits by repeating the last block.
After the blocks have been included, there is a finalization operation that consists of another 31-round encryption pass but with a finalization constant.
Note that both the IV as well as the finalization constant are global netlist constants chosen by the silicon creator.

#### Scrambling Key Derivation

The key derivation functions for ephemeral SRAM and static NVM scrambling keys employ a similar construction as the digest calculation function.
In particular, the keys are derived by repeatedly reducing a (partially random) block of data into a 64bit block, as illustrated in subfigures c) and d).

For ephemeral SRAM scrambling keys, the data block is composed of the 128bit SRAM_DATA_KEY_SEED stored in OTP, as well as 128bit of fresh entropy fetched from the EDN.
This process is repeated twice in order to produce a 128bit key.

For static NVM scrambling keys, the data block is composed of a 128bit part of either the NVM_DATA_KEY_SEED or the NVM_ADDR_KEY_SEED stored in OTP.
These key seeds are 256bit in size, allowing to use a unique chunk of 128bit of key seed data to derive a 64bit halve of a particular scrambling key.

Note that the IV and finalization constants are distinct for SRAM and NVM data and NVM address scrambling keys.
These constants are chosen by the silicon creator prior to the tapeout.

### Access Arbitration

Access to the macro interface and the scrambling datapath are both round-robin arbitrated, where the former arbitration occurs at cycle level (i.e., individual OTP memory accesses), and the latter occurs at the level of complete transactions (i.e., full digest or encryption).
Arbitration at transaction level is implemented similarly to cycle-based arbitration, with the difference that the grant signals remain asserted until the requestor deasserts the request (thereby releasing the arbiter, which acts as a mutex in this case).
This is behavior illustrated in the example below.

```wavejson
{signal: [
  {name: 'clk_i',                  wave: 'p............'},
  {name: 'part_scrmbl_mtx_req[0]', wave: '01....0.1....'},
  {name: 'part_scrmbl_mtx_req[1]', wave: '0.1......0...'},
  {name: 'part_scrmbl_mtx_req[2]', wave: '0.1........0.'},
  {},
  {name: 'part_scrmbl_mtx_gnt[0]', wave: '01....0....1.'},
  {name: 'part_scrmbl_mtx_gnt[1]', wave: '0.....1..0...'},
  {name: 'part_scrmbl_mtx_gnt[2]', wave: '0........1.0.'},
]}
```


### Macro Interface and Backends

The OTP controller does not contain the OTP storage itself.
Instead, it issues commands via a generalized open-source macro interface (`otp_macro_o` / `otp_macro_i`) to a separate backend that provides the non-volatile storage.
Two backends implement this interface.

![OTP Macro Backends](otp_ctrl_macro_backends.svg)

- [`otp_macro`](../../../../ip/otp_macro/README.md) wraps a dedicated OTP macro.
  It is either a proprietary, technology-specific OTP IP or a generic simulation and FPGA emulation model.
  All vendor-specific test and DFT functionality lives in `otp_macro`, for example its TL-UL test interface, the vendor test signals from the life cycle controller, power sequencing and observability signals.
  The TL-UL test interface of `otp_macro` is gated with the life cycle qualification signal `lc_dft_en`, which is only ON in the TEST_UNLOCKED* and RMA life cycle states.
  Otherwise, test access via this interface is locked down.
- [`rram_ctrl`](../../../../ip/rram_ctrl/doc/theory_of_operation.md#otp-hardware-plug) emulates the OTP macro in a reserved OTP region of the RRAM.
  The `rram_ctrl_otp` submodule implements the macro interface and emulates the one-time-programmable semantics on top of the RRAM.
  This backend does not provide any OTP-specific test or DFT functionality.

{{#include otp_ctrl_macro_backend.md}}

The OTP controller behaves identically with both backends.
Any OTP redundancy mechanism like per-word ECC is handled inside the backend, which means that the word width exposed by the macro interface is the effective word width.

#### Generalized Open-source Interface

The macro interface is defined in `otp_ctrl_macro_pkg`, which is generated together with the OTP controller.
It uses the following parameters.

Parameter        | Value                           | Description
-----------------|---------------------------------|---------------
`OtpWidth`       | Set by the memory map           | Native OTP word width in bits.
`OtpDepth`       | Set by the memory map           | Number of native OTP words.
`OtpCmdWidth`    | 7                               | Width of the OTP command.
`OtpErrWidth`    | 3                               | Width of the error code.
`OtpSizeWidth`   | 2                               | Width of the size field.
`OtpAddrWidth`   | `$clog2(OtpDepth)`              | Width of the native OTP word address.
`OtpIfWidth`     | 2^`OtpSizeWidth` * `OtpWidth`   | Data interface width.

The interface is a simple command interface with a ready / valid handshake that makes it possible to introduce back pressure if the backend is not able to accept a command due to an ongoing operation.

In order to facilitate the scrambling and digest operations, the data width has been sized such that data blocks up to the PRESENT block size (64bit) can be transferred across the interface.
The actual size of a transfer is set via the `size` field, which encodes the number of native OTP words minus one.
For example, with a native word width of 16bit, the transfer sizes map as follows.

Value of `size` | #Native OTP Words | Bit Slice
----------------|-------------------|------------
2'b00           |                 1 | `{word0} = data[15:0]`
2'b01           |                 2 | `{word1, word0} = data[31:0]`
2'b10           |                 3 | `{word2, word1, word0} = data[47:0]`
2'b11           |                 4 | `{word3, word2, word1, word0} = data[63:0]`

The OTP controller only issues transfers of one, two or four native words (16, 32 or 64bit), and these accesses are naturally aligned.
Transfers of three native words (`size = 2'b10`) are not used and are not supported by the `rram_ctrl` backend.

Responses are returned in-order via an unidirectional response interface (i.e., without back pressure capability).
Downstream logic must be able to sink the response in any case.
The response optionally carries read data, depending on whether the operation that took place was a read or not.
Also, an error field returns a non-zero error code in case an error occurred while carrying out the OTP command.

The request struct `otp_ctrl_macro_req_t` (`otp_macro_o`) contains the following fields.

Field    | Type                       | Description
---------|----------------------------|---------------
`valid`  | `logic`                    | Valid signal for the command handshake.
`cmd`    | `cmd_e`                    | OTP command, see the table below.
`size`   | `logic [OtpSizeWidth-1:0]` | Number of native OTP words to transfer, minus one: `2'b00 = 1 native word` ... `2'b11 = 4 native words`.
`addr`   | `logic [OtpAddrWidth-1:0]` | OTP word address.
`wdata`  | `logic [OtpIfWidth-1:0]`   | Write data for write commands.

The response struct `otp_ctrl_macro_rsp_t` (`otp_macro_i`) contains the following fields.

Field              | Type                     | Description
-------------------|--------------------------|---------------
`ready`            | `logic`                  | Ready signal for the command handshake.
`rvalid`           | `logic`                  | Valid signal for the command response.
`rdata`            | `logic [OtpIfWidth-1:0]` | Read data from read and zeroize commands.
`err`              | `err_e`                  | Error code, see the `Macro*` error codes in the [Programmer's Guide](programmers_guide.md#error-handling).
`fatal_lc_fsm_err` | `logic`                  | Fatal error from the life cycle gate FSM of the backend test interface. The OTP controller reports it as a `fatal_bus_integ_error`.
`fatal_alert`      | `logic`                  | Fatal alert from the backend. The OTP controller forwards it to the `fatal_prim_otp_alert` alert channel.
`recov_alert`      | `logic`                  | Recoverable alert from the backend. The OTP controller forwards it to the `recov_prim_otp_alert` alert channel. Should only be pulsed high for one cycle.

The `rram_ctrl` backend reports its faults via its own alerts, and therefore ties `fatal_lc_fsm_err`, `fatal_alert` and `recov_alert` to zero.

The commands are sparsely encoded as follows.

Command    | Encoding     | Description
-----------|--------------|---------------
`Read`     | `7'b1111010` | Read data and check integrity.
`Write`    | `7'b1001001` | Write data and generate integrity information.
`ReadRaw`  | `7'b1010100` | Read data without checking integrity.
`WriteRaw` | `7'b1100111` | Write data without generating integrity information.
`Init`     | `7'b0100000` | Initialize the backend.
`Zeroize`  | `7'b0111101` | Zeroize a word including its redundancy bits and return the zeroized word.

The `ReadRaw` and `WriteRaw` commands instruct the backend to store / read the data in raw format without generating nor checking integrity information.
That means that the backend must return the raw, uncorrected data and no integrity errors.

The backend implements the `Macro*` error codes (0x0 - 0x4) defined in the [Programmer's Guide](programmers_guide.md#error-handling).

The timing diagram below illustrates the timing of a command.
Note that both read and write commands return a response, and each command is independent of the previously issued commands.
The latency from accepting a command to returning a response depends on the backend and is typically larger than 10 cycles.
The returned values depend on the command type and whether an error occurred or not.

```wavejson
{
  signal: [
    { name: 'clk_i',               wave: 'p.............' },
    { name: 'otp_macro_i.ready',   wave: '0..10|.10.|...' , node: '...a...c'},
    { name: 'otp_macro_o.valid',   wave: '01..0|1.0.|...' },
    { name: 'otp_macro_o.size',    wave: '03..0|3.0.|...' },
    { name: 'otp_macro_o.cmd',     wave: '04..0|4.0.|...' },
    { name: 'otp_macro_o.wdata',   wave: '05..0|5.0.|...' },
    { name: 'otp_macro_i.rvalid',  wave: '0....|..10|.10' , node: '........b...d'},
    { name: 'otp_macro_i.rdata',   wave: '0....|..50|.50' },
    { name: 'otp_macro_i.err',     wave: '0....|..40|.40' },
  ],
  edge: [
   'a~>b',
   'c~>d',
  ],
  head: {
    text: 'Timing of an OTP command.',
  },
  foot: {
    text: "Cmd's are accepted in cycles 3/7, and the corresponding responses return in cycles 8/12.",
    tick: 0,
  }
}
```

Note that the open source OTP controller allows up to two outstanding OTP commands, meaning that it is permissible to acknowledge an incoming command and start working on it while the results of the last command are still in the process of being output (e.g., due to an output register stage).

#### Generic Simulation and FPGA Emulation Model

For open-source simulation and FPGA emulation, `otp_macro` contains a synthesizable and generic model of the OTP IP.
This model is used if no proprietary OTP macro is available for a specific technology.
The OTP storage in the generic model is emulated using a standard RAM primitive.
While this storage element is volatile, the primitive is constructed such that the contents are not wiped upon a system-wide reset.
I.e., only a power-cycle wipes the RAM primitive, thereby enabling limited emulation of the OTP function and life cycle transitions also on an FPGA device.

With the `rram_ctrl` backend, the OTP contents are stored in the RRAM and no separate emulation model is needed.
