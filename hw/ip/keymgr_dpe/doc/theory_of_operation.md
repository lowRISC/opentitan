# Theory of Operation

The following diagram gives an example on how keymgr DPE handles multiple DICE contexts.

![Key Manager Functional Model](../doc/keymgr_dpe_diagram.svg)

This example diagram describes a sequence of advance operations on multiple keymgr slots, assuming that keymgr_dpe is instantiated with 4 key slots.
It shows the four-stage configuration (`NumBootStages = 4`); see [Advance](#advance) for how the two-stage configuration differs.
Blue rounded rectangles represent empty key slots and green color is used to denote when they become active. Each slot stores a secret key as well as context data for its key.
Purple rectangles denote key derivation function (KDF) calls that are used to compute slot keys.

Each valid operation involves a KDF invocation, which uses the internal key from the selected source slot for its key input, and other HW / SW supplied inputs as its message.
The concatenated components of the message are dependent on the context of the source slot as well as further inputs provided from HW / SW.

In OpenTitan, the KDF is instantiated either as [KMAC](../../kmac/README.md) or as an HKDF implemented in software running on [OTBN](../../otbn/README.md).
At elaboration time, one can decide if one or both derivation functions are available, see [KDF Engine Selection](#kdf-engine-selection).
Unless stated otherwise, the descriptions in this document assumes KMAC as the KDF engine.

In theory, KMAC can generate outputs of arbitrary length, however this design uses a specific variant with 256-bit security strength, 512-bit digest size, and 256-bit key input.

Effectively, the key manager behavior is divided into 2 classes of functions:
* Key manager state advancement (also referred to as deriving children slots/nodes). The resulting secrets/keys from these operations are not visible to software and not directly usable by any software controlled hardware.

* Key generation. Results can be visible to software or accessible only by hardware (a.k.a. sideloaded keys).

For clarity, all commands issued to the key manager by software are referred to as operations.
Transactions refer to the interaction between key manager and KMAC if a valid operation is issued.
A DPE context refers to what is stored in a keymgr slot, and it consists of a secret key and its associated information.
A keymgr slot refers to the storage unit for DPE contexts, and the actual DPE context it stores is dynamically controlled by SW commands.
In order to address the relationships among keymgr_dpe slots and their stored DPE contexts more clearly, we use the terms _parent slot_ and _child slot_ to mean that their stored DPE contexts follow parent-child relationship in DICE hierarchy.
`a || b` is used to denote the concatenation of two bit strings `a` and `b` (noticeably, not the logical OR operation).

## Key Manager Slots

+Keymgr_dpe consists of `NumInstHwSlot` slots, which is a top-level parameter (instantiated up to `NumMaxHwSlot`).
Each of these key manager slots can store a DPE context, i.e. all DICE-related information for a particular boot stage. That includes a secret key along with additional context information described below.
The secret key size is fixed to 384-bit.
However, the KDF engine does not necessarily consume all 384 bits:

* If KMAC is the KDF engine, only the lower 256 bits of the secret key are used as the KMAC key.
  The remaining upper 128 bits are stored but do not influence the derived keys.
* If OTBN is the KDF engine, the full 384 bits of the secret key are consumed.

If the `KdfEngineSel` parameter is set to `KdfEngineBoth`, software selects the KDF engine through [`KDF_ENGINE_SHADOWED`](registers.md#kdf_engine_shadowed).
In that configuration the same secret key can be consumed by both engines (the lower 256 bits by KMAC, all 384 bits by OTBN), i.e. the same secret is used as key for two different kdf.
The kdf_engine must be selected before the first derivation.
If desired, the selection can be locked with [`KDF_ENGINE_REGWEN`](registers.md#kdf_engine_regwen).

The sideload keys are derived from the KDF digest and have a different size than the secret key: the keys for AES and KMAC use the lower 256 bits of the digest, the keys for OTBN and HMAC use the full 512-bit digest.

Each slot data consists of the following fields:
* `valid` bit that tells whether the slot is occupied.
* `boot_stage` is a monotonic counter that refers to which boot stage this slot belongs to.
* `max_key_version` stores the maximum allowed key version that is used for comparison during versioned key generation.
* `key_policy` contains policy bits that restrict advance and key generation calls that specify this slot as the source slot.

A slot is a dynamic storage unit and the DPE context it stores is controlled by SW, even though their secret keys never leave HW.
A slot becomes active (i.e. `valid` is set to 1) after a successful advance call that specified this slot as its destination.

When a slot is active, `boot_stage` refers to its DPE context boot stage.
For flexibility, `boot_stage` is a simple unsigned integer that is incremented from the parent's `boot_stage` during advance calls.
Its actual mapping to boot stages such as ROM, BL0 or Kernel can be determined by SW.
Hence, keymgr_dpe is oblivious to this mapping between counter values and the boot stages, though with an exception.
The exception is that the initial boot stages are treated specially by RTL during KDF advance calls, as they consume other HW binding values that come from keymgr_dpe’s peripheral inputs.
From SW's point of view, they are still treated as any arbitrary DICE layer in that SW can provide further inputs through `SW_CDI_INPUT` CSR.

A slot's `max_key_version` receives its value from `MAX_KEY_VERSION` register during a previous advance call that ends up populating this slot with DPE context.
When a versioned key generation is invoked later, `max_key_version` field of the source slot is compared against the `KEY_VERSION` CSR configured by SW.
The result of this inequality check decides whether keymgr_dpe grants the request by initiating KMAC transaction that computes the requested versioned key.

Similar to `max_key_version`, the slot policy is not a value inherited from parent to child, but instead it is directly copied from `SLOT_POLICY` register into the `key_policy` field (again, during a previous advance call).
`key_policy` is the concatenation of `allow_keygen || retain_parent || exportable || allow_child` bits, such that:
*  If `allow_child` is set to `true`/`1`, then further advance operations can be requested from this slot (assuming there are no other invalidating preconditions).
Otherwise all advance requests are rejected that specify this slot as its source.
*  `exportable` is currently not implemented and can be ignored.
*  If `retain_parent` is set to `true`/`1`, then the parent slot remains valid after an advance call.
Otherwise, after the derivation of a child slot, the DPE context of the parent slot is removed automatically.
*  If `allow_keygen` is set to `true`/`1`, then key generation operations (both SW and sideload outputs) can be requested from this slot (assuming there are no other invalidating preconditions).

A slot populated with a root key is an exception, as neither its `key_policy` nor its `max_key_version` is taken from the corresponding CSR.
Instead, both are fixed by HW to their defaults: `key_policy` is set to `DEFAULT_UDS_POLICY` (`allow_child = 1`, `exportable = 0`, `retain_parent = 0` and `allow_keygen = 0`) and `max_key_version` is set to `DEFAULT_UDS_MAX_KEY_VERSION` (`0`).
Since `allow_keygen = 0`, no key can be generated directly from such a slot, and SW must advance it at least once before it can generate keys.
Hence, the value of `max_key_version` is irrelevant for these slots.

With the exception of the secret key itself, software can read back a slot's `valid`, `boot_stage`, `max_key_version` and `key_policy` subfields through the `METADATA_LOW` and `METADATA_HIGH` registers until `METADATA_READ_LOCK` is set.
Once `METADATA_READ_LOCK` is set, both registers read as zero for all slots until the next reset.
Both registers are replicated `NumMaxHwSlot` times but only indices below `NumInstHwSlot` correspond to an actual hardware slot, the remaining slots are bound to `0`.
`METADATA_LOW.MAX_KEY_VERSION` reports `max_key_version`, while `METADATA_HIGH` reports `valid`, `boot_stage` and `key_policy` subfields respectively.

## Key Manager State

The key manager working state represents the current working state of the key manager and it is decoupled from the DICE hierarchy.
From SW point of view, keymgr_dpe's FSM can only be in the following states: {`Reset`, `Available`, `Disabled`, `Invalid`}.
After reset, keymgr_dpe remains in `Reset` state until the first advance call that latches the OTP creator root key, which is also referred to as Unique Device Secret (UDS).
After this advance call, the FSM remains in `Available` state, and it can serve the advance/generate/erase/load requests.
Unless keymgr_dpe encounters a fault or is explicitly disabled, the FSM remains in `Available` state.
Invalid states such as {`Reset`, `Invalid`}, on the other hand, are used to denote out-of-operation states.

### Reset
The advancement from `Reset` to `Available` internally goes through few FSM states, but from the SW point of view, this only requires a single advance call.
During these FSM transitions, the OTP creator root key is latched into a destination slot specified by SW.
The latching of the root key can only happen once until the keymgr_DPE is reset.
Until the initial advance is invoked and keymgr_DPE reaches to `Available` state, the key manager rejects key generation requests.

### Available

During `Available`, keymgr_DPE accepts further advance and key generation requests.
When transitioning from `Reset` to `Available`, as a SCA counter-measure, random values obtained from the entropy source are used to populate all key slots first in a manner that both shares of a slot have the same random mask.
Then the root key is XORed on top of this randomness, in order to have fresh randomness for UDS at every power cycle.
In the same cycle in which the root key is latched, all sideload key slots (AES, KMAC, OTBN and HMAC) are cleared: they are invalidated and their contents are overwritten with entropy.
During these transitions, keymgr_DPE's working state will be reported as `Reset`, until the latching is done and keymgr_DPE is ready to accept further commands.

### Disabled
`Disabled` is reached through an explicit disable command invocation.
In this state, keymgr_DPE is no longer operational and advance/generate/erase/load/disable commands return error.
Upon `Disabled` entry, the internal key slots are wiped.
However, previously generated sideload key slots and the software key stored in registers are preserved.
This allows the software to keep the last valid keys while preventing keymgr_DPE to compute further versioned keys.

### Invalid
`Invalid` state is entered whenever key manager is deactivated through the [life cycle connection](#life-cycle-connection) or when a [fault](#errors-and-faults) is detected, independent of whether an operation is ongoing.
Upon `Invalid` entry, any key held in the internal key slots, the sideload key slots or the software key registers is wiped.

### Invalid and Disabled State

`Invalid` and `Disabled` states are functionally very similar.
The main difference between the two is how the states are reached and the entry behavior.

`Disabled` state is reached through intentional software commands where the sideload key slots and software key are not wiped, while `Invalid` state is reached through life cycle deactivation or a fault where the internal key, sideload key slots and the software key are wiped.

This also means that only `Invalid` is a terminal state.
If after entering `Disabled` life cycle is deactivated or a fault is encountered, the same [invalid entry procedure](#Invalid) is followed to bring the system to a terminal `Invalid` state.

If multiple conditions happen to collide (a fault is detected at the same clock cycle SW issues disable command), the `Invalid` entry path always takes precedence.

## Accepted Commands
During each state, there are 6 valid commands software can issue:
* Advance state
* Key generation (a.k.a versioned key generation)
* Erase slot
* Load root key
* Load secondary root key
* Disable

The software is able to select a command and trigger the key manager FSM to process one of the commands.
If a command is valid during the current working state, it is processed and acknowledged when complete.
If a command is invalid, the requested operation is rejected and the values in key slots remain unmodified.
An encoding of `CONTROL_SHADOWED.OPERATION` that does not map to any command is invalid in every working state.
Such a request completes immediately with `OP_STATUS` set to `DONE_FAIL` and `ERR_CODE.INVALID_OP` set.
More details about command interactions can be found in Programmers Guide.

### Advance

Advancing a keymgr_dpe slot (also referred to as _deriving a child_) uses multiple inputs.
Since there are multiple slots inside keymgr_dpe, source and destination parameters need to be passed to advance calls.

The very first advance call only latches the OTP creator root key (UDS), therefore most of these registers are ignored during the first call.
The only relevant registers (or register fields) during the first advance call are: `CONTROL_SHADOWED.OPERATION`, `CONTROL_SHADOWED.SLOT_DST_SEL` and `START`.
The fields `MAX_KEY_VER_SHADOWED` and `SLOT_POLICY` are not consumed, as the UDS slot receives the fixed defaults described in [Key Manager Slots](#key-manager-slots).

In particular, the destination slot for the UDS is chosen by SW, and there is no designated special slot for it.
Moreover, since the destination slot for this first advance call has no parent, its `boot_stage` value is not incremented but initialized to `0`.
This initial latching can be repeated with the [_Load Root Key_](#load-root-key-and-load-secondary-root-key) operation unless locked with the `LOAD_ROOT_KEY_LOCK` register.
If the OTP creator root key is not valid during the latching cycle, keymgr_dpe moves to `Invalid` state.
See [Errors and Faults](#errors-and-faults) for a fault during this call.

Further advance calls use the key stored in the specified `CONTROL_SHADOWED.SLOT_SRC_SEL` slot (equally referred to as _parent_ or _source_ slot) , and the result of the derivation updates the slot specified by `CONTROL_SHADOWED.SLOT_DST_SEL`  (referred to as _destination_ or _child_ slot).
Assuming that `key_policy`, `boot_stage` or `valid` bits of the parent context permit, the child secret is derived from the parent secret through a key derivation function during advance operation.
`child_key = KDF(parent_key, message)`, where the message input takes different forms depending on the parent slot's `boot_stage` value.
Which HW binding values are consumed at each stage is controlled by the `NumBootStages` parameter, and in particular whether the `creator_seed` is consumed together with the other creator inputs (two-stage configuration) or by a dedicated `OwnerInt` stage, with the `field_entropy` consumed by a dedicated `CreatorInt` stage (four-stage configuration).
See [KDF Details](#kdf-details) for more details on HW binding values.

With `NumBootStages = 4`, the `field_entropy` and the `creator_seed` are consumed by the dedicated `CreatorInt` (creator intermediate) and `OwnerInt` (owner intermediate) stages, respectively:
* If `boot_stage = 0` (Creator) for the parent, then `message = SW_CDI_INPUT || device_identifier || health_st_measurement || rom_descriptors || hw_revision_seed`.
* If `boot_stage = 1` (CreatorInt) for the parent, then `message = SW_CDI_INPUT || field_entropy`.
* If `boot_stage = 2` (OwnerInt) for the parent, then `message = SW_CDI_INPUT || creator_seed`.
* If `boot_stage = 3` (Owner) for the parent, then `message = SW_CDI_INPUT || owner_seed`.
* If `boot_stage > 3` for the parent, then `message = SW_CDI_INPUT`.

With `NumBootStages = 2`, the `CreatorInt` and `OwnerInt` stages are omitted; the `field_entropy` is not consumed, the `creator_seed` is consumed together with the other creator inputs, and an advance from `Creator` increments `boot_stage` directly to `Owner` (i.e. `boot_stage = 1` and `boot_stage = 2` are not used):
* If `boot_stage = 0` (Creator) for the parent, then `message = SW_CDI_INPUT || hw_revision_seed || device_identifier || health_st_measurement || rom_descriptors || creator_seed`.
* If `boot_stage = 3` (Owner) for the parent, then `message = SW_CDI_INPUT || owner_seed`.
* If `boot_stage > 3` for the parent, then `message = SW_CDI_INPUT`.

Regardless of `boot_stage`, software can force an advance call to use only `message = SW_CDI_INPUT` (dropping HW binding values) by setting `CONTROL_SHADOWED.SW_BINDING_ONLY`.
To prevent a later `boot_stage` from clearing this option to maliciously reconstruct earlier keys, the `ENFORCE_SW_BINDING` register locks this behavior.
Once set, every subsequent advance call from a parent with `boot_stage <= 3` (i.e. a stage that would consume HW binding values) must use `SW_BINDING_ONLY`, permanently blocking access to HW binding values until the next reset.
If `SW_BINDING_ONLY` is not set the advance call will raise an `invalid_op` error (see !!ENFORCE_SW_BINDING).
Advance calls from parents with `boot_stage > 3` are not affected, as their message is `SW_CDI_INPUT` regardless of `SW_BINDING_ONLY`.

At the end of a successful advance operation, the following updates are made for the slot selected by `SLOT_DST_SEL`:
* `valid` bit is set to 1.
* `key_policy` is updated with `SLOT_POLICY`.
* `max_key_version` is updated with `MAX_KEY_VERSION`.
* `boot_stage` is set to the parent’s next boot stage (i.e. `boot_stage + 1`, skipping the omitted stages in the two-stage configuration), except for the initial `Advance` call that initializes the UDS slot `boot_stage` value to `0`.
  Once `boot_stage` reaches `Runtime`, it saturates and there is no limit on the number of further advance calls.
* `key` is updated from the key received from KMAC.

Whether the same slot can be chosen both as the source and the destination during advance call depends on `retain_parent` policy bit.
If `retain_parent` is set, then the advance operation must provide different source and destination slots.
If `retain_parent` is set to `false`/`0`, then the source and destination slots must be the same.
In other words, `retain_parent = false` forces SW to request in-place update, which automatically removes the parent's DPE context.

When there is no fault and the enable signal is active by life cycle controller, the validity of an advance operation is defined as follows:

* If keymgr_dpe is in `Reset` state (i.e. the first advance call that latches UDS), then an advance operation is valid if all of the following conditions are satisfied (AND clause):
  * `CONTROL_SHADOWED.SLOT_DST_SEL` is below `NumInstHwSlot`.
  * The OTP creator root key is valid during the clock cycle keymgr_DPE tries to latch it.
* If keymgr_dpe is in `Available` state, then an advance operation is valid if all of the following conditions are satisfied (AND clause):
  * Keymgr_DPE is in `Available` state.
  * `CONTROL_SHADOWED.SLOT_SRC_SEL` and `CONTROL_SHADOWED.SLOT_DST_SEL` are both below `NumInstHwSlot`.
  * `valid = true` for the source slot.
  * `allow_child = true` for the source slot.
  * If `retain_parent = true`, then the source and the destination slots are different.
  * If `retain_parent = true`, then the destination slot is not valid (i.e. `valid = 0`).
  * If `retain_parent = false`, then the source and the destination slots are the same.
  * If `ENFORCE_SW_BINDING.ENFORCE` is set and the source slot has `boot_stage <= 3`, then `CONTROL_SHADOWED.SW_BINDING_ONLY` must also be set.
  * `KDF_ENGINE_SHADOWED.SEL` holds a valid multibit encoding (`kMultiBitBool4True` or `kMultiBitBool4False`), see [KDF Engine Selection](#kdf-engine-selection).

#### Advance Flow

An advance operation in `Available` state passes through the following phases.

1. `AdvWaitOnKdf`: The key of the source slot is released to the selected KDF engine, together with the advance message.
   The metadata used by the operation (the metadata of the source slot and the `valid` bit of the destination slot) follows the slots while waiting for the KDF engine and is held stable from the arrival of the digest until the operation completes.
   keymgr_dpe then waits for the KDF engine to present the digest (`rsp_valid` is set).
   The digest is not accepted yet, so it remains stable until the operation completes.
   The key is released up to and including the cycle in which the digest arrives, and no longer afterwards.
   If the KDF interface ends the operation without a digest, which only happens on a fault, the operation completes without writing any slot.
2. `AdvEraseSlot` (only if `retain_parent = 0`): The source and the destination are the same slot, so the parent context is erased before the child is written.
   The parent is erased in the same way as in an [erase operation](#erase-slot): the key is overwritten with randomness over multiple cycles and the slot is invalidated in the last cycle.
   With `retain_parent = 1` this phase is skipped.
3. `AdvStore`: The digest is written into the destination slot together with the new metadata, in a single cycle.
   The destination slot must be empty at this point.
   If the destination slot is nevertheless occupied, the write is blocked and the `SLOT_UPDATE` fault is raised in `AdvVerifySlot`.
4. `AdvVerifySlot`: If the child has been written in `AdvStore`, the destination slot is read back and compared against the digest and the expected metadata.
   Only the lower `VerifyKeyWidth` bits (64b) of key share 0 are compared, since the whole slot is written by the same slot write.
   A mismatch raises the `SLOT_UPDATE` fault.
   If no slot has been written, the check is skipped, so an aborted advance does not raise an additional `SLOT_UPDATE` fault.
   In the same cycle the digest is accepted (`rsp_ready` is set) and the operation completes.

The following diagram shows an in-place advance (`retain_parent = 0`).
The gaps mark phases of variable length: the duration of `AdvWaitOnKdf` depends on the KDF engine while the duration of `AdvEraseSlot` depends on the slot key width.

```wavejson
{
  signal: [
    {name: 'clk',          wave: 'p...|.....|....'},
    {name: 'Op state',     wave: '22..|.2...|222.', data: ["Idle", "AdvWaitOnKdf", "AdvEraseSlot", "AdvStore", "AdvVerifySlot", "Idle"]},
    {},
    ['KDF response',
    {name: 'rsp_valid',    wave: '0...|1....|..0.'},
    {name: 'digest',       wave: 'x...|2....|..x.', data: ["child key"]},
    {name: 'rsp_ready',    wave: '0...|.....|.10.'},
    ],
    {},
    ['Destination slot',
    {name: 'slot access',  wave: 'x...|.2...|22x.', data: ["erase parent", "write", "verify"]},
    {name: 'key',          wave: '2...|..2..|22..', data: ["parent key", "overwritten with randomness", "random", "child key"]},
    {name: 'valid',        wave: '1...|.....|01..'},
    ],
  ],
  head: {text: 'In-place advance (retain_parent = 0)'},
  config: {hscale: 2}
}
```

### Versioned Key Generation

A versioned key generation operation uses the following registers:
* `CONTROL_SHADOWED.DST_SEL` determines the target use for the generated key, and that is either one of {`AES`, `KMAC`, `OTBN`, `HMAC`}.
* `CONTROL_SHADOWED.SLOT_SRC_SEL` determines the source slot whose key should be used for the key derivation.
* `SALT` is used as a part of the message during the key derivation.
* `KEY_VERSION` is the target key value, and it also becomes the part of the message for KDF call.

During the generate operation, a versioned key is generated from the secret of the source slot selected by `SLOT_SRC_SEL`.
After a successful key generation operation, if the generated key is requested for HW use, then the generated key is loaded into the sideload slot that drives the specified target peripheral port (`DST_SEL` being either one of {`AES`, `KMAC`, `OTBN`, `HMAC`}).
In the case of SW key, the generated key is loaded into a CSR (see `SW_SHARE0_OUTPUT` and `SW_SHARE1_OUTPUT` registers).
The SW output is the lower 384 bits (`NumOutReg` 32-bit registers per share) of the 512-bit KDF digest.

The key is generated with a KDF call, where the secret key is read from source slot.
Then, `generated_key = KDF(parent_key, KEY_VERSION || SALT || dest_seed || output_key)` where `dest_seed` and `output_key` are domain separators (i.e. diversification values from netlist) to distinguish SW/HW outputs as well as the target HWIP peripheral {`AES`, `KMAC`, `OTBN`, `HMAC`}.

KDF used for key generation calls is the same KDF engine used in advance calls.
The only difference is that the input messages are 0-padded to another length parameter, `GenDataWidth`.

Key generation request is valid if all of the following conditions are satisfied (AND clause):
* The internal FSM is in `Available` state. Namely, keymgr_dpe rejects key generation requests during `Invalid`/`Disabled` as they are inactive states, and during `Reset` for not having latched the UDS key yet.
* The selected source slot is below `NumInstHwSlot`.
* The selected source slot is valid.
* `allow_keygen = true` for the source slot.
* `KEY_VERSION` is less than or equal to `max_key_version` of the source slot.
* `DEST_SEL` contains one of the five valid sideload destinations (None, AES, KMAC, OTBN, HMAC).
* `KDF_ENGINE_SHADOWED.SEL` holds a valid multibit encoding, see [KDF Engine Selection](#kdf-engine-selection).

#### Generate Flow

A generate operation in `Available` state passes through the following phases.

1. `GenWaitOnKdf`: Similar to `AdvWaitOnKdf` state except that the advance message is replaced by the generate message.
2. `GenVerifyKdfDigest`: The digest returned by the KDF engine is checked for all-zero and all-one values in both shares.
   Only if the request is valid and the check passes, the digest is loaded into the sideload slot or the SW output registers.
   In the same cycle the digest is accepted (`rsp_ready` is set) and the operation completes.

### Erase slot

Erasing operation can be used to clear the DICE context from a destination slot. This is done by selecting the slot with `CONTROL_SHADOWED.SLOT_DST_SEL`, and then configuring and initiating the operation. At the end of a successful erase, the DPE context is removed from the destination slot: the key of the slot is overwritten with randomness and the slot is marked as invalid. The erase operation takes multiple clock cycles to finish and is reported as `WIP` in `OP_STATUS` until the whole key is overwritten. The destination slot is marked as invalid and its metadata is cleared only in the last cycle.

Note that the slots with `retain_parent = false` policy do not require explicit erase calls, as they are automatically erased when advanced.
However, HW does not specifically block such an erase request.
Meanwhile, the slots with `retain_parent = true` can only be destroyed with explicit erase calls, as advance calls will reject overwriting these slots.

Erase request is valid if the following conditions are satisfied:
* `CONTROL_SHADOWED.SLOT_DST_SEL` is below `NumInstHwSlot`.
* The destination slot is valid (i.e. not empty).
* keymgr_dpe FSM's working state is `Available`.

### Load Root Key and Load Secondary Root Key

keymgr_dpe can hold two independent root secrets, from which separate DICE hierarchies can be derived:
* The creator root key, which is latched by the [first advance call](#advance) and can be loaded by an explicit software request.
* The secondary root key, which is only loaded on an explicit software request.

The secondary root key is intended as an additional, independent root secret that anchors a second DICE hierarchy, i.e. a separate chain of derived keys and attestation identities.
This allows software to keep the two hierarchies isolated from each other, for example to attest a different identity chain without exposing the primary one.

See [Root Keys](#root-keys) for where these secrets come from.

The _Load Root Key_ and _Load Secondary Root Key_ operations load the respective root key into the slot selected by `CONTROL_SHADOWED.SLOT_DST_SEL`.
Apart from the secret that is loaded, both operations behave identically.
They do not involve a KMAC transaction and complete within a single cycle.

At the end of a successful load operation, the following updates are made for the destination slot:
* `valid` bit is set to 1.
* `boot_stage` is initialized to `0` (Creator).
* `max_key_version` is set to the default `DEFAULT_UDS_MAX_KEY_VERSION`, independent of `MAX_KEY_VER_SHADOWED`.
* `key_policy` is set to the default `DEFAULT_UDS_POLICY` (`allow_child = 1`, `retain_parent = 0`, `allow_keygen = 0`, `exportable = 0`), independent of `SLOT_POLICY`.
* `key` is updated with the root key: each share of the root key is XORed on top of the corresponding share of the slot's `key` field.

All fields other than `key` are overwritten, i.e. none of the previous DPE context information is retained.

A load request is valid if all of the following conditions are satisfied:
* keymgr_dpe FSM's working state is `Available`.
* `CONTROL_SHADOWED.SLOT_DST_SEL` is below `NumInstHwSlot`.
* The destination slot is not valid.
* The respective root key is marked valid by its source.
* The operation is not locked through `LOAD_ROOT_KEY_LOCK` or `LOAD_SECONDARY_ROOT_KEY_LOCK` respectively.

`LOAD_ROOT_KEY_LOCK` and `LOAD_SECONDARY_ROOT_KEY_LOCK` are write-1-to-set registers that remain set until the next reset.
Software is expected to set them once the respective root key is no longer needed in the current boot, so that later boot stages cannot reload it.

If the respective root key is not valid when a load operation is started, `DEBUG.INVALID_ROOT_KEY` or `DEBUG.INVALID_SECONDARY_ROOT_KEY` is set.
`DEBUG.INVALID_ROOT_KEY` is additionally updated when the creator root key is latched by the first advance call.

### Disable

Disable operation simply moves the keymgr_DPE's FSM into `Disabled` state. This operation request is valid only if the FSM is in `Available` state.

## Errors and Faults

keymgr_dpe distinguishes between errors and faults.
Errors may be caused by software, for example by an invalid command, and are reported in `ERR_CODE`.
Faults cannot be caused by software and are reported in `FAULT_STATUS`.
In `Reset`, `Available` and `Disabled` state, a fault moves keymgr_dpe to [`Invalid`](#invalid) state, see [Security Alerts](interfaces.md#security-alerts) for the respective alerts.

Synchronous faults are reported in the cycle in which the operation that saw them completes.
Asynchronous faults can happen at any time, and they stay active until reset.
Once fault handling completes, no key remains in any slot.

When the first advance is about to load the OTP creator root key, keymgr_dpe checks for a reported fault.
If one is present, the call fails and the root key is not latched.

The one exception to entering `Invalid` is a synchronous fault reported in the cycle in which a disable operation completes.
The keys are still wiped in that case, but the state stays `Disabled`.
This differs from a fault reported in the cycle in which software issues the disable command, which leads to `Invalid`.

## Peripheral Connections

### Root Keys

keymgr_dpe receives two 384-bit root secrets, each provided in two shares with a valid bit per share:
* `creator_root_key` is the creator root key received from OTP.
* `secondary_root_key` is the (optional) secondary root key.
  Its source depends on the integration, for example OTP on Earl Grey.

Each root key share is 384 bits wide, matching the size of the slot secret key.
When KMAC is the KDF engine, only the lower 256 bits of the root key are effectively used as the KMAC key in the first derivation, even though the OTP provides 384 bits per share.
Only OTBN as KDF engine consumes all 384 bits.

The valid bits of both root keys are synchronized into the keymgr_dpe clock domain before use.

### KDF Engine Selection

keymgr_dpe supports two KDF engines:
* [KMAC](../../kmac/README.md), which computes the KDF in hardware.
* [OTBN](../../otbn/README.md), which computes an HKDF in software running on OTBN.

Which engines are present is selected at design time with the `KdfEngineSel` parameter (type `keymgr_dpe_pkg::kdf_engine_sel_e`):

| `KdfEngineSel`  | Behavior                                                                                                    |
|:----------------|:------------------------------------------------------------------------------------------------------------|
| `KdfEngineKmac` | KMAC is the only KDF engine. This is the default, existing integrations are unaffected.                     |
| `KdfEngineOtbn` | OTBN is the only KDF engine.                                                                                |
| `KdfEngineBoth` | Software selects the engine at run time with [`KDF_ENGINE_SHADOWED`](registers.md#kdf_engine_shadowed).     |

With `KdfEngineBoth`, `KDF_ENGINE_SHADOWED.SEL` selects the engine: `kMultiBitBool4False` (reset value) selects KMAC and `kMultiBitBool4True` selects OTBN.
With `KdfEngineKmac` or `KdfEngineOtbn`, the engine is hard-wired and the register value is ignored.
Writes to `KDF_ENGINE_SHADOWED` can be locked until the next reset by clearing `KDF_ENGINE_REGWEN.EN`.

The selection that is in use is latched internally and only follows `KDF_ENGINE_SHADOWED` while no operation is ongoing.
A write that happens during an operation therefore only takes effect once the operation has finished, and the engine can never change in the middle of an operation.

#### Application interfaces

keymgr_dpe has one application interface per engine: `kmac_app` towards KMAC and `otbn_app` towards OTBN.
Both use the static variant of the [KMAC application interface](../../kmac/doc/theory_of_operation.md#application-interfaces) protocol (`kmac_pkg::app_req_t` / `kmac_pkg::app_rsp_t`).
Internally, keymgr_dpe's KDF controller has a single application interface that is multiplexed between the two engines according to the latched selection.

keymgr_dpe uses `rsp_ready` to hold the response of the selected engine.
During an advance, the digest is only accepted once the child has been written and verified, see [Advance Flow](#advance-flow).
Responses to generate operations are accepted one cycle after they arrive, see [Generate Flow](#generate-flow).
A response that has been presented once must therefore stay valid until it is accepted, otherwise the `KMAC_DONE` fault is raised.
It is expected that such a digest also remains consistent throughout the full transition.

#### Internal key routing

The key of the KDF is the internal key of the source slot.
It is forwarded to the selected engine only:
* If KMAC is selected, the internal key drives `kmac_key_o` while it is valid.
* If OTBN is selected, the internal key drives `otbn_key_o` while it is valid.
  OTBN expects a 512-bit key on its sideload interface while the internal key is 384 bits wide, so the key is zero-extended to the OTBN key width.
The internal key is valid while the KDF engine consumes it: during an advance or a generate until the KDF engine presents the digest (see [Advance Flow](#advance-flow) and [Generate Flow](#generate-flow)).
While the internal key is valid, it takes precedence over the applied sideload key, i.e. a previously generated sideload key is not visible to the engine.
In the remaining phases of an advance (`AdvEraseSlot`, `AdvStore` and `AdvVerifySlot`) and of a generate (`GenVerifyKdfDigest`), the internal key is no longer valid and the applied sideload key is forwarded to the engine again.

#### Sensitive key indicator

The internal key, which must never be visible to software, is handed to the selected KDF engine over the same sideload interface that also carries the sideload key of that engine.
To protect it, keymgr_dpe provides one sensitive key indicator (`mubi4`) per engine:
* `kmac_sensitive_key_o` is `kMultiBitBool4True` while KMAC is the selected KDF engine and the internal key is valid, i.e. it is being forwarded to KMAC.
* `otbn_sensitive_key_o` is `kMultiBitBool4True` while OTBN is the selected KDF engine and the internal key is valid, i.e. it is being forwarded to OTBN.

Otherwise, the indicators are `kMultiBitBool4False`.
If KMAC is the only engine (`KdfEngineKmac`), `otbn_sensitive_key_o` is constantly `kMultiBitBool4False`.
If OTBN is the only engine (`KdfEngineOtbn`), `kmac_sensitive_key_o` is constantly `kMultiBitBool4False`.

### KDF Details

The KDF used for advance calls is, depending on the [KDF engine selection](#kdf-engine-selection), either the KMAC instance with (keylen=256, digest_len=512, sec_lvl = 256) parameters or an HKDF running on OTBN.
The input messages to KDF are always 0-padded to the fixed length specified below.

During advance operations, KDF inputs are 0 padded to `AdvDataWidth` bits. Depending on the boot stage, KDF message input also receives the following inputs:
* `hw_revision_seed` is a 256-bit netlist constant.
* `device_identifier` is a 256-bit non-secret device identifier. This value is received from peripheral OTP port.
* `health_st_measurement` is a 128-bit domain separator (i.e. diversification constant) that depends on the life cycle stage. This value is received from peripheral LC port.
* `rom_descriptors` are `NumRomDigestInputs` hash values received from the respective ROM controller(s). Each digest is 256-bits.
* `field_entropy` is a 256-bit secret received from the `field_entropy` port. If the secret is not marked as valid, the 256-bit netlist constant `RndCnstFieldEntropySeed` is used instead.
* `creator_seed` is a 256-bit creator secret received from the `creator_seed` port. Its source depends on the integration (OTP on Darjeeling, RRAM on Earl Grey).
* `owner_seed` is a 256-bit owner secret received from the `owner_seed` port. Its source depends on the integration (OTP on Darjeeling, RRAM on Earl Grey).
* `sw_binding` is the 256-bit software binding value (32-bit × `NumSwBindingReg`)

During key generation operations, KDF inputs are 0 padded to `GenDataWidth` bits. Some diversification constants are:
* `dest_seed` is a 256-bit diversification value for each cryptographic key type {AES, KMAC, OTBN, HMAC}.
* `output_key` is a 256-bit diversification value for distinguishing software and sideload keys.
* `salt` is the 256-bit salt value (32-bit × `NumSaltReg`)

### Life Cycle Connection
The function of the key manager is directly managed by the [life cycle controller](../../lc_ctrl/README.md#key_manager_en).

Until the life cycle controller activates the key manager, the key manager does not accept any software commands.
Once the key manager is activated by the life cycle controller, it is then allowed to transition to the various states previously [described](#key-manager-states).

When the life cycle controller deactivates the key manager, the key manager transitions to the `Invalid` state.
