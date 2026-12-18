// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_DRIVERS_KEYMGR_DPE_H_
#define OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_DRIVERS_KEYMGR_DPE_H_

#include <stddef.h>
#include <stdint.h>

#include "sw/device/lib/base/hardened.h"
#include "sw/device/lib/base/multibits.h"
#include "sw/device/silicon_creator/lib/error.h"
#include "sw/device/silicon_creator/lib/keymgr_dpe_binding_value.h"

#ifdef __cplusplus
extern "C" {
#endif

/**
 * Key Manager states.
 */
typedef enum sc_keymgr_dpe_state {
  /**
   * Key manager dpe control is still in reset. Please wait for initialization
   * complete before issuing operations.
   */
  kScKeymgrDPEStateReset,
  /**
   * Key manager control has finished latching OTP root key and will
   * now accept software commands.
   */
  kScKeymgrDPEStateAvailable,
  /**
   * Key manager dpe currently disabled. Please reset the key manager. Sideload
   * keys are still valid.
   */
  kScKeymgrDPEStateDisabled,
  /**
   * Key manager dpe currently invalid. Please reset the key manager. Sideload
   * keys are no longer valid.
   */
  kScKeymgrDPEStateInvalid,
  /**
   * This is not a state - it is the total number of states.
   */
  kScKeymgrDPEStateCount,
} sc_keymgr_dpe_state_t;

/**
 * Option to exclude the hw bindings values when deriving a DPE context
 * (only applicable when deriving either a first, second, third or fourth
 * generation DPE context in respect to the UDS).
 */
typedef enum sc_keymgr_dpe_sw_binding {
  kScKeymgrDPEUseAdditionalHwBinding = 0,
  kScKeymgrDPEUseExclusiveSwBinding = 1,
} sc_keymgr_dpe_sw_binding_t;

/**
 * Set whether further advance operations should overwrite the source slot.
 */
typedef enum sc_keymgr_dpe_policy_parent {
  kScKeymgrDPESlotPolEraseParent = 0,
  kScKeymgrDPESlotPolRetainParent = 1,
} sc_keymgr_dpe_policy_parent_t;

/**
 * Set whether the key for the target slot is exportable.
 * Currently the export function is not implemented in RTL (Issue #30612)!
 */
typedef enum sc_keymgr_dpe_policy_export {
  kScKeymgrDPESlotPolNoExport = 0,
  kScKeymgrDPESlotPolAllowExport = 1,
} sc_keymgr_dpe_policy_export_t;

/**
 * Set whether this DPE context allows to derive further DPE context.
 */
typedef enum sc_keymgr_dpe_policy_children {
  kScKeymgrDPESlotPolNoChild = 0,
  kScKeymgrDPESlotPolAllowChild = 1,
} sc_keymgr_dpe_policy_children_t;

/**
 * Set whether this DPE context allows generating SW or sideload keys.
 */
typedef enum sc_keymgr_dpe_policy_keygen {
  kScKeymgrDPESlotPolNoKeygen = 0,
  kScKeymgrDPESlotPolAllowKeygen = 1,
} sc_keymgr_dpe_policy_keygen_t;

/**
 * Merges the four policies into a single struct.
 */
typedef struct sc_keymgr_dpe_policies {
  sc_keymgr_dpe_policy_parent_t parent;
  sc_keymgr_dpe_policy_children_t child;
  sc_keymgr_dpe_policy_export_t expo;
  sc_keymgr_dpe_policy_keygen_t keygen;
} sc_keymgr_dpe_policies_t;

enum {
  /**
   * Number of 32-bit words for the salt.
   */
  kScKeymgrDPESaltNumWords = 8,
  /**
   * Number of 32-bit words for each share of the SW output key.
   */
  kScKeymgrDPEKeyNumWords = 12,
};

/**
 * Data used to differentiate a generated keymgr key.
 */
typedef struct sc_keymgr_dpe_diversification {
  /**
   * Salt value to use for key generation.
   */
  uint32_t salt[kScKeymgrDPESaltNumWords];
  /**
   * The source slot to be used as parent DPE context.
   */
  uint32_t sel_src_slot;
  /**
   * Version for key generation (anti-rollback protection).
   */
  uint32_t version;
} sc_keymgr_dpe_diversification_t;

/**
 * Data used to advance the state of one DPE context.
 */
typedef struct sc_keymgr_dpe_advance_data {
  /**
   * Binding values for the advance call.
   */
  const keymgr_dpe_binding_value_t *binding_value;
  /**
   * Policy for the newly created DPE context.
   */
  sc_keymgr_dpe_policies_t policy;
  /**
   * The source slot to be used as parent DPE context.
   */
  uint32_t sel_src_slot;
  /**
   * The destination slot for the derived DPE context.
   */
  uint32_t sel_dst_slot;
  /**
   * Max version for key generation (anti-rollback protection).
   */
  uint32_t version;
} sc_keymgr_dpe_advance_data_t;

/**
 * Boot stage associated with a DPE context.
 * Mirrors `keymgr_dpe_boot_stage_e` in keymgr_dpe_pkg.sv.
 */
typedef enum sc_keymgr_dpe_boot_stage {
  kScKeymgrDPEBootStageCreator = 0,
  kScKeymgrDPEBootStageCreatorInt = 1,
  kScKeymgrDPEBootStageOwnerInt = 2,
  kScKeymgrDPEBootStageOwner = 3,
  kScKeymgrDPEBootStageRuntime = 4,
} sc_keymgr_dpe_boot_stage_t;

/**
 * Output metadata from one HW slot.
 */
typedef struct sc_keymgr_dpe_metadata {
  /**
   * Maximum allowed version for keys to be generated from this DPE context.
   */
  uint32_t max_key_version;
  /**
   * The current boot_stage of this DPE context.
   */
  sc_keymgr_dpe_boot_stage_t boot_stage;
  /**
   * The current slot policy bits for this DPE context.
   */
  sc_keymgr_dpe_policies_t slot_policy;
  /**
   * Validity of this DPE context.
   */
  hardened_bool_t valid;
} sc_keymgr_dpe_metadata_t;

/**
 * Destination for key generation.
 */
typedef enum sc_keymgr_dpe_dest {
  kScKeymgrDPEDestNone = 0,
  kScKeymgrDPEDestAes = 1,
  kScKeymgrDPEDestKmac = 2,
  kScKeymgrDPEDestOtbn = 3,
  kScKeymgrDPEDestHmac = 4,
} sc_keymgr_dpe_dest_t;

/**
 * Engine used by the keymgr dpe for key derivation.
 *
 * The values match the multi-bit encoding of the `KDF_ENGINE_SHADOWED`
 * register.
 */
typedef enum sc_keymgr_dpe_kdf_engine {
  kScKeymgrDPEKdfEngineKmac = kMultiBitBool4False,
  kScKeymgrDPEKdfEngineOtbn = kMultiBitBool4True,
} sc_keymgr_dpe_kdf_engine_t;

/**
 * The following constants represent the expected number of sec_mmio register
 * writes performed by functions provided in this module. See
 * `SEC_MMIO_WRITE_INCREMENT()` for more details.
 *
 * Example:
 * ```
 *  sc_keymgr_sw_binding_set();
 *  SEC_MMIO_WRITE_INCREMENT(kScKeymgrSecMmioSwBindingSet);
 * ```
 */
enum {
  kScKeymgrDPESecMmioReseedIntervalSet = 1,
  kScKeymgrDPESecMmioSwBindingSet = 8,
  kScKeymgrDPESecMmioMaxVerSet = 1,
  kScKeymgrDPESecMmioSlotPolicy = 1,
  kScKeymgrDPESecMmioKdfEngineSet = 1,
  kScKeymgrDPESecMmioKdfEngineLock = 1,
  kScKeymgrDPESecMmioLockUds = 1,
};

/**
 * Keymgr DPE ECC key generation descriptor.
 *
 * The attestation or sealing key chain is directly mapped towards one of the
 * keymgr_dpe slots thus removing the need to differentiate between the two
 * of them.
 *
 * Attestation keys are derived from the system state, which changes when the
 * ROM_EXT or the owner firmware is updated. Sealing keys remain stable as
 * long as the device remains under the same ownership and hardware lifecycle
 * state.
 */
typedef struct sc_keymgr_dpe_ecc_key {
  /**
   * Index into the kFlashCtrlInfoPageAttestationKeySeeds flash info page that
   * holds a seed for generating the ECC key pair.
   */
  uint32_t keygen_seed_idx;
  /**
   * Pointer to the keymgr dpe diversifier that is used when actuating the
   * keymgr's "output-generate" function to generate another ECC keygen seed
   * that will be sideloaded to OTBN.
   */
  const sc_keymgr_dpe_diversification_t *keymgr_dpe_diversifier;
  /**
   * Currently there is no way to control if the correct key was already
   * generated inside of keymgr_dpe slot. The program execution flow has to
   * guarantee the correct DPE context!
   */
  sc_keymgr_dpe_state_t required_keymgr_dpe_state;
} sc_keymgr_dpe_ecc_key_t;

/**
 * Wait for the key manager dpe to finish an operation.
 *
 * Polls the key manager dpe until it is no longer busy. If the operation
 * completed successfully, returns `kErrorOk`. If there was an error during the
 * operation, reads and clears the error code and returns
 * `kErrorKeymgrInternal`.
 *
 * @return `kErrorOk` if the status is either "idle" or the operation
 * finished with "done_successfully", `kErrorKeymgrInternal` otherwise.
 */
OT_WARN_UNUSED_RESULT
rom_error_t sc_keymgr_dpe_wait_until_done(void);

/**
 * Sets the context of the control register for the next command.
 *
 * @param exl_sw_binding Should additional hw bindings be used during the
 * next advance call. Only impact DPE context generation if either the
 * creator root key / creator int key / owner int key / owner key is being
 * generated.
 * @param ops The type of operation to execute next.
 * @param sel_src_slot Source slot when either advancing a DPE context inside
 * the slot or if an HW / SW key is being generated.
 * @param sel_dst_slot Destination slot in which the next advance call will
 * load the newly generated DPE context.
 * @param key_dest Determine the sideload port when deriving a HW key.
 */
void sc_keymgr_dpe_control_reg_set(
    const sc_keymgr_dpe_sw_binding_t exl_sw_binding, const uint32_t ops,
    const sc_keymgr_dpe_dest_t key_dest, uint32_t sel_src_slot,
    uint32_t sel_dst_slot);

/**
 * Start the pre-programmed operation.
 */
void sc_keymgr_dpe_start_operation(void);

/**
 * Sets the entropy reseed interval of the key manager dpe.
 *
 * @param reseed_interval Number of key manager dpe cycles before the
 * entropy is reseeded.
 */
void sc_keymgr_dpe_entropy_reseed_interval_set(uint16_t reseed_interval);

/**
 * Selects the engine used by the key manager dpe for key derivation.
 *
 * The selection only has an effect if the hardware is instantiated with
 * `KdfEngineSel = KdfEngineBoth`, otherwise the selection is ignored.
 *
 * The hardware only takes over the new selection while no operation is
 * ongoing. The write has no effect if the selection is locked.
 *
 * @param engine KDF engine to be used.
 */
void sc_keymgr_dpe_kdf_engine_set(sc_keymgr_dpe_kdf_engine_t engine);

/**
 * Verifies the KDF engine selection.
 *
 * Reads back `KDF_ENGINE_SHADOWED` and compares it with `expected_engine`.
 *
 * @param expected_engine Expected KDF engine.
 * @return `kErrorOk` if the selection matches `expected_engine`,
 * `kErrorKeymgrInternal` otherwise.
 */
OT_WARN_UNUSED_RESULT
rom_error_t sc_keymgr_dpe_kdf_engine_check(
    sc_keymgr_dpe_kdf_engine_t expected_engine);

/**
 * Locks the KDF engine selection until the next reset.
 *
 */
void sc_keymgr_dpe_kdf_engine_lock(void);

/**
 * Sets the key manager dpe software binding input.
 *
 * This function also clears and caches the value of the `SW_BINDING_REGWEN`
 * register in the `sec_mmio` expectations table. This register is unlocked
 * after a successful transaction. It is recommended to call
 * `sc_keymgr_dpe_sw_binding_unlock_wait()` after initiating a transition
 * to update its value in the `sec_mmio` expectations table.
 *
 * @param binding_value Software binding value
 */
void sc_keymgr_dpe_sw_binding_set(
    const keymgr_dpe_binding_value_t *binding_value);

/**
 * Blocks until the software binding registers are unlocked.
 *
 * This function can be called after `sc_keymgr_dpe_advance_state()` to wait
 * for the software binding registers to become available for writing and to
 * update the cached value of `SW_BINDING_REGWEN` register in the `sec_mmio`
 * expectations table.
 */
void sc_keymgr_dpe_sw_binding_unlock_wait(void);

/**
 * Sets the current max key version used to advance a DPE context.
 *
 * This function sets the current max key version. The subfield
 * max_key_version of each hardware slot is populated with this value
 * during an advance call which target the corresponding slot.
 *
 * @param max_key_ver Maximum key version
 */
void sc_keymgr_dpe_max_ver_set(uint32_t max_key_ver);

/**
 * Sets the key version used to generate a key.
 *
 * This version is compared against the max version stores in the subfield of
 * the source slot. Only if this version is smaller or equal to the max version
 * the key is generated.
 *
 * @param key_ver key version
 */
void sc_keymgr_dpe_key_ver_set(uint32_t key_ver);

/**
 * Sets all the slot policies for the next advance call.
 *
 * @param policy combined policy vector for the next advance call.
 */
void sc_keymgr_dpe_policy_set(sc_keymgr_dpe_policies_t policy);

/**
 * Reads the current working state of the key manager dpe without modifying
 * status or error registers.
 *
 * @return Current `sc_keymgr_dpe_state_t` reported by `WORKING_STATE`.
 */
sc_keymgr_dpe_state_t sc_keymgr_dpe_state_get(void);

/**
 * Returns the last `KEYMGR_DPE_ERR_CODE` value latched before W1C-clearing
 * during a driver status check or operation wait.
 *
 * Reset to `0` on `DONE_SUCCESS` and on a clean state check. Performs no MMIO
 * reads.
 *
 * @return Last latched `KEYMGR_DPE_ERR_CODE` register value.
 */
uint32_t sc_keymgr_dpe_err_code_get(void);

/**
 * Checks the state of the key manager and compares against the provided
 * value.
 *
 * @param expected_state Expected key manager dpe state.
 * @return `kErrorOk` if the key manager dpe is in `expected_state` and the
 * status is idle or success; otherwise returns `kErrorKeymgrInternal`.
 */
OT_WARN_UNUSED_RESULT
rom_error_t sc_keymgr_dpe_state_check(sc_keymgr_dpe_state_t expected_state);

/**
 * Generate a key manager dpe key and sideload to the requested block.
 *
 * Calls the key manager dpe to sideload a key into the requested hardware block
 * and waits until the operation is completed before returning.
 *
 * @param destination: Hardware destination for key material.
 * @param diversification Diversification input for the key derivation.
 * @return OK or error.
 */
OT_WARN_UNUSED_RESULT
rom_error_t sc_keymgr_dpe_generate_key(
    const sc_keymgr_dpe_dest_t destination,
    sc_keymgr_dpe_diversification_t diversification);

/**
 * Read the generated sw key.
 *
 * The caller ensure the pointer have sufficient space for the full
 * key in each share and that a key was successfully generated first.
 *
 * @param[out] share0 Pointer to store the first share of the generated key with
 * the required size defined in kScKeymgrDPEKeyNumWords.
 * @param[out] share1 Pointer to store the second share of the generated key
 * with the required size defined in kScKeymgrDPEKeyNumWords.
 * @return OK or `kErrorKeymgrInternal` if keymgr_dpe is not idle.
 */
OT_WARN_UNUSED_RESULT
rom_error_t sc_keymgr_dpe_read_key(uint32_t *share0, uint32_t *share1);

/**
 * Clear the requested sideloaded key slot.
 *
 * The entropy complex needs to be initialized before calling this function, so
 * that keymgr dpe can use it to clear the slot.
 *
 * @param destination Hardware block to clear key material.
 * @return OK or `kErrorKeymgrInternal` if keymgr_dpe is not idle.
 */
OT_WARN_UNUSED_RESULT
rom_error_t sc_keymgr_dpe_clear_key(sc_keymgr_dpe_dest_t destination);

/**
 * Advances the DPE context of one slot inside the keymgr_dpe.
 *
 * This function can only be called if the targeted key_slot has already
 * advanced four times. If the function is called sooner it will generate
 * invalid keys and the boot process will be corrupted. The function stalls at
 * the start if the keymgr dpe is not idle.
 *
 * The caller must ensure that this function finish successfully by calling
 * `sc_keymgr_dpe_wait_until_done()`.
 *
 * @param adv_data All required data to advance the key of one DPE Context.
 * @return The result of the advance call.
 */
OT_WARN_UNUSED_RESULT
rom_error_t sc_keymgr_dpe_advance_dpe_context(
    sc_keymgr_dpe_advance_data_t adv_data);

/**
 * Locks the load uds operation until the next reset.
 *
 * When this function is called then the function "sc_keymgr_dpe_load_uds" will
 * generate an error as the uds is locked. This lock can only be released by
 * resetting the device.
 *
 */
void sc_keymgr_dpe_lock_uds(void);

/**
 * Enforces the software binding as the only advance input until the next reset.
 *
 * Once called, every advance call from a parent slot that consumes hw binding
 * values must set `kScKeymgrDPEUseExclusiveSwBinding`, otherwise the
 * keymgr_dpe raises an `invalid_op` error and leaves the destination slot
 * untouched. Advance calls from later boot stages are not affected. This lock
 * can only be released by resetting the device. `ENFORCE_SW_BINDING` is
 * protected by `CFG_REGWEN` so the caller must make sure that the keymgr_dpe
 * is idle, otherwise this function fails with `kErrorKeymgrInternal`.
 *
 * @return `kErrorOk` if the lock reads back as `kMultiBitBool4True`,
 * `kErrorKeymgrInternal` otherwise.
 */
OT_WARN_UNUSED_RESULT
rom_error_t sc_keymgr_dpe_enforce_sw_binding(void);

/**
 * Load the UDS into an empty hw slot.
 *
 * Verifies that the selected hw slot is empty (not valid) before the load
 * operation. After the UDS is loaded the slot metadata is read back and
 * compared against the boot stage `kScKeymgrDPEBootStageCreator`, the default
 * UDS max key version (all-ones) and the default UDS policy.
 *
 * @param sel_dst_slot empty destination slot for the UDS.
 * @return `kErrorOk` on success. `kErrorKeymgrInternal` if the destination slot
 * is not empty, the load operation failed or the resulting slot metadata does
 * not match.
 */
OT_WARN_UNUSED_RESULT
rom_error_t sc_keymgr_dpe_load_uds(uint32_t sel_dst_slot);

/**
 * Executes the first advance call to load the UDS in the selected slot and
 * sets the keymgr_dpe FSM to available.
 *
 * After the advance the destination slot is verified: it must hold a valid
 * DPE context with boot stage `kScKeymgrDPEBootStageCreator`, the default UDS
 * max key version (all-ones) and the default UDS policy (allow child, no
 * export, erase parent, no keygen).
 *
 * Precondition: keymgr_dpe has to be in the state `kScKeymgrDPEStateReset`
 *
 * @param sel_dst_slot_uds DPE context slot for the UDS.
 * @return The result of the advance call. `kErrorKeymgrInternal` if the
 * resulting slot metadata does not match.
 */
OT_WARN_UNUSED_RESULT
rom_error_t sc_keymgr_dpe_advance_initial(const uint32_t sel_dst_slot_uds);

/**
 * Sets the binding registers / key version registers and advances the
 * UDS to the creator keys (sealing and attestation).
 *
 * First the sealing key is generated from the preloaded UDS while the UDS
 * is manually loaded a second time to generate the attestation key.
 * The sealing slot must clear `retain_parent`, while the attestation slot may
 * either erase or retain its parent depending on the downstream schedule. This
 * function blocks until the advance operation completes.
 *
 * After the advance the destination slots are verified: they must hold valid
 * DPE contexts with the requested max key version, policy and boot stage
 * `kScKeymgrDPEBootStageCreatorInt`.
 *
 * Precondition: keymgr_dpe has to be in the state `kScKeymgrDPEStateAvailable`
 *
 * @param adv_data_sealing All required data to advance the UDS to the
 * sealing owner key.
 * @param adv_data_attestation All required data to advance the UDS to the
 * attestation owner key.
 * @return The result of the advance call. `kErrorKeymgrInternal` if the
 * resulting slot metadata does not match.
 */
OT_WARN_UNUSED_RESULT
rom_error_t sc_keymgr_dpe_advance_creator(
    sc_keymgr_dpe_advance_data_t adv_data_sealing,
    sc_keymgr_dpe_advance_data_t adv_data_attestation);

/**
 * Sets the binding registers / key version registers and advances the
 * creator keys to the creator int keys (sealing and attestation).
 *
 * The sealing slot must advance in-place (`sel_src_slot == sel_dst_slot`) with
 * `retain_parent` cleared. The attestation slot may advance in-place or into an
 * empty destination slot according to its source slot's stored `retain_parent`
 * policy, and may set either `EraseParent` or `RetainParent` on the child.
 * This function blocks until the advance operation completes.
 *
 * After the advance the destination slots are verified: they must hold valid
 * DPE contexts with the requested max key version, policy and boot stage
 * `kScKeymgrDPEBootStageOwnerInt`.
 *
 * Precondition: keymgr_dpe has to be in the state `kScKeymgrDPEStateAvailable`
 *
 * @param adv_data_sealing All required data for the sealing key.
 * @param adv_data_attestation All required data for the attestation key.
 * @return The result of the advance call. `kErrorKeymgrInternal` if the
 * resulting slot metadata does not match.
 */
OT_WARN_UNUSED_RESULT
rom_error_t sc_keymgr_dpe_advance_creator_int(
    sc_keymgr_dpe_advance_data_t adv_data_sealing,
    sc_keymgr_dpe_advance_data_t adv_data_attestation);

/**
 * Sets the binding registers / key version registers and advances the
 * creator int keys to the owner int keys (sealing and attestation).
 *
 * The sealing slot must advance in-place (`sel_src_slot == sel_dst_slot`) with
 * `retain_parent` cleared. The attestation slot may advance in-place or into an
 * empty destination slot according to its source slot's stored `retain_parent`
 * policy, and may set either `EraseParent` or `RetainParent` on the child.
 * This function blocks until the advance operation completes.
 *
 * After the advance the destination slots are verified: they must hold valid
 * DPE contexts with the requested max key version, policy and boot stage
 * `kScKeymgrDPEBootStageOwner`.
 *
 * Precondition: keymgr_dpe has to be in the state `kScKeymgrDPEStateAvailable`
 *
 * @param adv_data_sealing All required data for the sealing key.
 * @param adv_data_attestation All required data for the attestation key.
 * @return The result of the advance call. `kErrorKeymgrInternal` if the
 * resulting slot metadata does not match.
 */
OT_WARN_UNUSED_RESULT
rom_error_t sc_keymgr_dpe_advance_owner_int(
    sc_keymgr_dpe_advance_data_t adv_data_sealing,
    sc_keymgr_dpe_advance_data_t adv_data_attestation);

/**
 * Sets the binding registers / key version registers and advances the
 * owner int keys to the owner keys (sealing and attestation).
 *
 * The sealing slot must advance in-place (`sel_src_slot == sel_dst_slot`). The
 * attestation slot may advance in-place or into an empty destination slot
 * according to its source slot's stored `retain_parent` policy. This function
 * blocks until the advance operation completes.
 *
 * After the advance the destination slots are verified: they must hold valid
 * DPE contexts with the requested max key version, policy and boot stage
 * `kScKeymgrDPEBootStageRuntime`.
 *
 * Precondition: keymgr_dpe has to be in the state `kScKeymgrDPEStateAvailable`
 *
 * @param adv_data_sealing All required data for the sealing key.
 * @param adv_data_attestation All required data for the attestation key.
 * @return The result of the advance call. `kErrorKeymgrInternal` if the
 * resulting slot metadata does not match.
 */
OT_WARN_UNUSED_RESULT
rom_error_t sc_keymgr_dpe_advance_owner(
    sc_keymgr_dpe_advance_data_t adv_data_sealing,
    sc_keymgr_dpe_advance_data_t adv_data_attestation);

/**
 * Erase the DPE context of any slot
 *
 * This function blocks until the erase operation has finished and then reads
 * back the slot metadata to verify the `valid` bit is cleared.
 *
 * @param sel_dst_slot selected DPE context to erase.
 * @return The result of the erase call. `kErrorKeymgrInternal` if the
 * operation failed, `sel_dst_slot` is out of range or the slot is still valid.
 */
OT_WARN_UNUSED_RESULT
rom_error_t sc_keymgr_dpe_erase_slot(uint32_t sel_dst_slot);

/**
 * Reads back the metadata of a keymgr_dpe HW slot.
 *
 * @param slot Index of the HW slot to read metadata from.
 * @param[out] metadata The maximum key version, boot stage, slot policy and
 * validity of the DPE context held in `slot`.
 * @return `kErrorOk` on success, `kErrorKeymgrInternal` if `slot` is out of
 * range.
 */
OT_WARN_UNUSED_RESULT
rom_error_t sc_keymgr_dpe_get_metadata(uint32_t slot,
                                       sc_keymgr_dpe_metadata_t *metadata);

/**
 * Checks that a keymgr_dpe HW slot holds a valid DPE context with the
 * expected maximum key version, boot stage and slot policy.
 *
 * @param slot Index of the HW slot to check.
 * @param expected_max_key_version Expected maximum key version for the DPE
 * context held in `slot`.
 * @param expected_boot_stage Expected boot stage for the DPE context held in
 * `slot`.
 * @param expected_policy Expected policy for the DPE context held in `slot`.
 * @return `kErrorOk` if `slot` is in range, holds a valid DPE context and
 * matches `expected_max_key_version`, `expected_boot_stage` and
 * `expected_policy`, `kErrorKeymgrInternal` otherwise.
 */
OT_WARN_UNUSED_RESULT
rom_error_t sc_keymgr_dpe_check_metadata(
    uint32_t slot, uint32_t expected_max_key_version,
    sc_keymgr_dpe_boot_stage_t expected_boot_stage,
    const sc_keymgr_dpe_policies_t *expected_policy);

/**
 * Discovers the unique active non-zero attestation slot for `stage`.
 *
 * Checks that `WORKING_STATE == kScKeymgrDPEStateAvailable` and scans
 * `KEYMGR_DPE_METADATA_HIGH[1..KEYMGR_DPE_PARAM_NUM_MAX_HW_SLOT-1]` (skipping
 * sealing Slot 0) for a valid context whose `boot_stage` equals `stage`.
 * Fails closed with `kErrorDiceKeymgrSlotInvalid` if `keymgr_dpe` is not
 * available, `slot` is NULL, or the number of matching slots is not exactly 1.
 *
 * @param stage Target DPE boot stage to locate.
 * @param[out] slot Discovered hardware slot index.
 * @return `kErrorOk` if a unique slot matches, `kErrorDiceKeymgrSlotInvalid`
 * otherwise.
 */
OT_WARN_UNUSED_RESULT
rom_error_t sc_keymgr_dpe_find_active_slot(sc_keymgr_dpe_boot_stage_t stage,
                                           uint32_t *slot);

/**
 * Advances the keymgr dpe into the disable state.
 *
 * All keys stored in the sideloaded interface are continuously scrambled.
 *
 * @return OK or error.
 */
OT_WARN_UNUSED_RESULT
rom_error_t sc_keymgr_dpe_disable(void);

/**
 * Generate a key manager key and sideload to the OTBN block.
 *
 * Calls the key manager to sideload a key into the OTBN hardware block and
 * waits until the operation is completed before returning.
 *
 * @param diversification Diversification input for the key derivation.
 * @return OK or error.
 */
OT_WARN_UNUSED_RESULT
rom_error_t sc_keymgr_dpe_generate_key_otbn(
    sc_keymgr_dpe_diversification_t diversification);

/**
 * Clear OTBN's sideloaded key slot.
 *
 * The entropy complex needs to be initialized before calling this function, so
 * that keymgr dpe can use it to clear the slot.
 *
 * @return OK or error.
 */
OT_WARN_UNUSED_RESULT
rom_error_t sc_keymgr_dpe_clear_sideload_key_otbn(void);

#ifdef __cplusplus
}
#endif

#endif  // OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_DRIVERS_KEYMGR_DPE_H_
