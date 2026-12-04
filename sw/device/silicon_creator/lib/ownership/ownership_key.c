// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/silicon_creator/lib/ownership/ownership_key.h"

#include "sw/device/lib/arch/device.h"
#include "sw/device/lib/base/hardened.h"
#include "sw/device/lib/base/hardened_memory.h"
#include "sw/device/silicon_creator/lib/drivers/keymgr_dpe.h"
#include "sw/device/silicon_creator/lib/drivers/kmac.h"
#include "sw/device/silicon_creator/lib/nonce.h"
#include "sw/device/silicon_creator/lib/nvm_ctrl.h"
#include "sw/device/silicon_creator/lib/ownership/owner_block.h"
#include "sw/device/silicon_creator/lib/ownership/owner_verify.h"

/**
 * Keymgr dpe constant
 */
// TODO(#30777): Replace the hard-coded slot number
// Slot Number must match with the ones defined in dice_chain.c!
// Pre-defined slot id for the attestation / sealing key chain
enum {
  /**
   * Keymgr DPE default slot for sealing context
   */
  kKeymgrDPESealSlot = 0,
  /**
   * Keymgr DPE default slot for attestation context
   */
  kKeymgrDPEAttestSlot = 1,
};

OT_WEAK const owner_keydata_t *const kNoOwnerRecoveryKey;

static bool is_signature_empty(const owner_signature_t *signature) {
  for (size_t i = 0; i < ARRAYSIZE(signature->raw); ++i) {
    if (signature->raw[i] != 0)
      return false;
  }
  return true;
}

const owner_detached_signature_t *ownership_signature_scan(
    uintptr_t start, size_t length, uint32_t command, const nonce_t *nonce) {
  if (length < sizeof(owner_detached_signature_t))
    return NULL;
  length -= sizeof(owner_detached_signature_t);
  uintptr_t end = start + length;
  // The nonce in the detached signature is not cryptographically bound. It is
  // merely a token to uniquely identify a detached signature block and not
  // confuse it with any other block that may be left over in flash. We'll
  // allow a nonce of zero as a wildcard to match any detached signature block.
  const nonce_t zero = {0};
  while (start < end) {
    const owner_detached_signature_t *sig =
        (const owner_detached_signature_t *)start;
    if (sig->header.tag == kTlvTagDetachedSignature &&
        sig->header.length == sizeof(owner_detached_signature_t) &&
        sig->header.version.major == 0 && sig->command == command &&
        sig->algorithm != kOwnershipKeyAlgHybridMldsa87 &&
        (nonce_equal(&sig->nonce, &zero) || nonce_equal(&sig->nonce, nonce))) {
      return sig;
    }
    start += NVM_BYTES_PER_PAGE;
  }
  return NULL;
}

rom_error_t ownership_key_validate(size_t page, ownership_key_t key,
                                   uint32_t command, const nonce_t *nonce,
                                   const owner_signature_t *signature,
                                   const void *message, size_t len,
                                   uint32_t *nvm_exec) {
  const ecdsa_p256_signature_t *ecdsa = NULL;
  const sigverify_spx_signature_t *spx = NULL;
  uint32_t key_alg = owner_page[page].ownership_key_alg;
  if (key_alg == kOwnershipKeyAlgHybridMldsa87) {
    // ML-DSA-87 is supported only for APPK verification, not owner/boot_svc
    // keys.
    return kErrorOwnershipInvalidAlgorithm;
  }
  if (!is_signature_empty(signature)) {
    if (key_alg != kOwnershipKeyAlgEcdsaP256) {
      return kErrorOwnershipInvalidAlgorithm;
    }
    ecdsa = &signature->ecdsa;
  } else {
    const owner_detached_signature_t *detached = ownership_signature_scan(
        NVM_DATA_BASE_ADDR, NVM_DATA_SIZE_BYTES, command, nonce);
    if (detached == NULL) {
      return kErrorOwnershipSignatureNotFound;
    }
    if (detached->algorithm != key_alg) {
      return kErrorOwnershipInvalidAlgorithm;
    }
    uint32_t category =
        owner_page[page].ownership_key_alg & kOwnershipKeyAlgCategoryMask;
    switch (category) {
      case kOwnershipKeyAlgCategoryEcdsa:
        ecdsa = &detached->signature.ecdsa;
        break;
      case kOwnershipKeyAlgCategorySpx:
        spx = &detached->signature.spx;
        break;
      case kOwnershipKeyAlgCategoryHybrid:
        ecdsa = &detached->signature.hybrid.ecdsa;
        spx = &detached->signature.hybrid.spx;
        break;
      default:
        return kErrorOwnershipInvalidAlgorithm;
    }
  }
  hmac_digest_t digest;
  hmac_sha256(message, len, &digest);

  const struct {
    ownership_key_t mask;
    const owner_keydata_t *key;
  } keys[] = {
      {kOwnershipKeyUnlock, &owner_page[page].unlock_key},
      {kOwnershipKeyActivate, &owner_page[page].activate_key},
      {kOwnershipKeyRecovery, kNoOwnerRecoveryKey},
      {0, &owner_page[page].owner_key},
  };
  for (size_t i = 0; i < ARRAYSIZE(keys); ++i) {
    if (keys[i].key != NULL && (key & keys[i].mask) == keys[i].mask) {
      if (owner_verify(key_alg, keys[i].key, ecdsa, spx, NULL, 0, NULL, 0,
                       message, len, &digest, nvm_exec) == kErrorOk) {
        return kErrorOk;
      }
    }
  }
  return kErrorOwnershipInvalidSignature;
}

// Tracks whether `ownership_seal_clear()` has invalidated the KMAC sideload
// key in the current boot stage. Initialized to false because `IMM_ROM_EXT`
// sideloads the sealing key before transferring control to mutable `ROM_EXT`.
static hardened_bool_t seal_cleared = kHardenedBoolFalse;

rom_error_t ownership_seal_init(void) {
  // Note: The sealing key src slot has to match the value in the
  // dice_chain.c file, otherwise the key is derived from the wrong context.
  const sc_keymgr_dpe_diversification_t diversifier = {
      .salt = {4004, 8008, 8080, 1802, 6800, 6502, 6809, 8088},
      .version = 0,
      .sel_src_slot = kKeymgrDPESealSlot,
  };
  HARDENED_RETURN_IF_ERROR(
      sc_keymgr_dpe_generate_key(kScKeymgrDPEDestKmac, diversifier));
  seal_cleared = kHardenedBoolFalse;
  return kErrorOk;
}

rom_error_t ownership_seal_clear(void) {
  seal_cleared = kHardenedBoolTrue;
  return sc_keymgr_dpe_clear_key(kScKeymgrDPEDestKmac);
}

static rom_error_t seal_generate(const owner_block_t *page, uint32_t *seal) {
  // Do not start a sideloaded KMAC operation unless keymgr_dpe is Available
  // and the KMAC sealing key has not been cleared in this stage; issuing
  // CMD.START with keymgr_key_i.valid == 0 wedges KMAC in StErrorAwaitSw
  // (ErrKeyNotValid) and breaks subsequent SHAKE256/ML-DSA operations.
  if (launder32(seal_cleared) != kHardenedBoolFalse ||
      launder32(sc_keymgr_dpe_state_get()) != kScKeymgrDPEStateAvailable) {
    return kErrorKeymgrInternal;
  }
  HARDENED_CHECK_EQ(seal_cleared, kHardenedBoolFalse);
  HARDENED_CHECK_EQ(sc_keymgr_dpe_state_get(), kScKeymgrDPEStateAvailable);

  size_t sealed_len = offsetof(owner_block_t, seal);
  HARDENED_RETURN_IF_ERROR(kmac_kmac256_hw_configure());
  kmac_kmac256_set_prefix("Ownership", 9);
  HARDENED_RETURN_IF_ERROR(kmac_kmac256_start());
  kmac_kmac256_absorb(page, sealed_len);
  return kmac_kmac256_final(seal, ARRAYSIZE(page->seal));
}

rom_error_t ownership_seal_page(size_t page) {
  owner_block_t *data = &owner_page[page];
  return seal_generate(data, data->seal);
}

rom_error_t ownership_seal_check(size_t page) {
  owner_block_t *data = &owner_page[page];
  uint32_t check[ARRAYSIZE(data->seal)];
  HARDENED_RETURN_IF_ERROR(seal_generate(data, check));
  hardened_bool_t result =
      hardened_memeq(data->seal, check, ARRAYSIZE(data->seal));
  if (result == kHardenedBoolTrue) {
    // Translate to kErrorOk.  A cast is sufficient because kHardenedBoolTrue
    // and kErrorOk have the same bit pattern.
    return (rom_error_t)result;
  }
  return kErrorOwnershipInvalidInfoPage;
}

static void reverse(void *buf, size_t len) {
  char *x = (char *)buf;
  char *y = x + len - 1;
  for (; x < y; ++x, --y) {
    char t = *x;
    *x = *y;
    *y = t;
  }
}

static void secret_page_enable(multi_bit_bool_t read, multi_bit_bool_t write) {
  nvm_ctrl_info_perms_set(kNvmInfoPageOwnerSecret,
                          (nvm_page_perms_t){.read = (uint32_t)read,
                                             .write = (uint32_t)write,
                                             .erase = (uint32_t)write});
}

rom_error_t ownership_secret_new(uint32_t prior_key_alg,
                                 const owner_keydata_t *prior_owner_key) {
  owner_secret_page_t secret;

  secret_page_enable(/*read=*/kMultiBitBool4True, /*write=*/kMultiBitBool4True);
  rom_error_t error = nvm_ctrl_info_read(
      kNvmInfoPageOwnerSecret, 0, sizeof(secret) / sizeof(uint32_t), &secret);
  if (error != kErrorOk) {
    if (kDeviceType == kDeviceSilicon) {
      // This should never happen on silicon because this page is initialized
      // during personalization.
      goto exitproc;
    } else {
      // This should only happen on the FPGA during the first ownership
      // transfer.
      HARDENED_CHECK_NE(error, kErrorOk);
      HARDENED_CHECK_NE(kDeviceType, kDeviceSilicon);
      error = nvm_ctrl_info_erase(kNvmInfoPageOwnerSecret);
      memset(&secret, 0xFF, sizeof(secret));
    }
  }
  if (error != kErrorOk)
    goto exitproc;

  // Compute the ownership hash chain:
  // owner_history = HASH(owner_history || new_owner_key)
  hmac_sha256_init();
  hmac_sha256_update(&secret.owner_history, sizeof(secret.owner_history));
  size_t keysz = sizeof(*prior_owner_key);
  switch (prior_key_alg & kOwnershipKeyAlgCategoryMask) {
    case kOwnershipKeyAlgCategoryEcdsa:
      keysz = sizeof(prior_owner_key->ecdsa);
      break;
    case kOwnershipKeyAlgCategorySpx:
      keysz = sizeof(prior_owner_key->spx);
      break;
    case kOwnershipKeyAlgCategoryHybrid:
      keysz = sizeof(prior_owner_key->hybrid);
      break;
    default:;
  }
  hmac_sha256_update(prior_owner_key, keysz);
  hmac_sha256_process();
  hmac_sha256_final(&secret.owner_history);
  // TODO(cfrantz): when merging to master, use the big-endian form of
  // the sha256 function to avoid the reversal operation at the end.
  reverse(&secret.owner_history, sizeof(secret.owner_history));

  // Generate a new owner secret seed.  This will completely disconnect
  // the keymgr state from the previous owner's keymgr state.
  // We hash the previous owner entropy with the new owner key.
  // owner_secret = HASH(owner_secret || new_owner_key)
  // TODO: is this sufficient, or should we generate new entropy?
  hmac_sha256_init();
  hmac_sha256_update(&secret.owner_secret, sizeof(secret.owner_secret));
  hmac_sha256_update(prior_owner_key, keysz);
  hmac_sha256_process();
  hmac_sha256_final(&secret.owner_secret);

  error = nvm_ctrl_info_erase(kNvmInfoPageOwnerSecret);
  if (error != kErrorOk)
    goto exitproc;
  error = nvm_ctrl_info_write(kNvmInfoPageOwnerSecret, 0,
                              sizeof(secret) / sizeof(uint32_t), &secret);

exitproc:
  secret_page_enable(/*read=*/kMultiBitBool4False,
                     /*write=*/kMultiBitBool4False);
  return error;
}

rom_error_t ownership_history_get(uint32_t ownership_transfers,
                                  hmac_digest_t *history) {
  secret_page_enable(/*read=*/kMultiBitBool4True,
                     /*write=*/kMultiBitBool4False);
  rom_error_t error = nvm_ctrl_info_read(
      kNvmInfoPageOwnerSecret, offsetof(owner_secret_page_t, owner_history),
      sizeof(*history) / sizeof(uint32_t), history);
  secret_page_enable(/*read=*/kMultiBitBool4False,
                     /*write=*/kMultiBitBool4False);

  // Set history to all ones if there have not been any ownership_transfers yet.
  if (error != kErrorOk ||
      (kDeviceType != kDeviceSilicon && ownership_transfers == 0)) {
    // If there was an error reading the history, use all ones as a result.
    memset(history, 0xFF, sizeof(*history));
  }
  return error;
}

rom_error_t ownership_secret_update(boot_data_t *bootdata) {
  uint32_t prior_key_alg = owner_page[0].ownership_key_alg;
  const owner_keydata_t *prior_owner_key = &owner_page[0].owner_key;
  HARDENED_RETURN_IF_ERROR(
      ownership_secret_new(prior_key_alg, prior_owner_key));
  bootdata->ownership_transfers += 1;

  return kErrorOk;
}
