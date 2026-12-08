// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/silicon_creator/rom_ext/rom_ext_verify.h"

#include <string.h>

#include "sw/device/lib/base/hardened.h"
#include "sw/device/silicon_creator/lib/base/boot_measurements.h"
#include "sw/device/silicon_creator/lib/boot_data.h"
#include "sw/device/silicon_creator/lib/dbg_print.h"
#include "sw/device/silicon_creator/lib/drivers/rnd.h"
#include "sw/device/silicon_creator/lib/error.h"
#include "sw/device/silicon_creator/lib/manifest.h"
#include "sw/device/silicon_creator/lib/ownership/isfb.h"
#include "sw/device/silicon_creator/lib/ownership/owner_block.h"
#include "sw/device/silicon_creator/lib/ownership/owner_verify.h"
#include "sw/device/silicon_creator/lib/sigverify/ecdsa_p256_key.h"
#include "sw/device/silicon_creator/lib/sigverify/usage_constraints.h"
#include "sw/device/silicon_creator/rom_ext/rom_ext_boot_policy.h"
#include "sw/device/silicon_creator/rom_ext/rom_ext_manifest.h"

OT_WARN_UNUSED_RESULT
rom_error_t rom_ext_verify(const manifest_t *manifest, char slot_id,
                           const boot_data_t *boot_data, uint32_t *flash_exec,
                           owner_application_keyring_t *keyring,
                           size_t *verify_key, owner_config_t *owner_config,
                           uint32_t *isfb_check_count) {
  HARDENED_RETURN_IF_ERROR(
      rom_ext_boot_policy_manifest_check(manifest, boot_data));

  uint32_t key_id =
      sigverify_ecdsa_p256_key_id_get(&manifest->ecdsa_public_key);
  // Check if there is an SPX+ key.
  const manifest_ext_spx_key_t *ext_spx_key = NULL;
  const manifest_ext_spx_signature_t *ext_spx_signature = NULL;
  rom_error_t spx_err = manifest_ext_get_spx_key(manifest, &ext_spx_key);
  spx_err += manifest_ext_get_spx_signature(manifest, &ext_spx_signature);
  switch ((uint32_t)spx_err) {
    case kErrorOk * 2:
      // Both extensions present: valid SPX+ signature.
      key_id ^= sigverify_spx_key_id_get(&ext_spx_key->key);
      break;
    case kErrorManifestBadExtension * 2:
      // Both extensions absent: ECDSA only.
      break;
    default:
      // One present, one absent: bad configuration.
      return kErrorManifestBadExtension;
  }

  *verify_key = SIZE_MAX;
  HARDENED_RETURN_IF_ERROR(owner_keyring_find_key(keyring, key_id, verify_key));
  HARDENED_CHECK_LT(*verify_key, keyring->length);
  uint32_t key_alg = keyring->key[*verify_key]->key_alg;

  if (slot_id) {
    dbg_printf("verify: Slot%c;key%u;%C;%C\r\n", slot_id, (uint32_t)*verify_key,
               key_alg, keyring->key[*verify_key]->key_domain);
  }

  const void *msg_prefix_1 = NULL;
  size_t msg_prefix_1_len = 0;
  uint32_t actual_base = (uint32_t)(uintptr_t)manifest;
  if (manifest->address_translation == kHardenedBoolTrue) {
    actual_base = (uint32_t)owner_vma_get((uintptr_t)manifest);
  }

  if (manifest->manifest_version.major == kManifestVersionMajor3) {
    msg_prefix_1 = &actual_base;
    msg_prefix_1_len = sizeof(actual_base);
  }

  memset(boot_measurements.bl0.data, (int)rnd_uint32(),
         sizeof(boot_measurements.bl0.data));

  hmac_sha256_init();
  hmac_sha256_update(msg_prefix_1, msg_prefix_1_len);
  // Hash usage constraints.
  manifest_usage_constraints_t usage_constraints_from_hw;
  sigverify_usage_constraints_get(
      manifest->usage_constraints.selector_bits |
          keyring->key[*verify_key]->usage_constraint,
      &usage_constraints_from_hw);
  hmac_sha256_update(&usage_constraints_from_hw,
                     sizeof(usage_constraints_from_hw));
  // Hash the remaining part of the image.
  manifest_digest_region_t digest_region = manifest_digest_region_get(manifest);
  hmac_sha256_update(digest_region.start, digest_region.length);
  // TODO(#19596): add owner configuration block to measurement.
  // Verify signature
  hmac_sha256_process();
  hmac_digest_t act_digest;
  hmac_sha256_final(&act_digest);

  static_assert(sizeof(boot_measurements.bl0) == sizeof(act_digest),
                "Unexpected BL0 digest size.");
  memcpy(&boot_measurements.bl0, &act_digest, sizeof(boot_measurements.bl0));

  // Verify the selected key category matches the manifest SPX+ extensions.
  key_alg = keyring->key[*verify_key]->key_alg;
  uint32_t category = key_alg & kOwnershipKeyAlgCategoryMask;
  if (launder32(category) == kOwnershipKeyAlgCategoryEcdsa) {
    HARDENED_CHECK_EQ(category, kOwnershipKeyAlgCategoryEcdsa);
    if (launder32((uint32_t)spx_err) != kErrorManifestBadExtension * 2) {
      return kErrorManifestBadExtension;
    }
    HARDENED_CHECK_EQ((uint32_t)spx_err, kErrorManifestBadExtension * 2);
    rom_error_t spx_key_recheck =
        manifest_ext_get_spx_key(manifest, &ext_spx_key);
    HARDENED_CHECK_EQ(spx_key_recheck, kErrorManifestBadExtension);
  } else {
    HARDENED_CHECK_NE(category, kOwnershipKeyAlgCategoryEcdsa);
    if (launder32((uint32_t)spx_err) != kErrorOk * 2) {
      return kErrorManifestBadExtension;
    }
  }

  RETURN_IF_ERROR(owner_verify(
      key_alg, &keyring->key[*verify_key]->data, &manifest->ecdsa_signature,
      &ext_spx_signature->signature, msg_prefix_1, msg_prefix_1_len,
      &usage_constraints_from_hw, sizeof(usage_constraints_from_hw),
      digest_region.start, digest_region.length, &act_digest, flash_exec));

  // Perform ISFB checks if the extension is present.
  RETURN_IF_ERROR(
      isfb_check_and_verify(manifest, owner_config, isfb_check_count));

  // This is given that we are expected to perform redundant checks on
  // `flash_exec` and `isfb_check_count`. This is also the reason why don't use
  // `HARDENED_RETURN_IF_ERROR` in the `owner_verify` and `isfb_boot_request`
  // calls.
  return kErrorOk;
}
