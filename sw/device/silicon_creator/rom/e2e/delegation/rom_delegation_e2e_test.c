// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include <stdbool.h>
#include <stdint.h>

#include "sw/device/lib/base/hardened.h"
#include "sw/device/lib/base/mmio.h"
#include "sw/device/lib/dif/dif_keymgr_dpe.h"
#include "sw/device/lib/runtime/log.h"
#include "sw/device/lib/testing/keymgr_dpe_testutils.h"
#include "sw/device/lib/testing/test_framework/check.h"
#include "sw/device/lib/testing/test_framework/ottf_alerts.h"
#include "sw/device/lib/testing/test_framework/ottf_main.h"
#include "sw/device/silicon_creator/lib/boot_data.h"
#include "sw/device/silicon_creator/lib/boot_log.h"
#include "sw/device/silicon_creator/lib/drivers/keymgr_dpe.h"
#include "sw/device/silicon_creator/lib/drivers/retention_sram.h"
#include "sw/device/silicon_creator/lib/error.h"
#include "sw/device/silicon_creator/lib/manifest.h"
#include "sw/device/silicon_creator/lib/manifest_def.h"
#include "sw/device/silicon_creator/lib/ownership/datatypes.h"

#include "hw/top/keymgr_dpe_regs.h"  // Generated.
#include "hw/top_earlgrey/sw/autogen/top_earlgrey.h"

OTTF_DEFINE_TEST_CONFIG();

#ifndef EXPECTED_ROM_EXT_SLOT
#define EXPECTED_ROM_EXT_SLOT kBootSlotA
#endif

#ifndef EXPECTED_TIER0_SLOT
#define EXPECTED_TIER0_SLOT 2u
#endif

#ifndef EXPECTED_DEPTH
#define EXPECTED_DEPTH 1u
#endif

#ifndef EXPECTED_KEY_DOMAIN
#define EXPECTED_KEY_DOMAIN kOwnerAppDomainProd
#endif

#ifndef EXPECTED_ALLOW_SECVER_RATCHET
#define EXPECTED_ALLOW_SECVER_RATCHET kHardenedBoolTrue
#endif

#ifndef CHECK_KEYMGR_DPE
#define CHECK_KEYMGR_DPE 0
#endif

enum {
  kKeymgrDPESealSlot = 0,
  kKeymgrDPEAttestSlot = 1,
  kKeymgrDPEBootStageCreatorInt = 1,
};

#if CHECK_KEYMGR_DPE
static void verify_keymgr_dpe(void) {
  dif_keymgr_dpe_t keymgr_dpe;
  CHECK_DIF_OK(dif_keymgr_dpe_init(
      mmio_region_from_addr(TOP_EARLGREY_KEYMGR_DPE_BASE_ADDR), &keymgr_dpe));

  // Verify Mask ROM initialized KeyMgr DPE to Available and latched both
  // primary UDS and secondary root key reload locks.
  CHECK_STATUS_OK(keymgr_dpe_testutils_check_state(
      &keymgr_dpe, kDifKeymgrDpeStateAvailable));
  CHECK(sc_keymgr_dpe_check_uds_locked() == kErrorOk,
        "Expected KeyMgr DPE UDS and secondary root key locks to be engaged.");

  const manifest_t *manifest = manifest_def_get();
  const uint32_t kRomDefaultPolicy =
      (1u << KEYMGR_DPE_SLOT_POLICY_ALLOW_CHILD_BIT) |
      (1u << KEYMGR_DPE_SLOT_POLICY_ALLOW_KEYGEN_BIT);
  CHECK_STATUS_OK(keymgr_dpe_testutils_check_metadata(
      &keymgr_dpe, kKeymgrDPESealSlot, manifest->max_key_version,
      kKeymgrDPEBootStageCreatorInt, kRomDefaultPolicy));
  CHECK_STATUS_OK(keymgr_dpe_testutils_check_metadata(
      &keymgr_dpe, kKeymgrDPEAttestSlot, manifest->max_key_version,
      kKeymgrDPEBootStageCreatorInt, kRomDefaultPolicy));

  // Derive deterministic SW keys from Slot 0 (Sealing) and Slot 1
  // (Attestation) using identical salt/version so any difference across boots
  // comes purely from Mask ROM's dual-slot binding diversification.
  dif_keymgr_dpe_generate_params_t gen_param = {
      .key_dest = kDifKeymgrDpeKeyDestNone,
      .sideload_key = false,
      .salt = {0xb6521d8f, 0x13a0e876, 0x1ca1567b, 0xb4fb0fdf, 0x9f89bc56,
               0x4bd127c7, 0x322288d8, 0xde919d54},
      .version = manifest->max_key_version,
      .slot_src_sel = kKeymgrDPESealSlot,
  };

  dif_keymgr_dpe_output_t seal_out;
  CHECK_STATUS_OK(keymgr_dpe_testutils_generate_key(&keymgr_dpe, &gen_param));
  CHECK_DIF_OK(dif_keymgr_dpe_read_output(&keymgr_dpe, &seal_out));

  gen_param.slot_src_sel = kKeymgrDPEAttestSlot;
  dif_keymgr_dpe_output_t attest_out;
  CHECK_STATUS_OK(keymgr_dpe_testutils_generate_key(&keymgr_dpe, &gen_param));
  CHECK_DIF_OK(dif_keymgr_dpe_read_output(&keymgr_dpe, &attest_out));

  uint32_t seal_key[8];
  uint32_t attest_key[8];
  bool slots_equal = true;
  for (size_t i = 0; i < ARRAYSIZE(seal_key); ++i) {
    seal_key[i] = seal_out.value[0][i] ^ seal_out.value[1][i];
    attest_key[i] = attest_out.value[0][i] ^ attest_out.value[1][i];
    if (seal_key[i] != attest_key[i]) {
      slots_equal = false;
    }
  }
  LOG_INFO("KEYMGR_SLOT0_SEAL: %08x%08x%08x%08x%08x%08x%08x%08x", seal_key[0],
           seal_key[1], seal_key[2], seal_key[3], seal_key[4], seal_key[5],
           seal_key[6], seal_key[7]);
  LOG_INFO("KEYMGR_SLOT1_ATTEST: %08x%08x%08x%08x%08x%08x%08x%08x",
           attest_key[0], attest_key[1], attest_key[2], attest_key[3],
           attest_key[4], attest_key[5], attest_key[6], attest_key[7]);
  CHECK(!slots_equal,
        "Expected distinct Slot 0 (sealing) and Slot 1 (attestation) keys.");

  // Erase Slot 0 and attempt to reload raw UDS via `sc_keymgr_dpe_load_uds()`.
  // Hardware MUST reject the operation with `ERR_CODE.INVALID_OP` and raise
  // `kTopEarlgreyAlertIdKeymgrDpeRecovOperationErr` because Mask ROM locked
  // `LOAD_ROOT_KEY_LOCK` before jumping here.
  CHECK(sc_keymgr_dpe_erase_slot(kKeymgrDPESealSlot) == kErrorOk,
        "Failed to erase KeyMgr DPE Slot 0.");
  CHECK_STATUS_OK(ottf_alerts_expect_alert_start(
      kTopEarlgreyAlertIdKeymgrDpeRecovOperationErr));
  rom_error_t uds_err = sc_keymgr_dpe_load_uds(kKeymgrDPESealSlot);
  CHECK_STATUS_OK(ottf_alerts_expect_alert_finish(
      kTopEarlgreyAlertIdKeymgrDpeRecovOperationErr));
  CHECK(uds_err == kErrorKeymgrInternal,
        "Expected sc_keymgr_dpe_load_uds(0) to fail with kErrorKeymgrInternal "
        "(0x%08x), got 0x%08x",
        kErrorKeymgrInternal, uds_err);

  sc_keymgr_dpe_metadata_t slot0_meta;
  CHECK(sc_keymgr_dpe_get_metadata(kKeymgrDPESealSlot, &slot0_meta) == kErrorOk,
        "Failed to read Slot 0 metadata.");
  CHECK(slot0_meta.valid == kHardenedBoolFalse,
        "KeyMgr DPE Slot 0 must remain invalid after blocked UDS reload.");
  LOG_INFO("KEYMGR_UDS_LOCK_VERIFIED: load_uds_err=0x%08x", uds_err);
}
#endif

bool test_main(void) {
  const boot_log_t *boot_log = &retention_sram_get()->creator.boot_log;
  CHECK(boot_log_check(boot_log) == kErrorOk,
        "boot_log digest verification failed.");

  LOG_INFO(
      "DELEGATION_BOOT_LOG: slot=0x%08x tier0_slot=%u depth=%u "
      "key_domain=0x%08x allow_secver_ratchet=0x%08x",
      boot_log->rom_ext_slot, boot_log->reserved[0], boot_log->reserved[1],
      boot_log->reserved[2], boot_log->reserved[3]);

  CHECK(boot_log->rom_ext_slot == EXPECTED_ROM_EXT_SLOT,
        "rom_ext_slot mismatch: got 0x%08x, expected 0x%08x",
        boot_log->rom_ext_slot, EXPECTED_ROM_EXT_SLOT);
  CHECK(boot_log->reserved[0] == EXPECTED_TIER0_SLOT,
        "tier0_slot mismatch: got %u, expected %u", boot_log->reserved[0],
        EXPECTED_TIER0_SLOT);
  CHECK(boot_log->reserved[1] == EXPECTED_DEPTH,
        "delegation depth mismatch: got %u, expected %u", boot_log->reserved[1],
        EXPECTED_DEPTH);
  CHECK(boot_log->reserved[2] == EXPECTED_KEY_DOMAIN,
        "leaf key_domain mismatch: got 0x%08x, expected 0x%08x",
        boot_log->reserved[2], EXPECTED_KEY_DOMAIN);
  CHECK(boot_log->reserved[3] == EXPECTED_ALLOW_SECVER_RATCHET,
        "allow_secver_ratchet mismatch: got 0x%08x, expected 0x%08x",
        boot_log->reserved[3], EXPECTED_ALLOW_SECVER_RATCHET);

#if CHECK_KEYMGR_DPE
  verify_keymgr_dpe();
#endif

  return true;
}
