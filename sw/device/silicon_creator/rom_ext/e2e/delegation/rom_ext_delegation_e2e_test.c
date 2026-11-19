// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include <stdbool.h>
#include <stdint.h>
#include <string.h>

#include "sw/device/lib/base/abs_mmio.h"
#include "sw/device/lib/base/bitfield.h"
#include "sw/device/lib/base/csr.h"
#include "sw/device/lib/base/hardened.h"
#include "sw/device/lib/base/mmio.h"
#include "sw/device/lib/base/multibits.h"
#include "sw/device/lib/dif/dif_keymgr_dpe.h"
#include "sw/device/lib/runtime/log.h"
#include "sw/device/lib/testing/keymgr_dpe_testutils.h"
#include "sw/device/lib/testing/test_framework/check.h"
#include "sw/device/lib/testing/test_framework/ottf_main.h"
#include "sw/device/silicon_creator/lib/boot_data.h"
#include "sw/device/silicon_creator/lib/boot_log.h"
#include "sw/device/silicon_creator/lib/boot_svc/boot_svc_header.h"
#include "sw/device/silicon_creator/lib/boot_svc/boot_svc_min_bl0_sec_ver.h"
#include "sw/device/silicon_creator/lib/boot_svc/boot_svc_msg.h"
#include "sw/device/silicon_creator/lib/boot_svc/boot_svc_ownership_activate.h"
#include "sw/device/silicon_creator/lib/boot_svc/boot_svc_ownership_unlock.h"
#include "sw/device/silicon_creator/lib/drivers/keymgr_dpe.h"
#include "sw/device/silicon_creator/lib/drivers/retention_sram.h"
#include "sw/device/silicon_creator/lib/drivers/rstmgr.h"
#include "sw/device/silicon_creator/lib/error.h"
#include "sw/device/silicon_creator/lib/manifest.h"
#include "sw/device/silicon_creator/lib/manifest_def.h"
#include "sw/device/silicon_creator/lib/ownership/datatypes.h"

#include "hw/top/keymgr_dpe_regs.h"  // Generated.
#include "hw/top/rv_dm_regs.h"       // Generated.
#include "hw/top_earlgrey/sw/autogen/top_earlgrey.h"

OTTF_DEFINE_TEST_CONFIG();

#ifndef EXPECTED_ROM_EXT_SLOT
#define EXPECTED_ROM_EXT_SLOT kBootSlotA
#endif

#ifndef EXPECTED_ROM_DELEGATION_DEPTH
#define EXPECTED_ROM_DELEGATION_DEPTH 0u
#endif

#ifndef EXPECTED_BL0_SLOT
#define EXPECTED_BL0_SLOT kBootSlotA
#endif

#ifndef CHECK_KEYMGR_CDI1
#define CHECK_KEYMGR_CDI1 1
#endif

#ifndef CHECK_DEBUG_LOCKED
#define CHECK_DEBUG_LOCKED 0
#endif

// 0 = none, 1 = Bit 11 ownership unlock/activate denied, 2 = Bit 14 min_sec_ver
// ratchet denied.
#ifndef BOOT_SVC_DENIAL_MODE
#define BOOT_SVC_DENIAL_MODE 0
#endif

enum {
  kKeymgrDPESealSlot = 0,
  kKeymgrDPEAttestSlot = 1,
  kKeymgrDPEBootStageRuntime = 4,
  kRetRamMagic = 0x444c4737u,
};

#if CHECK_KEYMGR_CDI1
static void verify_keymgr_cdi1(void) {
  dif_keymgr_dpe_t keymgr_dpe;
  CHECK_DIF_OK(dif_keymgr_dpe_init(
      mmio_region_from_addr(TOP_EARLGREY_KEYMGR_DPE_BASE_ADDR), &keymgr_dpe));

  CHECK_STATUS_OK(keymgr_dpe_testutils_check_state(
      &keymgr_dpe, kDifKeymgrDpeStateAvailable));
  CHECK(sc_keymgr_dpe_check_uds_locked() == kErrorOk,
        "Expected KeyMgr DPE UDS lock to remain engaged in BL0.");

  const manifest_t *manifest = manifest_def_get();
  const uint32_t kDefaultPolicy =
      (1u << KEYMGR_DPE_SLOT_POLICY_ALLOW_CHILD_BIT) |
      (1u << KEYMGR_DPE_SLOT_POLICY_ALLOW_KEYGEN_BIT);
  CHECK_STATUS_OK(keymgr_dpe_testutils_check_metadata(
      &keymgr_dpe, kKeymgrDPESealSlot, manifest->max_key_version,
      kKeymgrDPEBootStageRuntime, kDefaultPolicy));
  CHECK_STATUS_OK(keymgr_dpe_testutils_check_metadata(
      &keymgr_dpe, kKeymgrDPEAttestSlot, manifest->max_key_version,
      kKeymgrDPEBootStageRuntime, kDefaultPolicy));

  dif_keymgr_dpe_generate_params_t gen_param = {
      .key_dest = kDifKeymgrDpeKeyDestNone,
      .sideload_key = false,
      .salt = {0x4a12c301, 0x9e71b402, 0x2f88d503, 0x7c34e604, 0x1b55f705,
               0x8d66a806, 0x3e77b907, 0x6f88ca08},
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
  LOG_INFO("KEYMGR_CDI1_SLOT0_SEAL: %08x%08x%08x%08x%08x%08x%08x%08x",
           seal_key[0], seal_key[1], seal_key[2], seal_key[3], seal_key[4],
           seal_key[5], seal_key[6], seal_key[7]);
  LOG_INFO("KEYMGR_CDI1_SLOT1_ATTEST: %08x%08x%08x%08x%08x%08x%08x%08x",
           attest_key[0], attest_key[1], attest_key[2], attest_key[3],
           attest_key[4], attest_key[5], attest_key[6], attest_key[7]);
  CHECK(!slots_equal,
        "Expected distinct CDI_1 Slot 0 (sealing) and Slot 1 (attestation) "
        "keys.");
}
#endif

static void check_rv_dm_debug_state(void) {
  uint32_t late_dbg = abs_mmio_read32(TOP_EARLGREY_RV_DM_REGS_BASE_ADDR +
                                      RV_DM_LATE_DEBUG_ENABLE_REG_OFFSET);
  uint32_t regwen = abs_mmio_read32(TOP_EARLGREY_RV_DM_REGS_BASE_ADDR +
                                    RV_DM_LATE_DEBUG_ENABLE_REGWEN_REG_OFFSET);
  uint32_t pmpcfg3 = 0;
  CSR_READ(CSR_REG_PMPCFG3, &pmpcfg3);
  uint32_t pmpcfg13 = (pmpcfg3 >> 8) & 0xffu;

  LOG_INFO("RV_DM_DEBUG_STATE: late_dbg=0x%08x regwen=0x%08x pmpcfg13=0x%02x",
           late_dbg, regwen, pmpcfg13);

#if CHECK_DEBUG_LOCKED
  CHECK(late_dbg != kMultiBitBool32True,
        "Expected RV_DM_LATE_DEBUG_ENABLE disabled when allow_debug==0, got "
        "0x%08x",
        late_dbg);
  CHECK(late_dbg == kMultiBitBool32False,
        "Expected RV_DM_LATE_DEBUG_ENABLE==kMultiBitBool32False (0x%08x), got "
        "0x%08x",
        kMultiBitBool32False, late_dbg);
  CHECK(regwen == 0u,
        "Expected RV_DM_LATE_DEBUG_ENABLE_REGWEN locked (0), got 0x%08x",
        regwen);
  // Attempt to re-enable late debug from BL0; hardware REGWEN lock must ignore
  // the write.
  abs_mmio_write32(
      TOP_EARLGREY_RV_DM_REGS_BASE_ADDR + RV_DM_LATE_DEBUG_ENABLE_REG_OFFSET,
      kMultiBitBool32True);
  uint32_t late_dbg_after = abs_mmio_read32(TOP_EARLGREY_RV_DM_REGS_BASE_ADDR +
                                            RV_DM_LATE_DEBUG_ENABLE_REG_OFFSET);
  CHECK(late_dbg_after == kMultiBitBool32False,
        "RV_DM_LATE_DEBUG_ENABLE changed after write despite REGWEN==0: 0x%08x",
        late_dbg_after);
  CHECK(pmpcfg13 == 0u,
        "Expected ePMP entry 13 (RV_DM debug ROM) cleared when allow_debug==0, "
        "got 0x%02x",
        pmpcfg13);
  LOG_INFO("RV_DM_DEBUG_LOCK_VERIFIED: late_dbg_after=0x%08x pmpcfg13=0x%02x",
           late_dbg_after, pmpcfg13);
#endif
}

#if BOOT_SVC_DENIAL_MODE != 0
static void run_boot_svc_denial_sequence(retention_sram_t *retram,
                                         const boot_log_t *boot_log) {
  if (bitfield_bit32_read(retram->creator.reset_reasons,
                          kRstmgrReasonPowerOn)) {
    memset(&retram->owner, 0, sizeof(retram->owner));
  }

  if (retram->owner.reserved[0] != kRetRamMagic) {
    retram->owner.reserved[0] = kRetRamMagic;
    retram->owner.reserved[1] = 0;
  }
  uint32_t step = retram->owner.reserved[1];

#if BOOT_SVC_DENIAL_MODE == 1
  if (step == 0) {
    owner_keydata_t dummy_key;
    owner_signature_t dummy_sig;
    memset(&dummy_key, 0x11, sizeof(dummy_key));
    memset(&dummy_sig, 0x22, sizeof(dummy_sig));
    boot_svc_msg_t msg = {0};
    boot_svc_ownership_unlock_req_init(
        kBootSvcUnlockAny, kOwnershipKeyAlgEcdsaP256, boot_log->rom_ext_nonce,
        &dummy_key, &dummy_sig, &msg.ownership_unlock_req);
    retram->creator.boot_svc_msg = msg;
    retram->owner.reserved[1] = 1;
    LOG_INFO("BOOT_SVC_BIT11_STEP0: requesting OwnershipUnlock -> warm reset");
    rstmgr_reset();
    CHECK(false, "rstmgr_reset() returned unexpectedly.");
  } else if (step == 1) {
    boot_svc_msg_t res = retram->creator.boot_svc_msg;
    CHECK(boot_svc_header_check(&res.header) == kErrorOk,
          "Invalid boot_svc response header for OwnershipUnlock.");
    CHECK(res.header.type == kBootSvcOwnershipUnlockResType,
          "Unexpected boot_svc response type 0x%08x (expected 0x%08x).",
          res.header.type, kBootSvcOwnershipUnlockResType);
    LOG_INFO("BOOT_SVC_BIT11_UNLOCK_DENIED: status=0x%08x",
             res.ownership_unlock_res.status);
    CHECK(res.ownership_unlock_res.status ==
              kErrorDelegationOwnershipTransferDenied,
          "Expected kErrorDelegationOwnershipTransferDenied (0x%08x), got "
          "0x%08x",
          kErrorDelegationOwnershipTransferDenied,
          res.ownership_unlock_res.status);

    owner_signature_t dummy_sig;
    memset(&dummy_sig, 0x33, sizeof(dummy_sig));
    boot_svc_msg_t msg = {0};
    boot_svc_ownership_activate_req_init(kBootSlotA, kHardenedBoolFalse,
                                         boot_log->rom_ext_nonce, &dummy_sig,
                                         &msg.ownership_activate_req);
    retram->creator.boot_svc_msg = msg;
    retram->owner.reserved[1] = 2;
    LOG_INFO(
        "BOOT_SVC_BIT11_STEP1: requesting OwnershipActivate -> warm reset");
    rstmgr_reset();
    CHECK(false, "rstmgr_reset() returned unexpectedly.");
  } else {
    CHECK(step == 2, "Unexpected Bit 11 test step %u", step);
    boot_svc_msg_t res = retram->creator.boot_svc_msg;
    CHECK(boot_svc_header_check(&res.header) == kErrorOk,
          "Invalid boot_svc response header for OwnershipActivate.");
    CHECK(res.header.type == kBootSvcOwnershipActivateResType,
          "Unexpected boot_svc response type 0x%08x (expected 0x%08x).",
          res.header.type, kBootSvcOwnershipActivateResType);
    LOG_INFO("BOOT_SVC_BIT11_ACTIVATE_DENIED: status=0x%08x",
             res.ownership_activate_res.status);
    CHECK(res.ownership_activate_res.status ==
              kErrorDelegationOwnershipTransferDenied,
          "Expected kErrorDelegationOwnershipTransferDenied (0x%08x), got "
          "0x%08x",
          kErrorDelegationOwnershipTransferDenied,
          res.ownership_activate_res.status);
  }
#elif BOOT_SVC_DENIAL_MODE == 2
  if (step == 0) {
    CHECK(boot_log->bl0_min_sec_ver == 0u,
          "Expected initial bl0_min_sec_ver==0, got %u",
          boot_log->bl0_min_sec_ver);
    boot_svc_msg_t msg = {0};
    boot_svc_min_bl0_sec_ver_req_init(2u, &msg.min_bl0_sec_ver_req);
    retram->creator.boot_svc_msg = msg;
    retram->owner.reserved[1] = 1;
    LOG_INFO("BOOT_SVC_BIT14_STEP0: requesting MinBl0SecVer(2) -> warm reset");
    rstmgr_reset();
    CHECK(false, "rstmgr_reset() returned unexpectedly.");
  } else {
    CHECK(step == 1, "Unexpected Bit 14 test step %u", step);
    boot_svc_msg_t res = retram->creator.boot_svc_msg;
    CHECK(boot_svc_header_check(&res.header) == kErrorOk,
          "Invalid boot_svc response header for MinBl0SecVer.");
    CHECK(res.header.type == kBootSvcMinBl0SecVerResType,
          "Unexpected boot_svc response type 0x%08x (expected 0x%08x).",
          res.header.type, kBootSvcMinBl0SecVerResType);
    LOG_INFO("BOOT_SVC_BIT14_SECVER_DENIED: status=0x%08x min_bl0_sec_ver=%u",
             res.min_bl0_sec_ver_res.status,
             res.min_bl0_sec_ver_res.min_bl0_sec_ver);
    CHECK(res.min_bl0_sec_ver_res.status == kErrorDelegationSecverRatchetDenied,
          "Expected kErrorDelegationSecverRatchetDenied (0x%08x), got 0x%08x",
          kErrorDelegationSecverRatchetDenied, res.min_bl0_sec_ver_res.status);
    CHECK(res.min_bl0_sec_ver_res.min_bl0_sec_ver == 0u,
          "Expected bl0_min_sec_ver to remain 0 after denied ratchet, got %u",
          res.min_bl0_sec_ver_res.min_bl0_sec_ver);
    CHECK(boot_log->bl0_min_sec_ver == 0u,
          "Expected boot_log->bl0_min_sec_ver==0 after denied ratchet, got %u",
          boot_log->bl0_min_sec_ver);
  }
#endif
}
#endif

bool test_main(void) {
  retention_sram_t *retram = retention_sram_get();
  const boot_log_t *boot_log = &retram->creator.boot_log;
  CHECK(boot_log_check(boot_log) == kErrorOk,
        "boot_log digest verification failed.");

  LOG_INFO(
      "DELEGATION_BL0_BOOT_LOG: rom_ext_slot=0x%08x bl0_slot=0x%08x "
      "rom_tier0_slot=%u rom_depth=%u rom_domain=0x%08x rom_ratchet=0x%08x",
      boot_log->rom_ext_slot, boot_log->bl0_slot, boot_log->reserved[0],
      boot_log->reserved[1], boot_log->reserved[2], boot_log->reserved[3]);

  CHECK(boot_log->rom_ext_slot == EXPECTED_ROM_EXT_SLOT,
        "rom_ext_slot mismatch: got 0x%08x, expected 0x%08x",
        boot_log->rom_ext_slot, EXPECTED_ROM_EXT_SLOT);
  CHECK(boot_log->bl0_slot == EXPECTED_BL0_SLOT,
        "bl0_slot mismatch: got 0x%08x, expected 0x%08x", boot_log->bl0_slot,
        EXPECTED_BL0_SLOT);
  CHECK(boot_log->reserved[1] == EXPECTED_ROM_DELEGATION_DEPTH,
        "Mask ROM delegation depth mismatch: got %u, expected %u",
        boot_log->reserved[1], EXPECTED_ROM_DELEGATION_DEPTH);
#if EXPECTED_ROM_DELEGATION_DEPTH > 0
  CHECK(boot_log->reserved[0] == 2u,
        "Expected Mask ROM Tier-0 OTP Slot 2 (prod_key_0), got %u",
        boot_log->reserved[0]);
  CHECK(boot_log->reserved[2] == kOwnerAppDomainProd,
        "Expected Mask ROM leaf key_domain Prod (0x%08x), got 0x%08x",
        kOwnerAppDomainProd, boot_log->reserved[2]);
  CHECK(boot_log->reserved[3] == kHardenedBoolTrue,
        "Expected Mask ROM allow_secver_ratchet==True, got 0x%08x",
        boot_log->reserved[3]);
#endif

#if BOOT_SVC_DENIAL_MODE != 0
  run_boot_svc_denial_sequence(retram, boot_log);
#endif

  check_rv_dm_debug_state();

#if CHECK_KEYMGR_CDI1
  verify_keymgr_cdi1();
#endif

  return true;
}
