// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include <stddef.h>
#include <stdint.h>
#include <string.h>

#include "sw/device/lib/base/hardened.h"
#include "sw/device/lib/crypto/drivers/entropy.h"
#include "sw/device/lib/dif/dif_keymgr_dpe.h"
#include "sw/device/lib/dif/dif_kmac.h"
#include "sw/device/lib/testing/keymgr_dpe_testutils.h"
#include "sw/device/lib/testing/nvm_testutils.h"
#include "sw/device/lib/testing/test_framework/check.h"
#include "sw/device/lib/testing/test_framework/ottf_main.h"
#include "sw/device/silicon_creator/lib/attestation.h"
#include "sw/device/silicon_creator/lib/base/sec_mmio.h"
#include "sw/device/silicon_creator/lib/cert/otbn_mldsa_attest.h"
#include "sw/device/silicon_creator/lib/drivers/hmac.h"
#include "sw/device/silicon_creator/lib/sigverify/flash_exec.h"
#include "sw/device/silicon_creator/lib/sigverify/mldsa_mu.h"
#include "sw/device/silicon_creator/lib/sigverify/mldsa_verify.h"
#include "sw/device/silicon_creator/lib/sigverify/spx_verify.h"
#include "sw/device/silicon_creator/manuf/lib/nvm_info_field.h"

#include "hw/top/keymgr_dpe_regs.h"  // Generated.

OTTF_DEFINE_TEST_CONFIG();

enum {
  kKeymgrDpeSealSlot = 0,
  kKeymgrDpeAttestSlot = 1,
};

static dif_keymgr_dpe_t g_keymgr_dpe;

// Static buffers keep large ML-DSA-87 keys and signatures off the Ibex stack.
static sigverify_mldsa87_key_t g_pk_a;
static sigverify_mldsa87_key_t g_pk_b;
static sigverify_mldsa87_signature_t g_sig_out;
static union {
  sigverify_mldsa87_key_t parent_pk;
  sigverify_mldsa87_signature_t sig_cmp;
} g_shared_scratch;
static uint8_t g_tbs_buf[256];

static const sc_keymgr_dpe_diversification_t kTestDiversification = {
    .salt = {0x00010203, 0x04050607, 0x08090a0b, 0x0c0d0e0f, 0xf0f1f2f3,
             0xf4f5f6f7, 0xf8f9fafb, 0xfcfdfeff},
    .version = 0,
    .sel_src_slot = kKeymgrDpeAttestSlot,
};

static const uint32_t kSeedValues[3][kAttestationSeedWords] = {
    {0x70717273, 0x74757677, 0x78797a7b, 0x7c7d7e7f, 0x80818283, 0x84858687,
     0x88898a8b, 0x8c8d8e8f, 0x90b1b2b3, 0x94959697},
    {0xa0a1a2a3, 0xa4a5a6a7, 0xa8a9aaab, 0xacadaeaf, 0xb0b1b2b3, 0xb4b5b6b7,
     0xb8b9babb, 0xbcbdbebf, 0xc0b1b2b3, 0xc4c5c6c7},
    {0xd0d1d2d3, 0xd4d5d6d7, 0xd8d9dadb, 0xdcdddedf, 0xe0e1e2e3, 0xe4e5e6e7,
     0xe8e9eaeb, 0xecedeeef, 0xf0b1b2b3, 0xf4f5f6f7},
};

typedef struct test_tbs_ctx {
  cert_key_id_t expected_issuer_key_id;
  bool invoked;
} test_tbs_ctx_t;

static const char kTestTbsPayload[] =
    "OpenTitan ML-DSA-87 DICE sideload attestation TBS payload";

static rom_error_t test_build_tbs_cb(const cert_key_id_t *issuer_key_id,
                                     void *ctx, uint8_t *tbs_buf,
                                     size_t *tbs_len) {
  test_tbs_ctx_t *tbs_ctx = (test_tbs_ctx_t *)ctx;
  CHECK(issuer_key_id != NULL && tbs_ctx != NULL);
  CHECK_ARRAYS_EQ(*issuer_key_id, tbs_ctx->expected_issuer_key_id,
                  sizeof(*issuer_key_id));

  size_t payload_len = sizeof(kTestTbsPayload) - 1;
  CHECK(*tbs_len >= payload_len + sizeof(*issuer_key_id));
  memcpy(tbs_buf, kTestTbsPayload, payload_len);
  memcpy(tbs_buf + payload_len, *issuer_key_id, sizeof(*issuer_key_id));
  *tbs_len = payload_len + sizeof(*issuer_key_id);
  tbs_ctx->invoked = true;
  return kErrorOk;
}

static status_t keygen_determinism_and_uniqueness_test(void) {
  sec_mmio_init();
  uint32_t tr_a[kMldsa87TrWords] = {0};
  uint32_t tr_b[kMldsa87TrWords] = {0};
  uint32_t expected_tr[kMldsa87TrWords] = {0};

  // Identical inputs must produce identical public key and tr.
  CHECK(otbn_mldsa_attest_keygen(kKeymgrDpeAttestSlot, &kTestDiversification,
                                 kNvmInfoFieldUdsKeySeedIdx, &g_pk_a,
                                 tr_a) == kErrorOk);
  CHECK(otbn_mldsa_attest_keygen(kKeymgrDpeAttestSlot, &kTestDiversification,
                                 kNvmInfoFieldUdsKeySeedIdx, &g_pk_b,
                                 tr_b) == kErrorOk);
  CHECK_ARRAYS_EQ(g_pk_a.data, g_pk_b.data, kSigverifyMldsa87PkWords);
  CHECK_ARRAYS_EQ(tr_a, tr_b, kMldsa87TrWords);

  // OTBN-computed tr must match KMAC SHAKE256(pk, 64).
  CHECK(mldsa87_compute_tr(&g_pk_a, expected_tr) == kErrorOk);
  CHECK_ARRAYS_EQ(tr_a, expected_tr, kMldsa87TrWords);

  // Different seed index must produce a different key.
  CHECK(otbn_mldsa_attest_keygen(kKeymgrDpeAttestSlot, &kTestDiversification,
                                 kNvmInfoFieldCdi0KeySeedIdx, &g_pk_b,
                                 NULL) == kErrorOk);
  CHECK_ARRAYS_NE(g_pk_a.data, g_pk_b.data, kSigverifyMldsa87PkWords);

  // Different diversification salt must produce a different key.
  sc_keymgr_dpe_diversification_t modified_div = kTestDiversification;
  modified_div.salt[0] ^= 1u;
  CHECK(otbn_mldsa_attest_keygen(kKeymgrDpeAttestSlot, &modified_div,
                                 kNvmInfoFieldUdsKeySeedIdx, &g_pk_b,
                                 NULL) == kErrorOk);
  CHECK_ARRAYS_NE(g_pk_a.data, g_pk_b.data, kSigverifyMldsa87PkWords);

  // Invalid slot must be rejected before touching OTBN or keymgr_dpe.
  CHECK(otbn_mldsa_attest_keygen(KEYMGR_DPE_PARAM_NUM_MAX_HW_SLOT,
                                 &kTestDiversification,
                                 kNvmInfoFieldUdsKeySeedIdx, &g_pk_b,
                                 NULL) == kErrorDiceKeymgrSlotInvalid);

  sec_mmio_check_counters(/*expected_check_count=*/0);
  return OK_STATUS();
}

static status_t sign_and_verify_test(void) {
  sec_mmio_init();
  uint32_t tr[kMldsa87TrWords] = {0};
  CHECK(otbn_mldsa_attest_keygen(kKeymgrDpeAttestSlot, &kTestDiversification,
                                 kNvmInfoFieldUdsKeySeedIdx, &g_pk_a,
                                 tr) == kErrorOk);

  hmac_sha384_digest_t pk_digest;
  CHECK(sigverify_mldsa87_compute_key_digest(&g_pk_a, &pk_digest) == kErrorOk);
  test_tbs_ctx_t tbs_ctx = {.invoked = false};
  memcpy(tbs_ctx.expected_issuer_key_id, pk_digest.digest,
         sizeof(tbs_ctx.expected_issuer_key_id));

  // Exercise aliased `parent_pk_scratch` and `sig_cmp_scratch` sharing
  // `g_shared_scratch` (matching `dice_mldsa87_x509.c`'s `.bss` layout).
  CHECK(otbn_mldsa_attest_sign(kKeymgrDpeAttestSlot, &kTestDiversification,
                               kNvmInfoFieldUdsKeySeedIdx, test_build_tbs_cb,
                               &tbs_ctx, g_tbs_buf, sizeof(g_tbs_buf),
                               &g_shared_scratch.parent_pk, &g_sig_out,
                               &g_shared_scratch.sig_cmp) == kErrorOk);
  CHECK(tbs_ctx.invoked);
  CHECK(((const uint8_t *)g_sig_out.data)[kSigverifyMldsa87SigBytes] == 0);

  // Recompute Pure External-mu over the exact TBS built by the callback and
  // verify the signature via `sigverify_mldsa87_verify()`.
  size_t tbs_len =
      (sizeof(kTestTbsPayload) - 1) + sizeof(tbs_ctx.expected_issuer_key_id);
  uint32_t mu[kMldsa87MuWords] = {0};
  CHECK(mldsa87_compute_mu(tr, NULL, 0, NULL, 0, g_tbs_buf, tbs_len, mu) ==
        kErrorOk);

  uint32_t flash_exec = kSigverifySpxDisabledOtp;
  CHECK(sigverify_mldsa87_verify(&g_pk_a, &g_sig_out, mu, kHardenedBoolTrue,
                                 &flash_exec) == kErrorOk);
  CHECK(flash_exec == kSigverifyFlashExec);

  // Overlapping `sig_out` and `sig_cmp_scratch` must be rejected.
  CHECK(otbn_mldsa_attest_sign(kKeymgrDpeAttestSlot, &kTestDiversification,
                               kNvmInfoFieldUdsKeySeedIdx, test_build_tbs_cb,
                               &tbs_ctx, g_tbs_buf, sizeof(g_tbs_buf),
                               &g_shared_scratch.parent_pk, &g_sig_out,
                               &g_sig_out) == kErrorSigverifyBadMldsaSignature);

  // Flipping one bit in a scratch copy of the signature must fail verification.
  memcpy(&g_shared_scratch.sig_cmp, &g_sig_out, sizeof(g_sig_out));
  g_shared_scratch.sig_cmp.data[0] ^= 1u;
  uint32_t bad_flash_exec = kSigverifySpxDisabledOtp;
  CHECK(sigverify_mldsa87_verify(&g_pk_a, &g_shared_scratch.sig_cmp, mu,
                                 kHardenedBoolTrue, &bad_flash_exec) ==
        kErrorSigverifyBadMldsaSignature);
  CHECK(bad_flash_exec == (kSigverifySpxDisabledOtp ^ UINT32_MAX));

  sec_mmio_check_counters(/*expected_check_count=*/0);
  return OK_STATUS();
}

// Note: Must run last because it advances `keymgr_dpe` Slot 1 hardware state.
static status_t advance_changes_key_and_signature_test(void) {
  sec_mmio_init();
  // Capture pre-advance attestation key in `g_pk_a`.
  CHECK(otbn_mldsa_attest_keygen(kKeymgrDpeAttestSlot, &kTestDiversification,
                                 kNvmInfoFieldUdsKeySeedIdx, &g_pk_a,
                                 NULL) == kErrorOk);

  // Under Mask ROM, Slot 0 (sealing) is also initialized; under `test_rom`,
  // `keymgr_dpe_testutils_startup()` only initializes Slot 1. Check metadata
  // before exercising Slot 0.
  dif_keymgr_dpe_metadata_t seal_meta;
  CHECK_DIF_OK(dif_keymgr_dpe_get_metadata(&g_keymgr_dpe, kKeymgrDpeSealSlot,
                                           &seal_meta));
  uint32_t tr_seal_before[kMldsa87TrWords] = {0};
  if (seal_meta.valid) {
    CHECK(otbn_mldsa_attest_keygen(kKeymgrDpeSealSlot, &kTestDiversification,
                                   kNvmInfoFieldUdsKeySeedIdx,
                                   &g_shared_scratch.parent_pk,
                                   tr_seal_before) == kErrorOk);
  }

  // Advance keymgr_dpe to OwnerIntKey in Slot 1 while leaving Slot 0 untouched.
  CHECK_STATUS_OK(
      keymgr_dpe_testutils_advance_creator_to_owner_int(&g_keymgr_dpe));

  // Same slot/diversification/seed must now derive a distinct key in `g_pk_b`.
  uint32_t tr_new[kMldsa87TrWords] = {0};
  CHECK(otbn_mldsa_attest_keygen(kKeymgrDpeAttestSlot, &kTestDiversification,
                                 kNvmInfoFieldUdsKeySeedIdx, &g_pk_b,
                                 tr_new) == kErrorOk);
  CHECK_ARRAYS_NE(g_pk_a.data, g_pk_b.data, kSigverifyMldsa87PkWords);

  // When Slot 0 is valid, querying Slot 0 with `kTestDiversification` (whose
  // `.sel_src_slot` is Slot 1) must preserve Slot 0's full SHAKE256 `tr` digest
  // and differ from Slot 1's advanced key, proving `dpe_slot` selects the
  // hardware source slot independently of `div->sel_src_slot`.
  if (seal_meta.valid) {
    uint32_t tr_seal_after[kMldsa87TrWords] = {0};
    CHECK(otbn_mldsa_attest_keygen(kKeymgrDpeSealSlot, &kTestDiversification,
                                   kNvmInfoFieldUdsKeySeedIdx,
                                   &g_shared_scratch.parent_pk,
                                   tr_seal_after) == kErrorOk);
    CHECK_ARRAYS_EQ(tr_seal_after, tr_seal_before, kMldsa87TrWords);
    CHECK_ARRAYS_NE(g_shared_scratch.parent_pk.data, g_pk_b.data,
                    kSigverifyMldsa87PkWords);
  }

  // Sign with the advanced key; signature must verify with `g_pk_b` and fail
  // with pre-advance `g_pk_a`.
  hmac_sha384_digest_t pk_digest;
  CHECK(sigverify_mldsa87_compute_key_digest(&g_pk_b, &pk_digest) == kErrorOk);
  test_tbs_ctx_t tbs_ctx = {.invoked = false};
  memcpy(tbs_ctx.expected_issuer_key_id, pk_digest.digest,
         sizeof(tbs_ctx.expected_issuer_key_id));

  CHECK(otbn_mldsa_attest_sign(kKeymgrDpeAttestSlot, &kTestDiversification,
                               kNvmInfoFieldUdsKeySeedIdx, test_build_tbs_cb,
                               &tbs_ctx, g_tbs_buf, sizeof(g_tbs_buf),
                               &g_shared_scratch.parent_pk, &g_sig_out,
                               &g_shared_scratch.sig_cmp) == kErrorOk);
  CHECK(tbs_ctx.invoked);

  size_t tbs_len =
      (sizeof(kTestTbsPayload) - 1) + sizeof(tbs_ctx.expected_issuer_key_id);
  uint32_t mu_new[kMldsa87MuWords] = {0};
  CHECK(mldsa87_compute_mu(tr_new, NULL, 0, NULL, 0, g_tbs_buf, tbs_len,
                           mu_new) == kErrorOk);

  uint32_t flash_exec = kSigverifySpxDisabledOtp;
  CHECK(sigverify_mldsa87_verify(&g_pk_b, &g_sig_out, mu_new, kHardenedBoolTrue,
                                 &flash_exec) == kErrorOk);
  CHECK(flash_exec == kSigverifyFlashExec);

  uint32_t tr_old[kMldsa87TrWords] = {0};
  uint32_t mu_old[kMldsa87MuWords] = {0};
  CHECK(mldsa87_compute_tr(&g_pk_a, tr_old) == kErrorOk);
  CHECK(mldsa87_compute_mu(tr_old, NULL, 0, NULL, 0, g_tbs_buf, tbs_len,
                           mu_old) == kErrorOk);
  uint32_t bad_flash_exec = kSigverifySpxDisabledOtp;
  CHECK(sigverify_mldsa87_verify(&g_pk_a, &g_sig_out, mu_old, kHardenedBoolTrue,
                                 &bad_flash_exec) ==
        kErrorSigverifyBadMldsaSignature);
  CHECK(bad_flash_exec == (kSigverifySpxDisabledOtp ^ UINT32_MAX));

  sec_mmio_check_counters(/*expected_check_count=*/0);
  return OK_STATUS();
}

bool test_main(void) {
  status_t result = OK_STATUS();

  // Initialize the entropy complex, KMAC, and keymgr_dpe.
  CHECK_STATUS_OK(entropy_complex_init(kHardenedBoolFalse));
  dif_kmac_t kmac;
  CHECK_STATUS_OK(keymgr_dpe_testutils_startup(&g_keymgr_dpe, &kmac));
  CHECK_STATUS_OK(keymgr_dpe_testutils_check_state(
      &g_keymgr_dpe, kDifKeymgrDpeStateAvailable));

  // Provision test seeds in `AttestationKeySeeds` Info Page 4.
  nvm_info_field_t seed_fields[] = {
      kNvmInfoFieldUdsAttestationKeySeed,
      kNvmInfoFieldCdi0AttestationKeySeed,
      kNvmInfoFieldCdi1AttestationKeySeed,
  };
  CHECK_STATUS_OK(nvm_testutils_info_page_setup(
      seed_fields[0].page, kPageReadWrite, kPageScrambleCfg));
  CHECK_STATUS_OK(nvm_testutils_write_info_page(
      seed_fields[0].page, seed_fields[0].byte_offset, kSeedValues[0],
      kAttestationSeedWords, /*erase_before_write=*/true, /*readback=*/true));
  for (size_t i = 1; i < ARRAYSIZE(seed_fields); ++i) {
    CHECK_STATUS_OK(nvm_testutils_write_info_page(
        seed_fields[i].page, seed_fields[i].byte_offset, kSeedValues[i],
        kAttestationSeedWords, /*erase_before_write=*/false,
        /*readback=*/true));
  }

  EXECUTE_TEST(result, keygen_determinism_and_uniqueness_test);
  EXECUTE_TEST(result, sign_and_verify_test);
  EXECUTE_TEST(result, advance_changes_key_and_signature_test);

  return status_ok(result);
}
