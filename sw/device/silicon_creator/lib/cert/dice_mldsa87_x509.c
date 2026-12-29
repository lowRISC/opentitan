// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/silicon_creator/lib/cert/dice_mldsa87_x509.h"

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#include "sw/device/lib/base/hardened.h"
#include "sw/device/lib/base/hardened_memory.h"
#include "sw/device/lib/base/macros.h"
#include "sw/device/lib/base/memory.h"
#include "sw/device/silicon_creator/lib/base/imm_cdi0_handoff.h"
#include "sw/device/silicon_creator/lib/base/util.h"
#include "sw/device/silicon_creator/lib/cert/cdi_0_mldsa87.h"  // Generated.
#include "sw/device/silicon_creator/lib/cert/cdi_1_mldsa87.h"  // Generated.
#include "sw/device/silicon_creator/lib/cert/cert.h"
#include "sw/device/silicon_creator/lib/cert/dice_keys.h"
#include "sw/device/silicon_creator/lib/cert/otbn_mldsa_attest.h"
#include "sw/device/silicon_creator/lib/cert/template.h"
#include "sw/device/silicon_creator/lib/drivers/hmac.h"
#include "sw/device/silicon_creator/lib/error.h"
#include "sw/device/silicon_creator/lib/ownership/datatypes.h"
#include "sw/device/silicon_creator/lib/sigverify/mldsa87_key.h"

static_assert((size_t)kCdi0Mldsa87MaxTbsSizeBytes <= kDiceMldsa87TbsBufBytes,
              "CDI_0 TBS exceeds workspace tbs_buf");
static_assert((size_t)kCdi1Mldsa87MaxTbsSizeBytes <= kDiceMldsa87TbsBufBytes,
              "CDI_1 TBS exceeds workspace tbs_buf");
static_assert((size_t)kCdi0Mldsa87MaxCertSizeBytes <=
                  kImmCdi0HandoffMaxCertBytes,
              "CDI_0 cert exceeds 8 KiB cert_buf");
static_assert((size_t)kCdi1Mldsa87MaxCertSizeBytes <=
                  kImmCdi0HandoffMaxCertBytes,
              "CDI_1 cert exceeds 8 KiB cert_buf");
static_assert(sizeof(sigverify_mldsa87_key_t) <= kImmCdi0HandoffMaxCertBytes,
              "Parent.pk scratch exceeds cert_buf");
static_assert(sizeof(sigverify_mldsa87_signature_t) <=
                  kImmCdi0HandoffMaxCertBytes,
              "DFA sig_2 scratch exceeds cert_buf");
static_assert(sizeof(cert_key_id_t) == kImmCdi0HandoffKeyIdBytes,
              "cert_key_id_t size mismatch with imm_cdi0_handoff");

void dice_mldsa87_compute_key_id(const sigverify_mldsa87_key_t *pk,
                                 cert_key_id_t *key_id) {
  if (pk == NULL || key_id == NULL) {
    return;
  }
  hmac_sha384_digest_t digest;
  hardened_memshred(digest.digest, ARRAYSIZE(digest.digest));
  hmac_sha384(pk->data, sizeof(pk->data), &digest);
  memcpy(key_id, digest.digest, sizeof(*key_id));
  hardened_memshred(digest.digest, ARRAYSIZE(digest.digest));
}

typedef struct cdi0_tbs_ctx {
  hmac_digest_t rom_ext_hash_be;
  uint32_t rom_ext_security_version_be[1];
  cert_key_id_t subject_key_id;
  cert_key_id_t issuer_key_id;
  sigverify_mldsa87_key_t *subject_pk;
  size_t tbs_len;
} cdi0_tbs_ctx_t;

OT_WARN_UNUSED_RESULT
static rom_error_t build_cdi0_tbs_cb(const cert_key_id_t *issuer_key_id,
                                     void *ctx, uint8_t *tbs_buf,
                                     size_t *tbs_len) {
  cdi0_tbs_ctx_t *c = (cdi0_tbs_ctx_t *)ctx;
  memcpy(&c->issuer_key_id, issuer_key_id, sizeof(c->issuer_key_id));

  cdi_0_mldsa87_tbs_values_t params = {0};
  TEMPLATE_SET(params, Cdi0Mldsa87, RomExtHash, c->rom_ext_hash_be.digest);
  TEMPLATE_SET(params, Cdi0Mldsa87, RomExtSecurityVersion,
               c->rom_ext_security_version_be);
  TEMPLATE_SET(params, Cdi0Mldsa87, OwnerIntermediatePubKeyMldsa87,
               c->subject_pk->data);
  TEMPLATE_SET(params, Cdi0Mldsa87, OwnerIntermediatePubKeyId,
               c->subject_key_id);
  TEMPLATE_SET(params, Cdi0Mldsa87, CreatorPubKeyId, c->issuer_key_id);

  HARDENED_RETURN_IF_ERROR(cdi_0_mldsa87_build_tbs(&params, tbs_buf, tbs_len));
  c->tbs_len = *tbs_len;
  return kErrorOk;
}

/**
 * Validates that `cert_buf` meets alignment, capacity, and non-overlap
 * preconditions against `workspace` before aliasing it as word-aligned scratch.
 */
static bool check_cert_buf_valid(const dice_mldsa87_workspace_t *workspace,
                                 const uint8_t *cert_buf,
                                 const size_t *cert_size) {
  if (workspace == NULL || cert_buf == NULL || cert_size == NULL ||
      *cert_size < kImmCdi0HandoffMaxCertBytes ||
      ((uintptr_t)cert_buf % sizeof(uint32_t)) != 0) {
    return false;
  }
  uintptr_t buf_start = (uintptr_t)cert_buf;
  uintptr_t ws_start = (uintptr_t)workspace;
  if (buf_start > UINTPTR_MAX - *cert_size ||
      ws_start > UINTPTR_MAX - sizeof(*workspace)) {
    return false;
  }
  uintptr_t buf_end = buf_start + *cert_size;
  uintptr_t ws_end = ws_start + sizeof(*workspace);
  return buf_end <= ws_start || ws_end <= buf_start;
}

rom_error_t dice_mldsa87_cdi_0_cert_build(
    const hmac_digest_t *rom_ext_measurement, uint32_t rom_ext_security_version,
    const cert_key_id_t *cdi0_key_id, uint32_t parent_slot,
    dice_mldsa87_workspace_t *workspace, uint8_t *cert_buf, size_t *cert_size) {
  if (rom_ext_measurement == NULL || cdi0_key_id == NULL || parent_slot == 0 ||
      !check_cert_buf_valid(workspace, cert_buf, cert_size)) {
    return kErrorDiceInternal;
  }

  cdi0_tbs_ctx_t tbs_ctx = {0};
  tbs_ctx.rom_ext_hash_be = *rom_ext_measurement;
  util_reverse_bytes(&tbs_ctx.rom_ext_hash_be, sizeof(tbs_ctx.rom_ext_hash_be));
  tbs_ctx.rom_ext_security_version_be[0] =
      __builtin_bswap32(rom_ext_security_version);
  memcpy(&tbs_ctx.subject_key_id, cdi0_key_id, sizeof(tbs_ctx.subject_key_id));
  tbs_ctx.subject_pk = &workspace->pk_or_sig.subject_pubkey;

  // `cert_buf` stages `Parent.pk` (before TBS) and `sig_2` (after
  // `SIGN_ABRIDGED`), while `workspace->pk_or_sig` holds `Child.pk` until TBS
  // completes and then receives `sig_1` from `SIGN_RND`.
  HARDENED_RETURN_IF_ERROR(otbn_mldsa_attest_sign(
      parent_slot, &kMldsa87UdsKeymgrDiversifier, kDiceKeyUdsSeedIdx,
      build_cdi0_tbs_cb, &tbs_ctx, workspace->tbs_buf,
      sizeof(workspace->tbs_buf), (sigverify_mldsa87_key_t *)cert_buf,
      &workspace->pk_or_sig.sig_1, (sigverify_mldsa87_signature_t *)cert_buf));

  if (launder32(tbs_ctx.tbs_len) != kCdi0Mldsa87ExactTbsSizeBytes) {
    return kErrorDiceInternal;
  }
  HARDENED_CHECK_EQ(tbs_ctx.tbs_len, kCdi0Mldsa87ExactTbsSizeBytes);

  cdi_0_mldsa87_sig_values_t sig_params = {0};
  TEMPLATE_SET_TRUNCATED(sig_params, Cdi0Mldsa87, Tbs, workspace->tbs_buf,
                         kCdi0Mldsa87ExactTbsSizeBytes);
  TEMPLATE_ASSERT_FIXED_LENGTH(Cdi0Mldsa87, Tbs);
  TEMPLATE_SET_TRUNCATED(sig_params, Cdi0Mldsa87, CertSignature,
                         workspace->pk_or_sig.sig_1.data,
                         kCdi0Mldsa87ExactCertSignatureSizeBytes);
  TEMPLATE_ASSERT_FIXED_LENGTH(Cdi0Mldsa87, CertSignature);

  return cdi_0_mldsa87_build_cert(&sig_params, cert_buf, cert_size);
}

/**
 * Returns true if the OwnerSw is booting outside of the prod key domain.
 */
static bool get_debug_mode_cdi1(owner_app_domain_t key_domain) {
  if (launder32(key_domain) != kOwnerAppDomainProd) {
    return true;
  }
  HARDENED_CHECK_EQ(key_domain, kOwnerAppDomainProd);
  return false;
}

typedef struct cdi1_tbs_ctx {
  hmac_digest_t owner_hash_be;
  hmac_digest_t owner_manifest_hash_be;
  hmac_digest_t owner_history_hash;
  uint32_t owner_security_version_be[1];
  bool debug_flag;
  cert_key_id_t subject_key_id;
  cert_key_id_t issuer_key_id;
  sigverify_mldsa87_key_t *subject_pk;
  size_t tbs_len;
} cdi1_tbs_ctx_t;

OT_WARN_UNUSED_RESULT
static rom_error_t build_cdi1_tbs_cb(const cert_key_id_t *issuer_key_id,
                                     void *ctx, uint8_t *tbs_buf,
                                     size_t *tbs_len) {
  cdi1_tbs_ctx_t *c = (cdi1_tbs_ctx_t *)ctx;
  memcpy(&c->issuer_key_id, issuer_key_id, sizeof(c->issuer_key_id));

  cdi_1_mldsa87_tbs_values_t params = {0};
  TEMPLATE_SET(params, Cdi1Mldsa87, OwnerHash, c->owner_hash_be.digest);
  TEMPLATE_SET(params, Cdi1Mldsa87, OwnerManifestHash,
               c->owner_manifest_hash_be.digest);
  TEMPLATE_SET(params, Cdi1Mldsa87, OwnerHistoryHash,
               c->owner_history_hash.digest);
  TEMPLATE_SET(params, Cdi1Mldsa87, OwnerSecurityVersion,
               c->owner_security_version_be);
  TEMPLATE_SET(params, Cdi1Mldsa87, DebugFlag, c->debug_flag);
  TEMPLATE_SET(params, Cdi1Mldsa87, OwnerPubKeyMldsa87, c->subject_pk->data);
  TEMPLATE_SET(params, Cdi1Mldsa87, OwnerPubKeyId, c->subject_key_id);
  TEMPLATE_SET(params, Cdi1Mldsa87, OwnerIntermediatePubKeyId,
               c->issuer_key_id);

  HARDENED_RETURN_IF_ERROR(cdi_1_mldsa87_build_tbs(&params, tbs_buf, tbs_len));
  c->tbs_len = *tbs_len;
  return kErrorOk;
}

rom_error_t dice_mldsa87_cdi_1_cert_build(
    const hmac_digest_t *owner_measurement,
    const hmac_digest_t *owner_manifest_measurement,
    const hmac_digest_t *owner_history_hash, uint32_t owner_security_version,
    owner_app_domain_t key_domain, const cert_key_id_t *cdi1_key_id,
    uint32_t parent_slot, dice_mldsa87_workspace_t *workspace,
    uint8_t *cert_buf, size_t *cert_size) {
  if (owner_measurement == NULL || owner_manifest_measurement == NULL ||
      owner_history_hash == NULL || cdi1_key_id == NULL || parent_slot == 0 ||
      !check_cert_buf_valid(workspace, cert_buf, cert_size)) {
    return kErrorDiceInternal;
  }

  cdi1_tbs_ctx_t tbs_ctx = {0};
  tbs_ctx.owner_hash_be = *owner_measurement;
  util_reverse_bytes(&tbs_ctx.owner_hash_be, sizeof(tbs_ctx.owner_hash_be));
  tbs_ctx.owner_manifest_hash_be = *owner_manifest_measurement;
  util_reverse_bytes(&tbs_ctx.owner_manifest_hash_be,
                     sizeof(tbs_ctx.owner_manifest_hash_be));
  tbs_ctx.owner_history_hash = *owner_history_hash;
  tbs_ctx.owner_security_version_be[0] =
      __builtin_bswap32(owner_security_version);
  tbs_ctx.debug_flag = get_debug_mode_cdi1(key_domain);
  memcpy(&tbs_ctx.subject_key_id, cdi1_key_id, sizeof(tbs_ctx.subject_key_id));
  tbs_ctx.subject_pk = &workspace->pk_or_sig.subject_pubkey;

  HARDENED_RETURN_IF_ERROR(otbn_mldsa_attest_sign(
      parent_slot, &kMldsa87Cdi0KeymgrDiversifier, kDiceKeyCdi0SeedIdx,
      build_cdi1_tbs_cb, &tbs_ctx, workspace->tbs_buf,
      sizeof(workspace->tbs_buf), (sigverify_mldsa87_key_t *)cert_buf,
      &workspace->pk_or_sig.sig_1, (sigverify_mldsa87_signature_t *)cert_buf));

  if (launder32(tbs_ctx.tbs_len) != kCdi1Mldsa87ExactTbsSizeBytes) {
    return kErrorDiceInternal;
  }
  HARDENED_CHECK_EQ(tbs_ctx.tbs_len, kCdi1Mldsa87ExactTbsSizeBytes);

  cdi_1_mldsa87_sig_values_t sig_params = {0};
  TEMPLATE_SET_TRUNCATED(sig_params, Cdi1Mldsa87, Tbs, workspace->tbs_buf,
                         kCdi1Mldsa87ExactTbsSizeBytes);
  TEMPLATE_ASSERT_FIXED_LENGTH(Cdi1Mldsa87, Tbs);
  TEMPLATE_SET_TRUNCATED(sig_params, Cdi1Mldsa87, CertSignature,
                         workspace->pk_or_sig.sig_1.data,
                         kCdi1Mldsa87ExactCertSignatureSizeBytes);
  TEMPLATE_ASSERT_FIXED_LENGTH(Cdi1Mldsa87, CertSignature);

  return cdi_1_mldsa87_build_cert(&sig_params, cert_buf, cert_size);
}
