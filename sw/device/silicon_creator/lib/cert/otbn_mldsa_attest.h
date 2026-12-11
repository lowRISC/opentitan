// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_CERT_OTBN_MLDSA_ATTEST_H_
#define OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_CERT_OTBN_MLDSA_ATTEST_H_

#include <stddef.h>
#include <stdint.h>

#include "sw/device/lib/base/macros.h"
#include "sw/device/silicon_creator/lib/cert/cert.h"
#include "sw/device/silicon_creator/lib/drivers/keymgr_dpe.h"
#include "sw/device/silicon_creator/lib/error.h"
#include "sw/device/silicon_creator/lib/sigverify/mldsa87_key.h"

#ifdef __cplusplus
extern "C" {
#endif  // __cplusplus

enum {
  /** Mode selector for `MLDSA87_MODE_KEYGEN_SIDELOAD` in `mldsa87.inc`. */
  kMldsa87ModeKeygenSideload = 0xe66603d3,
  /** Mode selector for `MLDSA87_MODE_SIGN_RND` in `mldsa87.inc`. */
  kMldsa87ModeSignRnd = 0x7138777c,
  /** Mode selector for `MLDSA87_MODE_SIGN_ABRIDGED` in `mldsa87.inc`. */
  kMldsa87ModeSignAbridged = 0x29d8e5c9,
  /**
   * Minimum expected OTBN instruction count for `MLDSA87_MODE_SIGN_ABRIDGED`.
   *
   * One zero-rejection `_rej_loop` pass in `mldsa87_sign.s` executes ~640,000+
   * OTBN instructions (`compute_w` and `compute_z` alone exceed 502,000
   * instructions in `otbnsim`). A conservative 500,000-instruction floor
   * catches early-exit or subroutine-skip faults without risking false
   * positives.
   */
  kMldsa87SignAbridgedMinInsnCnt = 500000,
};

/**
 * Callback invoked inside `otbn_mldsa_attest_sign()` after the parent key has
 * been derived on OTBN and `issuer_key_id = SHA-384(Parent.pk)[0..20)` has been
 * computed.
 *
 * The callback must build the TBS (to-be-signed) certificate bytes into
 * `tbs_buf` (capacity `*tbs_len` on entry) and update `*tbs_len` to the exact
 * encoded TBS length. It must NOT use OTBN (because `Parent.sk` remains live
 * in OTBN DMEM until signing completes) and must NOT rely on
 * `parent_pk_scratch` surviving past the callback when aliased with
 * `sig_cmp_scratch`.
 *
 * @param issuer_key_id 20-byte big-endian `SHA-384(Parent.pk)[0..20)`.
 * @param ctx Caller-supplied opaque context pointer.
 * @param[out] tbs_buf Output buffer receiving the TBS bytes.
 * @param[in,out] tbs_len Buffer capacity on entry; encoded TBS length on exit.
 * @return Result of the operation.
 */
typedef rom_error_t (*otbn_mldsa_tbs_builder_t)(
    const cert_key_id_t *issuer_key_id, void *ctx, uint8_t *tbs_buf,
    size_t *tbs_len);

/**
 * Generates an ML-DSA-87 attestation public key (and optional `tr`) using
 * `keymgr_dpe` hardware sideloading into OTBN `run_mldsa87`.
 *
 * Explicitly loads `run_mldsa87` resolved via `mldsa_otbn_app_resolve()`,
 * requires `kMldsa87OtbnFlagKeygenSideload`, reads the additional seed from
 * `AttestationKeySeeds` (shredding the Ibex buffer afterward), executes
 * `MLDSA87_MODE_KEYGEN_SIDELOAD` (`+1` `SEC_MMIO_WRITE_INCREMENT`), reads `pk`
 * (and `tr` if non-NULL), clears the OTBN sideload key unconditionally, and
 * wipes OTBN DMEM whenever OTBN is not locked.
 *
 * @param dpe_slot Source `keymgr_dpe` hardware slot in
 *                 `[0, KEYMGR_DPE_PARAM_NUM_MAX_HW_SLOT)`. DICE callers must
 *                 pass a non-zero attestation slot.
 * @param div Key diversification parameters (salt, version; `sel_src_slot` is
 *            overridden with `dpe_slot`).
 * @param seed_idx Index in `AttestationKeySeeds` (`0..2`).
 * @param[out] pk Output buffer receiving the 2,592-byte ML-DSA-87 public key.
 * @param[out] tr Optional 16-word (64-byte) buffer receiving `tr =
 * SHAKE256(pk)` (may be NULL).
 * @return Result of the operation.
 */
OT_WARN_UNUSED_RESULT
rom_error_t otbn_mldsa_attest_keygen(uint32_t dpe_slot,
                                     const sc_keymgr_dpe_diversification_t *div,
                                     uint32_t seed_idx,
                                     sigverify_mldsa87_key_t *pk,
                                     uint32_t tr[kMldsa87TrWords]);

/**
 * Atomically derives the parent ML-DSA-87 signing key via `keymgr_dpe`
 * sideloading, invokes `build_tbs_cb` with `issuer_key_id`, computes Pure
 * External-mu `mu`, and produces a DFA-hardened ML-DSA-87 signature.
 *
 * Executes three OTBN invocations (`+3` `SEC_MMIO_WRITE_INCREMENT`):
 * 1. `MLDSA87_MODE_KEYGEN_SIDELOAD` to derive `Parent.{sk,pk,tr}` in DMEM.
 * 2. `MLDSA87_MODE_SIGN_RND` to compute `sig_out`.
 * 3. Poisons `sig_{c_tilde,z,h}` (`1,157` words with `0xa5a5a5a5`), runs
 *    `MLDSA87_MODE_SIGN_ABRIDGED`, checks `INSN_CNT >=
 *    kMldsa87SignAbridgedMinInsnCnt`, reads `sig_cmp_scratch`, verifies byte
 *    4627 is strictly zero in both buffers, and compares all 1,157 words via
 *    `hardened_memeq()`.
 *
 * `parent_pk_scratch` and `sig_cmp_scratch` may alias each other (for example,
 * sharing a caller's `cert_buf[8192]`) because `parent_pk_scratch` is only used
 * before `SIGN_RND` and `sig_cmp_scratch` is only written after
 * `SIGN_ABRIDGED`. `sig_out` and `sig_cmp_scratch` MUST NOT overlap.
 *
 * Restores `KMAC_CFG_SHADOWED` via `kmac_keymgr_configure()` immediately after
 * `mldsa87_compute_mu()` succeeds (if `mldsa87_compute_mu()` fails, KMAC
 * configuration may remain modified). Always wipes OTBN DMEM (when OTBN is not
 * locked) and clears the OTBN sideload key before returning, on both success
 * and failure.
 *
 * @param parent_slot Parent `keymgr_dpe` hardware slot in
 *                    `[0, KEYMGR_DPE_PARAM_NUM_MAX_HW_SLOT)`. DICE callers must
 *                    pass a non-zero attestation slot.
 * @param parent_div Parent diversification parameters (`sel_src_slot` is
 *                   overridden with `parent_slot`).
 * @param parent_seed_idx Parent seed index in `AttestationKeySeeds` (`0..2`).
 * @param build_tbs_cb Callback building the TBS bytes from `issuer_key_id`.
 * @param tbs_ctx Opaque context passed to `build_tbs_cb`.
 * @param[out] tbs_buf Scratch buffer holding the generated TBS bytes.
 * @param tbs_buf_cap Capacity of `tbs_buf` in bytes.
 * @param[out] parent_pk_scratch Scratch buffer staging `Parent.pk` (2,592 B).
 * @param[out] sig_out Output buffer receiving the verified ML-DSA-87 signature.
 * @param[out] sig_cmp_scratch Scratch buffer staging the redundant signature
 *                             for DFA comparison (must not overlap `sig_out`).
 * @return Result of the operation.
 */
OT_WARN_UNUSED_RESULT
rom_error_t otbn_mldsa_attest_sign(
    uint32_t parent_slot, const sc_keymgr_dpe_diversification_t *parent_div,
    uint32_t parent_seed_idx, otbn_mldsa_tbs_builder_t build_tbs_cb,
    void *tbs_ctx, uint8_t *tbs_buf, size_t tbs_buf_cap,
    sigverify_mldsa87_key_t *parent_pk_scratch,
    sigverify_mldsa87_signature_t *sig_out,
    sigverify_mldsa87_signature_t *sig_cmp_scratch);

#ifdef __cplusplus
}  // extern "C"
#endif  // __cplusplus

#endif  // OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_CERT_OTBN_MLDSA_ATTEST_H_
