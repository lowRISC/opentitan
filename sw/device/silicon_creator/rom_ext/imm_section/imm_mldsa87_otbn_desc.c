// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/silicon_creator/rom_ext/imm_section/imm_mldsa87_otbn_desc.h"

#include <stdalign.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#include "sw/device/lib/base/hardened.h"
#include "sw/device/lib/base/macros.h"
#include "sw/device/silicon_creator/lib/error.h"
#include "sw/device/silicon_creator/lib/sigverify/mldsa87_key.h"
#include "sw/device/silicon_creator/lib/sigverify/mldsa_verify_otbn_app.h"
#include "sw/device/silicon_creator/rom_ext/imm_section/imm_section_version.h"

#include "hw/top/otbn_regs.h"  // Generated.

#ifdef OT_PLATFORM_RV32
extern const char _rom_ext_immutable_start[];
extern const char _rom_ext_immutable_end[];
extern const char _rom_ext_immutable_size[];
#endif

enum {
  /** Size of `mldsa87_keygen_xi_share0` in bytes. */
  kMldsa87KeygenSeedBytes = 32,
  /** Size of `mldsa87_sig_z` in bytes. */
  kMldsa87SigZBytes = 4480,
  /** Word-aligned size of `mldsa87_sig_h` (83 bytes + 1 zero-pad byte). */
  kMldsa87SigHBytes = sizeof(sigverify_mldsa87_signature_t) -
                      kMldsa87CTildeBytes - kMldsa87SigZBytes,
};

static_assert(kMldsa87SigHBytes == 84,
              "Unexpected word-aligned ML-DSA-87 hint size");

OT_WARN_UNUSED_RESULT
static bool check_dmem_sym(sc_otbn_addr_t sym, size_t payload_len) {
  return (sym & 3u) == 0 && payload_len <= OTBN_DMEM_SIZE_BYTES &&
         sym <= OTBN_DMEM_SIZE_BYTES - payload_len;
}

rom_error_t imm_mldsa87_otbn_desc_validate(uintptr_t imm_start,
                                           uintptr_t imm_end, size_t imm_size,
                                           const mldsa87_otbn_desc_t **desc) {
  if (desc == NULL) {
    return kErrorSigverifyBadMldsaOtbnDesc;
  }
  *desc = NULL;

  // Check 1: Validate immutable section alignment, bounds, and version footer.
  if ((imm_start & 3u) != 0 || (imm_end & 3u) != 0 || imm_end <= imm_start ||
      (size_t)(imm_end - imm_start) != imm_size ||
      imm_size <= kImmVersionSize) {
    return kErrorSigverifyBadMldsaOtbnDesc;
  }

  const uintptr_t payload_end = imm_end - kImmVersionSize;
  const size_t payload_limit = imm_size - kImmVersionSize;
  const imm_section_version_t *version =
      (const imm_section_version_t *)payload_end;
  if (launder32(version->magic) != kImmVersionMagic) {
    return kErrorSigverifyBadMldsaOtbnDesc;
  }
  HARDENED_CHECK_EQ(version->magic, kImmVersionMagic);

  // Check 2: Validate descriptor offset lies aligned inside IMM payload.
  const uint32_t offset = version->otbn_desc_offset;
  if (offset == 0 || (offset & 3u) != 0 ||
      ((imm_start + offset) & (alignof(mldsa87_otbn_desc_t) - 1)) != 0 ||
      payload_limit < sizeof(mldsa87_otbn_desc_t) ||
      offset > payload_limit - sizeof(mldsa87_otbn_desc_t)) {
    return kErrorSigverifyBadMldsaOtbnDesc;
  }

  // Check 3: Validate descriptor header fields and Slot A/B/Virtual base match.
  const mldsa87_otbn_desc_t *candidate =
      (const mldsa87_otbn_desc_t *)(imm_start + offset);
  if (launder32(candidate->magic) != kMldsa87OtbnDescMagic ||
      launder32(candidate->version) != kMldsa87OtbnDescVersion1 ||
      launder32(candidate->size) != sizeof(mldsa87_otbn_desc_t) ||
      launder32(candidate->flags & ~(uint32_t)kMldsa87OtbnFlagKeygenSideload) !=
          0 ||
      launder32(candidate->imm_base_addr) != (uint32_t)imm_start ||
      launder32(candidate->reserved[0] | candidate->reserved[1] |
                candidate->reserved[2] | candidate->reserved[3]) != 0) {
    return kErrorSigverifyBadMldsaOtbnDesc;
  }
  HARDENED_CHECK_EQ(candidate->magic, kMldsa87OtbnDescMagic);
  HARDENED_CHECK_EQ(candidate->version, kMldsa87OtbnDescVersion1);
  HARDENED_CHECK_EQ(candidate->size, sizeof(mldsa87_otbn_desc_t));
  HARDENED_CHECK_EQ(
      candidate->flags & ~(uint32_t)kMldsa87OtbnFlagKeygenSideload, 0);
  HARDENED_CHECK_EQ(candidate->imm_base_addr, (uint32_t)imm_start);
  HARDENED_CHECK_EQ(candidate->reserved[0] | candidate->reserved[1] |
                        candidate->reserved[2] | candidate->reserved[3],
                    0);

  // Check 4: Validate embedded IMEM and initialized DMEM spans lie inside
  // `[_rom_ext_immutable_start, _rom_ext_immutable_end - kImmVersionSize]` and
  // fit in OTBN memories.
  const uintptr_t imem_start = (uintptr_t)candidate->app.imem_start;
  const uintptr_t imem_end = (uintptr_t)candidate->app.imem_end;
  const uintptr_t dmem_start = (uintptr_t)candidate->app.dmem_data_start;
  const uintptr_t dmem_end = (uintptr_t)candidate->app.dmem_data_end;
  const uint32_t dmem_addr = candidate->app.dmem_data_start_addr;

  if (imem_start >= imem_end || (imem_start & 3u) != 0 ||
      (imem_end & 3u) != 0 || imem_start < imm_start ||
      imem_end > payload_end ||
      (imem_end - imem_start) > OTBN_IMEM_SIZE_BYTES) {
    return kErrorSigverifyBadMldsaOtbnDesc;
  }

  if (dmem_start > dmem_end || (dmem_start & 3u) != 0 || (dmem_end & 3u) != 0 ||
      dmem_start < imm_start || dmem_end > payload_end ||
      (dmem_addr & 3u) != 0) {
    return kErrorSigverifyBadMldsaOtbnDesc;
  }

  const size_t dmem_len = dmem_end - dmem_start;
  if (dmem_len > OTBN_DMEM_SIZE_BYTES ||
      dmem_addr > OTBN_DMEM_SIZE_BYTES - dmem_len) {
    return kErrorSigverifyBadMldsaOtbnDesc;
  }

  // Check 5: Validate all 10 DMEM symbol addresses and payload spans.
  if (!check_dmem_sym(candidate->sym_mode, sizeof(uint32_t)) ||
      !check_dmem_sym(candidate->sym_pk_rho, kSigverifyMldsa87PkBytes) ||
      !check_dmem_sym(candidate->sym_sig_c_tilde,
                      sizeof(sigverify_mldsa87_signature_t)) ||
      !check_dmem_sym(candidate->sym_mu, kMldsa87MuWords * sizeof(uint32_t)) ||
      !check_dmem_sym(candidate->sym_verify_res_ok, sizeof(uint32_t)) ||
      !check_dmem_sym(candidate->sym_verify_res_c_tilde_prime,
                      kMldsa87CTildeBytes) ||
      !check_dmem_sym(candidate->sym_sk_tr,
                      kMldsa87TrWords * sizeof(uint32_t)) ||
      !check_dmem_sym(candidate->sym_keygen_xi_share0,
                      kMldsa87KeygenSeedBytes) ||
      !check_dmem_sym(candidate->sym_sig_z, kMldsa87SigZBytes) ||
      !check_dmem_sym(candidate->sym_sig_h, kMldsa87SigHBytes) ||
      candidate->sym_sig_z !=
          candidate->sym_sig_c_tilde + kMldsa87CTildeBytes ||
      candidate->sym_sig_h != candidate->sym_sig_z + kMldsa87SigZBytes) {
    return kErrorSigverifyBadMldsaOtbnDesc;
  }

  *desc = candidate;
  return kErrorOk;
}

#ifdef OT_PLATFORM_RV32
rom_error_t mldsa_otbn_app_resolve(const mldsa87_otbn_desc_t **desc) {
  return imm_mldsa87_otbn_desc_validate((uintptr_t)_rom_ext_immutable_start,
                                        (uintptr_t)_rom_ext_immutable_end,
                                        (size_t)_rom_ext_immutable_size, desc);
}
#endif
