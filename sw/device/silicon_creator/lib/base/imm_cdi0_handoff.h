// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_BASE_IMM_CDI0_HANDOFF_H_
#define OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_BASE_IMM_CDI0_HANDOFF_H_

#include <assert.h>
#include <stdalign.h>
#include <stdint.h>

#include "sw/device/lib/base/macros.h"

#ifdef __cplusplus
extern "C" {
#endif  // __cplusplus

enum {
  /** Magic value ("CDI0") indicating a valid RAM handoff header. */
  kImmCdi0HandoffMagic = 0x30494443,
  /**
   * Flag indicating IMM_ROM_EXT minted a new CDI_0 certificate that mutable
   * ROM_EXT must flush to `kRramCtrlEmulRegionA`.
   */
  kImmCdi0HandoffFlagDirty = 1u << 0,
  /** Key ID byte length (matches `sizeof(cert_key_id_t)`). */
  kImmCdi0HandoffKeyIdBytes = 20,
  /** Maximum raw DER certificate payload size in bytes. */
  kImmCdi0HandoffMaxCertBytes = 8192,
};

/**
 * Linker-isolated RAM handoff buffer transferred from immutable ROM_EXT to
 * mutable ROM_EXT in the `NOLOAD` `.imm_cdi0_handoff` section.
 */
typedef struct imm_cdi0_handoff {
  /** `kImmCdi0HandoffMagic` when valid; 0 otherwise. */
  alignas(16) uint32_t magic;
  /** Bitmask (`kImmCdi0HandoffFlagDirty`). */
  uint32_t flags;
  /** Exact raw DER byte length (`<= kImmCdi0HandoffMaxCertBytes`). */
  uint32_t cert_len;
  /** Zeroed; aligns `key_id` to 16 bytes. */
  uint32_t reserved;
  /** 20-byte big-endian `SHA-384(CDI_0.pk)[0..20)`. */
  uint8_t key_id[kImmCdi0HandoffKeyIdBytes];
  /** Zeroed; aligns `cert` to 16 bytes (offset 48). */
  uint8_t pad[12];
  /** 16-byte aligned raw DER certificate payload. */
  uint8_t cert[kImmCdi0HandoffMaxCertBytes];
} imm_cdi0_handoff_t;

OT_ASSERT_MEMBER_OFFSET(imm_cdi0_handoff_t, magic, 0);
OT_ASSERT_MEMBER_OFFSET(imm_cdi0_handoff_t, flags, 4);
OT_ASSERT_MEMBER_OFFSET(imm_cdi0_handoff_t, cert_len, 8);
OT_ASSERT_MEMBER_OFFSET(imm_cdi0_handoff_t, reserved, 12);
OT_ASSERT_MEMBER_OFFSET(imm_cdi0_handoff_t, key_id, 16);
OT_ASSERT_MEMBER_OFFSET(imm_cdi0_handoff_t, pad, 36);
OT_ASSERT_MEMBER_OFFSET(imm_cdi0_handoff_t, cert, 48);
OT_ASSERT_SIZE(imm_cdi0_handoff_t, 8240);
static_assert(alignof(imm_cdi0_handoff_t) == 16,
              "imm_cdi0_handoff_t must be 16-byte aligned");

extern imm_cdi0_handoff_t imm_cdi0_handoff;

#ifdef __cplusplus
}  // extern "C"
#endif  // __cplusplus

#endif  // OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_BASE_IMM_CDI0_HANDOFF_H_
