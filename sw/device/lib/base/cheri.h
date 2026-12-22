// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_LIB_BASE_CHERI_H_
#define OPENTITAN_SW_DEVICE_LIB_BASE_CHERI_H_

/**
 * @file
 * @brief CHERI/CHERIoT intrinsic wrappers.
 */

#ifndef __CHERIOT__
#error "cheri.h must only be included in CHERIoT mode"
#endif  // __CHERIOT__

/**
 * Common CHERI capability concepts and fields.
 */
#define cheri_address_get(c) (__builtin_cheri_address_get((c)))
#define cheri_base_get(c) (__builtin_cheri_base_get((c)))
// `offset` == `address` - `base`.
#define cheri_offset_get(c) (__builtin_cheri_offset_get((c)))
#define cheri_length_get(c) (__builtin_cheri_length_get((c)))
// `top` == `base` + `length`.
#define cheri_top_get(c) (__builtin_cheri_top_get((c)))
#define cheri_tag_get(c) (__builtin_cheri_tag_get((c)))
// The 'high' half of a capability contains the raw metadata.
#define cheri_high_get(c) (__builtin_cheri_high_get((c)))

/**
 * CHERIoT-specific encodings of capability metadata.
 */
enum {
  kCheriotMetadataOtypeShift = 22u,
  kCheriotMetadataOtypeBits = 3u,
  kCheriotMetadataOtypeMask = (1u << kCheriotMetadataOtypeBits) - 1u,
  kCheriotMetadataPermsShift = 25u,
  kCheriotMetadataPermsBits = 6u,
  kCheriotMetadataPermsMask = (1u << kCheriotMetadataPermsBits) - 1u,
};

#define cheriot_otype_get(c)                             \
  ((cheri_high_get((c)) >> kCheriotMetadataOtypeShift) & \
   kCheriotMetadataOtypeMask)

/**
 * Get the permissions of a CHERIoT capability in compressed form.
 */
#define cheriot_perms_get(c)                             \
  ((cheri_high_get((c)) >> kCheriotMetadataPermsShift) & \
   kCheriotMetadataPermsMask)

#endif  // OPENTITAN_SW_DEVICE_LIB_BASE_CHERI_H_
