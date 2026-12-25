// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/lib/base/lz4.h"

#include <stddef.h>
#include <stdint.h>

int LZ4_decompress_using_dict(const char *src_in, char *dst_in,
                              int compressed_size, int dst_capacity,
                              const char *dict_in, int dict_size) {
  if (compressed_size < 0 || dst_capacity < 0 || dict_size < 0) {
    return -1;
  }
  if ((compressed_size > 0 && src_in == NULL) ||
      (dst_capacity > 0 && dst_in == NULL) ||
      (dict_size > 0 && dict_in == NULL)) {
    return -1;
  }

  if (compressed_size == 0) {
    return 0;
  }

  const uint8_t *src = (const uint8_t *)src_in;
  const uint8_t *src_end = src + compressed_size;
  uint8_t *dst = (uint8_t *)dst_in;
  size_t dst_cap = (size_t)dst_capacity;
  size_t dst_written = 0;
  const uint8_t *dict_end =
      dict_size > 0 ? (const uint8_t *)dict_in + dict_size : NULL;

  while (src < src_end) {
    uint8_t token = *src++;

    // Process literals
    unsigned int lit_len = token >> 4;
    if (lit_len == 15) {
      uint8_t s;
      do {
        if (src >= src_end) {
          return -1;  // Unexpected end of src
        }
        s = *src++;
        lit_len += s;
      } while (s == 255);
    }

    if (lit_len > 0) {
      if ((size_t)(src_end - src) < lit_len ||
          dst_cap - dst_written < lit_len) {
        return -1;
      }

      uint8_t *dst_ptr = dst + dst_written;
      dst_written += lit_len;
      unsigned int l = lit_len;
      do {
        *dst_ptr++ = *src++;
      } while (--l);
    }

    if (src >= src_end) {
      break;
    }

    // Process match offset
    if ((size_t)(src_end - src) < 2) {
      return -1;
    }
    uint16_t offset = (uint16_t)(src[0] | (src[1] << 8));
    src += 2;

    if (offset == 0 || ((size_t)offset > dst_written &&
                        ((size_t)offset - dst_written) > (size_t)dict_size)) {
      return -1;  // Offset out of bounds
    }

    unsigned int match_len = token & 0x0F;
    if (match_len == 15) {
      uint8_t s;
      do {
        if (src >= src_end) {
          return -1;
        }
        s = *src++;
        match_len += s;
      } while (s == 255);
    }
    match_len += 4;

    // Check bounds for match destination
    if (dst_cap - dst_written < match_len) {
      return -1;
    }

    uint8_t *dst_ptr = dst + dst_written;
    if ((size_t)offset <= dst_written) {
      const uint8_t *match_ptr = dst_ptr - offset;
      unsigned int m = match_len;
      do {
        *dst_ptr++ = *match_ptr++;
      } while (--m);
    } else {
      size_t dict_offset = (size_t)offset - dst_written;
      const uint8_t *dict_ptr = dict_end - dict_offset;
      size_t from_dict = match_len < dict_offset ? match_len : dict_offset;
      size_t from_dst = match_len - from_dict;

      for (size_t i = 0; i < from_dict; ++i) {
        *dst_ptr++ = *dict_ptr++;
      }
      if (from_dst > 0) {
        const uint8_t *match_ptr = dst;
        for (size_t i = 0; i < from_dst; ++i) {
          *dst_ptr++ = *match_ptr++;
        }
      }
    }
    dst_written += match_len;
  }

  return (int)dst_written;
}

int LZ4_decompress(const char *src_in, char *dst_in, int compressed_size,
                   int dst_capacity) {
  return LZ4_decompress_using_dict(src_in, dst_in, compressed_size,
                                   dst_capacity, NULL, 0);
}
