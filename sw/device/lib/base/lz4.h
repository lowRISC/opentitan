// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_LIB_BASE_LZ4_H_
#define OPENTITAN_SW_DEVICE_LIB_BASE_LZ4_H_

#include <stddef.h>

#ifdef __cplusplus
extern "C" {
#endif

/**
 * Decompresses a raw LZ4 block into a destination buffer.
 *
 * This implementation is designed specifically for constrained embedded
 * environments. It performs no dynamic allocation and requires no
 * framing metadata.
 *
 * @param src Pointer to the compressed data.
 * @param dst Pointer to the destination buffer.
 * @param compressed_size The exact size of the compressed data in bytes.
 * @param dst_capacity The maximum capacity of the destination buffer.
 * @return The number of bytes decompressed, or a negative value on error.
 */
int LZ4_decompress(const char *src, char *dst, int compressed_size,
                   int dst_capacity);

/**
 * Decompresses a raw LZ4 block into a destination buffer using an optional
 * preset dictionary.
 *
 * The dictionary is treated as immediately preceding `dst` in the LZ4 sliding
 * window, allowing back-reference offsets to reach into `dict` (and to wrap
 * from the end of `dict` into the start of `dst`).
 *
 * Passing `dict == NULL` and `dict_size == 0` is equivalent to
 * `LZ4_decompress()`.
 *
 * @param src Pointer to the compressed data.
 * @param dst Pointer to the destination buffer.
 * @param compressed_size The exact size of the compressed data in bytes.
 * @param dst_capacity The maximum capacity of the destination buffer.
 * @param dict Pointer to the preset dictionary, or NULL if `dict_size == 0`.
 * @param dict_size Size of the preset dictionary in bytes.
 * @return The number of bytes decompressed, or a negative value on error.
 */
int LZ4_decompress_using_dict(const char *src, char *dst, int compressed_size,
                              int dst_capacity, const char *dict,
                              int dict_size);

#ifdef __cplusplus
}
#endif

#endif  // OPENTITAN_SW_DEVICE_LIB_BASE_LZ4_H_
