// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/lib/base/lz4.h"

#include <cstdint>
#include <cstring>
#include <string>
#include <vector>

#include "gtest/gtest.h"

namespace lz4_unittest {
namespace {

TEST(Lz4Test, EmptyInput) {
  EXPECT_EQ(LZ4_decompress(nullptr, nullptr, 0, 0), 0);
  EXPECT_EQ(LZ4_decompress_using_dict(nullptr, nullptr, 0, 0, nullptr, 0), 0);

  // Zero-output token with NULL destination and zero capacity.
  const uint8_t empty_token[] = {0x00};
  EXPECT_EQ(LZ4_decompress(reinterpret_cast<const char *>(empty_token), nullptr,
                           sizeof(empty_token), 0),
            0);

  // Non-empty output with NULL destination and zero capacity must fail cleanly.
  const uint8_t one_lit[] = {0x10, 'a'};
  EXPECT_LT(LZ4_decompress(reinterpret_cast<const char *>(one_lit), nullptr,
                           sizeof(one_lit), 0),
            0);
}

TEST(Lz4Test, LiteralOnlyNoDict) {
  // Token 0x40 = 4 literals, end of block.
  const uint8_t src[] = {0x40, 't', 'e', 's', 't'};
  char dst[8] = {};
  int n = LZ4_decompress(reinterpret_cast<const char *>(src), dst, sizeof(src),
                         sizeof(dst));
  EXPECT_EQ(n, 4);
  EXPECT_EQ(std::string(dst, 4), "test");
}

TEST(Lz4Test, ExtendedLiteralLengthAndInDstMatch) {
  // Token 0xF0: lit_len = 15 + 255 + 1 = 271 literals, then match offset=4,
  // match_len = 0 + 4 = 4 (repeating the last 4 literals).
  std::vector<uint8_t> src = {0xF0, 255, 1};
  std::string expected;
  for (int i = 0; i < 271; ++i) {
    char c = static_cast<char>('A' + (i % 26));
    src.push_back(static_cast<uint8_t>(c));
    expected.push_back(c);
  }
  src.push_back(4);  // offset lo
  src.push_back(0);  // offset hi
  expected.append(expected.substr(expected.size() - 4, 4));

  std::vector<char> dst(expected.size());
  int n = LZ4_decompress(reinterpret_cast<const char *>(src.data()), dst.data(),
                         static_cast<int>(src.size()),
                         static_cast<int>(dst.size()));
  EXPECT_EQ(n, static_cast<int>(expected.size()));
  EXPECT_EQ(std::string(dst.data(), dst.size()), expected);
}

TEST(Lz4Test, ExtendedMatchLengthOverlappingRle) {
  // Token 0x1F: 1 literal 'Z', offset=1, match_len = 15 + 255 + 2 + 4 = 276.
  const uint8_t src[] = {0x1F, 'Z', 1, 0, 255, 2};
  std::vector<char> dst(277);
  int n = LZ4_decompress(reinterpret_cast<const char *>(src), dst.data(),
                         sizeof(src), static_cast<int>(dst.size()));
  EXPECT_EQ(n, 277);
  EXPECT_EQ(std::string(dst.data(), dst.size()), std::string(277, 'Z'));
}

TEST(Lz4Test, MatchInsideDictOnly) {
  const char dict[] = "0123456789ABCDEF";
  // Token 0x02 = 0 literals, match_len = 2 + 4 = 6.
  // Offset = 10 -> starts at dict[16 - 10] = dict[6] = "6789AB".
  const uint8_t src[] = {0x02, 10, 0};
  char dst[16] = {};
  int n = LZ4_decompress_using_dict(reinterpret_cast<const char *>(src), dst,
                                    sizeof(src), sizeof(dst), dict, 16);
  EXPECT_EQ(n, 6);
  EXPECT_EQ(std::string(dst, 6), "6789AB");
}

TEST(Lz4Test, CrossBoundaryDictToDstNonOverlapping) {
  const char dict[] = "ABCD";
  // Literal "XY" (2 bytes), then match offset=4 (reaches 2 bytes into dict:
  // "CD"), match_len = 0 + 4 = 4 -> "CD" from dict + "XY" from dst = "CDXY".
  const uint8_t src[] = {0x20, 'X', 'Y', 4, 0};
  char dst[16] = {};
  int n = LZ4_decompress_using_dict(reinterpret_cast<const char *>(src), dst,
                                    sizeof(src), sizeof(dst), dict, 4);
  EXPECT_EQ(n, 6);
  EXPECT_EQ(std::string(dst, 6), "XYCDXY");
}

TEST(Lz4Test, CrossBoundaryDictToDstOverlappingRle) {
  const char dict[] = "ABCD";
  // 0 literals, offset=2 ("CD" at end of dict), match_len = 2 + 4 = 6.
  // Logical buffer repeats "CD" 3 times -> "CDCDCD".
  const uint8_t src[] = {0x02, 2, 0};
  char dst[16] = {};
  int n = LZ4_decompress_using_dict(reinterpret_cast<const char *>(src), dst,
                                    sizeof(src), sizeof(dst), dict, 4);
  EXPECT_EQ(n, 6);
  EXPECT_EQ(std::string(dst, 6), "CDCDCD");
}

TEST(Lz4Test, CrossBoundaryWithPriorDstAndOverlap) {
  const char dict[] = "ABCD";
  // Literal "XY", then offset=4 (points to 'C' in dict), match_len = 4 + 4 = 8.
  // Expected: "XY" + "CD" (dict) + "XYCDXY" (dst[0..5]) = "XYCDXYCDXY".
  const uint8_t src[] = {0x24, 'X', 'Y', 4, 0};
  char dst[16] = {};
  int n = LZ4_decompress_using_dict(reinterpret_cast<const char *>(src), dst,
                                    sizeof(src), sizeof(dst), dict, 4);
  EXPECT_EQ(n, 10);
  EXPECT_EQ(std::string(dst, 10), "XYCDXYCDXY");
}

TEST(Lz4Test, ErrorNegativeAndNullArgs) {
  const uint8_t src[] = {0x40, 'a', 'b', 'c', 'd'};
  char dst[8] = {};
  EXPECT_LT(LZ4_decompress_using_dict(reinterpret_cast<const char *>(src), dst,
                                      -1, sizeof(dst), nullptr, 0),
            0);
  EXPECT_LT(LZ4_decompress_using_dict(reinterpret_cast<const char *>(src), dst,
                                      sizeof(src), -1, nullptr, 0),
            0);
  EXPECT_LT(LZ4_decompress_using_dict(reinterpret_cast<const char *>(src), dst,
                                      sizeof(src), sizeof(dst), nullptr, -1),
            0);
  EXPECT_LT(LZ4_decompress_using_dict(nullptr, dst, 1, sizeof(dst), nullptr, 0),
            0);
  EXPECT_LT(LZ4_decompress_using_dict(reinterpret_cast<const char *>(src),
                                      nullptr, sizeof(src), 1, nullptr, 0),
            0);
  EXPECT_LT(LZ4_decompress_using_dict(reinterpret_cast<const char *>(src), dst,
                                      sizeof(src), sizeof(dst), nullptr, 4),
            0);
}

TEST(Lz4Test, ErrorTruncatedLiteralLengthExtension) {
  // Token 0xF0 expects extra length byte(s), but input ends immediately.
  const uint8_t src1[] = {0xF0};
  char dst[32] = {};
  EXPECT_LT(LZ4_decompress(reinterpret_cast<const char *>(src1), dst,
                           sizeof(src1), sizeof(dst)),
            0);

  // Input ends after a 255 continuation byte.
  const uint8_t src2[] = {0xF0, 255};
  EXPECT_LT(LZ4_decompress(reinterpret_cast<const char *>(src2), dst,
                           sizeof(src2), sizeof(dst)),
            0);
}

TEST(Lz4Test, ErrorLiteralBoundsExceeded) {
  // Claims 4 literals, only 2 bytes follow.
  const uint8_t short_src[] = {0x40, 'a', 'b'};
  char dst[8] = {};
  EXPECT_LT(LZ4_decompress(reinterpret_cast<const char *>(short_src), dst,
                           sizeof(short_src), sizeof(dst)),
            0);

  // Valid 4 literals, but dst capacity is only 3 bytes.
  const uint8_t ok_src[] = {0x40, 'a', 'b', 'c', 'd'};
  EXPECT_LT(LZ4_decompress(reinterpret_cast<const char *>(ok_src), dst,
                           sizeof(ok_src), 3),
            0);
}

TEST(Lz4Test, ErrorTruncatedMatchOffset) {
  // 1 literal 'a', followed by only 1 byte instead of 2-byte offset.
  const uint8_t src[] = {0x10, 'a', 0x01};
  char dst[8] = {};
  EXPECT_LT(LZ4_decompress(reinterpret_cast<const char *>(src), dst,
                           sizeof(src), sizeof(dst)),
            0);
}

TEST(Lz4Test, ErrorInvalidOffsets) {
  char dst[16] = {};

  // Zero offset is always invalid.
  const uint8_t zero_off[] = {0x10, 'a', 0, 0};
  EXPECT_LT(LZ4_decompress(reinterpret_cast<const char *>(zero_off), dst,
                           sizeof(zero_off), sizeof(dst)),
            0);

  // Offset exceeds dst_written with no dictionary.
  const uint8_t oob_no_dict[] = {0x10, 'a', 2, 0};
  EXPECT_LT(LZ4_decompress(reinterpret_cast<const char *>(oob_no_dict), dst,
                           sizeof(oob_no_dict), sizeof(dst)),
            0);

  // Offset exceeds dst_written + dict_size.
  const char dict[] = "ABCD";
  const uint8_t oob_dict[] = {0x00, 5, 0};
  EXPECT_LT(
      LZ4_decompress_using_dict(reinterpret_cast<const char *>(oob_dict), dst,
                                sizeof(oob_dict), sizeof(dst), dict, 4),
      0);
}

TEST(Lz4Test, ErrorTruncatedMatchLengthExtension) {
  // 1 literal 'a', offset=1, match_len nibble=15, but no length byte follows.
  const uint8_t src1[] = {0x1F, 'a', 1, 0};
  char dst[32] = {};
  EXPECT_LT(LZ4_decompress(reinterpret_cast<const char *>(src1), dst,
                           sizeof(src1), sizeof(dst)),
            0);

  // Truncated after a 255 continuation byte.
  const uint8_t src2[] = {0x1F, 'a', 1, 0, 255};
  EXPECT_LT(LZ4_decompress(reinterpret_cast<const char *>(src2), dst,
                           sizeof(src2), sizeof(dst)),
            0);
}

TEST(Lz4Test, ErrorMatchDestinationOverflow) {
  // 1 literal 'a', offset=1, match_len = 0 + 4 = 4 -> needs 5 bytes total,
  // dst capacity is only 4.
  const uint8_t src[] = {0x10, 'a', 1, 0};
  char dst[4] = {};
  EXPECT_LT(LZ4_decompress(reinterpret_cast<const char *>(src), dst,
                           sizeof(src), sizeof(dst)),
            0);
}

}  // namespace
}  // namespace lz4_unittest
