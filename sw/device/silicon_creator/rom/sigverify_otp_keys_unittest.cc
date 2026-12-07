// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/silicon_creator/rom/sigverify_otp_keys.h"

#include <array>
#include <cstdint>
#include <cstring>
#include <vector>

#include "gmock/gmock.h"
#include "gtest/gtest.h"
#include "sw/device/silicon_creator/lib/drivers/mock_hmac.h"
#include "sw/device/silicon_creator/lib/drivers/mock_otp.h"
#include "sw/device/silicon_creator/lib/drivers/mock_rnd.h"
#include "sw/device/silicon_creator/lib/ownership/datatypes.h"
#include "sw/device/silicon_creator/lib/sigverify/spx_key.h"
#include "sw/device/silicon_creator/rom/sigverify_keys_ecdsa_p256.h"
#include "sw/device/silicon_creator/rom/sigverify_keys_spx.h"

#include "hw/top/otp_ctrl_regs.h"

namespace sigverify_otp_keys_unittest {
namespace {

using ::testing::_;
using ::testing::Invoke;
using ::testing::NiceMock;
using ::testing::Return;

// ============================================================================
// Self-contained FIPS 180-4 SHA-256 and SHA-384 reference oracles for host
// testing against golden Python `hashlib` KATs.
// ============================================================================

inline uint32_t Rotr32(uint32_t x, uint32_t n) {
  return (x >> n) | (x << (32 - n));
}

inline uint64_t Rotr64(uint64_t x, uint32_t n) {
  return (x >> n) | (x << (64 - n));
}

std::array<uint8_t, 32> RefSha256Be(const uint8_t *data, size_t len) {
  static constexpr uint32_t kK[64] = {
      0x428a2f98u, 0x71374491u, 0xb5c0fbcfu, 0xe9b5dba5u, 0x3956c25bu,
      0x59f111f1u, 0x923f82a4u, 0xab1c5ed5u, 0xd807aa98u, 0x12835b01u,
      0x243185beu, 0x550c7dc3u, 0x72be5d74u, 0x80deb1feu, 0x9bdc06a7u,
      0xc19bf174u, 0xe49b69c1u, 0xefbe4786u, 0x0fc19dc6u, 0x240ca1ccu,
      0x2de92c6fu, 0x4a7484aau, 0x5cb0a9dcu, 0x76f988dau, 0x983e5152u,
      0xa831c66du, 0xb00327c8u, 0xbf597fc7u, 0xc6e00bf3u, 0xd5a79147u,
      0x06ca6351u, 0x14292967u, 0x27b70a85u, 0x2e1b2138u, 0x4d2c6dfcu,
      0x53380d13u, 0x650a7354u, 0x766a0abbu, 0x81c2c92eu, 0x92722c85u,
      0xa2bfe8a1u, 0xa81a664bu, 0xc24b8b70u, 0xc76c51a3u, 0xd192e819u,
      0xd6990624u, 0xf40e3585u, 0x106aa070u, 0x19a4c116u, 0x1e376c08u,
      0x2748774cu, 0x34b0bcb5u, 0x391c0cb3u, 0x4ed8aa4au, 0x5b9cca4fu,
      0x682e6ff3u, 0x748f82eeu, 0x78a5636fu, 0x84c87814u, 0x8cc70208u,
      0x90befffau, 0xa4506cebu, 0xbef9a3f7u, 0xc67178f2u,
  };
  uint32_t h[8] = {
      0x6a09e667u, 0xbb67ae85u, 0x3c6ef372u, 0xa54ff53au,
      0x510e527fu, 0x9b05688cu, 0x1f83d9abu, 0x5be0cd19u,
  };
  std::vector<uint8_t> msg(data, data + len);
  msg.push_back(0x80u);
  while ((msg.size() % 64) != 56) {
    msg.push_back(0x00u);
  }
  uint64_t bit_len = static_cast<uint64_t>(len) * 8u;
  for (int i = 7; i >= 0; --i) {
    msg.push_back(static_cast<uint8_t>((bit_len >> (i * 8)) & 0xffu));
  }
  for (size_t off = 0; off < msg.size(); off += 64) {
    uint32_t w[64];
    for (int i = 0; i < 16; ++i) {
      w[i] = (static_cast<uint32_t>(msg[off + 4 * i]) << 24) |
             (static_cast<uint32_t>(msg[off + 4 * i + 1]) << 16) |
             (static_cast<uint32_t>(msg[off + 4 * i + 2]) << 8) |
             static_cast<uint32_t>(msg[off + 4 * i + 3]);
    }
    for (int i = 16; i < 64; ++i) {
      uint32_t s0 =
          Rotr32(w[i - 15], 7) ^ Rotr32(w[i - 15], 18) ^ (w[i - 15] >> 3);
      uint32_t s1 =
          Rotr32(w[i - 2], 17) ^ Rotr32(w[i - 2], 19) ^ (w[i - 2] >> 10);
      w[i] = w[i - 16] + s0 + w[i - 7] + s1;
    }
    uint32_t a = h[0], b = h[1], c = h[2], d = h[3];
    uint32_t e = h[4], f = h[5], g = h[6], hh = h[7];
    for (int i = 0; i < 64; ++i) {
      uint32_t s1 = Rotr32(e, 6) ^ Rotr32(e, 11) ^ Rotr32(e, 25);
      uint32_t ch = (e & f) ^ ((~e) & g);
      uint32_t t1 = hh + s1 + ch + kK[i] + w[i];
      uint32_t s0 = Rotr32(a, 2) ^ Rotr32(a, 13) ^ Rotr32(a, 22);
      uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
      uint32_t t2 = s0 + maj;
      hh = g;
      g = f;
      f = e;
      e = d + t1;
      d = c;
      c = b;
      b = a;
      a = t1 + t2;
    }
    h[0] += a;
    h[1] += b;
    h[2] += c;
    h[3] += d;
    h[4] += e;
    h[5] += f;
    h[6] += g;
    h[7] += hh;
  }
  std::array<uint8_t, 32> out;
  for (int i = 0; i < 8; ++i) {
    out[4 * i] = static_cast<uint8_t>((h[i] >> 24) & 0xffu);
    out[4 * i + 1] = static_cast<uint8_t>((h[i] >> 16) & 0xffu);
    out[4 * i + 2] = static_cast<uint8_t>((h[i] >> 8) & 0xffu);
    out[4 * i + 3] = static_cast<uint8_t>(h[i] & 0xffu);
  }
  return out;
}

std::array<uint8_t, 48> RefSha384Be(const uint8_t *data, size_t len) {
  static constexpr uint64_t kK[80] = {
      0x428a2f98d728ae22ULL, 0x7137449123ef65cdULL, 0xb5c0fbcfec4d3b2fULL,
      0xe9b5dba58189dbbcULL, 0x3956c25bf348b538ULL, 0x59f111f1b605d019ULL,
      0x923f82a4af194f9bULL, 0xab1c5ed5da6d8118ULL, 0xd807aa98a3030242ULL,
      0x12835b0145706fbeULL, 0x243185be4ee4b28cULL, 0x550c7dc3d5ffb4e2ULL,
      0x72be5d74f27b896fULL, 0x80deb1fe3b1696b1ULL, 0x9bdc06a725c71235ULL,
      0xc19bf174cf692694ULL, 0xe49b69c19ef14ad2ULL, 0xefbe4786384f25e3ULL,
      0x0fc19dc68b8cd5b5ULL, 0x240ca1cc77ac9c65ULL, 0x2de92c6f592b0275ULL,
      0x4a7484aa6ea6e483ULL, 0x5cb0a9dcbd41fbd4ULL, 0x76f988da831153b5ULL,
      0x983e5152ee66dfabULL, 0xa831c66d2db43210ULL, 0xb00327c898fb213fULL,
      0xbf597fc7beef0ee4ULL, 0xc6e00bf33da88fc2ULL, 0xd5a79147930aa725ULL,
      0x06ca6351e003826fULL, 0x142929670a0e6e70ULL, 0x27b70a8546d22ffcULL,
      0x2e1b21385c26c926ULL, 0x4d2c6dfc5ac42aedULL, 0x53380d139d95b3dfULL,
      0x650a73548baf63deULL, 0x766a0abb3c77b2a8ULL, 0x81c2c92e47edaee6ULL,
      0x92722c851482353bULL, 0xa2bfe8a14cf10364ULL, 0xa81a664bbc423001ULL,
      0xc24b8b70d0f89791ULL, 0xc76c51a30654be30ULL, 0xd192e819d6ef5218ULL,
      0xd69906245565a910ULL, 0xf40e35855771202aULL, 0x106aa07032bbd1b8ULL,
      0x19a4c116b8d2d0c8ULL, 0x1e376c085141ab53ULL, 0x2748774cdf8eeb99ULL,
      0x34b0bcb5e19b48a8ULL, 0x391c0cb3c5c95a63ULL, 0x4ed8aa4ae3418acbULL,
      0x5b9cca4f7763e373ULL, 0x682e6ff3d6b2b8a3ULL, 0x748f82ee5defb2fcULL,
      0x78a5636f43172f60ULL, 0x84c87814a1f0ab72ULL, 0x8cc702081a6439ecULL,
      0x90befffa23631e28ULL, 0xa4506cebde82bde9ULL, 0xbef9a3f7b2c67915ULL,
      0xc67178f2e372532bULL, 0xca273eceea26619cULL, 0xd186b8c721c0c207ULL,
      0xeada7dd6cde0eb1eULL, 0xf57d4f7fee6ed178ULL, 0x06f067aa72176fbaULL,
      0x0a637dc5a2c898a6ULL, 0x113f9804bef90daeULL, 0x1b710b35131c471bULL,
      0x28db77f523047d84ULL, 0x32caab7b40c72493ULL, 0x3c9ebe0a15c9bebcULL,
      0x431d67c49c100d4cULL, 0x4cc5d4becb3e42b6ULL, 0x597f299cfc657e2aULL,
      0x5fcb6fab3ad6faecULL, 0x6c44198c4a475817ULL,
  };
  uint64_t h[8] = {
      0xcbbb9d5dc1059ed8ULL, 0x629a292a367cd507ULL, 0x9159015a3070dd17ULL,
      0x152fecd8f70e5939ULL, 0x67332667ffc00b31ULL, 0x8eb44a8768581511ULL,
      0xdb0c2e0d64f98fa7ULL, 0x47b5481dbefa4fa4ULL,
  };
  std::vector<uint8_t> msg(data, data + len);
  msg.push_back(0x80u);
  while ((msg.size() % 128) != 112) {
    msg.push_back(0x00u);
  }
  // 128-bit big-endian bit length (upper 64 bits zero for test lengths).
  for (int i = 0; i < 8; ++i) {
    msg.push_back(0x00u);
  }
  uint64_t bit_len = static_cast<uint64_t>(len) * 8u;
  for (int i = 7; i >= 0; --i) {
    msg.push_back(static_cast<uint8_t>((bit_len >> (i * 8)) & 0xffu));
  }
  for (size_t off = 0; off < msg.size(); off += 128) {
    uint64_t w[80];
    for (int i = 0; i < 16; ++i) {
      w[i] = 0;
      for (int b = 0; b < 8; ++b) {
        w[i] = (w[i] << 8) | msg[off + 8 * i + b];
      }
    }
    for (int i = 16; i < 80; ++i) {
      uint64_t s0 =
          Rotr64(w[i - 15], 1) ^ Rotr64(w[i - 15], 8) ^ (w[i - 15] >> 7);
      uint64_t s1 =
          Rotr64(w[i - 2], 19) ^ Rotr64(w[i - 2], 61) ^ (w[i - 2] >> 6);
      w[i] = w[i - 16] + s0 + w[i - 7] + s1;
    }
    uint64_t a = h[0], b = h[1], c = h[2], d = h[3];
    uint64_t e = h[4], f = h[5], g = h[6], hh = h[7];
    for (int i = 0; i < 80; ++i) {
      uint64_t s1 = Rotr64(e, 14) ^ Rotr64(e, 18) ^ Rotr64(e, 41);
      uint64_t ch = (e & f) ^ ((~e) & g);
      uint64_t t1 = hh + s1 + ch + kK[i] + w[i];
      uint64_t s0 = Rotr64(a, 28) ^ Rotr64(a, 34) ^ Rotr64(a, 39);
      uint64_t maj = (a & b) ^ (a & c) ^ (b & c);
      uint64_t t2 = s0 + maj;
      hh = g;
      g = f;
      f = e;
      e = d + t1;
      d = c;
      c = b;
      b = a;
      a = t1 + t2;
    }
    h[0] += a;
    h[1] += b;
    h[2] += c;
    h[3] += d;
    h[4] += e;
    h[5] += f;
    h[6] += g;
    h[7] += hh;
  }
  std::array<uint8_t, 48> out;
  for (int i = 0; i < 6; ++i) {
    for (int b = 0; b < 8; ++b) {
      out[8 * i + b] = static_cast<uint8_t>((h[i] >> ((7 - b) * 8)) & 0xffu);
    }
  }
  return out;
}

// ============================================================================
// Shared KAT vectors matching `util/design/gen_otp_rot_auth_json_unittest.py`.
// ============================================================================

ecdsa_p256_public_key_t MakeKatEcdsaKey(uint8_t base = 0x00u) {
  ecdsa_p256_public_key_t key;
  uint8_t raw[sizeof(key)];
  for (size_t i = 0; i < sizeof(raw); ++i) {
    raw[i] = static_cast<uint8_t>(base + i);
  }
  memcpy(&key, raw, sizeof(key));
  return key;
}

sigverify_spx_key_t MakeKatSpxKey(uint8_t base = 0x80u) {
  sigverify_spx_key_t key;
  uint8_t raw[sizeof(key)];
  for (size_t i = 0; i < sizeof(raw); ++i) {
    raw[i] = static_cast<uint8_t>(base + i);
  }
  memcpy(&key, raw, sizeof(key));
  return key;
}

std::array<uint8_t, 48> MakeSpxPqAnchor(const sigverify_spx_key_t &spx_key,
                                        sigverify_spx_config_id_t config_id) {
  std::array<uint8_t, 48> anchor{};
  memcpy(anchor.data(), spx_key.data, sizeof(spx_key.data));
  uint32_t cfg = static_cast<uint32_t>(config_id);
  memcpy(anchor.data() + sizeof(spx_key.data), &cfg, sizeof(cfg));
  return anchor;
}

// Exact golden SHA-384 `H_root` bytes from Python `hashlib.sha384` KATs.
constexpr std::array<uint8_t, 48> kGoldenEcdsaOnlyCommit = {
    0xd8, 0xe5, 0x20, 0x7f, 0xa7, 0x15, 0xb3, 0xc3, 0xd8, 0x8f, 0x1b, 0xd7,
    0x98, 0xa4, 0xee, 0xc9, 0xd4, 0x27, 0xc4, 0xad, 0x0e, 0x02, 0x2c, 0x20,
    0xed, 0xfc, 0x9d, 0x41, 0x0b, 0x30, 0x75, 0x8b, 0x85, 0xe5, 0x59, 0x52,
    0x69, 0x3e, 0xc5, 0xea, 0x86, 0xd1, 0xc6, 0xaf, 0xe3, 0xed, 0x03, 0x3a,
};

constexpr std::array<uint8_t, 48> kGoldenHybridPureCommit = {
    0xed, 0xc4, 0x8d, 0x18, 0x6f, 0x4b, 0x86, 0x6b, 0x83, 0x0b, 0xe8, 0xf8,
    0xbc, 0x56, 0x07, 0xd9, 0xfd, 0x61, 0xbe, 0x90, 0x37, 0xbb, 0xf8, 0x42,
    0x2e, 0x89, 0x3f, 0x8a, 0xef, 0xba, 0x72, 0xd7, 0xae, 0x64, 0x7f, 0xdb,
    0x8c, 0xd2, 0x00, 0x5a, 0xd1, 0x88, 0xaf, 0xd8, 0x21, 0x54, 0x52, 0x42,
};

constexpr std::array<uint8_t, 48> kGoldenHybridPrehashCommit = {
    0x3a, 0x72, 0x16, 0xfd, 0xdf, 0xe8, 0x38, 0xd4, 0x89, 0x80, 0x3b, 0x81,
    0xcb, 0x63, 0x16, 0xf8, 0x62, 0x20, 0xb2, 0x64, 0xee, 0x87, 0x1b, 0xaf,
    0x23, 0x00, 0xe5, 0x9a, 0xe9, 0xfa, 0x6d, 0x64, 0x4c, 0xf0, 0x0e, 0x0b,
    0x9d, 0x4c, 0x2f, 0x6a, 0x28, 0x9a, 0xa9, 0xe6, 0x76, 0xcf, 0x7d, 0x17,
};

class SigverifyOtpKeysTest : public ::testing::Test {
 protected:
  void SetUp() override {
    ON_CALL(hmac_, sha256(_, _, _))
        .WillByDefault(
            Invoke([](const void *data, size_t len, hmac_digest_t *digest) {
              // Hardware `hmac_sha256()` uses DIGEST_SWAP = 0, which places the
              // 32-byte SHA-256 digest in reversed byte order in SRAM.
              auto be = RefSha256Be(static_cast<const uint8_t *>(data), len);
              uint8_t rev[32];
              for (size_t i = 0; i < 32; ++i) {
                rev[i] = be[31 - i];
              }
              memcpy(digest->digest, rev, sizeof(rev));
            }));

    ON_CALL(hmac_, sha384(_, _, _))
        .WillByDefault(Invoke(
            [](const void *data, size_t len, hmac_sha384_digest_t *digest) {
              // Hardware `hmac_sha384()` uses DIGEST_SWAP = 1 ascending,
              // producing natural FIPS 180-4 byte order in SRAM.
              auto be = RefSha384Be(static_cast<const uint8_t *>(data), len);
              memcpy(digest->digest, be.data(), be.size());
            }));

    ON_CALL(rnd_, Uint32()).WillByDefault(Return(0u));
  }

  void PopulateIntegrityDigest(sigverify_otp_key_ctx_t *ctx) {
    auto be =
        RefSha256Be(reinterpret_cast<const uint8_t *>(&ctx->keys),
                    offsetof(sigverify_otp_keys_t, integrity_measurement));
    uint8_t rev[32];
    for (size_t i = 0; i < 32; ++i) {
      rev[i] = be[31 - i];
    }
    memcpy(ctx->keys.integrity_measurement.digest, rev, sizeof(rev));
  }

  void InstallSlot(sigverify_otp_key_ctx_t *ctx, size_t slot_idx,
                   sigverify_key_type_t key_type, uint32_t state,
                   uint32_t alg_id, const ecdsa_p256_public_key_t &ecdsa_key,
                   const uint8_t *pq_anchor = nullptr) {
    ctx->keys.slots[slot_idx].key_type = key_type;
    sigverify_otp_root_key_commit_compute(
        alg_id, &ecdsa_key, pq_anchor, &ctx->keys.slots[slot_idx].key_commit);
    ctx->states.root[slot_idx] = state;
  }

  NiceMock<rom_test::internal::MockHmac> hmac_;
  NiceMock<rom_test::internal::MockOtp> otp_;
  NiceMock<rom_test::internal::MockRnd> rnd_;
};

// ============================================================================
// C4-O1: Static Sizes & Partition Integrity SHA-256
// ============================================================================

TEST_F(SigverifyOtpKeysTest, PartitionLayoutAndSizesMatchHardware) {
  EXPECT_EQ(sizeof(sigverify_otp_root_key_slot_t), 52u);
  EXPECT_EQ(sizeof(sigverify_otp_keys_t), 464u);
  EXPECT_EQ(offsetof(sigverify_otp_keys_t, slots), 0u);
  EXPECT_EQ(offsetof(sigverify_otp_keys_t, reserved), 208u);
  EXPECT_EQ(offsetof(sigverify_otp_keys_t, integrity_measurement), 432u);
  EXPECT_EQ(sizeof(sigverify_otp_key_states_t), 32u);
  EXPECT_EQ(offsetof(sigverify_otp_key_states_t, root), 0u);
  EXPECT_EQ(offsetof(sigverify_otp_key_states_t, reserved), 16u);
  EXPECT_EQ(sizeof(sigverify_otp_keys_t),
            static_cast<size_t>(
                OTP_CTRL_PARAM_ROT_CREATOR_AUTH_CODESIGN_SIZE -
                OTP_CTRL_PARAM_ROT_CREATOR_AUTH_CODESIGN_DIGEST_SIZE));
  EXPECT_EQ(
      sizeof(sigverify_otp_key_states_t),
      static_cast<size_t>(OTP_CTRL_PARAM_ROT_CREATOR_AUTH_STATE_SIZE -
                          OTP_CTRL_PARAM_ROT_CREATOR_AUTH_STATE_DIGEST_SIZE));
}

TEST_F(SigverifyOtpKeysTest, InitAndPartitionIntegrityCheck) {
  sigverify_otp_key_ctx_t expected_ctx{};
  auto ecdsa = MakeKatEcdsaKey();
  InstallSlot(&expected_ctx, 2, kSigverifyKeyTypeProd,
              kSigVerifyKeyAuthStateProvisioned, kOwnershipKeyAlgEcdsaP256,
              ecdsa);
  PopulateIntegrityDigest(&expected_ctx);

  ON_CALL(otp_, read32(_)).WillByDefault(Invoke([&](uint32_t addr) -> uint32_t {
    if (addr >= OTP_CTRL_PARAM_ROT_CREATOR_AUTH_CODESIGN_OFFSET &&
        addr < OTP_CTRL_PARAM_ROT_CREATOR_AUTH_CODESIGN_OFFSET +
                   sizeof(sigverify_otp_keys_t)) {
      size_t word_idx =
          (addr - OTP_CTRL_PARAM_ROT_CREATOR_AUTH_CODESIGN_OFFSET) / 4;
      const uint32_t *words =
          reinterpret_cast<const uint32_t *>(&expected_ctx.keys);
      return words[word_idx];
    }
    if (addr >= OTP_CTRL_PARAM_ROT_CREATOR_AUTH_STATE_OFFSET &&
        addr < OTP_CTRL_PARAM_ROT_CREATOR_AUTH_STATE_OFFSET +
                   sizeof(sigverify_otp_key_states_t)) {
      size_t word_idx =
          (addr - OTP_CTRL_PARAM_ROT_CREATOR_AUTH_STATE_OFFSET) / 4;
      const uint32_t *words =
          reinterpret_cast<const uint32_t *>(&expected_ctx.states);
      return words[word_idx];
    }
    ADD_FAILURE() << "Unexpected OTP read32 address: " << addr;
    return 0u;
  }));

  sigverify_otp_key_ctx_t ctx{};
  EXPECT_EQ(sigverify_otp_keys_init(&ctx), kErrorOk);
  EXPECT_EQ(memcmp(&ctx, &expected_ctx, sizeof(ctx)), 0);

  // 1-bit flip in slot commit fails partition check.
  ctx.keys.slots[2].key_commit.digest[0] ^= 1u;
  EXPECT_EQ(sigverify_otp_keys_check(&ctx), kErrorSigverifyBadAuthPartition);
  ctx.keys.slots[2].key_commit.digest[0] ^= 1u;
  EXPECT_EQ(sigverify_otp_keys_check(&ctx), kErrorOk);

  // 1-bit flip in 224 B reserved region fails partition check.
  ctx.keys.reserved[55] ^= 0x80000000u;
  EXPECT_EQ(sigverify_otp_keys_check(&ctx), kErrorSigverifyBadAuthPartition);
  ctx.keys.reserved[55] ^= 0x80000000u;

  // 1-bit flip in integrity digest fails partition check.
  ctx.keys.integrity_measurement.digest[7] ^= 1u;
  EXPECT_EQ(sigverify_otp_keys_check(&ctx), kErrorSigverifyBadAuthPartition);
}

// ============================================================================
// C4-O2: Canonical SHA-384 `H_root` KAT Parity with Python Tooling
// ============================================================================

TEST_F(SigverifyOtpKeysTest, RootKeyCommitKatParityWithPython) {
  auto ecdsa = MakeKatEcdsaKey();
  auto spx = MakeKatSpxKey();

  hmac_sha384_digest_t got{};
  sigverify_otp_root_key_commit_compute(kOwnershipKeyAlgEcdsaP256, &ecdsa,
                                        nullptr, &got);
  EXPECT_EQ(memcmp(got.digest, kGoldenEcdsaOnlyCommit.data(), 48), 0);

  auto pure_anchor = MakeSpxPqAnchor(spx, kSigverifySpxConfigIdSha2128s);
  sigverify_otp_root_key_commit_compute(kOwnershipKeyAlgHybridSpxPure, &ecdsa,
                                        pure_anchor.data(), &got);
  EXPECT_EQ(memcmp(got.digest, kGoldenHybridPureCommit.data(), 48), 0);

  auto prehash_anchor =
      MakeSpxPqAnchor(spx, kSigverifySpxConfigIdSha2128sPrehash);
  sigverify_otp_root_key_commit_compute(kOwnershipKeyAlgHybridSpxPrehash,
                                        &ecdsa, prehash_anchor.data(), &got);
  EXPECT_EQ(memcmp(got.digest, kGoldenHybridPrehashCommit.data(), 48), 0);
}

// ============================================================================
// C4-O2(a): ECDSA-Only Match Across All 4 Slots & All Randomized Start Indices
// ============================================================================

TEST_F(SigverifyOtpKeysTest, EcdsaOnlyMatchesAllSlotsAndRandomStartIndices) {
  sigverify_otp_key_ctx_t ctx{};
  std::array<ecdsa_p256_public_key_t, 4> keys = {
      MakeKatEcdsaKey(0x00u),
      MakeKatEcdsaKey(0x40u),
      MakeKatEcdsaKey(0x80u),
      MakeKatEcdsaKey(0xc0u),
  };
  for (size_t s = 0; s < 4; ++s) {
    InstallSlot(&ctx, s, kSigverifyKeyTypeProd,
                kSigVerifyKeyAuthStateProvisioned, kOwnershipKeyAlgEcdsaP256,
                keys[s]);
  }

  // Test all 4 start indices produced by `(rnd_uint32() * 4) >> 32`.
  const std::array<uint32_t, 4> kRndSeeds = {
      0x00000000u,  // start = 0
      0x40000000u,  // start = 1
      0x80000000u,  // start = 2
      0xc0000000u,  // start = 3
  };
  for (uint32_t seed : kRndSeeds) {
    ON_CALL(rnd_, Uint32()).WillByDefault(Return(seed));
    for (size_t s = 0; s < 4; ++s) {
      size_t got_slot = UINT32_MAX;
      sigverify_key_type_t got_type = static_cast<sigverify_key_type_t>(0);
      EXPECT_EQ(sigverify_ecdsa_p256_root_key_verify(
                    &ctx, &keys[s], kLcStateProd, &got_slot, &got_type),
                kErrorOk);
      EXPECT_EQ(got_slot, s);
      EXPECT_EQ(got_type, kSigverifyKeyTypeProd);
    }
  }
}

// ============================================================================
// C4-O2(b): Hybrid SLH-DSA (Pure + Prehash) & Cross-Slot Mixing Rejection
// ============================================================================

TEST_F(SigverifyOtpKeysTest, HybridSpxPurePrehashAndCrossSlotRejection) {
  sigverify_otp_key_ctx_t ctx{};
  auto ecdsa0 = MakeKatEcdsaKey(0x00u);
  auto spx0 = MakeKatSpxKey(0x80u);
  auto ecdsa1 = MakeKatEcdsaKey(0x40u);
  auto spx1 = MakeKatSpxKey(0xa0u);

  auto anchor0 = MakeSpxPqAnchor(spx0, kSigverifySpxConfigIdSha2128s);
  auto anchor1 = MakeSpxPqAnchor(spx1, kSigverifySpxConfigIdSha2128sPrehash);

  InstallSlot(&ctx, 2, kSigverifyKeyTypeProd, kSigVerifyKeyAuthStateProvisioned,
              kOwnershipKeyAlgHybridSpxPure, ecdsa0, anchor0.data());
  InstallSlot(&ctx, 3, kSigverifyKeyTypeProd, kSigVerifyKeyAuthStateProvisioned,
              kOwnershipKeyAlgHybridSpxPrehash, ecdsa1, anchor1.data());

  // Slot 2 matches Pure SHA2_128S.
  sigverify_spx_config_id_t cfg = static_cast<sigverify_spx_config_id_t>(0);
  size_t slot = UINT32_MAX;
  sigverify_key_type_t type = static_cast<sigverify_key_type_t>(0);
  EXPECT_EQ(sigverify_spx_root_key_verify(&ctx, &ecdsa0, &spx0, kLcStateProd,
                                          &cfg, &slot, &type),
            kErrorOk);
  EXPECT_EQ(cfg, kSigverifySpxConfigIdSha2128s);
  EXPECT_EQ(slot, 2u);
  EXPECT_EQ(type, kSigverifyKeyTypeProd);

  // Slot 3 matches Prehash SHA2_128S_PREHASH.
  EXPECT_EQ(sigverify_spx_root_key_verify(&ctx, &ecdsa1, &spx1, kLcStateProd,
                                          &cfg, &slot, &type),
            kErrorOk);
  EXPECT_EQ(cfg, kSigverifySpxConfigIdSha2128sPrehash);
  EXPECT_EQ(slot, 3u);
  EXPECT_EQ(type, kSigverifyKeyTypeProd);

  // Cross-slot mixing (ECDSA from slot 2 + SPX from slot 3) MUST fail closed!
  EXPECT_EQ(sigverify_spx_root_key_verify(&ctx, &ecdsa0, &spx1, kLcStateProd,
                                          &cfg, &slot, &type),
            kErrorSigverifyBadEcdsaKey);
  EXPECT_EQ(sigverify_spx_root_key_verify(&ctx, &ecdsa1, &spx0, kLcStateProd,
                                          &cfg, &slot, &type),
            kErrorSigverifyBadEcdsaKey);

  // ECDSA-only query against hybrid-committed slots MUST fail closed!
  EXPECT_EQ(sigverify_ecdsa_p256_root_key_verify(&ctx, &ecdsa0, kLcStateProd,
                                                 &slot, &type),
            kErrorSigverifyBadEcdsaKey);
}

// ============================================================================
// C4-O2(c): Single-Bit Perturbation Rejection
// ============================================================================

TEST_F(SigverifyOtpKeysTest, SingleBitFlipsRejected) {
  sigverify_otp_key_ctx_t ctx{};
  auto ecdsa = MakeKatEcdsaKey();
  auto spx = MakeKatSpxKey();
  auto anchor = MakeSpxPqAnchor(spx, kSigverifySpxConfigIdSha2128s);
  InstallSlot(&ctx, 1, kSigverifyKeyTypeProd, kSigVerifyKeyAuthStateProvisioned,
              kOwnershipKeyAlgHybridSpxPure, ecdsa, anchor.data());

  // 1-bit flip in ECDSA public key.
  auto bad_ecdsa = ecdsa;
  bad_ecdsa.y[7] ^= 1u;
  EXPECT_EQ(sigverify_otp_root_key_verify(
                &ctx, kLcStateProd, kOwnershipKeyAlgHybridSpxPure, &bad_ecdsa,
                anchor.data(), nullptr, nullptr),
            kErrorSigverifyBadEcdsaKey);

  // 1-bit flip in alg_id.
  EXPECT_EQ(sigverify_otp_root_key_verify(
                &ctx, kLcStateProd, kOwnershipKeyAlgHybridSpxPure ^ 1u, &ecdsa,
                anchor.data(), nullptr, nullptr),
            kErrorSigverifyBadEcdsaKey);

  // 1-bit flip in pq_anchor (both SPX key byte and config_id byte).
  auto bad_anchor = anchor;
  bad_anchor[0] ^= 1u;
  EXPECT_EQ(sigverify_otp_root_key_verify(&ctx, kLcStateProd,
                                          kOwnershipKeyAlgHybridSpxPure, &ecdsa,
                                          bad_anchor.data(), nullptr, nullptr),
            kErrorSigverifyBadEcdsaKey);
  bad_anchor = anchor;
  bad_anchor[32] ^= 1u;
  EXPECT_EQ(sigverify_otp_root_key_verify(&ctx, kLcStateProd,
                                          kOwnershipKeyAlgHybridSpxPure, &ecdsa,
                                          bad_anchor.data(), nullptr, nullptr),
            kErrorSigverifyBadEcdsaKey);

  // 1-bit flip in stored OTP H_root commit.
  ctx.keys.slots[1].key_commit.digest[11] ^= 0x80000000u;
  EXPECT_EQ(sigverify_otp_root_key_verify(&ctx, kLcStateProd,
                                          kOwnershipKeyAlgHybridSpxPure, &ecdsa,
                                          anchor.data(), nullptr, nullptr),
            kErrorSigverifyBadEcdsaKey);
}

// ============================================================================
// C4-O2(d): Blank & Revoked Slot Rejection (Including Blank key_type == 0)
// ============================================================================

TEST_F(SigverifyOtpKeysTest, BlankAndRevokedSlotsRejectedWithoutTrapping) {
  sigverify_otp_key_ctx_t ctx{};
  auto ecdsa = MakeKatEcdsaKey();

  // Slot 0: BLANK with key_type == 0 (must NOT trap!).
  InstallSlot(&ctx, 0, static_cast<sigverify_key_type_t>(0),
              kSigVerifyKeyAuthStateBlank, kOwnershipKeyAlgEcdsaP256, ecdsa);
  // Slot 1: REVOKED with valid PROD key_type.
  InstallSlot(&ctx, 1, kSigverifyKeyTypeProd, kSigVerifyKeyAuthStateRevoked,
              kOwnershipKeyAlgEcdsaP256, ecdsa);
  // Slot 2: Arbitrary corrupted state word with key_type == 0.
  InstallSlot(&ctx, 2, static_cast<sigverify_key_type_t>(0), 0xdeadbeefu,
              kOwnershipKeyAlgEcdsaP256, ecdsa);

  EXPECT_EQ(sigverify_ecdsa_p256_root_key_verify(&ctx, &ecdsa, kLcStateProd,
                                                 nullptr, nullptr),
            kErrorSigverifyBadEcdsaKey);
}

// ============================================================================
// C4-O2(e): Full key_type x lc_state Matrix + Corrupted key_type Trap
// ============================================================================

TEST_F(SigverifyOtpKeysTest, KeyTypeByLifecycleStateMatrix) {
  struct Case {
    sigverify_key_type_t key_type;
    lifecycle_state_t lc_state;
    rom_error_t expected;
  };
  const Case kMatrix[] = {
      // TEST key: allowed in TEST & RMA, rejected in DEV, PROD, PROD_END.
      {kSigverifyKeyTypeTest, kLcStateTest, kErrorOk},
      {kSigverifyKeyTypeTest, kLcStateRma, kErrorOk},
      {kSigverifyKeyTypeTest, kLcStateDev, kErrorSigverifyBadEcdsaKey},
      {kSigverifyKeyTypeTest, kLcStateProd, kErrorSigverifyBadEcdsaKey},
      {kSigverifyKeyTypeTest, kLcStateProdEnd, kErrorSigverifyBadEcdsaKey},

      // DEV key: allowed in TEST, RMA, DEV; rejected in PROD, PROD_END.
      {kSigverifyKeyTypeDev, kLcStateTest, kErrorOk},
      {kSigverifyKeyTypeDev, kLcStateRma, kErrorOk},
      {kSigverifyKeyTypeDev, kLcStateDev, kErrorOk},
      {kSigverifyKeyTypeDev, kLcStateProd, kErrorSigverifyBadEcdsaKey},
      {kSigverifyKeyTypeDev, kLcStateProdEnd, kErrorSigverifyBadEcdsaKey},

      // PROD key: allowed in all operational lifecycle states.
      {kSigverifyKeyTypeProd, kLcStateTest, kErrorOk},
      {kSigverifyKeyTypeProd, kLcStateRma, kErrorOk},
      {kSigverifyKeyTypeProd, kLcStateDev, kErrorOk},
      {kSigverifyKeyTypeProd, kLcStateProd, kErrorOk},
      {kSigverifyKeyTypeProd, kLcStateProdEnd, kErrorOk},
  };

  auto ecdsa = MakeKatEcdsaKey();
  for (const auto &c : kMatrix) {
    sigverify_otp_key_ctx_t ctx{};
    InstallSlot(&ctx, 0, c.key_type, kSigVerifyKeyAuthStateProvisioned,
                kOwnershipKeyAlgEcdsaP256, ecdsa);
    EXPECT_EQ(sigverify_ecdsa_p256_root_key_verify(&ctx, &ecdsa, c.lc_state,
                                                   nullptr, nullptr),
              c.expected);
  }
}

TEST_F(SigverifyOtpKeysTest, CorruptedKeyTypeInProvisionedMatchingSlotTraps) {
  sigverify_otp_key_ctx_t ctx{};
  auto ecdsa = MakeKatEcdsaKey();
  InstallSlot(&ctx, 0, static_cast<sigverify_key_type_t>(0x12345678u),
              kSigVerifyKeyAuthStateProvisioned, kOwnershipKeyAlgEcdsaP256,
              ecdsa);
  EXPECT_DEATH(
      {
        rom_error_t err = sigverify_ecdsa_p256_root_key_verify(
            &ctx, &ecdsa, kLcStateProd, nullptr, nullptr);
        (void)err;
      },
      "");
}

}  // namespace
}  // namespace sigverify_otp_keys_unittest
