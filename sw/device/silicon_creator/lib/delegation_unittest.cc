// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/silicon_creator/lib/delegation.h"

#include <array>
#include <cstdint>
#include <cstring>
#include <vector>

#include "gmock/gmock.h"
#include "gtest/gtest.h"
#include "sw/device/silicon_creator/lib/base/chip.h"
#include "sw/device/silicon_creator/lib/drivers/mock_hmac.h"
#include "sw/device/silicon_creator/lib/drivers/mock_lifecycle.h"
#include "sw/device/silicon_creator/lib/drivers/mock_otp.h"
#include "sw/device/silicon_creator/lib/ownership/datatypes.h"
#include "sw/device/silicon_creator/testing/rom_test.h"

#include "hw/top/otp_ctrl_regs.h"  // Generated.

namespace delegation_unittest {
namespace {

using ::testing::_;
using ::testing::ElementsAreArray;
using ::testing::Invoke;
using ::testing::Return;
using ::testing::SetArgPointee;

// Minimal FIPS 180-4 SHA-256 reference implementation for end-to-end KAT
// testing of `delegation_cert_digest_compute` and
// `delegation_build_spx_preimage` via `MockHmac`.
class SoftwareSha256 {
 public:
  void Configure(bool big_endian) {
    big_endian_ = big_endian;
    buf_.clear();
  }

  void Update(const void *data, size_t len) {
    const auto *bytes = static_cast<const uint8_t *>(data);
    buf_.insert(buf_.end(), bytes, bytes + len);
  }

  void Final(hmac_digest_t *out) {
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

    std::vector<uint8_t> msg = buf_;
    uint64_t bit_len = static_cast<uint64_t>(msg.size()) * 8u;
    msg.push_back(0x80u);
    while ((msg.size() % 64u) != 56u) {
      msg.push_back(0x00u);
    }
    for (int i = 7; i >= 0; --i) {
      msg.push_back(static_cast<uint8_t>((bit_len >> (i * 8)) & 0xffu));
    }

    auto rotr = [](uint32_t x, uint32_t n) {
      return (x >> n) | (x << (32 - n));
    };
    for (size_t off = 0; off < msg.size(); off += 64u) {
      uint32_t w[64];
      for (size_t i = 0; i < 16; ++i) {
        w[i] = (static_cast<uint32_t>(msg[off + 4 * i + 0]) << 24) |
               (static_cast<uint32_t>(msg[off + 4 * i + 1]) << 16) |
               (static_cast<uint32_t>(msg[off + 4 * i + 2]) << 8) |
               (static_cast<uint32_t>(msg[off + 4 * i + 3]));
      }
      for (size_t i = 16; i < 64; ++i) {
        uint32_t s0 =
            rotr(w[i - 15], 7) ^ rotr(w[i - 15], 18) ^ (w[i - 15] >> 3);
        uint32_t s1 =
            rotr(w[i - 2], 17) ^ rotr(w[i - 2], 19) ^ (w[i - 2] >> 10);
        w[i] = w[i - 16] + s0 + w[i - 7] + s1;
      }

      uint32_t a = h[0], b = h[1], c = h[2], d = h[3];
      uint32_t e = h[4], f = h[5], g = h[6], hh = h[7];
      for (size_t i = 0; i < 64; ++i) {
        uint32_t s1 = rotr(e, 6) ^ rotr(e, 11) ^ rotr(e, 25);
        uint32_t ch = (e & f) ^ ((~e) & g);
        uint32_t temp1 = hh + s1 + ch + kK[i] + w[i];
        uint32_t s0 = rotr(a, 2) ^ rotr(a, 13) ^ rotr(a, 22);
        uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
        uint32_t temp2 = s0 + maj;

        hh = g;
        g = f;
        f = e;
        e = d + temp1;
        d = c;
        c = b;
        b = a;
        a = temp1 + temp2;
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

    uint8_t digest_be[32];
    for (size_t i = 0; i < 8; ++i) {
      digest_be[4 * i + 0] = static_cast<uint8_t>((h[i] >> 24) & 0xffu);
      digest_be[4 * i + 1] = static_cast<uint8_t>((h[i] >> 16) & 0xffu);
      digest_be[4 * i + 2] = static_cast<uint8_t>((h[i] >> 8) & 0xffu);
      digest_be[4 * i + 3] = static_cast<uint8_t>(h[i] & 0xffu);
    }

    if (big_endian_) {
      memcpy(out->digest, digest_be, sizeof(digest_be));
    } else {
      uint8_t digest_le[32];
      for (size_t i = 0; i < 32; ++i) {
        digest_le[i] = digest_be[31 - i];
      }
      memcpy(out->digest, digest_le, sizeof(digest_le));
    }
  }

 private:
  bool big_endian_ = false;
  std::vector<uint8_t> buf_;
};

class DelegationTest : public rom_test::RomTest {
 protected:
  manifest_ext_delegation_cert_t MakeValidCert(
      uint32_t cert_type = kCertTypeLeaf,
      uint32_t target_id = CHIP_BL0_IDENTIFIER,
      uint32_t alg = kOwnershipKeyAlgEcdsaP256,
      uint32_t domain = kOwnerAppDomainProd) {
    manifest_ext_delegation_cert_t cert{};
    cert.cert_type = cert_type;
    cert.version = kDelegationCertVersion1;
    cert.issuer_key_id = 0x11223344u;
    cert.delegate_key_alg = alg;
    cert.constraints.target_identifier = target_id;
    cert.constraints.min_security_version = 1;
    cert.constraints.max_security_version = 10;
    cert.constraints.allowed_slots = 0x3u;
    cert.constraints.usage_constraint = kDelegationUsageConstraintCapMask;
    cert.constraints.required_selector_bits = 0;
    cert.constraints.key_domain = domain;
    return cert;
  }

  manifest_t MakeValidManifest(uint32_t identifier = CHIP_BL0_IDENTIFIER,
                               uint32_t secver = 5, uint32_t max_key_ver = 5) {
    manifest_t m{};
    m.manifest_version.major = kManifestVersionMajor2;
    m.identifier = identifier;
    m.security_version = secver;
    m.max_key_version = max_key_ver;
    m.usage_constraints.selector_bits = 0;
    return m;
  }

  rom_test::MockHmac hmac_;
  rom_test::MockLifecycle lc_;
  rom_test::MockOtp otp_;
};

// ============================================================================
// C2-R1: Role & Depth validation
// ============================================================================
TEST_F(DelegationTest, RoleValidation) {
  auto leaf = MakeValidCert(kCertTypeLeaf);
  auto interm = MakeValidCert(kCertTypeIntermediate);

  // Depth 1: Leaf OK; Intermediate, legacy ASCII 'LEAF', 0, and 1-bit flip
  // rejected.
  EXPECT_EQ(delegation_validate_cert_structure(
                &leaf, kCertTypeLeaf, CHIP_BL0_IDENTIFIER, kHardenedBoolTrue),
            kErrorOk);
  EXPECT_EQ(delegation_validate_cert_structure(
                &interm, kCertTypeLeaf, CHIP_BL0_IDENTIFIER, kHardenedBoolTrue),
            kErrorDelegationBadCertType);

  auto bad = leaf;
  bad.cert_type = 0x4c454146u;  // legacy ASCII "LEAF"
  EXPECT_EQ(delegation_validate_cert_structure(
                &bad, kCertTypeLeaf, CHIP_BL0_IDENTIFIER, kHardenedBoolTrue),
            kErrorDelegationBadCertType);

  bad.cert_type = 0u;
  EXPECT_EQ(delegation_validate_cert_structure(
                &bad, kCertTypeLeaf, CHIP_BL0_IDENTIFIER, kHardenedBoolTrue),
            kErrorDelegationBadCertType);

  bad.cert_type = kCertTypeLeaf ^ 1u;
  EXPECT_EQ(delegation_validate_cert_structure(
                &bad, kCertTypeLeaf, CHIP_BL0_IDENTIFIER, kHardenedBoolTrue),
            kErrorDelegationBadCertType);

  // Depth 2: [Interm, Leaf] OK; [Leaf, Interm], [Leaf, Leaf], [Interm, Interm]
  // rejected by expected role check.
  EXPECT_EQ(delegation_validate_cert_structure(&interm, kCertTypeIntermediate,
                                               CHIP_BL0_IDENTIFIER,
                                               kHardenedBoolTrue),
            kErrorOk);
  EXPECT_EQ(
      delegation_validate_cert_structure(
          &leaf, kCertTypeIntermediate, CHIP_BL0_IDENTIFIER, kHardenedBoolTrue),
      kErrorDelegationBadCertType);
  EXPECT_EQ(delegation_validate_cert_structure(
                &interm, kCertTypeLeaf, CHIP_BL0_IDENTIFIER, kHardenedBoolTrue),
            kErrorDelegationBadCertType);
}

// ============================================================================
// C2-V1 & C2-H1: Certificate Version & Reserved Bits (hard failures)
// ============================================================================
TEST_F(DelegationTest, CertVersionAndReservedBits) {
  auto cert = MakeValidCert();
  auto manifest = MakeValidManifest();

  // Cert version 1 OK; 0 and 2 fail HARD (kErrorDelegationBadConstraint).
  EXPECT_EQ(delegation_validate_cert_structure(
                &cert, kCertTypeLeaf, CHIP_BL0_IDENTIFIER, kHardenedBoolTrue),
            kErrorOk);
  cert.version = 0;
  EXPECT_EQ(delegation_validate_cert_structure(
                &cert, kCertTypeLeaf, CHIP_BL0_IDENTIFIER, kHardenedBoolTrue),
            kErrorDelegationBadConstraint);
  cert.version = 2;
  EXPECT_EQ(delegation_validate_cert_structure(
                &cert, kCertTypeLeaf, CHIP_BL0_IDENTIFIER, kHardenedBoolTrue),
            kErrorDelegationBadConstraint);
  cert.version = kDelegationCertVersion1;

  // usage_constraint reserved bits (15, 16, 31).
  for (uint32_t bad_bit : {15u, 16u, 31u}) {
    cert.constraints.usage_constraint =
        kDelegationUsageConstraintCapMask | (1u << bad_bit);
    EXPECT_EQ(delegation_validate_cert_structure(
                  &cert, kCertTypeLeaf, CHIP_BL0_IDENTIFIER, kHardenedBoolTrue),
              kErrorDelegationBadConstraint);
    EXPECT_EQ(delegation_check_constraints(&manifest, 0, &cert, kBootSlotA, 0),
              kErrorDelegationBadConstraint);
  }
  cert.constraints.usage_constraint = kDelegationUsageConstraintCapMask;

  // required_selector_bits reserved bits (12, 31).
  for (uint32_t bad_bit : {12u, 31u}) {
    cert.constraints.required_selector_bits = 1u << bad_bit;
    EXPECT_EQ(delegation_validate_cert_structure(
                  &cert, kCertTypeLeaf, CHIP_BL0_IDENTIFIER, kHardenedBoolTrue),
              kErrorDelegationBadConstraint);
    EXPECT_EQ(delegation_check_constraints(&manifest, 0, &cert, kBootSlotA, 0),
              kErrorDelegationBadConstraint);
  }
  cert.constraints.required_selector_bits = 0;

  // manifest.selector_bits upper bits (11, 16, 31).
  for (uint32_t bad_bit : {11u, 16u, 31u}) {
    manifest.usage_constraints.selector_bits = 1u << bad_bit;
    EXPECT_EQ(delegation_check_constraints(&manifest, 0, &cert, kBootSlotA, 0),
              kErrorDelegationBadConstraint);
  }
  manifest.usage_constraints.selector_bits = 0;

  // allowed_slots reserved bits (0x4) fail HARD
  // (kErrorDelegationBadConstraint).
  cert.constraints.allowed_slots = 0x4u;
  EXPECT_EQ(delegation_validate_cert_structure(
                &cert, kCertTypeLeaf, CHIP_BL0_IDENTIFIER, kHardenedBoolTrue),
            kErrorDelegationBadConstraint);
  EXPECT_EQ(delegation_check_constraints(&manifest, 0, &cert, kBootSlotA, 0),
            kErrorDelegationBadConstraint);
  cert.constraints.allowed_slots = 0x3u;

  // life_cycle_state reserved bits (0x20) and empty (0x00) when Bit 10 set.
  cert.constraints.usage_constraint |=
      (1u << kManifestSelectorBitLifeCycleState);
  cert.constraints.life_cycle_state = 0x20u;
  EXPECT_EQ(delegation_validate_cert_structure(
                &cert, kCertTypeLeaf, CHIP_BL0_IDENTIFIER, kHardenedBoolTrue),
            kErrorDelegationBadLifecycle);
  EXPECT_EQ(delegation_check_constraints(&manifest, 0, &cert, kBootSlotA, 0),
            kErrorDelegationBadLifecycle);
  cert.constraints.life_cycle_state = 0x00u;
  EXPECT_EQ(delegation_validate_cert_structure(
                &cert, kCertTypeLeaf, CHIP_BL0_IDENTIFIER, kHardenedBoolTrue),
            kErrorDelegationBadLifecycle);
}

// ============================================================================
// C2-I1: Target Identifier Binding
// ============================================================================
TEST_F(DelegationTest, TargetIdentifierBinding) {
  auto bl0_cert = MakeValidCert(kCertTypeLeaf, CHIP_BL0_IDENTIFIER);
  auto re_cert = MakeValidCert(kCertTypeLeaf, CHIP_ROM_EXT_IDENTIFIER);
  auto bl0_man = MakeValidManifest(CHIP_BL0_IDENTIFIER);
  auto re_man = MakeValidManifest(CHIP_ROM_EXT_IDENTIFIER);

  EXPECT_EQ(
      delegation_validate_cert_structure(
          &bl0_cert, kCertTypeLeaf, CHIP_BL0_IDENTIFIER, kHardenedBoolTrue),
      kErrorOk);
  EXPECT_EQ(delegation_check_constraints(&bl0_man, 0, &bl0_cert, kBootSlotA, 0),
            kErrorOk);

  EXPECT_EQ(
      delegation_validate_cert_structure(
          &re_cert, kCertTypeLeaf, CHIP_ROM_EXT_IDENTIFIER, kHardenedBoolFalse),
      kErrorOk);
  EXPECT_EQ(delegation_check_constraints(&re_man, 0, &re_cert, kBootSlotA, 0),
            kErrorOk);

  // Cross-stage replay rejected.
  EXPECT_EQ(delegation_validate_cert_structure(&bl0_cert, kCertTypeLeaf,
                                               CHIP_ROM_EXT_IDENTIFIER,
                                               kHardenedBoolFalse),
            kErrorDelegationBadIdentifier);
  EXPECT_EQ(delegation_check_constraints(&re_man, 0, &bl0_cert, kBootSlotA, 0),
            kErrorDelegationBadIdentifier);
  EXPECT_EQ(delegation_check_constraints(&bl0_man, 0, &re_cert, kBootSlotA, 0),
            kErrorDelegationBadIdentifier);

  // Wildcard 0 rejected.
  auto zero_cert = bl0_cert;
  zero_cert.constraints.target_identifier = 0;
  EXPECT_EQ(
      delegation_validate_cert_structure(
          &zero_cert, kCertTypeLeaf, CHIP_BL0_IDENTIFIER, kHardenedBoolTrue),
      kErrorDelegationBadIdentifier);
  EXPECT_EQ(
      delegation_check_constraints(&bl0_man, 0, &zero_cert, kBootSlotA, 0),
      kErrorDelegationBadIdentifier);

  // Unknown identifier rejected even if manifest matches.
  auto unk_cert = bl0_cert;
  unk_cert.constraints.target_identifier = 0x12345678u;
  auto unk_man = bl0_man;
  unk_man.identifier = 0x12345678u;
  EXPECT_EQ(delegation_validate_cert_structure(&unk_cert, kCertTypeLeaf,
                                               0x12345678u, kHardenedBoolTrue),
            kErrorDelegationBadIdentifier);
  EXPECT_EQ(delegation_check_constraints(&unk_man, 0, &unk_cert, kBootSlotA, 0),
            kErrorDelegationBadIdentifier);
}

// ============================================================================
// C2-S1 & C2-H1: SVN, Revocability Cap (<= 0xFFFFFFFD) & max_key_version
// ============================================================================
TEST_F(DelegationTest, SecurityVersionBoundsAndRevocabilityCap) {
  auto cert = MakeValidCert();
  auto manifest = MakeValidManifest();

  // Exact upper boundary 0xFFFFFFFD OK.
  cert.constraints.min_security_version = 0;
  cert.constraints.max_security_version = 0xFFFFFFFDu;
  manifest.security_version = 0xFFFFFFFDu;
  manifest.max_key_version = 0xFFFFFFFDu;
  EXPECT_EQ(delegation_validate_cert_structure(
                &cert, kCertTypeLeaf, CHIP_BL0_IDENTIFIER, kHardenedBoolTrue),
            kErrorOk);
  EXPECT_EQ(delegation_check_constraints(&manifest, 0, &cert, kBootSlotA, 0),
            kErrorOk);

  // Revocability cap: 0xFFFFFFFE and 0xFFFFFFFF unconditionally fail HARD
  // (kErrorDelegationBadConstraint) even with PERSO_INITIAL + ratchet=0 (D5).
  cert.constraints.usage_constraint =
      (1u << kManifestSelectorBitManufStateCreator);
  cert.constraints.manuf_state_creator = 0x494e4954u;  // PERSO_INITIAL
  for (uint32_t bad_max : {0xFFFFFFFEu, 0xFFFFFFFFu}) {
    cert.constraints.max_security_version = bad_max;
    EXPECT_EQ(delegation_validate_cert_structure(
                  &cert, kCertTypeLeaf, CHIP_BL0_IDENTIFIER, kHardenedBoolTrue),
              kErrorDelegationBadConstraint);
    EXPECT_EQ(delegation_check_constraints(&manifest, 0, &cert, kBootSlotA, 0),
              kErrorDelegationBadConstraint);
  }

  // Malformed min > max fails HARD (kErrorDelegationBadConstraint).
  cert = MakeValidCert();
  cert.constraints.min_security_version = 10;
  cert.constraints.max_security_version = 5;
  EXPECT_EQ(delegation_validate_cert_structure(
                &cert, kCertTypeLeaf, CHIP_BL0_IDENTIFIER, kHardenedBoolTrue),
            kErrorDelegationBadConstraint);
  EXPECT_EQ(delegation_check_constraints(&manifest, 0, &cert, kBootSlotA, 0),
            kErrorDelegationBadConstraint);

  // Operational SVN failures fail SOFT (kErrorDelegationBadVersion).
  cert.constraints.min_security_version = 5;
  cert.constraints.max_security_version = 10;
  manifest.security_version = 4;
  manifest.max_key_version = 4;
  EXPECT_EQ(delegation_check_constraints(&manifest, 0, &cert, kBootSlotA, 0),
            kErrorDelegationBadVersion);

  manifest.security_version = 11;
  manifest.max_key_version = 5;
  EXPECT_EQ(delegation_check_constraints(&manifest, 0, &cert, kBootSlotA, 0),
            kErrorDelegationBadVersion);

  manifest.security_version = 8;
  manifest.max_key_version = 11;
  EXPECT_EQ(delegation_check_constraints(&manifest, 0, &cert, kBootSlotA, 0),
            kErrorDelegationBadVersion);

  // Anti-rollback floor check (ar_floor > manifest.secver or ar_floor > max).
  manifest.security_version = 8;
  manifest.max_key_version = 8;
  EXPECT_EQ(delegation_check_constraints(&manifest, 8, &cert, kBootSlotA, 0),
            kErrorOk);
  EXPECT_EQ(delegation_check_constraints(&manifest, 9, &cert, kBootSlotA, 0),
            kErrorDelegationBadVersion);
  EXPECT_EQ(delegation_check_constraints(&manifest, 11, &cert, kBootSlotA, 0),
            kErrorDelegationBadVersion);
}

// ============================================================================
// C2-L1 & C2-N2: Allowed Slots (boot_slot_t)
// ============================================================================
TEST_F(DelegationTest, AllowedSlots) {
  auto cert = MakeValidCert();
  auto manifest = MakeValidManifest();

  // 0 normalizes to both A and B; invalid slot fails HARD (BadConstraint).
  cert.constraints.allowed_slots = 0;
  EXPECT_EQ(delegation_check_constraints(&manifest, 0, &cert, kBootSlotA, 0),
            kErrorOk);
  EXPECT_EQ(delegation_check_constraints(&manifest, 0, &cert, kBootSlotB, 0),
            kErrorOk);
  EXPECT_EQ(delegation_check_constraints(&manifest, 0, &cert,
                                         kBootSlotUnspecified, 0),
            kErrorDelegationBadConstraint);

  // 0x3 allows A and B; invalid/corrupted slot fails HARD (BadConstraint).
  cert.constraints.allowed_slots = 0x3u;
  EXPECT_EQ(delegation_check_constraints(&manifest, 0, &cert, kBootSlotA, 0),
            kErrorOk);
  EXPECT_EQ(delegation_check_constraints(&manifest, 0, &cert, kBootSlotB, 0),
            kErrorOk);
  EXPECT_EQ(delegation_check_constraints(&manifest, 0, &cert,
                                         static_cast<boot_slot_t>(0), 0),
            kErrorDelegationBadConstraint);
  EXPECT_EQ(
      delegation_check_constraints(&manifest, 0, &cert,
                                   static_cast<boot_slot_t>(kBootSlotA ^ 1), 0),
      kErrorDelegationBadConstraint);

  // 0x1 allows A, rejects B with SOFT BadSlot.
  cert.constraints.allowed_slots = 0x1u;
  EXPECT_EQ(delegation_check_constraints(&manifest, 0, &cert, kBootSlotA, 0),
            kErrorOk);
  EXPECT_EQ(delegation_check_constraints(&manifest, 0, &cert, kBootSlotB, 0),
            kErrorDelegationBadSlot);

  // 0x2 allows B, rejects A with SOFT BadSlot.
  cert.constraints.allowed_slots = 0x2u;
  EXPECT_EQ(delegation_check_constraints(&manifest, 0, &cert, kBootSlotB, 0),
            kErrorOk);
  EXPECT_EQ(delegation_check_constraints(&manifest, 0, &cert, kBootSlotA, 0),
            kErrorDelegationBadSlot);
}

// ============================================================================
// C2-H1: Hardware Selectors (Bits 0..10) & expiration_epoch ignored
// ============================================================================
TEST_F(DelegationTest, HardwareSelectorsAndLifecycleMask) {
  // Verify delegation_lc_state_to_mask for all 5 states + unknown.
  EXPECT_EQ(delegation_lc_state_to_mask(kLcStateTest), 0x01u);
  EXPECT_EQ(delegation_lc_state_to_mask(kLcStateDev), 0x02u);
  EXPECT_EQ(delegation_lc_state_to_mask(kLcStateProd), 0x04u);
  EXPECT_EQ(delegation_lc_state_to_mask(kLcStateProdEnd), 0x08u);
  EXPECT_EQ(delegation_lc_state_to_mask(kLcStateRma), 0x10u);
  EXPECT_EQ(delegation_lc_state_to_mask(static_cast<lifecycle_state_t>(0x1234)),
            0x00u);

  const lifecycle_device_id_t kHwDevId = {
      .device_id = {0x10, 0x21, 0x32, 0x43, 0x54, 0x65, 0x76, 0x87},
  };
  auto manifest = MakeValidManifest();

  // Each device_id[0..7] bit individually: match OK, mismatch -> BadDeviceId,
  // unselected words ignored.
  for (size_t bit = 0; bit < kLifecycleDeviceIdNumWords; ++bit) {
    auto cert = MakeValidCert();
    cert.constraints.usage_constraint = 1u << bit;
    for (size_t j = 0; j < kLifecycleDeviceIdNumWords; ++j) {
      cert.constraints.device_id.device_id[j] = 0xdeadbeefu;
    }
    cert.constraints.device_id.device_id[bit] = kHwDevId.device_id[bit];

    EXPECT_CALL(lc_, DeviceId(_)).WillOnce(SetArgPointee<0>(kHwDevId));
    EXPECT_EQ(delegation_check_constraints(&manifest, 0, &cert, kBootSlotA, 0),
              kErrorOk);

    cert.constraints.device_id.device_id[bit] ^= 1u;
    EXPECT_CALL(lc_, DeviceId(_)).WillOnce(SetArgPointee<0>(kHwDevId));
    EXPECT_EQ(delegation_check_constraints(&manifest, 0, &cert, kBootSlotA, 0),
              kErrorDelegationBadDeviceId);
  }

  // SKU masks 0x03 and 0x40 (device_id[6]).
  {
    auto cert = MakeValidCert();
    cert.constraints.usage_constraint = 0x43u;
    cert.constraints.device_id = kHwDevId;
    cert.constraints.device_id.device_id[3] = 0xffffffffu;  // unselected
    EXPECT_CALL(lc_, DeviceId(_)).WillOnce(SetArgPointee<0>(kHwDevId));
    EXPECT_EQ(delegation_check_constraints(&manifest, 0, &cert, kBootSlotA, 0),
              kErrorOk);
  }

  // Bit 8: manuf_state_creator.
  {
    auto cert = MakeValidCert();
    cert.constraints.usage_constraint =
        1u << kManifestSelectorBitManufStateCreator;
    cert.constraints.manuf_state_creator = 0x50455253u;
    EXPECT_CALL(otp_, read32(OTP_CTRL_PARAM_CREATOR_SW_CFG_MANUF_STATE_OFFSET))
        .WillOnce(Return(0x50455253u));
    EXPECT_EQ(delegation_check_constraints(&manifest, 0, &cert, kBootSlotA, 0),
              kErrorOk);

    EXPECT_CALL(otp_, read32(OTP_CTRL_PARAM_CREATOR_SW_CFG_MANUF_STATE_OFFSET))
        .WillOnce(Return(0x494e4954u));
    EXPECT_EQ(delegation_check_constraints(&manifest, 0, &cert, kBootSlotA, 0),
              kErrorDelegationBadCreatorManufState);
  }

  // Bit 9: manuf_state_owner.
  {
    auto cert = MakeValidCert();
    cert.constraints.usage_constraint = 1u
                                        << kManifestSelectorBitManufStateOwner;
    cert.constraints.manuf_state_owner = 0x4f574e52u;
    EXPECT_CALL(otp_, read32(OTP_CTRL_PARAM_OWNER_SW_CFG_MANUF_STATE_OFFSET))
        .WillOnce(Return(0x4f574e52u));
    EXPECT_EQ(delegation_check_constraints(&manifest, 0, &cert, kBootSlotA, 0),
              kErrorOk);

    EXPECT_CALL(otp_, read32(OTP_CTRL_PARAM_OWNER_SW_CFG_MANUF_STATE_OFFSET))
        .WillOnce(Return(0x00000000u));
    EXPECT_EQ(delegation_check_constraints(&manifest, 0, &cert, kBootSlotA, 0),
              kErrorDelegationBadOwnerManufState);
  }

  // Bit 10: life_cycle_state multi-bit mask 0x03 (Test | Dev).
  {
    auto cert = MakeValidCert();
    cert.constraints.usage_constraint = 1u
                                        << kManifestSelectorBitLifeCycleState;
    cert.constraints.life_cycle_state = 0x03u;
    EXPECT_CALL(lc_, State()).WillOnce(Return(kLcStateDev));
    EXPECT_EQ(delegation_check_constraints(&manifest, 0, &cert, kBootSlotA, 0),
              kErrorOk);

    EXPECT_CALL(lc_, State()).WillOnce(Return(kLcStateProd));
    EXPECT_EQ(delegation_check_constraints(&manifest, 0, &cert, kBootSlotA, 0),
              kErrorDelegationBadLifecycle);
  }

  // Non-zero expiration_epoch is ignored in early boot constraint check.
  {
    auto cert = MakeValidCert();
    cert.constraints.expiration_epoch.timestamp_low = 0x12345678u;
    cert.constraints.expiration_epoch.timestamp_high = 0x00000001u;
    EXPECT_EQ(delegation_check_constraints(&manifest, 0, &cert, kBootSlotA, 0),
              kErrorOk);
  }
}

// ============================================================================
// C2-Q1: required_selector_bits & root_usage_constraint
// ============================================================================
TEST_F(DelegationTest, RequiredSelectorBitsAndRootUsageConstraint) {
  const lifecycle_device_id_t kHwDevId = {
      .device_id = {1, 2, 3, 4, 5, 6, 7, 8},
  };
  auto cert = MakeValidCert();
  auto manifest = MakeValidManifest();

  // Zero-ceremony node-locking: cert.usage & 0xFF == 0, req == 0xFF,
  // manifest.selector_bits == 0xFF -> OK.
  cert.constraints.usage_constraint = kDelegationUsageConstraintCapMask;
  cert.constraints.required_selector_bits = 0xFFu;
  manifest.usage_constraints.selector_bits = 0xFFu;
  EXPECT_EQ(delegation_check_constraints(&manifest, 0, &cert, kBootSlotA, 0),
            kErrorOk);

  // Missing one bit in manifest.selector_bits -> BadConstraint.
  manifest.usage_constraints.selector_bits = 0x7Fu;
  EXPECT_EQ(delegation_check_constraints(&manifest, 0, &cert, kBootSlotA, 0),
            kErrorDelegationBadConstraint);

  // Split fulfillment: cert binds 0x0F, manifest binds 0xF0, req == 0xFF -> OK.
  cert.constraints.usage_constraint = kDelegationUsageConstraintCapMask | 0x0Fu;
  cert.constraints.device_id = kHwDevId;
  manifest.usage_constraints.selector_bits = 0xF0u;
  EXPECT_CALL(lc_, DeviceId(_)).WillOnce(SetArgPointee<0>(kHwDevId));
  EXPECT_EQ(delegation_check_constraints(&manifest, 0, &cert, kBootSlotA, 0),
            kErrorOk);

  // root_usage_constraint = 0x100 (Bit 8): unfulfilled -> BadConstraint;
  // fulfilled by manifest or cert -> OK.
  cert = MakeValidCert();
  manifest = MakeValidManifest();
  EXPECT_EQ(
      delegation_check_constraints(&manifest, 0, &cert, kBootSlotA, 0x100u),
      kErrorDelegationBadConstraint);

  manifest.usage_constraints.selector_bits = 0x100u;
  EXPECT_EQ(
      delegation_check_constraints(&manifest, 0, &cert, kBootSlotA, 0x100u),
      kErrorOk);

  manifest.usage_constraints.selector_bits = 0;
  cert.constraints.usage_constraint |= 0x100u;
  cert.constraints.manuf_state_creator = 0x50455253u;
  EXPECT_CALL(otp_, read32(OTP_CTRL_PARAM_CREATOR_SW_CFG_MANUF_STATE_OFFSET))
      .WillOnce(Return(0x50455253u));
  EXPECT_EQ(
      delegation_check_constraints(&manifest, 0, &cert, kBootSlotA, 0x100u),
      kErrorOk);
}

// ============================================================================
// C2-P1: Containment -- Alg, Stage, SVN, Slots, Expiration Epoch
// ============================================================================
TEST_F(DelegationTest, ContainmentAlgStageSvnSlotsEpoch) {
  auto parent = MakeValidCert(kCertTypeIntermediate, CHIP_BL0_IDENTIFIER,
                              kOwnershipKeyAlgHybridSpxPure);
  auto child = MakeValidCert(kCertTypeLeaf, CHIP_BL0_IDENTIFIER,
                             kOwnershipKeyAlgHybridSpxPure);

  // Equal policy OK.
  EXPECT_EQ(delegation_check_containment(&parent, &child, nullptr), kErrorOk);

  // Narrower policy OK.
  child.constraints.min_security_version = 2;
  child.constraints.max_security_version = 8;
  child.constraints.allowed_slots = 0x1u;
  EXPECT_EQ(delegation_check_containment(&parent, &child, nullptr), kErrorOk);

  // Algorithm downgrade rejected (HybridSpxPure -> EcdsaP256, Pure -> Prehash).
  child = parent;
  child.cert_type = kCertTypeLeaf;
  child.delegate_key_alg = kOwnershipKeyAlgEcdsaP256;
  EXPECT_EQ(delegation_check_containment(&parent, &child, nullptr),
            kErrorDelegationBadPolicySubsetting);
  child.delegate_key_alg = kOwnershipKeyAlgHybridSpxPrehash;
  EXPECT_EQ(delegation_check_containment(&parent, &child, nullptr),
            kErrorDelegationBadPolicySubsetting);
  child.delegate_key_alg = parent.delegate_key_alg;

  // Stage mismatch rejected.
  child.constraints.target_identifier = CHIP_ROM_EXT_IDENTIFIER;
  EXPECT_EQ(delegation_check_containment(&parent, &child, nullptr),
            kErrorDelegationBadPolicySubsetting);
  child.constraints.target_identifier = CHIP_BL0_IDENTIFIER;

  // SVN widening rejected.
  child.constraints.min_security_version = 0;
  EXPECT_EQ(delegation_check_containment(&parent, &child, nullptr),
            kErrorDelegationBadPolicySubsetting);
  child.constraints.min_security_version = 1;
  child.constraints.max_security_version = 11;
  EXPECT_EQ(delegation_check_containment(&parent, &child, nullptr),
            kErrorDelegationBadPolicySubsetting);
  child.constraints.max_security_version = 10;

  // Normalized allowed_slots matrix (RFC Section 4.3.4).
  parent.constraints.allowed_slots = 0x3u;
  child.constraints.allowed_slots = 0x0u;
  EXPECT_EQ(delegation_check_containment(&parent, &child, nullptr), kErrorOk);

  parent.constraints.allowed_slots = 0x0u;
  child.constraints.allowed_slots = 0x1u;
  EXPECT_EQ(delegation_check_containment(&parent, &child, nullptr), kErrorOk);

  parent.constraints.allowed_slots = 0x1u;
  for (uint32_t bad_slots : {0x0u, 0x2u, 0x3u}) {
    child.constraints.allowed_slots = bad_slots;
    EXPECT_EQ(delegation_check_containment(&parent, &child, nullptr),
              kErrorDelegationBadPolicySubsetting);
  }
  parent.constraints.allowed_slots = 0x3u;
  child.constraints.allowed_slots = 0x3u;

  // Expiration epoch narrowing.
  parent.constraints.expiration_epoch = {100u, 1u};
  child.constraints.expiration_epoch = {0u, 0u};  // cannot remove expiration
  EXPECT_EQ(delegation_check_containment(&parent, &child, nullptr),
            kErrorDelegationBadPolicySubsetting);
  child.constraints.expiration_epoch = {101u, 1u};  // exceeds parent low
  EXPECT_EQ(delegation_check_containment(&parent, &child, nullptr),
            kErrorDelegationBadPolicySubsetting);
  child.constraints.expiration_epoch = {50u, 2u};  // exceeds parent high
  EXPECT_EQ(delegation_check_containment(&parent, &child, nullptr),
            kErrorDelegationBadPolicySubsetting);
  child.constraints.expiration_epoch = {100u, 1u};  // equal OK
  EXPECT_EQ(delegation_check_containment(&parent, &child, nullptr), kErrorOk);
  child.constraints.expiration_epoch = {200u, 0u};  // smaller high OK
  EXPECT_EQ(delegation_check_containment(&parent, &child, nullptr), kErrorOk);
}

// ============================================================================
// C2-P2: Containment -- Selectors & Hardware Values
// ============================================================================
TEST_F(DelegationTest, ContainmentSelectorsAndValues) {
  auto parent = MakeValidCert(kCertTypeIntermediate);
  parent.constraints.usage_constraint =
      kDelegationUsageConstraintCapMask | 0x7FFu;
  parent.constraints.required_selector_bits = 0x00FFu;
  for (size_t i = 0; i < kLifecycleDeviceIdNumWords; ++i) {
    parent.constraints.device_id.device_id[i] = 0x100u + i;
  }
  parent.constraints.manuf_state_creator = 0x50455253u;
  parent.constraints.manuf_state_owner = 0x4f574e52u;
  parent.constraints.life_cycle_state = 0x03u;  // Test | Dev

  auto child = parent;
  child.cert_type = kCertTypeLeaf;
  EXPECT_EQ(delegation_check_containment(&parent, &child, nullptr), kErrorOk);

  // Dropping any parent-fixed hardware selector bit (0..10) rejected.
  for (uint32_t bit = 0; bit <= 10; ++bit) {
    auto bad = child;
    bad.constraints.usage_constraint &= ~(1u << bit);
    EXPECT_EQ(delegation_check_containment(&parent, &bad, nullptr),
              kErrorDelegationBadPolicySubsetting);
  }

  // Dropping any parent required_selector_bits (0..11, incl Bit 11) rejected;
  // adding new bits OK.
  parent.constraints.required_selector_bits = 0x8FFu;
  child.constraints.required_selector_bits = 0x8FFu;
  EXPECT_EQ(delegation_check_containment(&parent, &child, nullptr), kErrorOk);
  child.constraints.required_selector_bits = 0xFFFu;  // adding bits 8..10 OK
  EXPECT_EQ(delegation_check_containment(&parent, &child, nullptr), kErrorOk);
  for (uint32_t bit : {0u, 7u, 11u}) {
    auto bad = child;
    bad.constraints.required_selector_bits &= ~(1u << bit);
    EXPECT_EQ(delegation_check_containment(&parent, &bad, nullptr),
              kErrorDelegationBadPolicySubsetting);
  }
  child.constraints.required_selector_bits = 0x8FFu;

  // Modifying any parent-fixed device_id word, creator/owner manuf_state.
  for (size_t i = 0; i < kLifecycleDeviceIdNumWords; ++i) {
    auto bad = child;
    bad.constraints.device_id.device_id[i] ^= 1u;
    EXPECT_EQ(delegation_check_containment(&parent, &bad, nullptr),
              kErrorDelegationBadPolicySubsetting);
  }
  {
    auto bad = child;
    bad.constraints.manuf_state_creator ^= 1u;
    EXPECT_EQ(delegation_check_containment(&parent, &bad, nullptr),
              kErrorDelegationBadPolicySubsetting);
  }
  {
    auto bad = child;
    bad.constraints.manuf_state_owner ^= 1u;
    EXPECT_EQ(delegation_check_containment(&parent, &bad, nullptr),
              kErrorDelegationBadPolicySubsetting);
  }

  // life_cycle_state narrowing (0x03 -> 0x02) OK; widening (0x02 -> 0x06) or
  // empty (0x00) rejected.
  child.constraints.life_cycle_state = 0x02u;
  EXPECT_EQ(delegation_check_containment(&parent, &child, nullptr), kErrorOk);
  child.constraints.life_cycle_state = 0x06u;
  EXPECT_EQ(delegation_check_containment(&parent, &child, nullptr),
            kErrorDelegationBadPolicySubsetting);
  child.constraints.life_cycle_state = 0x00u;
  EXPECT_EQ(delegation_check_containment(&parent, &child, nullptr),
            kErrorDelegationBadPolicySubsetting);
}

// ============================================================================
// C2-P3: Containment -- Positive Capability Bits 11..14
// ============================================================================
TEST_F(DelegationTest, ContainmentPositiveCapabilitiesBits11To14) {
  for (uint32_t bit : {kDelegationUsageBitAllowOwnershipTransfer,
                       kDelegationUsageBitAllowDebug,
                       kDelegationUsageBitAllowProductionAttestation,
                       kDelegationUsageBitAllowSecverRatchet}) {
    auto parent = MakeValidCert(kCertTypeIntermediate);
    auto child = MakeValidCert(kCertTypeLeaf);

    // (1 -> 1) OK
    parent.constraints.usage_constraint = 1u << bit;
    child.constraints.usage_constraint = 1u << bit;
    EXPECT_EQ(delegation_check_containment(&parent, &child, nullptr), kErrorOk);

    // (1 -> 0) OK
    child.constraints.usage_constraint = 0;
    EXPECT_EQ(delegation_check_containment(&parent, &child, nullptr), kErrorOk);

    // (0 -> 0) OK
    parent.constraints.usage_constraint = 0;
    child.constraints.usage_constraint = 0;
    EXPECT_EQ(delegation_check_containment(&parent, &child, nullptr), kErrorOk);

    // (0 -> 1) REJECTED!
    parent.constraints.usage_constraint = 0;
    child.constraints.usage_constraint = 1u << bit;
    EXPECT_EQ(delegation_check_containment(&parent, &child, nullptr),
              kErrorDelegationBadPolicySubsetting)
        << "Capability bit " << bit << " escalation must fail";
  }
}

// ============================================================================
// C2-P4 & C2-M1: 3x3 Domain Rank Matrix, Wildcards & lock_key_diversifier
// ============================================================================
TEST_F(DelegationTest, ContainmentDomainRankWildcardAndDiversifierLock) {
  // Verify explicit privilege ranks (Test=1 < Dev=2 < Prod=3, NOT raw ASCII!).
  EXPECT_EQ(delegation_domain_privilege_level(kOwnerAppDomainTest), 1u);
  EXPECT_EQ(delegation_domain_privilege_level(kOwnerAppDomainDev), 2u);
  EXPECT_EQ(delegation_domain_privilege_level(kOwnerAppDomainProd), 3u);
  EXPECT_EQ(delegation_domain_privilege_level(0u), 0u);
  EXPECT_EQ(delegation_domain_privilege_level(0x12345678u), 0u);

  // Exhaustive 3x3 domain rank matrix.
  const std::array<uint32_t, 3> kDomains = {
      kOwnerAppDomainTest, kOwnerAppDomainDev, kOwnerAppDomainProd};
  for (size_t p = 0; p < kDomains.size(); ++p) {
    for (size_t c = 0; c < kDomains.size(); ++c) {
      auto parent = MakeValidCert(kCertTypeIntermediate, CHIP_BL0_IDENTIFIER,
                                  kOwnershipKeyAlgEcdsaP256, kDomains[p]);
      auto child = MakeValidCert(kCertTypeLeaf, CHIP_BL0_IDENTIFIER,
                                 kOwnershipKeyAlgEcdsaP256, kDomains[c]);
      rom_error_t expected =
          (c <= p) ? kErrorOk : kErrorDelegationBadPolicySubsetting;
      EXPECT_EQ(delegation_check_containment(&parent, &child, nullptr),
                expected)
          << "p=" << p << " c=" << c;
      EXPECT_EQ(delegation_check_domain_containment(kDomains[p], kDomains[c]),
                expected);
    }
  }

  // Unknown domain rejected.
  {
    auto parent = MakeValidCert(kCertTypeIntermediate);
    auto child = MakeValidCert(kCertTypeLeaf);
    child.constraints.key_domain = 0xdeadbeefu;
    EXPECT_EQ(delegation_check_containment(&parent, &child, nullptr),
              kErrorDelegationBadPolicySubsetting);
  }

  // root_domain -> cert1.key_domain checked in ROM_EXT mode.
  const uint32_t kRootDevDiv[8] = {
      kOwnerAppDomainDev, 0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77};
  {
    auto parent = MakeValidCert(kCertTypeIntermediate, CHIP_BL0_IDENTIFIER,
                                kOwnershipKeyAlgEcdsaP256, kOwnerAppDomainProd);
    auto child = MakeValidCert(kCertTypeLeaf, CHIP_BL0_IDENTIFIER,
                               kOwnershipKeyAlgEcdsaP256, kOwnerAppDomainDev);
    EXPECT_EQ(delegation_check_containment(&parent, &child, kRootDevDiv),
              kErrorDelegationBadPolicySubsetting);
  }

  // Wildcard key_domain == 0 rejected in Mask ROM (kHardenedBoolFalse /
  // non-kHardenedBoolTrue fault value / root_raw_diversifier == nullptr).
  {
    auto wc = MakeValidCert(kCertTypeLeaf, CHIP_ROM_EXT_IDENTIFIER,
                            kOwnershipKeyAlgEcdsaP256, 0u);
    EXPECT_EQ(delegation_validate_cert_structure(
                  &wc, kCertTypeLeaf, CHIP_ROM_EXT_IDENTIFIER,
                  /*allow_wildcard_domain=*/kHardenedBoolFalse),
              kErrorDelegationBadConstraint);
    EXPECT_EQ(delegation_validate_cert_structure(
                  &wc, kCertTypeLeaf, CHIP_ROM_EXT_IDENTIFIER,
                  static_cast<hardened_bool_t>(1u)),
              kErrorDelegationBadConstraint);
    auto parent = MakeValidCert(kCertTypeIntermediate, CHIP_ROM_EXT_IDENTIFIER);
    EXPECT_EQ(delegation_check_containment(&parent, &wc, nullptr),
              kErrorDelegationBadConstraint);
  }

  // Wildcard key_domain == 0 in ROM_EXT requires key_diversifier == {0}.
  const uint32_t kRootProdDiv[8] = {
      kOwnerAppDomainProd, 0xaa, 0xbb, 0xcc, 0xdd, 0xee, 0xff, 0x01};
  {
    auto wc = MakeValidCert(kCertTypeLeaf, CHIP_BL0_IDENTIFIER,
                            kOwnershipKeyAlgEcdsaP256, 0u);
    EXPECT_EQ(delegation_validate_cert_structure(
                  &wc, kCertTypeLeaf, CHIP_BL0_IDENTIFIER,
                  /*allow_wildcard_domain=*/kHardenedBoolTrue),
              kErrorOk);
    wc.constraints.key_diversifier[3] = 1u;
    EXPECT_EQ(delegation_validate_cert_structure(
                  &wc, kCertTypeLeaf, CHIP_BL0_IDENTIFIER,
                  /*allow_wildcard_domain=*/kHardenedBoolTrue),
              kErrorDelegationBadConstraint);
    auto parent = MakeValidCert(kCertTypeIntermediate);
    EXPECT_EQ(delegation_check_containment(&parent, &wc, kRootProdDiv),
              kErrorDelegationBadConstraint);
  }

  // Top-down diversifier resolution: cert2 wildcard inherits cert1 (NEVER
  // skips back to root_key!).
  {
    auto cert1 = MakeValidCert(kCertTypeIntermediate, CHIP_BL0_IDENTIFIER,
                               kOwnershipKeyAlgEcdsaP256, kOwnerAppDomainDev);
    for (size_t i = 0; i < 7; ++i) {
      cert1.constraints.key_diversifier[i] = 0x1000u + i;
    }
    auto cert2 = MakeValidCert(kCertTypeLeaf, CHIP_BL0_IDENTIFIER,
                               kOwnershipKeyAlgEcdsaP256, 0u);

    uint32_t resolved[8] = {};
    delegation_resolve_diversifier(kRootProdDiv, &cert1, &cert2, resolved);
    EXPECT_THAT(resolved, ElementsAreArray(cert1.constraints.raw_diversifier));

    // Both cert1 & cert2 wildcard -> inherits root.
    auto cert1_wc = MakeValidCert(kCertTypeIntermediate, CHIP_BL0_IDENTIFIER,
                                  kOwnershipKeyAlgEcdsaP256, 0u);
    delegation_resolve_diversifier(kRootProdDiv, &cert1_wc, &cert2, resolved);
    EXPECT_THAT(resolved, ElementsAreArray(kRootProdDiv));
  }

  // lock_key_diversifier (Bit 11 of required_selector_bits).
  {
    auto parent = MakeValidCert(kCertTypeIntermediate);
    parent.constraints.required_selector_bits =
        1u << kDelegationReqSelBitLockKeyDiversifier;
    for (size_t i = 0; i < 7; ++i) {
      parent.constraints.key_diversifier[i] = 0x2000u + i;
    }

    // Matching D1 -> OK (even with narrower key_domain Dev).
    auto child = MakeValidCert(kCertTypeLeaf, CHIP_BL0_IDENTIFIER,
                               kOwnershipKeyAlgEcdsaP256, kOwnerAppDomainDev);
    child.constraints.required_selector_bits =
        1u << kDelegationReqSelBitLockKeyDiversifier;
    memcpy(child.constraints.key_diversifier,
           parent.constraints.key_diversifier,
           sizeof(child.constraints.key_diversifier));
    EXPECT_EQ(delegation_check_containment(&parent, &child, kRootProdDiv),
              kErrorOk);

    // Inheriting via domain==0 under locked parent -> OK.
    auto child_wc = MakeValidCert(kCertTypeLeaf, CHIP_BL0_IDENTIFIER,
                                  kOwnershipKeyAlgEcdsaP256, 0u);
    child_wc.constraints.required_selector_bits =
        1u << kDelegationReqSelBitLockKeyDiversifier;
    EXPECT_EQ(delegation_check_containment(&parent, &child_wc, kRootProdDiv),
              kErrorOk);

    // Altering D1 -> D2 under locked parent -> REJECTED.
    child.constraints.key_diversifier[6] ^= 1u;
    EXPECT_EQ(delegation_check_containment(&parent, &child, kRootProdDiv),
              kErrorDelegationBadPolicySubsetting);

    // When lock_key_diversifier is unset, changing D1 -> D2 is OK.
    parent.constraints.required_selector_bits = 0;
    child.constraints.required_selector_bits = 0;
    EXPECT_EQ(delegation_check_containment(&parent, &child, kRootProdDiv),
              kErrorOk);
  }
}

// ============================================================================
// C2-K1: Canonical Detached Preimage ("OT-DLGC-v1\0\0") SHA-256 KAT Vectors
// Cross-checked bit-for-bit against Python hashlib.sha256 & CL 3 Rust tooling.
// ============================================================================
TEST(DelegationKatTest, CanonicalPreimageKnownAnswerVectors) {
  testing::NiceMock<rom_test::internal::MockHmac> hmac;
  SoftwareSha256 sha;
  ON_CALL(hmac, sha256_configure(_))
      .WillByDefault(Invoke(&sha, &SoftwareSha256::Configure));
  ON_CALL(hmac, sha256_start()).WillByDefault(Return());
  ON_CALL(hmac, sha256_update(_, _))
      .WillByDefault(Invoke(&sha, &SoftwareSha256::Update));
  ON_CALL(hmac, sha256_process()).WillByDefault(Return());
  ON_CALL(hmac, sha256_final(_))
      .WillByDefault(Invoke(&sha, &SoftwareSha256::Final));

  manifest_ext_delegation_cert_t cert0{};
  cert0.cert_type = kCertTypeIntermediate;
  cert0.version = kDelegationCertVersion1;
  cert0.issuer_key_id = 0x11223344u;
  cert0.delegate_key_alg = kOwnershipKeyAlgHybridSpxPure;
  for (size_t i = 0; i < 8; ++i) {
    cert0.delegate_public_key.x[i] = 0x10000000u + i;
    cert0.delegate_public_key.y[i] = 0x20000000u + i;
    cert0.constraints.device_id.device_id[i] = 0xa0000000u + i;
    cert0.issuer_signature.r[i] = 0x40000000u + i;
    cert0.issuer_signature.s[i] = 0x50000000u + i;
  }
  cert0.constraints.target_identifier = CHIP_BL0_IDENTIFIER;
  cert0.constraints.min_security_version = 1;
  cert0.constraints.max_security_version = 10;
  cert0.constraints.allowed_slots = 0x3u;
  cert0.constraints.expiration_epoch = {0x55667788u, 0x00000001u};
  cert0.constraints.usage_constraint = 0x7800u;
  cert0.constraints.required_selector_bits = 0x00ffu;
  cert0.constraints.manuf_state_creator = 0x50455253u;
  cert0.constraints.manuf_state_owner = 0x4f574e52u;
  cert0.constraints.life_cycle_state = 0x04u;
  cert0.constraints.key_domain = kOwnerAppDomainProd;
  for (size_t i = 0; i < 7; ++i) {
    cert0.constraints.key_diversifier[i] = 0x30000000u + i;
  }

  manifest_ext_delegation_cert_t cert1{};
  cert1.cert_type = kCertTypeLeaf;
  cert1.version = kDelegationCertVersion1;
  cert1.issuer_key_id = 0x10000000u;
  cert1.delegate_key_alg = kOwnershipKeyAlgHybridSpxPure;
  for (size_t i = 0; i < 8; ++i) {
    cert1.delegate_public_key.x[i] = 0x60000000u + i;
    cert1.delegate_public_key.y[i] = 0x70000000u + i;
    cert1.constraints.device_id.device_id[i] = 0xa0000000u + i;
    cert1.issuer_signature.r[i] = 0x90000000u + i;
    cert1.issuer_signature.s[i] = 0xb0000000u + i;
  }
  cert1.constraints.target_identifier = CHIP_BL0_IDENTIFIER;
  cert1.constraints.min_security_version = 2;
  cert1.constraints.max_security_version = 5;
  cert1.constraints.allowed_slots = 0x1u;
  cert1.constraints.expiration_epoch = {0x55667788u, 0x00000001u};
  cert1.constraints.usage_constraint = 0x7800u;
  cert1.constraints.required_selector_bits = 0x00ffu;
  cert1.constraints.manuf_state_creator = 0x50455253u;
  cert1.constraints.manuf_state_owner = 0x4f574e52u;
  cert1.constraints.life_cycle_state = 0x04u;
  cert1.constraints.key_domain = kOwnerAppDomainDev;
  for (size_t i = 0; i < 7; ++i) {
    cert1.constraints.key_diversifier[i] = 0x80000000u + i;
  }

  sigverify_spx_key_t spx_pk{};
  for (size_t i = 0; i < 8; ++i) {
    spx_pk.data[i] = 0xc0000000u + i;
  }

  // (1) Tier-1 ECDSA (200 B):
  // BE hex: e94959660d4d119b1df7079e00fb2e314a243c3184dca9fbe1511e7a33479c30
  constexpr std::array<uint32_t, 8> kTier1EcdsaBe = {
      0x665949e9u, 0x9b114d0du, 0x9e07f71du, 0x312efb00u,
      0x313c244au, 0xfba9dc84u, 0x7a1e51e1u, 0x309c4733u};
  constexpr std::array<uint32_t, 8> kTier1EcdsaLe = {
      0x33479c30u, 0xe1511e7au, 0x84dca9fbu, 0x4a243c31u,
      0x00fb2e31u, 0x1df7079eu, 0x0d4d119bu, 0xe9495966u};

  hmac_digest_t d{};
  delegation_cert_digest_compute(&cert0, nullptr, nullptr, 0,
                                 /*big_endian_digest=*/true, &d);
  EXPECT_THAT(d.digest, ElementsAreArray(kTier1EcdsaBe));
  delegation_cert_digest_compute(&cert0, nullptr, nullptr, 0,
                                 /*big_endian_digest=*/false, &d);
  EXPECT_THAT(d.digest, ElementsAreArray(kTier1EcdsaLe));

  // (2) Tier-2 ECDSA (232 B):
  // BE hex: 1fcbfe0a0e914d011e073c0d7c7c1d0b8749bb9c0da6c94ad9c0e50f3064a88c
  constexpr std::array<uint32_t, 8> kTier2EcdsaBe = {
      0x0afecb1fu, 0x014d910eu, 0x0d3c071eu, 0x0b1d7c7cu,
      0x9cbb4987u, 0x4ac9a60du, 0x0fe5c0d9u, 0x8ca86430u};
  constexpr std::array<uint32_t, 8> kTier2EcdsaLe = {
      0x3064a88cu, 0xd9c0e50fu, 0x0da6c94au, 0x8749bb9cu,
      0x7c7c1d0bu, 0x1e073c0du, 0x0e914d01u, 0x1fcbfe0au};

  delegation_cert_digest_compute(&cert1, &cert0, nullptr, 0,
                                 /*big_endian_digest=*/true, &d);
  EXPECT_THAT(d.digest, ElementsAreArray(kTier2EcdsaBe));
  delegation_cert_digest_compute(&cert1, &cert0, nullptr, 0,
                                 /*big_endian_digest=*/false, &d);
  EXPECT_THAT(d.digest, ElementsAreArray(kTier2EcdsaLe));

  // (3) Tier-1 Hybrid SPX (232 B):
  // BE hex: ff8a43b125ffb8836fe1a202e30266cf27d8350f7834aa6f1de7541e21cb1967
  constexpr std::array<uint32_t, 8> kTier1HybSpxBe = {
      0xb1438affu, 0x83b8ff25u, 0x02a2e16fu, 0xcf6602e3u,
      0x0f35d827u, 0x6faa3478u, 0x1e54e71du, 0x6719cb21u};
  constexpr std::array<uint32_t, 8> kTier1HybSpxLe = {
      0x21cb1967u, 0x1de7541eu, 0x7834aa6fu, 0x27d8350fu,
      0xe30266cfu, 0x6fe1a202u, 0x25ffb883u, 0xff8a43b1u};

  delegation_cert_digest_compute(&cert0, nullptr, &spx_pk, sizeof(spx_pk),
                                 /*big_endian_digest=*/true, &d);
  EXPECT_THAT(d.digest, ElementsAreArray(kTier1HybSpxBe));
  delegation_cert_digest_compute(&cert0, nullptr, &spx_pk, sizeof(spx_pk),
                                 /*big_endian_digest=*/false, &d);
  EXPECT_THAT(d.digest, ElementsAreArray(kTier1HybSpxLe));

  // (4) Tier-2 Hybrid SPX (264 B):
  // BE hex: 447424c5b51e8c40408fbfb61e3c7318824a1a62bea98296950165066abebfb9
  constexpr std::array<uint32_t, 8> kTier2HybSpxBe = {
      0xc5247444u, 0x408c1eb5u, 0xb6bf8f40u, 0x18733c1eu,
      0x621a4a82u, 0x9682a9beu, 0x06650195u, 0xb9bfbe6au};
  constexpr std::array<uint32_t, 8> kTier2HybSpxLe = {
      0x6abebfb9u, 0x95016506u, 0xbea98296u, 0x824a1a62u,
      0x1e3c7318u, 0x408fbfb6u, 0xb51e8c40u, 0x447424c5u};

  delegation_cert_digest_compute(&cert1, &cert0, &spx_pk, sizeof(spx_pk),
                                 /*big_endian_digest=*/true, &d);
  EXPECT_THAT(d.digest, ElementsAreArray(kTier2HybSpxBe));
  delegation_cert_digest_compute(&cert1, &cert0, &spx_pk, sizeof(spx_pk),
                                 /*big_endian_digest=*/false, &d);
  EXPECT_THAT(d.digest, ElementsAreArray(kTier2HybSpxLe));

  // Verify delegation_build_spx_preimage produces identical SHA-256 for Tier-1
  // and Tier-2 Hybrid SPX.
  uint8_t buf[kDelegationSpxPreimageMaxBytes];
  size_t len1 = delegation_build_spx_preimage(&cert0, nullptr, &spx_pk, buf);
  EXPECT_EQ(len1, 232u);
  sha.Configure(true);
  sha.Update(buf, len1);
  sha.Final(&d);
  EXPECT_THAT(d.digest, ElementsAreArray(kTier1HybSpxBe));

  size_t len2 = delegation_build_spx_preimage(&cert1, &cert0, &spx_pk, buf);
  EXPECT_EQ(len2, 264u);
  sha.Configure(true);
  sha.Update(buf, len2);
  sha.Final(&d);
  EXPECT_THAT(d.digest, ElementsAreArray(kTier2HybSpxBe));

  // 1-bit flip in cert0.issuer_signature MUST change Tier-2 digest.
  auto cert0_flipped = cert0;
  cert0_flipped.issuer_signature.s[7] ^= 1u;
  hmac_digest_t d_flipped{};
  delegation_cert_digest_compute(&cert1, &cert0_flipped, nullptr, 0, true,
                                 &d_flipped);
  EXPECT_NE(memcmp(d_flipped.digest, kTier2EcdsaBe.data(), 32), 0);

  // 1-bit flip in delegate_spx_key MUST change digest (PQ key-substitution
  // immunity).
  auto spx_flipped = spx_pk;
  spx_flipped.data[0] ^= 1u;
  delegation_cert_digest_compute(&cert1, &cert0, &spx_flipped,
                                 sizeof(spx_flipped), true, &d_flipped);
  EXPECT_NE(memcmp(d_flipped.digest, kTier2HybSpxBe.data(), 32), 0);
}

// ============================================================================
// C2-F1 & C2-B1: Hardened Branchless Odd-Multiplier Execution Token Fold
// ============================================================================
TEST_F(DelegationTest, OddMultiplierExecTokenFold) {
  const uint32_t kGoodEc[3] = {kDelegationEcdsaSuccess, kDelegationEcdsaSuccess,
                               kDelegationEcdsaSuccess};
  const uint32_t kGoodPq[3] = {kDelegationSpxSuccess, kDelegationSpxSuccess,
                               kDelegationSpxSuccess};

  // Positive: depths 0, 1, 2 (count 1, 2, 3) across ECDSA, ROM ECDSA, Hybrid.
  for (size_t count = 1; count <= 3; ++count) {
    EXPECT_EQ(delegation_fold_ecdsa_shares(kGoodEc, count),
              kSigverifyFlashExec);
    EXPECT_EQ(
        delegation_fold_rom_ecdsa_shares(kGoodEc, count, kDelegationSpxSuccess),
        kSigverifyFlashExec);
    EXPECT_EQ(delegation_fold_hybrid_shares(kGoodEc, kGoodPq, count),
              kSigverifyFlashExec);
  }

  // Negative (a): Double identical fault cancellation (ec[0]=F, ec[1]=F or
  // pq[0]=F, pq[1]=F) MUST NOT equal kSigverifyFlashExec!
  for (uint32_t fault : {0u, 0xFFFFFFFFu, kDelegationEcdsaSuccess ^ 1u,
                         static_cast<uint32_t>(kDelegationSpxSuccess)}) {
    const uint32_t bad2[2] = {fault, fault};
    const uint32_t bad3[3] = {fault, fault, kDelegationEcdsaSuccess};
    EXPECT_NE(delegation_fold_ecdsa_shares(bad2, 2), kSigverifyFlashExec);
    EXPECT_NE(delegation_fold_rom_ecdsa_shares(bad2, 2, kDelegationSpxSuccess),
              kSigverifyFlashExec);
    EXPECT_NE(delegation_fold_ecdsa_shares(bad3, 3), kSigverifyFlashExec);
    EXPECT_NE(delegation_fold_hybrid_shares(bad2, kGoodPq, 2),
              kSigverifyFlashExec);
  }
  for (uint32_t pq_fault : {0u, 0xFFFFFFFFu, kDelegationSpxSuccess ^ 1u,
                            static_cast<uint32_t>(kDelegationEcdsaSuccess)}) {
    const uint32_t bad_pq2[2] = {pq_fault, pq_fault};
    EXPECT_NE(delegation_fold_hybrid_shares(kGoodEc, bad_pq2, 2),
              kSigverifyFlashExec);
  }

  // Negative (b): Invalid count (0, 4) returns 0 != kSigverifyFlashExec.
  EXPECT_EQ(delegation_fold_ecdsa_shares(kGoodEc, 0), 0u);
  EXPECT_EQ(delegation_fold_ecdsa_shares(kGoodEc, 4), 0u);
  EXPECT_EQ(delegation_fold_rom_ecdsa_shares(kGoodEc, 0, kDelegationSpxSuccess),
            0u);
  EXPECT_EQ(delegation_fold_rom_ecdsa_shares(kGoodEc, 4, kDelegationSpxSuccess),
            0u);
  EXPECT_EQ(delegation_fold_hybrid_shares(kGoodEc, kGoodPq, 0), 0u);
  EXPECT_EQ(delegation_fold_hybrid_shares(kGoodEc, kGoodPq, 4), 0u);

  // Negative (c): Single-bit flip in any share or spx_disabled_share.
  for (size_t idx = 0; idx < 3; ++idx) {
    uint32_t bad_ec[3] = {kDelegationEcdsaSuccess, kDelegationEcdsaSuccess,
                          kDelegationEcdsaSuccess};
    bad_ec[idx] ^= 1u;
    EXPECT_NE(delegation_fold_ecdsa_shares(bad_ec, 3), kSigverifyFlashExec);
    EXPECT_NE(
        delegation_fold_rom_ecdsa_shares(bad_ec, 3, kDelegationSpxSuccess),
        kSigverifyFlashExec);
    EXPECT_NE(delegation_fold_hybrid_shares(bad_ec, kGoodPq, 3),
              kSigverifyFlashExec);

    uint32_t bad_pq[3] = {kDelegationSpxSuccess, kDelegationSpxSuccess,
                          kDelegationSpxSuccess};
    bad_pq[idx] ^= 1u;
    EXPECT_NE(delegation_fold_hybrid_shares(kGoodEc, bad_pq, 3),
              kSigverifyFlashExec);
  }
  EXPECT_NE(
      delegation_fold_rom_ecdsa_shares(kGoodEc, 2, kDelegationSpxSuccess ^ 1u),
      kSigverifyFlashExec);
  EXPECT_NE(delegation_fold_rom_ecdsa_shares(kGoodEc, 2, 0u),
            kSigverifyFlashExec);

  // Negative (d): Swapped EC / PQ shares must fail.
  EXPECT_NE(delegation_fold_hybrid_shares(kGoodPq, kGoodEc, 1),
            kSigverifyFlashExec);
  EXPECT_NE(delegation_fold_hybrid_shares(kGoodPq, kGoodEc, 2),
            kSigverifyFlashExec);
}

// ============================================================================
// Hard vs. Soft Error Classification (Base RFC Section 4.3.5)
// ============================================================================
TEST_F(DelegationTest, HardVsSoftErrorClassification) {
  // Soft errors allow fallback to alternate slot.
  EXPECT_EQ(delegation_is_hard_error(kErrorDelegationBadSlot),
            kHardenedBoolFalse);
  EXPECT_EQ(delegation_is_hard_error(kErrorDelegationBadVersion),
            kHardenedBoolFalse);
  EXPECT_EQ(delegation_is_hard_error(kErrorBootPolicyRollback),
            kHardenedBoolFalse);
  EXPECT_EQ(delegation_is_hard_error(kErrorBootPolicyBadIdentifier),
            kHardenedBoolFalse);

  // Hard errors halt immediately without slot fallback.
  for (rom_error_t hard_err : {
           kErrorDelegationBadDepth,
           kErrorDelegationBadCertType,
           kErrorDelegationBadPolicySubsetting,
           kErrorDelegationBadIdentifier,
           kErrorDelegationBadDeviceId,
           kErrorDelegationBadCreatorManufState,
           kErrorDelegationBadOwnerManufState,
           kErrorDelegationBadLifecycle,
           kErrorDelegationBadConstraint,
           kErrorDelegationBadAlgorithm,
           kErrorDelegationBadSignature,
           kErrorManifestBadExtension,
           kErrorSigverifyBadEcdsaSignature,
           kErrorSigverifyBadSpxSignature,
       }) {
    EXPECT_EQ(delegation_is_hard_error(hard_err), kHardenedBoolTrue);
  }
}

}  // namespace
}  // namespace delegation_unittest
