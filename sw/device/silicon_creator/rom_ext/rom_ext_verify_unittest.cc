// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/silicon_creator/rom_ext/rom_ext_verify.h"

#include <array>
#include <cstdint>
#include <cstring>
#include <vector>

#include "gmock/gmock.h"
#include "gtest/gtest.h"
#include "sw/device/silicon_creator/lib/base/boot_measurements.h"
#include "sw/device/silicon_creator/lib/base/chip.h"
#include "sw/device/silicon_creator/lib/delegation.h"
#include "sw/device/silicon_creator/lib/drivers/mock_hmac.h"
#include "sw/device/silicon_creator/lib/drivers/mock_lifecycle.h"
#include "sw/device/silicon_creator/lib/drivers/mock_otp.h"
#include "sw/device/silicon_creator/lib/drivers/mock_rnd.h"
#include "sw/device/silicon_creator/lib/mock_manifest.h"
#include "sw/device/silicon_creator/lib/nvm_ctrl.h"
#include "sw/device/silicon_creator/lib/ownership/datatypes.h"
#include "sw/device/silicon_creator/lib/ownership/isfb.h"
#include "sw/device/silicon_creator/lib/ownership/mock_owner_verify.h"
#include "sw/device/silicon_creator/lib/sigverify/flash_exec.h"
#include "sw/device/silicon_creator/testing/rom_test.h"

#include "hw/top/otp_ctrl_regs.h"  // Generated.

#if defined(USE_RRAM)
#include "sw/device/silicon_creator/lib/drivers/mock_rram_ctrl.h"
#else
#include "sw/device/silicon_creator/lib/drivers/mock_flash_ctrl.h"
#endif

static_assert(OT_ROM_EXT_DELEGATION_ENABLE == 1,
              "rom_ext_verify_unittest expects OT_ROM_EXT_DELEGATION_ENABLE=1");

namespace rom_ext_verify_unittest {
namespace {

using ::testing::_;
using ::testing::DoAll;
using ::testing::Invoke;
using ::testing::Return;
using ::testing::SetArgPointee;

// Minimal FIPS 180-4 SHA-256 reference implementation matching OpenTitan
// `hmac.c` (`big_endian_digest == false` => reversed OTBN little-endian words;
// `big_endian_digest == true` => natural big-endian bytes in `uint32_t[8]`).
class SoftwareSha256 {
 public:
  void Configure(bool big_endian) {
    big_endian_ = big_endian;
    buf_.clear();
  }

  void Update(const void *data, size_t len) {
    if (len == 0) {
      return;
    }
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

    if (big_endian_) {
      // Natural FIPS 180-4 big-endian byte sequence stored in uint32_t[8].
      auto *dst = reinterpret_cast<uint8_t *>(out->digest);
      for (size_t i = 0; i < 8; ++i) {
        dst[4 * i + 0] = static_cast<uint8_t>((h[i] >> 24) & 0xffu);
        dst[4 * i + 1] = static_cast<uint8_t>((h[i] >> 16) & 0xffu);
        dst[4 * i + 2] = static_cast<uint8_t>((h[i] >> 8) & 0xffu);
        dst[4 * i + 3] = static_cast<uint8_t>(h[i] & 0xffu);
      }
    } else {
      // OpenTitan default (`DIGEST_SWAP=0`): H7..H0 descending in host LE
      // words.
      for (size_t i = 0; i < 8; ++i) {
        out->digest[i] = h[7 - i];
      }
    }
  }

  static hmac_digest_t Hash(const std::vector<uint8_t> &data, bool big_endian) {
    SoftwareSha256 sha;
    sha.Configure(big_endian);
    sha.Update(data.data(), data.size());
    hmac_digest_t d{};
    sha.Final(&d);
    return d;
  }

 private:
  bool big_endian_ = false;
  std::vector<uint8_t> buf_;
};

struct PackedChain {
  manifest_ext_header_t header{};
  uint32_t cert_count = 0;
  manifest_ext_delegation_cert_t certs[kDelegationMaxDepth]{};

  const manifest_ext_delegation_chain_t *as_chain() const {
    return reinterpret_cast<const manifest_ext_delegation_chain_t *>(this);
  }
};
static_assert(offsetof(PackedChain, cert_count) ==
                  offsetof(manifest_ext_delegation_chain_t, cert_count),
              "PackedChain cert_count offset mismatch.");
static_assert(offsetof(PackedChain, certs) ==
                  offsetof(manifest_ext_delegation_chain_t, certs),
              "PackedChain certs offset mismatch.");

struct PackedSpxChain {
  manifest_ext_header_t header{};
  uint32_t cert_count = 0;
  manifest_ext_delegation_spx_entry_t entries[kDelegationMaxDepth]{};

  const manifest_ext_delegation_chain_spx_t *as_chain() const {
    return reinterpret_cast<const manifest_ext_delegation_chain_spx_t *>(this);
  }
};
static_assert(offsetof(PackedSpxChain, cert_count) ==
                  offsetof(manifest_ext_delegation_chain_spx_t, cert_count),
              "PackedSpxChain cert_count offset mismatch.");
static_assert(offsetof(PackedSpxChain, entries) ==
                  offsetof(manifest_ext_delegation_chain_spx_t, entries),
              "PackedSpxChain entries offset mismatch.");

ecdsa_p256_public_key_t MakeEcdsaKey(uint32_t seed) {
  ecdsa_p256_public_key_t key{};
  for (size_t i = 0; i < kEcdsaP256PublicKeyCoordWords; ++i) {
    key.x[i] = seed + static_cast<uint32_t>(i);
    key.y[i] = (seed ^ 0xA5A50000u) + static_cast<uint32_t>(i);
  }
  return key;
}

ecdsa_p256_signature_t MakeEcdsaSig(uint32_t seed) {
  ecdsa_p256_signature_t sig{};
  for (size_t i = 0; i < kEcdsaP256SignatureComponentWords; ++i) {
    sig.r[i] = seed + static_cast<uint32_t>(i) + 1u;
    sig.s[i] = (seed ^ 0x5A5A0000u) + static_cast<uint32_t>(i) + 1u;
  }
  return sig;
}

sigverify_spx_key_t MakeSpxKey(uint32_t seed) {
  sigverify_spx_key_t key{};
  for (size_t i = 0; i < ARRAYSIZE(key.data); ++i) {
    key.data[i] = seed + static_cast<uint32_t>(i);
  }
  return key;
}

sigverify_spx_signature_t MakeSpxSig(uint32_t seed) {
  sigverify_spx_signature_t sig{};
  sig.data[0] = seed;
  sig.data[1] = seed ^ 0x13572468u;
  return sig;
}

std::vector<uint8_t> ReferenceCertPreimage(
    const manifest_ext_delegation_cert_t &cert,
    const manifest_ext_delegation_cert_t *parent,
    const sigverify_spx_key_t *delegate_spx) {
  std::vector<uint8_t> out(
      kDelegationPreimagePrefix,
      kDelegationPreimagePrefix + kDelegationPreimagePrefixLen);
  if (parent != nullptr) {
    const auto *pbytes = reinterpret_cast<const uint8_t *>(parent);
    hmac_digest_t ph = SoftwareSha256::Hash(
        std::vector<uint8_t>(pbytes, pbytes + sizeof(*parent)),
        /*big_endian=*/true);
    const auto *hbytes = reinterpret_cast<const uint8_t *>(ph.digest);
    out.insert(out.end(), hbytes, hbytes + sizeof(ph.digest));
  }
  const auto *cbytes = reinterpret_cast<const uint8_t *>(&cert);
  out.insert(out.end(), cbytes,
             cbytes + kManifestExtDelegationCertSignedAreaSize);
  if (delegate_spx != nullptr) {
    const auto *sbytes = reinterpret_cast<const uint8_t *>(delegate_spx);
    out.insert(out.end(), sbytes, sbytes + sizeof(*delegate_spx));
  }
  return out;
}

class RomExtVerifyTest : public rom_test::Unordered<rom_test::RomTest> {
 protected:
  rom_test::MockManifest mock_manifest_;
  rom_test::MockHmac mock_hmac_;
  rom_test::MockLifecycle mock_lifecycle_;
  rom_test::MockOtp mock_otp_;
  rom_test::MockRnd mock_rnd_;
  rom_test::MockOwnerVerify mock_owner_verify_;
#if defined(USE_RRAM)
  rom_test::MockRramCtrl mock_rram_ctrl_;
#else
  rom_test::MockFlashCtrl mock_flash_ctrl_;
#endif

  SoftwareSha256 sha_;
  boot_data_t boot_data_{};
  owner_config_t owner_config_{};
  owner_application_keyring_t keyring_{};
  owner_application_key_t root_key_{};
  manifest_t manifest_{};
  std::array<uint8_t, 64> payload_body_{};

  void SetUp() override {
    boot_data_.min_security_version_bl0 = 1;
    owner_config_.isfb =
        reinterpret_cast<const owner_isfb_config_t *>(kHardenedBoolFalse);

    root_key_.header.tag = kTlvTagApplicationKey;
    root_key_.header.length = kTlvLenApplicationKeyEcdsa;
    root_key_.key_alg = kOwnershipKeyAlgEcdsaP256;
    root_key_.key_domain = kOwnerAppDomainProd;
    for (size_t i = 0; i < 7; ++i) {
      root_key_.key_diversifier[i] = static_cast<uint32_t>(0xAA000000u + i);
    }
    root_key_.usage_constraint = 0;
    root_key_.data.ecdsa = MakeEcdsaKey(0x10000000u);

    keyring_.length = 1;
    keyring_.key[0] = &root_key_;

    manifest_.identifier = CHIP_BL0_IDENTIFIER;
    manifest_.manifest_version.major = kManifestVersionMajor2;
    manifest_.length = sizeof(manifest_t) + 0x1000;
    manifest_.signed_region_end = sizeof(manifest_t) + 0x900;
    manifest_.code_start = sizeof(manifest_t);
    manifest_.code_end = sizeof(manifest_t) + 0x800;
    manifest_.entry_point = manifest_.code_start;
    manifest_.security_version = 2;
    manifest_.max_key_version = 2;
    manifest_.ecdsa_public_key = root_key_.data.ecdsa;
    manifest_.ecdsa_signature = MakeEcdsaSig(0x90000000u);

    for (size_t i = 0; i < payload_body_.size(); ++i) {
      payload_body_[i] = static_cast<uint8_t>(0x30u + i);
    }
  }

  void HookSoftwareSha256() {
    ON_CALL(mock_hmac_, sha256_init()).WillByDefault(Invoke([this]() {
      sha_.Configure(/*big_endian=*/false);
    }));
    ON_CALL(mock_hmac_, sha256_configure(_))
        .WillByDefault(Invoke([this](bool be) { sha_.Configure(be); }));
    ON_CALL(mock_hmac_, sha256_start()).WillByDefault(Invoke([]() {}));
    ON_CALL(mock_hmac_, sha256_update(_, _))
        .WillByDefault(
            Invoke([this](const void *d, size_t l) { sha_.Update(d, l); }));
    ON_CALL(mock_hmac_, sha256_process()).WillByDefault(Invoke([]() {}));
    ON_CALL(mock_hmac_, sha256_final(_))
        .WillByDefault(Invoke([this](hmac_digest_t *d) { sha_.Final(d); }));

    EXPECT_CALL(mock_hmac_, sha256_init()).Times(::testing::AnyNumber());
    EXPECT_CALL(mock_hmac_, sha256_configure(_)).Times(::testing::AnyNumber());
    EXPECT_CALL(mock_hmac_, sha256_start()).Times(::testing::AnyNumber());
    EXPECT_CALL(mock_hmac_, sha256_update(_, _)).Times(::testing::AnyNumber());
    EXPECT_CALL(mock_hmac_, sha256_process()).Times(::testing::AnyNumber());
    EXPECT_CALL(mock_hmac_, sha256_final(_)).Times(::testing::AnyNumber());
  }

  void ConfigureHybridRoot(uint32_t alg) {
    root_key_.header.length = kTlvLenApplicationKeyHybrid;
    root_key_.key_alg = alg;
    root_key_.data.hybrid.ecdsa = MakeEcdsaKey(0x10000000u);
    root_key_.data.hybrid.spx = MakeSpxKey(0x20000000u);
  }

  manifest_ext_delegation_cert_t MakeValidCert(uint32_t cert_type,
                                               uint32_t issuer_key_id,
                                               uint32_t alg,
                                               uint32_t delegate_seed,
                                               uint32_t sig_seed) {
    manifest_ext_delegation_cert_t cert{};
    cert.cert_type = cert_type;
    cert.version = kDelegationCertVersion1;
    cert.issuer_key_id = issuer_key_id;
    cert.delegate_key_alg = alg;
    cert.delegate_public_key = MakeEcdsaKey(delegate_seed);
    cert.constraints.target_identifier = CHIP_BL0_IDENTIFIER;
    cert.constraints.min_security_version = 1;
    cert.constraints.max_security_version = 10;
    cert.constraints.allowed_slots = 0x3u;
    cert.constraints.usage_constraint = kDelegationUsageConstraintCapMask;
    cert.constraints.required_selector_bits = 0;
    cert.constraints.key_domain = kOwnerAppDomainProd;
    for (size_t i = 0; i < 7; ++i) {
      cert.constraints.key_diversifier[i] =
          static_cast<uint32_t>(delegate_seed + 0x100u + i);
    }
    cert.issuer_signature = MakeEcdsaSig(sig_seed);
    return cert;
  }

  void ExpectHwUsageConstraintsReads(uint32_t creator_state = 0x11111111u,
                                     uint32_t owner_state = 0x22222222u,
                                     lifecycle_state_t lc = kLcStateProd) {
    EXPECT_CALL(mock_lifecycle_, DeviceId(_))
        .WillOnce(SetArgPointee<0>(lifecycle_device_id_t{
            {1, 2, 3, 4, 5, 6, 7, 8},
        }));
    EXPECT_CALL(mock_otp_,
                read32(OTP_CTRL_PARAM_CREATOR_SW_CFG_MANUF_STATE_OFFSET))
        .WillOnce(Return(creator_state));
    EXPECT_CALL(mock_otp_,
                read32(OTP_CTRL_PARAM_OWNER_SW_CFG_MANUF_STATE_OFFSET))
        .WillOnce(Return(owner_state));
    EXPECT_CALL(mock_lifecycle_, State()).WillOnce(Return(lc));
  }
};

// C6-V1: Direct Boot ECDSA-only populates delegation_info cleanly and ORs
// root_key->usage_constraint into payload usage constraints.
TEST_F(RomExtVerifyTest, DirectBootEcdsaPassesAndPopulatesDelegationInfo) {
  HookSoftwareSha256();
  root_key_.usage_constraint = 1u << kManifestSelectorBitManufStateCreator;

  EXPECT_CALL(mock_manifest_, DelegationChain(&manifest_, _, _))
      .WillOnce(DoAll(SetArgPointee<1>(nullptr), SetArgPointee<2>(nullptr),
                      Return(kErrorOk)));
  EXPECT_CALL(mock_manifest_, SpxKey(&manifest_, _))
      .WillOnce(Return(kErrorManifestBadExtension));
  EXPECT_CALL(mock_manifest_, SpxSignature(&manifest_, _))
      .WillOnce(Return(kErrorManifestBadExtension));
  EXPECT_CALL(mock_rnd_, Uint32()).WillOnce(Return(0x5Au));
  ExpectHwUsageConstraintsReads(/*creator_state=*/0xCAFEBABEu);
  EXPECT_CALL(mock_manifest_, DigestRegion(&manifest_))
      .WillOnce(Return(manifest_digest_region_t{payload_body_.data(),
                                                payload_body_.size()}));

  EXPECT_CALL(mock_owner_verify_,
              verify(kOwnershipKeyAlgEcdsaP256, &root_key_.data,
                     &manifest_.ecdsa_signature, nullptr, _,
                     sizeof(manifest_usage_constraints_t), nullptr, 0,
                     payload_body_.data(), payload_body_.size(), _, _))
      .WillOnce(Invoke([](uint32_t, const owner_keydata_t *,
                          const ecdsa_p256_signature_t *,
                          const sigverify_spx_signature_t *, const void *p1,
                          size_t, const void *, size_t, const void *, size_t,
                          const hmac_digest_t *, uint32_t *flash_exec) {
        const auto *uc = static_cast<const manifest_usage_constraints_t *>(p1);
        // Direct Boot MUST OR root_key->usage_constraint into selector_bits.
        EXPECT_EQ(uc->selector_bits,
                  1u << kManifestSelectorBitManufStateCreator);
        EXPECT_EQ(uc->manuf_state_creator, 0xCAFEBABEu);
        *flash_exec = kSigverifyFlashExec;
        return kErrorOk;
      }));

  uint32_t flash_exec = 0;
  size_t verify_key = 99;
  uint32_t isfb_count = 0;
  rom_ext_delegation_info_t dlg_info{};

  EXPECT_EQ(rom_ext_verify(&manifest_, 'A', &boot_data_, &flash_exec, &keyring_,
                           &verify_key, &owner_config_, &isfb_count, &dlg_info),
            kErrorOk);
  EXPECT_EQ(flash_exec, kSigverifyFlashExec);
  EXPECT_EQ(verify_key, 0u);
  EXPECT_EQ(dlg_info.is_delegated, kHardenedBoolFalse);
  EXPECT_EQ(dlg_info.depth, 0u);
  EXPECT_EQ(dlg_info.usage_constraint, kDelegationUsageConstraintCapMask);
  EXPECT_EQ(dlg_info.key_domain, kOwnerAppDomainProd);
  EXPECT_EQ(std::memcmp(dlg_info.raw_diversifier, root_key_.raw_diversifier,
                        sizeof(dlg_info.raw_diversifier)),
            0);
}

// C6-V1: Direct Boot Hybrid SPX Pure & Prehash.
TEST_F(RomExtVerifyTest, DirectBootHybridSpxPasses) {
  HookSoftwareSha256();
  ConfigureHybridRoot(kOwnershipKeyAlgHybridSpxPure);

  manifest_ext_spx_key_t ext_spx_key{};
  ext_spx_key.key = root_key_.data.hybrid.spx;
  manifest_ext_spx_signature_t ext_spx_sig{};
  ext_spx_sig.signature = MakeSpxSig(0x77770000u);

  EXPECT_CALL(mock_manifest_, DelegationChain(&manifest_, _, _))
      .WillOnce(DoAll(SetArgPointee<1>(nullptr), SetArgPointee<2>(nullptr),
                      Return(kErrorOk)));
  EXPECT_CALL(mock_manifest_, SpxKey(&manifest_, _))
      .WillOnce(DoAll(SetArgPointee<1>(&ext_spx_key), Return(kErrorOk)));
  EXPECT_CALL(mock_manifest_, SpxSignature(&manifest_, _))
      .WillOnce(DoAll(SetArgPointee<1>(&ext_spx_sig), Return(kErrorOk)));
  EXPECT_CALL(mock_rnd_, Uint32()).WillOnce(Return(0x11u));
  ExpectHwUsageConstraintsReads();
  EXPECT_CALL(mock_manifest_, DigestRegion(&manifest_))
      .WillOnce(Return(manifest_digest_region_t{payload_body_.data(),
                                                payload_body_.size()}));
  EXPECT_CALL(
      mock_owner_verify_,
      verify(kOwnershipKeyAlgHybridSpxPure, &root_key_.data,
             &manifest_.ecdsa_signature, &ext_spx_sig.signature, _, _, nullptr,
             0, payload_body_.data(), payload_body_.size(), _, _))
      .WillOnce(
          DoAll(SetArgPointee<11>(kSigverifyFlashExec), Return(kErrorOk)));

  uint32_t flash_exec = 0;
  size_t verify_key = 99;
  uint32_t isfb_count = 0;
  EXPECT_EQ(rom_ext_verify(&manifest_, 'A', &boot_data_, &flash_exec, &keyring_,
                           &verify_key, &owner_config_, &isfb_count, nullptr),
            kErrorOk);
  EXPECT_EQ(flash_exec, kSigverifyFlashExec);
}

// C6-V1: Direct Boot malformed single SPX extension fails closed.
TEST_F(RomExtVerifyTest, DirectBootMalformedSingleSpxExtRejected) {
  manifest_ext_spx_key_t ext_spx_key{};
  EXPECT_CALL(mock_manifest_, DelegationChain(&manifest_, _, _))
      .WillOnce(DoAll(SetArgPointee<1>(nullptr), SetArgPointee<2>(nullptr),
                      Return(kErrorOk)));
  EXPECT_CALL(mock_manifest_, SpxKey(&manifest_, _))
      .WillOnce(DoAll(SetArgPointee<1>(&ext_spx_key), Return(kErrorOk)));
  EXPECT_CALL(mock_manifest_, SpxSignature(&manifest_, _))
      .WillOnce(Return(kErrorManifestBadExtension));

  uint32_t flash_exec = kSigverifyFlashExec;
  size_t verify_key = 0;
  uint32_t isfb_count = 0;
  rom_ext_delegation_info_t dlg_info{};
  EXPECT_EQ(rom_ext_verify(&manifest_, 'A', &boot_data_, &flash_exec, &keyring_,
                           &verify_key, &owner_config_, &isfb_count, &dlg_info),
            kErrorManifestBadExtension);
  EXPECT_EQ(flash_exec, 0u);
  EXPECT_EQ(dlg_info.is_delegated, kHardenedBoolFalse);
}

// C6-V2: Tier-1 ECDSA-only verifies exact preimage digest, odd-multiplier
// flash_exec fold, and Bit 11..14 delegation_info outputs.
TEST_F(RomExtVerifyTest, Tier1EcdsaPassesAndPopulatesDelegationInfo) {
  HookSoftwareSha256();
  PackedChain chain{};
  chain.cert_count = 1;
  chain.certs[0] = MakeValidCert(
      kCertTypeLeaf, sigverify_ecdsa_p256_key_id_get(&root_key_.data.ecdsa),
      kOwnershipKeyAlgEcdsaP256, /*delegate_seed=*/0x30000000u,
      /*sig_seed=*/0x40000000u);
  chain.certs[0].constraints.usage_constraint =
      (1u << kDelegationUsageBitAllowDebug) |
      (1u << kDelegationUsageBitAllowProductionAttestation);
  chain.certs[0].constraints.key_domain = kOwnerAppDomainDev;

  hmac_digest_t expected_cert0_digest = SoftwareSha256::Hash(
      ReferenceCertPreimage(chain.certs[0], nullptr, nullptr),
      /*big_endian=*/false);

  EXPECT_CALL(mock_manifest_, DelegationChain(&manifest_, _, _))
      .WillOnce(DoAll(SetArgPointee<1>(chain.as_chain()),
                      SetArgPointee<2>(nullptr), Return(kErrorOk)));
  EXPECT_CALL(mock_rnd_, Uint32()).WillOnce(Return(0x33u));
  ExpectHwUsageConstraintsReads();
  EXPECT_CALL(mock_manifest_, DigestRegion(&manifest_))
      .WillOnce(Return(manifest_digest_region_t{payload_body_.data(),
                                                payload_body_.size()}));

  // Tier 0: Root ECDSA verifies certs[0] over canonical detached preimage.
  EXPECT_CALL(mock_owner_verify_,
              verify(kOwnershipKeyAlgEcdsaP256, _, _, nullptr, nullptr, 0,
                     nullptr, 0, nullptr, 0, _, _))
      .WillOnce(Invoke([&](uint32_t, const owner_keydata_t *key,
                           const ecdsa_p256_signature_t *sig,
                           const sigverify_spx_signature_t *, const void *,
                           size_t, const void *, size_t, const void *, size_t,
                           const hmac_digest_t *digest, uint32_t *exec) {
        EXPECT_EQ(std::memcmp(&key->ecdsa, &root_key_.data.ecdsa,
                              sizeof(ecdsa_p256_public_key_t)),
                  0);
        EXPECT_EQ(
            std::memcmp(sig, &chain.certs[0].issuer_signature, sizeof(*sig)),
            0);
        EXPECT_EQ(std::memcmp(digest, &expected_cert0_digest, sizeof(*digest)),
                  0);
        *exec = kSigverifyFlashExec;
        return kErrorOk;
      }))
      // Payload: Leaf delegate ECDSA verifies BL0 payload digest.
      .WillOnce(Invoke([&](uint32_t, const owner_keydata_t *key,
                           const ecdsa_p256_signature_t *sig,
                           const sigverify_spx_signature_t *, const void *,
                           size_t, const void *, size_t, const void *, size_t,
                           const hmac_digest_t *, uint32_t *exec) {
        EXPECT_EQ(std::memcmp(&key->ecdsa, &chain.certs[0].delegate_public_key,
                              sizeof(ecdsa_p256_public_key_t)),
                  0);
        EXPECT_EQ(sig, &manifest_.ecdsa_signature);
        *exec = kSigverifyFlashExec;
        return kErrorOk;
      }));

  uint32_t flash_exec = 0;
  size_t verify_key = 99;
  uint32_t isfb_count = 0;
  rom_ext_delegation_info_t dlg_info{};

  EXPECT_EQ(rom_ext_verify(&manifest_, 'A', &boot_data_, &flash_exec, &keyring_,
                           &verify_key, &owner_config_, &isfb_count, &dlg_info),
            kErrorOk);
  EXPECT_EQ(flash_exec, kSigverifyFlashExec);
  EXPECT_EQ(verify_key, 0u);
  EXPECT_EQ(dlg_info.is_delegated, kHardenedBoolTrue);
  EXPECT_EQ(dlg_info.depth, 1u);
  EXPECT_EQ(dlg_info.usage_constraint,
            chain.certs[0].constraints.usage_constraint);
  EXPECT_EQ(dlg_info.key_domain, kOwnerAppDomainDev);
  EXPECT_EQ(std::memcmp(dlg_info.raw_diversifier,
                        chain.certs[0].constraints.raw_diversifier,
                        sizeof(dlg_info.raw_diversifier)),
            0);
}

// C6-V2 + H5 #1: root_key->usage_constraint is enforced via req_sel in
// delegation_check_constraints() WITHOUT being OR'd into the BL0 payload
// measurement hash.
TEST_F(RomExtVerifyTest,
       RootUsageConstraintEnforcedWithoutMutatingPayloadHash) {
  HookSoftwareSha256();
  root_key_.usage_constraint = 1u << kManifestSelectorBitManufStateCreator;

  PackedChain chain{};
  chain.cert_count = 1;
  chain.certs[0] = MakeValidCert(
      kCertTypeLeaf, sigverify_ecdsa_p256_key_id_get(&root_key_.data.ecdsa),
      kOwnershipKeyAlgEcdsaP256, 0x30000000u, 0x40000000u);

  // Case A: Neither cert nor manifest satisfies root_key->usage_constraint ->
  // fails with kErrorDelegationBadConstraint.
  manifest_.usage_constraints.selector_bits = 0;
  EXPECT_CALL(mock_manifest_, DelegationChain(&manifest_, _, _))
      .WillOnce(DoAll(SetArgPointee<1>(chain.as_chain()),
                      SetArgPointee<2>(nullptr), Return(kErrorOk)));
  uint32_t flash_exec = 0;
  size_t verify_key = 0;
  uint32_t isfb_count = 0;
  EXPECT_EQ(rom_ext_verify(&manifest_, 'A', &boot_data_, &flash_exec, &keyring_,
                           &verify_key, &owner_config_, &isfb_count, nullptr),
            kErrorDelegationBadConstraint);
  EXPECT_EQ(flash_exec, 0u);

  // Case B: Cert binds Bit 8 (matching OTP), manifest selector_bits stays 0.
  // Payload digest MUST hash selector_bits == 0 (all unselected 0xA5A5A5A5).
  chain.certs[0].constraints.usage_constraint |=
      1u << kManifestSelectorBitManufStateCreator;
  chain.certs[0].constraints.manuf_state_creator = 0x55443322u;

  EXPECT_CALL(mock_manifest_, DelegationChain(&manifest_, _, _))
      .WillOnce(DoAll(SetArgPointee<1>(chain.as_chain()),
                      SetArgPointee<2>(nullptr), Return(kErrorOk)));
  // First OTP read from delegation_check_constraints(Bit 8).
  EXPECT_CALL(mock_otp_,
              read32(OTP_CTRL_PARAM_CREATOR_SW_CFG_MANUF_STATE_OFFSET))
      .WillOnce(Return(0x55443322u))
      // Second read inside sigverify_usage_constraints_get(0) (still reads
      // OTP and replaces unselected words with 0xA5A5A5A5).
      .WillOnce(Return(0x55443322u));
  EXPECT_CALL(mock_otp_, read32(OTP_CTRL_PARAM_OWNER_SW_CFG_MANUF_STATE_OFFSET))
      .WillOnce(Return(0x11223344u));
  EXPECT_CALL(mock_lifecycle_, DeviceId(_));
  EXPECT_CALL(mock_lifecycle_, State()).WillOnce(Return(kLcStateProd));
  EXPECT_CALL(mock_rnd_, Uint32()).WillOnce(Return(0x22u));
  EXPECT_CALL(mock_manifest_, DigestRegion(&manifest_))
      .WillOnce(Return(manifest_digest_region_t{payload_body_.data(),
                                                payload_body_.size()}));

  // Build expected payload digest with selector_bits == 0 (unselected words).
  manifest_usage_constraints_t expected_uc{};
  std::memset(&expected_uc, 0xA5, sizeof(expected_uc));
  expected_uc.selector_bits = 0;
  std::vector<uint8_t> expected_payload_preimage(
      reinterpret_cast<const uint8_t *>(&expected_uc),
      reinterpret_cast<const uint8_t *>(&expected_uc) + sizeof(expected_uc));
  expected_payload_preimage.insert(expected_payload_preimage.end(),
                                   payload_body_.begin(), payload_body_.end());
  hmac_digest_t expected_payload_digest =
      SoftwareSha256::Hash(expected_payload_preimage, /*big_endian=*/false);

  EXPECT_CALL(mock_owner_verify_, verify(_, _, _, _, _, _, _, _, _, _, _, _))
      .WillOnce(DoAll(SetArgPointee<11>(kSigverifyFlashExec), Return(kErrorOk)))
      .WillOnce(Invoke([&](uint32_t, const owner_keydata_t *,
                           const ecdsa_p256_signature_t *,
                           const sigverify_spx_signature_t *, const void *,
                           size_t, const void *, size_t, const void *, size_t,
                           const hmac_digest_t *digest, uint32_t *exec) {
        EXPECT_EQ(
            std::memcmp(digest, &expected_payload_digest, sizeof(*digest)), 0);
        *exec = kSigverifyFlashExec;
        return kErrorOk;
      }));

  EXPECT_EQ(rom_ext_verify(&manifest_, 'A', &boot_data_, &flash_exec, &keyring_,
                           &verify_key, &owner_config_, &isfb_count, nullptr),
            kErrorOk);
  EXPECT_EQ(flash_exec, kSigverifyFlashExec);
  EXPECT_EQ(std::memcmp(&boot_measurements.bl0, &expected_payload_digest,
                        sizeof(boot_measurements.bl0)),
            0);
}

// C6-V2 + C2-M3: Tier-1 root_domain -> cert1.key_domain escalation rejected;
// wildcard cert1.key_domain == 0 inherits root_key->raw_diversifier.
TEST_F(RomExtVerifyTest, Tier1DomainContainmentAndWildcardInheritance) {
  HookSoftwareSha256();

  // Escalation: root_key is Dev, cert1 asks for Prod -> rejected!
  root_key_.key_domain = kOwnerAppDomainDev;
  PackedChain chain{};
  chain.cert_count = 1;
  chain.certs[0] = MakeValidCert(
      kCertTypeLeaf, sigverify_ecdsa_p256_key_id_get(&root_key_.data.ecdsa),
      kOwnershipKeyAlgEcdsaP256, 0x30000000u, 0x40000000u);
  chain.certs[0].constraints.key_domain = kOwnerAppDomainProd;

  EXPECT_CALL(mock_manifest_, DelegationChain(&manifest_, _, _))
      .WillOnce(DoAll(SetArgPointee<1>(chain.as_chain()),
                      SetArgPointee<2>(nullptr), Return(kErrorOk)));

  uint32_t flash_exec = 0;
  size_t verify_key = 0;
  uint32_t isfb_count = 0;
  EXPECT_EQ(rom_ext_verify(&manifest_, 'A', &boot_data_, &flash_exec, &keyring_,
                           &verify_key, &owner_config_, &isfb_count, nullptr),
            kErrorDelegationBadPolicySubsetting);
  EXPECT_EQ(flash_exec, 0u);

  // Wildcard: cert1.key_domain == 0 with zero diversifier inherits root_key.
  chain.certs[0].constraints.key_domain = 0;
  std::memset(chain.certs[0].constraints.key_diversifier, 0,
              sizeof(chain.certs[0].constraints.key_diversifier));

  EXPECT_CALL(mock_manifest_, DelegationChain(&manifest_, _, _))
      .WillOnce(DoAll(SetArgPointee<1>(chain.as_chain()),
                      SetArgPointee<2>(nullptr), Return(kErrorOk)));
  EXPECT_CALL(mock_rnd_, Uint32()).WillOnce(Return(0u));
  ExpectHwUsageConstraintsReads();
  EXPECT_CALL(mock_manifest_, DigestRegion(&manifest_))
      .WillOnce(Return(manifest_digest_region_t{payload_body_.data(),
                                                payload_body_.size()}));
  EXPECT_CALL(mock_owner_verify_, verify(_, _, _, _, _, _, _, _, _, _, _, _))
      .Times(2)
      .WillRepeatedly(
          DoAll(SetArgPointee<11>(kSigverifyFlashExec), Return(kErrorOk)));

  rom_ext_delegation_info_t dlg_info{};
  EXPECT_EQ(rom_ext_verify(&manifest_, 'A', &boot_data_, &flash_exec, &keyring_,
                           &verify_key, &owner_config_, &isfb_count, &dlg_info),
            kErrorOk);
  EXPECT_EQ(dlg_info.key_domain, kOwnerAppDomainDev);
  EXPECT_EQ(std::memcmp(dlg_info.raw_diversifier, root_key_.raw_diversifier,
                        sizeof(dlg_info.raw_diversifier)),
            0);
}

// C6-V2: Tier-2 ECDSA verifies SHA256_BE(certs[0]) link hash, top-down
// raw_diversifier inheritance (cert2 wildcard inherits cert1, NOT root_key),
// and rejects bad certs[1].issuer_key_id or containment escalation.
TEST_F(RomExtVerifyTest, Tier2EcdsaPassesWithLinkHashAndTopDownDiversifier) {
  HookSoftwareSha256();
  PackedChain chain{};
  chain.cert_count = 2;
  chain.certs[0] =
      MakeValidCert(kCertTypeIntermediate,
                    sigverify_ecdsa_p256_key_id_get(&root_key_.data.ecdsa),
                    kOwnershipKeyAlgEcdsaP256, 0x30000000u, 0x40000000u);
  chain.certs[0].constraints.key_domain = kOwnerAppDomainDev;
  chain.certs[0].constraints.required_selector_bits =
      1u << kDelegationReqSelBitLockKeyDiversifier;

  chain.certs[1] = MakeValidCert(
      kCertTypeLeaf,
      sigverify_ecdsa_p256_key_id_get(&chain.certs[0].delegate_public_key),
      kOwnershipKeyAlgEcdsaP256, 0x50000000u, 0x60000000u);
  // Wildcard cert2 inherits cert1's Dev domain & diversifier (even when
  // locked).
  chain.certs[1].constraints.key_domain = 0;
  std::memset(chain.certs[1].constraints.key_diversifier, 0,
              sizeof(chain.certs[1].constraints.key_diversifier));
  chain.certs[1].constraints.required_selector_bits =
      1u << kDelegationReqSelBitLockKeyDiversifier;

  hmac_digest_t expected_d0 = SoftwareSha256::Hash(
      ReferenceCertPreimage(chain.certs[0], nullptr, nullptr),
      /*big_endian=*/false);
  hmac_digest_t expected_d1 = SoftwareSha256::Hash(
      ReferenceCertPreimage(chain.certs[1], &chain.certs[0], nullptr),
      /*big_endian=*/false);

  EXPECT_CALL(mock_manifest_, DelegationChain(&manifest_, _, _))
      .WillOnce(DoAll(SetArgPointee<1>(chain.as_chain()),
                      SetArgPointee<2>(nullptr), Return(kErrorOk)));
  EXPECT_CALL(mock_rnd_, Uint32()).WillOnce(Return(0u));
  ExpectHwUsageConstraintsReads();
  EXPECT_CALL(mock_manifest_, DigestRegion(&manifest_))
      .WillOnce(Return(manifest_digest_region_t{payload_body_.data(),
                                                payload_body_.size()}));

  EXPECT_CALL(mock_owner_verify_, verify(kOwnershipKeyAlgEcdsaP256, _, _,
                                         nullptr, _, _, _, _, _, _, _, _))
      .WillOnce(Invoke([&](uint32_t, const owner_keydata_t *key,
                           const ecdsa_p256_signature_t *,
                           const sigverify_spx_signature_t *, const void *,
                           size_t, const void *, size_t, const void *, size_t,
                           const hmac_digest_t *digest, uint32_t *exec) {
        EXPECT_EQ(std::memcmp(&key->ecdsa, &root_key_.data.ecdsa,
                              sizeof(ecdsa_p256_public_key_t)),
                  0);
        EXPECT_EQ(std::memcmp(digest, &expected_d0, sizeof(*digest)), 0);
        *exec = kSigverifyFlashExec;
        return kErrorOk;
      }))
      .WillOnce(Invoke([&](uint32_t, const owner_keydata_t *key,
                           const ecdsa_p256_signature_t *,
                           const sigverify_spx_signature_t *, const void *,
                           size_t, const void *, size_t, const void *, size_t,
                           const hmac_digest_t *digest, uint32_t *exec) {
        EXPECT_EQ(std::memcmp(&key->ecdsa, &chain.certs[0].delegate_public_key,
                              sizeof(ecdsa_p256_public_key_t)),
                  0);
        EXPECT_EQ(std::memcmp(digest, &expected_d1, sizeof(*digest)), 0);
        *exec = kSigverifyFlashExec;
        return kErrorOk;
      }))
      .WillOnce(Invoke([&](uint32_t, const owner_keydata_t *key,
                           const ecdsa_p256_signature_t *,
                           const sigverify_spx_signature_t *, const void *,
                           size_t, const void *, size_t, const void *, size_t,
                           const hmac_digest_t *, uint32_t *exec) {
        EXPECT_EQ(std::memcmp(&key->ecdsa, &chain.certs[1].delegate_public_key,
                              sizeof(ecdsa_p256_public_key_t)),
                  0);
        *exec = kSigverifyFlashExec;
        return kErrorOk;
      }));

  uint32_t flash_exec = 0;
  size_t verify_key = 99;
  uint32_t isfb_count = 0;
  rom_ext_delegation_info_t dlg_info{};
  EXPECT_EQ(rom_ext_verify(&manifest_, 'B', &boot_data_, &flash_exec, &keyring_,
                           &verify_key, &owner_config_, &isfb_count, &dlg_info),
            kErrorOk);
  EXPECT_EQ(flash_exec, kSigverifyFlashExec);
  EXPECT_EQ(dlg_info.is_delegated, kHardenedBoolTrue);
  EXPECT_EQ(dlg_info.depth, 2u);
  // Inherited cert1 (Dev + cert1 diversifier), NOT root_key (Prod).
  EXPECT_EQ(dlg_info.key_domain, kOwnerAppDomainDev);
  EXPECT_EQ(std::memcmp(dlg_info.raw_diversifier,
                        chain.certs[0].constraints.raw_diversifier,
                        sizeof(dlg_info.raw_diversifier)),
            0);

  // Tamper certs[1].issuer_key_id -> fails closed with BadSignature.
  chain.certs[1].issuer_key_id ^= 1u;
  EXPECT_CALL(mock_manifest_, DelegationChain(&manifest_, _, _))
      .WillOnce(DoAll(SetArgPointee<1>(chain.as_chain()),
                      SetArgPointee<2>(nullptr), Return(kErrorOk)));
  EXPECT_EQ(rom_ext_verify(&manifest_, 'B', &boot_data_, &flash_exec, &keyring_,
                           &verify_key, &owner_config_, &isfb_count, &dlg_info),
            kErrorDelegationBadSignature);
  EXPECT_EQ(flash_exec, 0u);
}

// C6-V2: Delegated slot_id validation ('A'/'B' only) & allowed_slots check.
TEST_F(RomExtVerifyTest, DelegatedSlotIdValidationAndAllowedSlots) {
  PackedChain chain{};
  chain.cert_count = 1;
  chain.certs[0] = MakeValidCert(
      kCertTypeLeaf, sigverify_ecdsa_p256_key_id_get(&root_key_.data.ecdsa),
      kOwnershipKeyAlgEcdsaP256, 0x30000000u, 0x40000000u);
  chain.certs[0].constraints.allowed_slots = 0x2u;  // Slot B only.

  uint32_t flash_exec = 0;
  size_t verify_key = 0;
  uint32_t isfb_count = 0;

  // slot_id == 0 -> hard error kErrorDelegationBadConstraint.
  EXPECT_CALL(mock_manifest_, DelegationChain(&manifest_, _, _))
      .WillOnce(DoAll(SetArgPointee<1>(chain.as_chain()),
                      SetArgPointee<2>(nullptr), Return(kErrorOk)));
  EXPECT_EQ(rom_ext_verify(&manifest_, 0, &boot_data_, &flash_exec, &keyring_,
                           &verify_key, &owner_config_, &isfb_count, nullptr),
            kErrorDelegationBadConstraint);

  // slot_id == 'C' -> hard error kErrorDelegationBadConstraint.
  EXPECT_CALL(mock_manifest_, DelegationChain(&manifest_, _, _))
      .WillOnce(DoAll(SetArgPointee<1>(chain.as_chain()),
                      SetArgPointee<2>(nullptr), Return(kErrorOk)));
  EXPECT_EQ(rom_ext_verify(&manifest_, 'C', &boot_data_, &flash_exec, &keyring_,
                           &verify_key, &owner_config_, &isfb_count, nullptr),
            kErrorDelegationBadConstraint);

  // slot_id == 'A' with allowed_slots == 0x2 -> soft error BadSlot.
  EXPECT_CALL(mock_manifest_, DelegationChain(&manifest_, _, _))
      .WillOnce(DoAll(SetArgPointee<1>(chain.as_chain()),
                      SetArgPointee<2>(nullptr), Return(kErrorOk)));
  EXPECT_EQ(rom_ext_verify(&manifest_, 'A', &boot_data_, &flash_exec, &keyring_,
                           &verify_key, &owner_config_, &isfb_count, nullptr),
            kErrorDelegationBadSlot);
  EXPECT_EQ(flash_exec, 0u);
}

// C6-V3: Tier-2 Hybrid SPX Pure verifies exact 232 B & 264 B preimages,
// hybrid issuer_key_id XOR, entries[1] independent of entries[0], and
// odd-multiplier delegation_fold_hybrid_shares() == kSigverifyFlashExec.
TEST_F(RomExtVerifyTest, Tier2HybridSpxPurePassesWithExactPreimages) {
  HookSoftwareSha256();
  ConfigureHybridRoot(kOwnershipKeyAlgHybridSpxPure);

  uint32_t root_hybrid_id =
      sigverify_ecdsa_p256_key_id_get(&root_key_.data.hybrid.ecdsa) ^
      sigverify_spx_key_id_get(&root_key_.data.hybrid.spx);

  PackedSpxChain spx_chain{};
  spx_chain.cert_count = 2;
  spx_chain.entries[0].delegate_spx_key = MakeSpxKey(0x31000000u);
  spx_chain.entries[0].signature = MakeSpxSig(0x41000000u);
  spx_chain.entries[1].delegate_spx_key = MakeSpxKey(0x51000000u);
  spx_chain.entries[1].signature = MakeSpxSig(0x61000000u);

  PackedChain chain{};
  chain.cert_count = 2;
  chain.certs[0] =
      MakeValidCert(kCertTypeIntermediate, root_hybrid_id,
                    kOwnershipKeyAlgHybridSpxPure, 0x30000000u, 0x40000000u);
  uint32_t t1_hybrid_id =
      sigverify_ecdsa_p256_key_id_get(&chain.certs[0].delegate_public_key) ^
      sigverify_spx_key_id_get(&spx_chain.entries[0].delegate_spx_key);
  chain.certs[1] =
      MakeValidCert(kCertTypeLeaf, t1_hybrid_id, kOwnershipKeyAlgHybridSpxPure,
                    0x50000000u, 0x60000000u);

  manifest_ext_spx_signature_t payload_spx_sig{};
  payload_spx_sig.signature = MakeSpxSig(0x71000000u);

  std::vector<uint8_t> exp_p0 = ReferenceCertPreimage(
      chain.certs[0], nullptr, &spx_chain.entries[0].delegate_spx_key);
  std::vector<uint8_t> exp_p1 = ReferenceCertPreimage(
      chain.certs[1], &chain.certs[0], &spx_chain.entries[1].delegate_spx_key);
  ASSERT_EQ(exp_p0.size(), 232u);
  ASSERT_EQ(exp_p1.size(), 264u);
  hmac_digest_t exp_d0 = SoftwareSha256::Hash(exp_p0, /*big_endian=*/false);
  hmac_digest_t exp_d1 = SoftwareSha256::Hash(exp_p1, /*big_endian=*/false);

  EXPECT_CALL(mock_manifest_, DelegationChain(&manifest_, _, _))
      .WillOnce(DoAll(SetArgPointee<1>(chain.as_chain()),
                      SetArgPointee<2>(spx_chain.as_chain()),
                      Return(kErrorOk)));
  // entries[1] fetched directly; entries[0] (SpxKey) MUST NOT be required.
  EXPECT_CALL(mock_manifest_, SpxSignature(&manifest_, _))
      .WillOnce(DoAll(SetArgPointee<1>(&payload_spx_sig), Return(kErrorOk)));
  EXPECT_CALL(mock_rnd_, Uint32()).WillOnce(Return(0u));
  ExpectHwUsageConstraintsReads();
  EXPECT_CALL(mock_manifest_, DigestRegion(&manifest_))
      .WillOnce(Return(manifest_digest_region_t{payload_body_.data(),
                                                payload_body_.size()}));

  ::testing::InSequence seq;
  // 1. Cert0 ECDSA
  EXPECT_CALL(mock_owner_verify_,
              verify(kOwnershipKeyAlgEcdsaP256, _, _, nullptr, nullptr, 0,
                     nullptr, 0, nullptr, 0, _, _))
      .WillOnce(Invoke([&](uint32_t, const owner_keydata_t *key,
                           const ecdsa_p256_signature_t *,
                           const sigverify_spx_signature_t *, const void *,
                           size_t, const void *, size_t, const void *, size_t,
                           const hmac_digest_t *digest, uint32_t *exec) {
        EXPECT_EQ(std::memcmp(&key->ecdsa, &root_key_.data.hybrid.ecdsa,
                              sizeof(ecdsa_p256_public_key_t)),
                  0);
        EXPECT_EQ(std::memcmp(digest, &exp_d0, sizeof(*digest)), 0);
        *exec = kSigverifyFlashExec;
        return kErrorOk;
      }));
  // 2. Cert0 SPX Pure (exact 232 B preimage)
  EXPECT_CALL(mock_owner_verify_,
              verify(kOwnershipKeyAlgSpxPure, _, nullptr,
                     &spx_chain.entries[0].signature, nullptr, 0, nullptr, 0, _,
                     exp_p0.size(), _, _))
      .WillOnce(Invoke(
          [&](uint32_t, const owner_keydata_t *key,
              const ecdsa_p256_signature_t *, const sigverify_spx_signature_t *,
              const void *, size_t, const void *, size_t, const void *msg,
              size_t msg_len, const hmac_digest_t *, uint32_t *exec) {
            EXPECT_EQ(std::memcmp(&key->spx, &root_key_.data.hybrid.spx,
                                  sizeof(sigverify_spx_key_t)),
                      0);
            EXPECT_EQ(msg_len, exp_p0.size());
            EXPECT_EQ(std::memcmp(msg, exp_p0.data(), exp_p0.size()), 0);
            *exec = kSigverifyFlashExec;
            return kErrorOk;
          }));
  // 3. Cert1 ECDSA
  EXPECT_CALL(mock_owner_verify_,
              verify(kOwnershipKeyAlgEcdsaP256, _, _, nullptr, nullptr, 0,
                     nullptr, 0, nullptr, 0, _, _))
      .WillOnce(Invoke([&](uint32_t, const owner_keydata_t *key,
                           const ecdsa_p256_signature_t *,
                           const sigverify_spx_signature_t *, const void *,
                           size_t, const void *, size_t, const void *, size_t,
                           const hmac_digest_t *digest, uint32_t *exec) {
        EXPECT_EQ(std::memcmp(&key->ecdsa, &chain.certs[0].delegate_public_key,
                              sizeof(ecdsa_p256_public_key_t)),
                  0);
        EXPECT_EQ(std::memcmp(digest, &exp_d1, sizeof(*digest)), 0);
        *exec = kSigverifyFlashExec;
        return kErrorOk;
      }));
  // 4. Cert1 SPX Pure (exact 264 B preimage)
  EXPECT_CALL(mock_owner_verify_,
              verify(kOwnershipKeyAlgSpxPure, _, nullptr,
                     &spx_chain.entries[1].signature, nullptr, 0, nullptr, 0, _,
                     exp_p1.size(), _, _))
      .WillOnce(Invoke(
          [&](uint32_t, const owner_keydata_t *key,
              const ecdsa_p256_signature_t *, const sigverify_spx_signature_t *,
              const void *, size_t, const void *, size_t, const void *msg,
              size_t msg_len, const hmac_digest_t *, uint32_t *exec) {
            EXPECT_EQ(
                std::memcmp(&key->spx, &spx_chain.entries[0].delegate_spx_key,
                            sizeof(sigverify_spx_key_t)),
                0);
            EXPECT_EQ(msg_len, exp_p1.size());
            EXPECT_EQ(std::memcmp(msg, exp_p1.data(), exp_p1.size()), 0);
            *exec = kSigverifyFlashExec;
            return kErrorOk;
          }));
  // 5. Payload ECDSA
  EXPECT_CALL(mock_owner_verify_,
              verify(kOwnershipKeyAlgEcdsaP256, _, &manifest_.ecdsa_signature,
                     nullptr, nullptr, 0, nullptr, 0, nullptr, 0, _, _))
      .WillOnce(
          DoAll(SetArgPointee<11>(kSigverifyFlashExec), Return(kErrorOk)));
  // 6. Payload SPX Pure
  EXPECT_CALL(
      mock_owner_verify_,
      verify(kOwnershipKeyAlgSpxPure, _, nullptr, &payload_spx_sig.signature, _,
             sizeof(manifest_usage_constraints_t), nullptr, 0,
             payload_body_.data(), payload_body_.size(), _, _))
      .WillOnce(Invoke([&](uint32_t, const owner_keydata_t *key,
                           const ecdsa_p256_signature_t *,
                           const sigverify_spx_signature_t *, const void *,
                           size_t, const void *, size_t, const void *, size_t,
                           const hmac_digest_t *, uint32_t *exec) {
        EXPECT_EQ(std::memcmp(&key->spx, &spx_chain.entries[1].delegate_spx_key,
                              sizeof(sigverify_spx_key_t)),
                  0);
        *exec = kSigverifyFlashExec;
        return kErrorOk;
      }));

  uint32_t flash_exec = 0;
  size_t verify_key = 99;
  uint32_t isfb_count = 0;
  rom_ext_delegation_info_t dlg_info{};
  EXPECT_EQ(rom_ext_verify(&manifest_, 'A', &boot_data_, &flash_exec, &keyring_,
                           &verify_key, &owner_config_, &isfb_count, &dlg_info),
            kErrorOk);
  EXPECT_EQ(flash_exec, kSigverifyFlashExec);
  EXPECT_EQ(dlg_info.is_delegated, kHardenedBoolTrue);
  EXPECT_EQ(dlg_info.depth, 2u);
}

// C6-V3: Tier-1 Hybrid SPX Prehash passes kOwnershipKeyAlgSpxPrehash + OTBN-LE
// cert_digest (which owner_verify reverses to BE) covering delegate_spx_key.
TEST_F(RomExtVerifyTest, Tier1HybridSpxPrehashPasses) {
  HookSoftwareSha256();
  ConfigureHybridRoot(kOwnershipKeyAlgHybridSpxPrehash);

  uint32_t root_hybrid_id =
      sigverify_ecdsa_p256_key_id_get(&root_key_.data.hybrid.ecdsa) ^
      sigverify_spx_key_id_get(&root_key_.data.hybrid.spx);

  PackedSpxChain spx_chain{};
  spx_chain.cert_count = 1;
  spx_chain.entries[0].delegate_spx_key = MakeSpxKey(0x31000000u);
  spx_chain.entries[0].signature = MakeSpxSig(0x41000000u);

  PackedChain chain{};
  chain.cert_count = 1;
  chain.certs[0] =
      MakeValidCert(kCertTypeLeaf, root_hybrid_id,
                    kOwnershipKeyAlgHybridSpxPrehash, 0x30000000u, 0x40000000u);

  manifest_ext_spx_signature_t payload_spx_sig{};
  payload_spx_sig.signature = MakeSpxSig(0x71000000u);

  hmac_digest_t exp_d0 = SoftwareSha256::Hash(
      ReferenceCertPreimage(chain.certs[0], nullptr,
                            &spx_chain.entries[0].delegate_spx_key),
      /*big_endian=*/false);

  EXPECT_CALL(mock_manifest_, DelegationChain(&manifest_, _, _))
      .WillOnce(DoAll(SetArgPointee<1>(chain.as_chain()),
                      SetArgPointee<2>(spx_chain.as_chain()),
                      Return(kErrorOk)));
  EXPECT_CALL(mock_manifest_, SpxSignature(&manifest_, _))
      .WillOnce(DoAll(SetArgPointee<1>(&payload_spx_sig), Return(kErrorOk)));
  EXPECT_CALL(mock_rnd_, Uint32()).WillOnce(Return(0u));
  ExpectHwUsageConstraintsReads();
  EXPECT_CALL(mock_manifest_, DigestRegion(&manifest_))
      .WillOnce(Return(manifest_digest_region_t{payload_body_.data(),
                                                payload_body_.size()}));

  ::testing::InSequence seq;
  // Cert0 ECDSA
  EXPECT_CALL(mock_owner_verify_, verify(kOwnershipKeyAlgEcdsaP256, _, _,
                                         nullptr, _, _, _, _, _, _, _, _))
      .WillOnce(
          DoAll(SetArgPointee<11>(kSigverifyFlashExec), Return(kErrorOk)));
  // Cert0 SPX Prehash (verifies digest matches exp_d0 covering
  // delegate_spx_key)
  EXPECT_CALL(mock_owner_verify_,
              verify(kOwnershipKeyAlgSpxPrehash, _, nullptr,
                     &spx_chain.entries[0].signature, nullptr, 0, nullptr, 0,
                     nullptr, 0, _, _))
      .WillOnce(Invoke([&](uint32_t, const owner_keydata_t *,
                           const ecdsa_p256_signature_t *,
                           const sigverify_spx_signature_t *, const void *,
                           size_t, const void *, size_t, const void *, size_t,
                           const hmac_digest_t *digest, uint32_t *exec) {
        EXPECT_EQ(std::memcmp(digest, &exp_d0, sizeof(*digest)), 0);
        *exec = kSigverifyFlashExec;
        return kErrorOk;
      }));
  // Payload ECDSA
  EXPECT_CALL(mock_owner_verify_, verify(kOwnershipKeyAlgEcdsaP256, _, _,
                                         nullptr, _, _, _, _, _, _, _, _))
      .WillOnce(
          DoAll(SetArgPointee<11>(kSigverifyFlashExec), Return(kErrorOk)));
  // Payload SPX Prehash
  EXPECT_CALL(mock_owner_verify_,
              verify(kOwnershipKeyAlgSpxPrehash, _, nullptr,
                     &payload_spx_sig.signature, _, _, _, _, _, _, _, _))
      .WillOnce(
          DoAll(SetArgPointee<11>(kSigverifyFlashExec), Return(kErrorOk)));

  uint32_t flash_exec = 0;
  size_t verify_key = 99;
  uint32_t isfb_count = 0;
  EXPECT_EQ(rom_ext_verify(&manifest_, 'A', &boot_data_, &flash_exec, &keyring_,
                           &verify_key, &owner_config_, &isfb_count, nullptr),
            kErrorOk);
  EXPECT_EQ(flash_exec, kSigverifyFlashExec);
}

// C6-V3: All 6 single-signature failure points at Depth 2 Hybrid SPX fail
// closed with `*flash_exec == 0` (including faulted share value even if error
// code is faulted to kErrorOk!).
TEST_F(RomExtVerifyTest, Tier2HybridSpxAllSixSingleSignatureFailuresReject) {
  HookSoftwareSha256();
  ConfigureHybridRoot(kOwnershipKeyAlgHybridSpxPrehash);

  uint32_t root_hybrid_id =
      sigverify_ecdsa_p256_key_id_get(&root_key_.data.hybrid.ecdsa) ^
      sigverify_spx_key_id_get(&root_key_.data.hybrid.spx);

  PackedSpxChain spx_chain{};
  spx_chain.cert_count = 2;
  spx_chain.entries[0].delegate_spx_key = MakeSpxKey(0x31000000u);
  spx_chain.entries[0].signature = MakeSpxSig(0x41000000u);
  spx_chain.entries[1].delegate_spx_key = MakeSpxKey(0x51000000u);
  spx_chain.entries[1].signature = MakeSpxSig(0x61000000u);

  PackedChain chain{};
  chain.cert_count = 2;
  chain.certs[0] =
      MakeValidCert(kCertTypeIntermediate, root_hybrid_id,
                    kOwnershipKeyAlgHybridSpxPrehash, 0x30000000u, 0x40000000u);
  uint32_t t1_hybrid_id =
      sigverify_ecdsa_p256_key_id_get(&chain.certs[0].delegate_public_key) ^
      sigverify_spx_key_id_get(&spx_chain.entries[0].delegate_spx_key);
  chain.certs[1] =
      MakeValidCert(kCertTypeLeaf, t1_hybrid_id,
                    kOwnershipKeyAlgHybridSpxPrehash, 0x50000000u, 0x60000000u);

  manifest_ext_spx_signature_t payload_spx_sig{};
  payload_spx_sig.signature = MakeSpxSig(0x71000000u);

  struct FailCase {
    int fail_step;  // 0..5
    rom_error_t mock_err;
    uint32_t mock_exec;
    rom_error_t expected_err;
  };
  const FailCase cases[] = {
      {0, kErrorSigverifyBadEcdsaSignature, 0u, kErrorDelegationBadSignature},
      {1, kErrorSigverifyBadSpxSignature, 0u, kErrorDelegationBadSignature},
      {2, kErrorSigverifyBadEcdsaSignature, 0u, kErrorDelegationBadSignature},
      {3, kErrorSigverifyBadSpxSignature, 0u, kErrorDelegationBadSignature},
      {4, kErrorSigverifyBadEcdsaSignature, 0u,
       kErrorSigverifyBadEcdsaSignature},
      {5, kErrorSigverifyBadSpxSignature, 0u, kErrorSigverifyBadSpxSignature},
      // Faulted share with kErrorOk still fails closed!
      {2, kErrorOk, kSigverifyFlashExec ^ 1u, kErrorDelegationBadSignature},
      {5, kErrorOk, kSigverifyFlashExec ^ 1u, kErrorSigverifyBadSpxSignature},
  };

  for (const auto &tc : cases) {
    EXPECT_CALL(mock_manifest_, DelegationChain(&manifest_, _, _))
        .WillOnce(DoAll(SetArgPointee<1>(chain.as_chain()),
                        SetArgPointee<2>(spx_chain.as_chain()),
                        Return(kErrorOk)));
    EXPECT_CALL(mock_manifest_, SpxSignature(&manifest_, _))
        .WillOnce(DoAll(SetArgPointee<1>(&payload_spx_sig), Return(kErrorOk)));
    if (tc.fail_step >= 4) {
      EXPECT_CALL(mock_rnd_, Uint32()).WillOnce(Return(0u));
      ExpectHwUsageConstraintsReads();
      EXPECT_CALL(mock_manifest_, DigestRegion(&manifest_))
          .WillOnce(Return(manifest_digest_region_t{payload_body_.data(),
                                                    payload_body_.size()}));
    }

    int call_idx = 0;
    EXPECT_CALL(mock_owner_verify_, verify(_, _, _, _, _, _, _, _, _, _, _, _))
        .Times(tc.fail_step + 1)
        .WillRepeatedly(
            Invoke([&](uint32_t, const owner_keydata_t *,
                       const ecdsa_p256_signature_t *,
                       const sigverify_spx_signature_t *, const void *, size_t,
                       const void *, size_t, const void *, size_t,
                       const hmac_digest_t *, uint32_t *exec) {
              if (call_idx++ == tc.fail_step) {
                *exec = tc.mock_exec;
                return tc.mock_err;
              }
              *exec = kSigverifyFlashExec;
              return kErrorOk;
            }));

    uint32_t flash_exec = kSigverifyFlashExec;
    size_t verify_key = 0;
    uint32_t isfb_count = 0;
    EXPECT_EQ(
        rom_ext_verify(&manifest_, 'A', &boot_data_, &flash_exec, &keyring_,
                       &verify_key, &owner_config_, &isfb_count, nullptr),
        tc.expected_err)
        << "fail_step=" << tc.fail_step;
    EXPECT_EQ(flash_exec, 0u);
    ::testing::Mock::VerifyAndClearExpectations(&mock_owner_verify_);
  }
}

// C6-V3: Hybrid algorithm downgrade, missing DLGS, mismatched DLGS cert_count,
// missing entries[1], ECDSA Root + DLGS, and unsupported Root alg all fail.
TEST_F(RomExtVerifyTest, HybridSpxPolicyAndExtensionFailures) {
  uint32_t flash_exec = 0;
  size_t verify_key = 0;
  uint32_t isfb_count = 0;

  // 1. ECDSA Root with non-null DLGS -> BadAlgorithm.
  PackedChain chain{};
  chain.cert_count = 1;
  chain.certs[0] = MakeValidCert(
      kCertTypeLeaf, sigverify_ecdsa_p256_key_id_get(&root_key_.data.ecdsa),
      kOwnershipKeyAlgEcdsaP256, 0x30000000u, 0x40000000u);
  PackedSpxChain spx_chain{};
  spx_chain.cert_count = 1;
  EXPECT_CALL(mock_manifest_, DelegationChain(&manifest_, _, _))
      .WillOnce(DoAll(SetArgPointee<1>(chain.as_chain()),
                      SetArgPointee<2>(spx_chain.as_chain()),
                      Return(kErrorOk)));
  EXPECT_EQ(rom_ext_verify(&manifest_, 'A', &boot_data_, &flash_exec, &keyring_,
                           &verify_key, &owner_config_, &isfb_count, nullptr),
            kErrorDelegationBadAlgorithm);

  // 2. Hybrid Root + ECDSA-only cert downgrade -> BadAlgorithm.
  ConfigureHybridRoot(kOwnershipKeyAlgHybridSpxPure);
  uint32_t root_hybrid_id =
      sigverify_ecdsa_p256_key_id_get(&root_key_.data.hybrid.ecdsa) ^
      sigverify_spx_key_id_get(&root_key_.data.hybrid.spx);
  chain.certs[0].issuer_key_id = root_hybrid_id;
  chain.certs[0].delegate_key_alg = kOwnershipKeyAlgEcdsaP256;
  EXPECT_CALL(mock_manifest_, DelegationChain(&manifest_, _, _))
      .WillOnce(DoAll(SetArgPointee<1>(chain.as_chain()),
                      SetArgPointee<2>(nullptr), Return(kErrorOk)));
  EXPECT_EQ(rom_ext_verify(&manifest_, 'A', &boot_data_, &flash_exec, &keyring_,
                           &verify_key, &owner_config_, &isfb_count, nullptr),
            kErrorDelegationBadAlgorithm);

  // 3. Hybrid Pure Root + Hybrid Prehash cert -> BadAlgorithm.
  chain.certs[0].delegate_key_alg = kOwnershipKeyAlgHybridSpxPrehash;
  EXPECT_CALL(mock_manifest_, DelegationChain(&manifest_, _, _))
      .WillOnce(DoAll(SetArgPointee<1>(chain.as_chain()),
                      SetArgPointee<2>(spx_chain.as_chain()),
                      Return(kErrorOk)));
  EXPECT_EQ(rom_ext_verify(&manifest_, 'A', &boot_data_, &flash_exec, &keyring_,
                           &verify_key, &owner_config_, &isfb_count, nullptr),
            kErrorDelegationBadAlgorithm);

  // 4. Hybrid Root + missing DLGS -> ManifestBadExtension.
  chain.certs[0].delegate_key_alg = kOwnershipKeyAlgHybridSpxPure;
  EXPECT_CALL(mock_manifest_, DelegationChain(&manifest_, _, _))
      .WillOnce(DoAll(SetArgPointee<1>(chain.as_chain()),
                      SetArgPointee<2>(nullptr), Return(kErrorOk)));
  EXPECT_EQ(rom_ext_verify(&manifest_, 'A', &boot_data_, &flash_exec, &keyring_,
                           &verify_key, &owner_config_, &isfb_count, nullptr),
            kErrorManifestBadExtension);

  // 5. Hybrid Root + DLGS cert_count != DLGC cert_count -> BadDepth.
  spx_chain.cert_count = 2;
  EXPECT_CALL(mock_manifest_, DelegationChain(&manifest_, _, _))
      .WillOnce(DoAll(SetArgPointee<1>(chain.as_chain()),
                      SetArgPointee<2>(spx_chain.as_chain()),
                      Return(kErrorOk)));
  EXPECT_EQ(rom_ext_verify(&manifest_, 'A', &boot_data_, &flash_exec, &keyring_,
                           &verify_key, &owner_config_, &isfb_count, nullptr),
            kErrorDelegationBadDepth);

  // 6. Hybrid Root + missing payload entries[1] -> ManifestBadExtension.
  spx_chain.cert_count = 1;
  EXPECT_CALL(mock_manifest_, DelegationChain(&manifest_, _, _))
      .WillOnce(DoAll(SetArgPointee<1>(chain.as_chain()),
                      SetArgPointee<2>(spx_chain.as_chain()),
                      Return(kErrorOk)));
  EXPECT_CALL(mock_manifest_, SpxSignature(&manifest_, _))
      .WillOnce(Return(kErrorManifestBadExtension));
  EXPECT_EQ(rom_ext_verify(&manifest_, 'A', &boot_data_, &flash_exec, &keyring_,
                           &verify_key, &owner_config_, &isfb_count, nullptr),
            kErrorManifestBadExtension);

  // 7. Unsupported Root key_alg (e.g., SPX-only) -> BadAlgorithm.
  root_key_.key_alg = kOwnershipKeyAlgSpxPure;
  chain.certs[0].issuer_key_id = root_key_.data.id;
  EXPECT_CALL(mock_manifest_, DelegationChain(&manifest_, _, _))
      .WillOnce(DoAll(SetArgPointee<1>(chain.as_chain()),
                      SetArgPointee<2>(nullptr), Return(kErrorOk)));
  EXPECT_EQ(rom_ext_verify(&manifest_, 'A', &boot_data_, &flash_exec, &keyring_,
                           &verify_key, &owner_config_, &isfb_count, nullptr),
            kErrorDelegationBadAlgorithm);
}

// C6-V3: ISFB + Delegation combined passes and returns exact isfb_check_count.
TEST_F(RomExtVerifyTest, DelegatedWithIsfbCombinedPasses) {
  HookSoftwareSha256();
  owner_isfb_config_t isfb_cfg{};
  isfb_cfg.bank = 0;
  isfb_cfg.page = 5;  // kNvmInfoPageOwnerReserved0
  isfb_cfg.product_words = 4;
  owner_config_.isfb = &isfb_cfg;

  struct {
    manifest_ext_header_t header;
    uint32_t strike_mask[4];
    uint32_t product_expr_count;
    manifest_ext_product_expr_t product_expr[1];
  } ext_isfb{};
  ext_isfb.header.identifier = kManifestExtIdIsfb;
  ext_isfb.header.name = kManifestExtIdIsfb;
  ext_isfb.strike_mask[0] = 0x1u;
  ext_isfb.product_expr_count = 1;
  ext_isfb.product_expr[0].mask = 0xFFu;
  ext_isfb.product_expr[0].value = 0x42u;
  const auto *ext_isfb_ptr =
      reinterpret_cast<const manifest_ext_isfb_t *>(&ext_isfb);

  PackedChain chain{};
  chain.cert_count = 1;
  chain.certs[0] = MakeValidCert(
      kCertTypeLeaf, sigverify_ecdsa_p256_key_id_get(&root_key_.data.ecdsa),
      kOwnershipKeyAlgEcdsaP256, 0x30000000u, 0x40000000u);

  EXPECT_CALL(mock_manifest_, DelegationChain(&manifest_, _, _))
      .WillOnce(DoAll(SetArgPointee<1>(chain.as_chain()),
                      SetArgPointee<2>(nullptr), Return(kErrorOk)));
  EXPECT_CALL(mock_rnd_, Uint32()).WillOnce(Return(0u));
  ExpectHwUsageConstraintsReads();
  EXPECT_CALL(mock_manifest_, DigestRegion(&manifest_))
      .WillOnce(Return(manifest_digest_region_t{payload_body_.data(),
                                                payload_body_.size()}));
  EXPECT_CALL(mock_owner_verify_, verify(_, _, _, _, _, _, _, _, _, _, _, _))
      .Times(2)
      .WillRepeatedly(
          DoAll(SetArgPointee<11>(kSigverifyFlashExec), Return(kErrorOk)));
  EXPECT_CALL(mock_manifest_, Isfb(&manifest_, _))
      .WillOnce(DoAll(SetArgPointee<1>(ext_isfb_ptr), Return(kErrorOk)));

#if defined(USE_RRAM)
  uint32_t base_addr =
      kRramCtrlInfoPageOwnerReserved0.page_id * RRAM_CTRL_PARAM_BYTES_PER_PAGE;
  EXPECT_CALL(mock_rram_ctrl_, DataRead(base_addr, 128u, _))
      .WillOnce(Invoke([](uint32_t, uint32_t words, void *dst) {
        std::memset(dst, 0xFF, words * sizeof(uint32_t));
        return kErrorOk;
      }));
  EXPECT_CALL(mock_rram_ctrl_, DataRead(base_addr + 1024u, 256u, _))
      .WillOnce(Invoke([](uint32_t, uint32_t words, void *dst) {
        std::memset(dst, 0, words * sizeof(uint32_t));
        static_cast<uint32_t *>(dst)[0] = 0x12340042u;
        return kErrorOk;
      }));
#else
  EXPECT_CALL(mock_flash_ctrl_,
              InfoRead(&kFlashCtrlInfoPageOwnerReserved0, 0u, 128u, _))
      .WillOnce(Invoke([](const flash_ctrl_info_page_t *, uint32_t,
                          uint32_t words, void *dst) {
        std::memset(dst, 0xFF, words * sizeof(uint32_t));
        return kErrorOk;
      }));
  EXPECT_CALL(mock_flash_ctrl_,
              InfoRead(&kFlashCtrlInfoPageOwnerReserved0, 1024u, 256u, _))
      .WillOnce(Invoke([](const flash_ctrl_info_page_t *, uint32_t,
                          uint32_t words, void *dst) {
        std::memset(dst, 0, words * sizeof(uint32_t));
        static_cast<uint32_t *>(dst)[0] = 0x12340042u;
        return kErrorOk;
      }));
#endif

  uint32_t flash_exec = 0;
  size_t verify_key = 99;
  uint32_t isfb_count = 0;
  EXPECT_EQ(rom_ext_verify(&manifest_, 'A', &boot_data_, &flash_exec, &keyring_,
                           &verify_key, &owner_config_, &isfb_count, nullptr),
            kErrorOk);
  EXPECT_EQ(flash_exec, kSigverifyFlashExec);
  EXPECT_EQ(isfb_count, isfb_expected_count_get(ext_isfb_ptr));
}

// C6-V4: Zero empty-signature bypasses in ALL 5 lifecycle states.
TEST_F(RomExtVerifyTest, EmptyCertSignatureAlwaysRejectedInAllLcStates) {
  HookSoftwareSha256();
  EXPECT_CALL(mock_owner_verify_, verify(_, _, _, _, _, _, _, _, _, _, _, _))
      .Times(0);
  constexpr lifecycle_state_t kAllStates[] = {
      kLcStateTest, kLcStateDev, kLcStateProd, kLcStateProdEnd, kLcStateRma,
  };

  for (lifecycle_state_t lc : kAllStates) {
    PackedChain chain{};
    chain.cert_count = 1;
    chain.certs[0] = MakeValidCert(
        kCertTypeLeaf, sigverify_ecdsa_p256_key_id_get(&root_key_.data.ecdsa),
        kOwnershipKeyAlgEcdsaP256, 0x30000000u, 0x40000000u);
    chain.certs[0].constraints.usage_constraint |=
        1u << kManifestSelectorBitLifeCycleState;
    chain.certs[0].constraints.life_cycle_state = kDelegationLcStateMaskValid;
    // All-zero issuer_signature MUST be rejected in every LC state.
    std::memset(&chain.certs[0].issuer_signature, 0,
                sizeof(chain.certs[0].issuer_signature));

    EXPECT_CALL(mock_manifest_, DelegationChain(&manifest_, _, _))
        .WillOnce(DoAll(SetArgPointee<1>(chain.as_chain()),
                        SetArgPointee<2>(nullptr), Return(kErrorOk)));
    EXPECT_CALL(mock_lifecycle_, State()).WillOnce(Return(lc));

    uint32_t flash_exec = kSigverifyFlashExec;
    size_t verify_key = 0;
    uint32_t isfb_count = 0;
    EXPECT_EQ(
        rom_ext_verify(&manifest_, 'A', &boot_data_, &flash_exec, &keyring_,
                       &verify_key, &owner_config_, &isfb_count, nullptr),
        kErrorDelegationBadSignature)
        << "lc_state=0x" << std::hex << lc;
    EXPECT_EQ(flash_exec, 0u);
  }
}

// C6-V5: Bit 13 (allow_production_attestation == 0) leaves
// `boot_measurements.bl0` untouched (NO 0xDEADBEEF XOR mutation!) and derives
// exact domain-separated SHA-256 KATs + forces kOwnerAppDomainTest.
TEST_F(RomExtVerifyTest, Bit13SandboxedAttestationInputsAndUntouchedBl0) {
  HookSoftwareSha256();
  PackedChain chain{};
  chain.cert_count = 1;
  chain.certs[0] = MakeValidCert(
      kCertTypeLeaf, sigverify_ecdsa_p256_key_id_get(&root_key_.data.ecdsa),
      kOwnershipKeyAlgEcdsaP256, 0x30000000u, 0x40000000u);
  // Clear Bit 13 (`allow_production_attestation == 0`) while domain is Prod.
  chain.certs[0].constraints.usage_constraint = 0u;
  chain.certs[0].constraints.key_domain = kOwnerAppDomainProd;

  EXPECT_CALL(mock_manifest_, DelegationChain(&manifest_, _, _))
      .WillOnce(DoAll(SetArgPointee<1>(chain.as_chain()),
                      SetArgPointee<2>(nullptr), Return(kErrorOk)));
  EXPECT_CALL(mock_rnd_, Uint32()).WillOnce(Return(0u));
  ExpectHwUsageConstraintsReads();
  EXPECT_CALL(mock_manifest_, DigestRegion(&manifest_))
      .WillOnce(Return(manifest_digest_region_t{payload_body_.data(),
                                                payload_body_.size()}));
  EXPECT_CALL(mock_owner_verify_, verify(_, _, _, _, _, _, _, _, _, _, _, _))
      .Times(2)
      .WillRepeatedly(
          DoAll(SetArgPointee<11>(kSigverifyFlashExec), Return(kErrorOk)));

  uint32_t flash_exec = 0;
  size_t verify_key = 99;
  uint32_t isfb_count = 0;
  rom_ext_delegation_info_t dlg_info{};
  EXPECT_EQ(rom_ext_verify(&manifest_, 'A', &boot_data_, &flash_exec, &keyring_,
                           &verify_key, &owner_config_, &isfb_count, &dlg_info),
            kErrorOk);

  // Compute expected raw BL0 measurement and verify boot_measurements.bl0 was
  // NOT XOR-corrupted with 0xDEADBEEF.
  manifest_usage_constraints_t expected_uc{};
  std::memset(&expected_uc, 0xA5, sizeof(expected_uc));
  expected_uc.selector_bits = 0;
  std::vector<uint8_t> bl0_preimage(
      reinterpret_cast<const uint8_t *>(&expected_uc),
      reinterpret_cast<const uint8_t *>(&expected_uc) + sizeof(expected_uc));
  bl0_preimage.insert(bl0_preimage.end(), payload_body_.begin(),
                      payload_body_.end());
  hmac_digest_t expected_bl0 =
      SoftwareSha256::Hash(bl0_preimage, /*big_endian=*/false);
  EXPECT_EQ(std::memcmp(&boot_measurements.bl0, &expected_bl0,
                        sizeof(boot_measurements.bl0)),
            0);

  // Verify Bit 13 == 0 in LockedOwner derives exact domain-separated SHA-256
  // KATs and forces kOwnerAppDomainTest without mutating boot_measurements.bl0.
  static constexpr uint8_t kSealPrefix[32] = {
      'O', 'T', '-', 'D', 'L', 'G', '-', 'S', 'E', 'A', 'L',
      '-', 'R', 'E', 'S', 'T', 'R', 'I', 'C', 'T', 'E', 'D',
      '-', 'v', '1', 0,   0,   0,   0,   0,   0,   0,
  };
  static constexpr uint8_t kAttestPrefix[32] = {
      'O', 'T', '-', 'D', 'L', 'G', '-', 'A', 'T', 'T', 'E',
      'S', 'T', '-', 'R', 'E', 'S', 'T', 'R', 'I', 'C', 'T',
      'E', 'D', '-', 'v', '1', 0,   0,   0,   0,   0,
  };
  std::vector<uint8_t> seal_in(kSealPrefix, kSealPrefix + sizeof(kSealPrefix));
  const auto *div_bytes =
      reinterpret_cast<const uint8_t *>(dlg_info.raw_diversifier);
  seal_in.insert(seal_in.end(), div_bytes,
                 div_bytes + sizeof(dlg_info.raw_diversifier));
  hmac_digest_t expected_seal =
      SoftwareSha256::Hash(seal_in, /*big_endian=*/false);

  std::vector<uint8_t> attest_in(kAttestPrefix,
                                 kAttestPrefix + sizeof(kAttestPrefix));
  const auto *bl0_bytes =
      reinterpret_cast<const uint8_t *>(&boot_measurements.bl0);
  attest_in.insert(attest_in.end(), bl0_bytes,
                   bl0_bytes + sizeof(boot_measurements.bl0));
  hmac_digest_t expected_attest =
      SoftwareSha256::Hash(attest_in, /*big_endian=*/false);

  keymgr_dpe_binding_value_t sealing{};
  keymgr_dpe_binding_value_t attest{};
  owner_app_domain_t eff_domain = kOwnerAppDomainProd;
  rom_ext_delegation_attestation_inputs(&dlg_info, kOwnershipStateLockedOwner,
                                        &boot_measurements.bl0, &sealing,
                                        &attest, &eff_domain);
  EXPECT_EQ(std::memcmp(sealing.data, expected_seal.digest, sizeof(sealing)),
            0);
  EXPECT_EQ(std::memcmp(attest.data, expected_attest.digest, sizeof(attest)),
            0);
  EXPECT_EQ(eff_domain, kOwnerAppDomainTest);
  // boot_measurements.bl0 remains untouched!
  EXPECT_EQ(std::memcmp(&boot_measurements.bl0, &expected_bl0,
                        sizeof(boot_measurements.bl0)),
            0);

  // Verify Bit 13 == 0 in non-LockedOwner preserves 0x55 sealing guard.
  rom_ext_delegation_attestation_inputs(&dlg_info, kOwnershipStateUnlockedAny,
                                        &boot_measurements.bl0, &sealing,
                                        &attest, &eff_domain);
  keymgr_dpe_binding_value_t expected_55{};
  std::memset(&expected_55, 0x55, sizeof(expected_55));
  EXPECT_EQ(std::memcmp(sealing.data, expected_55.data, sizeof(sealing)), 0);
  EXPECT_EQ(std::memcmp(attest.data, expected_attest.digest, sizeof(attest)),
            0);
  EXPECT_EQ(eff_domain, kOwnerAppDomainTest);

  // Verify Bit 13 == 1 in LockedOwner passes raw_diversifier, untouched BL0,
  // and delegated key_domain directly.
  dlg_info.usage_constraint = 1u
                              << kDelegationUsageBitAllowProductionAttestation;
  rom_ext_delegation_attestation_inputs(&dlg_info, kOwnershipStateLockedOwner,
                                        &boot_measurements.bl0, &sealing,
                                        &attest, &eff_domain);
  EXPECT_EQ(
      std::memcmp(sealing.data, dlg_info.raw_diversifier, sizeof(sealing)), 0);
  EXPECT_EQ(std::memcmp(attest.data, &boot_measurements.bl0, sizeof(attest)),
            0);
  EXPECT_EQ(eff_domain, kOwnerAppDomainProd);
}

// C6-M2: Bad selector_bits keeps is_delegated == false for Direct Boot (so A/B
// fallback is preserved) and sets is_delegated == true when entries[8] or
// entries[9] is non-empty (so delegated attacks hard-halt).
TEST_F(RomExtVerifyTest, BadSelectorBitsSetsIsDelegatedOnlyWhenEntriesPresent) {
  manifest_.usage_constraints.selector_bits = 1u << 12;

  uint32_t flash_exec = kSigverifyFlashExec;
  size_t verify_key = 0;
  uint32_t isfb_count = 0;
  rom_ext_delegation_info_t dlg_info{};

  // Direct Boot (entries[8..9] zero): is_delegated stays false.
  EXPECT_EQ(rom_ext_verify(&manifest_, 'A', &boot_data_, &flash_exec, &keyring_,
                           &verify_key, &owner_config_, &isfb_count, &dlg_info),
            kErrorDelegationBadConstraint);
  EXPECT_EQ(flash_exec, 0u);
  EXPECT_EQ(dlg_info.is_delegated, kHardenedBoolFalse);

  // Delegated (entries[8] non-empty): is_delegated becomes true.
  manifest_.extensions.entries[kManifestExtTableIndexDelegationCert] = {
      kManifestExtIdDelegationCert, sizeof(manifest_t) + 0x100};
  EXPECT_EQ(rom_ext_verify(&manifest_, 'A', &boot_data_, &flash_exec, &keyring_,
                           &verify_key, &owner_config_, &isfb_count, &dlg_info),
            kErrorDelegationBadConstraint);
  EXPECT_EQ(flash_exec, 0u);
  EXPECT_EQ(dlg_info.is_delegated, kHardenedBoolTrue);

  // Delegated (entries[9] non-empty only): is_delegated becomes true.
  manifest_.extensions.entries[kManifestExtTableIndexDelegationCert] = {0, 0};
  manifest_.extensions.entries[kManifestExtTableIndexDelegationCertPq] = {
      0, sizeof(manifest_t) + 0x200};
  EXPECT_EQ(rom_ext_verify(&manifest_, 'A', &boot_data_, &flash_exec, &keyring_,
                           &verify_key, &owner_config_, &isfb_count, &dlg_info),
            kErrorDelegationBadConstraint);
  EXPECT_EQ(flash_exec, 0u);
  EXPECT_EQ(dlg_info.is_delegated, kHardenedBoolTrue);
}

}  // namespace
}  // namespace rom_ext_verify_unittest
