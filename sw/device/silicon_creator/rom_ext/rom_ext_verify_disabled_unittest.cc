// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include <cstring>

#include "gmock/gmock.h"
#include "gtest/gtest.h"
#include "sw/device/silicon_creator/lib/base/boot_measurements.h"
#include "sw/device/silicon_creator/lib/base/chip.h"
#include "sw/device/silicon_creator/lib/drivers/mock_hmac.h"
#include "sw/device/silicon_creator/lib/drivers/mock_lifecycle.h"
#include "sw/device/silicon_creator/lib/drivers/mock_otp.h"
#include "sw/device/silicon_creator/lib/drivers/mock_rnd.h"
#include "sw/device/silicon_creator/lib/mock_manifest.h"
#include "sw/device/silicon_creator/lib/ownership/datatypes.h"
#include "sw/device/silicon_creator/lib/ownership/mock_owner_verify.h"
#include "sw/device/silicon_creator/lib/sigverify/flash_exec.h"
#include "sw/device/silicon_creator/rom_ext/rom_ext_verify.h"
#include "sw/device/silicon_creator/testing/rom_test.h"

static_assert(OT_ROM_EXT_DELEGATION_ENABLE == 0,
              "rom_ext_verify_disabled_unittest must compile with "
              "OT_ROM_EXT_DELEGATION_ENABLE=0");

namespace rom_ext_verify_disabled_unittest {
namespace {

using ::testing::_;
using ::testing::DoAll;
using ::testing::Return;
using ::testing::SetArgPointee;

class RomExtVerifyDisabledTest : public rom_test::RomTest {
 protected:
  rom_test::MockManifest mock_manifest_;
  rom_test::MockHmac mock_hmac_;
  rom_test::MockLifecycle mock_lifecycle_;
  rom_test::MockOtp mock_otp_;
  rom_test::MockRnd mock_rnd_;
  rom_test::MockOwnerVerify mock_owner_verify_;

  boot_data_t boot_data_{};
  owner_config_t owner_config_{};
  owner_application_keyring_t keyring_{};
  owner_application_key_t root_key_{};
  manifest_t manifest_{};

  void SetUp() override {
    boot_data_.min_security_version_bl0 = 1;
    owner_config_.isfb =
        reinterpret_cast<const owner_isfb_config_t *>(kHardenedBoolFalse);

    root_key_.header.tag = kTlvTagApplicationKey;
    root_key_.header.length = kTlvLenApplicationKeyEcdsa;
    root_key_.key_alg = kOwnershipKeyAlgEcdsaP256;
    root_key_.key_domain = kOwnerAppDomainProd;
    for (size_t i = 0; i < 7; ++i) {
      root_key_.key_diversifier[i] = static_cast<uint32_t>(0x11110000u + i);
    }
    root_key_.data.ecdsa.x[0] = 0x12345678u;
    keyring_.length = 1;
    keyring_.key[0] = &root_key_;

    manifest_.identifier = CHIP_BL0_IDENTIFIER;
    manifest_.manifest_version.major = kManifestVersionMajor2;
    manifest_.length = sizeof(manifest_t) + 0x1000;
    manifest_.signed_region_end = sizeof(manifest_t) + 0x900;
    manifest_.code_start = sizeof(manifest_t);
    manifest_.code_end = sizeof(manifest_t) + 0x800;
    manifest_.entry_point = manifest_.code_start;
    manifest_.security_version = 1;
    manifest_.ecdsa_public_key.x[0] = root_key_.data.ecdsa.x[0];
    manifest_.ecdsa_signature.r[0] = 0x1u;
    manifest_.ecdsa_signature.s[0] = 0x2u;
  }
};

TEST_F(RomExtVerifyDisabledTest, DirectBootPassesWhenDelegationDisabled) {
  EXPECT_CALL(mock_manifest_, DelegationChain(_, _, _)).Times(0);
  EXPECT_CALL(mock_manifest_, SpxKey(&manifest_, _))
      .WillOnce(Return(kErrorManifestBadExtension));
  EXPECT_CALL(mock_manifest_, SpxSignature(&manifest_, _))
      .WillOnce(Return(kErrorManifestBadExtension));
  EXPECT_CALL(mock_rnd_, Uint32()).WillOnce(Return(0xAAu));
  EXPECT_CALL(mock_hmac_, sha256_init());
  EXPECT_CALL(mock_lifecycle_, DeviceId(_));
  EXPECT_CALL(mock_otp_, read32(_)).Times(2).WillRepeatedly(Return(0u));
  EXPECT_CALL(mock_lifecycle_, State()).WillOnce(Return(kLcStateProd));
  EXPECT_CALL(mock_hmac_, sha256_update(_, _));
  EXPECT_CALL(mock_manifest_, DigestRegion(&manifest_))
      .WillOnce(Return(manifest_digest_region_t{&manifest_, 16}));
  EXPECT_CALL(mock_hmac_, sha256_update(_, _));
  EXPECT_CALL(mock_hmac_, sha256_process());
  EXPECT_CALL(mock_hmac_, sha256_final(_));
  EXPECT_CALL(mock_owner_verify_,
              verify(kOwnershipKeyAlgEcdsaP256, &root_key_.data, _, nullptr, _,
                     _, nullptr, 0, _, _, _, _))
      .WillOnce(
          DoAll(SetArgPointee<11>(kSigverifyFlashExec), Return(kErrorOk)));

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

TEST_F(RomExtVerifyDisabledTest, DelegatedKeyRejectedAsDirectBootKeyNotFound) {
  // Delegated BL0 carries a delegate public key (not in Owner Keyring) plus
  // DLGC extension. With OT_ROM_EXT_DELEGATION_ENABLE=0, DLGC parsing is
  // stripped and Direct Boot rejects the unknown key cleanly.
  manifest_.ecdsa_public_key.x[0] = 0xDEADBEEFu;
  manifest_.extensions.entries[kManifestExtTableIndexDelegationCert] = {
      kManifestExtIdDelegationCert, sizeof(manifest_t) + 0x100};

  EXPECT_CALL(mock_manifest_, DelegationChain(_, _, _)).Times(0);
  EXPECT_CALL(mock_manifest_, SpxKey(&manifest_, _))
      .WillOnce(Return(kErrorManifestBadExtension));
  EXPECT_CALL(mock_manifest_, SpxSignature(&manifest_, _))
      .WillOnce(Return(kErrorManifestBadExtension));

  uint32_t flash_exec = kSigverifyFlashExec;
  size_t verify_key = 0;
  uint32_t isfb_count = 0;
  rom_ext_delegation_info_t dlg_info{};

  EXPECT_EQ(rom_ext_verify(&manifest_, 'A', &boot_data_, &flash_exec, &keyring_,
                           &verify_key, &owner_config_, &isfb_count, &dlg_info),
            kErrorOwnershipKeyNotFound);
  EXPECT_EQ(flash_exec, 0u);
  EXPECT_EQ(dlg_info.is_delegated, kHardenedBoolFalse);
}

TEST_F(RomExtVerifyDisabledTest, DelegatedSpoofedRootKeyRejectedByOwnerVerify) {
  // Even if a delegated manifest places the Root Key in the manifest header,
  // its delegate signature fails Direct Boot verification cleanly.
  manifest_.extensions.entries[kManifestExtTableIndexDelegationCert] = {
      kManifestExtIdDelegationCert, sizeof(manifest_t) + 0x100};

  EXPECT_CALL(mock_manifest_, DelegationChain(_, _, _)).Times(0);
  EXPECT_CALL(mock_manifest_, SpxKey(&manifest_, _))
      .WillOnce(Return(kErrorManifestBadExtension));
  EXPECT_CALL(mock_manifest_, SpxSignature(&manifest_, _))
      .WillOnce(Return(kErrorManifestBadExtension));
  EXPECT_CALL(mock_rnd_, Uint32()).WillOnce(Return(0x55u));
  EXPECT_CALL(mock_hmac_, sha256_init());
  EXPECT_CALL(mock_lifecycle_, DeviceId(_));
  EXPECT_CALL(mock_otp_, read32(_)).Times(2).WillRepeatedly(Return(0u));
  EXPECT_CALL(mock_lifecycle_, State()).WillOnce(Return(kLcStateProd));
  EXPECT_CALL(mock_hmac_, sha256_update(_, _));
  EXPECT_CALL(mock_manifest_, DigestRegion(&manifest_))
      .WillOnce(Return(manifest_digest_region_t{&manifest_, 16}));
  EXPECT_CALL(mock_hmac_, sha256_update(_, _));
  EXPECT_CALL(mock_hmac_, sha256_process());
  EXPECT_CALL(mock_hmac_, sha256_final(_));
  EXPECT_CALL(mock_owner_verify_,
              verify(kOwnershipKeyAlgEcdsaP256, &root_key_.data, _, nullptr, _,
                     _, nullptr, 0, _, _, _, _))
      .WillOnce(DoAll(SetArgPointee<11>(0u),
                      Return(kErrorSigverifyBadEcdsaSignature)));

  uint32_t flash_exec = kSigverifyFlashExec;
  size_t verify_key = 0;
  uint32_t isfb_count = 0;
  rom_ext_delegation_info_t dlg_info{};

  EXPECT_EQ(rom_ext_verify(&manifest_, 'A', &boot_data_, &flash_exec, &keyring_,
                           &verify_key, &owner_config_, &isfb_count, &dlg_info),
            kErrorSigverifyBadEcdsaSignature);
  EXPECT_EQ(flash_exec, 0u);
  EXPECT_EQ(dlg_info.is_delegated, kHardenedBoolFalse);
}

TEST_F(RomExtVerifyDisabledTest, AttestationInputsDirectBootWhenDisabled) {
  rom_ext_delegation_info_t dlg_info{};
  dlg_info.is_delegated = kHardenedBoolFalse;
  dlg_info.usage_constraint = kDelegationUsageConstraintCapMask;
  dlg_info.key_domain = kOwnerAppDomainProd;
  std::memcpy(dlg_info.raw_diversifier, root_key_.raw_diversifier,
              sizeof(dlg_info.raw_diversifier));

  keymgr_dpe_binding_value_t bl0_meas{};
  for (size_t i = 0; i < 8; ++i) {
    bl0_meas.data[i] = static_cast<uint32_t>(0xA0000000u + i);
  }

  keymgr_dpe_binding_value_t sealing{};
  keymgr_dpe_binding_value_t attest{};
  owner_app_domain_t domain = kOwnerAppDomainTest;
  rom_ext_delegation_attestation_inputs(&dlg_info, kOwnershipStateLockedOwner,
                                        &bl0_meas, &sealing, &attest, &domain);
  EXPECT_EQ(std::memcmp(sealing.data, root_key_.raw_diversifier,
                        sizeof(sealing.data)),
            0);
  EXPECT_EQ(std::memcmp(attest.data, bl0_meas.data, sizeof(attest.data)), 0);
  EXPECT_EQ(domain, kOwnerAppDomainProd);

  // Non-LockedOwner preserves 0x55 sealing guard.
  rom_ext_delegation_attestation_inputs(&dlg_info, kOwnershipStateUnlockedAny,
                                        &bl0_meas, &sealing, &attest, &domain);
  keymgr_dpe_binding_value_t expected_unlocked{};
  std::memset(&expected_unlocked, 0x55, sizeof(expected_unlocked));
  EXPECT_EQ(
      std::memcmp(sealing.data, expected_unlocked.data, sizeof(sealing.data)),
      0);
  EXPECT_EQ(domain, kOwnerAppDomainProd);
}

}  // namespace
}  // namespace rom_ext_verify_disabled_unittest
