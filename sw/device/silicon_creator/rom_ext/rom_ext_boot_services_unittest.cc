// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/silicon_creator/rom_ext/rom_ext_boot_services.h"

#include <cstring>

#include "gtest/gtest.h"
#include "sw/device/silicon_creator/lib/boot_svc/mock_boot_svc_header.h"
#include "sw/device/silicon_creator/lib/delegation.h"
#include "sw/device/silicon_creator/lib/drivers/mock_hmac.h"
#include "sw/device/silicon_creator/lib/drivers/mock_lifecycle.h"
#include "sw/device/silicon_creator/lib/drivers/mock_otp.h"
#include "sw/device/silicon_creator/lib/drivers/mock_rnd.h"
#include "sw/device/silicon_creator/lib/mock_boot_data.h"
#include "sw/device/silicon_creator/lib/mock_manifest.h"
#include "sw/device/silicon_creator/lib/nvm_ctrl.h"
#include "sw/device/silicon_creator/lib/ownership/datatypes.h"
#include "sw/device/silicon_creator/lib/ownership/mock_owner_verify.h"
#include "sw/device/silicon_creator/lib/ownership/mock_ownership_key.h"
#include "sw/device/silicon_creator/lib/ownership/owner_block.h"
#include "sw/device/silicon_creator/lib/ownership/ownership_activate.h"
#include "sw/device/silicon_creator/lib/sigverify/flash_exec.h"
#include "sw/device/silicon_creator/rom_ext/mock_rom_ext_boot_policy_ptrs.h"
#include "sw/device/silicon_creator/testing/rom_test.h"

#if defined(USE_RRAM)
#include "sw/device/silicon_creator/lib/drivers/mock_rram_ctrl.h"
#else
#include "sw/device/silicon_creator/lib/drivers/mock_flash_ctrl.h"
#endif

namespace boot_services_unittest {
namespace {
using ::testing::_;
using ::testing::DoAll;
using ::testing::Each;
using ::testing::Return;
using ::testing::SetArgPointee;

constexpr uint32_t kActivate =
    static_cast<uint32_t>(kBootSvcOwnershipActivateReqType);

constexpr uint32_t kUnlock =
    static_cast<uint32_t>(kBootSvcOwnershipUnlockReqType);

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

class RomExtBootServicesTest : public rom_test::RomTest {
 protected:
  boot_svc_msg_t boot_svc_msg{};
  boot_data_t boot_data{};
  boot_log_t boot_log{};
  lifecycle_state_t lc_state{};
  owner_application_keyring_t keyring{};
  size_t verify_key;
  owner_config_t owner_config{};
  uint32_t isfb_check_count;

  rom_test::MockHmac mock_hmac_;
  rom_test::MockRomExtBootPolicyPtrs rom_ext_boot_policy_ptrs_;
  rom_test::MockManifest mock_manifest_;
  rom_test::MockBootData mock_boot_data_;
  rom_test::MockRnd mock_rnd_;
  rom_test::MockLifecycle mock_lifecycle_;
  rom_test::MockOtp mock_otp_;
#if defined(USE_RRAM)
  rom_test::MockRramCtrl mock_rram_ctrl_;
#else
  rom_test::MockFlashCtrl mock_flash_ctrl_;
#endif
  rom_test::MockOwnerVerify mock_owner_verify_;
  rom_test::MockOwnershipKey mock_ownership_key_;
  rom_test::MockBootSvcHeader boot_svc_header_;

  owner_application_key_t default_key_{};
  manifest_t empty_manifest_{};

  void SetUp() override {
    owner_config.isfb =
        reinterpret_cast<const owner_isfb_config_t *>(kHardenedBoolFalse);
    default_key_.header.tag = kTlvTagApplicationKey;
    default_key_.header.length = sizeof(owner_application_key_t);
    default_key_.key_alg = kOwnershipKeyAlgEcdsaP256;
    default_key_.key_domain = kOwnerAppDomainProd;
    default_key_.data.ecdsa.x[0] = 0x11223344u;
    keyring.length = 1;
    keyring.key[0] = &default_key_;
  }

  manifest_t MakeValidBl0Manifest(uint32_t secver) {
    manifest_t m{};
    m.identifier = CHIP_BL0_IDENTIFIER;
    m.security_version = secver;
    m.max_key_version = secver;
    m.manifest_version.major = kManifestVersionMajor2;
    m.length = sizeof(manifest_t) + 0x1000;
    m.signed_region_end = sizeof(manifest_t) + 0x900;
    m.code_start = sizeof(manifest_t);
    m.code_end = sizeof(manifest_t) + 0x800;
    m.entry_point = 0x500;
    m.ecdsa_public_key.x[0] = default_key_.data.ecdsa.x[0];
    m.ecdsa_signature.r[0] = 0x1u;
    m.ecdsa_signature.s[0] = 0x2u;
    return m;
  }

  PackedChain MakeDelegatedLeafChain(uint32_t usage_constraint,
                                     uint32_t allowed_slots = 0x3u,
                                     uint32_t min_sv = 0,
                                     uint32_t max_sv = 10) {
    PackedChain chain{};
    chain.cert_count = 1;
    auto &cert = chain.certs[0];
    cert.cert_type = kCertTypeLeaf;
    cert.version = kDelegationCertVersion1;
    cert.issuer_key_id = default_key_.data.ecdsa.x[0];
    cert.delegate_key_alg = kOwnershipKeyAlgEcdsaP256;
    cert.delegate_public_key.x[0] = 0x55667788u;
    cert.constraints.target_identifier = CHIP_BL0_IDENTIFIER;
    cert.constraints.min_security_version = min_sv;
    cert.constraints.max_security_version = max_sv;
    cert.constraints.allowed_slots = allowed_slots;
    cert.constraints.usage_constraint = usage_constraint;
    cert.constraints.key_domain = kOwnerAppDomainProd;
    cert.issuer_signature.r[0] = 0xAu;
    cert.issuer_signature.s[0] = 0xBu;
    return chain;
  }

  void ExpectDirectSlotVerify(const manifest_t *manifest) {
    EXPECT_CALL(mock_manifest_, DelegationChain(manifest, _, _))
        .WillOnce(DoAll(SetArgPointee<1>(nullptr), SetArgPointee<2>(nullptr),
                        Return(kErrorOk)));
    EXPECT_CALL(mock_manifest_, SpxKey(manifest, _))
        .WillOnce(Return(kErrorManifestBadExtension));
    EXPECT_CALL(mock_manifest_, SpxSignature(manifest, _))
        .WillOnce(Return(kErrorManifestBadExtension));
    EXPECT_CALL(mock_rnd_, Uint32());
    EXPECT_CALL(mock_hmac_, sha256_init());
    EXPECT_CALL(mock_lifecycle_, DeviceId(_));
    EXPECT_CALL(mock_otp_, read32(_)).Times(2);
    EXPECT_CALL(mock_lifecycle_, State());
    EXPECT_CALL(mock_hmac_, sha256_update(_, _));
    EXPECT_CALL(mock_manifest_, DigestRegion(manifest));
    EXPECT_CALL(mock_hmac_, sha256_update(_, _));
    EXPECT_CALL(mock_hmac_, sha256_process());
    EXPECT_CALL(mock_hmac_, sha256_final(_));
    EXPECT_CALL(mock_owner_verify_, verify(_, _, _, _, _, _, _, _, _, _, _, _))
        .WillOnce(
            DoAll(SetArgPointee<11>(kSigverifyFlashExec), Return(kErrorOk)));
  }

  void ExpectDelegatedLeafSlotVerify(const manifest_t *manifest,
                                     const PackedChain *chain) {
    EXPECT_CALL(mock_manifest_, DelegationChain(manifest, _, _))
        .WillOnce(DoAll(SetArgPointee<1>(chain->as_chain()),
                        SetArgPointee<2>(nullptr), Return(kErrorOk)));
    // Cert0 digest compute + Cert0 ECDSA verify.
    EXPECT_CALL(mock_hmac_, sha256_configure(false));
    EXPECT_CALL(mock_hmac_, sha256_start());
    EXPECT_CALL(mock_hmac_, sha256_update(_, _)).Times(2);
    EXPECT_CALL(mock_hmac_, sha256_process());
    EXPECT_CALL(mock_hmac_, sha256_final(_));
    EXPECT_CALL(mock_owner_verify_, verify(_, _, _, _, _, _, _, _, _, _, _, _))
        .WillOnce(
            DoAll(SetArgPointee<11>(kSigverifyFlashExec), Return(kErrorOk)));
    // Payload digest compute + Payload ECDSA verify.
    EXPECT_CALL(mock_rnd_, Uint32());
    EXPECT_CALL(mock_hmac_, sha256_init());
    EXPECT_CALL(mock_lifecycle_, DeviceId(_));
    EXPECT_CALL(mock_otp_, read32(_)).Times(2);
    EXPECT_CALL(mock_lifecycle_, State());
    EXPECT_CALL(mock_hmac_, sha256_update(_, _));
    EXPECT_CALL(mock_manifest_, DigestRegion(manifest));
    EXPECT_CALL(mock_hmac_, sha256_update(_, _));
    EXPECT_CALL(mock_hmac_, sha256_process());
    EXPECT_CALL(mock_hmac_, sha256_final(_));
    EXPECT_CALL(mock_owner_verify_, verify(_, _, _, _, _, _, _, _, _, _, _, _))
        .WillOnce(
            DoAll(SetArgPointee<11>(kSigverifyFlashExec), Return(kErrorOk)));
  }

  void ExpectEmptySlots() {
    EXPECT_CALL(rom_ext_boot_policy_ptrs_, ManifestA)
        .WillOnce(Return(&empty_manifest_));
    EXPECT_CALL(rom_ext_boot_policy_ptrs_, ManifestB)
        .WillOnce(Return(&empty_manifest_));
  }

  void ExpectOwnerSlotsWrite() {
#if defined(USE_RRAM)
    rom_test::ExpectRramInfoErase(mock_rram_ctrl_, kRramCtrlInfoPageOwnerSlot1);
    EXPECT_CALL(
        mock_rram_ctrl_,
        DataWrite(kRramCtrlInfoPageOwnerSlot1.page_id *
                      RRAM_CTRL_PARAM_BYTES_PER_PAGE,
                  sizeof(owner_page[1]) / sizeof(uint32_t), &owner_page[1]))
        .WillOnce(Return(kErrorOk));
    rom_test::ExpectRramInfoErase(mock_rram_ctrl_, kRramCtrlInfoPageOwnerSlot0);
    EXPECT_CALL(
        mock_rram_ctrl_,
        DataWrite(kRramCtrlInfoPageOwnerSlot0.page_id *
                      RRAM_CTRL_PARAM_BYTES_PER_PAGE,
                  sizeof(owner_page[1]) / sizeof(uint32_t), &owner_page[1]))
        .WillOnce(Return(kErrorOk));
#else
    EXPECT_CALL(mock_flash_ctrl_, InfoErase(&kFlashCtrlInfoPageOwnerSlot1,
                                            kFlashCtrlEraseTypePage))
        .WillOnce(Return(kErrorOk));
    EXPECT_CALL(
        mock_flash_ctrl_,
        InfoWrite(&kFlashCtrlInfoPageOwnerSlot1, 0,
                  sizeof(owner_page[1]) / sizeof(uint32_t), &owner_page[1]))
        .WillOnce(Return(kErrorOk));
    EXPECT_CALL(mock_flash_ctrl_, InfoErase(&kFlashCtrlInfoPageOwnerSlot0,
                                            kFlashCtrlEraseTypePage))
        .WillOnce(Return(kErrorOk));
    EXPECT_CALL(
        mock_flash_ctrl_,
        InfoWrite(&kFlashCtrlInfoPageOwnerSlot0, 0,
                  sizeof(owner_page[1]) / sizeof(uint32_t), &owner_page[1]))
        .WillOnce(Return(kErrorOk));
#endif
  }

  void MakePage1StructValid() {
    owner_page[1].header.tag = kTlvTagOwner;
    owner_page[1].header.length = sizeof(owner_page[1]);
    owner_page[1].header.version = (struct_version_t){0, 0};
    owner_page[1].config_version = 0;
    owner_page[1].min_security_version_bl0 = UINT32_MAX;
    owner_page[1].lock_constraint = 0;
    memset(owner_page[1].device_id, 0x7e, sizeof(owner_page[1].device_id));
    memset(owner_page[1].data, 0x5a, sizeof(owner_page[1].data));
  }

  void MakePage1Valid(bool valid) {
    MakePage1StructValid();
    ownership_state_t state =
        static_cast<ownership_state_t>(boot_data.ownership_state);
    owner_page_valid[1] = kOwnerPageStatusSigned;
    uint32_t modifier = valid ? 0 : 1;

    switch (state) {
      case kOwnershipStateUnlockedEndorsed:
        // In UnlockedEndorsed, the hash of the owner key in page1 must be equal
        // to the value stored in boot_data.
      case kOwnershipStateUnlockedSelf:

        owner_page[1].owner_key = owner_page[0].owner_key;
        owner_page[1].owner_key.raw[0] += modifier;
        break;
      case kOwnershipStateUnlockedAny:
        // In UnlockedAny, there are no conditions that page1 must meet.
        break;
      case kOwnershipStateLockedOwner:
        owner_page_valid[1] = kOwnerPageStatusSealed;
        break;
      case kOwnershipStateRecovery:
        owner_page_valid[1] = kOwnerPageStatusInvalid;
        break;
    }
  }

  void SetupUnlockRequest() {
    boot_svc_msg.header.identifier = kBootSvcIdentifier;
    boot_svc_msg.header.type = kBootSvcOwnershipUnlockReqType;
    boot_svc_msg.header.digest = hmac_digest_t{0x1234};
    boot_svc_msg.header.length = sizeof(boot_svc_ownership_unlock_req_t);

    boot_svc_msg.ownership_unlock_req.din[0] = 0xdead;
    boot_svc_msg.ownership_unlock_req.din[1] = 0xbeef;
    boot_svc_msg.ownership_unlock_req.unlock_mode = kBootSvcUnlockAbort;

    boot_data.ownership_state = kOwnershipStateUnlockedAny;
    boot_data.nonce = {0x55555555, 0xAAAAAAAA};
    boot_svc_msg.ownership_unlock_req.nonce = boot_data.nonce;
    boot_svc_msg.ownership_unlock_req.signature = {
        {100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113,
         114, 115}};
  }

  void SetupActivateRequest() {
    boot_svc_msg.header.identifier = kBootSvcIdentifier;
    boot_svc_msg.header.type = kBootSvcOwnershipActivateReqType;
    boot_svc_msg.header.digest = hmac_digest_t{0x1234};
    boot_svc_msg.header.length = sizeof(boot_svc_ownership_activate_req_t);

    boot_svc_msg.ownership_activate_req.din[0] = 0xdead;
    boot_svc_msg.ownership_activate_req.din[1] = 0xbeef;
    boot_svc_msg.ownership_activate_req.erase_previous = 1;
    boot_svc_msg.ownership_activate_req.primary_bl0_slot = 0;
    boot_svc_msg.ownership_activate_req.nonce = {0x55555555, 0xAAAAAAAA};
    boot_svc_msg.ownership_activate_req.signature = {
        {100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113,
         114, 115}};

    boot_data.ownership_state = kOwnershipStateUnlockedEndorsed;
    boot_data.nonce = {0x55555555, 0xAAAAAAAA};

    owner_page[0].owner_key = {{1}};
    memset(boot_data.next_owner, 0, sizeof(boot_data.next_owner));
    boot_data.next_owner[0] = 0x5678;

    MakePage1Valid(true);
  }
};

TEST_F(RomExtBootServicesTest, BootSvcDefault) {
  EXPECT_EQ(
      boot_svc_handler(&boot_svc_msg, &boot_data, &boot_log, lc_state, &keyring,
                       &verify_key, &owner_config, &isfb_check_count),
      kErrorOk);

  EXPECT_EQ(boot_svc_msg.header.type, 0);
}

TEST_F(RomExtBootServicesTest, BootSvcEmpty) {
  boot_svc_msg.header.identifier = kBootSvcIdentifier;
  boot_svc_msg.header.type = kBootSvcEmptyReqType;
  boot_svc_msg.header.length = sizeof(boot_svc_empty_t);
  boot_svc_msg.header.digest = hmac_digest_t{0x1234};

  EXPECT_CALL(mock_hmac_, sha256)
      .WillOnce(SetArgPointee<2>(hmac_digest_t{0x1234}));

  EXPECT_CALL(mock_hmac_, sha256)
      .WillOnce(SetArgPointee<2>(hmac_digest_t{0x1234}));

  EXPECT_EQ(
      boot_svc_handler(&boot_svc_msg, &boot_data, &boot_log, lc_state, &keyring,
                       &verify_key, &owner_config, &isfb_check_count),
      kErrorOk);

  EXPECT_EQ(boot_svc_msg.empty.header.identifier, kBootSvcIdentifier);
  EXPECT_EQ(boot_svc_msg.empty.header.type, kBootSvcEmptyResType);

  EXPECT_THAT(boot_svc_msg.empty.payload, Each(0));
}

TEST_F(RomExtBootServicesTest, BootSvcEnterRescue) {
  boot_svc_msg.header.identifier = kBootSvcIdentifier;
  boot_svc_msg.header.type = kBootSvcEnterRescueReqType;
  boot_svc_msg.header.length = sizeof(boot_svc_enter_rescue_req_t);
  boot_svc_msg.header.digest = hmac_digest_t{0x1234};

  EXPECT_CALL(mock_hmac_, sha256)
      .WillOnce(SetArgPointee<2>(hmac_digest_t{0x1234}));

  EXPECT_CALL(mock_hmac_, sha256)
      .WillOnce(SetArgPointee<2>(hmac_digest_t{0x1234}));

  EXPECT_EQ(
      boot_svc_handler(&boot_svc_msg, &boot_data, &boot_log, lc_state, &keyring,
                       &verify_key, &owner_config, &isfb_check_count),
      kErrorOk);

  EXPECT_EQ(boot_svc_msg.enter_rescue_res.header.identifier,
            kBootSvcIdentifier);
  EXPECT_EQ(boot_svc_msg.enter_rescue_res.header.type,
            kBootSvcEnterRescueResType);

  EXPECT_EQ(boot_svc_msg.enter_rescue_res.status, kErrorOk);
}

TEST_F(RomExtBootServicesTest, BootSvcNextBl0Slot) {
  boot_svc_msg.header.identifier = kBootSvcIdentifier;
  boot_svc_msg.header.type = kBootSvcNextBl0SlotReqType;
  boot_svc_msg.header.length = sizeof(boot_svc_next_boot_bl0_slot_req_t);
  boot_svc_msg.header.digest = hmac_digest_t{0x1234};

  boot_svc_msg.next_boot_bl0_slot_req.primary_bl0_slot = kBootSlotA;

  boot_svc_msg.next_boot_bl0_slot_req.next_bl0_slot = kBootSlotB;

  boot_data.primary_bl0_slot = kBootSlotB;

  EXPECT_CALL(mock_hmac_, sha256)
      .WillOnce(SetArgPointee<2>(hmac_digest_t{0x1234}));

  EXPECT_CALL(mock_boot_data_, Write).WillOnce(Return(kErrorOk));

  EXPECT_CALL(mock_boot_data_, Read).WillOnce(Return(kErrorOk));

  EXPECT_CALL(mock_hmac_, sha256)
      .WillOnce(SetArgPointee<2>(hmac_digest_t{0x1234}));

  EXPECT_EQ(
      boot_svc_handler(&boot_svc_msg, &boot_data, &boot_log, lc_state, &keyring,
                       &verify_key, &owner_config, &isfb_check_count),
      kErrorOk);

  EXPECT_EQ(boot_svc_msg.next_boot_bl0_slot_res.header.identifier,
            kBootSvcIdentifier);
  EXPECT_EQ(boot_svc_msg.next_boot_bl0_slot_res.header.type,
            kBootSvcNextBl0SlotResType);

  EXPECT_EQ(boot_svc_msg.next_boot_bl0_slot_res.status, kErrorOk);
}

TEST_F(RomExtBootServicesTest, BootSvcMinBl0SecVerValid) {
  boot_svc_msg.header.identifier = kBootSvcIdentifier;
  boot_svc_msg.header.type = kBootSvcMinBl0SecVerReqType;
  boot_svc_msg.header.length = sizeof(boot_svc_min_bl0_sec_ver_req_t);
  boot_svc_msg.header.digest = hmac_digest_t{0x1234};
  boot_svc_msg.min_bl0_sec_ver_req.min_bl0_sec_ver = 2;
  boot_data.min_security_version_bl0 = 1;

  manifest_t manifest_a = MakeValidBl0Manifest(/*secver=*/2);
  manifest_t manifest_b = MakeValidBl0Manifest(/*secver=*/3);

  EXPECT_CALL(mock_hmac_, sha256)
      .WillOnce(SetArgPointee<2>(hmac_digest_t{0x1234}));
  EXPECT_CALL(rom_ext_boot_policy_ptrs_, ManifestA)
      .WillOnce(Return(&manifest_a));
  EXPECT_CALL(rom_ext_boot_policy_ptrs_, ManifestB)
      .WillOnce(Return(&manifest_b));

  ExpectDirectSlotVerify(&manifest_a);
  ExpectDirectSlotVerify(&manifest_b);

  EXPECT_CALL(mock_boot_data_, Write).WillOnce(Return(kErrorOk));
  EXPECT_CALL(mock_boot_data_, Read).WillOnce(Return(kErrorOk));
  EXPECT_CALL(mock_hmac_, sha256)
      .WillOnce(SetArgPointee<2>(hmac_digest_t{0x1234}));

  EXPECT_EQ(
      boot_svc_handler(&boot_svc_msg, &boot_data, &boot_log, lc_state, &keyring,
                       &verify_key, &owner_config, &isfb_check_count),
      kErrorOk);

  EXPECT_EQ(boot_svc_msg.min_bl0_sec_ver_res.header.identifier,
            kBootSvcIdentifier);
  EXPECT_EQ(boot_svc_msg.min_bl0_sec_ver_res.header.type,
            kBootSvcMinBl0SecVerResType);
  EXPECT_EQ(boot_svc_msg.min_bl0_sec_ver_res.status, kErrorOk);
}

TEST_F(RomExtBootServicesTest, BootSvcMinBl0SecVerInvalidLow) {
  boot_svc_msg.header.identifier = kBootSvcIdentifier;
  boot_svc_msg.header.type = kBootSvcMinBl0SecVerReqType;
  boot_svc_msg.header.length = sizeof(boot_svc_min_bl0_sec_ver_req_t);
  boot_svc_msg.header.digest = hmac_digest_t{0x1234};
  boot_svc_msg.min_bl0_sec_ver_req.min_bl0_sec_ver = 0;
  boot_data.min_security_version_bl0 = 1;

  EXPECT_CALL(mock_hmac_, sha256)
      .WillOnce(SetArgPointee<2>(hmac_digest_t{0x1234}));
  EXPECT_CALL(mock_hmac_, sha256)
      .WillOnce(SetArgPointee<2>(hmac_digest_t{0x1234}));

  EXPECT_EQ(
      boot_svc_handler(&boot_svc_msg, &boot_data, &boot_log, lc_state, &keyring,
                       &verify_key, &owner_config, &isfb_check_count),
      kErrorOk);

  EXPECT_EQ(boot_svc_msg.min_bl0_sec_ver_res.header.identifier,
            kBootSvcIdentifier);
  EXPECT_EQ(boot_svc_msg.min_bl0_sec_ver_res.header.type,
            kBootSvcMinBl0SecVerResType);
  EXPECT_EQ(boot_svc_msg.min_bl0_sec_ver_res.status, kErrorBootSvcBadSecVer);
}

TEST_F(RomExtBootServicesTest, BootSvcMinBl0SecVerInvalidHigh) {
  boot_svc_msg.header.identifier = kBootSvcIdentifier;
  boot_svc_msg.header.type = kBootSvcMinBl0SecVerReqType;
  boot_svc_msg.header.length = sizeof(boot_svc_min_bl0_sec_ver_req_t);
  boot_svc_msg.header.digest = hmac_digest_t{0x1234};
  boot_svc_msg.min_bl0_sec_ver_req.min_bl0_sec_ver = 3;
  boot_data.min_security_version_bl0 = 1;

  manifest_t manifest_a = MakeValidBl0Manifest(/*secver=*/2);
  manifest_t manifest_b = MakeValidBl0Manifest(/*secver=*/3);

  EXPECT_CALL(mock_hmac_, sha256)
      .WillOnce(SetArgPointee<2>(hmac_digest_t{0x1234}));
  EXPECT_CALL(rom_ext_boot_policy_ptrs_, ManifestA)
      .WillOnce(Return(&manifest_a));
  EXPECT_CALL(rom_ext_boot_policy_ptrs_, ManifestB)
      .WillOnce(Return(&manifest_b));

  ExpectDirectSlotVerify(&manifest_a);
  ExpectDirectSlotVerify(&manifest_b);

  EXPECT_CALL(mock_hmac_, sha256)
      .WillOnce(SetArgPointee<2>(hmac_digest_t{0x1234}));

  EXPECT_EQ(
      boot_svc_handler(&boot_svc_msg, &boot_data, &boot_log, lc_state, &keyring,
                       &verify_key, &owner_config, &isfb_check_count),
      kErrorOk);

  EXPECT_EQ(boot_svc_msg.min_bl0_sec_ver_res.header.identifier,
            kBootSvcIdentifier);
  EXPECT_EQ(boot_svc_msg.min_bl0_sec_ver_res.header.type,
            kBootSvcMinBl0SecVerResType);
  EXPECT_EQ(boot_svc_msg.min_bl0_sec_ver_res.status, kErrorBootSvcBadSecVer);
}

// C6-B1 (Bit 14 == 1): Delegated BL0 with allow_secver_ratchet == 1 succeeds.
TEST_F(RomExtBootServicesTest, BootSvcMinBl0SecVerDelegatedAllowed) {
  boot_svc_msg.header.identifier = kBootSvcIdentifier;
  boot_svc_msg.header.type = kBootSvcMinBl0SecVerReqType;
  boot_svc_msg.header.length = sizeof(boot_svc_min_bl0_sec_ver_req_t);
  boot_svc_msg.header.digest = hmac_digest_t{0x1234};
  boot_svc_msg.min_bl0_sec_ver_req.min_bl0_sec_ver = 2;
  boot_data.min_security_version_bl0 = 1;

  manifest_t manifest_a = MakeValidBl0Manifest(/*secver=*/2);
  manifest_t manifest_b = MakeValidBl0Manifest(/*secver=*/2);
  PackedChain chain =
      MakeDelegatedLeafChain(1u << kDelegationUsageBitAllowSecverRatchet);

  EXPECT_CALL(mock_hmac_, sha256)
      .WillOnce(SetArgPointee<2>(hmac_digest_t{0x1234}));
  EXPECT_CALL(rom_ext_boot_policy_ptrs_, ManifestA)
      .WillOnce(Return(&manifest_a));
  EXPECT_CALL(rom_ext_boot_policy_ptrs_, ManifestB)
      .WillOnce(Return(&manifest_b));

  ExpectDelegatedLeafSlotVerify(&manifest_a, &chain);
  ExpectDelegatedLeafSlotVerify(&manifest_b, &chain);

  EXPECT_CALL(mock_boot_data_, Write).WillOnce(Return(kErrorOk));
  EXPECT_CALL(mock_boot_data_, Read).WillOnce(Return(kErrorOk));
  EXPECT_CALL(mock_hmac_, sha256)
      .WillOnce(SetArgPointee<2>(hmac_digest_t{0x1234}));

  EXPECT_EQ(
      boot_svc_handler(&boot_svc_msg, &boot_data, &boot_log, lc_state, &keyring,
                       &verify_key, &owner_config, &isfb_check_count),
      kErrorOk);
  EXPECT_EQ(boot_svc_msg.min_bl0_sec_ver_res.status, kErrorOk);
  EXPECT_EQ(boot_svc_msg.min_bl0_sec_ver_res.min_bl0_sec_ver, 2u);
}

// C6-B1 (Bit 14 == 0 in Slot A): Denied with 0x0f444c07, boot_data_write NOT
// invoked.
TEST_F(RomExtBootServicesTest, BootSvcMinBl0SecVerDelegatedSlotADenied) {
  boot_svc_msg.header.identifier = kBootSvcIdentifier;
  boot_svc_msg.header.type = kBootSvcMinBl0SecVerReqType;
  boot_svc_msg.header.length = sizeof(boot_svc_min_bl0_sec_ver_req_t);
  boot_svc_msg.header.digest = hmac_digest_t{0x1234};
  boot_svc_msg.min_bl0_sec_ver_req.min_bl0_sec_ver = 2;
  boot_data.min_security_version_bl0 = 1;

  manifest_t manifest_a = MakeValidBl0Manifest(/*secver=*/2);
  manifest_t manifest_b = MakeValidBl0Manifest(/*secver=*/2);
  // Bit 14 cleared, other capabilities set.
  PackedChain chain_a =
      MakeDelegatedLeafChain(kDelegationUsageConstraintCapMask &
                             ~(1u << kDelegationUsageBitAllowSecverRatchet));

  EXPECT_CALL(mock_hmac_, sha256)
      .WillOnce(SetArgPointee<2>(hmac_digest_t{0x1234}));
  EXPECT_CALL(rom_ext_boot_policy_ptrs_, ManifestA)
      .WillOnce(Return(&manifest_a));
  EXPECT_CALL(rom_ext_boot_policy_ptrs_, ManifestB)
      .WillOnce(Return(&manifest_b));

  ExpectDelegatedLeafSlotVerify(&manifest_a, &chain_a);
  ExpectDirectSlotVerify(&manifest_b);

  EXPECT_CALL(mock_hmac_, sha256)
      .WillOnce(SetArgPointee<2>(hmac_digest_t{0x1234}));

  EXPECT_EQ(
      boot_svc_handler(&boot_svc_msg, &boot_data, &boot_log, lc_state, &keyring,
                       &verify_key, &owner_config, &isfb_check_count),
      kErrorOk);
  EXPECT_EQ(boot_svc_msg.min_bl0_sec_ver_res.status,
            kErrorDelegationSecverRatchetDenied);
  EXPECT_EQ(boot_svc_msg.min_bl0_sec_ver_res.status, 0x0f444c07u);
  EXPECT_EQ(boot_svc_msg.min_bl0_sec_ver_res.min_bl0_sec_ver, 1u);
}

// C6-B1 (Bit 14 == 0 in Slot B while Slot A is Direct Boot): Dual-slot bypass
// blocked with 0x0f444c07.
TEST_F(RomExtBootServicesTest,
       BootSvcMinBl0SecVerDelegatedSlotBDeniedDualSlotBypassBlocked) {
  boot_svc_msg.header.identifier = kBootSvcIdentifier;
  boot_svc_msg.header.type = kBootSvcMinBl0SecVerReqType;
  boot_svc_msg.header.length = sizeof(boot_svc_min_bl0_sec_ver_req_t);
  boot_svc_msg.header.digest = hmac_digest_t{0x1234};
  boot_svc_msg.min_bl0_sec_ver_req.min_bl0_sec_ver = 2;
  boot_data.min_security_version_bl0 = 1;

  manifest_t manifest_a = MakeValidBl0Manifest(/*secver=*/2);
  manifest_t manifest_b = MakeValidBl0Manifest(/*secver=*/2);
  PackedChain chain_b = MakeDelegatedLeafChain(/*usage_constraint=*/0u);

  EXPECT_CALL(mock_hmac_, sha256)
      .WillOnce(SetArgPointee<2>(hmac_digest_t{0x1234}));
  EXPECT_CALL(rom_ext_boot_policy_ptrs_, ManifestA)
      .WillOnce(Return(&manifest_a));
  EXPECT_CALL(rom_ext_boot_policy_ptrs_, ManifestB)
      .WillOnce(Return(&manifest_b));

  ExpectDirectSlotVerify(&manifest_a);
  ExpectDelegatedLeafSlotVerify(&manifest_b, &chain_b);

  EXPECT_CALL(mock_hmac_, sha256)
      .WillOnce(SetArgPointee<2>(hmac_digest_t{0x1234}));

  EXPECT_EQ(
      boot_svc_handler(&boot_svc_msg, &boot_data, &boot_log, lc_state, &keyring,
                       &verify_key, &owner_config, &isfb_check_count),
      kErrorOk);
  EXPECT_EQ(boot_svc_msg.min_bl0_sec_ver_res.status,
            kErrorDelegationSecverRatchetDenied);
  EXPECT_EQ(boot_svc_msg.min_bl0_sec_ver_res.min_bl0_sec_ver, 1u);
}

// Verify slot_id 'A' / 'B' (NOT 0!) is passed to rom_ext_verify() so
// allowed_slots is enforced during boot_svc verification.
TEST_F(RomExtBootServicesTest, BootSvcMinBl0SecVerRespectsAllowedSlots) {
  boot_svc_msg.header.identifier = kBootSvcIdentifier;
  boot_svc_msg.header.type = kBootSvcMinBl0SecVerReqType;
  boot_svc_msg.header.length = sizeof(boot_svc_min_bl0_sec_ver_req_t);
  boot_svc_msg.header.digest = hmac_digest_t{0x1234};
  boot_svc_msg.min_bl0_sec_ver_req.min_bl0_sec_ver = 2;
  boot_data.min_security_version_bl0 = 1;

  // Slot A holds a Slot-B-only delegated cert (Bit 14 == 0) so Slot A fails
  // `kErrorDelegationBadSlot` and is treated as invalid; Slot B holds a valid
  // Slot-B-only delegated cert with Bit 14 == 1 at secver 2.
  manifest_t manifest_a = MakeValidBl0Manifest(/*secver=*/2);
  manifest_t manifest_b = MakeValidBl0Manifest(/*secver=*/2);
  PackedChain chain_a =
      MakeDelegatedLeafChain(/*usage_constraint=*/0u, /*allowed_slots=*/0x2u);
  PackedChain chain_b = MakeDelegatedLeafChain(
      1u << kDelegationUsageBitAllowSecverRatchet, /*allowed_slots=*/0x2u);

  EXPECT_CALL(mock_hmac_, sha256)
      .WillOnce(SetArgPointee<2>(hmac_digest_t{0x1234}));
  EXPECT_CALL(rom_ext_boot_policy_ptrs_, ManifestA)
      .WillOnce(Return(&manifest_a));
  EXPECT_CALL(rom_ext_boot_policy_ptrs_, ManifestB)
      .WillOnce(Return(&manifest_b));

  // Slot A fails at delegation_check_constraints with kErrorDelegationBadSlot.
  EXPECT_CALL(mock_manifest_, DelegationChain(&manifest_a, _, _))
      .WillOnce(DoAll(SetArgPointee<1>(chain_a.as_chain()),
                      SetArgPointee<2>(nullptr), Return(kErrorOk)));
  // Slot B passes with slot_id == 'B'.
  ExpectDelegatedLeafSlotVerify(&manifest_b, &chain_b);

  EXPECT_CALL(mock_boot_data_, Write).WillOnce(Return(kErrorOk));
  EXPECT_CALL(mock_boot_data_, Read).WillOnce(Return(kErrorOk));
  EXPECT_CALL(mock_hmac_, sha256)
      .WillOnce(SetArgPointee<2>(hmac_digest_t{0x1234}));

  EXPECT_EQ(
      boot_svc_handler(&boot_svc_msg, &boot_data, &boot_log, lc_state, &keyring,
                       &verify_key, &owner_config, &isfb_check_count),
      kErrorOk);
  EXPECT_EQ(boot_svc_msg.min_bl0_sec_ver_res.status, kErrorOk);
  EXPECT_EQ(boot_svc_msg.min_bl0_sec_ver_res.min_bl0_sec_ver, 2u);
}

// Empty flash (fresh provisioning / Rescue) remains allowed for Unlock.
TEST_F(RomExtBootServicesTest, BootSvcOwnershipUnlock) {
  SetupUnlockRequest();

  EXPECT_CALL(mock_hmac_, sha256)
      .WillOnce(SetArgPointee<2>(hmac_digest_t{0x1234}));
  ExpectEmptySlots();

  EXPECT_CALL(mock_ownership_key_,
              validate(0, static_cast<ownership_key_t>(kOwnershipKeyUnlock),
                       kUnlock, _, _, _, _, _))
      .WillOnce(DoAll(SetArgPointee<7>(kSigverifyFlashExec), Return(kErrorOk)));
  EXPECT_CALL(mock_lifecycle_, DeviceId(_))
      .WillOnce(SetArgPointee<0>((lifecycle_device_id_t){
          0,
          boot_svc_msg.ownership_unlock_req.din[0],
          boot_svc_msg.ownership_unlock_req.din[1],
      }));

  EXPECT_CALL(mock_rnd_, Uint32()).WillRepeatedly(Return(5));

  EXPECT_CALL(mock_hmac_, sha256)
      .WillOnce(SetArgPointee<2>(hmac_digest_t{0x1234}));

  EXPECT_EQ(
      boot_svc_handler(&boot_svc_msg, &boot_data, &boot_log, lc_state, &keyring,
                       &verify_key, &owner_config, &isfb_check_count),
      kErrorWriteBootdataThenReboot);

  EXPECT_EQ(boot_svc_msg.ownership_unlock_res.header.identifier,
            kBootSvcIdentifier);
  EXPECT_EQ(boot_svc_msg.ownership_unlock_res.header.type,
            kBootSvcOwnershipUnlockResType);
  EXPECT_EQ(boot_svc_msg.ownership_unlock_res.status, kErrorOk);
}

// C6-B2 (Bit 11 == 1): Delegated BL0 with allow_ownership_transfer == 1 is
// allowed for OwnershipUnlock.
TEST_F(RomExtBootServicesTest, BootSvcOwnershipUnlockDelegatedAllowed) {
  SetupUnlockRequest();
  manifest_t manifest_a = MakeValidBl0Manifest(/*secver=*/1);
  PackedChain chain_a =
      MakeDelegatedLeafChain(1u << kDelegationUsageBitAllowOwnershipTransfer);

  EXPECT_CALL(mock_hmac_, sha256)
      .WillOnce(SetArgPointee<2>(hmac_digest_t{0x1234}));
  EXPECT_CALL(rom_ext_boot_policy_ptrs_, ManifestA)
      .WillOnce(Return(&manifest_a));
  EXPECT_CALL(rom_ext_boot_policy_ptrs_, ManifestB)
      .WillOnce(Return(&empty_manifest_));
  ExpectDelegatedLeafSlotVerify(&manifest_a, &chain_a);

  EXPECT_CALL(mock_ownership_key_,
              validate(0, static_cast<ownership_key_t>(kOwnershipKeyUnlock),
                       kUnlock, _, _, _, _, _))
      .WillOnce(DoAll(SetArgPointee<7>(kSigverifyFlashExec), Return(kErrorOk)));
  EXPECT_CALL(mock_lifecycle_, DeviceId(_))
      .WillOnce(SetArgPointee<0>((lifecycle_device_id_t){
          0,
          boot_svc_msg.ownership_unlock_req.din[0],
          boot_svc_msg.ownership_unlock_req.din[1],
      }));
  EXPECT_CALL(mock_rnd_, Uint32()).WillRepeatedly(Return(5));
  EXPECT_CALL(mock_hmac_, sha256)
      .WillOnce(SetArgPointee<2>(hmac_digest_t{0x1234}));

  EXPECT_EQ(
      boot_svc_handler(&boot_svc_msg, &boot_data, &boot_log, lc_state, &keyring,
                       &verify_key, &owner_config, &isfb_check_count),
      kErrorWriteBootdataThenReboot);
  EXPECT_EQ(boot_svc_msg.ownership_unlock_res.status, kErrorOk);
}

// C6-B2 (Bit 11 == 0 in Slot A): OwnershipUnlock immediately denied with
// 0x0e444c07 without calling ownership_unlock_handler / ownership_key_validate.
TEST_F(RomExtBootServicesTest, BootSvcOwnershipUnlockDelegatedSlotADenied) {
  SetupUnlockRequest();
  manifest_t manifest_a = MakeValidBl0Manifest(/*secver=*/1);
  PackedChain chain_a = MakeDelegatedLeafChain(
      kDelegationUsageConstraintCapMask &
      ~(1u << kDelegationUsageBitAllowOwnershipTransfer));

  EXPECT_CALL(mock_hmac_, sha256)
      .WillOnce(SetArgPointee<2>(hmac_digest_t{0x1234}));
  EXPECT_CALL(rom_ext_boot_policy_ptrs_, ManifestA)
      .WillOnce(Return(&manifest_a));
  EXPECT_CALL(rom_ext_boot_policy_ptrs_, ManifestB)
      .WillOnce(Return(&empty_manifest_));
  ExpectDelegatedLeafSlotVerify(&manifest_a, &chain_a);
  EXPECT_CALL(mock_hmac_, sha256)
      .WillOnce(SetArgPointee<2>(hmac_digest_t{0x1234}));

  EXPECT_EQ(
      boot_svc_handler(&boot_svc_msg, &boot_data, &boot_log, lc_state, &keyring,
                       &verify_key, &owner_config, &isfb_check_count),
      kErrorOk);
  EXPECT_EQ(boot_svc_msg.ownership_unlock_res.header.type,
            kBootSvcOwnershipUnlockResType);
  EXPECT_EQ(boot_svc_msg.ownership_unlock_res.status,
            kErrorDelegationOwnershipTransferDenied);
  EXPECT_EQ(boot_svc_msg.ownership_unlock_res.status, 0x0e444c07u);
}

// C6-B2 (Bit 11 == 0 in Slot B while Slot A is Direct): Dual-slot bypass
// blocked for OwnershipUnlock with 0x0e444c07.
TEST_F(RomExtBootServicesTest,
       BootSvcOwnershipUnlockDelegatedSlotBDeniedDualSlotBypassBlocked) {
  SetupUnlockRequest();
  manifest_t manifest_a = MakeValidBl0Manifest(/*secver=*/1);
  manifest_t manifest_b = MakeValidBl0Manifest(/*secver=*/1);
  PackedChain chain_b = MakeDelegatedLeafChain(/*usage_constraint=*/0u);

  EXPECT_CALL(mock_hmac_, sha256)
      .WillOnce(SetArgPointee<2>(hmac_digest_t{0x1234}));
  EXPECT_CALL(rom_ext_boot_policy_ptrs_, ManifestA)
      .WillOnce(Return(&manifest_a));
  EXPECT_CALL(rom_ext_boot_policy_ptrs_, ManifestB)
      .WillOnce(Return(&manifest_b));
  ExpectDirectSlotVerify(&manifest_a);
  ExpectDelegatedLeafSlotVerify(&manifest_b, &chain_b);
  EXPECT_CALL(mock_hmac_, sha256)
      .WillOnce(SetArgPointee<2>(hmac_digest_t{0x1234}));

  EXPECT_EQ(
      boot_svc_handler(&boot_svc_msg, &boot_data, &boot_log, lc_state, &keyring,
                       &verify_key, &owner_config, &isfb_check_count),
      kErrorOk);
  EXPECT_EQ(boot_svc_msg.ownership_unlock_res.header.type,
            kBootSvcOwnershipUnlockResType);
  EXPECT_EQ(boot_svc_msg.ownership_unlock_res.status,
            kErrorDelegationOwnershipTransferDenied);
}

// Empty flash (fresh provisioning / Rescue) remains allowed for Activate.
TEST_F(RomExtBootServicesTest, BootSvcOwnershipActivate) {
  SetupActivateRequest();

  EXPECT_CALL(mock_hmac_, sha256)
      .WillOnce(SetArgPointee<2>(
          hmac_digest_t{boot_svc_msg.header.digest.digest[0]}));
  ExpectEmptySlots();

  // In UnlockedEndorsed, the hash of the owner key in page1 must be equal
  // to the value stored in boot_data.
  for (int i = 0; i < 2; ++i) {
    EXPECT_CALL(mock_hmac_, sha256_init());
    EXPECT_CALL(mock_hmac_, sha256_update(_, _));
    EXPECT_CALL(mock_hmac_, sha256_update(_, _));
    EXPECT_CALL(mock_hmac_, sha256_process());
    EXPECT_CALL(mock_hmac_, sha256_final(_))
        .WillOnce(SetArgPointee<0>((hmac_digest_t){{boot_data.next_owner[0]}}));
  }

  EXPECT_CALL(mock_ownership_key_,
              validate(1, kOwnershipKeyActivate, kActivate, _, _, _, _, _))
      .WillOnce(DoAll(SetArgPointee<7>(kSigverifyFlashExec), Return(kErrorOk)));

  EXPECT_CALL(mock_lifecycle_, DeviceId(_))
      .WillOnce(SetArgPointee<0>((lifecycle_device_id_t){
          0,
          boot_svc_msg.ownership_activate_req.din[0],
          boot_svc_msg.ownership_activate_req.din[1],
      }));

  // Once the new owner page is determined to be valid, the page will be sealed.
  EXPECT_CALL(mock_ownership_key_, seal_page(1));

  // The sealed page will be written into NVM owner slot 1 then slot 0.
  ExpectOwnerSlotsWrite();

  if (boot_data.ownership_state != kOwnershipStateUnlockedSelf) {
    EXPECT_CALL(mock_ownership_key_, secret_update(&boot_data))
        .WillOnce(Return(kErrorOk));
  }

  EXPECT_CALL(mock_rnd_, Uint32()).WillRepeatedly(Return(99));

  EXPECT_CALL(mock_hmac_, sha256)
      .WillOnce(SetArgPointee<2>(hmac_digest_t{0xdeadbeef}));

  EXPECT_EQ(
      boot_svc_handler(&boot_svc_msg, &boot_data, &boot_log, lc_state, &keyring,
                       &verify_key, &owner_config, &isfb_check_count),
      kErrorWriteBootdataThenReboot);

  EXPECT_EQ(boot_svc_msg.ownership_activate_res.header.identifier,
            kBootSvcIdentifier);
  EXPECT_EQ(boot_svc_msg.ownership_activate_res.header.type,
            kBootSvcOwnershipActivateResType);
  EXPECT_EQ(boot_svc_msg.ownership_activate_res.status, kErrorOk);
}

// C6-B2 (Bit 11 == 0 in Slot A): OwnershipActivate immediately denied with
// 0x0e444c07 without calling ownership_activate_handler.
TEST_F(RomExtBootServicesTest, BootSvcOwnershipActivateDelegatedSlotADenied) {
  SetupActivateRequest();
  manifest_t manifest_a = MakeValidBl0Manifest(/*secver=*/1);
  PackedChain chain_a = MakeDelegatedLeafChain(/*usage_constraint=*/0u);

  EXPECT_CALL(mock_hmac_, sha256)
      .WillOnce(SetArgPointee<2>(hmac_digest_t{0x1234}));
  EXPECT_CALL(rom_ext_boot_policy_ptrs_, ManifestA)
      .WillOnce(Return(&manifest_a));
  EXPECT_CALL(rom_ext_boot_policy_ptrs_, ManifestB)
      .WillOnce(Return(&empty_manifest_));
  ExpectDelegatedLeafSlotVerify(&manifest_a, &chain_a);
  EXPECT_CALL(mock_hmac_, sha256)
      .WillOnce(SetArgPointee<2>(hmac_digest_t{0x1234}));

  EXPECT_EQ(
      boot_svc_handler(&boot_svc_msg, &boot_data, &boot_log, lc_state, &keyring,
                       &verify_key, &owner_config, &isfb_check_count),
      kErrorOk);
  EXPECT_EQ(boot_svc_msg.ownership_activate_res.header.type,
            kBootSvcOwnershipActivateResType);
  EXPECT_EQ(boot_svc_msg.ownership_activate_res.status,
            kErrorDelegationOwnershipTransferDenied);
  EXPECT_EQ(boot_svc_msg.ownership_activate_res.status, 0x0e444c07u);
}

// C6-B2 (Bit 11 == 0 in Slot B while Slot A is Direct): Dual-slot bypass
// blocked for OwnershipActivate with 0x0e444c07.
TEST_F(RomExtBootServicesTest,
       BootSvcOwnershipActivateDelegatedSlotBDeniedDualSlotBypassBlocked) {
  SetupActivateRequest();
  manifest_t manifest_a = MakeValidBl0Manifest(/*secver=*/1);
  manifest_t manifest_b = MakeValidBl0Manifest(/*secver=*/1);
  PackedChain chain_b = MakeDelegatedLeafChain(/*usage_constraint=*/0u);

  EXPECT_CALL(mock_hmac_, sha256)
      .WillOnce(SetArgPointee<2>(hmac_digest_t{0x1234}));
  EXPECT_CALL(rom_ext_boot_policy_ptrs_, ManifestA)
      .WillOnce(Return(&manifest_a));
  EXPECT_CALL(rom_ext_boot_policy_ptrs_, ManifestB)
      .WillOnce(Return(&manifest_b));
  ExpectDirectSlotVerify(&manifest_a);
  ExpectDelegatedLeafSlotVerify(&manifest_b, &chain_b);
  EXPECT_CALL(mock_hmac_, sha256)
      .WillOnce(SetArgPointee<2>(hmac_digest_t{0x1234}));

  EXPECT_EQ(
      boot_svc_handler(&boot_svc_msg, &boot_data, &boot_log, lc_state, &keyring,
                       &verify_key, &owner_config, &isfb_check_count),
      kErrorOk);
  EXPECT_EQ(boot_svc_msg.ownership_activate_res.header.type,
            kBootSvcOwnershipActivateResType);
  EXPECT_EQ(boot_svc_msg.ownership_activate_res.status,
            kErrorDelegationOwnershipTransferDenied);
}

// C6-B2 (Bit 11 == 1): Delegated BL0 with allow_ownership_transfer == 1 is
// allowed for OwnershipActivate.
TEST_F(RomExtBootServicesTest, BootSvcOwnershipActivateDelegatedAllowed) {
  SetupActivateRequest();
  manifest_t manifest_a = MakeValidBl0Manifest(/*secver=*/1);
  PackedChain chain_a =
      MakeDelegatedLeafChain(1u << kDelegationUsageBitAllowOwnershipTransfer);

  EXPECT_CALL(mock_hmac_, sha256)
      .WillOnce(SetArgPointee<2>(
          hmac_digest_t{boot_svc_msg.header.digest.digest[0]}));
  EXPECT_CALL(rom_ext_boot_policy_ptrs_, ManifestA)
      .WillOnce(Return(&manifest_a));
  EXPECT_CALL(rom_ext_boot_policy_ptrs_, ManifestB)
      .WillOnce(Return(&empty_manifest_));
  ExpectDelegatedLeafSlotVerify(&manifest_a, &chain_a);

  for (int i = 0; i < 2; ++i) {
    EXPECT_CALL(mock_hmac_, sha256_init());
    EXPECT_CALL(mock_hmac_, sha256_update(_, _));
    EXPECT_CALL(mock_hmac_, sha256_update(_, _));
    EXPECT_CALL(mock_hmac_, sha256_process());
    EXPECT_CALL(mock_hmac_, sha256_final(_))
        .WillOnce(SetArgPointee<0>((hmac_digest_t){{boot_data.next_owner[0]}}));
  }
  EXPECT_CALL(mock_ownership_key_,
              validate(1, kOwnershipKeyActivate, kActivate, _, _, _, _, _))
      .WillOnce(DoAll(SetArgPointee<7>(kSigverifyFlashExec), Return(kErrorOk)));
  EXPECT_CALL(mock_lifecycle_, DeviceId(_))
      .WillOnce(SetArgPointee<0>((lifecycle_device_id_t){
          0,
          boot_svc_msg.ownership_activate_req.din[0],
          boot_svc_msg.ownership_activate_req.din[1],
      }));
  EXPECT_CALL(mock_ownership_key_, seal_page(1));
  ExpectOwnerSlotsWrite();
  EXPECT_CALL(mock_ownership_key_, secret_update(&boot_data))
      .WillOnce(Return(kErrorOk));
  EXPECT_CALL(mock_rnd_, Uint32()).WillRepeatedly(Return(99));
  EXPECT_CALL(mock_hmac_, sha256)
      .WillOnce(SetArgPointee<2>(hmac_digest_t{0xdeadbeef}));

  EXPECT_EQ(
      boot_svc_handler(&boot_svc_msg, &boot_data, &boot_log, lc_state, &keyring,
                       &verify_key, &owner_config, &isfb_check_count),
      kErrorWriteBootdataThenReboot);
  EXPECT_EQ(boot_svc_msg.ownership_activate_res.status, kErrorOk);
}

}  // namespace
}  // namespace boot_services_unittest
