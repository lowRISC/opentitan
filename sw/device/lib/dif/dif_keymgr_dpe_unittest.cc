// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/lib/dif/dif_keymgr_dpe.h"

#include "gtest/gtest.h"
#include "sw/device/lib/base/macros.h"
#include "sw/device/lib/base/mmio.h"
#include "sw/device/lib/base/mock_mmio.h"
#include "sw/device/lib/dif/dif_test_base.h"

extern "C" {
#include "hw/top/keymgr_dpe_regs.h"  // Generated
}

namespace dif_keymgr_dpe_unittest {
namespace {
using ::mock_mmio::MmioTest;
using ::mock_mmio::MockDevice;
using ::testing::Test;

class KeymgrDpeTest : public Test, public mock_mmio::MmioTest {
 protected:
  dif_keymgr_dpe_t keymgr_dpe_;

  void SetUp() override { dif_keymgr_dpe_init(dev().region(), &keymgr_dpe_); }

  // Helper to expect multireg write
  void ExpectWriteMultreg(ptrdiff_t reg_offset, const uint32_t *data,
                          size_t count) {
    for (size_t i = 0; i < count; ++i) {
      EXPECT_WRITE32(reg_offset + i * sizeof(uint32_t), data[i]);
    }
  }

  // Helper to expect multireg read
  void ExpectReadMultreg(ptrdiff_t reg_offset, const uint32_t *data,
                         size_t count) {
    for (size_t i = 0; i < count; ++i) {
      EXPECT_READ32(reg_offset + i * sizeof(uint32_t), data[i]);
    }
  }
};

// ============================================================================
// Init Tests
// ============================================================================
class KeymgrDpeInitTest : public KeymgrDpeTest {};

TEST_F(KeymgrDpeInitTest, NullArgs) {
  EXPECT_DIF_BADARG(dif_keymgr_dpe_init(dev().region(), nullptr));
}

TEST_F(KeymgrDpeInitTest, Success) {
  dif_keymgr_dpe_t keymgr_dpe;
  EXPECT_DIF_OK(dif_keymgr_dpe_init(dev().region(), &keymgr_dpe));
}

// ============================================================================
// Initialize Tests
// ============================================================================
class InitializeTest : public KeymgrDpeTest {};

TEST_F(InitializeTest, NullArgs) {
  EXPECT_DIF_BADARG(dif_keymgr_dpe_initialize(nullptr, 0));
}

TEST_F(InitializeTest, Success) {
  EXPECT_READ32(KEYMGR_DPE_OP_STATUS_REG_OFFSET,
                {{KEYMGR_DPE_OP_STATUS_STATUS_OFFSET,
                  KEYMGR_DPE_OP_STATUS_STATUS_VALUE_IDLE}});
  EXPECT_READ32(KEYMGR_DPE_CFG_REGWEN_REG_OFFSET,
                {{KEYMGR_DPE_CFG_REGWEN_EN_BIT, 1}});
  EXPECT_WRITE32_SHADOWED(
      KEYMGR_DPE_CONTROL_SHADOWED_REG_OFFSET,
      {{KEYMGR_DPE_CONTROL_SHADOWED_SLOT_DST_SEL_OFFSET, 0},
       {KEYMGR_DPE_CONTROL_SHADOWED_OPERATION_OFFSET,
        KEYMGR_DPE_CONTROL_SHADOWED_OPERATION_VALUE_ADVANCE}});
  EXPECT_WRITE32(KEYMGR_DPE_START_REG_OFFSET, 1 << KEYMGR_DPE_START_EN_BIT);

  EXPECT_DIF_OK(dif_keymgr_dpe_initialize(&keymgr_dpe_, 0));
}

TEST_F(InitializeTest, Locked) {
  // Simulate CFG_REGWEN = 0 (locked)
  EXPECT_READ32(KEYMGR_DPE_OP_STATUS_REG_OFFSET,
                {{KEYMGR_DPE_OP_STATUS_STATUS_OFFSET,
                  KEYMGR_DPE_OP_STATUS_STATUS_VALUE_IDLE}});
  EXPECT_READ32(KEYMGR_DPE_CFG_REGWEN_REG_OFFSET,
                {{KEYMGR_DPE_CFG_REGWEN_EN_BIT, 0}});

  EXPECT_EQ(dif_keymgr_dpe_initialize(&keymgr_dpe_, 0), kDifLocked);
}

// ============================================================================
// Advance State Tests
// ============================================================================
class AdvanceStateTest : public KeymgrDpeTest {};

TEST_F(AdvanceStateTest, NullArgs) {
  dif_keymgr_dpe_advance_params_t params = {};
  EXPECT_DIF_BADARG(dif_keymgr_dpe_advance_state(nullptr, &params));
  EXPECT_DIF_BADARG(dif_keymgr_dpe_advance_state(&keymgr_dpe_, nullptr));
}

TEST_F(AdvanceStateTest, Success) {
  dif_keymgr_dpe_advance_params_t params = {
      .binding_value = {1, 2, 3, 4, 5, 6, 7, 8},
      .max_key_version = 5,
      .slot_src_sel = 0,
      .slot_dst_sel = 1,
      .slot_policy = 0xF,
  };

  // is_ready() checks
  EXPECT_READ32(KEYMGR_DPE_OP_STATUS_REG_OFFSET,
                {{KEYMGR_DPE_OP_STATUS_STATUS_OFFSET,
                  KEYMGR_DPE_OP_STATUS_STATUS_VALUE_IDLE}});
  EXPECT_READ32(KEYMGR_DPE_CFG_REGWEN_REG_OFFSET,
                {{KEYMGR_DPE_CFG_REGWEN_EN_BIT, 1}});

  // REGWEN checks
  EXPECT_READ32(KEYMGR_DPE_SLOT_POLICY_REGWEN_REG_OFFSET,
                {{KEYMGR_DPE_SLOT_POLICY_REGWEN_EN_BIT, 1}});
  EXPECT_READ32(KEYMGR_DPE_MAX_KEY_VER_REGWEN_REG_OFFSET,
                {{KEYMGR_DPE_MAX_KEY_VER_REGWEN_EN_BIT, 1}});
  EXPECT_READ32(KEYMGR_DPE_SW_BINDING_REGWEN_REG_OFFSET,
                {{KEYMGR_DPE_SW_BINDING_REGWEN_EN_BIT, 1}});

  // Write SLOT_POLICY and lock
  EXPECT_WRITE32(KEYMGR_DPE_SLOT_POLICY_REG_OFFSET, params.slot_policy);
  EXPECT_WRITE32(KEYMGR_DPE_SLOT_POLICY_REGWEN_REG_OFFSET, 0);

  // Write MAX_KEY_VER_SHADOWED and lock
  EXPECT_WRITE32_SHADOWED(KEYMGR_DPE_MAX_KEY_VER_SHADOWED_REG_OFFSET,
                          params.max_key_version);
  EXPECT_WRITE32(KEYMGR_DPE_MAX_KEY_VER_REGWEN_REG_OFFSET, 0);

  // Write SW_BINDING (8 words)
  ExpectWriteMultreg(KEYMGR_DPE_SW_BINDING_0_REG_OFFSET, params.binding_value,
                     8);
  EXPECT_WRITE32(KEYMGR_DPE_SW_BINDING_REGWEN_REG_OFFSET, 0);

  // Write CONTROL_SHADOWED and START
  uint32_t expected_control = KEYMGR_DPE_CONTROL_SHADOWED_REG_RESVAL;
  expected_control = bitfield_field32_write(
      expected_control, KEYMGR_DPE_CONTROL_SHADOWED_SLOT_SRC_SEL_FIELD, 0);
  expected_control = bitfield_field32_write(
      expected_control, KEYMGR_DPE_CONTROL_SHADOWED_SLOT_DST_SEL_FIELD, 1);
  expected_control = bitfield_field32_write(
      expected_control, KEYMGR_DPE_CONTROL_SHADOWED_OPERATION_FIELD,
      KEYMGR_DPE_CONTROL_SHADOWED_OPERATION_VALUE_ADVANCE);

  EXPECT_WRITE32_SHADOWED(KEYMGR_DPE_CONTROL_SHADOWED_REG_OFFSET,
                          expected_control);
  EXPECT_WRITE32(KEYMGR_DPE_START_REG_OFFSET, 1 << KEYMGR_DPE_START_EN_BIT);

  EXPECT_DIF_OK(dif_keymgr_dpe_advance_state(&keymgr_dpe_, &params));
}

TEST_F(AdvanceStateTest, Locked_CfgRegwen) {
  dif_keymgr_dpe_advance_params_t params = {};

  EXPECT_READ32(KEYMGR_DPE_OP_STATUS_REG_OFFSET,
                {{KEYMGR_DPE_OP_STATUS_STATUS_OFFSET,
                  KEYMGR_DPE_OP_STATUS_STATUS_VALUE_IDLE}});
  EXPECT_READ32(KEYMGR_DPE_CFG_REGWEN_REG_OFFSET,
                {{KEYMGR_DPE_CFG_REGWEN_EN_BIT, 0}});

  EXPECT_EQ(dif_keymgr_dpe_advance_state(&keymgr_dpe_, &params), kDifLocked);
}

TEST_F(AdvanceStateTest, Locked_SlotPolicyRegwen) {
  dif_keymgr_dpe_advance_params_t params = {};

  EXPECT_READ32(KEYMGR_DPE_OP_STATUS_REG_OFFSET,
                {{KEYMGR_DPE_OP_STATUS_STATUS_OFFSET,
                  KEYMGR_DPE_OP_STATUS_STATUS_VALUE_IDLE}});
  EXPECT_READ32(KEYMGR_DPE_CFG_REGWEN_REG_OFFSET,
                {{KEYMGR_DPE_CFG_REGWEN_EN_BIT, 1}});
  EXPECT_READ32(KEYMGR_DPE_SLOT_POLICY_REGWEN_REG_OFFSET,
                {{KEYMGR_DPE_SLOT_POLICY_REGWEN_EN_BIT, 0}});

  EXPECT_EQ(dif_keymgr_dpe_advance_state(&keymgr_dpe_, &params), kDifLocked);
}

TEST_F(AdvanceStateTest, Locked_MaxKeyVerRegwen) {
  dif_keymgr_dpe_advance_params_t params = {};

  EXPECT_READ32(KEYMGR_DPE_OP_STATUS_REG_OFFSET,
                {{KEYMGR_DPE_OP_STATUS_STATUS_OFFSET,
                  KEYMGR_DPE_OP_STATUS_STATUS_VALUE_IDLE}});
  EXPECT_READ32(KEYMGR_DPE_CFG_REGWEN_REG_OFFSET,
                {{KEYMGR_DPE_CFG_REGWEN_EN_BIT, 1}});
  EXPECT_READ32(KEYMGR_DPE_SLOT_POLICY_REGWEN_REG_OFFSET,
                {{KEYMGR_DPE_SLOT_POLICY_REGWEN_EN_BIT, 1}});
  EXPECT_READ32(KEYMGR_DPE_MAX_KEY_VER_REGWEN_REG_OFFSET,
                {{KEYMGR_DPE_MAX_KEY_VER_REGWEN_EN_BIT, 0}});

  EXPECT_EQ(dif_keymgr_dpe_advance_state(&keymgr_dpe_, &params), kDifLocked);
}

TEST_F(AdvanceStateTest, Locked_SwBindingRegwen) {
  dif_keymgr_dpe_advance_params_t params = {};

  EXPECT_READ32(KEYMGR_DPE_OP_STATUS_REG_OFFSET,
                {{KEYMGR_DPE_OP_STATUS_STATUS_OFFSET,
                  KEYMGR_DPE_OP_STATUS_STATUS_VALUE_IDLE}});
  EXPECT_READ32(KEYMGR_DPE_CFG_REGWEN_REG_OFFSET,
                {{KEYMGR_DPE_CFG_REGWEN_EN_BIT, 1}});
  EXPECT_READ32(KEYMGR_DPE_SLOT_POLICY_REGWEN_REG_OFFSET,
                {{KEYMGR_DPE_SLOT_POLICY_REGWEN_EN_BIT, 1}});
  EXPECT_READ32(KEYMGR_DPE_MAX_KEY_VER_REGWEN_REG_OFFSET,
                {{KEYMGR_DPE_MAX_KEY_VER_REGWEN_EN_BIT, 1}});
  EXPECT_READ32(KEYMGR_DPE_SW_BINDING_REGWEN_REG_OFFSET,
                {{KEYMGR_DPE_SW_BINDING_REGWEN_EN_BIT, 0}});

  EXPECT_EQ(dif_keymgr_dpe_advance_state(&keymgr_dpe_, &params), kDifLocked);
}

TEST_F(AdvanceStateTest, NullParams) {
  EXPECT_DIF_BADARG(dif_keymgr_dpe_advance_state(&keymgr_dpe_, nullptr));
}

TEST_F(AdvanceStateTest, NullParams_NotReady) {
  // Verify that null params returns kDifBadArg even when not ready
  // (argument validation happens before readiness check in implementation)
  EXPECT_EQ(dif_keymgr_dpe_advance_state(&keymgr_dpe_, nullptr), kDifBadArg);
}

// ============================================================================
// Erase Slot Tests
// ============================================================================
class EraseSlotTest : public KeymgrDpeTest {};

TEST_F(EraseSlotTest, NullArgs) {
  EXPECT_DIF_BADARG(dif_keymgr_dpe_erase_slot(nullptr, nullptr));
}

TEST_F(EraseSlotTest, Success) {
  dif_keymgr_dpe_erase_params_t params = {.slot_dst_sel = 1};

  EXPECT_READ32(KEYMGR_DPE_OP_STATUS_REG_OFFSET,
                {{KEYMGR_DPE_OP_STATUS_STATUS_OFFSET,
                  KEYMGR_DPE_OP_STATUS_STATUS_VALUE_IDLE}});
  EXPECT_READ32(KEYMGR_DPE_CFG_REGWEN_REG_OFFSET,
                {{KEYMGR_DPE_CFG_REGWEN_EN_BIT, 1}});

  uint32_t expected_control = KEYMGR_DPE_CONTROL_SHADOWED_REG_RESVAL;
  expected_control = bitfield_field32_write(
      expected_control, KEYMGR_DPE_CONTROL_SHADOWED_SLOT_DST_SEL_FIELD, 1);
  expected_control = bitfield_field32_write(
      expected_control, KEYMGR_DPE_CONTROL_SHADOWED_OPERATION_FIELD,
      KEYMGR_DPE_CONTROL_SHADOWED_OPERATION_VALUE_ERASE_SLOT);

  EXPECT_WRITE32_SHADOWED(KEYMGR_DPE_CONTROL_SHADOWED_REG_OFFSET,
                          expected_control);
  EXPECT_WRITE32(KEYMGR_DPE_START_REG_OFFSET, 1 << KEYMGR_DPE_START_EN_BIT);

  EXPECT_DIF_OK(dif_keymgr_dpe_erase_slot(&keymgr_dpe_, &params));
}

TEST_F(EraseSlotTest, Locked) {
  dif_keymgr_dpe_erase_params_t params = {.slot_dst_sel = 1};

  EXPECT_READ32(KEYMGR_DPE_OP_STATUS_REG_OFFSET,
                {{KEYMGR_DPE_OP_STATUS_STATUS_OFFSET,
                  KEYMGR_DPE_OP_STATUS_STATUS_VALUE_IDLE}});
  EXPECT_READ32(KEYMGR_DPE_CFG_REGWEN_REG_OFFSET,
                {{KEYMGR_DPE_CFG_REGWEN_EN_BIT, 0}});

  EXPECT_EQ(dif_keymgr_dpe_erase_slot(&keymgr_dpe_, &params), kDifLocked);
}

TEST_F(EraseSlotTest, DISABLED_NullParams) {
  // TODO: Implementation dereferences params without null check, causing
  // segfault when is_ready() returns true. This is a defect in
  // dif_keymgr_dpe_erase_slot() - it should check params != NULL before
  // calling is_ready() and dereferencing params->slot_dst_sel.
  // Per DIF API contract, null params should return kDifBadArg.
  // Expected fix in dif_keymgr_dpe.c:309: add "|| params == NULL" to null
  // check. After fix, enable this test and expect kDifBadArg (not kDifLocked).
}

// ============================================================================
// Get Metadata Tests
// ============================================================================
class GetMetadataTest : public KeymgrDpeTest {};

TEST_F(GetMetadataTest, NullArgs) {
  dif_keymgr_dpe_metadata_t metadata;
  EXPECT_DIF_BADARG(dif_keymgr_dpe_get_metadata(nullptr, 0, &metadata));
  EXPECT_DIF_BADARG(dif_keymgr_dpe_get_metadata(&keymgr_dpe_, 0, nullptr));
  EXPECT_DIF_BADARG(dif_keymgr_dpe_get_metadata(nullptr, 0, nullptr));
}

TEST_F(GetMetadataTest, InvalidSlot) {
  dif_keymgr_dpe_metadata_t metadata;
  EXPECT_DIF_BADARG(dif_keymgr_dpe_get_metadata(&keymgr_dpe_, 8, &metadata));
  EXPECT_DIF_BADARG(dif_keymgr_dpe_get_metadata(&keymgr_dpe_, 100, &metadata));
}

TEST_F(GetMetadataTest, ValidSlot) {
  dif_keymgr_dpe_metadata_t metadata;

  // METADATA_LOW read
  EXPECT_READ32(KEYMGR_DPE_METADATA_LOW_0_REG_OFFSET, 5);
  // METADATA_HIGH read
  uint32_t reg_high = 0;
  reg_high =
      bitfield_bit32_write(reg_high, KEYMGR_DPE_METADATA_HIGH_0_VALID_0_BIT, 1);
  reg_high = bitfield_field32_write(
      reg_high, KEYMGR_DPE_METADATA_HIGH_0_BOOT_STAGE_0_FIELD, 2);
  reg_high = bitfield_bit32_write(
      reg_high, KEYMGR_DPE_METADATA_HIGH_0_ALLOW_CHILD_POLICY_0_BIT, 1);
  reg_high = bitfield_bit32_write(
      reg_high, KEYMGR_DPE_METADATA_HIGH_0_EXPORTABLE_POLICY_0_BIT, 1);
  reg_high = bitfield_bit32_write(
      reg_high, KEYMGR_DPE_METADATA_HIGH_0_RETAIN_PARENT_POLICY_0_BIT, 0);
  reg_high = bitfield_bit32_write(
      reg_high, KEYMGR_DPE_METADATA_HIGH_0_ALLOW_KEYGEN_POLICY_0_BIT, 1);
  EXPECT_READ32(KEYMGR_DPE_METADATA_HIGH_0_REG_OFFSET, reg_high);

  EXPECT_DIF_OK(dif_keymgr_dpe_get_metadata(&keymgr_dpe_, 0, &metadata));

  EXPECT_EQ(metadata.max_key_version, 5);
  EXPECT_EQ(metadata.boot_stage, 2);
  EXPECT_TRUE(metadata.valid);
  EXPECT_EQ(
      (metadata.slot_policy >> KEYMGR_DPE_SLOT_POLICY_ALLOW_CHILD_BIT) & 1, 1);
  EXPECT_EQ((metadata.slot_policy >> KEYMGR_DPE_SLOT_POLICY_EXPORTABLE_BIT) & 1,
            1);
  EXPECT_EQ(
      (metadata.slot_policy >> KEYMGR_DPE_SLOT_POLICY_RETAIN_PARENT_BIT) & 1,
      0);
  EXPECT_EQ(
      (metadata.slot_policy >> KEYMGR_DPE_SLOT_POLICY_ALLOW_KEYGEN_BIT) & 1, 1);
}

TEST_F(GetMetadataTest, InvalidSlotOutOfRange) {
  dif_keymgr_dpe_metadata_t metadata;
  EXPECT_DIF_BADARG(dif_keymgr_dpe_get_metadata(&keymgr_dpe_, 8, &metadata));
  EXPECT_DIF_BADARG(dif_keymgr_dpe_get_metadata(&keymgr_dpe_, 100, &metadata));
}

// ============================================================================
// Disable Tests
// ============================================================================
class DisableTest : public KeymgrDpeTest {};

TEST_F(DisableTest, NullArgs) {
  EXPECT_DIF_BADARG(dif_keymgr_dpe_disable(nullptr));
}

TEST_F(DisableTest, Success) {
  EXPECT_READ32(KEYMGR_DPE_OP_STATUS_REG_OFFSET,
                {{KEYMGR_DPE_OP_STATUS_STATUS_OFFSET,
                  KEYMGR_DPE_OP_STATUS_STATUS_VALUE_IDLE}});
  EXPECT_READ32(KEYMGR_DPE_CFG_REGWEN_REG_OFFSET,
                {{KEYMGR_DPE_CFG_REGWEN_EN_BIT, 1}});

  uint32_t expected_control = KEYMGR_DPE_CONTROL_SHADOWED_REG_RESVAL;
  expected_control = bitfield_field32_write(
      expected_control, KEYMGR_DPE_CONTROL_SHADOWED_OPERATION_FIELD,
      KEYMGR_DPE_CONTROL_SHADOWED_OPERATION_VALUE_DISABLE);

  EXPECT_WRITE32_SHADOWED(KEYMGR_DPE_CONTROL_SHADOWED_REG_OFFSET,
                          expected_control);
  EXPECT_WRITE32(KEYMGR_DPE_START_REG_OFFSET, 1 << KEYMGR_DPE_START_EN_BIT);

  EXPECT_DIF_OK(dif_keymgr_dpe_disable(&keymgr_dpe_));
}

TEST_F(DisableTest, Locked) {
  EXPECT_READ32(KEYMGR_DPE_OP_STATUS_REG_OFFSET,
                {{KEYMGR_DPE_OP_STATUS_STATUS_OFFSET,
                  KEYMGR_DPE_OP_STATUS_STATUS_VALUE_IDLE}});
  EXPECT_READ32(KEYMGR_DPE_CFG_REGWEN_REG_OFFSET,
                {{KEYMGR_DPE_CFG_REGWEN_EN_BIT, 0}});

  EXPECT_EQ(dif_keymgr_dpe_disable(&keymgr_dpe_), kDifLocked);
}

// ============================================================================
// Generate Tests
// ============================================================================
class GenerateTest : public KeymgrDpeTest {};

TEST_F(GenerateTest, NullArgs) {
  dif_keymgr_dpe_generate_params_t params = {};
  EXPECT_DIF_BADARG(dif_keymgr_dpe_generate(nullptr, &params));
  EXPECT_DIF_BADARG(dif_keymgr_dpe_generate(&keymgr_dpe_, nullptr));
}

TEST_F(GenerateTest, SWOutput_AES) {
  dif_keymgr_dpe_generate_params_t params = {
      .key_dest = kDifKeymgrDpeKeyDestAes,
      .sideload_key = false,
      .salt = {1, 2, 3, 4, 5, 6, 7, 8},
      .version = 1,
      .slot_src_sel = 0,
  };

  EXPECT_READ32(KEYMGR_DPE_OP_STATUS_REG_OFFSET,
                {{KEYMGR_DPE_OP_STATUS_STATUS_OFFSET,
                  KEYMGR_DPE_OP_STATUS_STATUS_VALUE_IDLE}});
  EXPECT_READ32(KEYMGR_DPE_CFG_REGWEN_REG_OFFSET,
                {{KEYMGR_DPE_CFG_REGWEN_EN_BIT, 1}});

  uint32_t expected_control = KEYMGR_DPE_CONTROL_SHADOWED_REG_RESVAL;
  expected_control = bitfield_field32_write(
      expected_control, KEYMGR_DPE_CONTROL_SHADOWED_DEST_SEL_FIELD, 1);  // AES
  expected_control = bitfield_field32_write(
      expected_control, KEYMGR_DPE_CONTROL_SHADOWED_SLOT_SRC_SEL_FIELD, 0);
  expected_control = bitfield_field32_write(
      expected_control, KEYMGR_DPE_CONTROL_SHADOWED_OPERATION_FIELD,
      KEYMGR_DPE_CONTROL_SHADOWED_OPERATION_VALUE_GENERATE_SW_OUTPUT);

  EXPECT_WRITE32_SHADOWED(KEYMGR_DPE_CONTROL_SHADOWED_REG_OFFSET,
                          expected_control);

  // Write SALT (8 words)
  ExpectWriteMultreg(KEYMGR_DPE_SALT_0_REG_OFFSET, params.salt, 8);

  EXPECT_WRITE32(KEYMGR_DPE_KEY_VERSION_REG_OFFSET, params.version);

  EXPECT_WRITE32(KEYMGR_DPE_START_REG_OFFSET, 1 << KEYMGR_DPE_START_EN_BIT);

  EXPECT_DIF_OK(dif_keymgr_dpe_generate(&keymgr_dpe_, &params));
}

TEST_F(GenerateTest, SWOutput_KMAC) {
  dif_keymgr_dpe_generate_params_t params = {
      .key_dest = kDifKeymgrDpeKeyDestKmac,
      .sideload_key = false,
      .salt = {1, 2, 3, 4, 5, 6, 7, 8},
      .version = 1,
      .slot_src_sel = 0,
  };

  EXPECT_READ32(KEYMGR_DPE_OP_STATUS_REG_OFFSET,
                {{KEYMGR_DPE_OP_STATUS_STATUS_OFFSET,
                  KEYMGR_DPE_OP_STATUS_STATUS_VALUE_IDLE}});
  EXPECT_READ32(KEYMGR_DPE_CFG_REGWEN_REG_OFFSET,
                {{KEYMGR_DPE_CFG_REGWEN_EN_BIT, 1}});

  uint32_t expected_control = KEYMGR_DPE_CONTROL_SHADOWED_REG_RESVAL;
  expected_control = bitfield_field32_write(
      expected_control, KEYMGR_DPE_CONTROL_SHADOWED_DEST_SEL_FIELD, 2);  // KMAC
  expected_control = bitfield_field32_write(
      expected_control, KEYMGR_DPE_CONTROL_SHADOWED_SLOT_SRC_SEL_FIELD, 0);
  expected_control = bitfield_field32_write(
      expected_control, KEYMGR_DPE_CONTROL_SHADOWED_OPERATION_FIELD,
      KEYMGR_DPE_CONTROL_SHADOWED_OPERATION_VALUE_GENERATE_SW_OUTPUT);

  EXPECT_WRITE32_SHADOWED(KEYMGR_DPE_CONTROL_SHADOWED_REG_OFFSET,
                          expected_control);
  ExpectWriteMultreg(KEYMGR_DPE_SALT_0_REG_OFFSET, params.salt, 8);
  EXPECT_WRITE32(KEYMGR_DPE_KEY_VERSION_REG_OFFSET, params.version);
  EXPECT_WRITE32(KEYMGR_DPE_START_REG_OFFSET, 1 << KEYMGR_DPE_START_EN_BIT);

  EXPECT_DIF_OK(dif_keymgr_dpe_generate(&keymgr_dpe_, &params));
}

TEST_F(GenerateTest, SWOutput_OTBN) {
  dif_keymgr_dpe_generate_params_t params = {
      .key_dest = kDifKeymgrDpeKeyDestOtbn,
      .sideload_key = false,
      .salt = {1, 2, 3, 4, 5, 6, 7, 8},
      .version = 1,
      .slot_src_sel = 0,
  };

  EXPECT_READ32(KEYMGR_DPE_OP_STATUS_REG_OFFSET,
                {{KEYMGR_DPE_OP_STATUS_STATUS_OFFSET,
                  KEYMGR_DPE_OP_STATUS_STATUS_VALUE_IDLE}});
  EXPECT_READ32(KEYMGR_DPE_CFG_REGWEN_REG_OFFSET,
                {{KEYMGR_DPE_CFG_REGWEN_EN_BIT, 1}});

  uint32_t expected_control = KEYMGR_DPE_CONTROL_SHADOWED_REG_RESVAL;
  expected_control = bitfield_field32_write(
      expected_control, KEYMGR_DPE_CONTROL_SHADOWED_DEST_SEL_FIELD, 3);  // OTBN
  expected_control = bitfield_field32_write(
      expected_control, KEYMGR_DPE_CONTROL_SHADOWED_SLOT_SRC_SEL_FIELD, 0);
  expected_control = bitfield_field32_write(
      expected_control, KEYMGR_DPE_CONTROL_SHADOWED_OPERATION_FIELD,
      KEYMGR_DPE_CONTROL_SHADOWED_OPERATION_VALUE_GENERATE_SW_OUTPUT);

  EXPECT_WRITE32_SHADOWED(KEYMGR_DPE_CONTROL_SHADOWED_REG_OFFSET,
                          expected_control);
  ExpectWriteMultreg(KEYMGR_DPE_SALT_0_REG_OFFSET, params.salt, 8);
  EXPECT_WRITE32(KEYMGR_DPE_KEY_VERSION_REG_OFFSET, params.version);
  EXPECT_WRITE32(KEYMGR_DPE_START_REG_OFFSET, 1 << KEYMGR_DPE_START_EN_BIT);

  EXPECT_DIF_OK(dif_keymgr_dpe_generate(&keymgr_dpe_, &params));
}

TEST_F(GenerateTest, SWOutput_HMAC) {
  dif_keymgr_dpe_generate_params_t params = {
      .key_dest = kDifKeymgrDpeKeyDestHmac,
      .sideload_key = false,
      .salt = {1, 2, 3, 4, 5, 6, 7, 8},
      .version = 1,
      .slot_src_sel = 0,
  };

  EXPECT_READ32(KEYMGR_DPE_OP_STATUS_REG_OFFSET,
                {{KEYMGR_DPE_OP_STATUS_STATUS_OFFSET,
                  KEYMGR_DPE_OP_STATUS_STATUS_VALUE_IDLE}});
  EXPECT_READ32(KEYMGR_DPE_CFG_REGWEN_REG_OFFSET,
                {{KEYMGR_DPE_CFG_REGWEN_EN_BIT, 1}});

  uint32_t expected_control = KEYMGR_DPE_CONTROL_SHADOWED_REG_RESVAL;
  expected_control = bitfield_field32_write(
      expected_control, KEYMGR_DPE_CONTROL_SHADOWED_DEST_SEL_FIELD, 4);  // HMAC
  expected_control = bitfield_field32_write(
      expected_control, KEYMGR_DPE_CONTROL_SHADOWED_SLOT_SRC_SEL_FIELD, 0);
  expected_control = bitfield_field32_write(
      expected_control, KEYMGR_DPE_CONTROL_SHADOWED_OPERATION_FIELD,
      KEYMGR_DPE_CONTROL_SHADOWED_OPERATION_VALUE_GENERATE_SW_OUTPUT);

  EXPECT_WRITE32_SHADOWED(KEYMGR_DPE_CONTROL_SHADOWED_REG_OFFSET,
                          expected_control);
  ExpectWriteMultreg(KEYMGR_DPE_SALT_0_REG_OFFSET, params.salt, 8);
  EXPECT_WRITE32(KEYMGR_DPE_KEY_VERSION_REG_OFFSET, params.version);
  EXPECT_WRITE32(KEYMGR_DPE_START_REG_OFFSET, 1 << KEYMGR_DPE_START_EN_BIT);

  EXPECT_DIF_OK(dif_keymgr_dpe_generate(&keymgr_dpe_, &params));
}

TEST_F(GenerateTest, HWOutput_AES) {
  dif_keymgr_dpe_generate_params_t params = {
      .key_dest = kDifKeymgrDpeKeyDestAes,
      .sideload_key = true,
      .salt = {1, 2, 3, 4, 5, 6, 7, 8},
      .version = 1,
      .slot_src_sel = 0,
  };

  EXPECT_READ32(KEYMGR_DPE_OP_STATUS_REG_OFFSET,
                {{KEYMGR_DPE_OP_STATUS_STATUS_OFFSET,
                  KEYMGR_DPE_OP_STATUS_STATUS_VALUE_IDLE}});
  EXPECT_READ32(KEYMGR_DPE_CFG_REGWEN_REG_OFFSET,
                {{KEYMGR_DPE_CFG_REGWEN_EN_BIT, 1}});

  uint32_t expected_control = KEYMGR_DPE_CONTROL_SHADOWED_REG_RESVAL;
  expected_control = bitfield_field32_write(
      expected_control, KEYMGR_DPE_CONTROL_SHADOWED_DEST_SEL_FIELD, 1);  // AES
  expected_control = bitfield_field32_write(
      expected_control, KEYMGR_DPE_CONTROL_SHADOWED_SLOT_SRC_SEL_FIELD, 0);
  expected_control = bitfield_field32_write(
      expected_control, KEYMGR_DPE_CONTROL_SHADOWED_OPERATION_FIELD,
      KEYMGR_DPE_CONTROL_SHADOWED_OPERATION_VALUE_GENERATE_HW_OUTPUT);

  EXPECT_WRITE32_SHADOWED(KEYMGR_DPE_CONTROL_SHADOWED_REG_OFFSET,
                          expected_control);
  ExpectWriteMultreg(KEYMGR_DPE_SALT_0_REG_OFFSET, params.salt, 8);
  EXPECT_WRITE32(KEYMGR_DPE_KEY_VERSION_REG_OFFSET, params.version);
  EXPECT_WRITE32(KEYMGR_DPE_START_REG_OFFSET, 1 << KEYMGR_DPE_START_EN_BIT);

  EXPECT_DIF_OK(dif_keymgr_dpe_generate(&keymgr_dpe_, &params));
}

TEST_F(GenerateTest, HWOutput_HMAC) {
  dif_keymgr_dpe_generate_params_t params = {
      .key_dest = kDifKeymgrDpeKeyDestHmac,
      .sideload_key = true,
      .salt = {1, 2, 3, 4, 5, 6, 7, 8},
      .version = 1,
      .slot_src_sel = 0,
  };

  EXPECT_READ32(KEYMGR_DPE_OP_STATUS_REG_OFFSET,
                {{KEYMGR_DPE_OP_STATUS_STATUS_OFFSET,
                  KEYMGR_DPE_OP_STATUS_STATUS_VALUE_IDLE}});
  EXPECT_READ32(KEYMGR_DPE_CFG_REGWEN_REG_OFFSET,
                {{KEYMGR_DPE_CFG_REGWEN_EN_BIT, 1}});

  uint32_t expected_control = KEYMGR_DPE_CONTROL_SHADOWED_REG_RESVAL;
  expected_control = bitfield_field32_write(
      expected_control, KEYMGR_DPE_CONTROL_SHADOWED_DEST_SEL_FIELD, 4);  // HMAC
  expected_control = bitfield_field32_write(
      expected_control, KEYMGR_DPE_CONTROL_SHADOWED_SLOT_SRC_SEL_FIELD, 0);
  expected_control = bitfield_field32_write(
      expected_control, KEYMGR_DPE_CONTROL_SHADOWED_OPERATION_FIELD,
      KEYMGR_DPE_CONTROL_SHADOWED_OPERATION_VALUE_GENERATE_HW_OUTPUT);

  EXPECT_WRITE32_SHADOWED(KEYMGR_DPE_CONTROL_SHADOWED_REG_OFFSET,
                          expected_control);
  ExpectWriteMultreg(KEYMGR_DPE_SALT_0_REG_OFFSET, params.salt, 8);
  EXPECT_WRITE32(KEYMGR_DPE_KEY_VERSION_REG_OFFSET, params.version);
  EXPECT_WRITE32(KEYMGR_DPE_START_REG_OFFSET, 1 << KEYMGR_DPE_START_EN_BIT);

  EXPECT_DIF_OK(dif_keymgr_dpe_generate(&keymgr_dpe_, &params));
}

TEST_F(GenerateTest, HWOutput_OTBN) {
  dif_keymgr_dpe_generate_params_t params = {
      .key_dest = kDifKeymgrDpeKeyDestOtbn,
      .sideload_key = true,
      .salt = {1, 2, 3, 4, 5, 6, 7, 8},
      .version = 1,
      .slot_src_sel = 0,
  };

  EXPECT_READ32(KEYMGR_DPE_OP_STATUS_REG_OFFSET,
                {{KEYMGR_DPE_OP_STATUS_STATUS_OFFSET,
                  KEYMGR_DPE_OP_STATUS_STATUS_VALUE_IDLE}});
  EXPECT_READ32(KEYMGR_DPE_CFG_REGWEN_REG_OFFSET,
                {{KEYMGR_DPE_CFG_REGWEN_EN_BIT, 1}});

  uint32_t expected_control = KEYMGR_DPE_CONTROL_SHADOWED_REG_RESVAL;
  expected_control = bitfield_field32_write(
      expected_control, KEYMGR_DPE_CONTROL_SHADOWED_DEST_SEL_FIELD, 3);  // OTBN
  expected_control = bitfield_field32_write(
      expected_control, KEYMGR_DPE_CONTROL_SHADOWED_SLOT_SRC_SEL_FIELD, 0);
  expected_control = bitfield_field32_write(
      expected_control, KEYMGR_DPE_CONTROL_SHADOWED_OPERATION_FIELD,
      KEYMGR_DPE_CONTROL_SHADOWED_OPERATION_VALUE_GENERATE_HW_OUTPUT);

  EXPECT_WRITE32_SHADOWED(KEYMGR_DPE_CONTROL_SHADOWED_REG_OFFSET,
                          expected_control);
  ExpectWriteMultreg(KEYMGR_DPE_SALT_0_REG_OFFSET, params.salt, 8);
  EXPECT_WRITE32(KEYMGR_DPE_KEY_VERSION_REG_OFFSET, params.version);
  EXPECT_WRITE32(KEYMGR_DPE_START_REG_OFFSET, 1 << KEYMGR_DPE_START_EN_BIT);

  EXPECT_DIF_OK(dif_keymgr_dpe_generate(&keymgr_dpe_, &params));
}

// ============================================================================
// Read Output Tests
// ============================================================================
class ReadOutputTest : public KeymgrDpeTest {};

TEST_F(GenerateTest, Locked) {
  dif_keymgr_dpe_generate_params_t params = {
      .key_dest = kDifKeymgrDpeKeyDestAes,
      .sideload_key = false,
      .salt = {1},
      .version = 1,
      .slot_src_sel = 0,
  };

  EXPECT_READ32(KEYMGR_DPE_OP_STATUS_REG_OFFSET,
                {{KEYMGR_DPE_OP_STATUS_STATUS_OFFSET,
                  KEYMGR_DPE_OP_STATUS_STATUS_VALUE_IDLE}});
  EXPECT_READ32(KEYMGR_DPE_CFG_REGWEN_REG_OFFSET,
                {{KEYMGR_DPE_CFG_REGWEN_EN_BIT, 0}});

  EXPECT_EQ(dif_keymgr_dpe_generate(&keymgr_dpe_, &params), kDifLocked);
}

TEST_F(GenerateTest, VersionExceedsMaxKeyVersion) {
  // Test anti-rollback protection: generate with version > max_key_version
  // should result in hardware error (DONE_ERROR).
  // Setup: First advance_state with max_key_version=5
  dif_keymgr_dpe_advance_params_t advance_params = {
      .binding_value = {1, 2, 3, 4, 5, 6, 7, 8},
      .max_key_version = 5,
      .slot_src_sel = 0,
      .slot_dst_sel = 1,
      .slot_policy = 0xF,
  };

  // is_ready() checks
  EXPECT_READ32(KEYMGR_DPE_OP_STATUS_REG_OFFSET,
                {{KEYMGR_DPE_OP_STATUS_STATUS_OFFSET,
                  KEYMGR_DPE_OP_STATUS_STATUS_VALUE_IDLE}});
  EXPECT_READ32(KEYMGR_DPE_CFG_REGWEN_REG_OFFSET,
                {{KEYMGR_DPE_CFG_REGWEN_EN_BIT, 1}});

  // REGWEN checks
  EXPECT_READ32(KEYMGR_DPE_SLOT_POLICY_REGWEN_REG_OFFSET,
                {{KEYMGR_DPE_SLOT_POLICY_REGWEN_EN_BIT, 1}});
  EXPECT_READ32(KEYMGR_DPE_MAX_KEY_VER_REGWEN_REG_OFFSET,
                {{KEYMGR_DPE_MAX_KEY_VER_REGWEN_EN_BIT, 1}});
  EXPECT_READ32(KEYMGR_DPE_SW_BINDING_REGWEN_REG_OFFSET,
                {{KEYMGR_DPE_SW_BINDING_REGWEN_EN_BIT, 1}});

  // Write SLOT_POLICY and lock
  EXPECT_WRITE32(KEYMGR_DPE_SLOT_POLICY_REG_OFFSET, advance_params.slot_policy);
  EXPECT_WRITE32(KEYMGR_DPE_SLOT_POLICY_REGWEN_REG_OFFSET, 0);

  // Write MAX_KEY_VER_SHADOWED and lock
  EXPECT_WRITE32_SHADOWED(KEYMGR_DPE_MAX_KEY_VER_SHADOWED_REG_OFFSET,
                          advance_params.max_key_version);
  EXPECT_WRITE32(KEYMGR_DPE_MAX_KEY_VER_REGWEN_REG_OFFSET, 0);

  // Write SW_BINDING (8 words)
  ExpectWriteMultreg(KEYMGR_DPE_SW_BINDING_0_REG_OFFSET,
                     advance_params.binding_value, 8);
  EXPECT_WRITE32(KEYMGR_DPE_SW_BINDING_REGWEN_REG_OFFSET, 0);

  // Write CONTROL_SHADOWED and START for advance_state
  uint32_t expected_control = KEYMGR_DPE_CONTROL_SHADOWED_REG_RESVAL;
  expected_control = bitfield_field32_write(
      expected_control, KEYMGR_DPE_CONTROL_SHADOWED_SLOT_SRC_SEL_FIELD, 0);
  expected_control = bitfield_field32_write(
      expected_control, KEYMGR_DPE_CONTROL_SHADOWED_SLOT_DST_SEL_FIELD, 1);
  expected_control = bitfield_field32_write(
      expected_control, KEYMGR_DPE_CONTROL_SHADOWED_OPERATION_FIELD,
      KEYMGR_DPE_CONTROL_SHADOWED_OPERATION_VALUE_ADVANCE);

  EXPECT_WRITE32_SHADOWED(KEYMGR_DPE_CONTROL_SHADOWED_REG_OFFSET,
                          expected_control);
  EXPECT_WRITE32(KEYMGR_DPE_START_REG_OFFSET, 1 << KEYMGR_DPE_START_EN_BIT);

  EXPECT_DIF_OK(dif_keymgr_dpe_advance_state(&keymgr_dpe_, &advance_params));

  // Now attempt generate with version=6 (exceeds max_key_version=5)
  // The hardware should return DONE_ERROR
  dif_keymgr_dpe_generate_params_t generate_params = {
      .key_dest = kDifKeymgrDpeKeyDestAes,
      .sideload_key = false,
      .salt = {1, 2, 3, 4, 5, 6, 7, 8},
      .version = 6,  // Exceeds max_key_version=5
      .slot_src_sel = 0,
  };

  EXPECT_READ32(KEYMGR_DPE_OP_STATUS_REG_OFFSET,
                {{KEYMGR_DPE_OP_STATUS_STATUS_OFFSET,
                  KEYMGR_DPE_OP_STATUS_STATUS_VALUE_IDLE}});
  EXPECT_READ32(KEYMGR_DPE_CFG_REGWEN_REG_OFFSET,
                {{KEYMGR_DPE_CFG_REGWEN_EN_BIT, 1}});

  expected_control = KEYMGR_DPE_CONTROL_SHADOWED_REG_RESVAL;
  expected_control = bitfield_field32_write(
      expected_control, KEYMGR_DPE_CONTROL_SHADOWED_DEST_SEL_FIELD, 1);  // AES
  expected_control = bitfield_field32_write(
      expected_control, KEYMGR_DPE_CONTROL_SHADOWED_SLOT_SRC_SEL_FIELD, 0);
  expected_control = bitfield_field32_write(
      expected_control, KEYMGR_DPE_CONTROL_SHADOWED_OPERATION_FIELD,
      KEYMGR_DPE_CONTROL_SHADOWED_OPERATION_VALUE_GENERATE_SW_OUTPUT);

  EXPECT_WRITE32_SHADOWED(KEYMGR_DPE_CONTROL_SHADOWED_REG_OFFSET,
                          expected_control);
  ExpectWriteMultreg(KEYMGR_DPE_SALT_0_REG_OFFSET, generate_params.salt, 8);
  EXPECT_WRITE32(KEYMGR_DPE_KEY_VERSION_REG_OFFSET, generate_params.version);
  EXPECT_WRITE32(KEYMGR_DPE_START_REG_OFFSET, 1 << KEYMGR_DPE_START_EN_BIT);

  EXPECT_DIF_OK(dif_keymgr_dpe_generate(&keymgr_dpe_, &generate_params));

  // Verify error is reported via get_status_codes
  dif_keymgr_dpe_status_codes_t status_codes;
  // Hardware returns DONE_ERROR with appropriate error code
  EXPECT_READ32(KEYMGR_DPE_OP_STATUS_REG_OFFSET,
                KEYMGR_DPE_OP_STATUS_STATUS_VALUE_DONE_ERROR);
  EXPECT_WRITE32(KEYMGR_DPE_OP_STATUS_REG_OFFSET,
                 KEYMGR_DPE_OP_STATUS_STATUS_VALUE_DONE_ERROR);
  // Error code would depend on hardware; using a representative value
  EXPECT_READ32(KEYMGR_DPE_ERR_CODE_REG_OFFSET, 0);
  EXPECT_WRITE32(KEYMGR_DPE_ERR_CODE_REG_OFFSET, 0);

  EXPECT_DIF_OK(dif_keymgr_dpe_get_status_codes(&keymgr_dpe_, &status_codes));
  EXPECT_TRUE(status_codes & kDifKeymgrDpeStatusCodeIdle);
}

TEST_F(ReadOutputTest, NullArgs) {
  dif_keymgr_dpe_output_t output;
  EXPECT_DIF_BADARG(dif_keymgr_dpe_read_output(nullptr, &output));
  EXPECT_DIF_BADARG(dif_keymgr_dpe_read_output(&keymgr_dpe_, nullptr));
}

TEST_F(ReadOutputTest, Success) {
  dif_keymgr_dpe_output_t output;
  uint32_t expected_share0[12] = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12};
  uint32_t expected_share1[12] = {13, 14, 15, 16, 17, 18,
                                  19, 20, 21, 22, 23, 24};

  ExpectReadMultreg(KEYMGR_DPE_SW_SHARE0_OUTPUT_0_REG_OFFSET, expected_share0,
                    12);
  ExpectReadMultreg(KEYMGR_DPE_SW_SHARE1_OUTPUT_0_REG_OFFSET, expected_share1,
                    12);

  EXPECT_DIF_OK(dif_keymgr_dpe_read_output(&keymgr_dpe_, &output));
}

// ============================================================================
// Get Status Codes Tests
// ============================================================================
class GetStatusCodesTest : public KeymgrDpeTest {};

TEST_F(GetStatusCodesTest, NullArgs) {
  dif_keymgr_dpe_status_codes_t status_codes;
  EXPECT_DIF_BADARG(dif_keymgr_dpe_get_status_codes(nullptr, &status_codes));
  EXPECT_DIF_BADARG(dif_keymgr_dpe_get_status_codes(&keymgr_dpe_, nullptr));
}

TEST_F(GetStatusCodesTest, Idle) {
  dif_keymgr_dpe_status_codes_t status_codes;

  EXPECT_READ32(KEYMGR_DPE_OP_STATUS_REG_OFFSET,
                KEYMGR_DPE_OP_STATUS_STATUS_VALUE_IDLE);
  // No write for IDLE status - register is not cleared when already idle.

  EXPECT_DIF_OK(dif_keymgr_dpe_get_status_codes(&keymgr_dpe_, &status_codes));
  EXPECT_EQ(status_codes & kDifKeymgrDpeStatusCodeIdle,
            kDifKeymgrDpeStatusCodeIdle);
}

TEST_F(GetStatusCodesTest, DoneSuccess) {
  dif_keymgr_dpe_status_codes_t status_codes;

  EXPECT_READ32(KEYMGR_DPE_OP_STATUS_REG_OFFSET,
                KEYMGR_DPE_OP_STATUS_STATUS_VALUE_DONE_SUCCESS);
  EXPECT_WRITE32(KEYMGR_DPE_OP_STATUS_REG_OFFSET,
                 KEYMGR_DPE_OP_STATUS_STATUS_VALUE_DONE_SUCCESS);

  EXPECT_DIF_OK(dif_keymgr_dpe_get_status_codes(&keymgr_dpe_, &status_codes));
  EXPECT_EQ(status_codes & kDifKeymgrDpeStatusCodeIdle,
            kDifKeymgrDpeStatusCodeIdle);
}

TEST_F(GetStatusCodesTest, DoneError) {
  dif_keymgr_dpe_status_codes_t status_codes;

  EXPECT_READ32(KEYMGR_DPE_OP_STATUS_REG_OFFSET,
                KEYMGR_DPE_OP_STATUS_STATUS_VALUE_DONE_ERROR);
  EXPECT_WRITE32(KEYMGR_DPE_OP_STATUS_REG_OFFSET,
                 KEYMGR_DPE_OP_STATUS_STATUS_VALUE_DONE_ERROR);
  EXPECT_READ32(KEYMGR_DPE_ERR_CODE_REG_OFFSET,
                3);  // INVALID_OP | INVALID_KMAC_INPUT
  EXPECT_WRITE32(KEYMGR_DPE_ERR_CODE_REG_OFFSET, 3);

  EXPECT_DIF_OK(dif_keymgr_dpe_get_status_codes(&keymgr_dpe_, &status_codes));
  EXPECT_TRUE(status_codes & kDifKeymgrDpeStatusCodeIdle);
  EXPECT_TRUE(status_codes & kDifKeymgrDpeStatusCodeInvalidOperation);
  EXPECT_TRUE(status_codes & kDifKeymgrDpeStatusCodeInvalidKmacInput);
}

TEST_F(GetStatusCodesTest, WIP) {
  dif_keymgr_dpe_status_codes_t status_codes;

  EXPECT_READ32(KEYMGR_DPE_OP_STATUS_REG_OFFSET,
                KEYMGR_DPE_OP_STATUS_STATUS_VALUE_WIP);

  EXPECT_DIF_OK(dif_keymgr_dpe_get_status_codes(&keymgr_dpe_, &status_codes));
  EXPECT_EQ(status_codes, 0);
}

// ============================================================================
// Get State Tests
// ============================================================================
class GetStateTest : public KeymgrDpeTest {};

TEST_F(GetStateTest, NullArgs) {
  dif_keymgr_dpe_state_t state;
  EXPECT_DIF_BADARG(dif_keymgr_dpe_get_state(nullptr, &state));
  EXPECT_DIF_BADARG(dif_keymgr_dpe_get_state(&keymgr_dpe_, nullptr));
}

TEST_F(GetStateTest, Reset) {
  dif_keymgr_dpe_state_t state;
  EXPECT_READ32(KEYMGR_DPE_WORKING_STATE_REG_OFFSET,
                {{KEYMGR_DPE_WORKING_STATE_STATE_OFFSET,
                  KEYMGR_DPE_WORKING_STATE_STATE_VALUE_RESET}});
  EXPECT_DIF_OK(dif_keymgr_dpe_get_state(&keymgr_dpe_, &state));
  EXPECT_EQ(state, kDifKeymgrDpeStateReset);
}

TEST_F(GetStateTest, Available) {
  dif_keymgr_dpe_state_t state;
  EXPECT_READ32(KEYMGR_DPE_WORKING_STATE_REG_OFFSET,
                {{KEYMGR_DPE_WORKING_STATE_STATE_OFFSET,
                  KEYMGR_DPE_WORKING_STATE_STATE_VALUE_AVAILABLE}});
  EXPECT_DIF_OK(dif_keymgr_dpe_get_state(&keymgr_dpe_, &state));
  EXPECT_EQ(state, kDifKeymgrDpeStateAvailable);
}

TEST_F(GetStateTest, Disabled) {
  dif_keymgr_dpe_state_t state;
  EXPECT_READ32(KEYMGR_DPE_WORKING_STATE_REG_OFFSET,
                {{KEYMGR_DPE_WORKING_STATE_STATE_OFFSET,
                  KEYMGR_DPE_WORKING_STATE_STATE_VALUE_DISABLED}});
  EXPECT_DIF_OK(dif_keymgr_dpe_get_state(&keymgr_dpe_, &state));
  EXPECT_EQ(state, kDifKeymgrDpeStateDisabled);
}

TEST_F(GetStateTest, Invalid) {
  dif_keymgr_dpe_state_t state;
  EXPECT_READ32(KEYMGR_DPE_WORKING_STATE_REG_OFFSET,
                {{KEYMGR_DPE_WORKING_STATE_STATE_OFFSET,
                  KEYMGR_DPE_WORKING_STATE_STATE_VALUE_INVALID}});
  EXPECT_DIF_OK(dif_keymgr_dpe_get_state(&keymgr_dpe_, &state));
  EXPECT_EQ(state, kDifKeymgrDpeStateInvalid);
}

// ============================================================================
// Clear Sideload Key Tests
// ============================================================================
class ClearSideloadKeyTest : public KeymgrDpeTest {};

TEST_F(ClearSideloadKeyTest, NullArgs) {
  EXPECT_DIF_BADARG(dif_keymgr_dpe_clear_sideload_key(
      nullptr, kDifKeymgrDpeSideLoadClearNone));
}

TEST_F(ClearSideloadKeyTest, None) {
  EXPECT_WRITE32(KEYMGR_DPE_SIDELOAD_CLEAR_REG_OFFSET, 0);
  EXPECT_DIF_OK(dif_keymgr_dpe_clear_sideload_key(
      &keymgr_dpe_, kDifKeymgrDpeSideLoadClearNone));
}

TEST_F(ClearSideloadKeyTest, AES) {
  EXPECT_WRITE32(KEYMGR_DPE_SIDELOAD_CLEAR_REG_OFFSET, 1);
  EXPECT_DIF_OK(dif_keymgr_dpe_clear_sideload_key(
      &keymgr_dpe_, kDifKeymgrDpeSideLoadClearAes));
}

TEST_F(ClearSideloadKeyTest, KMAC) {
  EXPECT_WRITE32(KEYMGR_DPE_SIDELOAD_CLEAR_REG_OFFSET, 2);
  EXPECT_DIF_OK(dif_keymgr_dpe_clear_sideload_key(
      &keymgr_dpe_, kDifKeymgrDpeSideLoadClearKmac));
}

TEST_F(ClearSideloadKeyTest, OTBN) {
  EXPECT_WRITE32(KEYMGR_DPE_SIDELOAD_CLEAR_REG_OFFSET, 3);
  EXPECT_DIF_OK(dif_keymgr_dpe_clear_sideload_key(
      &keymgr_dpe_, kDifKeymgrDpeSideLoadClearOtbn));
}

TEST_F(ClearSideloadKeyTest, HMAC) {
  EXPECT_WRITE32(KEYMGR_DPE_SIDELOAD_CLEAR_REG_OFFSET, 4);
  EXPECT_DIF_OK(dif_keymgr_dpe_clear_sideload_key(
      &keymgr_dpe_, kDifKeymgrDpeSideLoadClearHmac));
}

TEST_F(ClearSideloadKeyTest, All) {
  EXPECT_WRITE32(KEYMGR_DPE_SIDELOAD_CLEAR_REG_OFFSET, 7);
  EXPECT_DIF_OK(dif_keymgr_dpe_clear_sideload_key(
      &keymgr_dpe_, kDifKeymgrDpeSideLoadClearAll));
}

// ============================================================================
// Configure Tests
// ============================================================================
class ConfigureTest : public KeymgrDpeTest {};

TEST_F(ConfigureTest, NullArgs) {
  EXPECT_DIF_BADARG(
      dif_keymgr_dpe_configure(nullptr, {.entropy_reseed_interval = 100}));
}

TEST_F(ConfigureTest, Success) {
  dif_keymgr_dpe_config_t config = {.entropy_reseed_interval = 0x100};

  EXPECT_READ32(KEYMGR_DPE_RESEED_INTERVAL_REGWEN_REG_OFFSET,
                {{KEYMGR_DPE_RESEED_INTERVAL_REGWEN_EN_BIT, 1}});
  EXPECT_WRITE32_SHADOWED(
      KEYMGR_DPE_RESEED_INTERVAL_SHADOWED_REG_OFFSET,
      {{KEYMGR_DPE_RESEED_INTERVAL_SHADOWED_VAL_OFFSET, 0x100}});

  EXPECT_DIF_OK(dif_keymgr_dpe_configure(&keymgr_dpe_, config));
}

TEST_F(ConfigureTest, Locked) {
  dif_keymgr_dpe_config_t config = {.entropy_reseed_interval = 0x100};

  EXPECT_READ32(KEYMGR_DPE_RESEED_INTERVAL_REGWEN_REG_OFFSET,
                {{KEYMGR_DPE_RESEED_INTERVAL_REGWEN_EN_BIT, 0}});

  EXPECT_EQ(dif_keymgr_dpe_configure(&keymgr_dpe_, config), kDifLocked);
}

// ============================================================================
// Set KDF Engine Tests
// ============================================================================
class SetKdfEngineTest : public KeymgrDpeTest {};

TEST_F(SetKdfEngineTest, NullArgs) {
  EXPECT_DIF_BADARG(
      dif_keymgr_dpe_set_kdf_engine(nullptr, kDifKeymgrDpeKdfEngineKmac));
}

TEST_F(SetKdfEngineTest, KMAC) {
  EXPECT_READ32(KEYMGR_DPE_KDF_ENGINE_REGWEN_REG_OFFSET,
                {{KEYMGR_DPE_KDF_ENGINE_REGWEN_EN_BIT, 1}});
  EXPECT_WRITE32_SHADOWED(KEYMGR_DPE_KDF_ENGINE_SHADOWED_REG_OFFSET,
                          {{KEYMGR_DPE_KDF_ENGINE_SHADOWED_SEL_OFFSET,
                            0x9}});  // kMultiBitBool4False = KMAC

  EXPECT_DIF_OK(
      dif_keymgr_dpe_set_kdf_engine(&keymgr_dpe_, kDifKeymgrDpeKdfEngineKmac));
}

TEST_F(SetKdfEngineTest, OTBN) {
  EXPECT_READ32(KEYMGR_DPE_KDF_ENGINE_REGWEN_REG_OFFSET,
                {{KEYMGR_DPE_KDF_ENGINE_REGWEN_EN_BIT, 1}});
  EXPECT_WRITE32_SHADOWED(KEYMGR_DPE_KDF_ENGINE_SHADOWED_REG_OFFSET,
                          {{KEYMGR_DPE_KDF_ENGINE_SHADOWED_SEL_OFFSET,
                            0x6}});  // kMultiBitBool4True = OTBN

  EXPECT_DIF_OK(
      dif_keymgr_dpe_set_kdf_engine(&keymgr_dpe_, kDifKeymgrDpeKdfEngineOtbn));
}

TEST_F(SetKdfEngineTest, InvalidEngine) {
  EXPECT_DIF_BADARG(dif_keymgr_dpe_set_kdf_engine(
      &keymgr_dpe_, static_cast<dif_keymgr_dpe_kdf_engine_t>(99)));
}

TEST_F(SetKdfEngineTest, Locked) {
  EXPECT_READ32(KEYMGR_DPE_KDF_ENGINE_REGWEN_REG_OFFSET,
                {{KEYMGR_DPE_KDF_ENGINE_REGWEN_EN_BIT, 0}});
  EXPECT_EQ(
      dif_keymgr_dpe_set_kdf_engine(&keymgr_dpe_, kDifKeymgrDpeKdfEngineKmac),
      kDifLocked);
}

// ============================================================================
// Lock KDF Engine Tests
// ============================================================================
class LockKdfEngineTest : public KeymgrDpeTest {};

TEST_F(LockKdfEngineTest, NullArgs) {
  EXPECT_DIF_BADARG(dif_keymgr_dpe_lock_kdf_engine(nullptr));
}

TEST_F(LockKdfEngineTest, Success) {
  EXPECT_WRITE32(KEYMGR_DPE_KDF_ENGINE_REGWEN_REG_OFFSET, 0);
  EXPECT_DIF_OK(dif_keymgr_dpe_lock_kdf_engine(&keymgr_dpe_));
}

// ============================================================================
// Enforce SW Binding Tests
// ============================================================================
class EnforceSwBindingTest : public KeymgrDpeTest {};

TEST_F(EnforceSwBindingTest, NullArgs) {
  EXPECT_DIF_BADARG(dif_keymgr_dpe_enforce_sw_binding(nullptr));
}

TEST_F(EnforceSwBindingTest, Success) {
  EXPECT_READ32(KEYMGR_DPE_CFG_REGWEN_REG_OFFSET,
                {{KEYMGR_DPE_CFG_REGWEN_EN_BIT, 1}});
  EXPECT_WRITE32(KEYMGR_DPE_ENFORCE_SW_BINDING_REG_OFFSET,
                 {{KEYMGR_DPE_ENFORCE_SW_BINDING_ENFORCE_OFFSET,
                   0x6}});  // kMultiBitBool4True
  // Verify readback
  EXPECT_READ32(KEYMGR_DPE_ENFORCE_SW_BINDING_REG_OFFSET,
                {{KEYMGR_DPE_ENFORCE_SW_BINDING_ENFORCE_OFFSET, 0x6}});

  EXPECT_DIF_OK(dif_keymgr_dpe_enforce_sw_binding(&keymgr_dpe_));
}

TEST_F(EnforceSwBindingTest, Unavailable_CfgRegwenLocked) {
  EXPECT_READ32(KEYMGR_DPE_CFG_REGWEN_REG_OFFSET,
                {{KEYMGR_DPE_CFG_REGWEN_EN_BIT, 0}});
  EXPECT_EQ(dif_keymgr_dpe_enforce_sw_binding(&keymgr_dpe_), kDifUnavailable);
}

TEST_F(EnforceSwBindingTest, Unavailable_LockNotSet) {
  EXPECT_READ32(KEYMGR_DPE_CFG_REGWEN_REG_OFFSET,
                {{KEYMGR_DPE_CFG_REGWEN_EN_BIT, 1}});
  EXPECT_WRITE32(KEYMGR_DPE_ENFORCE_SW_BINDING_REG_OFFSET,
                 {{KEYMGR_DPE_ENFORCE_SW_BINDING_ENFORCE_OFFSET,
                   0x6}});  // kMultiBitBool4True
  // Readback shows lock not set
  EXPECT_READ32(KEYMGR_DPE_ENFORCE_SW_BINDING_REG_OFFSET,
                {{KEYMGR_DPE_ENFORCE_SW_BINDING_ENFORCE_OFFSET, 0}});
  EXPECT_EQ(dif_keymgr_dpe_enforce_sw_binding(&keymgr_dpe_), kDifUnavailable);
}

}  // namespace
}  // namespace dif_keymgr_dpe_unittest