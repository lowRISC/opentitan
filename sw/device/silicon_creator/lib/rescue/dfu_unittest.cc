// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/silicon_creator/lib/rescue/dfu.h"

#include <cstring>
#include <vector>

#include "gtest/gtest.h"
#include "sw/device/silicon_creator/lib/drivers/usb.h"
#include "sw/device/silicon_creator/lib/error.h"
#include "sw/device/silicon_creator/lib/rescue/rescue.h"

namespace dfu_unittest {
namespace {

// The fake rescue stages this many bytes with this value for each upload.
constexpr size_t kStagedLen = 128;
constexpr uint8_t kStagedByte = 0xa5;

// Results of the fake rescue functions for the two owner modes.
rom_error_t owner_page_result;
rom_error_t owner_block_result;

// The number of blocks that the fake rescue received.
int received_blocks;

// The last transfer and the last result that were given to the transport.
struct Transfer {
  usb_dir_t dir;
  std::vector<uint8_t> data;
} transfer;
rom_error_t transport_result;

extern "C" {
rom_error_t rescue_validate_mode(uint32_t mode, rescue_state_t *state) {
  if (mode == kRescueModeOwnerBlock && owner_block_result != kErrorOk) {
    return owner_block_result;
  }
  state->mode = static_cast<rescue_mode_t>(mode);
  return kErrorOk;
}

rom_error_t rescue_send_handler(rescue_state_t *state) {
  if (state->mode == kRescueModeOwnerPage0 &&
      owner_page_result != kErrorRescueSendStart) {
    return owner_page_result;
  }
  state->staged_len = kStagedLen;
  memset(state->data, kStagedByte, kStagedLen);
  return kErrorRescueSendStart;
}

rom_error_t rescue_recv_handler(rescue_state_t *state) {
  ++received_blocks;
  return kErrorOk;
}

void dfu_transport_data(dfu_ctx_t *ctx, usb_dir_t dir, void *data, size_t len,
                        usb_transfer_flags_t flags) {
  const uint8_t *bytes = static_cast<uint8_t *>(data);
  transfer = {dir, {bytes, bytes + len}};
}

rom_error_t dfu_transport_setupdata(dfu_ctx_t *ctx, usb_setup_data_t *setup) {
  return kErrorOk;
}

void dfu_transport_result(dfu_ctx_t *ctx, rom_error_t result) {
  transport_result = result;
}
}

class DfuTest : public testing::Test {
 protected:
  DfuTest() {
    ctx_.dfu_state = kDfuStateIdle;
    ctx_.state.nvm_limit = 1;
    owner_page_result = kErrorRescueSendStart;
    owner_block_result = kErrorOk;
    received_blocks = 0;
  }

  // Both functions return the result that is reported to the host.
  rom_error_t SetMode(uint32_t mode) {
    return Setup({kUsbReqTypeVendor, kDfuVendorSetMode,
                  static_cast<uint16_t>(mode >> 16),
                  static_cast<uint16_t>(mode), 0});
  }

  rom_error_t Request(dfu_req_t request, uint16_t length) {
    bool in = request == kDfuReqUpLoad || request == kDfuReqGetStatus ||
              request == kDfuReqGetState;
    uint8_t type = kUsbReqTypeClass | kUsbReqTypeInterface |
                   (in ? kUsbReqTypeDirDevToHost : kUsbReqTypeDirHostToDev);
    return Setup({type, static_cast<uint8_t>(request), 0, 0, length});
  }

  rom_error_t Setup(usb_setup_data_t setup) {
    dfu_protocol_handler(&ctx_, 0, kUsbTransferFlagsSetupData, &setup);
    return transport_result;
  }

  dfu_ctx_t ctx_ = {};
};

TEST_F(DfuTest, UploadStagedData) {
  EXPECT_EQ(SetMode(kRescueModeOwnerPage0), kErrorOk);
  EXPECT_EQ(Request(kDfuReqUpLoad, 2048), kErrorOk);
  EXPECT_EQ(transfer.dir, kUsbDirIn);
  EXPECT_EQ(transfer.data, std::vector<uint8_t>(kStagedLen, kStagedByte));
}

// If the owner page cannot be read, the host can still send an owner block.
TEST_F(DfuTest, StagingErrorRefusesUpload) {
  owner_page_result = kErrorUnknown;
  EXPECT_EQ(SetMode(kRescueModeOwnerPage0), kErrorOk);
  EXPECT_EQ(Request(kDfuReqUpLoad, 2048), kErrorUsbBadSetup);
  EXPECT_EQ(ctx_.dfu_state, kDfuStateError);
  EXPECT_EQ(Request(kDfuReqClrStatus, 0), kErrorOk);
  EXPECT_EQ(Request(kDfuReqDnLoad, 2048), kErrorOk);
  EXPECT_EQ(transfer.dir, kUsbDirOut);
  EXPECT_EQ(transfer.data.size(), 2048);
}

// If an owner block is not accepted either, the mode is refused. The data of
// the previous mode must not be sent.
TEST_F(DfuTest, StagingErrorRefusesMode) {
  EXPECT_EQ(SetMode(kRescueModeBootLog), kErrorOk);
  owner_page_result = kErrorUnknown;
  owner_block_result = kErrorRescueBadMode;
  EXPECT_EQ(SetMode(kRescueModeOwnerPage0), kErrorUsbBadSetup);
  EXPECT_EQ(Request(kDfuReqUpLoad, 2048), kErrorUsbBadSetup);
}

TEST_F(DfuTest, GetStateInIdle) {
  EXPECT_EQ(SetMode(kRescueModeFirmware), kErrorOk);
  EXPECT_EQ(Request(kDfuReqGetState, 1), kErrorOk);
  EXPECT_EQ(transfer.dir, kUsbDirIn);
  EXPECT_EQ(transfer.data, std::vector<uint8_t>({kDfuStateIdle}));
  EXPECT_EQ(Request(kDfuReqDnLoad, 2048), kErrorOk);
}

// DFU_GETSTATE must leave dfuDNLOAD-SYNC, because the end of its answer would
// otherwise count as the end of a data block.
TEST_F(DfuTest, GetStateDuringDownload) {
  EXPECT_EQ(SetMode(kRescueModeFirmware), kErrorOk);
  EXPECT_EQ(Request(kDfuReqDnLoad, 2048), kErrorOk);
  EXPECT_EQ(Request(kDfuReqGetState, 1), kErrorOk);
  EXPECT_EQ(transfer.dir, kUsbDirIn);
  size_t length = transfer.data.size();
  EXPECT_EQ(length, 1);
  dfu_protocol_handler(&ctx_, 0, kUsbTransferFlagsDone, &length);
  EXPECT_EQ(received_blocks, 0);
}

// DFU_CLRSTATUS is only allowed in dfuERROR. The refusal is an error that the
// host can clear.
TEST_F(DfuTest, ClearStatusInIdle) {
  EXPECT_EQ(Request(kDfuReqClrStatus, 0), kErrorUsbBadSetup);
  EXPECT_EQ(Request(kDfuReqGetStatus, 6), kErrorOk);
  EXPECT_EQ(transfer.data, std::vector<uint8_t>({kDfuErrStalledPkt, 100, 0, 0,
                                                 kDfuStateError, 0}));
  EXPECT_EQ(Request(kDfuReqClrStatus, 0), kErrorOk);
  EXPECT_EQ(ctx_.dfu_state, kDfuStateIdle);
  EXPECT_EQ(ctx_.dfu_error, kDfuErrOk);
}

}  // namespace
}  // namespace dfu_unittest
