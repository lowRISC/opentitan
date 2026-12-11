// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_HW_IP_CHERIOT_MEM_SYS_DV_CMODEL_CMS_TYPES_H_
#define OPENTITAN_HW_IP_CHERIOT_MEM_SYS_DV_CMODEL_CMS_TYPES_H_

#include <cstdint>

#include "cms_cap.h"
#include "cms_map.h"
#include "cms_rules.h"

namespace cms {
// TL-UL A-channel opcodes.
enum Op : uint8_t { kPutFull = 0, kPutPartial = 1, kGet = 4 };
constexpr uint8_t kMuBi4True = 0x6;

// A tag that may still be open: bit 0 "may be 0", bit 1 "may be 1".
using TagSet = uint8_t;
constexpr TagSet kTag0 = 1, kTag1 = 2, kTagAny = 3;
inline TagSet tag_exact(bool t) { return t ? kTag1 : kTag0; }

// Decode bounds and sealing permissions for revocation checks.
inline uint32_t cap_base(uint32_t addr, uint32_t meta) {
  return cms_cap_base(addr, meta);
}
inline bool cap_sealing(uint32_t meta) { return cms_cap_sealing(meta) != 0; }

// Memory subsystem register offsets.
enum Csr : uint32_t {
  kIntrState = 0x00,
  kIntrEnable = 0x04,
  kIntrTest = 0x08,
  kAlertTest = 0x0c,
  kRecovErrCode = 0x10,
  kFatalErrCode = 0x14,
  kTbreRegwen = 0x18,
  kTbreBase = 0x1c,
  kTbreNum = 0x20,
  kTbreStart = 0x24,
  kTbreStatus = 0x28,
  kTbreEpoch = 0x2c
};

// A request on the core data port, and what the subsystem's host side answered
// for it.
struct CoreReq {
  uint8_t op;  // kGet, kPutFull, kPutPartial
  uint32_t addr;
  uint8_t size;  // 0, 1, 2
  uint8_t mask;
  uint32_t wdata;
  bool tag;       // cored_tag_h2d: a store's tag, a load's capability hint
  uint8_t ena;    // cheriot_ena_i
  bool host_err;  // the crossbar answered d_error
  bool meta_err;  // the meta SRAM answered an error or an integrity fault for
                  // its tag access
  bool bad_integrity =
      false;  // observed core A-channel command/data integrity (WTRC contract)
};

// The response the model expects: the error, the data in the bytes it is sure
// of (rdata_care), and the tag values allowed.
struct CoreExp {
  bool err;
  uint32_t rdata, rdata_care;
  TagSet rtag;
};

// The response to a bitmap window access, and to a register read: the value in
// the bits the model is sure of.
struct BitmapExp {
  bool err;
  uint32_t rdata, rdata_care;
};
struct CsrExp {
  uint32_t rdata, rdata_care;
};

// One transaction on the core data port, with what the bench observed.
struct CoreTxn {
  uint8_t op;  // kGet, kPutFull, kPutPartial
  uint32_t addr;
  uint8_t size;  // 0, 1, 2
  uint8_t mask;
  uint32_t wdata;
  bool tag;       // cored_tag_h2d: a store's tag, a load's capability hint
  uint8_t ena;    // cheriot_ena_i
  bool host_err;  // xbar_main answered d_error (on the WTRC's read for a
                  // capability store to the NVM)
  bool
      meta_err;  // the meta path answered an error (a fault the bench injected)
  // the response
  bool err;
  uint32_t rdata;
  bool rtag;
};

}  // namespace cms
#endif  // OPENTITAN_HW_IP_CHERIOT_MEM_SYS_DV_CMODEL_CMS_TYPES_H_
