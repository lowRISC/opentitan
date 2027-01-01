// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/silicon_creator/lib/drivers/rram_ctrl.h"

// Resolve the window-relative page index of the table to an absolute index.
#define INFO_PAGE_BASE_(type_)                                        \
  ((type_) == kRramCtrlInfoPageTypeWindowA   ? kRramCtrlEmulPageBaseA \
   : (type_) == kRramCtrlInfoPageTypeWindowB ? kRramCtrlEmulPageBaseB \
                                             : 0)
#define INFO_PAGE_STRUCT_DEF_(name_, type_, page_, num_pages_) \
  const rram_ctrl_info_page_t name_ = {                        \
      .type = (type_),                                         \
      .page_id = INFO_PAGE_BASE_(type_) + (page_),             \
      .num_pages = (num_pages_),                               \
  };
RRAM_CTRL_INFO_PAGES_DEFINE(INFO_PAGE_STRUCT_DEF_);
#undef INFO_PAGE_STRUCT_DEF_
#undef INFO_PAGE_BASE_
