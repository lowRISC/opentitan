// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/silicon_creator/lib/drivers/rram_ctrl.h"

// Resolve the window-relative indices of the table to absolute indices.
#define INFO_PAGE_BASE_(type_)                                        \
  ((type_) == kRramCtrlInfoPageTypeWindowA   ? kRramCtrlEmulPageBaseA \
   : (type_) == kRramCtrlInfoPageTypeWindowB ? kRramCtrlEmulPageBaseB \
                                             : 0)
#define INFO_PAGE_SUBREGION_BASE_(type_)                                      \
  ((type_) == kRramCtrlInfoPageTypeWindowB ? kRramCtrlEmulSubregionsPerWindow \
                                           : 0)

#define INFO_PAGE_STRUCT_DEF_(name_, type_, page_, num_pages_, subregion_) \
  const rram_ctrl_info_page_t name_ = {                                    \
      .type = (type_),                                                     \
      .page_id = INFO_PAGE_BASE_(type_) + (page_),                         \
      .num_pages = (num_pages_),                                           \
      .subregion = INFO_PAGE_SUBREGION_BASE_(type_) + (subregion_),        \
      .subregion_top = (page_) + (num_pages_) - 1,                         \
  };
RRAM_CTRL_INFO_PAGES_DEFINE(INFO_PAGE_STRUCT_DEF_);
#undef INFO_PAGE_STRUCT_DEF_
#undef INFO_PAGE_SUBREGION_BASE_
#undef INFO_PAGE_BASE_
