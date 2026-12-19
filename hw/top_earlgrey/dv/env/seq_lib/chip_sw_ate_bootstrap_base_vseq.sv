// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// ATE reads back the result of erase or programming. The ROM stays in its
// bootstrap command loop, since the data under test may be a partial image.
virtual class chip_sw_ate_bootstrap_base_vseq extends chip_sw_base_vseq;
  `uvm_object_new

  protected virtual task finish_spi_bootstrap();
  endtask

  virtual task wait_for_sw_test_done();
    // The ATE sequence completes its checks in body(). Firmware has no pass
    // status to write, but a failure reported by the ROM is still an error.
    `DV_CHECK_NE(cfg.sw_test_status_vif.sw_test_status, SwTestStatusFailed)
  endtask
endclass
