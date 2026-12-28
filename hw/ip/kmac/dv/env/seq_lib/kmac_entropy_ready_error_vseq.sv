// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

class kmac_entropy_ready_error_vseq extends kmac_app_vseq;

  `uvm_object_utils(kmac_entropy_ready_error_vseq)
  `uvm_object_new

  // Set while a reseed started by wait_entropy_ready waits for its seed
  bit seed_pending;

  // Issue #15140, currently only confirmed the app interface behavior.
  constraint en_app_c {
    en_app == 1;
  }

  // The keymgr session runs a KMAC operation, which needs STATUS.entropy_ready. With masking a
  // reseed in SW mode waits for software to write the seed, so the request can be sent meanwhile.
  constraint entropy_not_ready_c {
    app_mode == AppKeymgr;
    entropy_mode == EntropyModeSw;
    ignore_cmd_entropy_req == 0;
    lock_entropy_cfg == 0;
  }

  // Replaces the base constraint, which turns Entropy Boot Mode off for a KMAC operation. Without
  // masking STATUS.entropy_ready is the inverse of entropy_boot_mode, so the mode stays on.
  constraint entropy_boot_mode_c {
    entropy_boot_mode == !cfg.enable_masking;
  }

  virtual task pre_start();
    `DV_CHECK_FATAL(cfg.enable_full_kmac, "This sequence requires EnFullKmac == 1")
    super.pre_start();
  endtask

  virtual task body();
    super.body();
    // Leave the PRNG ready for whatever runs next
    finish_reseed();
  endtask

  // The entropy configuration can only be written once the reseed left by the previous
  // operation has finished
  virtual task kmac_init(bit wait_init = 1, bit keymgr_app_intf = 0);
    finish_reseed();
    super.kmac_init(wait_init, keymgr_app_intf);
  endtask

  // Make sure the PRNG is not ready instead of waiting for it, so that the keymgr request is
  // rejected. With masking, start a reseed from a ready PRNG and leave it waiting for its seed.
  virtual task wait_entropy_ready();
    if (cfg.enable_masking) begin
      super.wait_entropy_ready();
      csr_wr(.ptr(ral.cmd.entropy_req), .value(1'b1));
      csr_spinwait(.ptr(ral.status.entropy_reseeding), .exp_data(1'b1));
      seed_pending = 1;
    end
  endtask

  // Write the seed that a reseed left by wait_entropy_ready waits for, and wait for the PRNG
  protected task finish_reseed();
    if (seed_pending) begin
      provide_sw_entropy();
      csr_spinwait(.ptr(ral.status.entropy_ready), .exp_data(1'b1));
      seed_pending = 0;
    end
  endtask

endclass
