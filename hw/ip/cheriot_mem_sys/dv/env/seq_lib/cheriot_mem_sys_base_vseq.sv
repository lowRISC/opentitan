// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

class cheriot_mem_sys_base_vseq extends cip_base_vseq #(
    .RAL_T               (cheriot_mem_sys_regs_reg_block),
    .CFG_T               (cheriot_mem_sys_env_cfg),
    .COV_T               (cheriot_mem_sys_env_cov),
    .VIRTUAL_SEQUENCER_T (cheriot_mem_sys_virtual_sequencer)
  );
  `uvm_object_utils(cheriot_mem_sys_base_vseq)

  // various knobs to enable certain routines
  bit do_cheriot_mem_sys_init = 1'b1;

  `uvm_object_new

  virtual task dut_init(string reset_kind = "HARD");
    super.dut_init(reset_kind);
    if (do_cheriot_mem_sys_init) cheriot_mem_sys_init();
  endtask

  virtual task dut_shutdown();
    // check for pending CHERIoT operations and wait for them to complete
    // TODO
  endtask

  // setup basic CHERIoT features
  virtual task cheriot_mem_sys_init();
  endtask

endclass : cheriot_mem_sys_base_vseq
