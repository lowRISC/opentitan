// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
//
// What a test and the environment tell each other while a test runs (cfg.run). Configuration stays
// in cheriot_mem_sys_env_cfg; this holds only run-time state, each field with its one writer.
class cheriot_mem_sys_run_state extends uvm_object;
  `uvm_object_utils(cheriot_mem_sys_run_state)
  `uvm_object_new

  // Written by tbre_store_race_vseq once its race has happened. Read by the scoreboard, which
  // then allows the CorruptRace twin's planted fault on the next meta SRAM comparison.
  bit          race_complete;

  // Written by trvk_fault_vseq around a forced TRVK fault. Read by the reference model, which
  // then allows either tag for that one granule (the fault is declared stimulus, not read from
  // the DUT).
  bit          trvk_fault_arm;
  bit [31:0]   trvk_fault_addr;

  // Written by the scoreboard: every fatal_fault alert handshake, whatever it expected. Read by
  // trvk_fault_vseq to tell whether a fault it planted was alerted.
  int unsigned fatal_alerts_seen;
endclass
