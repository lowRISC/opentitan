// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// Demote the selected deliberately corrupted comparison exactly once.
class cheriot_mem_sys_negcheck_catcher extends uvm_report_catcher;
  cheriot_mem_sys_env_cfg cfg;

  `uvm_object_new

  function action_e catch();
    if (get_severity() == UVM_ERROR && get_id() == "CMS_EXPECTED_MISMATCH" &&
        cfg.corrupt_applied && cfg.corrupt_detected == 0) begin
      cfg.corrupt_detected++;
      set_severity(UVM_INFO);
      set_message({"expected after the corruption: ", get_message()});
    end
    return THROW;
  endfunction
endclass
