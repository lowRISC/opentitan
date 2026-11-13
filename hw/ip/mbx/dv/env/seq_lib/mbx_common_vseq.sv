// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

class mbx_common_vseq extends mbx_base_vseq;
  `uvm_object_utils(mbx_common_vseq)

  constraint num_trans_c {
    num_trans inside {[1:2]};
  }

  // Standard SV/UVM methods
  extern function new(string name = "");
  extern virtual task body();
endclass : mbx_common_vseq


function mbx_common_vseq::new(string name = "");
  super.new(name);
endfunction : new

task mbx_common_vseq::body();
  run_common_vseq_wrapper(num_trans);
endtask : body
