// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
//
// This sequence enables entropy refresh by changing the `entropy_refresh_c` constraint:
// 1). Allow `hash_threshold` to be any random value.
// 2). Allow `hash_cnt_clr` to clear the current hash_cnt.
// 2). Allow `entropy_req` to request another entropy data.
class kmac_entropy_refresh_vseq extends kmac_app_with_partial_data_vseq;

  `uvm_object_utils(kmac_entropy_refresh_vseq)
  `uvm_object_new

  constraint entropy_refresh_c {
    // 0 disables the refresh. Each hash adds at most one to the count, so from a cleared count a
    // threshold above num_trans is not reached.
    hash_threshold dist {0 :/ 1, [1:num_trans] :/ 1, [num_trans + 1:$] :/ 1};
    hash_cnt_clr dist {0 :/ 19, 1 :/ 1};
    entropy_req  dist {0 :/ 19, 1 :/ 1};
  }

  virtual task pre_start();
    `DV_CHECK_FATAL(cfg.enable_full_kmac, "This sequence requires EnFullKmac == 1")
    super.pre_start();
  endtask

endclass
