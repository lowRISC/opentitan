// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
//
// This sequence enables entropy refresh by changing the `entropy_refresh_c` constraint:
// 1). Allow `hash_threshold` to be any random value, mostly small enough for the hash count to
//     reach it.
// 2). Allow `hash_cnt_clr` to clear the current hash_cnt.
// 2). Allow `entropy_req` to request another entropy data.
class kmac_entropy_refresh_vseq extends kmac_app_with_partial_data_vseq;

  `uvm_object_utils(kmac_entropy_refresh_vseq)
  `uvm_object_new

  constraint entropy_refresh_c {
    hash_threshold dist {0 :/ 1, [1:8] :/ 6, [9:$] :/ 3};
    hash_cnt_clr dist {0 :/ 19, 1 :/ 1};
    entropy_req  dist {0 :/ 19, 1 :/ 1};
  }

  virtual task pre_start();
    `DV_CHECK_FATAL(cfg.enable_full_kmac, "This sequence requires EnFullKmac == 1")
    super.pre_start();
  endtask

endclass
