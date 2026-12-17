// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// This sequence walk through all partitions via DAI access and TLUL interface
class otp_ctrl_partition_walk_vseq extends otp_ctrl_base_vseq;
  `uvm_object_utils(otp_ctrl_partition_walk_vseq)

  `uvm_object_new

  virtual task pre_start();
    super.pre_start();
    write_unused_addr = 0;
  endtask

  virtual task body();
    for (int addr = VendorTestOffset / 4; addr < LifeCycleOffset / 4; addr++) begin
      int dai_addr = addr * 4;
      if (is_in_reset()) return;

      `uvm_info(`gfn, $sformatf("writing dai addr %0h", dai_addr), UVM_HIGH)

      // Accesses to gaps between partitions are rejected with an access error.
      if (is_unallocated(dai_addr)) begin
        check_unallocated_addr(dai_addr);

      // granularity of 64 bits
      end else if (is_secret(dai_addr) || is_digest(dai_addr)) begin
        if (addr % 2) continue;
        // DAI writes to a hw digest or a Zeroize marker throw an access error, thus they are not
        // valid operations.
        if ((is_digest(dai_addr) && !is_sw_digest(dai_addr)) ||
            touches_zeroize_marker(dai_addr)) begin
          is_valid_dai_op = 0;
        end
        dai_wr(dai_addr, dai_addr, dai_addr + 1);
        if (!is_digest(dai_addr) && !touches_zeroize_marker(dai_addr)) begin
          dai_rd_check(dai_addr, dai_addr, dai_addr + 1);
        end
        is_valid_dai_op = 1;

      // granularity of 32 bits
      end else begin
        dai_wr(dai_addr, dai_addr);
        dai_rd_check(dai_addr, dai_addr);

        // check reading from tlul interface if it is sw partition
        if (is_sw_part(dai_addr)) begin
          bit [TL_DW-1:0] tlul_val;
          uvm_reg_addr_t tlul_addr = cfg.ral.get_addr_from_offset(get_sw_window_offset(dai_addr));
          tl_access(.addr(tlul_addr), .write(0), .data(tlul_val), .blocking(1));
          `DV_CHECK_EQ(tlul_val, dai_addr,
                       $sformatf("sw parts read out mismatch at tlul_addr %0h, dai_addr %0h",
                                  tlul_addr, dai_addr))
        end
      end
    end
  endtask

  // Check that a DAI write and a DAI read to an address outside of all partitions are rejected.
  virtual task check_unallocated_addr(bit [TL_DW-1:0] addr);
    bit [TL_DW-1:0] rdata0, rdata1;
    is_valid_dai_op = 0;
    dai_wr(addr, $urandom());
    if (is_in_reset()) return;
    csr_rd_check(.ptr(ral.err_code[DaiIdx].err_code), .compare_value(OtpAccessError));
    dai_rd(addr, rdata0, rdata1);
    if (is_in_reset()) return;
    csr_rd_check(.ptr(ral.err_code[DaiIdx].err_code), .compare_value(OtpAccessError));
    `DV_CHECK_EQ(rdata0, 0)
    is_valid_dai_op = 1;
  endtask

endclass
