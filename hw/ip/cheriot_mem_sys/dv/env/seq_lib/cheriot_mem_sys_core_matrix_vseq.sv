// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
//
// Directed mode/region/size/opcode matrix, including external data-port errors.
// Tagged stores use whole words; partial writes carry no capability tag.
class cheriot_mem_sys_core_matrix_vseq extends cheriot_mem_sys_feature_vseq;
  `uvm_object_utils(cheriot_mem_sys_core_matrix_vseq)
  `uvm_object_new

  // The tag filter forwards an ordinary data access to the external responder.
  // Keep the low address bits equal and write all four words before reading any
  // back, so losing an upper address bit cannot pass a write/read round trip.
  protected task check_untagged_addresses();
    int unsigned banks[$] = '{0, 1, 2, 3};
    bit [31:0] addr, payload[4], data;
    bit tag, err;
    repeat (8) begin
      `DV_CHECK_STD_RANDOMIZE_WITH_FATAL(addr,
          addr inside {[UntaggedBase:DataErrBase - 4]};
          addr[2:0] == 0;)
      banks.shuffle();
      foreach (banks[i]) begin
        int unsigned bank = banks[i];
        addr[31:30] = bank[1:0];
        payload[bank] = $urandom;
        payload[bank][1:0] = bank[1:0];
        core_store(addr, 2, payload[bank], err);
        `DV_CHECK_EQ_FATAL(err, 0, "untagged word write must succeed")
      end
      banks.shuffle();
      foreach (banks[i]) begin
        int unsigned bank = banks[i];
        addr[31:30] = bank[1:0];
        core_load(addr, 2, 0, data, tag, err);
        `DV_CHECK_EQ_FATAL(err, 0, "untagged word read must succeed")
        `DV_CHECK_EQ_FATAL(data, payload[bank], "read must return the word at the full address")
        `DV_CHECK_EQ_FATAL(tag, 0, "ordinary granule-aligned read must be untagged")
      end
    end
    `uvm_info(`gfn, "32 untagged address readbacks checked", UVM_LOW)
  endtask

  virtual task body();
    bit [31:0] addr[4] = '{MainSramBase + 32'h100, NvmBase + 32'h100,
                           UntaggedBase + 32'h100, DataErrBase};
    prim_mubi_pkg::mubi4_t modes[2] = '{prim_mubi_pkg::MuBi4True, prim_mubi_pkg::MuBi4False};
    tlul_pkg::tl_a_op_e ops[3] = '{tlul_pkg::Get, tlul_pkg::PutFullData,
                                  tlul_pkg::PutPartialData};
    foreach (modes[m]) begin
      wait_quiet();
      if (m == 0) begin
        cheriot_on();
        check_untagged_addresses();
      end else begin
        do_reset(.restore_mode(0));
      end
      foreach (addr[r]) begin
        foreach (ops[o]) begin
          for (int size = 0; size < 3; size++) begin
            for (int fault = 0; fault < 2; fault++) begin
              cheriot_mem_sys_core_item it;
              // Error-region accesses already fail. Plain NVM stores are refused.
              if (fault && (r == 3 || (r == 1 && o != 0))) continue;
              it = core_item(ops[o], addr[r], 2'(size), 32'ha55a_c33c);
              if (fault) m_cored_h_seq.inject(InjErr, addr[r], addr[r] + 4, InjAny);
              core_access(it);
            end
          end
        end
        // Hinted loads and tagged full stores, with and without an external error.
        for (int fault = 0; fault < 2; fault++) begin
          if (fault && r == 3) continue;
          if (fault) m_cored_h_seq.inject(InjErr, addr[r], addr[r] + 4, InjReads);
          core_access(core_item(tlul_pkg::Get, addr[r], .tag(1)));
          if (m == 0 && r == 1) begin
            bit e0, e1;
            nvm_program(addr[r], 32'ha55a_c33c, 32'h5aa5_3cc3);
            if (fault) m_cored_h_seq.inject(InjErr, addr[r], addr[r] + 4, InjReads);
            nvm_cap_store_wait(addr[r], 32'ha55a_c33c, 32'h5aa5_3cc3, e0, e1);
          end else begin
            if (fault && r != 1)
              m_cored_h_seq.inject(InjErr, addr[r], addr[r] + 4, InjWrites);
            core_access(core_item(tlul_pkg::PutFullData, addr[r], .data(32'ha55a_c33c), .tag(1)));
          end
        end
      end
    end
    wait_quiet();
  endtask
endclass
