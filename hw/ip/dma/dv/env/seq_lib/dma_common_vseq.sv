// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// This sequence is used to run register tests. The type of register test to be run can
// be selected via run args.
// run_common_vseq_wrapper is inherited from cip_base_vseq which has all the common sequences
// that can be run for a CIP compliant IP.
class dma_common_vseq extends dma_base_vseq;
  `uvm_object_utils(dma_common_vseq)
  `uvm_object_new

  constraint num_trans_c { num_trans inside {[1:2]}; }

  // for this vseq, $value$plusargs "+en_scb=0" is defined in dma_sim_cfg.hjson
  // disable dma_monitor and dma_scoreboard since they can not handle this test

  virtual task body();
    `uvm_info(`gfn, "\n--> start of dma_common_vseq", UVM_DEBUG)
    run_common_vseq_wrapper(num_trans);
    `uvm_info(`gfn, "\n--> end of dma_common_vseq", UVM_DEBUG)
  endtask : body

  // The ctrl_state clock stops while idle; a hardware-handshake operation with triggers disabled
  // keeps it running without bus traffic for fault injection
  virtual task sec_cm_inject_fault(sec_cm_pkg::sec_cm_base_if_proxy if_proxy);
    if (if_proxy.sec_cm_type == sec_cm_pkg::SecCmPrimSparseFsmFlop) begin
      csr_wr(ral.handshake_intr_enable, '0);
      set_control(.opcode(OpcCopy), .initial_transfer(1'b1), .handshake(1'b1), .go(1'b1));
    end
    super.sec_cm_inject_fault(if_proxy);
  endtask : sec_cm_inject_fault

  // PRIM_FLOP_SPARSE_FSM uses separate ctrl_state_q and primitive flops the proxy cannot restore.
  // Restore both to the pre-injection DmaIdle state for the next gated clock edge.
  virtual task sec_cm_restore_fault(sec_cm_pkg::sec_cm_base_if_proxy if_proxy);
    if (if_proxy.sec_cm_type == sec_cm_pkg::SecCmPrimSparseFsmFlop) begin
      string state_paths[2] = '{{if_proxy.path, ".u_state_flop.q_o"},
                                {get_parent_hier(if_proxy.path), ".ctrl_state_q"}};
      foreach (state_paths[i]) begin
        `uvm_info(`gfn, $sformatf("Depositing DmaIdle at %s", state_paths[i]), UVM_LOW)
        `DV_CHECK(uvm_hdl_deposit(state_paths[i], DmaIdle))
      end
    end else begin
      super.sec_cm_restore_fault(if_proxy);
    end
  endtask : sec_cm_restore_fault

endclass : dma_common_vseq
