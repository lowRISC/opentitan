// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

class hmac_common_vseq extends hmac_base_vseq;
  `uvm_object_utils(hmac_common_vseq)

  rand bit trig_rst_during_hash;

  // Fault injection: whether HMAC mode is enabled, and whether the fault hits an ongoing operation.
  bit fi_hmac_en;
  bit fi_mid_op;

  // Constraints
  extern constraint trig_rst_during_hash_c;
  extern constraint num_trans_c;

  // Standard SV/UVM methods
  extern function new(string name="");
  extern task pre_start();
  extern task body();

  // Class specific methods
  extern task wait_to_issue_reset(uint reset_delay_bound);
  extern task sec_cm_inject_fault(sec_cm_base_if_proxy if_proxy);
  extern task check_sec_cm_fi_resp(sec_cm_base_if_proxy if_proxy);
endclass : hmac_common_vseq


constraint hmac_common_vseq::trig_rst_during_hash_c {
  trig_rst_during_hash dist {
    1 :/ 1,
    0 :/ 9
  };
}

constraint hmac_common_vseq::num_trans_c {
  num_trans inside {[1:3]};
}

function hmac_common_vseq::new(string name="");
  super.new(name);
endfunction : new

task hmac_common_vseq::pre_start();
  do_hmac_init = 1'b0;
  super.pre_start();
endtask : pre_start

task hmac_common_vseq::body();
  run_common_vseq_wrapper(num_trans);
endtask : body

task hmac_common_vseq::wait_to_issue_reset(uint reset_delay_bound);
  `DV_CHECK_MEMBER_RANDOMIZE_FATAL(trig_rst_during_hash)

  if (trig_rst_during_hash) begin
    // In hmac_core, the FSM `StPushToMsgFifo` only spans around 20 clock cycles in the entire
    // hashing process. So to ensure hmac won't corrupt if reset is issued during
    // `StPushToMsgFifo` state, this task try to issue reset (with a large possibility) during
    // `StPushToMsgFifo` state.
    wait (cfg.hash_process_triggered == 1);
    super.wait_to_issue_reset($urandom_range(100, 150));
    #($urandom_range(0, cfg.clk_rst_vif.clk_period_ps) * 1ps);
  end else begin
    super.wait_to_issue_reset(reset_delay_bound);
  end
  cfg.hash_process_triggered = 0;
endtask : wait_to_issue_reset

// Run a hash before injecting the fault, so that the lock-up checks have something to observe:
// either inject while the operation is ongoing, or let it complete so that the digest is non-zero.
task hmac_common_vseq::sec_cm_inject_fault(sec_cm_base_if_proxy if_proxy);
  bit [TL_DW-1:0] word;
  bit [TL_DW-1:0] digest[16];

  fi_hmac_en = $urandom_range(0, 1);
  fi_mid_op  = $urandom_range(0, 1);
  `uvm_info(`gfn, $sformatf("FI: hmac_en=%0b mid_op=%0b", fi_hmac_en, fi_mid_op), UVM_LOW)

  hmac_init(.hmac_en(fi_hmac_en));
  // Drive CMD and the message FIFO directly: with the scoreboard disabled, the RAL mirror is not
  // updated, so the base helpers would expect an error.
  csr_wr(.ptr(ral.cmd), .value(1'b1 << HashStart));
  repeat ($urandom_range(1, 64)) begin
    word = $urandom();
    tl_access(.addr(ral.get_addr_from_offset(HMAC_MSG_FIFO_BASE)), .write(1'b1),
              .data(word), .mask('1), .blocking(1'b1));
  end
  csr_wr(.ptr(ral.cmd), .value(1'b1 << HashProcess));

  if (fi_mid_op) begin
    // The final block alone takes more than 64 cycles, so the operation is still ongoing.
    cfg.clk_rst_vif.wait_clks($urandom_range(1, 50));
    `DV_CHECK_EQ(cfg.intr_vif.pins[HmacDone], 1'b0, "operation completed before the fault")
  end else begin
    csr_spinwait(.ptr(ral.intr_state.hmac_done), .exp_data(1'b1));
    csr_rd_digest(digest);
    `DV_CHECK_NE(digest.or(), '0, "digest is zero before the fault")
    csr_wr(.ptr(ral.intr_state), .value(1'b1 << HmacDone));
  end

  super.sec_cm_inject_fault(if_proxy);
endtask : sec_cm_inject_fault

// After a fatal fault, HMAC must lock up until the next reset: the digest registers read as zero
// and no operation completes.
task hmac_common_vseq::check_sec_cm_fi_resp(sec_cm_base_if_proxy if_proxy);
  bit [TL_DW-1:0] digest[16];
  bit [TL_DW-1:0] intr_state;

  // Check that the fatal alert is triggered and keeps firing.
  super.check_sec_cm_fi_resp(if_proxy);

  // The digest registers must read as zero.
  csr_rd_digest(digest);
  foreach (digest[i]) begin
    `DV_CHECK_EQ(digest[i], '0, $sformatf("digest[%0d] not zero after fatal fault", i))
  end

  // Check that HMAC never completes an operation: the ongoing one if the fault hit it, otherwise a
  // newly started one on an empty message.
  if (!fi_mid_op) begin
    hmac_init(.hmac_en(fi_hmac_en));
    csr_wr(.ptr(ral.cmd), .value(1'b1 << HashStart));
    csr_wr(.ptr(ral.cmd), .value(1'b1 << HashProcess));
  end
  // An HMAC/SHA-2 256 operation on up to 256 bytes completes in well under 1000 cycles.
  cfg.clk_rst_vif.wait_clks(1000);
  csr_rd(.ptr(ral.intr_state), .value(intr_state));
  `DV_CHECK_EQ(intr_state[HmacDone], 1'b0, "hmac_done raised after fatal fault")
endtask : check_sec_cm_fi_resp
