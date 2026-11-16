// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// A sequence that runs other sequences one after the other. This *always* re-loads binaries, which
// is different from otbn_multi_vseq where we are cleverer about reloading things.

class otbn_stress_all_vseq extends otbn_base_vseq;
  `uvm_object_utils(otbn_stress_all_vseq)

  `uvm_object_new

  // The sequences that we'll run back-to-back
  string vseq_names[$] = {
    "otbn_dmem_err_vseq",
    "otbn_imem_err_vseq",
    "otbn_single_vseq"
  };

  // Set through require_resettable when an outer sequence supplies random resets, so this sequence
  // and its sub-sequences must not reset
  bit m_must_be_resettable = 1'b0;

  virtual function void do_copy(uvm_object rhs);
    otbn_stress_all_vseq vseq_rhs;
    super.do_copy(rhs);
    if (!$cast(vseq_rhs, rhs)) begin
      `uvm_fatal(get_name(), "Cannot copy from RHS of wrong type.")
    end
    m_must_be_resettable = vseq_rhs.m_must_be_resettable;
    m_external_reset_bound = vseq_rhs.m_external_reset_bound;
  endfunction : do_copy

  // reset_delay_bound is the maximum main clocks before the outer reset
  function void require_resettable(uint reset_delay_bound);
    m_must_be_resettable = 1'b1;
    m_external_reset_bound = reset_delay_bound;
  endfunction : require_resettable

  task body();
    `uvm_info(`gfn, $sformatf("Running %0d sub-sequences", num_trans), UVM_LOW)
    for (int i = 0; i < num_trans; i++) begin
      uvm_sequence   seq;
      otbn_base_vseq otbn_vseq;
      uint           seq_idx = $urandom_range(0, vseq_names.size() - 1);
      string         cur_vseq_name = vseq_names[seq_idx];

      // If we're running as a subsequence of otbn_stress_all_with_rand_reset and i > 0, the
      // previous sequence may have exited on reset. Return before reset release, as the controlling
      // sequence requires.
      if (cfg.under_reset) begin
        report_reset_exit("otbn_stress_all_vseq", "the next sub-sequence");
        return;
      end

      // Locked OTBN must wait for the controlling sequence's reset
      if (m_must_be_resettable && cfg.model_agent_cfg.vif.status == otbn_pkg::StatusLocked) begin
        wait_for_external_reset();
        return;
      end

      seq = create_seq_by_name(cur_vseq_name);
      `downcast(otbn_vseq, seq)

      // Only force a reset at the start of the sequence if OTBN is currently locked (in which case,
      // we wouldn't be able to do anything)
      otbn_vseq.do_apply_reset = (cfg.model_agent_cfg.vif.status == otbn_pkg::StatusLocked);
      otbn_vseq.m_external_reset = m_must_be_resettable;
      otbn_vseq.m_external_reset_bound = m_external_reset_bound;
      otbn_vseq.set_sequencer(p_sequencer);
      otbn_vseq.start(p_sequencer);
    end
  endtask

endclass
