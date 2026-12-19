// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// combine all gpio seqs (except below seqs) in one seq to run sequentially
// 1. csr seq, which requires scb to be disabled
// 2. gpio_cfg_update_on_fly, which requires zero_delays as it's very timing sensitive
class ${module_instance_name}_stress_all_vseq extends ${module_instance_name}_base_vseq;
  `uvm_object_utils(${module_instance_name}_stress_all_vseq)

  `uvm_object_new

  // Sticky flag set by the reset watcher forked in body(): unlike
  // stop_transaction_generators() / !rst_n, which are only true during the
  // (2-10 clock) rand_reset pulse, this stays set once a reset is seen, so the
  // outer loop can tell a reset happened even after a sub-sequence that
  // aborted on it returns after the pulse is over.
  bit reset_seen = 1'b0;

  task body();
    string seq_names[] = {"${module_instance_name}_smoke_vseq",
                          // "${module_instance_name}_common_vseq",
                          // does not support intr_test as plus_arg disable do_clear_all_interrupts
                          "${module_instance_name}_random_dout_din_vseq",
                          "${module_instance_name}_dout_din_regs_random_rw_vseq",
                          "${module_instance_name}_intr_rand_pgm_vseq",
                          "${module_instance_name}_rand_intr_trigger_vseq",
                          "${module_instance_name}_random_long_reg_writes_reg_reads_vseq",
                          "${module_instance_name}_rand_straps_vseq"};
    // Arm a sticky reset watcher (see the member comment above).
    reset_seen = 1'b0;
    fork
      begin
        @(negedge cfg.clk_rst_vif.rst_n);
        reset_seen = 1'b1;
      end
    join_none

    for (int i = 1; i <= num_trans; i++) begin
      uvm_sequence   seq;
      ${module_instance_name}_base_vseq gpio_vseq;
      uint           seq_idx = $urandom_range(0, seq_names.size - 1);

      // If a reset is about to be issued (or is in progress), stop here so the
      // stress sequence can finish promptly: run_seq_with_rand_reset_vseq
      // expects vseq_done before the reset pulse ends. Same check as
      // rv_dm_stress_all_vseq.sv.
      if (reset_seen || cfg.stop_transaction_generators()) begin
        disable fork; // kill the reset watcher
        return;
      end

      seq = create_seq_by_name(seq_names[seq_idx]);
      `downcast(gpio_vseq, seq)

      // hard_reset in dut_init can be skipped
      if (do_apply_reset) gpio_vseq.do_init_reset = $urandom_range(0, 1);
      else gpio_vseq.do_init_reset = 0;

      gpio_vseq.set_sequencer(p_sequencer);
      `DV_CHECK_RANDOMIZE_FATAL(gpio_vseq)
      `uvm_info(`gfn, $sformatf("seq_idx = %0d, sequence is %0s", seq_idx, gpio_vseq.get_name()),
                UVM_HIGH)

      gpio_vseq.start(p_sequencer);

      // The sub-sequence may have run through a reset asserted from outside
      // (stress_all_with_rand_reset); stop instead of starting another one.
      // Same check as rv_dm_stress_all_vseq.sv.
      if (reset_seen || !cfg.clk_rst_vif.rst_n) begin
        disable fork; // kill the reset watcher
        return;
      end

      `uvm_info(`gfn, $sformatf("End of sequence %0s with seq_idx = %0d", gpio_vseq.get_name(),
          seq_idx), UVM_HIGH)
    end

    disable fork; // kill the reset watcher
  endtask : body
endclass
