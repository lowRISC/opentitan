// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

class rv_timer_random_vseq extends rv_timer_base_vseq;
  `uvm_object_utils(rv_timer_random_vseq)
  `uvm_object_new

  rand bit [NUM_TIMERS-1:0] en_timers;
  rand bit [NUM_HARTS-1:0]  en_harts;

  rand uint64 timer_val[NUM_HARTS];
  rand uint64 compare_val[NUM_HARTS][NUM_TIMERS];
  rand bit    en_interrupt[NUM_HARTS][NUM_TIMERS];

  rand uint prescale[NUM_HARTS];
  rand uint step[NUM_HARTS];
  rand uint ticks[NUM_HARTS];
  rand bit  assert_reset;

  uint64 max_clks_until_expiry = 5_000;

  constraint assert_reset_c {
    (assert_reset == 1'b0);
  }

  constraint num_trans_c {
    if (cfg.smoke_test) num_trans == 1;
    else                num_trans inside {[1:6]};
  }

  // Enable at least 1 timer.
  constraint en_timers_c {
    (|en_timers == 1'b1);
  }

  // Enable at least 1 hart.
  constraint en_harts_c {
    (|en_harts == 1'b1);
  }

  // Prescaler must be less than max prescale for the enabled hart.
  constraint prescale_c {
    solve en_harts before prescale;
    foreach (prescale[i]) {
      if (en_harts[i]) {
        if (cfg.smoke_test) prescale[i] == 1;
        else                prescale[i] inside {[0:max_prescale]};
      } else {
        prescale[i] == 0;
      }
    }
  }

  // Step value must be less than max step for the enabled hart.
  constraint step_c {
    solve en_harts before step;
    foreach (step[i]) {
      if (en_harts[i]) {
        if (cfg.smoke_test) step[i] == 1;
        else                step[i] inside {[1:max_step]};
      } else {
        step[i] == 0;
      }
    }
  }

  // Ticks * prescale < max clks, to keep the simulated time within bounds.
  constraint ticks_c {
    solve prescale before ticks;
    foreach (ticks[i]) {
      if (en_harts[i]) {
        // For smoke test, timeout between 50 and 200 ticks.
        if (cfg.smoke_test) ticks[i] inside {[50:200]};
        else                (ticks[i] * (prescale[i] + 1)) <= max_clks_until_expiry;
      }
    }
  }

  // Timer expiry needs to occur within reasonable amount of time.
  constraint timer_exp_c {
    solve en_harts before compare_val;
    solve en_timers before compare_val;
    solve timer_val before compare_val;
    solve step before compare_val;
    solve ticks before compare_val;
    foreach (en_harts[i]) {
      foreach (en_timers[j]) {
        if (en_harts[i] && en_timers[j]) {
          compare_val[i][j] == timer_val[i] + step[i] * ticks[i];
        }
      }
    }
  }

  task pre_start();
    super.pre_start();
    // Check Scoreboard is enabled
    `DV_CHECK_EQ_FATAL(cfg.get_en_scb_model(), 1'b1)
    num_trans.rand_mode(0);
  endtask

  // Repeatedly read each hart's intr_state register until its bits exactly equal the set of enabled
  // timers (en_timers), meaning that the right interrupts have been asserted.
  //
  // The spinwait calls have timeouts derived from timeout_ns. The task will exit immediately on
  // reset.
  task intr_state_spinwait_all_harts(int unsigned timeout_ns);
    fork : isolation_fork begin
      for (int i = 0; i < NUM_HARTS; i++) begin
        automatic int a_i = i;
        if (en_harts[a_i]) begin
          fork begin
            // Poll intr_status continuously until it reads the expected value. If the interrupt
            // will happen in timeout_ns nanoseconds and we happen to read the state just
            // beforehand, we'll see the high value on the next read (delay nanoseconds later). As
            // such, we set the spinwait timeout to the sum of the two numbers plus an extra 100ns
            // for a few extra clock ticks.
            int unsigned actual_timeout_ns;

            `DV_CHECK_MEMBER_RANDOMIZE_FATAL(delay)

            actual_timeout_ns = 100 + delay + timeout_ns;
            intr_state_spinwait(.hart(a_i), .exp_data(en_timers),
                                .spinwait_delay_ns(delay), .timeout_ns(actual_timeout_ns));
          end join_none
        end
      end

      // Wait for all of the interrupt polling tasks to complete. If a reset is asserted, they will
      // all complete immediately.
      wait fork;
    end join
  endtask

  task body();
    // This task will run timers and wait until they raise an interrupt. This timeout gives an upper
    // bound on how long to wait.
    int unsigned intr_timeout_ns = delay * 2 + (max_clks_until_expiry *
                                                (cfg.clk_rst_vif.clk_period_ps / 1000.0));

    for (int trans = 1; trans <= num_trans; trans++) begin
      `uvm_info(`gfn, $sformatf("Running test iteration %0d/%0d", trans, num_trans), UVM_LOW)

      if (trans > 1) `DV_CHECK_RANDOMIZE_FATAL(this)

      // disable timers first
      csr_wr(.ptr(ral.ctrl[0]), .value(ral.ctrl[0].get_reset()));
      // configure the timers and harts based on rand fields
      cfg_all_timers();
      // now enable timers
      for (int i = 0; i < NUM_HARTS; i++) begin
        for (int j = 0; j < NUM_TIMERS; j++) begin
          cfg_timer(.hart(i), .timer(j), .enable(en_timers[j]));
          if (cfg.under_reset) return;
        end
      end

      fork
        // Wait a randomised amount of time and then assert a reset (while the timer is running)
        if (assert_reset) begin
          `DV_CHECK_MEMBER_RANDOMIZE_FATAL(delay)
          cfg.clk_rst_vif.wait_clks_or_rst(delay);
          dut_init("HARD");
        end

        intr_state_spinwait_all_harts(intr_timeout_ns);
      join

      // Disable timers.
      csr_wr(.ptr(ral.ctrl[0]), .value(ral.ctrl[0].get_reset()));

      // Write one to clear the interrupt status.
      for (int i = 0; i < NUM_HARTS; i++) begin
        for (int j = 0; j < NUM_TIMERS; j++) begin
          if (en_harts[i] && en_timers[j]) begin
            clear_intr_state(.hart(i), .timer(j));
          end
        end
      end
    end
  endtask : body

  // Function to calculate number of clks to interrupt for given hart and timer
  function automatic uint calculate_num_clks(int hart = 0, int timer = 0);
    uint64 mtime_dif = compare_val[hart][timer] - timer_val[hart];
    calculate_num_clks = ((mtime_dif / step[hart]) +
                          ((mtime_dif % step[hart]) != 0)) * (prescale[hart] +1) + 1;
  endfunction : calculate_num_clks

  // Configure all timers and harts based on rand fields.
  task cfg_all_timers();
    for (int i = 0; i < NUM_HARTS; i++) begin
      cfg_hart(.hart(i), .prescale(prescale[i]), .step(step[i]));
      if (cfg.under_reset) return;
      set_timer_val(.hart(i), .val(timer_val[i]));
      if (cfg.under_reset) return;
      for (int j = 0; j < NUM_TIMERS; j++) begin
        set_compare_val(.hart(i), .timer(j), .val(compare_val[i][j]));
        if (cfg.under_reset) return;
        cfg_interrupt(.hart(i), .timer(j), .enable(en_interrupt[i][j]));
        if (cfg.under_reset) return;
      end
    end
  endtask : cfg_all_timers

endclass : rv_timer_random_vseq
