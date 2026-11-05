// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// AES prng reseeding test vseq

class aes_reseed_vseq extends aes_base_vseq;
  `uvm_object_utils(aes_reseed_vseq)

  `uvm_object_new
  aes_message_item my_message;
  bit finished_all_msgs = 0;
  // Regular wait time - in the order of a block.
  int wait_timeout_cycles = 100;
  // Max wait time to accommodate long entropy delays and DUT stalls.
  int wait_timeout_cycles_max = 100000;

  // Wait until the entropy_clearing_req signal goes high, verifying reseeding is triggered. This
  // runs with a timeout: if the timeout is hit, it will generate an error.
  //
  // Exit immediately on reset.
  local task check_clearing_prng_reseed();
    `uvm_info(get_full_name(),
              $sformatf("Waiting for entropy_clearing_req to go high (currently %d)",
                        cfg.aes_reseed_vif.entropy_clearing_req),
              UVM_MEDIUM)

    fork : isolation_fork begin
      fork
        cfg.aes_reseed_vif.wait_entropy_clearing_req();
        begin
          cfg.clk_rst_vif.wait_clks(wait_timeout_cycles_max);
          `uvm_error(get_full_name(), "Timeout waiting for entropy_clearing_req")
        end
      join_any
      disable fork;
    end join
  endtask

  // Wait for entropy_masking_req to go high and then low again.
  //
  // Exit immediately on reset or if finished_all_msgs becomes true.
  local task check_masking_prng_reseed();
    `uvm_info(get_full_name(),
              $sformatf("Waiting for entropy_masking_req to go high (currently %d)",
                        cfg.aes_reseed_vif.entropy_masking_req),
              UVM_MEDIUM)
    fork : isolation_fork_rise begin
      fork
        cfg.aes_reseed_vif.wait_entropy_masking_req(1);
        wait(finished_all_msgs);
        begin
          cfg.clk_rst_vif.wait_clks(wait_timeout_cycles);
          `uvm_error(get_full_name(), "Timeout waiting for entropy_masking_req to go high")
        end
      join_any
      disable fork;
    end join
    if (cfg.under_reset || finished_all_msgs) return;

    `uvm_info(get_full_name(), "Waiting for entropy_masking_req to go low again", UVM_MEDIUM)
    fork : isolation_fork_fall begin
      fork
        cfg.aes_reseed_vif.wait_entropy_masking_req(0);
        wait(finished_all_msgs);
        begin
          cfg.clk_rst_vif.wait_clks(wait_timeout_cycles_max);
          `uvm_error(get_full_name(), "Timeout waiting for entropy_masking_req to go low again")
        end
      join_any
      disable fork;
    end join
  endtask

  // Wait for the PRNG to reseed (with a reseeding that should have already been requested)
  local task check_prng_reseed();
    check_clearing_prng_reseed();
    if (cfg.under_reset) return;

    if (`EN_MASKING) begin
      check_masking_prng_reseed();
    end
    if (cfg.under_reset) return;

    // Wait for the DUT to become idle again. This happens once the reseed operation finishes.
    csr_spinwait(.ptr(ral.status.idle), .exp_data(1'b1));
  endtask

  // Wait a cycle and check that no reseed operation has been triggered.
  local task check_no_prng_reseed();
    cfg.clk_rst_vif.wait_clks_or_rst(1);
    if (cfg.under_reset) return;

    if (cfg.aes_reseed_vif.entropy_clearing_req)
      `uvm_error(`gfn, "entropy_clearing_req should not have been set.")
    if (cfg.aes_reseed_vif.entropy_masking_req)
      `uvm_error(`gfn, "entropy_masking_req should not have been set.")
  endtask

  // Wait for a negative clock edge or cfg.under_reset. With rst_n low, wait_n_clks_or_rst returns
  // at once, so polling can starve the scoreboard process that sets cfg.under_reset on reset.
  local task wait_n_clk_or_under_reset();
    fork begin : isolation_fork
      fork
        begin : wait_clk
          cfg.clk_rst_vif.wait_n_clks(1);
        end : wait_clk
        begin : wait_reset
          wait (cfg.under_reset);
        end : wait_reset
      join_any
      disable fork;
    end : isolation_fork join
  endtask : wait_n_clk_or_under_reset

  // Trigger reseed by writing a new key to the initial key registers. In case
  // KEY_TOUCH_FORCES_RESEED is not set, no reseed operation is supposed to be triggered. The
  // default configuration written after reset is not using the sideload interface for the key.
  local task write_key_regs();
    bit [7:0][31:0] init_key[2];

    if (!std::randomize(init_key)) `uvm_fatal(`gfn, "Failed to randomize init_key")

    // Wait for the DUT to be idle before writing the key.
    csr_spinwait(.ptr(ral.status.idle), .exp_data(1'b1));
    if (cfg.under_reset) return;

    if (cfg.do_reseed) begin
      fork
        write_key(init_key, 1'b0);
        check_prng_reseed();
      join
    end else begin
      write_key(init_key, 1'b0);
      check_no_prng_reseed();
    end
  endtask

  // Do a backdoor read to get the value of the keymgr_key_i.valid port, treating 'x and 'z as
  // invalid.
  local function bit snoop_sideload_valid();
    string sideload_valid_path = "tb.dut.keymgr_key_i.valid";
    logic  valid;

    if (!uvm_hdl_check_path(sideload_valid_path)) begin
      `uvm_fatal(`gfn, $sformatf("\n\t ----| PATH '%0s' NOT FOUND", sideload_valid_path))
    end

    if (!uvm_hdl_read(sideload_valid_path, valid)) begin
      `uvm_fatal(`gfn, $sformatf("Failed to backdoor read from %0s", sideload_valid_path))
    end

    return valid === 1;
  endfunction

  // Trigger reseed by loading a new key via sideload interface. In case KEY_TOUCH_FORCES_RESEED is
  // not set, no reseed operation is supposed to be triggered. Wait for the DUT to be idle before
  // enabling sideload.
  local task pass_new_sideload_key();
    bit sideload_setup_done;

    while (!sideload_setup_done) begin
      bit sideload_valid;
      bit sideload_enabled;

      csr_spinwait(.ptr(ral.status.idle), .exp_data(1'b1));
      if (cfg.under_reset) return;

      // Make sure sideload is disabled. Writing the main control register may trigger the clearing
      // of key, IV and input data registers.
      set_sideload(1'b0);
      if (cfg.under_reset) return;

      csr_spinwait(.ptr(ral.status.idle), .exp_data(1'b1));
      if (cfg.under_reset) return;

      // Wait for sideload key to be valid before enabling sideload, timing out after
      // wait_timeout_cycles.
      fork : isolation_fork begin
        fork
          begin
            cfg.clk_rst_vif.wait_n_clks(wait_timeout_cycles);
            `uvm_error(`gfn, "Timeout waiting for valid sideload key")
          end
          begin
            while (!sideload_valid && !cfg.under_reset) begin
              wait_n_clk_or_under_reset();
              sideload_valid = snoop_sideload_valid();
            end
          end
        join_any
        disable fork;
      end join
      if (cfg.under_reset) return;

      // Enable sideload by writing to CTRL_SHADOWED, doing repeated backdoor reads of the sideload
      // valid flag and clearing sideload_valid if it becomes false.
      //
      // On reset, set_sideload returns and the polling process stops on cfg.under_reset.
      fork
        // Enable sideload.
        begin
          set_sideload(1'b1);
          sideload_enabled = 1'b1;
        end
        // Detect if the sideload valid bit gets de-asserted while trying to enable sideload.
        //
        // This detection is a backdoor HDL access, which we perform on negative edges of the clock
        // to avoid racing with the posedge state updates.
        //
        // The scoreboard signals reset through cfg.under_reset.
        begin
          while (sideload_valid && !sideload_enabled && !cfg.under_reset) begin
            wait_n_clk_or_under_reset();
            sideload_valid = snoop_sideload_valid();
          end
        end
      join
      if (cfg.under_reset) return;

      // If the sideload valid bit got de-asserted again before fully enabling sideload, the key
      // did not get loaded and we have to repeat the setup procedure. Otherwise, sideload was
      // enabled successfully.
      if (sideload_valid) begin
        sideload_setup_done = 1;
      end
    end
    if (cfg.under_reset) return;

    // Sideload got enabled with a valid sideload key present. This must trigger a reseed in
    // case KEY_TOUCH_FORCES_RESEED is set.
    if (cfg.do_reseed) begin
      check_prng_reseed();
    end else begin
      check_no_prng_reseed();
    end
  endtask

  // Wait until the AES control FSM completes a handshake with the cipher core.
  //
  // The aes_ctrl_fsm_path argument should be a hierarchical path to the aes_control_fsm instance in
  // the AES block.
  //
  // This task does not exit on reset, but is safe to kill at any time.
  local task wait_cipher_out_handshake(string aes_ctrl_fsm_path);
    string cipher_out_valid_path = $sformatf("%s.cipher_out_valid_i", aes_ctrl_fsm_path);
    string cipher_out_ready_path = $sformatf("%s.cipher_out_ready_o", aes_ctrl_fsm_path);

    forever begin
      logic valid, ready;

      if (!uvm_hdl_read(cipher_out_valid_path, valid)) begin
        `uvm_fatal(get_full_name(), $sformatf("Failed to read %0s.", cipher_out_valid_path))
      end
      if (!uvm_hdl_read(cipher_out_ready_path, ready)) begin
        `uvm_fatal(get_full_name(), $sformatf("Failed to read %0s.", cipher_out_ready_path))
      end

      if (valid && ready) break;

      cfg.clk_rst_vif.wait_n_clks(1);
    end
  endtask

  task check_reseed_rate();
    bit [BlockCtrWidth-1:0] block_ctr;
    bit [BlockCtrWidth-1:0] block_ctr_set_val = BlockCtrWidth'(3);
    bit cipher_crypt;
    string base_path = $sformatf("%s.%s",
        "tb.dut.u_aes_core.u_aes_control", // Control module
        "gen_fsm[0].gen_fsm_p.u_aes_control_fsm_i.u_aes_control_fsm"); // FSM instance
    string block_ctr_path = $sformatf("%s.gen_block_ctr.block_ctr_q", base_path);
    string cipher_crypt_path = $sformatf("%s.crypt", base_path);
    status_t status;

    if (`EN_MASKING) begin
      // Check paths to signals we need to probe.
      if (!uvm_hdl_check_path(block_ctr_path)) begin
        `uvm_fatal(`gfn, $sformatf("\n\t ----| PATH NOT FOUND"))
      end
      if (!uvm_hdl_check_path(cipher_crypt_path)) begin
        `uvm_fatal(`gfn, $sformatf("\n\t ----| PATH NOT FOUND"))
      end
    end

    while (!finished_all_msgs && !cfg.under_reset) begin
      wait_n_clk_or_under_reset();
      if (cfg.under_reset) return;

      if (`EN_MASKING) begin
        // Read the block counter.
        `DV_CHECK_FATAL(uvm_hdl_read(block_ctr_path, block_ctr))

        // Force a lower value to get more action.
        if (block_ctr == 8188 || // Speed up testing of the PER_8K setting.
            block_ctr == 60) begin // Speed up testing of the PER_64 setting.
          `uvm_info(`gfn,
                    $sformatf("Lowering block counter from %0d to %0d to speed up testing",
                              block_ctr, block_ctr_set_val),
                    UVM_LOW)
          `DV_CHECK(uvm_hdl_force(block_ctr_path, block_ctr_set_val));
          cfg.clk_rst_vif.wait_n_clks_or_rst(1);
          `DV_CHECK_FATAL(uvm_hdl_release(block_ctr_path))
          if (cfg.under_reset) return;
        end else if (block_ctr == 0) begin
          // Check whether the DUT is actually busy. Unless it's doing a block operation, no reseed
          // operation is getting triggered.
          csr_rd(.ptr(ral.status), .value(status), .blocking(1), .backdoor(1));
          if (cfg.under_reset) return;

          `DV_CHECK_FATAL(uvm_hdl_read(cipher_crypt_path, cipher_crypt))
          if (!status.idle && cipher_crypt) begin
            // Check entropy_masking_req to verify the reseeding is actually triggered.
            check_masking_prng_reseed();
            if (cfg.under_reset) return;

            // Wait for the DUT to finish the current block, exiting early on reset
            fork : isolation_fork begin
              fork
                wait(cfg.under_reset);
                wait_cipher_out_handshake(base_path);
                begin
                  cfg.clk_rst_vif.wait_n_clks(wait_timeout_cycles_max);
                  `uvm_error(get_full_name(), "Timeout waiting for block to finish")
                end
              join_any
              disable fork;
            end join
            if (cfg.under_reset) return;
          end
        end
      end else begin
        // There is no masking PRNG and hence no block counter. entropy_masking_req must never be
        // asserted.
        `DV_CHECK_EQ_FATAL(cfg.aes_reseed_vif.entropy_masking_req, 1'b0)
      end
    end
  endtask

  // The core of the body() task, which is split out from body so that it can return more easily.
  task body_main_thread();
    // Trigger reseed by manually setting the PRNG_RESEED bit in the TRIGGER register.
    `uvm_info(`gfn, "Triggering PRNG reseed via trigger register", UVM_LOW)
    fork
      prng_reseed();
      check_prng_reseed();
    join
    if (cfg.under_reset) return;

    `uvm_info(`gfn,
              $sformatf("Writing a new key, which should%0s trigger a PRNG reseed.",
                        cfg.do_reseed ? "" : " not"),
              UVM_LOW)
    write_key_regs();
    if (cfg.under_reset) return;

    // Trigger reseed by loading a new key via sideload interface. In case
    // KEY_TOUCH_FORCES_RESEED is not set, no reseed operation is supposed to be triggered.
    // Wait for the DUT to be idle before enabling sideload.
    `uvm_info(`gfn,
              "Potentially triggering PRNG reseed by providing a new sideload key",
              UVM_LOW)
    pass_new_sideload_key();
    if (cfg.under_reset) return;

    // Test that the PRNGs are reseeded at the proper rate during message processing.
    `uvm_info(`gfn, "Testing automatic / block counter based reseeding of the masking PRNG",
        UVM_LOW)
    fork
      basic: begin
        // Kick off the message processing.
        send_msg_queue(cfg.unbalanced, cfg.read_prob, cfg.write_prob);
        finished_all_msgs = 1;
        `uvm_info(`gfn, "Done with sending messages", UVM_LOW)
      end

      // Check that the reseeds happens when the counter expires.
      check_reseed_rate();
    join
  endtask

  task body();
    `uvm_info(`gfn, $sformatf("\n\n\t ----| STARTING AES MAIN SEQUENCE |----\n %s",
                              cfg.convert2string()), UVM_LOW)

    // generate list of messages
    generate_message_queue();

    fork
      start_sideload_seq();
      begin
        body_main_thread();
        stop_sideload_seq();
      end
    join

  endtask : body
endclass
