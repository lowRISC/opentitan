// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

`define KMAC_APP_VALID_TRANS(mode) \
    (cfg.m_kmac_app_agent_cfg[``mode``].vif.mon_cb.req_valid && \
     cfg.m_kmac_app_agent_cfg[``mode``].vif.mon_cb.req_ready)

`define CALC_PARTIAL_MSG \
    (!in_kmac_app && msg.size() % 8 > 0) || \
      (in_kmac_app && \
        (app_mode == AppKeymgr && (kmac_app_msg.size() + 3) % 8 > 0) || \
        (app_mode != AppKeymgr && kmac_app_msg.size() % 8 > 0))

class kmac_scoreboard extends cip_base_scoreboard #(.CFG_T(kmac_env_cfg),
                                                    .RAL_T(kmac_reg_block),
                                                    .COV_T(kmac_env_cov));
  `uvm_component_utils(kmac_scoreboard)

  // local variables

  bit do_check_digest = 1;

  // used solely for coverage sampling, indicates that keccak rounds are currently running
  bit in_keccak_rounds = 0;

  // Whenever the keccak rounds are running, the `complete` signal is raised at the end
  // for a single cycle to signal to sha3 control logic that the keccak engine is completed.
  //
  // There are some edge cases that may occur if a CmdProcess or a `kmac_app_last`is seen on this
  // "complete" cycle that need to be handled - this bit will be raised and lowered in conjunction
  // with the internal `complete` signal to allow the scb easier handling of these scenarios.
  bit keccak_complete_cycle = 0;

  // this bit tracks the beginning and end of a KMAC_APP operation
  bit in_kmac_app;

  // Indicates what application is using the app interface
  kmac_app_e app_mode;

  // STATUS.entropy_ready when the app interface took the session, before its own hash count could
  // start a reseed. A KMAC session taken while it is 0 is rejected.
  bit app_entropy_ready;

  // this bit goes high for a cycle when a manual squeezing is requested
  bit req_manual_squeeze = 0;

  // When these bits are 1, the DUT is configured in the corresponding mode and we are waiting on
  // entropy.
  bit in_edn_fetch = 0;
  bit in_sw_fetch = 0;

  // The number of seed words received from software when running in Software Mode.
  int num_sw_seed_words = 0;

  // CFG fields
  bit kmac_en;
  bit sideload_en;
  sha3_pkg::sha3_mode_e hash_mode;
  sha3_pkg::keccak_strength_e strength;
  bit entropy_fast_process;

  // ENTROPY_CFG fields. entropy_boot_mode is RW0C, so it stays 0 until the next reset.
  bit entropy_boot_mode = 1'b1;
  entropy_mode_e entropy_mode = EntropyModeEdn;
  bit ignore_cmd_entropy_req;

  // The scoreboard overwrites the value configured by software with the value of the application
  // interface. Keep a separate copy of the CSR value to restore it after application interface
  // transactions finish.
  sha3_pkg::keccak_strength_e strength_csr;

  // CMD fields
  bit [KmacCmdIdx:0] kmac_cmd;
  kmac_cmd_e unchecked_kmac_cmd = CmdNone;
  kmac_cmd_e checked_kmac_cmd = CmdNone;

  bit msg_digest_done;

  // SHA3 status bits
  bit sha3_idle;
  bit sha3_absorb;
  bit sha3_squeeze;

  // PRNG status bits with masking. When a predicted reseed starts or ends, the DUT may show the
  // previous pair for a few cycles, as the spec gives no latency for either. A reseed at the hash
  // count threshold starts after the key absorption, which the model does not time.
  bit status_entropy_ready;
  bit status_entropy_reseeding;
  bit prev_status_entropy_ready;
  bit prev_status_entropy_reseeding;
  int unsigned entropy_status_window_clks = 50;
  int unsigned entropy_status_threshold_window_clks = 1000;
  realtime entropy_status_window_end;
  // The previous pair as the address phase of a STATUS read could still see it
  bit status_entropy_prev_ok;
  bit [1:0] status_entropy_prev;

  // FIFO status bits
  bit cmd_process_triggered;
  bit msgfifo_access;
  bit fifo_empty_status;
  bit fifo_full_status;
  bit fifo_full_detected;
  bit intr_fifo_empty_allowed;

  bit intr_kmac_done;
  bit intr_fifo_empty;
  bit pre_intr_fifo_empty;
  bit intr_kmac_err;

  // Error tracking
  kmac_pkg::err_t kmac_err = '{valid: 1'b0,
                               code: kmac_pkg::ErrNone,
                               info: '0};
  sha3_pkg::err_t sha3_err = '{valid: 1'b0,
                               code: sha3_pkg::ErrNone,
                               info: '0};
  // Need to track the FSM in `kmac_app` and the mux select value,
  // these are used in App-related error reporting
  kmac_app_st_e   app_st = StIdle;
  bit             app_fsm_active = 0;
  app_mux_sel_e   app_mux_sel = SelNone;
  // Set when a static app is rejected (service rejected error). The app then returns to idle after
  // its error response without waiting for SW.
  bit             app_service_rejected_error;
  // Set when the App FSM model predicts an error response for the current app session
  bit             app_rsp_error_exp;
  // Set by the request worker when the last request beat of the app session is accepted, which can
  // happen before the model enters StErrorAwaitMsg
  bit             app_last_req_seen;
  // Set when CMD.err_processed is written, consumed by the App FSM model
  bit             app_err_processed_seen;
  // Set while the hash that flushes the hashing engine after an acknowledged error runs
  bit             app_error_recovering;
  // Set once the error recovery hash is seen running (idle_o low), so that idle_o going high again
  // marks the end of the recovery
  bit             app_error_recovery_busy_seen;
  // Clock cycles the error recovery hash may take after CMD.err_processed, not counting the cycles
  // spent waiting for EDN, before the model reports that the DUT never returned to idle
  int unsigned    app_error_recovery_max_clks = 10_000;
  int unsigned    app_error_recovery_clks;
  // Clock cycles by which idle_o may follow the hashing engine going idle at the end of the
  // recovery, during which CSR reads can already see the engine idle
  int unsigned    app_error_recovery_lag_clks = 10;
  // Counts the ends of error recoveries, for the reads that saw the hashing engine idle first
  int unsigned    app_error_recovery_end_cnt;
  // Set when the app has taken the error response of the current session
  bit             app_rsp_seen;
  // app_error_recovering, app_error_recovery_end_cnt and the time as the address phase of a
  // STATUS or CFG_REGWEN read saw them
  bit             status_read_in_recovery;
  int unsigned    status_read_end_cnt;
  realtime        status_read_time;
  bit             regwen_read_in_recovery;
  int unsigned    regwen_read_end_cnt;
  realtime        regwen_read_time;
  // Set when the recovery ends while CFG_REGWEN is being read, so its mirror could not be predicted
  bit             regwen_predict_pending;

  // key length enum
  key_len_e key_len;

  // True if the most recent request on an app interface had the "last" bit equal to zero. If this
  // is true, there is a partially-sent app request.
  //
  // This is set and cleared by process_kmac_app_req_fifo when requests are seen and is also cleared
  // by the reset function.
  bit m_part_way_through_req;

  // secret keys
  //
  // max key size is 512-bits
  bit [KMAC_NUM_SHARES-1:0][KMAC_NUM_KEYS_PER_SHARE-1:0][31:0] keys;

  // prefix words
  bit [31:0] prefix[KMAC_NUM_PREFIX_WORDS];

  // input message
  bit [7:0] msg[$];

  // input message from keymgr
  byte kmac_app_msg[$];

  // output digest from static KMAC_APP interfaces
  bit [kmac_pkg::AppDigestW-1:0] kmac_app_digest_share0;
  bit [kmac_pkg::AppDigestW-1:0] kmac_app_digest_share1;

  // output digests
  bit [7:0] digest_share0[];
  bit [7:0] digest_share1[];

  // This mask is used to mask reads from the state windows.
  // We need to make this a class variable as we set the mask value
  // during the address read phase, but then need its value to persist
  // through the data read phase.
  bit [TL_DBW-1:0] state_mask;

  // This mask is used to avoid building a cycle accurate scoreboard to check kmac message fifo.
  // This SCB will only check that when KmacStatusFifoFull is set, the FIFO depth should be full
  // depth; when KmacStatusFifoEmpty is set, the FIFO depth should be 0. If none of them are set,
  // the Fifo depth should be between 0 and the max value.
  // The actually FIFO depth is covered in direct sequence.
  bit [TL_DW-1:0] status_mask = (1'b1 << KmacStatusFifoFull) |
                                (1'b1 << KmacStatusFifoEmpty) |
                                ({KMAC_FIFO_DEPTH{1'b1}} << KmacStatusFifoDepthLSB);

  // TLM fifos
  uvm_tlm_analysis_fifo #(kmac_app_mon_item) kmac_app_fifo[NUM_APP_INTF];

  // A FIFO for each application interface that subscribes to (words from) requests seen by the
  // monitor. Using a fifo rather than an import makes it easy to keep track of which application
  // sees a request.
  uvm_tlm_analysis_fifo #(kmac_app_req_item) m_app_req_fifos[NUM_APP_INTF];

  function new(string name, uvm_component parent);
    super.new(name, parent);
  endfunction

  function void build_phase(uvm_phase phase);
    super.build_phase(phase);
    for (int i = 0; i < NUM_APP_INTF; i++) begin
      kmac_app_fifo[i] = new($sformatf("kmac_app_fifo[%0d]", i), this);
      m_app_req_fifos[i] = new($sformatf("m_app_req_fifos[%0d]", i), this);
    end
  endfunction

  task run_phase(uvm_phase phase);
    super.run_phase(phase);
    if (cfg.en_scb) begin
      fork : isolation_fork begin
        fork
          process_checked_kmac_cmd();
          detect_kmac_app_start();
          process_kmac_app_fsm();
          process_edn();
          process_kmac_app_fifo();
          process_sideload_key();
          manage_fifo_empty_intr();
        join_none

        for (int unsigned i_ = 0; i_ < NUM_APP_INTF; i_++) begin
          automatic int i = i_;
          fork process_kmac_app_req_fifo(i); join_none
        end

        wait fork;
      end join
    end
  endtask

  // This task spins forever and assigns `checked_kmac_cmd` to `unchecked_kmac_cmd`
  // with a 1 cycle delay.
  virtual task process_checked_kmac_cmd();
    @(negedge cfg.under_reset);
    forever begin
      wait(!cfg.under_reset);
      `DV_SPINWAIT_EXIT(
          @(unchecked_kmac_cmd);
          `uvm_info(`gfn, "BEFORE LATCHING KMAC_CMD", UVM_HIGH)
          `uvm_info(`gfn, $sformatf("unchecked_kmac_cmd: %0s", unchecked_kmac_cmd.name()), UVM_HIGH)
          `uvm_info(`gfn, $sformatf("checked_kmac_cmd: %0s", checked_kmac_cmd.name()), UVM_HIGH)
          cfg.clk_rst_vif.wait_clks(1);
          checked_kmac_cmd = unchecked_kmac_cmd;
          `uvm_info(`gfn, "AFTER LATCHING KMAC_CMD", UVM_HIGH)
          `uvm_info(`gfn, $sformatf("unchecked_kmac_cmd: %0s", unchecked_kmac_cmd.name()), UVM_HIGH)
          `uvm_info(`gfn, $sformatf("checked_kmac_cmd: %0s", checked_kmac_cmd.name()), UVM_HIGH)

          if (checked_kmac_cmd == CmdStart) begin
            sha3_idle = 0;
            sha3_absorb = 1;
            `uvm_info(`gfn, "raised sha3_absorb and dropped sha3_idle when issued start cmd",
                      UVM_HIGH)
          end
          if (checked_kmac_cmd == CmdDone) sha3_idle = 1;
          // If CmdDone is written, we know that a hash has completed.
          // So, we can set this to CmdNone one cycle later.
          cfg.clk_rst_vif.wait_clks(1);
          if (checked_kmac_cmd == CmdDone) begin
            checked_kmac_cmd = CmdNone;
          end
          ,
          wait(cfg.under_reset);
      )
    end
  endtask

  // This task waits until an entropy request is sent,
  // then waits for valid entropy to be returned from EDN
  virtual task process_edn();
    push_pull_agent_pkg::push_pull_item #(.DeviceDataWidth(cip_base_pkg::EDN_DATA_WIDTH)) edn_item;
    @(negedge cfg.under_reset);
    forever begin
      wait(!cfg.under_reset);
      `DV_SPINWAIT_EXIT(
        forever begin
          @(posedge in_edn_fetch);
          // Entropy interface is native 32 bits - prim_edn_req component internally
          // does as many EDN fetches as necessary to fill up the required data bus size
          // of the "host".
          repeat (kmac_reg_pkg::NumSeedsEntropy) begin
            edn_fifos[0].get(edn_item);
          end
          `uvm_info(`gfn, "Got all EDN transactions", UVM_HIGH)
          set_entropy_fetch(0);
        end
        ,
        wait(cfg.under_reset);
      )
    end
  endtask

  // This task will check for any sideload keys that have been provided
  // ICEBOX: use this for error case instead
  virtual task process_sideload_key();
  /*
    @(negedge cfg.under_reset);
    forever begin
      wait(!cfg.under_reset);
      `DV_SPINWAIT_EXIT(
          forever begin
            // Wait for a valid sideloaded key
            cfg.keymgr_sideload_agent_cfg.vif.wait_valid(logic'(1'b1));

            // Once valid sideload keys have been seen, update scoreboard state.
            //
            // Note: max size of sideloaded key is keymgr_dpe_pkg::HwKeyWidth

            sideload_key = cfg.keymgr_sideload_agent_cfg.vif.sideload_key;

            `uvm_info(`gfn, $sformatf("detected valid sideload_key: %0p", sideload_key), UVM_HIGH)

            for (int i = 0; i < keymgr_dpe_pkg::HwKeyWidth / 32; i++) begin
              keymgr_keys[0][i] = sideload_key.key[0][i*32 +: 32];
              keymgr_keys[1][i] = sideload_key.key[1][i*32 +: 32];
            end

            // Sequence will drop the sideloaded key after scb can process the digest
            cfg.keymgr_sideload_agent_cfg.vif.wait_valid(logic'(1'b0));
          end
          ,
          wait(cfg.under_reset);
      )
    end
    */
  endtask

  // Get sideload keys, pack and return the keys.
  virtual function bit [KMAC_NUM_SHARES-1:0][KMAC_NUM_KEYS_PER_SHARE-1:0][31:0] get_keymgr_keys();
    bit [KMAC_NUM_SHARES-1:0][KMAC_NUM_KEYS_PER_SHARE-1:0][31:0] keymgr_keys;
    keymgr_dpe_pkg::hw_key_req_t sideload_key;

    if (cfg.keymgr_sideload_agent_cfg.vif.sideload_key.valid) begin
      sideload_key = cfg.keymgr_sideload_agent_cfg.vif.sideload_key;
      `uvm_info(`gfn, $sformatf("get valid sideload_key: %0p", sideload_key), UVM_HIGH)
      for (int i = 0; i < keymgr_dpe_pkg::HwKeyWidth / 32; i++) begin
        keymgr_keys[0][i] = sideload_key.key[0][i*32 +: 32];
        keymgr_keys[1][i] = sideload_key.key[1][i*32 +: 32];
      end
      return keymgr_keys;
    end else begin
      `uvm_error(`gfn, "Invalid sideload key")
      return 0;
    end
  endfunction

  // This task checks for the start of a KMAC_APP operation and updates scoreboard state
  // accordingly.
  //
  // `process_kmac_app_req_fifo()` cannot be used for this purpose because the scb will only
  // receive a kmac_app_req item once the full request has been completed, which can consist of
  // many different request transactions.
  virtual task detect_kmac_app_start();
    @(negedge cfg.under_reset);
    forever begin
      `DV_SPINWAIT_EXIT(
          forever begin
            // If we are not in KMAC_APP mode, the next time we see valid is the start
            // of a KMAC_APP operation.
            //
            // Assume that application interface requests do not collide.
            `uvm_info(`gfn, "waiting for new kmac_app request", UVM_HIGH)
            wait(!in_kmac_app && app_fsm_active &&
                 (`KMAC_APP_VALID_TRANS(AppKeymgr) ||
                  `KMAC_APP_VALID_TRANS(AppLc) ||
                  `KMAC_APP_VALID_TRANS(AppRom)));
            sha3_idle = 0;
            sha3_absorb = 1;
            app_last_req_seen = 0;

            // we need to choose the correct application interface
            if (`KMAC_APP_VALID_TRANS(AppKeymgr)) begin
              app_mode = AppKeymgr;
              strength = APP_CFG[app_mode].session_cfg.kstrength;
              if (app_entropy_ready) incr_and_predict_hash_cnt();
            end else if (`KMAC_APP_VALID_TRANS(AppLc)) begin
              app_mode = AppLc;
              strength = APP_CFG[app_mode].session_cfg.kstrength;
            end else if (`KMAC_APP_VALID_TRANS(AppRom)) begin
              app_mode = AppRom;
              strength = APP_CFG[app_mode].session_cfg.kstrength;
            end else if (`KMAC_APP_VALID_TRANS(AppOtbn)) begin
              `uvm_fatal(get_full_name(),
                         "Cannot start KMAC app for OTBN (no support for dynamic apps yet)")
            end
            // Raised only once app_mode holds the new session's app, which the App FSM model and
            // the request worker wait for
            in_kmac_app = 1;
            `uvm_info(`gfn, "Raised in_kmac_app and sha3_absorb. Dropped sha3_idle.", UVM_HIGH)

            // sample sideload-related coverage
            if (cfg.en_cov) begin
              // Note that all arguments to the covergroup sample() function are the same,
              // this is due to the nature of the arguments that this function takes:
              //
              // - `en_sideload`: this bit indicates whether sideloading mode is active
              // - `in_kmac`    : this bit indicates whether we are operating in KMAC mode
              // - `app_keymgr` : this bit indicates whether we are using the Keymgr-specific App
              //                  interface
              //
              // Checking whether the current application mode is the AppKeymgr mode gives us
              // sufficient information for all three of these arguments due to the nature of this
              // particular interface.
              cov.sideload_cg.sample(app_mode == AppKeymgr,
                                     app_mode == AppKeymgr,
                                     app_mode == AppKeymgr);
            end

            @(posedge sha3_idle);
            // Restore the strength value provided by software via CSR interface.
            strength = strength_csr;
          end
          ,
          wait(cfg.under_reset || kmac_err.code == ErrKeyNotValid ||
               cfg.kmac_vif.lc_escalate_en_i != lc_ctrl_pkg::Off)
      )
      if (cfg.under_reset || cfg.kmac_vif.lc_escalate_en_i != lc_ctrl_pkg::Off) begin
        @(negedge cfg.under_reset);
      end
      if (kmac_err.code == ErrKeyNotValid) begin
        `uvm_info(`gfn, "kmac_err.code is ErrKeyNotValid", UVM_HIGH)
        `uvm_info(`gfn, "waiting for error to drop", UVM_HIGH)
        wait(kmac_err.code == ErrNone);
        `uvm_info(`gfn, "ErrKeyNotValid has been handled", UVM_HIGH)
      end
      wait(!cfg.under_reset);
    end
  endtask

  // This task models the internal FSM of kmac_app module,
  // required for error handling SW output.
  virtual task process_kmac_app_fsm();
    @(negedge cfg.under_reset);
    forever begin
      wait(!cfg.under_reset);
      `DV_SPINWAIT_EXIT(
          forever begin
            app_mux_sel = SelNone;
            // kmac_sideload_invalid_vseq invalidates the key by forcing the DUT input, which the
            // sideload agent interface does not see, and flags it in cfg.key_invalidated. The app
            // uses the key from the message phase until the digest is valid.
            if (cfg.key_invalidated && app_mode == AppKeymgr && cfg.enable_full_kmac &&
                app_st inside {StAppMsg, StAppOutLen, StAppProcess, StAppWait}) begin
              app_st = StErrorKeyNotValid;
            end
            // An invalidated key during a SW operation ends in a recovery hash once SW writes
            // CMD.err_processed, so the digest is not the one of the message
            if (cfg.key_invalidated && app_st == StSw) begin
              do_check_digest = 0;
              if (app_error_recovering) begin
                void'(track_error_recovery());
              end
            end
            case (app_st)
              StIdle: begin
                app_fsm_active = 0;
                if (!in_kmac_app &&
                    (cfg.m_kmac_app_agent_cfg[AppKeymgr].vif.mon_cb.req_valid ||
                     cfg.m_kmac_app_agent_cfg[AppLc].vif.mon_cb.req_valid ||
                     cfg.m_kmac_app_agent_cfg[AppRom].vif.mon_cb.req_valid)) begin
                  app_st = StAppCfg;
                  app_fsm_active = 1;
                  // The interface checks the session against STATUS.entropy_ready as it takes the
                  // request, before the first beat is accepted
                  app_entropy_ready = exp_entropy_ready();
                end else if (checked_kmac_cmd == CmdStart) begin
                  app_st = StSw;
                end
              end
              StAppCfg: begin
                // The session's app is known once detect_kmac_app_start has seen its first beat.
                // A KMAC operation is rejected if the PRNG was not ready when the interface took
                // the session. Without the keyed MAC the keymgr interface uses
                // AppCfgKeyMgrStripped, a plain cSHAKE operation that is never rejected and never
                // consumes the sideload key.
                if (in_kmac_app) begin
                  if (app_mode == AppKeymgr && cfg.enable_full_kmac && !app_entropy_ready) begin
                    // No data reaches the hashing engine, which stays idle
                    app_service_rejected_error = 1;
                    app_rsp_error_exp = 1;
                    sha3_idle = 1;
                    sha3_absorb = 0;
                    app_st = StErrorAwaitMsg;
                  end else if (app_mode == AppKeymgr && cfg.enable_full_kmac &&
                               (!cfg.keymgr_sideload_agent_cfg.vif.sideload_key.valid ||
                                cfg.key_invalidated)) begin
                    app_st = StErrorKeyNotValid;
                  end else begin
                    app_st = StAppMsg;
                  end
                end
              end
              StAppMsg: begin
                app_mux_sel = SelApp;
                if (!m_part_way_through_req) begin
                  if (app_mode == AppKeymgr) begin
                    app_st = StAppOutLen;
                  end else begin
                    app_st = StAppProcess;
                  end
                end
              end
              StAppOutLen: begin
                app_mux_sel = SelOutLen;
                app_st = StAppProcess;
              end
              StAppProcess: begin
                app_st = StAppWait;
              end
              StAppWait: begin
                // The digest response is transferred on rsp_valid && rsp_ready
                if (cfg.m_kmac_app_agent_cfg[app_mode].vif.mon_cb.rsp_valid) begin
                  sha3_absorb = 0;
                  if (cfg.m_kmac_app_agent_cfg[app_mode].vif.mon_cb.rsp_ready) begin
                    app_st = StAppFinish;
                  end else begin
                    app_st = StAppPushDigest;
                  end
                end
              end
              StAppPushDigest: begin
                if (cfg.m_kmac_app_agent_cfg[app_mode].vif.mon_cb.rsp_valid &&
                    cfg.m_kmac_app_agent_cfg[app_mode].vif.mon_cb.rsp_ready) begin
                  app_st = StAppFinish;
                end
              end
              StAppFinish: begin
                app_st = StIdle;
                app_fsm_active = 0;
                sha3_idle = 1;
              end
              StSw: begin
                app_mux_sel = SelSw;
                if (checked_kmac_cmd == CmdDone) begin
                  app_st = StIdle;
                  app_fsm_active = 0;
                end
              end
              StErrorKeyNotValid: begin
                // The app keeps its session: its remaining beats are accepted and discarded
                app_st = StErrorAwaitMsg;
                app_fsm_active = 0;
                sha3_squeeze = 0;
                app_service_rejected_error = 0;
                app_rsp_error_exp = 1;

                kmac_err.valid = 1;
                kmac_err.code = kmac_pkg::ErrKeyNotValid;
                kmac_err.info = '0;

                predict_err(.is_kmac_err(1));
              end
              StErrorAwaitMsg: begin
                // The last beat may have been accepted before the model got here
                if (app_last_req_seen ||
                    (cfg.m_kmac_app_agent_cfg[app_mode].vif.mon_cb.req_valid &&
                     cfg.m_kmac_app_agent_cfg[app_mode].vif.mon_cb.req_ready &&
                     cfg.m_kmac_app_agent_cfg[app_mode].vif.mon_cb.req_last)) begin
                  app_st = StErrorNotify;
                  sha3_absorb = 0;
                end
              end
              StErrorNotify: begin
                // The response may have been taken before the model got here, then the response
                // worker has checked its error flag
                if (cfg.m_kmac_app_agent_cfg[app_mode].vif.mon_cb.rsp_valid &&
                    cfg.m_kmac_app_agent_cfg[app_mode].vif.mon_cb.rsp_ready) begin
                  `DV_CHECK_EQ(cfg.m_kmac_app_agent_cfg[app_mode].vif.mon_cb.rsp_error, 1,
                               "Expected an error response from the app interface")
                  app_st = StErrorFinish;
                end else if (app_rsp_seen) begin
                  app_st = StErrorFinish;
                end
              end
              StErrorFinish: begin
                // A static app returns to idle after a service rejected error, and waits for SW
                // after a key error
                if (app_service_rejected_error) begin
                  app_st = StIdle;
                  app_fsm_active = 0;
                  sha3_absorb = 0;
                  sha3_idle = 1;
                  app_service_rejected_error = 0;
                end else begin
                  app_st = StErrorAwaitSw;
                end
              end
              StErrorAwaitSw: begin
                if (app_err_processed_seen) begin
                  `uvm_info(`gfn, "Error recovery started", UVM_HIGH)
                  app_err_processed_seen = 0;
                  app_error_recovering = 1;
                  app_error_recovery_busy_seen = 0;
                  app_error_recovery_clks = 0;
                  sha3_idle = 0;
                  sha3_absorb = 1;
                  sha3_squeeze = 0;
                  app_st = StErrorAwaitAbsorbed;
                end
              end
              StErrorAwaitAbsorbed: begin
                // The interface issues a process command to flush the hashing engine and returns
                // to idle when it is absorbed. The response worker clears in_kmac_app once the
                // model is back in StIdle.
                if (track_error_recovery()) begin
                  app_st = StIdle;
                  app_fsm_active = 0;
                end
              end
              StError: begin
                app_st = StError;

                // It's possible for SW to not clear the error until after the hash is done.
                // In this case the hash will be garbage data, so do not check it.
                if (cfg.m_kmac_app_agent_cfg[app_mode].vif.mon_cb.req_valid &&
                    cfg.m_kmac_app_agent_cfg[app_mode].vif.mon_cb.req_last) begin
                  do_check_digest = 0;
                end

              end
              default: begin
                app_st = StIdle;
                app_fsm_active = 0;
              end
            endcase
            if (cfg.kmac_vif.lc_escalate_en_i != lc_ctrl_pkg::Off) app_st = StError;
            cfg.clk_rst_vif.wait_clks(1);
            #0;
          end
          ,
          wait(cfg.under_reset);
      )
    end
  endtask

  // Ends the recovery after an error: the hashing engine is idle again
  virtual function void end_error_recovery();
    `uvm_info(`gfn, "Error recovery ended", UVM_HIGH)
    // After a key error in a SW operation, the recovery ends the operation and the block is ready
    // for a new one (programmer's guide, error handling)
    if (app_st == StSw) begin
      clear_state();
      app_fsm_active = 0;
      checked_kmac_cmd = CmdNone;
      unchecked_kmac_cmd = CmdNone;
    end
    sha3_idle = 1;
    sha3_absorb = 0;
    sha3_squeeze = 0;
    // CFG_REGWEN locks the configuration only while the hashing engine is in operation. A read in
    // flight predicts it once it completes.
    if (ral.cfg_regwen.is_busy()) begin
      regwen_predict_pending = 1;
    end else begin
      void'(ral.cfg_regwen.predict(.value(1)));
    end
    app_error_recovering = 0;
    app_error_recovery_busy_seen = 0;
    app_error_recovery_clks = 0;
    app_error_recovery_end_cnt++;
  endfunction : end_error_recovery

  // Called when a CSR read already saw the hashing engine idle while the model still followed the
  // error recovery. Checks that idle_o ends the recovery within app_error_recovery_lag_clks cycles
  // of the read's address phase.
  virtual task expect_error_recovery_end(string reg_name, int unsigned end_cnt, realtime read_time);
    int elapsed_clks = int'(($realtime - read_time) / (cfg.clk_rst_vif.clk_period_ps * 1ps));
    fork begin : isolation_fork
      fork
        wait(app_error_recovery_end_cnt != end_cnt);
        wait(cfg.under_reset);
        begin
          if (elapsed_clks < app_error_recovery_lag_clks) begin
            cfg.clk_rst_vif.wait_clks(app_error_recovery_lag_clks - elapsed_clks);
          end
          `uvm_error(`gfn, $sformatf("%0s read the hashing engine idle, but the error recovery %0s",
                                     reg_name, "did not end"))
        end
      join_any
      disable fork;
    end join
  endtask : expect_error_recovery_end

  // Follows the hash that flushes the hashing engine after an error is acknowledged with
  // CMD.err_processed. The model does not time the hash, so it takes idle_o going low and then
  // high again as its end and reports an error if that takes longer than
  // app_error_recovery_max_clks. Returns 1 when the recovery is complete.
  virtual function bit track_error_recovery();
    if (cfg.kmac_vif.idle_o == prim_mubi_pkg::MuBi4False) begin
      app_error_recovery_busy_seen = 1;
    end else if (app_error_recovery_busy_seen &&
                 cfg.kmac_vif.idle_o == prim_mubi_pkg::MuBi4True) begin
      end_error_recovery();
      return 1;
    end
    // The hash waits for entropy while the PRNG reseeds, which can take any time
    if (!in_edn_fetch) begin
      app_error_recovery_clks++;
    end
    if (app_error_recovery_clks == app_error_recovery_max_clks) begin
      `uvm_error(`gfn, $sformatf("Error recovery not complete %0d cycles after err_processed",
                                 app_error_recovery_max_clks))
    end
    return 0;
  endfunction : track_error_recovery

  // Watch request words on the given app interface.
  //
  // This task will run forever.
  task process_kmac_app_req_fifo(int unsigned app_index);
    forever begin
      kmac_app_req_item item;

      m_app_req_fifos[app_index].get(item);

      // The first beat of a session arrives in the same time step as detect_kmac_app_start raises
      // in_kmac_app, in either order, so wait for it for up to a clock cycle. An item should only
      // arrive when the currently selected app is app_index. A reset drops the item.
      `DV_SPINWAIT_EXIT(
          fork begin : isolation_fork
            fork
              wait(in_kmac_app);
              cfg.clk_rst_vif.wait_clks(1);
            join_any
            disable fork;
          end join
          if (!in_kmac_app || app_mode != app_index) begin
            `uvm_error(get_full_name(),
                       $sformatf("Saw request be handled for app %0d %0s", app_index,
                                 "when that app was not selected."))
          end
          m_part_way_through_req = !item.m_last;
          if (item.m_last) begin
            app_last_req_seen = 1;
          end
          ,
          wait(cfg.under_reset);
      )
    end
  endtask

  // Watch monitored request/response transactions on the kmac_app_fifo for the selected app (based
  // on app_mode)
  //
  // This fifo is populated once the KMAC has sent the response digest to complete  KMAC_APP
  // request. As such, `in_kmac_app` must always be 1 when a response item is seen, otherwise
  // something has gone horribly wrong.
  //
  // It is important to note that when in KMAC_APP mode, any messages/keys/commands sent
  // to the CSRs will not be considered as valid, so this task needs to take care of checking
  // the KMAC_APP digest and clearing internal state for the next hash operation.
  virtual task process_kmac_app_fifo();
    forever begin
      wait(!cfg.under_reset && in_kmac_app);

      // Check that there is nothing in the fifo at the moment. This is a consistency check: we
      // should notice that we have started the app quite a while before any information gets
      // generated by the dut and passed to the fifo.
      if (!kmac_app_fifo[app_mode].is_empty()) begin
        `uvm_fatal(get_full_name(),
                   {"Testbench inconsistency: something got added ",
                    "to the fifo before we were in app mode."})
      end

      fork : isolation_fork begin
        fork
          wait(cfg.under_reset || !in_kmac_app);
          begin
            kmac_app_mon_item item;
            app_cg_wrap       cg_wrapper;

            kmac_app_fifo[app_mode].get(item);
            app_rsp_seen = 1;

            if (cfg.en_cov) cg_wrapper = cov.app_cg_wrappers[app_mode];

            foreach (item.m_req.m_reqs[i]) begin
              bit [keymgr_dpe_pkg::KmacDataIfWidth/8-1:0] strb;
              strb = (1 << item.m_req.m_reqs[i].m_num_bytes) - 1;

              if (cfg.en_cov) begin
                cg_wrapper.app_sample(0,
                                      strb,
                                      0,
                                      item.m_req.m_reqs[i].m_last,
                                      in_keccak_rounds);
              end

              for (int byte_idx = 0; byte_idx < item.m_req.m_reqs[i].m_num_bytes; byte_idx++) begin
                bit [7:0] data_byte_s0 = (item.m_req.m_reqs[i].m_data_s0 >> (byte_idx * 8)) & 8'hff;
                bit [7:0] data_byte_s1 = (item.m_req.m_reqs[i].m_data_s1 >> (byte_idx * 8)) & 8'hff;
                kmac_app_msg.push_back(data_byte_s0 ^ data_byte_s1);
              end
            end

            if (cfg.en_cov) begin
              cg_wrapper.app_sample(item.m_req.m_reqs.size() == 1,
                                    '0,
                                    item.m_rsp.m_error,
                                    1,
                                    0);
              cg_wrapper.app_cfg_reg_sample(hash_mode);
            end

            // The App FSM model predicts an error response for a service rejected error or an
            // invalid key
            if (item.m_rsp.m_error != app_rsp_error_exp) begin
              `uvm_error(get_full_name(),
                         $sformatf("Unexpected m_error value in the app response (%0d)",
                                   item.m_rsp.m_error))
            end

            if (item.m_rsp.m_error) begin
              // Check that digests have been zeroed if there was an interface error.
              if (|item.m_rsp.m_digest_s0) begin
                `uvm_error(get_full_name(), "Unexpected nonzero digest share 0 despite error")
              end
              if (|item.m_rsp.m_digest_s1) begin
                `uvm_error(get_full_name(), "Unexpected nonzero digest share 1 despite error")
              end

            end else begin
              // If no error, extract the digests and (if configured) check they are correct.
              kmac_app_digest_share0 = item.m_rsp.m_digest_s0;
              kmac_app_digest_share1 = item.m_rsp.m_digest_s1;
              if (do_check_digest) check_digest();
            end

            // The session ends when the App FSM model is back in idle, after the finish cycle or
            // the error recovery
            wait(app_st == StIdle);
            in_kmac_app = 0;
            sha3_squeeze = 0;
            sha3_absorb = 0;
            clear_state();
          end
        join_any
        disable fork;
      end join
    end
  endtask

  virtual task process_tl_access(tl_seq_item item, tl_channels_e channel, string ral_name);
    uvm_reg csr;
    dv_base_reg dv_base_csr;

    string csr_name = "";

    bit share0_access;
    bit share1_access;

    bit     do_read_check         = 1'b1;
    bit     write                 = item.is_write();
    uvm_reg_addr_t csr_addr       = cfg.ral_models[ral_name].get_word_aligned_addr(item.a_addr);
    bit [TL_AW-1:0] csr_addr_mask = ral.get_addr_mask();

    bit addr_phase_read   = (!write && channel == AddrChannel);
    bit addr_phase_write  = (write && channel == AddrChannel);
    bit data_phase_read   = (!write && channel == DataChannel);
    bit data_phase_write  = (write && channel == DataChannel);

    // Indicates that the msgfifo access is now over. Clear it at the beginning of this transaction
    // as this flag is used somewhere else and needs to be actually raised for a non-null simulation
    // time.
    msgfifo_access = 0;

    csr = cfg.ral_models[ral_name].get_default_map().get_reg_by_offset(csr_addr);
    if (csr != null) begin
      `downcast(dv_base_csr, csr)

      csr_name = csr.get_name();

      // if incoming access is a write to valid csr, immediately make updates
      if (addr_phase_write) begin

        // following csrs are locked by CFG_REGWEN:
        // - cfg
        // - key_len
        // if writes to these csrs are seen, must check that they are not locked first.
        if (ral.cfg_regwen.locks_reg_or_fld(dv_base_csr) &&
            `gmv(ral.cfg_regwen) == 0) return;

        void'(csr.predict(.value(item.a_data), .kind(UVM_PREDICT_WRITE), .be(item.a_mask)));
      end
    end else if ((csr_addr & csr_addr_mask) inside {[KMAC_FIFO_BASE : KMAC_FIFO_END]}) begin
      // msgfifo window
      msgfifo_access = 1;
    end else if ((csr_addr & csr_addr_mask) inside {[KMAC_STATE_SHARE0_BASE :
                                                     KMAC_STATE_SHARE0_END]}) begin
      // state window 0
      share0_access = 1;
    end else if ((csr_addr & csr_addr_mask) inside {[KMAC_STATE_SHARE1_BASE :
                                                     KMAC_STATE_SHARE1_END]}) begin
      // state window 1
      share1_access = 1;
    end else begin
      `uvm_fatal(`gfn, $sformatf("Access unexpected addr 0x%0h", csr_addr))
    end

    // process the csr req
    // for write, update local variable and fifo at address phase
    // for read, update prediction at address phase and compare at data phase
    case (csr_name)
      // add individual case item for each csr
      "intr_state": begin
        `uvm_info(`gfn, $sformatf("intr_kmac_done: %0d", intr_kmac_done), UVM_HIGH)
        `uvm_info(`gfn, $sformatf("intr_fifo_empty: %0d", intr_fifo_empty), UVM_HIGH)
        `uvm_info(`gfn, $sformatf("intr_kmac_err: %0d", intr_kmac_err), UVM_HIGH)

        if (data_phase_write) begin
          // clear internal state on a write
          if (item.a_data[KmacDone])      intr_kmac_done = 0;
          if (item.a_data[KmacErr])       intr_kmac_err = 0;
        end else if (data_phase_read) begin
          // ICEBOX: check below
          do_read_check = 0;
          // kmac_done means squeezing for a processed SW operation. During the recovery after a
          // key error in a SW operation it can still report the failed operation, and after the
          // recovery the engine is idle.
          if (item.d_data[KmacDone] && checked_kmac_cmd inside {CmdProcess, CmdManualRun} &&
              !(cfg.key_invalidated && app_error_recovering)) begin
            sha3_absorb = 0;
            sha3_squeeze = 1;
          end
          // sample intr coverage
          if (cfg.en_cov) begin
            bit [TL_DW-1:0]        intr_en  = `gmv(ral.intr_enable);
            bit [KmacNumIntrs-1:0] intr_exp = `gmv(ral.intr_state);
            foreach (intr_exp[i]) begin
              cov.intr_cg.sample(i, intr_en[i], item.d_data);
              cov.intr_pins_cg.sample(i, cfg.intr_vif.pins[i]);
            end
          end
        end
      end
      "intr_enable": begin
        // no need to do anything here, functionality is tested in the automated intr tests,
        // and any issues here will become known if any checks on `intr_state` fail
      end
      "intr_test": begin
        if (addr_phase_write) begin
          bit [TL_DW-1:0] intr_en = `gmv(ral.intr_enable);
          bit [KmacNumIntrs-1:0] intr_exp = item.a_data | `gmv(ral.intr_state);

          void'(ral.intr_state.predict(.value(intr_exp), .kind(UVM_PREDICT_DIRECT)));

          // update internal interrupt tracking variables
          if (intr_exp[KmacDone]) intr_kmac_done = 1;
          if (intr_exp[KmacFifoEmpty]) intr_fifo_empty = 1;
          if (intr_exp[KmacErr]) intr_kmac_err = 1;

          // sample coverage
          if (cfg.en_cov) begin
            foreach (intr_exp[i]) begin
              cov.intr_test_cg.sample(i, item.a_data[i], intr_en[i], intr_exp[i]);
            end
          end
        end
      end
      "cfg_regwen": begin
        if (addr_phase_read) begin
          regwen_read_in_recovery = app_error_recovering;
          regwen_read_end_cnt = app_error_recovery_end_cnt;
          regwen_read_time = $realtime;
        end
      end
      "cfg_shadowed": begin
        // don't continue if the write is shadow register's first write,
        // or the second write has update error
        if (addr_phase_write &&
            (dv_base_csr.is_staged() || dv_base_csr.get_shadow_update_err())) begin
          return;
        end
        if (addr_phase_write) begin
          // don't continue if the KMAC is currently operating
          if (!sha3_idle) begin
            return;
          end

          kmac_en              = item.a_data[KmacEn];
          entropy_fast_process = item.a_data[KmacFastEntropy];
          sideload_en          = item.a_data[KmacSideload];

          hash_mode = sha3_pkg::sha3_mode_e'(item.a_data[KmacModeMSB:KmacModeLSB]);

          strength = sha3_pkg::keccak_strength_e'(item.a_data[KmacStrengthMSB:KmacStrengthLSB]);
          strength_csr = strength;

          // sample sideload-related coverage
          if (cfg.en_cov) begin
            cov.sideload_cg.sample(sideload_en, kmac_en, 0);
          end
        end
      end
      "cmd": begin
        // Writing to CMD will always result in the KMAC doing something
        //
        // ICEBOX - handle error cases
        if (addr_phase_write) begin
          kmac_cmd = item.a_data[KmacCmdIdx:0];

          // CMD.err_processed acknowledges an app error, which SW may do before the app has taken
          // the error response, or a key error during a SW operation. Either starts the hash that
          // flushes the hashing engine.
          if (item.a_data[KmacCmdErrProcessedIdx]) begin
            if (app_st inside {StErrorKeyNotValid, StErrorAwaitMsg, StErrorNotify, StErrorFinish,
                               StErrorAwaitSw}) begin
              app_err_processed_seen = 1;
            end else if (cfg.key_invalidated && app_st == StSw) begin
              `uvm_info(`gfn, "Error recovery started", UVM_HIGH)
              app_error_recovering = 1;
              app_error_recovery_busy_seen = 0;
              app_error_recovery_clks = 0;
              sha3_idle = 0;
              sha3_absorb = 1;
              sha3_squeeze = 0;
            end
          end

          // Handle hash_cnt clear conditions. The entropy hash counter only exists with the full
          // KMAC. Otherwise the design ties these CMD fields off, so there is nothing to predict.
          if (cfg.enable_full_kmac) begin
            if (item.a_data[KmacHashCntClrIdx]) `DV_CHECK(ral.entropy_refresh_hash_cnt.predict(0));
            if (item.a_data[KmacEntropyReqIdx] && !entropy_boot_mode && !ignore_cmd_entropy_req) begin
              `DV_CHECK(ral.entropy_refresh_hash_cnt.predict(0));
              set_entropy_fetch(1);
            end
          end

          if (app_fsm_active) begin
            // As per designer comment in https://github.com/lowRISC/opentitan/issues/7716,
            // if CmdStart is sent during an active App operation, KMAC will throw
            // ErrSwIssuedCmdInAppActive, but for any other command the KMAC will throw a
            // ErrSwCmdSequence.
            if (kmac_cmd_e'(kmac_cmd) != CmdNone) begin
              kmac_err.valid = 1;
              kmac_err.code  = kmac_pkg::ErrSwIssuedCmdInAppActive;
              kmac_err.info  = 24'(item.a_data);
              predict_err(.is_kmac_err(1));
            end
          end else begin
            case (kmac_cmd_e'(kmac_cmd))
              CmdStart: begin
                bit en_unsupported_modestrength = 1;

                // Mode/Strength configuration error
                if ((hash_mode inside {sha3_pkg::Shake, sha3_pkg::CShake} &&
                      !(strength inside {sha3_pkg::L128, sha3_pkg::L256})) ||
                     (hash_mode == sha3_pkg::Sha3 &&
                      strength == sha3_pkg::L128)) begin
                  kmac_err.valid  = 1;
                  kmac_err.code   = kmac_pkg::ErrUnexpectedModeStrength;
                  kmac_err.info   = {8'h2, 10'h0, 2'(hash_mode), 1'b0, 3'(strength)};

                  predict_err(.is_kmac_err(1));

                  // If the mode/strength are mis-configured, the IP will finish running a hash
                  // with the incorrect configuration, producing a garbage digest that should not
                  // be checked.
                  if (`gmv(ral.cfg_shadowed.en_unsupported_modestrength)) do_check_digest = 1'b0;
                  else en_unsupported_modestrength = 0;
                end

                if (checked_kmac_cmd == CmdNone && en_unsupported_modestrength) begin
                  // the first 6B of the prefix (function name),
                  // need to check that it is "KMAC" when `kmac_en == 1`
                  bit [47:0] function_name_6B;
                  bit [TL_DW-1:0] prefix_val;

                  // msgfifo will now be written
                  unchecked_kmac_cmd = CmdStart;

                  function_name_6B[31:0]  = `gmv(ral.prefix[0]);
                  prefix_val = `gmv(ral.prefix[1]);
                  function_name_6B[47:32] = prefix_val[15:0];

                  void'(ral.cfg_regwen.predict(.value(0)));

                  // If masking on and it is a KMAC transaction with secret keys, increment the
                  // entropy count.
                  if (kmac_en) incr_and_predict_hash_cnt();

                  if (kmac_en && function_name_6B != kmac_pkg::EncodedStringKMAC) begin
                    kmac_err.valid  = 1;
                    kmac_err.code   = kmac_pkg::ErrIncorrectFunctionName;
                    kmac_err.info   = {8'h1, 16'h0};

                    // If incorrect function name is given, KMAC will finish the current hash
                    // operation and produce an incorrect digest, do not check this.
                    predict_err(.is_kmac_err(1));

                    do_check_digest = 0;
                  end
                end else begin // SW sent wrong command

                  kmac_err.valid = 1;
                  kmac_err.code  = kmac_pkg::ErrSwCmdSequence;
                  kmac_err.info  = get_kmac_sw_cmd_seq_err_info(kmac_cmd);

                  predict_err(.is_kmac_err(1));
                end
              end
              CmdProcess: begin
                if (checked_kmac_cmd == CmdStart) begin
                  // kmac will now compute the digest
                  unchecked_kmac_cmd = CmdProcess;
                end else begin // SW sent wrong command
                  kmac_err.valid = 1;
                  kmac_err.code  = kmac_pkg::ErrSwCmdSequence;
                  kmac_err.info  = get_kmac_sw_cmd_seq_err_info(kmac_cmd);

                  predict_err(.is_kmac_err(1));
                end
              end
              CmdManualRun: begin
                if (checked_kmac_cmd inside {CmdProcess, CmdManualRun}) begin
                  // kmac will now squeeze more output data
                  unchecked_kmac_cmd = CmdManualRun;

                  req_manual_squeeze = 1;
                  // Mask out status squeeze check because it requires cycle accurate prediction.
                  // Use sequence to backdoor check if squeeze is reset to 0 after each squeeze
                  // command.
                  status_mask[KmacStatusSha3Squeeze] = 1;
                  `uvm_info(`gfn, "raised req_manual_squeeze", UVM_HIGH)
                end else begin // SW sent wrong command
                  kmac_err.valid = 1;
                  kmac_err.code  = kmac_pkg::ErrSwCmdSequence;
                  kmac_err.info  = get_kmac_sw_cmd_seq_err_info(kmac_cmd);

                  predict_err(.is_kmac_err(1));
                end
              end
              CmdDone: begin
                if (checked_kmac_cmd inside {CmdProcess, CmdManualRun}) begin
                  unchecked_kmac_cmd = CmdDone;

                  sha3_squeeze = 0;
                  `uvm_info(`gfn, "dropped sha3_squeeze", UVM_HIGH)

                  // sample coverage of message length
                  if (cfg.en_cov) begin
                    cov.msg_len_cg.sample(msg.size());
                  end

                  status_mask[KmacStatusSha3Squeeze] = 0;

                  // Calculate the digest using DPI and check for correctness
                  if (do_check_digest) check_digest();

                  // Flush all scoreboard state to prepare for the next hash operation
                  clear_state();

                  void'(ral.cfg_regwen.predict(.value(1)));

                end else begin // SW sent wrong command

                  kmac_err.valid = 1;
                  kmac_err.code  = kmac_pkg::ErrSwCmdSequence;
                  kmac_err.info  = get_kmac_sw_cmd_seq_err_info(kmac_cmd);

                  predict_err(.is_kmac_err(1));
                end
              end
              CmdNone: begin
                // RTL internal value, doesn't actually do anything
              end
              default: begin
                `uvm_fatal(`gfn, $sformatf("%0d is an illegal CMD value", kmac_cmd))
              end
            endcase
          end
        end else begin
          // this bit will be set to 0 during the data phase of the write,
          // providing better detection of when exactly a manual squeeze command
          // has been requested
          req_manual_squeeze = 0;
          `uvm_info(`gfn, "dropped req_manual_squeeze", UVM_HIGH)
        end
      end
      "status": begin
        if (addr_phase_read) begin
          bit [TL_DW-1:0] exp_status;

          exp_status[KmacStatusSha3Idle]    = sha3_idle;
          exp_status[KmacStatusSha3Absorb]  = sha3_absorb;
          exp_status[KmacStatusSha3Squeeze] = sha3_squeeze;

          exp_status[KmacStatusEntropyReady]     = exp_entropy_ready();
          exp_status[KmacStatusEntropyReseeding] = cfg.enable_masking && status_entropy_reseeding;
          status_entropy_prev_ok = cfg.enable_masking && $realtime < entropy_status_window_end;
          status_read_in_recovery = app_error_recovering;
          status_read_end_cnt = app_error_recovery_end_cnt;
          status_read_time = $realtime;
          status_entropy_prev = {prev_status_entropy_reseeding, prev_status_entropy_ready};

          void'(ral.status.predict(.value(exp_status), .kind(UVM_PREDICT_READ)));

        end else if (data_phase_read) begin
          do_read_check = 0;

          // Check fifo empty/full and fifo depth are aligned.
          if (item.d_data[KmacStatusFifoEmpty]) begin
            `DV_CHECK_EQ(item.d_data[KmacStatusFifoDepthMSB : KmacStatusFifoDepthLSB], 0,
                 $sformatf("Status (val:%0h) error when fifo empty! Expect Fifo Depth to be 0",
                 item.d_data))
            `DV_CHECK_EQ(item.d_data[KmacStatusFifoFull], 0,
                 $sformatf("Status (val:%0h) error! Full/Empty cannot both set",
                 item.d_data))
          end else if (item.d_data[KmacStatusFifoFull]) begin
            `DV_CHECK_EQ(item.d_data[KmacStatusFifoDepthMSB : KmacStatusFifoDepthLSB],
                 KMAC_FIFO_DEPTH,
                 $sformatf("Status (val:%0h) error when fifo full! Expect Fifo Depth to be %0h",
                 item.d_data, KMAC_FIFO_DEPTH))
          end else begin
            // When fifo empty is not set, we still allow one clock cycle where the fifo depth is
            // set to 0. This is documented in issue #14286.
            `DV_CHECK_LT(item.d_data[KmacStatusFifoDepthMSB : KmacStatusFifoDepthLSB],
                 KMAC_FIFO_DEPTH,
                 $sformatf("Status (val:%0h) error! Depth cannot be %0h when fifo full is not set",
                 item.d_data, KMAC_FIFO_DEPTH))
          end
          begin
            bit [TL_DW-1:0] exp_status = csr.get_mirrored_value();
            bit [1:0] dut_entropy = {item.d_data[KmacStatusEntropyReseeding],
                                     item.d_data[KmacStatusEntropyReady]};
            if (status_read_in_recovery && item.d_data[KmacStatusSha3Idle] &&
                !item.d_data[KmacStatusSha3Absorb] && !item.d_data[KmacStatusSha3Squeeze]) begin
              exp_status[KmacStatusSha3Idle] = 1;
              exp_status[KmacStatusSha3Absorb] = 0;
              exp_status[KmacStatusSha3Squeeze] = 0;
              fork
                expect_error_recovery_end(csr_name, status_read_end_cnt, status_read_time);
              join_none
            end else if (status_read_in_recovery && !item.d_data[KmacStatusSha3Idle] &&
                         !(item.d_data[KmacStatusSha3Absorb] &&
                           item.d_data[KmacStatusSha3Squeeze])) begin
              // The flush hash has no modelled length, so it may read as absorbing, processing,
              // squeezing or flushing
              exp_status[KmacStatusSha3Idle] = 0;
              exp_status[KmacStatusSha3Absorb] = item.d_data[KmacStatusSha3Absorb];
              exp_status[KmacStatusSha3Squeeze] = item.d_data[KmacStatusSha3Squeeze];
            end
            if (status_entropy_prev_ok && dut_entropy == status_entropy_prev) begin
              exp_status[KmacStatusEntropyReseeding] = status_entropy_prev[1];
              exp_status[KmacStatusEntropyReady] = status_entropy_prev[0];
            end else if (dut_entropy == {status_entropy_reseeding, status_entropy_ready}) begin
              // Once the DUT shows the new pair it may not go back
              entropy_status_window_end = 0;
            end
            `DV_CHECK_EQ(exp_status | status_mask, item.d_data | status_mask,
                         $sformatf("reg name: %0s", csr.get_full_name()))
          end

          // Sample coverage:
          if (cfg.en_cov) begin
            cov.msgfifo_level_cg.sample(
                item.d_data[KmacStatusFifoEmpty],
                item.d_data[KmacStatusFifoFull],
                item.d_data[KmacStatusFifoDepthMSB : KmacStatusFifoDepthLSB],
                hash_mode,
                is_kmac_en());
            cov.sha3_status_cg.sample(item.d_data[KmacStatusSha3Idle],
                                      item.d_data[KmacStatusSha3Absorb],
                                      item.d_data[KmacStatusSha3Squeeze]);
          end
        end
      end
      "key_len": begin
        // ICEBOX need to do error checking
        if (addr_phase_write) begin
          key_len = key_len_e'(item.a_data);
        end
      end
      "err_code": begin
        if (data_phase_read) begin
          kmac_pkg::err_t err_code = kmac_pkg::err_t'(item.d_data);
          if (err_code.code == ErrSwCmdSequence) begin
            // Mask out the kmac_state FSM information because the SCB is not cycle accurate to
            // track in which SHA state does the error happen.
            kmac_pkg::err_t err_chk_mask = '1;
            err_chk_mask.info[kmac_st_idx +: 3] = 0;
            // ICEBOX: add some direct sequence to check this error information.
            do_read_check = 0;
            `DV_CHECK_EQ(csr.get_mirrored_value() & err_chk_mask, item.d_data & err_chk_mask,
                         $sformatf("reg name: %0s", csr.get_full_name()))
          end else if ((err_code.code == sha3_pkg::ErrSha3SwControl) &&
                       cfg.expect_sha3_sw_ctrl_err) begin
            // A fault was injected to the sha3 done singal.
            do_read_check = 0;
            `DV_CHECK_NE(err_code.info[6:3], prim_mubi_pkg::MuBi4False,
                         $sformatf("reg name: %0s", csr.get_full_name()))
            `DV_CHECK_NE(err_code.info[6:3], prim_mubi_pkg::MuBi4True,
                         $sformatf("reg name: %0s", csr.get_full_name()))
          end else begin
            // If a fault was injected to the SHA3 done signal, the resulting error should be cleared now.
            cfg.expect_sha3_sw_ctrl_err = 0;
          end
        end
      end
      "entropy_cfg_shadowed": begin
        // The configuration takes effect when the second write commits it
        if (addr_phase_write &&
            !(dv_base_csr.is_staged() || dv_base_csr.get_shadow_update_err())) begin

          bit [HASH_CNT_WIDTH-1:0] threshold;
          entropy_mode = entropy_mode_e'(item.a_data[KmacEntropyMode]);
          // The first write that clears entropy_boot_mode after a reset starts the initial reseed
          if (entropy_boot_mode && !item.a_data[KmacEntropyBootMode]) begin
            entropy_boot_mode = 0;
            set_entropy_fetch(1);
          end
          ignore_cmd_entropy_req = item.a_data[KmacEntropyIgnoreCmdEntropyReq];
          threshold = item.a_data[KmacEntropyEdnModeRefreshThresholdMSB:
                                  KmacEntropyEdnModeRefreshThresholdLSB];
          // Only EDN mode reseeds at the threshold, which also clears the count
          if (entropy_mode == EntropyModeEdn && threshold > 0 &&
              threshold <= `gmv(ral.entropy_refresh_hash_cnt)) begin
            `DV_CHECK(ral.entropy_refresh_hash_cnt.predict(0));
            // The reseed starts after the next key absorption
            set_entropy_fetch(1, entropy_status_threshold_window_clks);
          end
        end
      end
      "entropy_seed": begin
        // In SW mode the PRNG is ready after six seed writes while it reseeds
        if (addr_phase_write && in_sw_fetch) begin
          num_sw_seed_words++;
          if (num_sw_seed_words == kmac_reg_pkg::NumSeedsEntropy) begin
            set_entropy_fetch(0);
          end
        end
      end
      default: begin
        // regex match the key_share csrs
        string full_idx;
        string split_idx[$];
        string key_share;
        string key_idx;

        // KEY_SHARE csrs
        if (!uvm_re_match("key_share*", csr_name)) begin
          full_idx = csr_name.substr(9, csr_name.len()-1);
          str_utils_pkg::str_split(full_idx, split_idx, "_");
          // safety check that the regex is working correctly
          `DV_CHECK_FATAL(split_idx.size() == 2,
              $sformatf("%0s does not contain a correct key index!", full_idx))
          key_share = split_idx.pop_front();
          key_idx = split_idx.pop_front();

          // If keys are being written, update the scoreboard state
          if (addr_phase_write) begin
            keys[key_share.atoi()][key_idx.atoi()] = item.a_data;
          end
        // PREFIX csrs
        end else if (!uvm_re_match("prefix_*", csr_name)) begin
          str_utils_pkg::str_split(csr_name, split_idx, "_");
          full_idx = split_idx.pop_back();

          if (addr_phase_write) begin
            prefix[full_idx.atoi()] = item.a_data;
          end
        end
      end
    endcase

    ////////////////////////////////////////////
    // Process incoming writes to the msgfifo //
    ////////////////////////////////////////////
    //
    // One problem with the scoreboard only having access to the data written to the msgfifo
    // is that the message is post-fixed with the encoded output length if KMAC mode is used.
    //
    // However there is no way to access it other than to calculate the length of the seen digest.
    // Even though it is somewhat hacky, this is the approach we'll take.
    // If the length of the calculated output is incorrect for whatever reason (scoreboard error
    // or RTL error), then passing this value into the DPI model will result in an incorrect
    // digest comparison.
    if (msgfifo_access) begin
      if (addr_phase_write) begin
        if (in_kmac_app) begin
          kmac_err.valid  = 1;
          kmac_err.code   = kmac_pkg::ErrSwPushedMsgFifo;
          kmac_err.info   = {8'h0, 8'(app_st), 8'(app_mux_sel)};
          predict_err(.is_kmac_err(1));
        end else if (checked_kmac_cmd != CmdStart) begin
          // ICEBOX
          //
          // If we get here we are writing to the msgfifo in an invalid state.
          // Implement error checking here.
        end else if (!cfg.under_reset) begin
          bit [7:0] full_data[4];
          bit [7:0] masked_data[];

          {<< byte {full_data}} = item.a_data;

          `uvm_info(`gfn, $sformatf("item.a_data: 0x%0x", item.a_data), UVM_HIGH)
          `uvm_info(`gfn, $sformatf("item.a_mask: 0b%0b", item.a_mask), UVM_HIGH)
          `uvm_info(`gfn, $sformatf("full_data: %0p", full_data), UVM_HIGH)

          // sample coverage on the write mask
          if (cfg.en_cov) begin
            cov.msgfifo_write_mask_cg.sample(item.a_mask);
          end

          // All writes in big-endian order will be full-word,
          // so we can generalize this to a for-loop that reverses the byte order of each word.
          // This way we can also preserve little-endian ordering.
          for (int i = 0; i < TL_DBW; i++) begin
            if (item.a_mask[i]) begin
              masked_data = `gmv(ral.cfg_shadowed.msg_endianness) ? {full_data[i], masked_data} :
                                                           {masked_data, full_data[i]};
            end
          end
          msg = {msg, masked_data};

          `uvm_info(`gfn, $sformatf("masked_data: %0p", masked_data), UVM_HIGH)
          `uvm_info(`gfn, $sformatf("msg: %0p", msg), UVM_HIGH)
        end
      end
    end

    ///////////////////////////////////////////////////
    // Process incoming reads from the digest window //
    ///////////////////////////////////////////////////

    if (share0_access || share1_access) begin
      bit [TL_DW-1:0] digest_word;
      bit [7:0] digest_byte;
      bit  [TL_DBW-1:0] state_mask;

      `uvm_info(`gfn, $sformatf("share0: %0d", share0_access), UVM_HIGH)
      `uvm_info(`gfn, $sformatf("share1: %0d", share1_access), UVM_HIGH)

      if (data_phase_read) begin
        state_mask = item.a_mask;
        digest_word = item.d_data;

        // sample coverage on state read mask
        if (cfg.en_cov) begin
          cov.state_read_mask_cg.sample(state_mask, share1_access);
        end

        `uvm_info(`gfn, $sformatf("state read mask: 0b%0b", state_mask), UVM_HIGH)
        `uvm_info(`gfn, $sformatf("digest_word: 0x%0x", digest_word), UVM_HIGH)

        if (`gmv(ral.cfg_shadowed.state_endianness)) begin
          digest_word = {<< byte {digest_word}};
          state_mask = {<< bit {state_mask}};

          `uvm_info(`gfn, $sformatf("endian-swapped digest word: 0x%0x", digest_word), UVM_HIGH)
          `uvm_info(`gfn, $sformatf("endian-swapped read mask: 0b%0b", state_mask), UVM_HIGH)
        end
        for (int i = 0; i < TL_DBW; i++) begin
          if (state_mask[i]) begin
            digest_byte = digest_word[i*8 +: 8];
            `uvm_info(`gfn, $sformatf("digest_byte: 0x%0x", digest_byte), UVM_HIGH)

            if (share0_access) begin
              digest_share0 = {digest_share0, digest_byte};
              `uvm_info(`gfn, $sformatf("intermediate digest_share0: %0p", digest_share0), UVM_HIGH)
            end else if (share1_access) begin
              digest_share1 = {digest_share1, digest_byte};
              `uvm_info(`gfn, $sformatf("intermediate digest_share1: %0p", digest_share1), UVM_HIGH)
            end
          end
        end
      end

      // If we read the state digest in either CmdStart or CmdDone states,
      // we should read back all zeroes.
      // Check immediately and clear the digest arrays.
      if (checked_kmac_cmd inside {CmdNone, CmdStart, CmdDone}) begin
        foreach (digest_share0[i]) begin
          `DV_CHECK_EQ_FATAL(digest_share0[i], '0,
              $sformatf("Share 0 should be zero in state %0s", checked_kmac_cmd.name()))
          digest_share0 = {};
        end
        foreach (digest_share1[i]) begin
          `DV_CHECK_EQ_FATAL(digest_share1[i], '0,
              $sformatf("Share 1 should be zero in state %0s", checked_kmac_cmd.name()))
          digest_share1 = {};
        end
      end
      share0_access = 0;
      share1_access = 0;
    end

    // On reads, if do_read_check, is set, then check mirrored_value against item.d_data
    if (data_phase_read && csr_name != "") begin
      if (!cfg.do_cycle_accurate_check && csr_name inside {"intr_state", "status"}) begin
        do_read_check = 0;
      end
      if (csr_name == "err_code" && cfg.skip_read_check == 1) begin
        do_read_check = 0;
      end
      // The recovery ended after the read was issued but before it sampled CFG_REGWEN
      if (csr_name == "cfg_regwen" && regwen_predict_pending && !regwen_read_in_recovery) begin
        `DV_CHECK(csr.predict(.value(1), .kind(UVM_PREDICT_READ)));
      end
      if (do_read_check && csr_name == "cfg_regwen" &&
          (regwen_read_in_recovery || app_error_recovering) &&
          item.d_data == 1 && csr.get_mirrored_value() == 0) begin
        do_read_check = 0;
        fork
          expect_error_recovery_end(csr_name, regwen_read_end_cnt, regwen_read_time);
        join_none
      end
      if (do_read_check) begin
        `DV_CHECK_EQ(csr.get_mirrored_value(), item.d_data,
                     $sformatf("reg name: %0s", csr.get_full_name()))
      end
      `DV_CHECK(csr.predict(.value(item.d_data), .kind(UVM_PREDICT_READ)));
      if (csr_name == "cfg_regwen" && regwen_predict_pending) begin
        regwen_predict_pending = 0;
        `DV_CHECK(csr.predict(.value(1), .kind(UVM_PREDICT_READ)));
      end
    end
  endtask : process_tl_access

  // Triggers the predict_fifo_empty_intr task only when necessary: on particular events or at each
  // clock cycles on particular occasions when signals need to be updated as accurately as possible
  virtual task manage_fifo_empty_intr();
    cmd_process_triggered = 0;

    @(negedge cfg.under_reset);
    forever begin
      wait(!cfg.under_reset);
      fork begin
        fork
          begin
            // Trigger the task only when required to avoid to overload the simulation
            forever @(msgfifo_access, in_kmac_app, sha3_absorb, kmac_cmd, sha3_idle) begin
              // Loop also on each clock cycle when intr_fifo_empty_allowed or when msgfifo_access
              // are high to avoid missing some FIFO status changes
              do begin
                // Do checks on the falling edge of the clock to ensure the DUT internal signals
                // will be up to date
                cfg.clk_rst_vif.wait_n_clks(1);
                fork begin
                  predict_fifo_empty_intr();
                end join_none
                // Ensure that intr_fifo_empty_allowed has been updated
                cfg.clk_rst_vif.wait_clks(1);
              end while (intr_fifo_empty_allowed || msgfifo_access);
            end
          end
          begin
            wait(cfg.under_reset);
          end
        join_any
        disable fork;
      end join
    end
  endtask : manage_fifo_empty_intr

  // Reads FIFO empty/full status from the DUT registers to know the current level of the FIFOs as
  // it has been decided to not predict this here.
  // Then, it could be decided whether the FIFO empty interrupt could be raised. This should only be
  // the case when the FIFO is actually empty, but also if all of the following conditions are met:
  //   1- The KMAC block is not exercised by a hardware application interface.
  //   2- The SHA3 block is in the Absorb state.
  //   3- Software has not yet written the Process command to finish the absorption process.
  //   4- The message FIFO must also have been full previously. Otherwise, the hardware empties
  //      the FIFO faster than software can fill it and there is no point in interrupting the
  //      software to inform it about the message FIFO being empty.
  virtual task predict_fifo_empty_intr();
    bit fifo_empty_status_neg;
    bit fifo_empty_status_last = fifo_empty_status;

    // Get FIFO empty/full status directly from the DUT as the FIFO level is not modeled
    csr_rd(.ptr(ral.status.fifo_empty), .value(fifo_empty_status), .backdoor(1));
    csr_rd(.ptr(ral.status.fifo_full), .value(fifo_full_status), .backdoor(1));

    // Detect when FIFO is not empty anymore
    fifo_empty_status_neg = ~fifo_empty_status & fifo_empty_status_last;

    // Latch Command Process flag
    if (!cmd_process_triggered && (kmac_cmd == CmdProcess)) begin
      cmd_process_triggered = 1;
    end else if (sha3_idle) begin
      cmd_process_triggered = 0;
    end

    // Check whether FIFO full has been detected for the ongoing message
    // This flag is raised when the FIFO full status is high and it's cleared when empty is
    // reached or when the current message is done (idle)
    if (fifo_full_status) begin
      fifo_full_detected = 1;
    end else if (sha3_idle || fifo_empty_status_neg) begin
      fifo_full_detected = 0;
    end

    // Check if FIFO empty interrupt conditions are met
    if (!in_kmac_app && sha3_absorb && !cmd_process_triggered && fifo_full_detected) begin
      intr_fifo_empty_allowed = 1;
    end else begin
      intr_fifo_empty_allowed = 0;
    end

    if (intr_fifo_empty_allowed && fifo_empty_status) begin
      pre_intr_fifo_empty = 1;
    end else begin
      pre_intr_fifo_empty = 0;
    end

    // Delay FIFO empty signal to be aligned with the DUT behavior
    fork
      begin
        cfg.clk_rst_vif.wait_clks(1);
        intr_fifo_empty = pre_intr_fifo_empty;
      end
    join_none

    // Wait needed to avoid race condition for register access
    wait(!ral.intr_state.is_busy());
    // Update expected value
    void'(ral.intr_state.fifo_empty.predict(.value(intr_fifo_empty), .kind(UVM_PREDICT_DIRECT)));
    // Backdoor read the register and compare against mirrored value
    csr_rd_check(.ptr(ral.intr_state.fifo_empty), .compare(1), .compare_vs_ral(1), .backdoor(1));
  endtask : predict_fifo_empty_intr


  virtual function void predict_err(bit is_sha3_err = 0, bit is_kmac_err = 0);
    // set interrupt
    if (!intr_kmac_err) intr_kmac_err = 1;
    `uvm_info(`gfn, "raised intr_kmac_err", UVM_HIGH)
    if (is_sha3_err) `uvm_info(`gfn, $sformatf("sha3_err: %0p", sha3_err), UVM_HIGH)
    if (is_kmac_err) `uvm_info(`gfn, $sformatf("kmac_err: %0p", kmac_err), UVM_HIGH)

    // Predict the error CSR, unless a sequence polls it itself: then the poll's read updates it
    if (cfg.en_scb && !ral.err_code.is_busy()) begin
      if (is_sha3_err) begin
        `DV_CHECK(ral.err_code.predict(.value(TL_DW'(sha3_err)), .kind(UVM_PREDICT_DIRECT)));
      end else if (is_kmac_err) begin
        `DV_CHECK(ral.err_code.predict(.value(TL_DW'(kmac_err)), .kind(UVM_PREDICT_DIRECT)));
      end
    end

    // collect coverage
    if (cfg.en_cov) begin
      cov.error_cg.sample(kmac_err.code, unchecked_kmac_cmd, hash_mode, strength);
    end

    kmac_err = '{valid: 1'b0,
                 code: kmac_pkg::ErrNone,
                 info: '0};
    sha3_err = '{valid: 1'b0,
                 code: sha3_pkg::ErrNone,
                 info: '0};
  endfunction

  virtual function void reset(string kind = "HARD");
    super.reset(kind);

    clear_state();

    checked_kmac_cmd   = CmdNone;
    unchecked_kmac_cmd = CmdNone;

    m_part_way_through_req = 0;

    entropy_boot_mode = ral.entropy_cfg_shadowed.entropy_boot_mode.get_reset();
    entropy_mode = entropy_mode_e'(ral.entropy_cfg_shadowed.entropy_mode.get_reset());
    ignore_cmd_entropy_req = ral.entropy_cfg_shadowed.ignore_cmd_entropy_req.get_reset();
    in_edn_fetch = 0;
    in_sw_fetch = 0;
    num_sw_seed_words = 0;
    status_entropy_ready = ral.status.entropy_ready.get_reset();
    status_entropy_reseeding = ral.status.entropy_reseeding.get_reset();
    entropy_status_window_end = 0;

    // status tracking bits
    sha3_idle         = ral.status.sha3_idle.get_reset();
    sha3_absorb       = ral.status.sha3_absorb.get_reset();
    sha3_squeeze      = ral.status.sha3_squeeze.get_reset();
    fifo_empty_status = ral.status.fifo_empty.get_reset();
    fifo_full_status  = ral.status.fifo_full.get_reset();
    intr_fifo_empty   = ral.intr_state.fifo_empty.get_reset();
  endfunction

  // This function should be called to reset internal state to prepare for a new hash operation
  virtual function void clear_state();
    `uvm_info(`gfn, "clearing scoreboard state", UVM_HIGH)

    do_check_digest = 1;

    msg.delete();
    kmac_app_msg.delete();

    in_kmac_app = 0;

    req_manual_squeeze      = 0;
    msg_digest_done         = 0;

    kmac_err = '{valid: 1'b0,
                 code: kmac_pkg::ErrNone,
                 info: '0};
    sha3_err = '{valid: 1'b0,
                 code: sha3_pkg::ErrNone,
                 info: '0};

    app_st = StIdle;
    app_service_rejected_error = 0;
    app_rsp_error_exp = 0;
    app_rsp_seen = 0;
    app_last_req_seen = 0;
    app_err_processed_seen = 0;
    app_error_recovering = 0;
    app_error_recovery_busy_seen = 0;
    app_error_recovery_clks = 0;
    regwen_predict_pending = 0;

    keys          = '0;
    prefix        = '{default:0};
    digest_share0 = {};
    digest_share1 = {};

    kmac_app_digest_share0 = '0;
    kmac_app_digest_share1 = '0;
  endfunction

  // This function is called whenever a CmdDone command is issued to KMAC,
  // and will compare the seen digest against the digest calculated from the DPI model.
  //
  // Though we don't have direct access to the specified output length for XOF functions,
  // the last byte written to the msgfifo (only for XOFs) will be the number of preceding bytes
  // that encode the requested output length.
  // From this we can decode what the initially requested output length is.
  //
  // We also need to decode what the prefix is (only for KMAC), as only the encoded values
  // are written to the CSRs.  virtual function void check_digest();
  virtual function void check_digest();

    // Cast to an array so we can pass this into the DPI functions
    bit [7:0] msg_arr[];

    // Determines which kmac variant to use
    bit xof_en;

    // Set this to the calculated output length for XOFs
    int output_len_bytes;

    // Array to hold the digest read from the state windows
    bit [7:0] unmasked_digest[];

    // Array to hold the expected digest calculated by DPI model
    bit [7:0] dpi_digest[];

    // Function name and customization strings for KMAC operations
    string fname;
    string custom_str;

    // Use this to store the correct set of keys (SW-provided or sideloaded)
    bit [KMAC_NUM_SHARES-1:0][KMAC_NUM_KEYS_PER_SHARE-1:0][31:0] exp_keys;

    // The actual key used for KMAC operations
    bit [31:0] unmasked_key[$];

    // key byte-stream for the DPI model
    bit [7:0] dpi_key_arr[];

    // Intermediate array for streaming `unmasked_key` into `dpi_key_arr`
    bit [7:0] unmasked_key_bytes[];

    int key_word_len, key_byte_len;

    // Actual hash_mode based on interface or SW register
    sha3_pkg::sha3_mode_e actual_hash_mode = in_kmac_app ? sha3_pkg::CShake : hash_mode;

    bit use_keymgr_keys = sideload_en || (in_kmac_app && app_mode == AppKeymgr);

    if (cfg.en_scb == 0) return;

    if (use_keymgr_keys) key_len = key_len_e'(Key256);
    key_word_len = get_key_size_words(key_len);
    key_byte_len = get_key_size_bytes(key_len);

    `uvm_info(`gfn, $sformatf("key_word_len: %0d", key_word_len), UVM_HIGH)
    `uvm_info(`gfn, $sformatf("key_byte_len: %0d", key_byte_len), UVM_HIGH)

    // Calculate:
    // - the expected output length in bytes
    // - if we are using the xof version of kmac
    if (in_kmac_app) begin
      // Static app interfaces always return 512 bits (64 bytes).
      output_len_bytes = AppDigestW / 8;
      // xof_en is 1 when the padded output length is 0,
      // but this will never happen in KMAC_APP
      xof_en = 0;
    end else begin
      get_digest_len_and_xof(output_len_bytes, xof_en, msg);

      // quick check that the calculated output length is the same
      // as the number of bytes read from the digest window
      `DV_CHECK_EQ_FATAL(digest_share0.size(), output_len_bytes,
          $sformatf("Calculated output length(%0d) doesn't match actual output length(%0d)!",
                    output_len_bytes, digest_share0.size()))
    end

    if (cfg.en_cov) begin
      // sample configuration coverage, as only now do we know which KMAC variant is used
      // (xof/non-xof)
      cov.sample_cfg(kmac_en, xof_en, strength, actual_hash_mode, key_len,
                     `gmv(ral.cfg_shadowed.msg_endianness), `gmv(ral.cfg_shadowed.state_endianness),
                     `gmv(ral.cfg_shadowed.sideload), entropy_mode, entropy_fast_process);

      // sample coverage on the digest length
      if (cfg.en_cov) begin
        cov.output_digest_len_cg.sample(output_len_bytes);
      end
    end


    `uvm_info(`gfn, $sformatf("output_len_bytes: %0d", output_len_bytes), UVM_HIGH)
    `uvm_info(`gfn, $sformatf("xof_en: %0d", xof_en), UVM_HIGH)

    // initialize arrays
    dpi_digest = new[output_len_bytes];
    unmasked_digest = new[output_len_bytes];

    /////////////////////////////////
    // Calculate the actual digest //
    /////////////////////////////////
    if (cfg.enable_masking) begin
      if (in_kmac_app) begin
       unmasked_digest = {<< byte {kmac_app_digest_share0 ^ kmac_app_digest_share1}};
      end else begin
        foreach (unmasked_digest[i]) begin
          unmasked_digest[i] = digest_share0[i] ^ digest_share1[i];
        end
      end
    end else begin
      if (in_kmac_app) begin
        unmasked_digest = {<< byte {kmac_app_digest_share0}};
      end else begin
        unmasked_digest = digest_share0;
      end
    end
    `uvm_info(`gfn, $sformatf("unmasked_digest: %0p", unmasked_digest), UVM_HIGH)

    ///////////////////////////////////////////////////////////
    // Calculate the expected digest using the DPI-C++ model //
    ///////////////////////////////////////////////////////////
    if (in_kmac_app) begin
      // kmac_app message is a byte array, cast to bit[7:0]
      msg_arr = new[kmac_app_msg.size()];
      foreach (kmac_app_msg[i]) begin
        msg_arr[i] = kmac_app_msg[i];
      end
    end else begin
      msg_arr = msg;
    end
    `uvm_info(`gfn, $sformatf("msg_arr for DPI mode: %0p", msg_arr), UVM_HIGH)

    case (actual_hash_mode)
      ///////////
      // SHA-3 //
      ///////////
      sha3_pkg::Sha3: begin
        case (strength)
          sha3_pkg::L224: begin
            digestpp_dpi_pkg::c_dpi_sha3_224(msg_arr, msg_arr.size(), dpi_digest);
          end
          sha3_pkg::L256: begin
            digestpp_dpi_pkg::c_dpi_sha3_256(msg_arr, msg_arr.size(), dpi_digest);
          end
          sha3_pkg::L384: begin
            digestpp_dpi_pkg::c_dpi_sha3_384(msg_arr, msg_arr.size(), dpi_digest);
          end
          sha3_pkg::L512: begin
            digestpp_dpi_pkg::c_dpi_sha3_512(msg_arr, msg_arr.size(), dpi_digest);
          end
          default: begin
            `uvm_fatal(`gfn, $sformatf("strength[%0s] is not allowed for sha3", strength.name()))
          end
        endcase
      end
      ///////////
      // SHAKE //
      ///////////
      sha3_pkg::Shake: begin
        case (strength)
          sha3_pkg::L128: begin
            digestpp_dpi_pkg::c_dpi_shake128(msg_arr, msg_arr.size(), output_len_bytes, dpi_digest);
          end
          sha3_pkg::L256: begin
            digestpp_dpi_pkg::c_dpi_shake256(msg_arr, msg_arr.size(), output_len_bytes, dpi_digest);
          end
          default: begin
            `uvm_fatal(`gfn, $sformatf("strength[%0s] is not allowed for shake", strength.name()))
          end
        endcase
      end
      ////////////
      // CSHAKE //
      ////////////
      sha3_pkg::CShake: begin
        // Get the fname and custom_str string values from the writes to PREFIX csrs
        get_fname_and_custom_str(in_kmac_app, fname, custom_str);

        if (kmac_en) begin
          // Calculate the unmasked key
          exp_keys = use_keymgr_keys ? get_keymgr_keys : keys;
          for (int i = 0; i < key_word_len; i++) begin
            if (cfg.enable_masking || cfg.sw_key_masked || use_keymgr_keys) begin
              unmasked_key.push_back(exp_keys[0][i] ^ exp_keys[1][i]);
            end else begin
              unmasked_key.push_back(exp_keys[0][i]);
            end
            `uvm_info(`gfn, $sformatf("unmasked_key[%0d] = 0x%0x", i, unmasked_key[i]), UVM_HIGH)
          end

          // Convert the key array into a byte array for the DPI model
          unmasked_key_bytes = {<< 32 {unmasked_key}};
          dpi_key_arr = {<< byte {unmasked_key_bytes}};
          `uvm_info(`gfn, $sformatf("dpi_key_arr.size(): %0d", dpi_key_arr.size()), UVM_HIGH)
          `uvm_info(`gfn, $sformatf("dpi_key_arr: %0p", dpi_key_arr), UVM_HIGH)

          case (strength)
            sha3_pkg::L128: begin
              if (xof_en) begin
                digestpp_dpi_pkg::c_dpi_kmac128_xof(msg_arr, msg_arr.size(),
                                                    dpi_key_arr, dpi_key_arr.size(),
                                                    custom_str,
                                                    output_len_bytes, dpi_digest);
              end else begin
                digestpp_dpi_pkg::c_dpi_kmac128(msg_arr, msg_arr.size(),
                                                dpi_key_arr, dpi_key_arr.size(),
                                                custom_str,
                                                output_len_bytes, dpi_digest);
              end
            end
            sha3_pkg::L256: begin
              if (xof_en) begin
                digestpp_dpi_pkg::c_dpi_kmac256_xof(msg_arr, msg_arr.size(),
                                                    dpi_key_arr, dpi_key_arr.size(),
                                                    custom_str,
                                                    output_len_bytes, dpi_digest);
              end else begin
                digestpp_dpi_pkg::c_dpi_kmac256(msg_arr, msg_arr.size(),
                                                dpi_key_arr, dpi_key_arr.size(),
                                                custom_str,
                                                output_len_bytes, dpi_digest);
              end
            end
            default: begin
              `uvm_fatal(`gfn, $sformatf("strength[%0s] is not allowed for kmac", strength.name()))
            end
          endcase
        end else begin
          // regular cshake - used for otp_ctrl/rom_ctrl application interfaces
          case (strength)
            sha3_pkg::L128: begin
              digestpp_dpi_pkg::c_dpi_cshake128(msg_arr, fname, custom_str, msg_arr.size(),
                                                output_len_bytes, dpi_digest);
            end
            sha3_pkg::L256: begin
              digestpp_dpi_pkg::c_dpi_cshake256(msg_arr, fname, custom_str, msg_arr.size(),
                                                output_len_bytes, dpi_digest);
            end
            default: begin
              `uvm_fatal(`gfn, $sformatf("strength[%0s] is not allowed for cshake", strength.name()))
            end
          endcase
        end
      end
    endcase

    `uvm_info(`gfn, $sformatf("dpi_digest: %0p", dpi_digest), UVM_HIGH)

    /////////////////////////////////////////
    // Compare actual and expected digests //
    /////////////////////////////////////////
    for (int i = 0; i < output_len_bytes; i++) begin
      `DV_CHECK_EQ_FATAL(unmasked_digest[i], dpi_digest[i],
          $sformatf("Mismatch between unmasked_digest[%0d] and dpi_digest[%0d]", i, i))
    end

  endfunction

  // This function is used to calculate the requested digest length
  virtual function void get_digest_len_and_xof(ref int output_len, ref bit xof_en,
                                               ref bit [7:0] msg[$]);
    xof_en = 0;
    case (hash_mode)
      // For SHA3 hashes, the output length is the same as the security strength.
      sha3_pkg::Sha3: begin
        case (strength)
          sha3_pkg::L224: begin
            output_len = 224 / 8; // 28
          end
          sha3_pkg::L256: begin
            output_len = 256 / 8; // 32
          end
          sha3_pkg::L384: begin
            output_len = 384 / 8; // 48
          end
          sha3_pkg::L512: begin
            output_len = 512 / 8; // 64
          end
          default: begin
            `uvm_fatal(`gfn, $sformatf("strength[%0s] is not allowed for sha3", strength.name()))
          end
        endcase
      end
      // For Shake hashes, the output length isn't encoded anywhere,
      // so we just return the length of the state digest array.
      sha3_pkg::Shake: begin
        output_len = digest_share0.size();
      end
      // CShake is where things get more interesting.
      // We need to essentially decode the encoded output length that is
      // written to the msgfifo as a post-fix to the actual message.
      sha3_pkg::CShake: begin
        if (cfg.enable_full_kmac) begin
          bit [MAX_ENCODE_WIDTH-1:0] full_len = '0;
          // the very last byte written to msgfifo is the number of bytes that
          // when put together represent the encoded output length.
          bit [7:0] num_encoded_byte = msg.pop_back();

          for (int i = 0; i < num_encoded_byte; i++) begin
            full_len[i*8 +: 8] = msg.pop_back();
          end

          // We should set xof_en if `right_encode(0)` was written to the msgfifo after the message.
          // right_encode(0) = '{'h0, 'h1}
          if (num_encoded_byte == 1 && full_len == 0) begin
            xof_en = 1;
            // can't set  the output length to 0, so we fall back to the Shake behavior here
            output_len = digest_share0.size();
          end else begin
            output_len = full_len / 8;
          end
        end else begin
          output_len = digest_share0.size();
        end
      end
    endcase
  endfunction

  // This function is used to calculate the fname and custom_str string values
  // from the data written to the PREFIX csrs
  //
  // Strings are encoded as:
  //  `encode_string(S) = left_encode(len(S)) || S`
  virtual function void get_fname_and_custom_str(bit en_kmac_app,
                                                 ref string fname,
                                                 ref string custom_str);
    bit [7:0] prefix_bytes[$];
    // The very first byte of each encoded string represents the number of bytes
    // that make up the encoded string's length.
    bit [7:0] num_enc_bytes_of_str_len;

    bit [16:0] str_len;

    byte fname_arr[];
    byte custom_str_arr[];

    if (en_kmac_app && APP_CFG[app_mode].session_cfg.prefix_mode) begin
      prefix_bytes = {<< byte {APP_CFG[app_mode].prefix}};
    end else begin
      prefix_bytes = {<< 32 {prefix}};
      prefix_bytes = {<< byte {prefix_bytes}};
    end

    // sample coverage
    if (cfg.en_cov) begin
      foreach (prefix_bytes[i]) begin
        cov.prefix_range_cg.sample(byte'(prefix_bytes[i]));
      end
    end

    `uvm_info(`gfn, $sformatf("prefix: %0p", prefix), UVM_HIGH)
    `uvm_info(`gfn, $sformatf("prefix_bytes: %0p", prefix_bytes), UVM_HIGH)

    // fname comes first in the PREFIX registers

    // This value should be 1
    num_enc_bytes_of_str_len = prefix_bytes.pop_front();
    `DV_CHECK_EQ(num_enc_bytes_of_str_len, 1,
        $sformatf("Only one byte should be used to encode len(fname)"))

    // The string length is always in terms of bits, need to convert to byte length
    str_len = prefix_bytes.pop_front() / 8;

    fname_arr  = new[str_len];
    for (int i = 0; i < str_len; i++) begin
      fname_arr[i] = byte'(prefix_bytes.pop_front());
    end

    // custom_str is next

    num_enc_bytes_of_str_len = prefix_bytes.pop_front();

    // convert string length to length in bytes
    for (int i = 0; i < num_enc_bytes_of_str_len; i++) begin
      str_len[(num_enc_bytes_of_str_len  - i - 1)*8 +: 8] = prefix_bytes.pop_front();
    end
    str_len /= 8;

    custom_str_arr = new[str_len];
    for (int i = 0; i < str_len; i++) begin
      custom_str_arr[i] = byte'(prefix_bytes.pop_front());
    end

    // Convert the byte arrays into strings
    fname = str_utils_pkg::bytes_to_str(fname_arr);
    custom_str = str_utils_pkg::bytes_to_str(custom_str_arr);

    `uvm_info(`gfn, $sformatf("decoded fname: %0s", fname), UVM_HIGH)
    `uvm_info(`gfn, $sformatf("decoded custom_str: %0s", custom_str), UVM_HIGH)
  endfunction

  // Return `info` field for ErrSwCmdSequence with the current kmac_cmd as input.
  // This scb do not predict kmac internal state, so the FSM state information is all 0 and will be
  // masked out during read check.
  function kmac_sw_cmd_seq_err_info_t get_kmac_sw_cmd_seq_err_info(bit [KmacCmdIdx:0] kmac_cmd);
    kmac_sw_cmd_seq_err_info_t err_info;
    err_info.sw_cmd = kmac_cmd;
    err_info.sw_err = 1;
    return err_info;
  endfunction

  // Increment the hash_cnt under the following conditions:
  // 1). Masking mode is On and the full KMAC is enabled
  // 2). Hash_cnt is less than the threshold (except threshold == 0)
  // 3). Hash_cnt is not overflowed
  function void incr_and_predict_hash_cnt();
    bit [HASH_CNT_WIDTH-1:0] curr_hash_cnt_val = `gmv(ral.entropy_refresh_hash_cnt);
    if (cfg.enable_masking == 0 || cfg.enable_full_kmac == 0) return;

    // Check overflow
    if (curr_hash_cnt_val != '1) begin
      bit [HASH_CNT_WIDTH-1:0] new_hash_cnt_val = curr_hash_cnt_val + 1;

      // Check threshold. Only EDN mode reseeds at the threshold, which also clears the count.
      if (entropy_mode == EntropyModeEdn &&
          new_hash_cnt_val >= `gmv(ral.entropy_cfg_shadowed.edn_mode_refresh_threshold) &&
          `gmv(ral.entropy_cfg_shadowed.edn_mode_refresh_threshold) > 0) begin
        `DV_CHECK(ral.entropy_refresh_hash_cnt.predict(0));
        // The reseed starts after the key absorption of this operation
        set_entropy_fetch(1, entropy_status_threshold_window_clks);
      end else begin
        `DV_CHECK(ral.entropy_refresh_hash_cnt.predict(new_hash_cnt_val));
      end
    end
  endfunction

  // Starts (1) or ends (0) a reseed of the PRNG from EDN or SW, in the configured entropy mode.
  // Without masking there is no PRNG, and in Entropy Boot Mode the PRNG never reseeds.
  function void set_entropy_fetch(bit val, int unsigned window_clks = entropy_status_window_clks);
    if (val) begin
      if (cfg.enable_masking && !entropy_boot_mode) begin
        if (entropy_mode == EntropyModeEdn) begin
          in_edn_fetch = 1;
        end else begin
          in_sw_fetch = 1;
          num_sw_seed_words = 0;
        end
        predict_entropy_status(.ready(0), .reseeding(1), .window_clks(window_clks));
      end
    end else begin
      if (in_edn_fetch) begin
        in_edn_fetch = 0;
        `uvm_info(`gfn, "dropped in_edn_fetch", UVM_HIGH)
      end else if (in_sw_fetch) begin
        in_sw_fetch = 0;
        `uvm_info(`gfn, "dropped in_sw_fetch", UVM_HIGH)
      end
      predict_entropy_status(.ready(1), .reseeding(0));
    end
  endfunction

  // Predicts a new STATUS.entropy_ready and STATUS.entropy_reseeding pair. The previous pair stays
  // acceptable for window_clks cycles.
  function void predict_entropy_status(bit ready, bit reseeding,
                                       int unsigned window_clks = entropy_status_window_clks);
    if (ready != status_entropy_ready || reseeding != status_entropy_reseeding) begin
      prev_status_entropy_ready = status_entropy_ready;
      prev_status_entropy_reseeding = status_entropy_reseeding;
      status_entropy_ready = ready;
      status_entropy_reseeding = reseeding;
      entropy_status_window_end = $realtime + window_clks * cfg.clk_rst_vif.clk_period_ps * 1ps;
    end
  endfunction : predict_entropy_status

  // Returns the expected STATUS.entropy_ready. Without masking it is the inverse of
  // ENTROPY_CFG_SHADOWED.entropy_boot_mode.
  function bit exp_entropy_ready();
    return cfg.enable_masking ? status_entropy_ready : !entropy_boot_mode;
  endfunction : exp_entropy_ready

  function bit is_kmac_en();
    return in_kmac_app ? app_mode == AppKeymgr : kmac_en;
  endfunction

  function void check_phase(uvm_phase phase);
    super.check_phase(phase);
    // post test checks - ensure that all local fifos and queues are empty
  endfunction

endclass

`undef CALC_PARTIAL_MSG

`undef KMAC_APP_VALID_TRANS
