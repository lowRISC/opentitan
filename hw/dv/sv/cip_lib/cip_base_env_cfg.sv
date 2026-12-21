// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

class cip_base_env_cfg #(type RAL_T = dv_base_reg_block) extends dv_base_env_cfg #(RAL_T);
  // control knobs to enable/disable covergroups
  // these are default enabled. If en_cov is off, these will be disabled as well.
  bit en_tl_err_cov      = 1;
  bit en_tl_intg_err_cov = 1;

  // True if the scoreboard should check TL transactions for integrity. A transaction that fails its
  // integrity check is expected to be ignored (although it may cause an alert).
  //
  // This is a protected variable to allow higher level cfg objects to update child cfgs. Set/get
  // value with set_en_scb_tl_err_chk() and get_en_scb_tl_err_chk().
  protected bit en_scb_tl_err_chk = 1;

  // True if the common sequences (TL errors, memory partial access) may abandon a request that has
  // not been accepted (drop a_valid before a_ready). Turn this off when the host being modelled
  // must hold its requests.
  bit en_tl_req_abort = 1;

  // True if the scoreboard should check that pings on the alert interface get timely responses.
  bit en_scb_ping_chk = 1;

  // A flag that the cip_base_vseq sets before it triggers a reset in the stress_all_with_rand_reset
  // test. Once this is set, it causes the stop_transaction_generators() function to return true,
  // which causes some environments to pause their sequences to leave a "quiet gap".
  //
  // The flag is set by calling the set_intention_to_reset() function and can be seen by calling
  // stop_transaction_generators.
  local bit will_reset  = 0;

  // If this flag is set then we allow the stress_all_with_rand_reset task to apply a reset without
  // waiting for CSR accesses to complete. This will only work if the IP block's vseqs
  //
  //  - Check for reset after performing a CSR read, skipping any check on the result if we are in
  //  reset (because the result will be rubbish if we are in reset)
  //
  //  - Check for reset every so often (to run quickly to completion if a reset has been applied).
  bit can_reset_with_csr_accesses = 1'b0;

  // Downstream agent cfg objects.

  // If the block supports only one RAL, just use `m_tl_agent_cfg`.
  // If there are multiple RALs, `m_tl_agent_cfg` is the default one for RAL with type `RAL_T`.
  // For the other RAL, can get from ral_models[string] and agent cfg from m_tl_agent_cfgs[string].
  tl_agent_cfg        m_tl_agent_cfg;
  rand tl_agent_cfg   m_tl_agent_cfgs[string];

  // Override this alert name at `initialize` if it's not as below.
  string              tl_intg_alert_name = "fatal_fault";
  string              sec_cm_alert_name  = "fatal_fault";

  // A description of fields whose values will change after an alert caused by a corrupt bus access
  //
  // This is an associative array, keyed by fields and with a value that is the value that the field
  // will take after the corrupt bus access. (The fields are usually single bit, so the value will
  // either be 1 (for a "error detected" flag) or 0 (for an "everything clear" flag).
  uvm_reg_data_t      tl_intg_alert_fields[dv_base_reg_field];

  // Flag to indicate tl mem access are gated due to local or global escalation.
  bit                 tl_mem_access_gated;

  // Flag to indicate if it is an IP or chip level testbench.
  bit                 is_chip;

  // Similar to the associative array above, if DUT has shadow registers, these two associative
  // arrays contains register fields related to shadow register's update and storage error status.
  uvm_reg_data_t      shadow_update_err_status_fields[dv_base_reg_field];
  uvm_reg_data_t      shadow_storage_err_status_fields[dv_base_reg_field];

  alert_agent_cfg     m_alert_agent_cfgs[string];
  push_pull_agent_cfg#(.DeviceDataWidth(EDN_DATA_WIDTH)) m_edn_pull_agent_cfgs[];

  // EDN clk freq setting, if EDN is present.
  rand uint edn_clk_freq_mhz;
  rand clk_freq_diff_e tlul_and_edn_clk_freq_diff;

  // Common interfaces - interrupts, alerts, edn clk.
  intr_vif            intr_vif;
  rst_shadowed_vif    rst_shadowed_vif;
  virtual clk_rst_if  edn_clk_rst_vif;

  // Default tl_access timeout - override in child classes where necessary
  uint tl_access_timeout_ns = default_spinwait_timeout_ns;

  // If the data intg is passthru for the memory and the data intg value in mem is incorrect, it
  // won't trigger d_error in this mem block and the check is done in the processor
  // User can set this flag to disable the check for d_user.data_intg
  bit disable_d_user_data_intg_check_for_passthru_mem;

  // Clone the default_map to jtag_riscv_map via adding `run_opts: ["create_jtag_riscv_map=1"]`.
  // After setting this flag, please do not forget to set the correct sequencer to this map,
  // and if needed, set the map as default_map.
  uvm_reg_map jtag_riscv_map;

  uint num_interrupts;
  uint num_edn;

  // Knob to disable random delays in specific `prim_cdc_rand_delay`s even if CDC instrumentation is
  // generally enabled.  This takes one absolute path to a `prim_cdc_rand_delay` instance per array
  // element.
  //
  // This can be used to disable CDC instrumentation specifically for `prim_alert_sender`s, for
  // which the scoreboard -- if random CDC delays were enabled -- would not know precisely in which
  // clock cycle the handshake for an alert completes and thus could not accurately predict whether
  // an alert request gets merged with an outstanding request or not (#18796).
  string disabled_prim_cdc_rand_delays[];

  // if module has alerts, this list_of_alerts needs to override in cfg before super.initialize()
  // function is called
  string list_of_alerts[] = {};

  constraint edn_clk_freq_mhz_c {
    solve tlul_and_edn_clk_freq_diff before edn_clk_freq_mhz;

    if (tlul_and_edn_clk_freq_diff == ClkFreqDiffNone) {
      edn_clk_freq_mhz == clk_freq_mhz;
    } else if (tlul_and_edn_clk_freq_diff == ClkFreqDiffSmall) {
      edn_clk_freq_mhz != clk_freq_mhz;
      // This could have used a function, but per the LRM that could cause circular
      // constraints against the "solve ... before" above. Same thing below for the
      // "big" setting.
      // cast to `int`, as edn_clk_freq_mhz and clk_freq_mhz are unsigned.
      int'(edn_clk_freq_mhz - clk_freq_mhz) inside {[-2 : 2]};
    } else if (tlul_and_edn_clk_freq_diff == ClkFreqDiffBig) {
      // max diff is 100-24=76
      !(int'(edn_clk_freq_mhz - clk_freq_mhz) inside {[-70 : 70]});
    }

    `DV_COMMON_CLK_CONSTRAINT(edn_clk_freq_mhz)
  }

  `uvm_object_param_utils(cip_base_env_cfg #(RAL_T))

  function new (string name="");
    super.new(name);
  endfunction

  virtual function void do_print(uvm_printer printer);
    super.do_print(printer);

    printer.print_field_int("en_tl_err_cov", en_tl_err_cov, 1);
    printer.print_field_int("en_tl_intg_err_cov", en_tl_intg_err_cov, 1);
    printer.print_field_int("en_scb_tl_err_chk", en_scb_tl_err_chk, 1);
    printer.print_field_int("en_tl_req_abort", en_tl_req_abort, 1);
    printer.print_field_int("en_scb_ping_chk", en_scb_ping_chk, 1);
    printer.print_field_int("will_reset", will_reset, 1);
    printer.print_field_int("can_reset_with_csr_accesses", can_reset_with_csr_accesses, 1);

    // Only print out m_tl_agent_cfg under UVM_FULL (because a handle to it is also stored in
    // m_tl_agent_cfgs, which will be printed below)
    if (uvm_report_enabled(UVM_FULL, UVM_INFO, "config")) begin
      printer.print_object("m_tl_agent_cfg", m_tl_agent_cfg);
    end

    printer.print_array_header("m_tl_agent_cfgs", m_tl_agent_cfgs.size());
    foreach (m_tl_agent_cfgs[ral_name]) begin
      printer.print_object($sformatf("[%0s]", ral_name), m_tl_agent_cfgs[ral_name]);
    end
    printer.print_array_footer(m_tl_agent_cfgs.size());

    printer.print_string("tl_intg_alert_name", tl_intg_alert_name);
    printer.print_string("sec_cm_alert_name", sec_cm_alert_name);

    print_field_value_array("tl_intg_alert_fields", tl_intg_alert_fields, printer);

    printer.print_field_int("tl_mem_access_gated", tl_mem_access_gated, 1);
    printer.print_field_int("is_chip", is_chip, 1);

    print_field_value_array("shadow_update_err_status_fields",
                            shadow_update_err_status_fields, printer);
    print_field_value_array("shadow_storage_err_status_fields",
                            shadow_storage_err_status_fields, printer);

    printer.print_array_header("m_alert_agent_cfgs", m_alert_agent_cfgs.size());
    foreach (m_alert_agent_cfgs[name]) begin
      printer.print_object($sformatf("[%0s]", name), m_alert_agent_cfgs[name]);
    end
    printer.print_array_footer(m_alert_agent_cfgs.size());

    printer.print_array_header("m_edn_pull_agent_cfgs", m_edn_pull_agent_cfgs.size());
    foreach (m_edn_pull_agent_cfgs[i]) begin
      printer.print_object($sformatf("[%0d]", i), m_edn_pull_agent_cfgs[i]);
    end
    printer.print_array_footer(m_edn_pull_agent_cfgs.size());

    printer.print_field_int("edn_clk_freq_mhz", edn_clk_freq_mhz, 32, UVM_DEC);
    printer.print_generic("tlul_and_edn_clk_freq_diff",
                          "clk_freq_diff_e",
                          $bits(clk_freq_diff_e),
                          $sformatf("%0s (%0d)",
                                    ((tlul_and_edn_clk_freq_diff.name() == "") ?
                                     "??" : tlul_and_edn_clk_freq_diff.name()),
                                    tlul_and_edn_clk_freq_diff));

    printer.print_field_int("tl_access_timeout_ns", tl_access_timeout_ns, 32, UVM_DEC);
    printer.print_field_int("disable_d_user_data_intg_check_for_passthru_mem",
                            disable_d_user_data_intg_check_for_passthru_mem,
                            1);
    printer.print_field_int("num_interrupts", num_interrupts, 32);
    printer.print_field_int("num_edn", num_edn, 32);

    printer.print_array_header("disabled_prim_cdc_rand_delays",
                               disabled_prim_cdc_rand_delays.size());
    foreach (disabled_prim_cdc_rand_delays[i]) begin
      printer.print_string($sformatf("[%0d]", i), disabled_prim_cdc_rand_delays[i]);
    end
    printer.print_array_footer(disabled_prim_cdc_rand_delays.size());

    printer.print_array_header("list_of_alerts", list_of_alerts.size());
    foreach (list_of_alerts[i]) begin
      printer.print_string($sformatf("[%0d]", i), list_of_alerts[i]);
    end
    printer.print_array_footer(list_of_alerts.size());
  endfunction

  // A helper for do_print when it prints an array of values associated with fields
  //
  // Used for tl_intg_alert_fields, shadow_update_err_status_fields and
  // shadow_storage_err_status_fields.
  local function void print_field_value_array(string                   name,
                                              const ref uvm_reg_data_t array[dv_base_reg_field],
                                              uvm_printer              printer);
    printer.print_array_header(name, array.size());
    foreach (array[fld]) begin
      printer.print_field_int($sformatf("[%0s]", fld.get_full_name()),
                              array[fld],
                              $bits(uvm_reg_data_t));
    end
    printer.print_array_footer(array.size());
  endfunction

  // Initialize the register models in the environment
  //
  // This works by calling initialize_ral (implemented in dv_base_env_cfg) after ral_model_names has
  // been initialised. To add a new RAL model, a subclass should extend cip_base_env_cfg::initialize
  // with a function that adds the model's name to ral_model_names before calling
  // super.initialize().
  virtual function void initialize(bit inherit_ral_models = 1'b0);
    // Initialize the register models themselves. This uses initialize_ral, which is implemented in
    // dv_base_env_cfg.
    initialize_ral(bus_params_pkg::BUS_AW,
                   bus_params_pkg::BUS_DW,
                   bus_params_pkg::BUS_DBW,
                   inherit_ral_models);

    // Create downstream agent cfg objects.
    foreach (ral_model_names[ral_name]) begin
      m_tl_agent_cfgs[ral_name] = tl_agent_cfg::type_id::create({"m_tl_agent_cfg_", ral_name});
      m_tl_agent_cfgs[ral_name].if_mode = (is_active ? dv_utils_pkg::Host : dv_utils_pkg::Monitor);
      // TL host cannot support device same cycle response. Host may drive d_ready=0 when a_valid=1.
      m_tl_agent_cfgs[ral_name].host_can_stall_rsp_when_a_valid_high = $urandom_range(0, 1);

      // OpenTitan host should hold a_valid high until receiving a_ready, but it's valid behavior
      // to drop a_valid without a_ready
      // randomize `allow_a_valid_drop_wo_a_ready` to test TL device can support it
      m_tl_agent_cfgs[ral_name].allow_a_valid_drop_wo_a_ready = $urandom_range(0, 1);
    end

    // Assign handle to the default `m_tl_agent_cfg` for default `RAL_T`
    if (ral_model_names.size > 0) begin
      `DV_CHECK_FATAL(m_tl_agent_cfgs.exists(ral_type_name))
      m_tl_agent_cfg = m_tl_agent_cfgs[ral_type_name];
      `DV_CHECK_NE_FATAL(m_tl_agent_cfg, null)
    end

    check_shadow_reg_alerts();
    if (list_of_alerts.size() > 0) begin
      check_alert_configs();
      foreach(list_of_alerts[i]) begin
        string alert_name = list_of_alerts[i];
        m_alert_agent_cfgs[alert_name] = alert_agent_cfg::type_id::create(
            $sformatf("m_alert_agent_cfgs[%s]", alert_name));
        m_alert_agent_cfgs[alert_name].if_mode = (is_active ?
                                                  dv_utils_pkg::Device : dv_utils_pkg::Monitor);
        m_alert_agent_cfgs[alert_name].is_async = 1; // default async_on, can override this
        m_alert_agent_cfgs[alert_name].en_ping_cov = 0;
        m_alert_agent_cfgs[alert_name].en_lpg_cov = 0;
        `DV_CHECK_RANDOMIZE_FATAL(m_alert_agent_cfgs[alert_name])
      end
    end

    m_edn_pull_agent_cfgs = new[num_edn];
    foreach (m_edn_pull_agent_cfgs[i]) begin
      m_edn_pull_agent_cfgs[i] = push_pull_agent_cfg#(.DeviceDataWidth(EDN_DATA_WIDTH))::type_id::
                                 create("m_edn_pull_agent_cfgs");
      `DV_CHECK_RANDOMIZE_FATAL(m_edn_pull_agent_cfgs[i])
      m_edn_pull_agent_cfgs[i].agent_type = PullAgent;
      m_edn_pull_agent_cfgs[i].if_mode    = Device;
      m_edn_pull_agent_cfgs[i].hold_d_data_until_next_req = 1;
    end

    if (jtag_riscv_map != null) ral.set_base_addr(ral.default_map.get_base_addr(), jtag_riscv_map);
  endfunction

  // Return whether the scoreboard should check TL transactions for integrity.
  function bit get_en_scb_tl_err_chk();
    return en_scb_tl_err_chk;
  endfunction

  // Set whether the scoreboard should check TL transactions for integrity.
  //
  // This is a function to allow higher-level cfg objects to update children.
  virtual function void set_en_scb_tl_err_chk(bit value);
    en_scb_tl_err_chk = value;
  endfunction

  protected virtual function void post_build_ral_settings(dv_base_reg_block ral);
    // Usually plusargs are collected during build_phase, but need this variable here during RAL
    // initialization.
    bit create_jtag_riscv_map;
    void'($value$plusargs("create_jtag_riscv_map=%0b", create_jtag_riscv_map));

    // The +create_jtag_riscv_map flag tells the environment to take a clone of the uvm_reg_map for
    // its default register model (which is visible as cfg.ral) and store it in the jtag_riscv_map
    // class variable.
    if (create_jtag_riscv_map && ral.get_name() == ral_type_name) begin
      jtag_riscv_map = clone_reg_map("jtag_riscv_map", ral.default_map);
      `uvm_info(`gfn, "Cloned default_map to jtag_riscv_map.", UVM_HIGH)
    end
  endfunction

  virtual function void check_alert_configs();
    dv_base_reg_block sub_blks[$];
    ral.get_dv_base_reg_blocks(sub_blks);

    // For top-level, check alert_configs by each sub-block that triggers alerts.
    if (sub_blks.size() > 0) begin
      foreach(sub_blks[i]) begin
        // top-level alert name is consist of ${block_name}_${alert_name}
        // the following logic will take ${alert_name} in each block into a alerts_q and compare
        // against the block's alert_test field names
        string alerts_q[$];
        string blk_name = sub_blks[i].get_name();
        foreach (list_of_alerts[j]) begin
          string alert_name = list_of_alerts[j];
          if (alert_owner_blk(alert_name, sub_blks) == sub_blks[i]) begin
            alerts_q.push_back(alert_name.substr(blk_name.len() + 1, alert_name.len() - 1));
          end
        end
        if (alerts_q.size() > 0) check_alert_configs_by_block(sub_blks[i], alerts_q);
      end
    end else begin
      // For IP level testbench, directly use ral as dv_base_reg_block object.
      string alerts_q[$] = list_of_alerts;
      check_alert_configs_by_block(ral, alerts_q);
    end
  endfunction

  // Return the most specific register block that owns an alert
  //
  // This is useful in a top-level test, where the environment wants to collect up alerts associated
  // with each smaller uvm_reg_block.
  //
  // A block with name B is considered to own alerts with names like "B_some_name". There might be
  // multiple blocks that are prefixes (for example, we have blocks "A" and "A_B" and an alert
  // called "A_B_some_name"). In that situation, the longest-named block is considered the owner.
  //
  //    alert_name: The name of the alert to look up.
  //    blks:       A queue of register blocks, which might be the owner of the alert.
  //
  // Returns: The register block that is the owner of the alert, or null if there is no match.
  function dv_base_reg_block alert_owner_blk(string alert_name,
                                             const ref dv_base_reg_block blks[$]);
    // The matching block.
    dv_base_reg_block match;

    // The length of the current matching block (if match is not null).
    int unsigned match_len;

    foreach (blks[i]) begin
      string blk_name = blks[i].get_name();

      // If this name is no longer than the longest match so far, it definitely can't be the longest
      // match.
      if (blk_name.len() <= match_len) begin
        continue;
      end

      // If blk_name is B, we are checking whether alert_name is of the form B_C for some C. This is
      // only possible if C is a non-empty string, so the alert name must have enough characters for
      // B plus the underscore and at least one other character.
      if (alert_name.len() < blk_name.len() + 2) begin
        continue;
      end

      // Check that the alert name actually starts with "B_". Requiring the underscore keeps the
      // match on a name boundary.
      if (alert_name.substr(0, blk_name.len()) != {blk_name, "_"}) begin
        continue;
      end

      // We have a match and have already checked it is longer than any existing match.
      match     = blks[i];
      match_len = blk_name.len();
    end

    return match;
  endfunction

  // Checks if the hardcoded cfg.list_of_alerts array matches the information in corresponding
  // alert_test register.
  virtual function void check_alert_configs_by_block(dv_base_reg_block blk,
                                                     const ref string  alert_names[$]);
    dv_base_reg alert_test_csr;
    alert_test_csr = blk.get_dv_base_reg_by_name("alert_test");
    `DV_CHECK_NE_FATAL(alert_test_csr, null,
                       $sformatf("cannot find alert_test csr in %0s", blk.get_name()))

    // Ignore the `regwen` field in the alert_test register
    begin
      uvm_reg_field alert_test_fields[$];
      int num_alert_test_fields;
      alert_test_csr.get_fields(alert_test_fields);
      foreach (alert_test_fields[i]) begin
        if (alert_test_fields[i].get_name() != "regwen") num_alert_test_fields++;
      end
      `DV_CHECK_EQ(num_alert_test_fields, alert_names.size(),
                   "alert_test field number and list_of_alerts size mismatch")
    end

    foreach(alert_names[i]) begin
      uvm_reg_field alert_test_field = blk.get_field_by_name(alert_names[i]);
      `DV_CHECK_NE_FATAL(alert_test_field, null, $sformatf("cannot find field %s", alert_names[i]))
      `DV_CHECK_EQ(alert_test_field.get_lsb_pos(), i,
                   $sformatf("alert %0s position does not match", alert_names[i]))
    end
  endfunction

  // This function retrieves all shadowed registers in the design, then check:
  // - If the update error and storage error alerts are assigned to each shadowed register
  // - If input alert names are within the cfg.list_of_alerts
  // - Note that shadow alerts originating inside the alert_handler are not checked here
  //   since these are wired up as "local" alerts within the alert_handler.
  virtual function void check_shadow_reg_alerts();
    dv_base_reg shadowed_csrs[$];
    string update_err_alert_name, storage_err_alert_name;

    foreach (ral_models[i]) ral_models[i].get_shadowed_regs(shadowed_csrs);
    foreach (shadowed_csrs[i]) begin
      update_err_alert_name = shadowed_csrs[i].get_update_err_alert_name();
      storage_err_alert_name = shadowed_csrs[i].get_storage_err_alert_name();

      if (update_err_alert_name == "" || storage_err_alert_name == "") begin
        `uvm_fatal(shadowed_csrs[i].get_full_name,
                   "please add update_err and storage_err alert names in Hjson!")
      end

      // check if alert names are valid
      if (!(update_err_alert_name inside {list_of_alerts} ||
          update_err_alert_name == "alert_handler_")) begin
        `uvm_fatal(shadowed_csrs[i].get_full_name, $sformatf(
                   "update_err alert name %0s not in list_of_alerts", update_err_alert_name))
      end
      if (!(storage_err_alert_name inside {list_of_alerts} ||
          storage_err_alert_name == "alert_handler_")) begin
        `uvm_fatal(shadowed_csrs[i].get_full_name, $sformatf(
                   "storage_err alert name %0s not in list_of_alerts", storage_err_alert_name))
      end
    end

  endfunction

  // This can be used to stop transaction generators either upon reset or in preparation to issue a
  // random reset.
  function bit stop_transaction_generators();
    return this.will_reset || this.under_reset;
  endfunction

  // This can be used to announce the intention to generate a random reset soon, to allow
  // transaction generators to stop, and fire a reset with no outstanding transactions.
  virtual function void set_intention_to_reset();
    `uvm_info(`gfn, "Setting intention to reset", UVM_MEDIUM)
    this.will_reset = 1'b1;
  endfunction

  // This dv_base_env_cfg function is called by dv_base_scoreboard::monitor_reset when it sees a
  // reset on the main clk_rst_if.
  //
  // The override here clears the will_reset flag (since we have now seen the reset we were waiting
  // for).
  function void reset_asserted();
    super.reset_asserted();
    this.will_reset = 0;
  endfunction

endclass
