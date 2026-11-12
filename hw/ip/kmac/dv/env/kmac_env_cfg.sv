// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

class kmac_env_cfg extends cip_base_env_cfg #(.RAL_T(kmac_reg_block));

  // ext interfaces
  kmac_vif kmac_vif;

  // If masking is enabled, this is a reqack_data_if instance that has been bound into an instance
  // of u_prim_sync_reqack_data in the design. This is null if masking is disabled.
  virtual pins_if #(1) disable_reqack_assertions_vif;

  rand kmac_app_agent_cfg m_kmac_app_agent_cfg[kmac_env_pkg::NUM_APP_INTF];
  rand key_sideload_agent_cfg keymgr_sideload_agent_cfg;

  // Masked KMAC is the default configuration
  bit enable_masking = 1;

  // Mirrors the EnFullKmac parameter. If 0, the keyed MAC is stripped out and only SHA3, SHAKE,
  // and cSHAKE are supported.
  bit enable_full_kmac = 1;

  // For the unmasked KMAC, the software key is not masked by default.
  bit sw_key_masked = 0;

  // Disable scb cycle accurate check ("status" and "intr_state" registers).
  bit do_cycle_accurate_check = 1;

  // Skip read check for some error test case
  bit skip_read_check = 0;

  // Tracks if a test invalidated the sideloading key.
  bit key_invalidated = 0;

  // Tracks if a sha3 sw control error is expected to occur.
  bit expect_sha3_sw_ctrl_err = 0;

  // These values are used by the test vector tests to select the correct vector text files.
  // These are unused by all other tests.
  int sha3_variant;
  int shake_variant;

  // Defines the maximum message size when randomizing the message.
  int unsigned max_msg_size = 10_000;

  `uvm_object_utils_begin(kmac_env_cfg)
  `uvm_object_utils_end

  `uvm_object_new

  virtual function void initialize(bit inherit_ral_models = 1'b0);
    num_edn = 1;
    list_of_alerts = kmac_env_pkg::LIST_OF_ALERTS;
    tl_intg_alert_name = "fatal_fault_err";
    sec_cm_alert_name  = "fatal_fault_err";
    super.initialize(inherit_ral_models);

    // Temporary fix for kmac_mem_walk only: exclude STATE from the generic uvm_mem_walk_seq.
    // STATE is RW in the RAL, but the RTL drops writes unless SW holds the `state_write` claim,
    // so the walk's readback check fails (e.g. wrote 'hffffffff, read 0).
    // TODO(#32250): replace with a STATE-aware walk that claims the block and checks accepted
    // writes/readback, dropped writes, reserved gaps, partial-write errors, and unmasked share 1.
    if ($test$plusargs("csr_mem_walk")) begin
      uvm_mem mems[$];
      ral.get_memories(mems);
      foreach (mems[i]) begin
        if (mems[i].get_name() == "state") begin
          uvm_resource_db#(bit)::set({"REG::", mems[i].get_full_name()},
                                     "NO_MEM_WALK_TEST", 1, this);
        end
      end
    end

    tl_intg_alert_fields[ral.status.alert_fatal_fault] = 1;
    tl_intg_alert_fields[ral.cfg_regwen.cfg_regwen] = 0;
    tl_intg_alert_fields[ral.status.sha3_idle] = 0;
    shadow_update_err_status_fields[ral.status.alert_recov_ctrl_update_err] = 1;
    shadow_storage_err_status_fields[ral.status.alert_fatal_fault] = 1;
    shadow_storage_err_status_fields[ral.cfg_regwen.cfg_regwen] = 0;
    shadow_storage_err_status_fields[ral.status.sha3_idle] = 0;

    for (int i = 0; i < kmac_env_pkg::NUM_APP_INTF; i++) begin
      string name = $sformatf("m_kmac_app_agent_cfg[%0d]", i);
      m_kmac_app_agent_cfg[i] = kmac_app_agent_cfg::type_id::create(name);
      m_kmac_app_agent_cfg[i].if_mode = dv_utils_pkg::Host;
      // ovewrite default value to match the interface spec
      // KeyMgr, LC_CTRL, ROM_CTRL unmasked and
      // OTBN is masked
      if (i == (kmac_env_pkg::NUM_APP_INTF -1)) m_kmac_app_agent_cfg[i].has_masking = 1'b1;
      else m_kmac_app_agent_cfg[i].has_masking = 1'b0;
    end
    keymgr_sideload_agent_cfg = key_sideload_agent_cfg#(keymgr_dpe_pkg::hw_key_req_t)::type_id
                                ::create("keymgr_sideload_agent_cfg");
    void'($value$plusargs("enable_masking=%0d", enable_masking));
    void'($value$plusargs("enable_full_kmac=%0d", enable_full_kmac));
    void'($value$plusargs("sw_key_masked=%0d", sw_key_masked));
    void'($value$plusargs("test_vectors_sha3_variant=%0d", sha3_variant));
    void'($value$plusargs("test_vectors_shake_variant=%0d", shake_variant));

    // set num_interrupts & num_alerts
    num_interrupts = ral.intr_state.get_n_used_bits();

    // only support 1 outstanding TL items in tlul_adapter
    m_tl_agent_cfg.max_outstanding_req = 1;

  endfunction

endclass
