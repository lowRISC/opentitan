// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

class cheriot_mem_sys_env_cfg extends cip_base_env_cfg #(.RAL_T(cheriot_mem_sys_regs_reg_block));

  // The agents besides the CIP ones (the `regs` port and the alert):
  // - the core on the core data port;
  // - TL-UL hosts on the core's revocation bitmap port and the software bitmap window;
  // - TL-UL devices on the host ports: the crossbar as the core and the revocation engine see it,
  //   and the meta SRAM.
  rand cheriot_mem_sys_core_agent_cfg m_core_agent_cfg;
  rand tl_agent_cfg                   m_corerevbm_agent_cfg;
  rand tl_agent_cfg                   m_revbm_agent_cfg;
  rand tl_agent_cfg                   m_cored_h_agent_cfg;
  rand tl_agent_cfg                   m_tbre_h_agent_cfg;
  rand tl_agent_cfg                   m_meta_agent_cfg;

  // The memories behind the host ports: the crossbar's (SRAM, NVM, untagged memory; the core and
  // the revocation engine see the same one) and the meta SRAM.
  mem_model#(.AddrWidth(32)) data_mem;
  mem_model#(.AddrWidth(32)) meta_mem;

  // The C reference model checks the subsystem (cheriot_mem_sys_scoreboard). The feature tests
  // turn it on; +cheriot_mem_sys_cmodel=1 turns it on for any test.
  bit          en_cmodel;

  // ---- Must-fail twins: one deliberately broken comparison per run ----
  // +cheriot_mem_sys_corrupt=<name> breaks the corrupt_at-th comparison of that kind (see
  // corrupt_kind_e); corrupt_check() is the only place that decides it. The scoreboard reports a
  // run whose fault never reached its comparison.
  corrupt_kind_e corrupt_kind = CorruptNone;
  int unsigned   corrupt_at   = 1;
  int unsigned   corrupt_seen;
  bit            corrupt_applied;
  // Errors raised after the corruption: each one is the checker catching it.
  int unsigned   corrupt_detected;
  // +cheriot_mem_sys_cmodel_corrupt=<n>: the C model test's must-fail twin (cmodel_random's
  // _inject_fail). The n-th core read that is compared is compared with one compared bit flipped
  // (cheriot_mem_sys_scoreboard::corrupt_core_read).
  int unsigned   cmodel_corrupt;

  // What a test and the environment tell each other while the test runs.
  cheriot_mem_sys_run_state run;

  // A negative test passes only when its checker catches the corruption.
  function bit negative_test();
    return corrupt_kind != CorruptNone || cmodel_corrupt != 0;
  endfunction
  // Whether this comparison of kind `kind` is the one to break.
  function bit corrupt_check(corrupt_kind_e kind);
    if (kind != corrupt_kind || corrupt_applied) return 0;
    corrupt_seen++;
    if (corrupt_seen < corrupt_at) return 0;
    corrupt_applied = 1;
    `uvm_info("CMS_CORRUPT", $sformatf("%s comparison %0d deliberately corrupted", kind.name(),
                                      corrupt_seen), UVM_LOW)
    return 1;
  endfunction

  // The kind named on the command line.
  protected function corrupt_kind_e corrupt_kind_of(string name);
    case (name)
      "":             return CorruptNone;
      "data":         return CorruptData;
      "load_tag":     return CorruptLoadTag;
      "sticky_tag":   return CorruptStickyTag;
      "err":          return CorruptErr;
      "revbm":        return CorruptRevbm;
      "epoch":        return CorruptEpoch;
      "sweep":        return CorruptSweep;
      "race":         return CorruptRace;
      "latency":      return CorruptLatency;
      "trvk":         return CorruptTrvk;
      "backpressure": return CorruptBackpressure;
      "forward":      return CorruptForward;
      default: `uvm_fatal("CMS_CORRUPT", {"unknown +cheriot_mem_sys_corrupt=", name})
    endcase
    return CorruptNone;
  endfunction

  virtual pins_if #(1) scan_rst_vif;

  constraint cored_h_idle_rsp_c {
    m_cored_h_agent_cfg.invalidate_d_x == 1'b0;
  }

  // The lockstep comparison covers "all bits of these outputs ..., including the payload of TL-UL
  // channels that are not valid" (theory_of_operation.md), and outputs follow idle inputs: an X
  // idle payload makes the comparison X (LockstepAlertKnown_A). The other TL-UL agents drive known
  // (random) idle fields too; the core agent never drives X.
  constraint lockstep_known_idle_c {
    m_corerevbm_agent_cfg.invalidate_a_x == 1'b0;
    m_revbm_agent_cfg.invalidate_a_x == 1'b0;
    m_tbre_h_agent_cfg.invalidate_d_x == 1'b0;
    m_meta_agent_cfg.invalidate_d_x == 1'b0;
  }

  `uvm_object_utils_begin(cheriot_mem_sys_env_cfg)
    `uvm_field_object(m_core_agent_cfg,      UVM_DEFAULT)
    `uvm_field_object(m_corerevbm_agent_cfg, UVM_DEFAULT)
    `uvm_field_object(m_revbm_agent_cfg,     UVM_DEFAULT)
    `uvm_field_object(m_cored_h_agent_cfg,   UVM_DEFAULT)
    `uvm_field_object(m_tbre_h_agent_cfg,    UVM_DEFAULT)
    `uvm_field_object(m_meta_agent_cfg,      UVM_DEFAULT)
    `uvm_field_int   (en_cmodel,             UVM_DEFAULT)
  `uvm_object_utils_end

  `uvm_object_new

  virtual function void initialize(bit inherit_ral_models = 1'b0);
    list_of_alerts = cheriot_mem_sys_env_pkg::LIST_OF_ALERTS;
    super.initialize(inherit_ral_models);
    num_interrupts = ral.intr_state.get_n_used_bits();

    // Status field the TL-UL integrity error test checks.
    tl_intg_alert_fields[ral.fatal_err_code.reg_intg] = 1;

    // Status fields the shadow register error tests check.
    shadow_update_err_status_fields[ral.recov_err_code.shadow_update_err] = 1;
    shadow_storage_err_status_fields[ral.fatal_err_code.shadow_storage_err] = 1;

    m_core_agent_cfg = cheriot_mem_sys_core_agent_cfg::type_id::create("m_core_agent_cfg");
    m_core_agent_cfg.if_mode = dv_utils_pkg::Host;

    m_corerevbm_agent_cfg = new_tl_agent_cfg("m_corerevbm_agent_cfg", dv_utils_pkg::Host);
    m_revbm_agent_cfg     = new_tl_agent_cfg("m_revbm_agent_cfg",     dv_utils_pkg::Host);
    m_cored_h_agent_cfg   = new_tl_agent_cfg("m_cored_h_agent_cfg",   dv_utils_pkg::Device);
    m_tbre_h_agent_cfg    = new_tl_agent_cfg("m_tbre_h_agent_cfg",    dv_utils_pkg::Device);
    m_meta_agent_cfg      = new_tl_agent_cfg("m_meta_agent_cfg",      dv_utils_pkg::Device);

    run      = cheriot_mem_sys_run_state::type_id::create("run");
    data_mem = mem_model#(.AddrWidth(32))::type_id::create("data_mem");
    meta_mem = mem_model#(.AddrWidth(32))::type_id::create("meta_mem");

    begin
      string name;
      void'($value$plusargs("cheriot_mem_sys_corrupt=%s", name));
      corrupt_kind = corrupt_kind_of(name);
    end
    void'($value$plusargs("cheriot_mem_sys_corrupt_at=%d", corrupt_at));
    void'($value$plusargs("cheriot_mem_sys_cmodel=%b", en_cmodel));
    void'($value$plusargs("cheriot_mem_sys_cmodel_corrupt=%d", cmodel_corrupt));
  endfunction

  // A host holds a request until it is taken, one in flight; a device takes up to 16.
  protected function tl_agent_cfg new_tl_agent_cfg(string name, dv_utils_pkg::if_mode_e mode);
    tl_agent_cfg c = tl_agent_cfg::type_id::create(name);
    c.if_mode = mode;
    c.max_outstanding_req = (mode == dv_utils_pkg::Host) ? 1 : 16;
    // Memory sequences choose each response delay, including deliberate stalls in race tests.
    // tl_device_driver otherwise substitutes its own random delay and ignores that stimulus.
    if (mode == dv_utils_pkg::Device) c.use_seq_item_d_valid_delay = 1'b1;
    c.allow_a_valid_drop_wo_a_ready = 1'b0;
    // The subsystem's sockets take the top bits of the source ID (tlul_socket_m1 idInRange): the
    // bitmap window passes the 4:1 meta SRAM socket (2 bits). 5-bit sources fit every path.
    if (mode == dv_utils_pkg::Host) c.valid_a_source_width = 5;
    return c;
  endfunction

endclass
