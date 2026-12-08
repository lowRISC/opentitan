// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

class kmac_common_vseq extends kmac_base_vseq;
  `uvm_object_utils(kmac_common_vseq)

  constraint num_trans_c {
    num_trans inside {[1:2]};
  }
  `uvm_object_new

  virtual task pre_start();
    do_kmac_init = 1'b0;
    super.pre_start();

    if (common_seq_type inside {"shadow_reg_errors", "shadow_reg_errors_with_csr_rw"}) begin
      csr_excl_item csr_excl = ral.get_excl_item();

      // When masking is enabled, shadow storage fatal error might cause req to drop without ack.
      if (cfg.disable_reqack_assertions_vif != null) cfg.disable_reqack_assertions_vif.drive(1);
      $assertoff(0, "tb.edn_if[0].ReqHighUntilAck_A");
      $assertoff(0, "tb.edn_if[0].AckAssertedOnlyWhenReqAsserted_A");
    end

    // The spec gives no latency for `entropy_cfg_regwen` to read 0 after a fatal error, so the
    // parallel CSR accesses of tl_intg_err must not check it or the register it locks.
    // check_tl_intg_error_response() checks both.
    // TODO(#32988): drop the exclusions once these CSR checks can predict `entropy_cfg_regwen`.
    if (common_seq_type == "tl_intg_err") begin
      csr_excl_item csr_excl = ral.get_excl_item();
      csr_excl.add_excl(ral.entropy_cfg_regwen.get_full_name(), CsrExclCheck, CsrRwTest);
      csr_excl.add_excl(ral.entropy_cfg_shadowed.get_full_name(), CsrExclAll, CsrRwTest);
    end
  endtask

  virtual task body();
    run_common_vseq_wrapper(num_trans);

    // If masking is enabled, re-enable any assertions that disable_reqack_assertions_vif is
    // disabling. This will have no effect if they were not disabled.
    if (cfg.disable_reqack_assertions_vif != null) cfg.disable_reqack_assertions_vif.drive(0);
  endtask : body

  virtual function void predict_shadow_reg_status(bit predict_update_err  = 0,
                                                  bit predict_storage_err = 0);
    super.predict_shadow_reg_status(predict_update_err, predict_storage_err);

    if (predict_storage_err) begin
      // A storage error is fatal, so `cfg_regwen` and `entropy_cfg_regwen` read 0. They are `RO`
      // registers, so the write access of the registers they lock is locked here.
      ral.cfg_regwen.cfg_regwen.set_lockable_flds_access(.lock(1));
      ral.entropy_cfg_regwen.entropy_cfg_regwen.set_lockable_flds_access(.lock(1));
    end
  endfunction

  virtual task check_tl_intg_error_response();
    // A TL integrity error is fatal, so `cfg_regwen` and `entropy_cfg_regwen` read 0. They are `RO`
    // registers, so the write access of the registers they lock is locked here.
    ral.cfg_regwen.cfg_regwen.set_lockable_flds_access(.lock(1));
    ral.entropy_cfg_regwen.entropy_cfg_regwen.set_lockable_flds_access(.lock(1));
    fork
      super.check_tl_intg_error_response();
      // The spec gives no latency for `entropy_cfg_regwen` to read 0, so it is not one of the
      // `tl_intg_alert_fields` that are checked at once.
      csr_spinwait(.ptr(ral.entropy_cfg_regwen), .exp_data(0));
    join

    if (common_seq_type == "tl_intg_err") begin
      // Write the inverse of every field, Entropy Boot Mode included: the register must not change.
      csr_wr(.ptr(ral.entropy_cfg_shadowed), .value(~`gmv(ral.entropy_cfg_shadowed)),
             .en_shadow_wr(1), .predict(1));
      csr_rd_check(.ptr(ral.entropy_cfg_shadowed), .compare_vs_ral(1));
    end
  endtask

  virtual task check_sec_cm_fi_resp(sec_cm_base_if_proxy if_proxy);
    super.check_sec_cm_fi_resp(if_proxy);
    kmac_app_lock_check();
    kmac_sw_lock_check();
  endtask

  virtual function void sec_cm_fi_ctrl_svas(sec_cm_base_if_proxy if_proxy, bit enable);
    if (!uvm_re_match("*.u_sha3.u_state_regs*", if_proxy.path)) begin
      if (!enable) $assertoff(0, "tb.dut.u_sha3.FsmKnown_A");
      else         $asserton(0, "tb.dut.u_sha3.FsmKnown_A");
    end else if (!uvm_re_match("*.u_msgfifo.gen_normal_fifo.u_fifo_cnt*", if_proxy.path)) begin
      if (!enable) begin
        $assertoff(0, "tb.dut.u_msgfifo.u_msgfifo.DataKnown_A");
        $assertoff(0, "tb.dut.u_msgfifo.u_msgfifo.gen_normal_fifo.depthShallNotExceedParamDepth");
      end else begin
        $asserton(0, "tb.dut.u_msgfifo.u_msgfifo.DataKnown_A");
        $asserton(0, "tb.dut.u_msgfifo.u_msgfifo.gen_normal_fifo.depthShallNotExceedParamDepth");
      end
    end
  endfunction: sec_cm_fi_ctrl_svas

  virtual function void set_kmac_csr_assert_en(bit enable);
    if (!enable) begin
      $assertoff(0, "tb.dut.kmac_csr_assert.intr_enable_rd_A");
      $assertoff(0, "tb.dut.kmac_csr_assert.prefix_0_rd_A");
      $assertoff(0, "tb.dut.kmac_csr_assert.prefix_1_rd_A");
      $assertoff(0, "tb.dut.kmac_csr_assert.prefix_2_rd_A");
      $assertoff(0, "tb.dut.kmac_csr_assert.prefix_3_rd_A");
      $assertoff(0, "tb.dut.kmac_csr_assert.prefix_4_rd_A");
      $assertoff(0, "tb.dut.kmac_csr_assert.prefix_5_rd_A");
      $assertoff(0, "tb.dut.kmac_csr_assert.prefix_6_rd_A");
      $assertoff(0, "tb.dut.kmac_csr_assert.prefix_7_rd_A");
      $assertoff(0, "tb.dut.kmac_csr_assert.prefix_8_rd_A");
      $assertoff(0, "tb.dut.kmac_csr_assert.prefix_9_rd_A");
      $assertoff(0, "tb.dut.kmac_csr_assert.prefix_10_rd_A");
    end else begin
      $asserton(0, "tb.dut.kmac_csr_assert.intr_enable_rd_A");
      $asserton(0, "tb.dut.kmac_csr_assert.prefix_0_rd_A");
      $asserton(0, "tb.dut.kmac_csr_assert.prefix_1_rd_A");
      $asserton(0, "tb.dut.kmac_csr_assert.prefix_2_rd_A");
      $asserton(0, "tb.dut.kmac_csr_assert.prefix_3_rd_A");
      $asserton(0, "tb.dut.kmac_csr_assert.prefix_4_rd_A");
      $asserton(0, "tb.dut.kmac_csr_assert.prefix_5_rd_A");
      $asserton(0, "tb.dut.kmac_csr_assert.prefix_6_rd_A");
      $asserton(0, "tb.dut.kmac_csr_assert.prefix_7_rd_A");
      $asserton(0, "tb.dut.kmac_csr_assert.prefix_8_rd_A");
      $asserton(0, "tb.dut.kmac_csr_assert.prefix_9_rd_A");
      $asserton(0, "tb.dut.kmac_csr_assert.prefix_10_rd_A");
    end
  endfunction : set_kmac_csr_assert_en

  virtual function void shadow_reg_err_ctrl_svas(bit enable, string path = "*");
    set_kmac_csr_assert_en(enable);
    super.shadow_reg_err_ctrl_svas(enable, path);
  endfunction

  virtual protected function void set_tl_assert_en(bit enable, string path = "*");
    set_kmac_csr_assert_en(enable);
    super.set_tl_assert_en(enable, path);
  endfunction
endclass
