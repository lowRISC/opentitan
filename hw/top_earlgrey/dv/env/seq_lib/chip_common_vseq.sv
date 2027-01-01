// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

class chip_common_vseq extends chip_stub_cpu_base_vseq;
  `uvm_object_utils(chip_common_vseq)

  constraint num_trans_c {
    num_trans inside {[1:2]};
  }
  `uvm_object_new

  virtual task post_apply_reset(string reset_kind = "HARD");
    super.post_apply_reset(reset_kind);

    for (int ram_idx = 0; ram_idx < cfg.num_ram_ret_tiles; ram_idx++) begin
      cfg.mem_bkdr_util_h[chip_mem_e'(RamRet0 + ram_idx)].randomize_mem();
    end
    for (int ram_idx = 0; ram_idx < cfg.num_ram_main_tiles; ram_idx++) begin
      cfg.mem_bkdr_util_h[chip_mem_e'(RamMain0 + ram_idx)].randomize_mem();
    end
  endtask

  virtual task body();
    string csr_test_type;
    void'($value$plusargs("csr_%0s", csr_test_type));
    // sio are driven X when csb is inactive, but these pins can be configured as wakeup cause,
    // assign a known value to avoid X propagation in case that `PINMUX.WKUP_CAUSE` is programmed.
    cfg.chip_vif.spi_host_if.sio_out = $urandom;

    if (csr_test_type == "mem_walk" || common_seq_type == "mem_partial_access") begin
      set_mem_exclusions();
      // A walk already visits every word. The partial test scales with total memory size.
      num_trans = 1;
    end
    if (csr_test_type inside {"bit_bash", "aliasing"}) num_trans = 1;
    run_common_vseq_wrapper(num_trans);
  endtask : body

  virtual task pre_start();
    // CSR tests write to chip CSRs, which includes the pinmux registers. Random writes to the
    // pinmux may inadvertently connect the chip IOs to peripherals, causing Xs to propagate, if
    // the chip MIOs are not initialized. Hence, we weakly pull down ALL MIOs for these tests.
    cfg.chip_vif.mios_if.pins_pd = '1;

    super.pre_start();
    // Disable assertions failed due to CSR random write value.
    $assertoff(0,
        "tb.dut.top_earlgrey.earlgrey_pd_aon.u_adc_ctrl.u_adc_ctrl_core.u_adc_ctrl_fsm.LpSampleCntCfg_M");
    $assertoff(0,
        "tb.dut.top_earlgrey.earlgrey_pd_aon.u_adc_ctrl.u_adc_ctrl_core.u_adc_ctrl_fsm.NpSampleCntCfg_M");
  endtask

  virtual task post_start();
    super.post_start();
    $asserton(0,
        "tb.dut.top_earlgrey.earlgrey_pd_aon.u_adc_ctrl.u_adc_ctrl_core.u_adc_ctrl_fsm.LpSampleCntCfg_M");
    $asserton(0,
        "tb.dut.top_earlgrey.earlgrey_pd_aon.u_adc_ctrl.u_adc_ctrl_core.u_adc_ctrl_fsm.NpSampleCntCfg_M");
    cfg.chip_vif.mios_if.pins_pd = '0;
  endtask

  // These windows have RW bus permissions but cannot be tested as ordinary storage.
  // Keep them in the RAL for address decoding and the other common tests.
  local function void set_mem_exclusions();
    uvm_mem excluded[$] = '{
      // The stub CPU stays in ePMP mode. The bitmap requires CHERIoT mode.
      ral.cheriot_mem_sys_revbm.revbm,
      // Queue ports have side effects. The tables need the masked walk in I3C IP DV.
      ral.i3c0.hci_ports, ral.i3c0.tti_ports, ral.i3c0.dat, ral.i3c0.dct,
      ral.i3c1.hci_ports, ral.i3c1.tti_ports, ral.i3c1.dat, ral.i3c1.dct,
      // KMAC ignores writes until a state_write command claims the engine.
      ral.kmac.state,
      // The simulation SRAM is disconnected in stub CPU mode.
      ral.rv_core_ibex_cfg.dv_sim_window
    };
    uvm_mem mems[$];
    // The partial-access sequence can also write WO FIFOs, which have no readback.
    ral.get_memories(mems);
    foreach (mems[i]) begin
      if (mems[i].get_access() == "WO") excluded.push_back(mems[i]);
    end
    foreach (excluded[i]) begin
      uvm_resource_db#(bit)::set({"REG::", excluded[i].get_full_name()}, "NO_MEM_TESTS", 1);
    end
  endfunction

  // Read the whole word after a byte write so that damage to unselected lanes
  // is observable even if the random accesses never revisit the same word.
  local task check_byte_writes();
    uvm_mem mems[$];
    int unsigned checked = 0;
    ral.get_memories(mems);
    foreach (mems[i]) begin
      dv_base_mem mem;
      bit [BUS_AW-1:0] addr;
      bit [BUS_DW-1:0] data;
      `downcast(mem, mems[i])
      if (mem.get_access() != "RW" || !mem.get_mem_partial_write_support()) continue;
      if (uvm_resource_db#(bit)::get_by_name({"REG::", mem.get_full_name()},
                                             "NO_MEM_TESTS", 0) != null) continue;
      addr = mem.get_address();
      data = 32'h0123_4567;
      tl_access(.addr(addr), .write(1), .data(data));
      data = 32'hfedc_ba98;
      tl_access(.addr(addr), .write(1), .data(data), .mask(4'b0010));
      tl_access(.addr(addr), .write(0), .data(data),
                .check_exp_data(1), .exp_data(32'h0123_ba67));
      checked++;
    end
    `DV_CHECK_GT_FATAL(checked, 0)
  endtask

  // Wait for cpu fetch enable before primary sequence start
  // in stub cpu test.
  virtual protected task run_common_vseq_wrapper(int num_times = 1);
    wait(cfg.chip_vif.pwrmgr_cpu_fetch_en == 1);
    if (common_seq_type == "mem_partial_access") begin
      `DV_CHECK_FATAL(cfg.en_scb_mem_chk && cfg.en_scb_tl_err_chk)
      // Unlike main and retention SRAM, secondary SRAM has no backdoor
      // initialization in post_apply_reset. Partial writes read the old word.
      csr_wr(.ptr(ral.sram_ctrl_sec_regs.ctrl), .value(2'b10));
      csr_spinwait(.ptr(ral.sram_ctrl_sec_regs.status.init_done), .exp_data(1),
                   .spinwait_delay_ns(1000), .timeout_ns(1_000_000));
      check_byte_writes();
      // Limit queued sequences to the stub port's capacity instead of using
      // the full chip TL source ID space. The agent can still pipeline requests.
      csr_utils_pkg::max_outstanding_accesses = cfg.m_tl_agent_cfg.max_outstanding_req;
    end
    super.run_common_vseq_wrapper(num_times);
  endtask
endclass
