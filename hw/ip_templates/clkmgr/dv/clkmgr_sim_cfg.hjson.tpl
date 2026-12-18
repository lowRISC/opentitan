// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
{
  // Name of the sim cfg - typically same as the name of the DUT.
  name: clkmgr

  // Top level dut name (sv module).
  dut: clkmgr

  // Top level testbench name (sv module).
  tb: tb

  // Simulator used to sign off this block
  tool: vcs

  // Fusesoc core file used for building the file list.
  fusesoc_core: ${instance_vlnv("lowrisc:dv:clkmgr_sim:0.1")}

  // Testplan hjson file.
  testplan: "{self_dir}/../data/clkmgr_testplan.hjson"

  // RAL spec - used to generate the RAL model.
  ral_spec: "{self_dir}/../data/clkmgr.hjson"

  // Import additional common sim cfg files.
  import_cfgs: [// Project wide common sim cfg file
                "{proj_root}/hw/dv/tools/dvsim/common_sim_cfg.hjson",
                // Common CIP test lists
                "{proj_root}/hw/dv/tools/dvsim/tests/csr_tests.hjson",
                "{proj_root}/hw/dv/tools/dvsim/tests/alert_test.hjson",
                "{proj_root}/hw/dv/tools/dvsim/tests/tl_access_tests.hjson",
                "{proj_root}/hw/dv/tools/dvsim/tests/stress_tests.hjson",
                "{proj_root}/hw/dv/tools/dvsim/tests/sec_cm_tests.hjson",
                "{proj_root}/hw/dv/tools/dvsim/tests/shadow_reg_errors_tests.hjson"
                ]

  // Add additional tops for simulation.
  sim_tops: ["clkmgr_bind",
             "clkmgr_cov_bind",
             "sec_cm_prim_count_bind",
             "sec_cm_prim_onehot_check_bind"]

  // Default iterations for all tests - each test entry can override this.
  reseed: 10

  // CLKMGR exclusion files.
  vcs_cov_excl_files: ["{self_dir}/cov/clkmgr_cov_manual_excl.el",
                       "{self_dir}/cov/clkmgr_cov_unr_excl.el"]

  // Handle generated coverage exclusion.
  overrides: [
    {
      name: default_vcs_cov_cfg_file
      value: "-cm_hier {dv_root}/tools/vcs/cover.cfg+{dv_root}/tools/vcs/common_cov_excl.cfg+{self_dir}/cov/clkmgr_cover.cfg+{self_dir}/cov/clkmgr_tgl_excl.cfg"
    }
    {
      // The register file is in the primary partition (see cov/cover_reg_top.cfg).
      name: cover_reg_top_vcs_cov_cfg_file
      value: "-cm_hier {dv_root}/tools/vcs/cover_reg_top.cfg+{dv_root}/tools/vcs/common_cov_excl.cfg+{self_dir}/cov/cover_reg_top.cfg"
    }
    {
      // X-propagation for both partitions (see xprop.cfg).
      name: vcs_xprop_cfg_file
      value: "{self_dir}/xprop.cfg"
    }
    {
      // The DUT is the two partitions, and the module that contains both is the testbench.
      // Xcelium's -covdut needs one module that contains the whole DUT. cov/cover.ccf selects the
      // partitions for coverage.
      name: xcelium_covdut
      value: "{tb}"
    }
    {
      // The DUT instance, for Xcelium's coverage report. The partitions are tb.dut_primary and
      // tb.dut_secondary, so the report starts at the testbench. common_sim_cfg.hjson sets
      // {tb}.dut, so this is an override.
      name: dut_instance
      value: "{tb}"
    }
    {
      // Select both partitions for Xcelium (see cov/cover.ccf).
      name: default_xcelium_cov_cfg_file
      value: "{self_dir}/cov/cover.ccf"
    }
    {
      // The shared Xcelium exclusions, then the same for the primary partition (see the script).
      name: xcelium_cov_excl_script
      value: "{dv_root}/tools/xcelium/common_cov_excl.tcl {self_dir}/cov/clkmgr_cov_excl.tcl"
    }
  ]
  // Default UVM test and seq class name.
  uvm_test: clkmgr_base_test
  uvm_test_seq: clkmgr_base_vseq

  // Disable clearing interrupts since clkmgr doesn't have any.
  run_opts: ["+do_clear_all_interrupts=0",
             // Enable cdc instrumentation.
             "+cdc_instrumentation_enabled=1"]

  // List of test specifications.
  tests: [
    {
      name: clkmgr_smoke
      uvm_test_seq: clkmgr_smoke_vseq
    }
  % if ext_clk_bypass:
    {
      name: clkmgr_extclk
      uvm_test_seq: clkmgr_extclk_vseq
    }
  % endif
    {
      name: clkmgr_frequency
      uvm_test_seq: clkmgr_frequency_vseq
    }
    {
      name: clkmgr_frequency_timeout
      uvm_test_seq: clkmgr_frequency_timeout_vseq
    }
  % if main_clk_div:
    {
      name: clkmgr_main_clk_div
      uvm_test_seq: clkmgr_main_clk_div_vseq
    }
    {
      name: clkmgr_main_clk_div_fault
      uvm_test_seq: clkmgr_main_clk_div_fault_vseq
    }
  % endif
    {
      name: clkmgr_peri
      uvm_test_seq: clkmgr_peri_vseq
    }
    {
      name: clkmgr_trans
      uvm_test_seq: clkmgr_trans_vseq
    }
    {
      name: clkmgr_clk_status
      uvm_test_seq: clkmgr_clk_status_vseq
    }
    {
      name: clkmgr_idle_intersig_mubi
      uvm_test_seq: clkmgr_trans_vseq
      run_opts: ["+clkmgr_mubi_mode=ClkmgrMubiIdle"]
    }
  % if ext_clk_bypass:
    {
      name: clkmgr_lc_ctrl_intersig_mubi
      uvm_test_seq: clkmgr_extclk_vseq
      run_opts: ["+clkmgr_mubi_mode=ClkmgrMubiLcCtrl"]
    }
    {
      name: clkmgr_lc_clk_byp_req_intersig_mubi
      uvm_test_seq: clkmgr_extclk_vseq
      run_opts: ["+clkmgr_mubi_mode=ClkmgrMubiLcHand"]
    }
    {
      name: clkmgr_clk_handshake_intersig_mubi
      uvm_test_seq: clkmgr_extclk_vseq
      run_opts: ["+clkmgr_mubi_mode=ClkmgrMubiHand"]
    }
    {
      name: clkmgr_div_intersig_mubi
      uvm_test_seq: clkmgr_extclk_vseq
      run_opts: ["+clkmgr_mubi_mode=ClkmgrMubiDiv"]
    }
  % endif
    {
      name: clkmgr_regwen
      uvm_test_seq: clkmgr_regwen_vseq
    }
  ]

  // List of regressions.
  regressions: [
    {
      name: smoke
      tests: ["clkmgr_smoke"]
    }
  ]
}
