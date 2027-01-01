// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

class dv_base_test #(type CFG_T = dv_base_env_cfg,
                     type ENV_T = dv_base_env) extends uvm_test;
  `uvm_component_param_utils(dv_base_test #(CFG_T, ENV_T))

  ENV_T             env;
  CFG_T             cfg;
  bit               run_test_seq = 1'b1;
  // Name of the sequence that run_phase runs. A test may set it in its constructor or build_phase,
  // otherwise +UVM_TEST_SEQ gives it. A plusarg that names another sequence stops the test.
  string            test_seq_s;

  uint   max_quit_count  = 1;
  uint64 test_timeout_ns = 200_000_000; // 200ms
  uint   drain_time_ns   = 2_000;  // 2us
  bit    poll_for_stop   = 1'b0;
  uint   poll_for_stop_interval_ns = 1000;
  bit    print_topology  = 1'b0;

  `uvm_component_new

  virtual function void build_phase(uvm_phase phase);
    uvm_object_wrapper cfg_type;
    uvm_object         base_cfg;
    bit                plusarg_bit;

    dv_report_server  m_dv_report_server = new();
    dv_report_catcher m_report_catcher;
    uvm_report_server::set_server(m_dv_report_server);

    // Message catcher/demoter
    `uvm_create_obj(dv_report_catcher, m_report_catcher)
    // Add demoted messages - we need to do this here to catch build warnings
    add_message_demotes(m_report_catcher);
    // Register catcher
    uvm_report_cb::add(null, m_report_catcher);

    super.build_phase(phase);

    env = ENV_T::type_id::create("env", this);

    // Check whether there is a type for the environment config that has been registered in
    // config_db. Doing so is a way that a (templated) test can pass a specific type, allowing the
    // test class not to depend on that type.
    //
    // If the class hasn't chosen to do so, we can just use the type for CFG_T (part of the type of
    // this test)
    if (!uvm_config_db#(uvm_object_wrapper)::get(this, "env", "cfg_type", cfg_type)) begin
      cfg_type = CFG_T::get_type();
    end

    // Now we know the config type, see whether one has been created by the testbench, configured
    // and supplied through uvm_config_db.
    //
    // Note that we do the lookup through CFG_T rather than cfg_type, because the latter is only
    // known at runtime. If there isn't a cfg object that has been provided, we create one ourselves
    // and call its initialize() method.
    if (!uvm_config_db#(CFG_T)::get(this, "env", "cfg", cfg)) begin
      base_cfg = cfg_type.create_object("cfg");
      if (!base_cfg) begin
        `uvm_fatal(`gfn, $sformatf("Failed to create object of type %p", cfg_type))
      end

      // At this point, we will normally have just created an object of type CFG_T, but have a
      // handle to it with a weaker type. But we might have got an instance of some extension class
      // if one is passed as cfg_type. Either way, we should be able to cast the result to a CFG_T.
      if (!$cast(cfg, base_cfg)) begin
        `uvm_fatal(`gfn,
                   $sformatf("Failed to cast object of type %p to expected CFG_T class.", cfg_type))
      end

      initialize_env_cfg();
    end

    `DV_CHECK_RANDOMIZE_FATAL(cfg)
    uvm_config_db#(CFG_T)::set(this, "env", "cfg", cfg);

    // Enable scoreboard (and sub-scoreboard checks) via plusarg.
    if ($value$plusargs("en_scb=%0b", plusarg_bit)) begin
      cfg.set_en_scb_model(plusarg_bit);
    end
    void'($value$plusargs("en_scb_mem_chk=%0b", cfg.en_scb_mem_chk));

    // Enable fastest design performance by configuring zero delays in all agents.
    void'($value$plusargs("zero_delays=%0b", cfg.zero_delays));

    // Enable coverage collection.
    void'($value$plusargs("en_cov=%0b", cfg.en_cov));

    // Enable reduced runtime test.
    void'($value$plusargs("smoke_test=%0b", cfg.smoke_test));

    // Enable print_topology
    void'($value$plusargs("print_topology=%0b", print_topology));
    uvm_top.enable_print_topology = print_topology;

    void'($value$plusargs("cdc_instrumentation_enabled=%d", cfg.en_dv_cdc));

    // Register cfg in the config db. This might already have been registered, but that shouldn't
    // matter.
    uvm_config_db#(CFG_T)::set(this, "*", "cfg", cfg);

  endfunction : build_phase

  // Initialize an env_cfg that has been created in build_phase
  //
  // This virtual function allows classes that extend dv_base_test to configure the env_cfg before
  // or after calling dv_base_test::initialize_env_cfg (which calls initialize on the cfg object).
  //
  // The function is not called for cfg objects that are supplied through uvm_config_db (since they
  // are assumed to have been initialized in the testbench already).
  virtual function void initialize_env_cfg();
    cfg.initialize();
  endfunction

  virtual function void end_of_elaboration_phase(uvm_phase phase);
    super.end_of_elaboration_phase(phase);
    void'($value$plusargs("max_quit_count=%0d", max_quit_count));
    set_max_quit_count(max_quit_count);
    void'($value$plusargs("test_timeout_ns=%0d", test_timeout_ns));
    uvm_top.set_timeout((test_timeout_ns * 1ns));
  endfunction : end_of_elaboration_phase

  virtual task run_phase(uvm_phase phase);
    string plusarg_seq_s;

    super.run_phase(phase);
    void'($value$plusargs("drain_time_ns=%0d", drain_time_ns));
    phase.get_objection().set_drain_time(this, (drain_time_ns * 1ns));
    void'($value$plusargs("poll_for_stop=%0b", poll_for_stop));
    void'($value$plusargs("poll_for_stop_interval_ns=%0d", poll_for_stop_interval_ns));
    if (poll_for_stop) dv_utils_pkg::poll_for_stop(.interval_ns(poll_for_stop_interval_ns));
    // An empty +UVM_TEST_SEQ, as passed when the sim cfg leaves uvm_test_seq empty, keeps the
    // sequence that the test chose
    if ($value$plusargs("UVM_TEST_SEQ=%0s", plusarg_seq_s) && plusarg_seq_s != "") begin
      if (test_seq_s != "" && test_seq_s != plusarg_seq_s) begin
        `uvm_fatal(`gfn, $sformatf("The test runs %0s but +UVM_TEST_SEQ names %0s",
                                   test_seq_s, plusarg_seq_s))
      end
      test_seq_s = plusarg_seq_s;
    end
    if (run_test_seq) begin
      if (test_seq_s == "") begin
        `uvm_fatal(`gfn, "No test sequence: set test_seq_s in the test or pass +UVM_TEST_SEQ")
      end
      run_seq(test_seq_s, phase);
    end
  endtask : run_phase

  // Add message demotes here - hook to use by extended tests
  virtual function void add_message_demotes(dv_report_catcher catcher);
`ifdef UVM_VERSION_POST_2017
    // Warnings that only newer UVM versions give for these benches.
    catcher.add_change_sev("RegModel",
                           "Field *is not the only field within the entire bus width*",
                           UVM_INFO, .warning_only(1));
    catcher.add_change_sev("NO_VISIT_CHECK", "Because UVM_REGEX_NO_DPI is defined*",
                           UVM_INFO, .warning_only(1));
    catcher.add_change_sev("SEQPRTZMB",
                           "The parent process that called start* was terminated without killing*",
                           UVM_INFO, .warning_only(1));
    catcher.add_change_sev("UVM/FLD/GET_MIRRORED_VAL/VOL",
                           "Mirrored value returned for volatile field*",
                           UVM_INFO, .warning_only(1));
`endif
  endfunction

  virtual task run_seq(string test_seq_s, uvm_phase phase);
    uvm_sequence test_seq = create_seq_by_name(test_seq_s);

    configure_sequence(test_seq);

    `DV_CHECK_RANDOMIZE_FATAL(test_seq)

    `uvm_info(`gfn, {"Starting test sequence ", test_seq_s}, UVM_MEDIUM)
    phase.raise_objection(this, $sformatf("%s objection raised", `gn));
    test_seq.start(env.virtual_sequencer);
    phase.drop_objection(this, $sformatf("%s objection dropped", `gn));
    `uvm_info(`gfn, {"Finished test sequence ", test_seq_s}, UVM_MEDIUM)
  endtask

  // A virtual function that allows the test to set up the sequence to know about the sequencer
  // where it should run. This runs before the sequence is randomised, which allows the sequence to
  // constrain its randomisation using the environment's cfg handle (getting it through p_sequencer).
  //
  // The base class version of this function registers env.virtual_sequencer. If a testbench wishes
  // to register multiple sequencers with a virtual sequence, it can do so by overriding this
  // function.
  virtual function void configure_sequence(uvm_sequence seq);
    seq.set_sequencer(env.virtual_sequencer);
  endfunction

endclass : dv_base_test
