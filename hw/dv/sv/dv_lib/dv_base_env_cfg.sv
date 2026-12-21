// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// A base environment configuration that is used for all OpenTitan environments.

class dv_base_env_cfg #(type RAL_T = dv_base_reg_block) extends uvm_object;

  // True if the environment is active (and thus drives sequences items to the dut). This is the
  // default.
  bit is_active = 1;

  // True if the scoreboard should be enabled. If it is false, the scoreboard still runs, but should
  // ignore its checks.
  //
  // This is a protected variable to allow higher level cfg objects to update child cfgs. Set/get
  // value with set_en_scb_model() and get_en_scb_model().
  protected bit m_en_scb_model = 1;

  // True if the scoreboard should check memory read transactions and predict memory updates from
  // write transactions.
  bit en_scb_mem_chk = 1;

  // Enable functional coverage collection. This causes monitors and scoreboards to collect coverage
  // (through a dv_base_env_cov object).
  bit en_cov = 0;

  // Enable CDC instrumentation
  bit en_dv_cdc = 0;

  // A bit that is true if the environment is currently under reset. This should controlled by
  // calling the reset_asserted and reset_deasserted functions. By default,
  // dv_base_scoreboard::monitor_reset maintains this value.
  bit under_reset = 0;

  // A flag to show that the initialize_ral method has been called. This is protected (rather than
  // local) to allow specialised environments to set it to avoid the initialize_ral method being
  // called.
  protected bit is_initialized = 0;

  // The scope and runtime of a existing test can be reduced by setting this variable. This is
  // useful to keep the runtime down especially in time-sensitive runs such as CI, which is meant
  // to check the code health and not find design bugs. It is set via plusarg and retrieved in
  // `dv_base_test`.
  bit smoke_test = 0;

  // If this is true, all UVCs should run with zero delays, which creates a high bandwidth test.
  rand bit zero_delays;

  // The type_name of the base RAL type (RAL_T). This is exposed explicitly, rather than being
  // accessed through RAL_T::type_name, because this allows subclasses of dv_base_env_cfg to
  // override the base RAL type without messing up the parameterized class type.
  //
  // This string will be added to ral_model_names at the start of the initialize function (which is
  // after a derived class can have overridden it).
  protected string ral_type_name = RAL_T::type_name;

  // The set of the names of RAL models that should exist by the end of `initialize_ral`.
  // Related agents and adapters will be created in the environment as well as connecting them with
  // the scoreboard.
  //
  // The set is implemented as an associative array whose keys are elements of the set (and whose
  // values contain no information).
  //
  // The model names (keys of ral_model_names) are used as indices into associative arrays for
  // ral_models, clk_rst_vifs and clk_freqs_mhz.
  //
  // To add another RAL model, a subclass of dv_base_env_cfg must make sure that the model's name is
  // added to this set before running dv_base_env_cfg::initialize_ral. One way to do this is to
  // implement the function itself and update the set before calling super.initialize_ral().
  protected bit ral_model_names[string];

  typedef string string_queue_t[$];

  function string_queue_t get_ral_model_names();
    string_queue_t ret;
    foreach (ral_model_names[name]) ret.push_back(name);
    return ret;
  endfunction

  // A RAL model for each name in ral_model_names.
  dv_base_reg_block ral_models[string];

  // A clock and reset interface for each name in ral_model_names. An item is the clock and reset
  // that should be used for the associated TL interface.
  virtual clk_rst_if clk_rst_vifs[string];

  // Clock frequencies for the TL interfaces indexed by the keys of ral_model_names.
  rand uint clk_freqs_mhz[string];

  // The "default" RAL's register model. This corresponds to RAL_T::type_name as a model name, and
  // the variable is of type RAL_T (a more specialised class) to simplify access.
  RAL_T ral;

  // The interface for the clock and reset assoicated with the default RAL.
  virtual clk_rst_if clk_rst_vif;

  // The frequency of the clock and reset assoicated with the default RAL.
  rand uint clk_freq_mhz;

  // Set zero_delays 40% of the time
  extern constraint zero_delays_c;

  // Constrain frequencies of the various clocks.
  extern constraint clk_freq_mhz_c;

  `uvm_object_param_utils(dv_base_env_cfg #(RAL_T))

  extern function new (string name="");

  extern function void pre_randomize();
  extern function void post_randomize();

  extern virtual function void do_record(uvm_recorder recorder);
  extern virtual function void do_copy(uvm_object rhs);
  extern virtual function bit do_compare(uvm_object rhs, uvm_comparer comparer);
  extern virtual function void do_pack(uvm_packer packer);
  extern virtual function void do_unpack(uvm_packer packer);
  extern virtual function void do_print(uvm_printer printer);

  // Configure whether this env_cfg is active
  //
  // Use this, rather than directly setting is_active, in order that any agents' configurations are
  // also updated.
  extern virtual function void set_is_active(bit active);

  // Get the value of en_scb
  extern function bit get_en_scb_model();

  // Wait until m_en_scb_model equals exp_value
  extern task wait_en_scb_model(bit exp_value);

  // Set the value of m_en_scb_model. This is a function to allow higher-level cfg objects to update
  // children.
  extern virtual function void set_en_scb_model(bit value);

  // Initialise the object with RAL models and set it up for randomisation
  //
  // The addr_width, data_width and be_width arguments are used to configure the analogous fields of
  // the dv_base_reg_block instances that are created.
  //
  // If inherit_ral_models is true, the object is already expected to have the RAL models (possibly
  // from a higher level of the testbench). If so, csr_base_addr should be ignored, but the other
  // initialisation for the object is still done.
  //
  // This function is virtual, allowing subclasses to set up list_of_alerts and num_interrupts.
  extern virtual function void initialize_ral(int unsigned addr_width,
                                              int unsigned data_width,
                                              int unsigned be_width,
                                              bit          inherit_ral_models);

  // Set pre-build RAL knobs.
  //
  // This method enables setting pre-build config knobs that can be used to control how the RAL
  // sub-structures are created.
  extern protected virtual function void pre_build_ral_settings(dv_base_reg_block ral);

  // Perform post-build, pre-lock modifications to the RAL.
  //
  // For some registers / fields, the correct access policies or reset values may not be set. Fixes
  // like those can be made with this method.
  extern protected virtual function void post_build_ral_settings(dv_base_reg_block ral);

  // Update the under_reset flag to match the fact that reset has been asserted. This is currently
  // driven by dv_base_scoreboard::monitor_reset.
  extern virtual function void reset_asserted();

  // Update the under_reset flag to match the fact that reset is no longer asserted. This is
  // currently driven by dv_base_scoreboard::monitor_reset.
  extern virtual function void reset_deasserted();

  // Create missing RAL models and set their base addresses based on the supplied arg.
  //
  // The addr_width, data_width and be_width arguments are used to configure the analogous fields of
  // the dv_base_reg_block instances that are created.
  extern local function void make_ral_models(int unsigned addr_width,
                                             int unsigned data_width,
                                             int unsigned be_width);

  // Create the named RAL model and give it a randomised base address.
  //
  // The addr_width, data_width and be_width arguments are used to configure the analogous fields of
  // the dv_base_reg_block that is created.
  extern local function void make_ral_model(string       ral_model_name,
                                            int unsigned addr_width,
                                            int unsigned data_width,
                                            int unsigned be_width);

  // Create the named register block. This protected function is virtual to allow subclasses to
  // customise how the register block is created.
  extern protected virtual function dv_base_reg_block create_ral_by_name(string name);
endclass

constraint dv_base_env_cfg::zero_delays_c {
  zero_delays dist {1'b0 := 6, 1'b1 := 4};
}

constraint dv_base_env_cfg::clk_freq_mhz_c {
  `DV_COMMON_CLK_CONSTRAINT(clk_freq_mhz)
  foreach (clk_freqs_mhz[i]) {
    `DV_COMMON_CLK_CONSTRAINT(clk_freqs_mhz[i])
  }
}

function dv_base_env_cfg::new (string name="");
  super.new(name);
endfunction

function void dv_base_env_cfg::pre_randomize();
  if (!is_initialized) `uvm_fatal(`gfn, "Run initialize_ral() before randomizing this object.")
endfunction

function void dv_base_env_cfg::post_randomize();
  if (clk_freqs_mhz.size > 0) begin
    `DV_CHECK_FATAL(clk_freqs_mhz.exists(ral_type_name))
    clk_freqs_mhz[ral_type_name] = clk_freq_mhz;
  end
endfunction

function void dv_base_env_cfg::do_record(uvm_recorder recorder);
  `uvm_fatal("not_supported", "do_record not implemented for dv_base_env_cfg.")
endfunction

function void dv_base_env_cfg::do_copy(uvm_object rhs);
  `uvm_fatal("not_supported", "do_copy not implemented for dv_base_env_cfg.")
endfunction

function bit dv_base_env_cfg::do_compare(uvm_object rhs, uvm_comparer comparer);
  `uvm_fatal("not_supported", "do_compare not implemented for dv_base_env_cfg.")
  return 0;
endfunction

function void dv_base_env_cfg::do_pack(uvm_packer packer);
  `uvm_fatal("not_supported", "do_pack not implemented for dv_base_env_cfg.")
endfunction

function void dv_base_env_cfg::do_unpack(uvm_packer packer);
  `uvm_fatal("not_supported", "do_unpack not implemented for dv_base_env_cfg.")
endfunction

function void dv_base_env_cfg::do_print(uvm_printer printer);
  int unsigned num_printed = 0;

  super.do_print(printer);

  printer.print_field_int("is_active", is_active, 1);
  printer.print_field_int("m_en_scb_model", m_en_scb_model, 1);
  printer.print_field_int("en_scb_mem_chk", en_scb_mem_chk, 1);
  printer.print_field_int("en_cov", en_cov, 1);
  printer.print_field_int("en_dv_cdc", en_dv_cdc, 1);
  printer.print_field_int("under_reset", under_reset, 1);
  printer.print_field_int("is_initialized", is_initialized, 1);
  printer.print_field_int("smoke_test", smoke_test, 1);
  printer.print_field_int("zero_delays", zero_delays, 1);
  printer.print_string("ral_type_name", ral_type_name);

  printer.print_array_header("ral_model_names", ral_model_names.size());
  foreach (ral_model_names[name]) begin
    printer.print_string($sformatf("[%0d]", num_printed), name);
    num_printed++;
  end
  printer.print_array_footer(ral_model_names.size());

  printer.print_array_header("ral_models", ral_models.size());
  foreach (ral_models[name]) begin
    printer.print_object($sformatf("[%0s]", name), ral_models[name]);
  end
  printer.print_array_footer(ral_models.size());

  printer.print_array_header("clk_freqs_mhz", clk_freqs_mhz.size());
  foreach (clk_freqs_mhz[name]) begin
    printer.print_field_int($sformatf("[%0s]", name), clk_freqs_mhz[name], 32, UVM_DEC);
  end
  printer.print_array_footer(clk_freqs_mhz.size());

  // Only print out ral under UVM_FULL (because a handle to it is also stored in ral_models, which
  // was already printed)
  if (uvm_report_enabled(UVM_FULL, UVM_INFO, "config")) begin
    printer.print_object("ral", ral);
  end

  printer.print_field_int("clk_freq_mhz", clk_freq_mhz, 32, UVM_DEC);
endfunction

function void dv_base_env_cfg::set_is_active(bit active);
  is_active = active;
endfunction

function bit dv_base_env_cfg::get_en_scb_model();
  return m_en_scb_model;
endfunction

task dv_base_env_cfg::wait_en_scb_model(bit exp_value);
  wait(m_en_scb_model == exp_value);
endtask

function void dv_base_env_cfg::set_en_scb_model(bit value);
  m_en_scb_model = value;
endfunction

function void dv_base_env_cfg::initialize_ral(int unsigned addr_width,
                                              int unsigned data_width,
                                              int unsigned be_width,
                                              bit          inherit_ral_models);
  if (is_initialized) `uvm_fatal(`gfn, "Cannot call initialize_ral when already initialized")

  // Add ral_type_name to ral_model_names (we just need the key in the array; the value has no
  // meaning)
  ral_model_names[ral_type_name] = 1'b0;

  is_initialized = 1'b1;

  if (inherit_ral_models) begin
    // If inherit_ral_models is true then there should already be a RAL model associated with each
    // name (including ral_type_name). Check that there is.
    foreach (ral_model_names[ral_name]) begin
      if (!ral_models.exists(ral_name)) begin
        `uvm_fatal(get_name(),
                   $sformatf("inherit_ral_models is true but there is no RAL model at %0s.",
                             ral_name))
      end
    end
  end else begin
    // As inherit_ral_models is false, we need to build them here.
    make_ral_models(addr_width, data_width, be_width);
  end

  // At this point, each RAL model will exist in the ral_models associative array. As a convenience,
  // set the "ral" class variable to the ral model defined for this type. This should have been
  // created with some subtype of RAL_T.
  if (!$cast(ral, ral_models[ral_type_name])) begin
    `uvm_fatal(get_name(),
               $sformatf("The register model stored under %0s cannot be cast to type RAL_T.",
                         ral_type_name))
  end

  // add items to clk_freqs_mhz before randomizing it
  foreach (ral_model_names[name]) begin
    clk_freqs_mhz[name] = 0;
  end
endfunction

function void dv_base_env_cfg::pre_build_ral_settings(dv_base_reg_block ral);
  // This is an empty function that a subclass can override
endfunction

function void dv_base_env_cfg::post_build_ral_settings(dv_base_reg_block ral);
  // This is an empty function that a subclass can override
endfunction

function void dv_base_env_cfg::reset_asserted();
  this.under_reset = 1;
  csr_utils_pkg::reset_asserted();
endfunction

function void dv_base_env_cfg::reset_deasserted();
  this.under_reset = 0;
  csr_utils_pkg::reset_deasserted();
endfunction

function void dv_base_env_cfg::make_ral_models(int unsigned addr_width,
                                               int unsigned data_width,
                                               int unsigned be_width);
  foreach (ral_model_names[name]) begin
    make_ral_model(name, addr_width, data_width, be_width);
  end

  if (!ral_models.exists(ral_type_name)) begin
    `uvm_fatal(get_name(),
               $sformatf("The generated RAL models don't include ral_type_name=%0s.",
                         ral_type_name))
  end
endfunction

function void dv_base_env_cfg::make_ral_model(string       ral_model_name,
                                              int unsigned addr_width,
                                              int unsigned data_width,
                                              int unsigned be_width);
  dv_base_reg_block reg_blk;

  if (ral_models.exists(ral_model_name)) begin
    // If there is already a model for this name, there's nothing to do (probably because the
    // env_cfg has already been initialised)
    return;
  end

  // If a model for this name doesn't already exist, we should make one.
  reg_blk = create_ral_by_name(ral_model_name);

  // Build the register block with an arbitrary base address. We'll randomize it once we've locked
  // the model (and thus know the alignment requirements).
  pre_build_ral_settings(reg_blk);
  reg_blk.build(.base_addr(0),
                .csr_excl(null),
                .addr_width(addr_width),
                .data_width(data_width),
                .be_width(be_width));
  post_build_ral_settings(reg_blk);

  // Lock the model. One side effect is that this will compute an initial address map (with offset
  // zero).
  reg_blk.lock_model();

  // Now pick a randomized base address. This has alignment requirements. Round up the largest
  // address in the initial address map to the next power of two: the base address must be divisible
  // by that power of two, ensuring that addresses within the block have predictable low bits.
  reg_blk.set_randomized_base_addr();

  if (reg_blk.get_name() == ral_type_name) `downcast(ral, reg_blk)

  ral_models[ral_model_name] = reg_blk;
endfunction

function dv_base_reg_block dv_base_env_cfg::create_ral_by_name(string name);
  uvm_object        obj;
  uvm_factory       factory;
  dv_base_reg_block ral;

  factory = uvm_factory::get();
  obj = factory.create_object_by_name(.requested_type_name(name), .name(name));
  if (obj == null) begin
    // print factory overrides to help debug
    factory.print();
    `uvm_fatal(`gfn,
               $sformatf({"Could not create %0s as a RAL model. ",
                          "See above for a list of type/instance overrides"},
                         name))
  end
  if (!$cast(ral, obj)) begin
    `uvm_fatal(`gfn, $sformatf("Cast failed - %0s is not a dv_base_reg_block", name))
  end
  return ral;
endfunction
