// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

class keymgr_dpe_base_vseq extends cip_base_vseq #(
    .RAL_T               (keymgr_dpe_reg_block),
    .CFG_T               (keymgr_dpe_env_cfg),
    .COV_T               (keymgr_dpe_env_cov),
    .VIRTUAL_SEQUENCER_T (keymgr_dpe_virtual_sequencer)
  );

  `uvm_object_utils(keymgr_dpe_base_vseq)

  protected bit                         m_is_root_key_loaded;

  // Slot policy of the destination slot in an Advance operation. This should be set before
  // requesting an advance operation by writing SLOT_POLICY register.
  protected keymgr_dpe_policy_t         m_slot_policy;

  // Maintain the meta data for all the destination slots derived in an advanced operation. This is
  // required to maintain in order to issue valid or invalid operations.
  protected metadata_high_t             m_metadata_high[MAX_NUM_SLOTS];

  // Maximum key version of the destination slot. This should be set before requesting an advance
  // operation by writing MAX_KEY_VER_SHADOWED register.
  protected int unsigned                m_max_key_version[MAX_NUM_SLOTS];

  // The source or parent slot to advance in a current advance operation.
  protected rand bit [NUM_HW_SLOTS-1:0] m_src_slot;

  // The destination slot to store the derived secrets in a current advance operation.
  protected rand bit [NUM_HW_SLOTS-1:0] m_dst_slot;

  // This handle is set by the keymgr_dpe_base_test. This is used to start keymgr_dpe_base_seq in
  // pre_start call.
  local keymgr_dpe_sequencer            m_sqr;

  extern function new(string name="");

  // Called by keymgr_dpe_base_test to set m_sqr handle.
  extern function void set_local_sqr(keymgr_dpe_sequencer sqr);

  // The boot stage of the child / destination slot is an increment of the boot stage of the
  // parent / source stage by one until it reaches to "BootStageRuntime". Beyond that every slot's
  // boot stage will be "BootStageRuntime".
  extern protected function keymgr_dpe_boot_stage_e get_dst_boot_stage(
                                                    bit [NUM_HW_SLOTS-1:0] src_slot);

  // Checks if valid slots are available.
  extern protected function bit is_valid_slots_exist();

  // Checks if invalid slots are available.
  extern protected function bit is_invalid_slots_exist();

  // Return a random slot index from the list of valid slots. Call this only if
  // is_valid_slots_exist() returns true.
  extern protected function bit [NUM_HW_SLOTS-1:0] pick_valid_slot_idx();

  // Return a random slot index from the list of invalid slots. Call this only if
  // is_invalid_slots_exist() returns true.
  extern protected function bit [NUM_HW_SLOTS-1:0] pick_invalid_slot_idx();

  // Randomizes the KDF engine selection for an Advance and versioned key generation operations.
  extern protected task rand_and_wr_kdf_engine_sel();

  // Write CONTROL_SHADOWED register
  extern local task wr_control_reg(control_shadowed_t control);

  // Write CONTROL_SHADOWED and then START register to request an operation.
  extern local task wr_control_and_start_reg(control_shadowed_t control);

  // Wait for an operation to complete.
  extern protected task wait_op_complete(bit [1:0] exp_status);

  // Clear all the information stored in m_metadata_high and m_max_key_version arrays.
  extern protected function void clear_slot_metadata();

  // In order to request both valid and invalid operations, the information that we think exists in
  // the destination slot's METADATA* registers needs to be stored in m_meta_high and
  // m_max_key_version arrays. Note that the information stored in m_metadata_high and
  // m_max_key_version are the values written in the registers before the start of the
  // operation and not grabbed via bus reads.
  extern protected function void upd_slot_metadata(keymgr_dpe_policy_t     slot_policy,
                                                   keymgr_dpe_boot_stage_e boot_stage,
                                                   bit                     valid,
                                                   int unsigned            max_key_version,
                                                   bit [NUM_HW_SLOTS-1:0]  dst_slot);

  // Disable keymgr_dpe by requestion a Disable operation.
  extern protected task disable_keymgr_dpe();

  // Request an Erase operation to erase dst_slot indexed slot.
  extern protected task erase_slot(bit [NUM_HW_SLOTS-1:0] dst_slot);

  // This function can load both root and secondary root key by either requesting a load operation
  // or Advance when keymgr_dpe is in reset state.
  extern protected task load_root_key(operations_e op, bit [NUM_HW_SLOTS-1:0] dst_slot);

  // Requests an advance operation.
  extern protected task issue_advance_op(control_shadowed_t  control,
                                         keymgr_dpe_policy_t policy,
                                         int unsigned        sw_binding,
                                         int unsigned        max_key_ver);

  // Use to request both GEN_*_OUT operations to generate versioned keys for both HW and SW.
  extern protected task issue_gen_op(control_shadowed_t control,
                                     int unsigned       salt,
                                     int unsigned       key_version);

  // Decode the operation and request it via calling their respective tasks.
  extern protected task issue_op(control_shadowed_t  control,
                                 keymgr_dpe_policy_t policy,
                                 int unsigned        sw_binding,
                                 int unsigned        salt,
                                 int unsigned        max_key_ver,
                                 int unsigned        key_version,
                                 bit                 is_root_key_loaded);

  // Write all the *REGWEN registers.
  extern protected virtual task wr_regwen();

  // Overrides the base class method. This calls dut_init() that will apply reset and drive the
  // inputs to keymgr_dpe.
  extern virtual task pre_start();

  // Overrides the base class method. Called from pre_start() which actually contains the reset
  // application routine in the base class and inputs driving routine in this class.
  extern virtual task dut_init(string reset_kind = "HARD");
endclass

function keymgr_dpe_base_vseq::new(string name="");
  super.new(name);
endfunction

function void keymgr_dpe_base_vseq::set_local_sqr(keymgr_dpe_sequencer sqr);
  // This must be set in the agent. The base test calls this function to supply the handle to this
  // vseq. Check that it exist.
  if (sqr == null) `uvm_fatal("Null object", "m_sqr handle is null");

  m_sqr = sqr;
endfunction

function keymgr_dpe_boot_stage_e keymgr_dpe_base_vseq::get_dst_boot_stage(
                                                       bit [NUM_HW_SLOTS-1:0] src_slot);
  return ((m_metadata_high[src_slot].boot_stage == BootStageRuntime) ?
          BootStageRuntime :
          keymgr_dpe_boot_stage_e'(m_metadata_high[src_slot].boot_stage + 1));
endfunction

function bit keymgr_dpe_base_vseq::is_valid_slots_exist();
  for (int unsigned i = 0; i < NUM_HW_SLOTS; i++)
    if (m_metadata_high[i].valid) return 1;

  // No valid slot is available to advance or generate keys
  return 0;
endfunction

function bit keymgr_dpe_base_vseq::is_invalid_slots_exist();
  for (int unsigned i = 0; i < NUM_HW_SLOTS; i++)
    if (!m_metadata_high[i].valid) return 1;

  // Not invalid slot is available to store the advanced key
  return 0;
endfunction

function bit [NUM_HW_SLOTS-1:0] keymgr_dpe_base_vseq::pick_valid_slot_idx();
  bit [NUM_HW_SLOTS-1:0] valid_slots[$];

  for (int unsigned i = 0; i < NUM_HW_SLOTS; i++)
    if (m_metadata_high[i].valid) valid_slots.push_back(i);

  return valid_slots[$urandom_range(0, valid_slots.size()-1)];
endfunction

function bit [NUM_HW_SLOTS-1:0] keymgr_dpe_base_vseq::pick_invalid_slot_idx();
  bit [NUM_HW_SLOTS-1:0] invalid_slots[$];

  for (int unsigned i = 0; i < NUM_HW_SLOTS; i++)
    if (!m_metadata_high[i].valid) invalid_slots.push_back(i);

  return invalid_slots[$urandom_range(0, invalid_slots.size()-1)];
endfunction

task keymgr_dpe_base_vseq::rand_and_wr_kdf_engine_sel();
  kdf_engine_sel_t kdf_engine_sel;
  `DV_CHECK_STD_RANDOMIZE_FATAL(kdf_engine_sel);
  $display("kdf_engine_sel : %0s", kdf_engine_sel.name());
  csr_wr(.ptr(ral.kdf_engine_shadowed), .value(kdf_engine_sel));
endtask

task keymgr_dpe_base_vseq::wr_control_reg(control_shadowed_t control);
  ral.control_shadowed.sw_binding_only.set(control.sw_binding_only);
  ral.control_shadowed.slot_dst_sel.set(control.dst_slot);
  ral.control_shadowed.slot_src_sel.set(control.src_slot);
  ral.control_shadowed.dest_sel.set(control.dst_sel);
  ral.control_shadowed.operation.set(control.op);
  csr_wr(.ptr(ral.control_shadowed), .value(ral.control_shadowed.get()));
endtask

task keymgr_dpe_base_vseq::wr_control_and_start_reg(control_shadowed_t control);
  wr_control_reg(control);

  $display("%0t done writing control",$realtime);
  // Start the operation.
  csr_wr(.ptr(ral.start), .value(1'b1));
  $display("%0t start the operation", $realtime);
endtask

task keymgr_dpe_base_vseq::wait_op_complete(bit [1:0] exp_status);
  forever begin
    bit [1:0] act_status;
    csr_rd(.ptr(ral.op_status), .value(act_status));
    if (exp_status == act_status) break;
  end
endtask

function void keymgr_dpe_base_vseq::clear_slot_metadata();
  for (int unsigned i = 0; i < NUM_HW_SLOTS; i++)
    upd_slot_metadata('{default : 0}, keymgr_dpe_boot_stage_e'(0), 0, '0, i);
endfunction

function void keymgr_dpe_base_vseq::upd_slot_metadata(keymgr_dpe_policy_t     slot_policy,
                                                      keymgr_dpe_boot_stage_e boot_stage,
                                                      bit                     valid,
                                                      int unsigned            max_key_version,
                                                      bit [NUM_HW_SLOTS-1:0]  dst_slot);

  m_metadata_high[dst_slot].slot_policy = slot_policy;
  m_metadata_high[dst_slot].boot_stage  = boot_stage;
  m_metadata_high[dst_slot].valid       = valid;
  m_max_key_version[dst_slot]           = max_key_version;
endfunction

task keymgr_dpe_base_vseq::disable_keymgr_dpe();

  control_shadowed_t control = '{op : DISABLE, dst_sel : keymgr_dpe_key_dest_e'(0), default : '0};

  wr_control_and_start_reg(control);

  wait_op_complete(DONE_SUCCESS);

  // Clear metadata arrays.
  clear_slot_metadata();
endtask

task keymgr_dpe_base_vseq::erase_slot(bit [NUM_HW_SLOTS-1:0] dst_slot);

  control_shadowed_t control = '{op       : ERASE,
                                 dst_sel  : keymgr_dpe_key_dest_e'(0),
                                 dst_slot : dst_slot,
                                 default  : '0};

  $display("%0t erase: control_shadowed : %p", $realtime, control);
  wr_control_and_start_reg(control);

  wait_op_complete(DONE_SUCCESS);

  // Erase the slot after the successful operation
  upd_slot_metadata('{default : 0}, keymgr_dpe_boot_stage_e'(0), 0, '0, dst_slot);
  $display("erase: metadata_high[dst : %0d] : %p", dst_slot, m_metadata_high[dst_slot]);
endtask

task keymgr_dpe_base_vseq::load_root_key(operations_e op, bit [NUM_HW_SLOTS-1:0] dst_slot);

  // Write the CONTROL_SHADOWED fields into the structure.
  //
  // Root key has a default slot policy and max key version. So, sending a write to those register
  // will have no effect.
  control_shadowed_t control = '{op       : op,
                                 dst_sel  : keymgr_dpe_key_dest_e'(0),
                                 dst_slot : dst_slot,
                                 default  : '0};

  wr_control_and_start_reg(control);

  // Wait for the operation to successfully finish in order to schedule the next one. Waiting for
  // the operation completion is required as the CONTROL_SHADOWED register is locked during an
  // operations, so writes to them to request a new operation will be ignored.
  wait_op_complete(DONE_SUCCESS);

  // If we are here, then this means that the root key was successfully loaded.
  m_is_root_key_loaded = 1;

  // Update the m_metadata[dst_slot] and m_max_key_version array. These arrays governs the
  // possible operations that are allowed to schedule for a destination slot or a destination
  // sideload port.
  upd_slot_metadata(DEFAULT_UDS_POLICY,
                    BootStageCreator,
                    1'b1,
                    DEFAULT_UDS_MAX_KEY_VERSION,
                    dst_slot);
endtask

task keymgr_dpe_base_vseq::issue_advance_op(control_shadowed_t  control,
                                            keymgr_dpe_policy_t policy,
                                            int unsigned        sw_binding,
                                            int unsigned        max_key_ver);

  // Set the fields of SLOT_POLICY register.
  ral.slot_policy.allow_keygen.set(policy.allow_keygen);
  ral.slot_policy.retain_parent.set(policy.retain_parent);
  ral.slot_policy.allow_child.set(policy.allow_child);

  // Write the slot policy of the destination slot.
  csr_wr(.ptr(ral.slot_policy), .value(ral.slot_policy.get()));

  // Write the SW bindings this will be utilized as part of KDF message during an Advance operation.
  csr_wr(.ptr(ral.sw_binding[control.dst_slot]), .value(sw_binding));

  // Write the maximum key version of the destination slot.
  csr_wr(.ptr(ral.max_key_ver_shadowed), .value(max_key_ver));

  // Write the CONTROL_SHADOWED register.
  wr_control_reg(control);
endtask

task keymgr_dpe_base_vseq::issue_gen_op(control_shadowed_t control,
                                        int unsigned       salt,
                                        int unsigned       key_version);

  // The key version used to generate versioned keys for HW and SW should be less than or equal to
  // the source slot's maximum key version.
  //
  // The key version will be utilized as part of KDF message during Gen HW / SW Output operation.
  csr_wr(.ptr(ral.key_version), .value(key_version));

  // SALT content will be utilized as part of KDF message during Gen HW / SW Output operation.
  csr_wr(.ptr(ral.salt[control.src_slot]), .value(salt));

  // Write the CONTROL_SHADOWED register.
  wr_control_reg(control);
endtask

task keymgr_dpe_base_vseq::issue_op(control_shadowed_t  control,
                                    keymgr_dpe_policy_t policy,
                                    int unsigned        sw_binding,
                                    int unsigned        salt,
                                    int unsigned        max_key_ver,
                                    int unsigned        key_version,
                                    bit                 is_root_key_loaded);

  $display("control_shadowed %p", control);
  case(control.op)
    ADVANCE:
      issue_advance_op(control, policy, sw_binding, max_key_ver);
    GEN_SW_OUT, GEN_HW_OUT:
      issue_gen_op(control, salt, key_version);
    ERASE, DISABLE:
      wr_control_reg(control);

    default:
      `uvm_error(`gfn,
                 $sformatf("Command %0s may be unknown or not implemeted yet", control.op.name()))
  endcase

  // Start the operation.
  csr_wr(.ptr(ral.start), .value(1'b1));
  $display("%0t start the operation", $realtime);
endtask

task keymgr_dpe_base_vseq::wr_regwen();
  csr_wr(.ptr(ral.reseed_interval_regwen), .value(1'b1));
  csr_wr(.ptr(ral.kdf_engine_regwen), .value(1'b1));
  csr_wr(.ptr(ral.slot_policy_regwen), .value(1'b1));
  csr_wr(.ptr(ral.sw_binding_regwen), .value(1'b1));
  csr_wr(.ptr(ral.max_key_ver_regwen), .value(1'b1));
endtask

task keymgr_dpe_base_vseq::pre_start();
  // m_sqr should have been supplied by the test in configure_sequence(). Check it exists.
  if (m_sqr == null) `uvm_fatal(get_name(), "m_sqr not configured.")

  super.pre_start();

  // If we are here, this means that the keymgr_dpe has come out of reset and the inputs are already
  // supplied via dut_init(). Now is the time to write all the *REGWEN registers before start
  // requesting the operations
  wr_regwen();
endtask

task keymgr_dpe_base_vseq::dut_init(string reset_kind = "HARD");
  keymgr_dpe_base_seq seq;

  super.dut_init();

  // The base class is done applying reset to the DUT at this point. Now randomize the
  // keymgr_dpe_seq here only once as the HW inputs that are going to be driven through that are
  // quasi-static.
  seq = keymgr_dpe_base_seq::type_id::create("seq");

  if (!seq.randomize()) `uvm_fatal(get_name(), "Failed to randomize seq!")

  seq.start(m_sqr);
endtask
