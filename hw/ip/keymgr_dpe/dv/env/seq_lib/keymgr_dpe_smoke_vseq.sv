// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

class keymgr_dpe_smoke_vseq extends keymgr_dpe_base_vseq;
  `uvm_object_utils(keymgr_dpe_smoke_vseq)

  extern function new(string name="");
  extern virtual task body();
endclass

function keymgr_dpe_smoke_vseq::new(string name="");
  super.new(name);
endfunction

task keymgr_dpe_smoke_vseq::body();
  // Issue the first advance operation to load the root key. This only requires to write
  // slot_dst_sel and operation fields of control_shadowed register.
  //
  // Root key has a default slot policy and max key version.
  //
  // Schedule the operation.
  load_root_key(.op(ADVANCE), .dst_slot(pick_invalid_slot_idx()));

  // Once the root key is loaded, an Advance, Erase or Disable operations can be requested.
  // Generating versioned keys can only be requested from slots having their allow_keygen policy
  // set.
  //
  // Advance the root slot one more time in order to generate versioned keys for HW / SW.
  //
  // Except of the root keys loading / reloading operation, every other advance and versioned key
  // generation operations will send a KDF request to either KMAC or OTBN to derive keys.
  // Randomize the KDF engine selection before the start of the operation.

  for (int unsigned i = 0; i < num_trans; i++) begin
    enum bit [1:0] {ADVANCE, GEN_SW_OUT = 2'b10, GEN_HW_OUT = 2'b11} op;

    // Destination for generated versioned keys.
    keymgr_dpe_key_dest_e dst_sel = None;

    // Any generated key up to this version is valid.
    int unsigned max_key_version;

    // Generate operation produce a key of this version. It should be <=
    // m_max_key_version[m_src_slot]
    int unsigned key_version;

    // Destination slot boot_stage.
    keymgr_dpe_boot_stage_e m_dst_boot_stage;

    for (int unsigned i = 0; i < op.num(); i++) begin
      // If true, then the fields only effected for an advance operation are randomized. Otherwise,
      // they are assigned to zero.
      bit is_op_advance = (op == ADVANCE)? 1'b1 : 1'b0;

      // If true, then the fields only effected for a versioned key generation are randomized.
      // Otherwise, they are assigned to zero.
      bit is_op_generate = (op != ADVANCE)? 1'b1 : 1'b0;

      // Check if the valid slots are available to advance and generating versioned keys.
      if (!is_valid_slots_exist())
       `uvm_fatal("No valid slots", "Slots unavailable for advancing or generating versioned keys")

      // Check if any invalid slots are available to store the derive key. If not, then remove valid
      // slot from the m_metadata_high list.
      if (!is_invalid_slots_exist() && is_op_advance) erase_slot(.dst_slot(pick_valid_slot_idx()));

      // Choose a valid slot for m_metadata_high list
      m_src_slot = pick_valid_slot_idx();

      // Randomize the selection of KDF engine used for an operation.
      rand_and_wr_kdf_engine_sel();

      case(op.name())
        "ADVANCE": begin
          if (m_metadata_high[m_src_slot].slot_policy.retain_parent)
            m_dst_slot = pick_invalid_slot_idx();

          // If retain_parent is false, then the derived key is stored in the same source slot.
          else m_dst_slot = m_src_slot;

          // Allow every slot to derive / generate keys but randomize the slot destionation
          // through retain_parent.
          m_slot_policy = '{allow_keygen  : 1'b1,
                            retain_parent : $urandom(),
                            exportable    : 1'b0,
                            allow_child   : 1'b1};

          m_dst_boot_stage = get_dst_boot_stage(m_src_slot);
          max_key_version  = $urandom();
        end
        "GEN_SW_OUT", "GEN_HW_OUT": begin
          key_version = $urandom_range(0, m_max_key_version[m_src_slot]);
          dst_sel     = (op == GEN_SW_OUT) ? None : keymgr_dpe_key_dest_e'($urandom_range(1, 4));
        end
      endcase

      issue_op(.control('{sw_binding_only : (is_op_advance)? $urandom() : 1'b0,
                          src_slot        : m_src_slot,
                          dst_slot        : m_dst_slot,
                          dst_sel         : dst_sel,
                          op              : operations_e'(op)}),
               .policy((is_op_advance)? m_slot_policy : '{default: 0}),
               .sw_binding((is_op_advance)? $urandom() : '0),
               .salt((is_op_generate) ? $urandom : '0),
               .max_key_ver((is_op_advance)? max_key_version : '0),
               .key_version((is_op_generate) ? key_version : '0),
               .is_root_key_loaded(m_is_root_key_loaded));

      // Wait for the operation to finish before requesting the next one.
      wait_op_complete(DONE_SUCCESS);

      // Update the DPE contents of the destination slot at the end of a successful operation.
      if (is_op_advance) begin
        $display("updating %0d slot", m_dst_slot);
        upd_slot_metadata(m_slot_policy, m_dst_boot_stage, 1, max_key_version, m_dst_slot);
        $display("metadata_high[dst : %0d] : %p", m_dst_slot, m_metadata_high[m_dst_slot]);
      end

      // Assign the next operation from the op list.
      op = op.next();
    end
  end

  // Disable keymgr_dpe at the end.
  disable_keymgr_dpe();
endtask : body
