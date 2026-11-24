// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// Functions that model which TL-UL accesses a comportable block should reject.

// Return true if addr, once normalised, is inside a memory of block
function automatic bit is_tl_mem_addr(bit [AddrWidth-1:0] addr, dv_base_reg_block block);
  uvm_reg_addr_t norm_addr = block.get_normalized_addr(addr);
  addr_range_t   loc_mem_ranges[$];

  block.get_mem_ranges(loc_mem_ranges);

  foreach (loc_mem_ranges[i]) begin
    if (norm_addr inside {[loc_mem_ranges[i].start_addr : loc_mem_ranges[i].end_addr]}) begin
      return 1;
    end
  end
  return 0;
endfunction : is_tl_mem_addr

// Return a dv_base_mem for a memory at addr in block (with the default map's root map)
//
// Note that this doesn't normalise addr (on the basis that the caller probably wants the normalised
// address too).
//
// This function will always return a dv_base_mem handle and only returns null if it has just
// generated a uvm_error.
function automatic dv_base_mem get_tl_mem_at_addr(dv_base_reg_block block, uvm_reg_addr_t addr);
  uvm_mem     raw_mem = block.get_default_map().get_root_map().get_mem_by_offset(addr);
  dv_base_mem mem;

  if (raw_mem == null) begin
    `uvm_error("no_mem",
               $sformatf("Cannot find memory at offset 0x%0h in register block '%0s'.",
                         addr, block.get_name()))
    return null;
  end

  if (!$cast(mem, raw_mem)) begin
    `uvm_error("base_mem",
               $sformatf({"The memory at offset 0x%0h ",
                          "in register block '%0s' is not a dv_base_mem."},
                         addr, block.get_name()))
    return null;
  end

  return mem;
endfunction : get_tl_mem_at_addr

// Return true if item is a fetch from a register in the given block and the register's parent
// (which may be a sub-block of the block argument) doesn't allow CSR fetches.
function automatic bit is_tl_bad_csr_fetch(tl_seq_item item, dv_base_reg_block block);
  cip_tl_seq_item   cip_item;
  uvm_reg           tgt_reg;
  uvm_reg_block     base_parent_block;
  dv_base_reg_block parent_block;
  uvm_reg_addr_t    aligned_addr;

  `downcast(cip_item, item, , , msg_id)

  // If this isn't a fetch, return false.
  if (!(item.a_opcode == tlul_pkg::Get && cip_item.get_instr_type() == MuBi4True)) begin
    return 1'b0;
  end

  // Does this address a register? If not, return false.
  //
  // The look-up should be performed with read=1 (which is also the default), because this is a
  // Get transaction.
  aligned_addr = block.get_word_aligned_addr(item.a_addr);
  tgt_reg = block.get_default_map().get_root_map().get_reg_by_offset(aligned_addr, 1);
  if (tgt_reg == null) begin
    return 1'b0;
  end

  // If this *does* address a register, check with dv_base_reg_block::reg_allows_fetch. This will
  // walk up the hierarchy from the register, checking whether any of the blocks above allows a
  // fetch.
  return !dv_base_reg_block::reg_allows_fetch(tgt_reg);
endfunction : is_tl_bad_csr_fetch

// Return true if addr points at a register or inside a memory with the default reg_map for this
// block.
function automatic bit is_tl_access_mapped_addr(bit [AddrWidth-1:0] addr, dv_base_reg_block block);
  uvm_reg_map map = block.get_default_map().get_root_map();
  uvm_reg_addr_t norm_addr = block.get_normalized_addr(addr);

  // Check if it's a memory or register adddress. Passning read=0 to get_reg_by_offset means that
  // the code in uvm_reg_map will report write-only registers too.
  return is_tl_mem_addr(norm_addr, block) || (map.get_reg_by_offset(norm_addr, 1'b0) != null);
endfunction : is_tl_access_mapped_addr

// Return false if item accesses a memory of block in a way the memory does not allow: a write
// narrower than a word to a memory without partial write support, a read of a write-only memory or
// a write to a read-only memory. The output flags say which.
function automatic bit is_tl_mem_access_ok(tl_seq_item       item,
                                           dv_base_reg_block block,
                                           output bit        mem_byte_access_err,
                                           output bit        mem_wo_err,
                                           output bit        mem_ro_err);
  if (is_tl_mem_addr(item.a_addr, block)) begin
    dv_base_mem mem;
    string      mem_access;
    bit         invalid_access;

    mem = get_tl_mem_at_addr(block, block.get_normalized_addr(item.a_addr));

    // Fail gracefully if get_tl_mem_at_addr returns null: we will have just generated a uvm_error
    // anyway.
    if (mem == null) begin
      return 1;
    end

    mem_access = mem.get_access();

    // Check if write isn't full word for mem that doesn't allow byte access.
    if (!mem.get_mem_partial_write_support() &&
        (item.a_size != 2 || item.a_mask != '1) &&
        item.a_opcode inside {tlul_pkg::PutFullData, tlul_pkg::PutPartialData}) begin
      invalid_access = 1;
      mem_byte_access_err = 1;
    end

    // check if mem read happens while mem doesn't allow read (WO)
    if ((mem_access == "WO") && (item.a_opcode == tlul_pkg::Get)) begin
      invalid_access = 1;
      mem_wo_err = 1;
    end

    // check if mem write happens while mem is RO
    if ((mem_access == "RO") && (item.a_opcode != tlul_pkg::Get)) begin
      invalid_access = 1;
      mem_ro_err = 1;
    end

    if (invalid_access) begin
      `uvm_info(msg_id, $sformatf("mem_byte_access_err = %0d, mem_wo_err = %0d, mem_ro_err = %0d",
                                  mem_byte_access_err, mem_wo_err, mem_ro_err), UVM_HIGH)
      return 0;
    end
  end
  return 1;
endfunction : is_tl_mem_access_ok

// Return true if item is a write narrower than a word to a block whose TL-UL interface does not
// support byte enables. is_tl_mem_access_ok makes the same check for each memory.
function automatic bit is_tl_access_unsupported_byte_wr(tl_seq_item item, dv_base_reg_block block);
  // TODO(lowRISC/opentitan#32779): Infer byte enable support from the adapter of the map that
  // the access came through. Only the block is known here, so
  // dv_base_reg_block::supports_byte_enable stands in for it.
  return (!block.get_supports_byte_enable() &&
          item.a_opcode inside {tlul_pkg::PutFullData, tlul_pkg::PutPartialData} &&
          (item.a_size != 2 || item.a_mask != '1));
endfunction : is_tl_access_unsupported_byte_wr

// Return true unless this is a write operation on a register block (potentially a sub-block of the
// block argument) where sub-word writes are not allowed but a_mask only hits part of a register.
function automatic bit is_tl_csr_write_size_gte_csr_width(tl_seq_item       item,
                                                          dv_base_reg_block block);
  uvm_reg_addr_t    addr;
  uvm_reg           base_reg;
  dv_base_reg       csr;
  dv_base_reg_block sub_blk;
  int unsigned      num_byte_lanes, req_byte_lanes, missing_lanes;

  if (!item.is_write()) begin
    return 1;
  end

  // If the address is not mapped, this cannot hit part of a register (it won't hit anything).
  // Similarly, this won't be part of a register if it is actually a memory address.
  if (!is_tl_access_mapped_addr(item.a_addr, block) || is_tl_mem_addr(item.a_addr, block)) begin
    return 1;
  end

  // The RAL may be composed of sub-blocks each with its own settings. Find the sub-block to which
  // this address belongs. If that sub-block supports subword writes, return 1 (even if this is a
  // sub-word write, that's ok).
  addr = block.get_normalized_addr(item.a_addr);

  base_reg = block.default_map.get_root_map().get_reg_by_offset(addr);

  if (base_reg == null) begin
    // We can't find a register at addr. In particular, this means we aren't doing a sub-word write
    // to a register at that address.
    return 1;
  end

  if (!$cast(csr, base_reg)) begin
    `uvm_error(msg_id,
               $sformatf("Cannot cast register (%0s) to a dv_base_reg.", base_reg.get_name()))
    return 1;
  end

  if (!$cast(sub_blk, csr.get_parent())) begin
    `uvm_error(msg_id,
               $sformatf("Cannot cast the block (%0s) with register %0s to a dv_base_reg_block.",
                         csr.get_parent().get_name(), csr.get_name()))
    return 1;
  end

  if (sub_blk.get_supports_sub_word_csr_writes()) begin
    return 1;
  end

  // We are writing to a register block that doesn't support subword writes. Check that a_mask hits
  // all the byte lanes of the register. Do this by making a bitmask which is true for all required
  // byte lanes. Clear the bits in a_mask. If the result is nonzero, there is a byte lane that
  // wasn't written to.
  num_byte_lanes = 1 + csr.get_msb_pos() / 8;
  req_byte_lanes = (1 << num_byte_lanes) - 1;
  missing_lanes = req_byte_lanes & ~item.a_mask;
  return ~|missing_lanes;
endfunction : is_tl_csr_write_size_gte_csr_width

// Return true if the device should reject the A channel access of item: answer it with d_error, or
// ignore it if the address is unmapped and block allows unmapped accesses. A model of block must
// not apply such an access to its registers or memories. The rules are those common to every
// comportable block: an unmapped address, bad command or data integrity, a CSR write narrower than
// the register, a TL-UL protocol error, a fetch from a register, a memory access the memory does
// not allow, a write with the instruction type set or an invalid instruction type.
function automatic bit is_tl_access_err(tl_seq_item item, dv_base_reg_block block);
  cip_tl_seq_item cip_item;
  tl_intg_err_e   tl_intg_err_type;
  logic           cmd_intg_err, data_intg_err;
  bit             write_w_instr_type_err, instr_type_err;
  bit             mem_byte_access_err, mem_wo_err, mem_ro_err;

  `downcast(cip_item, item, , , msg_id)
  cip_item.get_a_chan_err_info(tl_intg_err_type, cmd_intg_err, data_intg_err,
                               write_w_instr_type_err, instr_type_err);

  return !is_tl_access_mapped_addr(item.a_addr, block) ||
         !is_tl_mem_access_ok(item, block, mem_byte_access_err, mem_wo_err, mem_ro_err) ||
         !item.is_a_chan_intg_ok(.throw_error(0)) ||
         !is_tl_csr_write_size_gte_csr_width(item, block) ||
         item.get_exp_d_error() ||
         write_w_instr_type_err || instr_type_err ||
         is_tl_bad_csr_fetch(item, block);
endfunction : is_tl_access_err
