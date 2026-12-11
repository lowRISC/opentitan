// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
//
// The memory behind a host port of the subsystem.
//
// tl_device_seq's update_mem() addresses mask lane i at a_addr + i, which is the right byte only
// when a_addr is word aligned; the subsystem forwards the core's sub-word accesses with their
// byte address (e.g. a halfword at ...2 in lanes 2 and 3), so the memory has to be addressed by
// byte lane from the word-aligned address, as TL-UL defines it.
//
// cip_tl_device_seq computes the response's integrity (d_user) in randomize_rsp(), before
// update_mem() puts the memory's data in, so a read would carry the integrity of the random data:
// the subsystem's WTRC compares data integrity and rightly rejects a capability store against it.
// It is computed again here, last, over the data each response carries.
//
// The main crossbar answers an access to its error range [err_lo, err_hi) and a write to the NVM
// [ro_lo, ro_hi) with d_error and does not apply such a write; writes are acknowledged with no
// data, as tlul_adapter_sram does. n_reads and n_writes count the requests (tests check that some
// modes leave the meta SRAM untouched).
//
// Fault injection (inject()): the next `count` requests in [lo, hi) in the given direction are
// answered with d_error (a write is then not applied), a corrupted rsp_intg, or a corrupted
// data_intg.
class cheriot_mem_sys_mem_device_seq extends cip_tl_device_seq;
  `uvm_object_utils(cheriot_mem_sys_mem_device_seq)
  `uvm_object_new

  bit [31:0]   err_lo, err_hi;  // empty when equal
  bit [31:0]   ro_lo, ro_hi;
  int unsigned n_reads, n_writes, n_inj_applied;
  // A fixed response delay in cycles, past tl_seq_item's 50-cycle bound (0: off).
  int unsigned rsp_hold;

  // The faults put on one response.
  typedef struct packed {
    bit keep_data;  // an error response still carries the memory's data
    bit data_intg;  // the data integrity corrupted
    bit rsp_intg;   // the response integrity corrupted
    bit err;        // answered with d_error (a write is then not applied)
  } faults_t;

  // One injection: the next `count` requests in [lo, hi) in direction `dir` get `faults`.
  typedef struct {
    faults_t     faults;
    bit [31:0]   lo, hi;
    inj_dir_e    dir;
    int unsigned count;
  } inj_t;
  protected inj_t inj_q[$];

  function void inject(inj_kind_e kind, bit [31:0] lo, bit [31:0] hi, inj_dir_e dir,
                       int unsigned count = 1);
    inject_combined(3'b001 << int'(kind), lo, hi, dir, count);
  endfunction

  // Several faults on the same response: `faults` is {data integrity, response integrity,
  // d_error}. With keep_error_data an error response still carries the memory's data (the
  // revocation-causes test); the checker never takes data from an error response.
  function void inject_combined(bit [2:0] faults, bit [31:0] lo, bit [31:0] hi,
                                inj_dir_e dir, int unsigned count = 1,
                                bit keep_error_data = 0);
    inj_t i;
    i.faults = faults_t'({keep_error_data, faults});
    i.lo    = lo;
    i.hi    = hi;
    i.dir   = dir;
    i.count = count;
    inj_q.push_back(i);
  endfunction

  function void clear_injections();
    inj_q.delete();
  endfunction

  // The faults for a request at `addr`, from the first injection it matches (none: all 0).
  protected function faults_t match_injection(bit [31:0] addr, bit write);
    foreach (inj_q[i]) begin
      if (inj_q[i].count > 0 && addr >= inj_q[i].lo && addr < inj_q[i].hi &&
          (inj_q[i].dir == InjAny || (inj_q[i].dir == InjReads && !write) ||
           (inj_q[i].dir == InjWrites && write))) begin
        inj_q[i].count--;
        n_inj_applied++;
        `uvm_info(`gfn, $sformatf("injected faults %03b on the %s of 0x%08x", inj_q[i].faults,
                                  write ? "write" : "read", addr), UVM_LOW)
        return inj_q[i].faults;
      end
    end
    return '0;
  endfunction

  // The response is a clone of the request, randomised with its A-channel fields fixed: a request
  // with a gapped mask (TL-UL allows one; the subsystem forwards the core's) must not fail
  // tl_seq_item's mask_contiguous_c there.
  virtual function void randomize_rsp(cip_tl_seq_item rsp);
    rsp.mask_contiguous_c.constraint_mode(0);
    super.randomize_rsp(rsp);
    if (rsp_hold) rsp.d_valid_delay = rsp_hold;
  endfunction

  virtual function void update_mem(cip_tl_seq_item rsp);
    bit [31:0] word_addr = {rsp.a_addr[31:2], 2'b00};
    bit        write = rsp.a_opcode inside {tlul_pkg::PutFullData, tlul_pkg::PutPartialData};
    faults_t   inj;
    if (mem == null) return;
    inj = match_injection(rsp.a_addr, write);
    if (write) n_writes++;
    else n_reads++;
    rsp.d_error = (rsp.a_addr >= err_lo && rsp.a_addr < err_hi) ||
                  (write && rsp.a_addr >= ro_lo && rsp.a_addr < ro_hi) || inj.err;
    if (write) begin
      if (!rsp.d_error) begin
        for (int i = 0; i < 4; i++) begin
          if (rsp.a_mask[i]) mem.write_byte(word_addr + i, rsp.a_data[8*i +: 8]);
        end
      end
      rsp.d_data = '0;
    end else if (rsp.d_error && !inj.keep_data) begin
      rsp.d_data = '0;
    end else begin
      for (int i = 0; i < 4; i++) rsp.d_data[8*i +: 8] = mem.read_byte(word_addr + i);
    end
    // Every response, write acknowledgements included: the subsystem's RMW filter checks the data
    // integrity of each response from the meta SRAM.
    rsp.d_user = rsp.compute_d_user();
    if (inj.rsp_intg || inj.data_intg) begin
      tlul_pkg::tl_d_user_t u = tlul_pkg::tl_d_user_t'(rsp.d_user);
      if (inj.rsp_intg)  u.rsp_intg[0]  = !u.rsp_intg[0];
      if (inj.data_intg) u.data_intg[0] = !u.data_intg[0];
      rsp.d_user = u;
    end
  endfunction

endclass
