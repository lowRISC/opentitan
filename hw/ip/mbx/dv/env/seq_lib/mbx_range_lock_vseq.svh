// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// Check that ADDRESS_RANGE_REGWEN locks the address range registers until the next reset.
//
// With the mailbox idle after a reset, the sequence writes the range a few times, then writes a
// value other than True to the lock. After that, no write to the range or the lock may change the
// range. Requests and responses then run as in mbx_smoke, and the sequence also tries to change the
// range between accesses whenever a transaction has locked it. The sequence only writes and reads
// the registers: the scoreboard checks each read against the RAL model, which applies the lock.

class mbx_range_lock_vseq extends mbx_base_vseq;

  `uvm_object_utils(mbx_range_lock_vseq)

  constraint num_iters_c { num_iters inside {[2:4]}; }
  constraint num_txns_c { num_txns inside {[2:6]}; }

  // The registers that ADDRESS_RANGE_REGWEN locks: the four base and limit registers and
  // ADDRESS_RANGE_VALID
  local uvm_reg m_range_csrs[5];

  // Standard SV/UVM methods
  extern function new(string name = "");
  extern virtual task body();

  // Class specific methods

  // Occasionally call try_change_locked_range between the accesses of a transaction
  extern virtual task stressors(ref bit aborted, ref bit errored, ref bit panicked);

  // Starting from a reset with the mailbox idle, write the range a few times with the lock left at
  // True, then lock it with any other value and keep writing new values to the range and the lock,
  // reading them back after each write
  extern local task check_lock_when_idle();

  // Called between accesses whether or not the current transaction has locked the range. If it has,
  // write to some range registers and to the lock, then read the range back.
  extern local task try_change_locked_range();

  // Write a random value to some of the range registers
  extern local task write_range();

  // Read all the range registers
  extern local task read_range();

  // Write the lock and read it back
  extern local task write_regwen(bit [3:0] wdata);

  // Return a random value to write to the lock: never True if allow_true is clear, and True about
  // half the time otherwise
  extern local function bit [3:0] random_mubi4(bit allow_true);
endclass : mbx_range_lock_vseq


function mbx_range_lock_vseq::new(string name = "");
  super.new(name);
endfunction : new

task mbx_range_lock_vseq::body();
  m_range_csrs = '{ral.inbound_base_address, ral.inbound_limit_address,
                   ral.outbound_base_address, ral.outbound_limit_address,
                   ral.address_range_valid};

  // The lock holds until the next reset, so each round ends with one. The next round then checks
  // that the range is unlocked again, and the last reset unlocks it for the traffic below.
  repeat ($urandom_range(1, 3)) begin
    check_lock_when_idle();
    apply_resets_concurrently();
    delay(10);
  end

  // Run requests and responses as in mbx_smoke. Each transaction chooses whether to lock the range,
  // and once it is locked, stressors tries to change it while the mailbox is using it.
  super.body();
endtask : body

task mbx_range_lock_vseq::stressors(ref bit aborted, ref bit errored, ref bit panicked);
  super.stressors(aborted, errored, panicked);
  if (!($urandom() % 64)) begin
    try_change_locked_range();
  end
endtask : stressors

task mbx_range_lock_vseq::check_lock_when_idle();
  `uvm_info(`gfn, "Checking the range lock with the mailbox idle", UVM_LOW)
  write_regwen(MuBi4True);
  read_range();

  // Writing True keeps the range unlocked
  repeat ($urandom_range(1, 3)) begin
    write_range();
    read_range();
    if ($urandom_range(0, 1)) begin
      write_regwen(MuBi4True);
    end
  end

  // Any value other than True locks, including the invalid encodings
  write_regwen(random_mubi4(.allow_true(1'b0)));

  repeat ($urandom_range(4, 8)) begin
    write_range();
    read_range();
    write_regwen(random_mubi4(.allow_true(1'b1)));
  end
endtask : check_lock_when_idle

task mbx_range_lock_vseq::try_change_locked_range();
  uvm_reg_data_t regwen;

  csr_rd(ral.address_range_regwen, regwen);
  // Changing an unlocked range would break the transaction in progress
  if (regwen == MuBi4True) begin
    return;
  end

  `uvm_info(`gfn, "Trying to change the locked range during a transaction", UVM_MEDIUM)
  write_range();
  write_regwen(random_mubi4(.allow_true(1'b1)));
  read_range();
endtask : try_change_locked_range

task mbx_range_lock_vseq::write_range();
  bit [$size(m_range_csrs)-1:0] mask;

  `DV_CHECK_STD_RANDOMIZE_WITH_FATAL(mask, mask != 0;)
  foreach (m_range_csrs[i]) begin
    if (mask[i]) begin
      csr_wr(m_range_csrs[i], $urandom());
    end
  end
endtask : write_range

task mbx_range_lock_vseq::read_range();
  foreach (m_range_csrs[i]) begin
    uvm_reg_data_t rd_val;

    csr_rd(m_range_csrs[i], rd_val);
  end
endtask : read_range

task mbx_range_lock_vseq::write_regwen(bit [3:0] wdata);
  uvm_reg_data_t rd_val;

  csr_wr(ral.address_range_regwen, wdata);
  csr_rd(ral.address_range_regwen, rd_val);
endtask : write_regwen

function bit [3:0] mbx_range_lock_vseq::random_mubi4(bit allow_true);
  bit [3:0] val;

  if (allow_true) begin
    `DV_CHECK_STD_RANDOMIZE_WITH_FATAL(val, val dist {MuBi4True :/ 1, [0:15] :/ 1};)
  end else begin
    `DV_CHECK_STD_RANDOMIZE_WITH_FATAL(val, val != MuBi4True;)
  end
  return val;
endfunction : random_mubi4
