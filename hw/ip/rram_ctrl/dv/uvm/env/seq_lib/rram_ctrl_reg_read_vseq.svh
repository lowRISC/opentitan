// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// A virtual sequence that generates occasional reads of random members of a set of registers.
//
// This will generate m_num_reads transactions (or an unbounded number), then stop if a register
// transaction fails. That happens if a reset has been asserted.
//
// If abort() is called, the sequence will stop generating new read transactions.

class rram_ctrl_reg_read_vseq extends uvm_sequence;
  `uvm_object_utils(rram_ctrl_reg_read_vseq)

  // The number of register reads to generate, or zero to generate an unbounded number
  //
  // Set this before starting the sequence.
  int unsigned m_num_reads = 0;

  // A queue of registers that should be read
  //
  // Set this before starting the sequence.
  uvm_reg      m_registers[$];

  // Maximum number of register transactions to have in flight concurrently.
  //
  // This defaults to 1, which is good for "occasional reads"
  int unsigned m_max_concurrency = 1;

  // Maximum delay between starts of register transactions. The sequence starting this one should
  // probably configure it based on the clock speed.
  int unsigned m_max_delay_ns = 1000;

  // Set by calling abort(). This causes body() to stop generating new reads.
  local bit    m_abort;

  extern function new(string name="");
  extern virtual function void do_print(uvm_printer printer);
  extern task pre_start();
  extern task post_start();
  extern task body();

  // Stop generating register read transactions. The sequence will finish as soon as all of the
  // transactions that were already running have finished.
  extern function void abort();

  // Pick a random register from m_registers
  extern local function uvm_reg pick_register();

  // Check that m_registers has at least one element.
  extern local function void require_registers();
endclass

function rram_ctrl_reg_read_vseq::new(string name="");
  super.new(name);
endfunction

function void rram_ctrl_reg_read_vseq::do_print(uvm_printer printer);
  super.do_print(printer);
  printer.print_field_int("m_num_reads", m_num_reads, 32);
  foreach (m_registers[i]) begin
    // Just print register names, rather than generating lots of text with the whole uvm_reg.
    printer.print_string($sformatf("m_registers[%0d]", i),
                         m_registers[i].get_full_name());
  end
  printer.print_field_int("m_max_concurrency", m_max_concurrency, 32);
  printer.print_field_int("m_max_delay_ns", m_max_delay_ns, 32);
  printer.print_field_int("m_abort", m_abort, 1);
endfunction

task rram_ctrl_reg_read_vseq::pre_start();
  require_registers();
  if (!m_max_concurrency) `uvm_fatal("max_concurrency", "Max concurrency is no operations at once")
  super.pre_start();
endtask

task rram_ctrl_reg_read_vseq::post_start();
  super.post_start();

  // Clear m_abort (to allow the sequence to be re-run)
  m_abort = 0;
endtask

task rram_ctrl_reg_read_vseq::body();
  fork : isolation_fork begin
    int unsigned num_started;
    int unsigned num_running;

    while ((m_num_reads == 0 || num_started < m_num_reads) && !m_abort) begin
      num_started++;
      num_running++;

      fork begin
        uvm_reg      register;
        uvm_status_e txn_status;

        register = pick_register();
        register.mirror(txn_status, .parent(this));
        num_running--;

        if (txn_status != UVM_IS_OK) begin
          `uvm_info("mirror_failed",
                    $sformatf("Failed to mirror %0s (possibly because of a reset).",
                              register.get_full_name()),
                    UVM_MEDIUM)
          m_abort = 1;
        end
      end join_none

      // Wait before starting the next request. This is a random delay, followed by waiting until
      // the total number of requests in flight is below m_max_concurrency.
      //
      // In either case, it stops early if m_abort is set.
      fork : isolation_fork begin
        fork
          wait(m_abort);
          begin
            #($urandom_range(0, m_max_delay_ns) * 1ns);
            wait(num_running < m_max_concurrency);
          end
        join_any
        disable fork;
      end join
    end

    // There might be up to m_max_concurrency transactions still in flight. Wait for them to finish.
    wait fork;
  end join
endtask

function void rram_ctrl_reg_read_vseq::abort();
  m_abort = 1;
endfunction

function uvm_reg rram_ctrl_reg_read_vseq::pick_register();
  require_registers();
  return m_registers[$urandom_range(0, m_registers.size() - 1)];
endfunction

function void rram_ctrl_reg_read_vseq::require_registers();
  if (m_registers.size() == 0) `uvm_fatal("no_registers", "No elements in m_registers.")
endfunction
