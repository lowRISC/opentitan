// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// Exercise the DOE interrupt and its enables while requests and responses run as in mbx_smoke.
//
// Between the accesses of a transaction, the SoC changes DOE_INTR_EN and DOE_ASYNC_MSG_EN and
// clears DOE_INTR_STATUS, and the RoT raises and withdraws asynchronous messages, all at random.
// The scoreboard checks doe_intr_o, doe_intr_en_o and the registers that show them.

class mbx_doe_intr_vseq extends mbx_base_vseq;

  `uvm_object_utils(mbx_doe_intr_vseq)

  constraint num_iters_c { num_iters inside {[2:4]}; }
  constraint num_txns_c { num_txns inside {[3:8]}; }

  // How many times do_doe_intr_stimulus took each of its branches, checked at the end of body
  local int unsigned m_num_doe_en_updates;
  local int unsigned m_num_async_msg_writes;
  local int unsigned m_num_intr_status_clears;

  // Standard SV/UVM methods
  extern function new(string name = "");

  // Run the base sequence, then check that each kind of DOE stimulus happened
  extern virtual task body();

  // Class specific methods

  // Call do_doe_intr_stimulus now and then between the accesses of a transaction
  extern virtual task stressors(ref bit aborted, ref bit errored, ref bit panicked);

  // Make one random change that affects the DOE interrupt, then read both status registers
  extern local task do_doe_intr_stimulus();
endclass : mbx_doe_intr_vseq


function mbx_doe_intr_vseq::new(string name = "");
  super.new(name);
endfunction : new

task mbx_doe_intr_vseq::body();
  super.body();
  if (m_num_doe_en_updates == 0 || m_num_async_msg_writes == 0 ||
      m_num_intr_status_clears == 0) begin
    `uvm_error(`gfn,
               $sformatf({"A kind of DOE stimulus never happened: %0d enable updates, %0d ",
                          "asynchronous message writes and %0d status clears"},
                         m_num_doe_en_updates, m_num_async_msg_writes, m_num_intr_status_clears))
  end
endtask : body

task mbx_doe_intr_vseq::stressors(ref bit aborted, ref bit errored, ref bit panicked);
  super.stressors(aborted, errored, panicked);
  if (!($urandom() % 32)) begin
    do_doe_intr_stimulus();
  end
endtask : stressors

task mbx_doe_intr_vseq::do_doe_intr_stimulus();
  uvm_reg_data_t data = '0;

  randcase
    2: begin
      // The base sequence writes SOC_CONTROL with csr_update, so it keeps the enables set here
      m_mbx_soc_ral.soc_control.doe_intr_en.set($urandom_range(0, 1));
      m_mbx_soc_ral.soc_control.doe_async_msg_en.set($urandom_range(0, 1));
      m_mbx_soc_ral.soc_control.go.set(1'b0);
      m_mbx_soc_ral.soc_control.abort.set(1'b0);
      csr_update(m_mbx_soc_ral.soc_control);
      m_num_doe_en_updates++;
    end
    // csr_update would skip these writes when the mirror already holds the value, which drops a
    // repeated asynchronous message and a clear of a status that hardware set since the last read
    2: begin
      data = get_csr_val_with_updated_field(ral.control.sys_async_msg, data, $urandom_range(0, 1));
      csr_wr(ral.control, data);
      m_num_async_msg_writes++;
    end
    1: begin
      data = get_csr_val_with_updated_field(m_mbx_soc_ral.soc_status.doe_intr_status, data, 1'b1);
      csr_wr(m_mbx_soc_ral.soc_status, data);
      m_num_intr_status_clears++;
    end
  endcase
  // The scoreboard checks the DOE fields. soc_status_rd would also compare busy across its two
  // reads, which an RDATA write still in flight can change in between.
  csr_rd(m_mbx_soc_ral.soc_status, data);
  csr_rd(ral.status, data);
endtask : do_doe_intr_stimulus
