// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// Check that no request starts before ADDRESS_RANGE_VALID is set, and what happens around the write
// that sets it.
//
// After each reset, the sequence clears and sets ADDRESS_RANGE_VALID several times, with a WDATA
// write or a SoC abort close to the write that sets it. Requests and responses then run as in
// mbx_smoke. The sequence only drives the registers: the scoreboard checks each register read and
// each SRAM write.

class mbx_range_valid_vseq extends mbx_base_vseq;

  `uvm_object_utils(mbx_range_valid_vseq)

  constraint num_iters_c { num_iters inside {[2:4]}; }
  constraint num_txns_c { num_txns inside {[1:3]}; }

  // Standard SV/UVM methods
  extern function new(string name = "");

  // Class specific methods

  // Set ADDRESS_RANGE_VALID several times before the first transaction of an iteration
  extern virtual task mbx_init();

  // Send a request while the address ranges are not valid
  extern local task send_early_request();

  // Set ADDRESS_RANGE_VALID and write to WDATA at the same time. The random delays of the two ports
  // put the WDATA write before, on or after the clock edge that sets ADDRESS_RANGE_VALID. Then
  // complete the request with more DWORDs.
  extern local task set_valid_with_wdata();

  // Set ADDRESS_RANGE_VALID while a SoC abort waits for its acknowledgement, or at the same time as
  // the abort
  extern local task set_valid_with_abort();

  // Write a random DWORD to WDATA
  extern local task write_wdata();

  // Present the request with GO
  extern local task write_go();

  // Reset the mailbox from the RoT side, which also acknowledges a SoC abort
  extern local task fw_reset();
endclass : mbx_range_valid_vseq


function mbx_range_valid_vseq::new(string name = "");
  super.new(name);
endfunction : new

task mbx_range_valid_vseq::mbx_init();
  uvm_reg_data_t status;

  super.mbx_init();

  repeat ($urandom_range(5, 15)) begin
    // The mailbox is idle, so the firmware may write the range and ADDRESS_RANGE_VALID
    set_address_range(mbx_config.ibmbx_base_addr, mbx_config.ibmbx_limit_addr,
                      mbx_config.obmbx_base_addr, mbx_config.obmbx_limit_addr,
                      .range_valid(1'b0), .regwen(MuBi4True));
    send_early_request();
    randcase
      3: set_valid_with_wdata();
      1: set_valid_with_abort();
    endcase
    fw_reset();
    soc_status_rd(status);
  end
endtask : mbx_init

task mbx_range_valid_vseq::send_early_request();
  uvm_reg_data_t rd_val;

  repeat ($urandom_range(0, 3)) begin
    write_wdata();
  end
  write_go();
  soc_status_rd(rd_val);
  csr_rd(ral.intr_state, rd_val);
endtask : send_early_request

task mbx_range_valid_vseq::set_valid_with_wdata();
  uvm_reg_data_t rd_val;

  `uvm_info(`gfn, "Setting ADDRESS_RANGE_VALID with a WDATA write", UVM_MEDIUM)
  fork
    csr_wr(ral.address_range_valid, 1'b1);
    write_wdata();
  join
  soc_status_rd(rd_val);

  repeat ($urandom_range(1, 4)) begin
    write_wdata();
  end
  write_go();
  csr_spinwait(.ptr(ral.intr_state.mbx_ready), .exp_data(1'b1));
  // INBOUND_WRITE_PTR shows whether the mailbox took the first WDATA write
  csr_rd(ral.inbound_write_ptr, rd_val);
endtask : set_valid_with_wdata

task mbx_range_valid_vseq::set_valid_with_abort();
  uvm_reg_data_t rd_val;

  `uvm_info(`gfn, "Setting ADDRESS_RANGE_VALID with a SoC abort", UVM_MEDIUM)
  if ($urandom_range(0, 1)) begin
    mbx_abort();
    csr_wr(ral.address_range_valid, 1'b1);
  end else begin
    fork
      mbx_abort();
      csr_wr(ral.address_range_valid, 1'b1);
    join
  end
  csr_rd(ral.address_range_valid, rd_val);
  soc_status_rd(rd_val);
endtask : set_valid_with_abort

task mbx_range_valid_vseq::write_wdata();
  bit [top_pkg::TL_DW-1:0] data = $urandom();

  tl_access(.addr(m_mbx_soc_ral.get_addr_from_offset(mbx_reg_pkg::MBX_WDATA_OFFSET)),
            .write(1'b1), .data(data), .mask(4'hF), .blocking(1'b1),
            .tl_sequencer_h(p_sequencer.tl_sequencer_hs[cfg.mbx_soc_ral_name]));
endtask : write_wdata

task mbx_range_valid_vseq::write_go();
  m_mbx_soc_ral.soc_control.abort.set(1'b0);
  m_mbx_soc_ral.soc_control.go.set(1'b1);
  csr_update(m_mbx_soc_ral.soc_control);
endtask : write_go

task mbx_range_valid_vseq::fw_reset();
  ral.control.abort.set(1'b1);
  ral.control.error.set(1'b0);
  csr_update(ral.control);
endtask : fw_reset
