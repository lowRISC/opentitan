// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// Corrupt the integrity of every response on the SRAM host port and check that the mailbox raises
// its fatal alert. The SRAM access is either an inbound write, caused by a SoC write to WDATA, or
// an outbound read, caused by the RoT publishing a response.

class mbx_sram_intg_err_vseq extends mbx_base_vseq;

  `uvm_object_utils(mbx_sram_intg_err_vseq)

  // Standard SV/UVM methods
  extern function new(string name = "");
  extern virtual task body();

  // Class specific methods
  // Make the mailbox access its SRAM once, by an inbound write or an outbound read
  extern local task trigger_sram_access();
endclass : mbx_sram_intg_err_vseq


function mbx_sram_intg_err_vseq::new(string name = "");
  super.new(name);
endfunction : new

task mbx_sram_intg_err_vseq::body();
  tl_intg_err_e err_type;

  // A corrupted response can carry a flipped opcode or size, which the SRAM port's protocol
  // assertions would flag
  set_tl_assert_en(.enable(0), .path("*sram_tlul_assert*"));

  // start_mem_seq() starts the SRAM device sequence in the background without randomizing it, so
  // configure it after the start. Its constraints forbid the default TlIntgErrNone once the
  // percentage is non-zero, so set the error type first.
  start_mem_seq();
  `DV_CHECK_STD_RANDOMIZE_WITH_FATAL(err_type, err_type != TlIntgErrNone;)
  seq_h.tl_intg_err_type = err_type;
  seq_h.d_chan_intg_err_pct = 100;

  randomize_mbx_config();
  set_address_range(mbx_config.ibmbx_base_addr, mbx_config.ibmbx_limit_addr,
                    mbx_config.obmbx_base_addr, mbx_config.obmbx_limit_addr, 1'b1, MuBi4True);
  trigger_sram_access();

  // The first alert follows the SRAM round trip, and a fatal alert then keeps firing until reset
  wait_alert_trigger(cfg.tl_intg_alert_name, .max_wait_cycle(1000), .wait_complete(1));
  repeat (10) begin
    wait_alert_trigger(cfg.tl_intg_alert_name, .wait_complete(1));
  end

  seq_h.d_chan_intg_err_pct = 0;
  dut_init("HARD");
  set_tl_assert_en(.enable(1), .path("*sram_tlul_assert*"));
endtask : body

task mbx_sram_intg_err_vseq::trigger_sram_access();
  randcase
    1: begin
      bit [top_pkg::TL_DW-1:0] wr_data = $urandom;
      `uvm_info(`gfn, "Making an inbound write, whose SRAM response will be corrupted", UVM_LOW)
      tl_access(.addr(m_mbx_soc_ral.get_addr_from_offset(mbx_reg_pkg::MBX_WDATA_OFFSET)),
                .write(1'b1), .data(wr_data), .mask(4'hF), .blocking(1'b1),
                .tl_sequencer_h(p_sequencer.tl_sequencer_hs[cfg.mbx_soc_ral_name]));
    end
    1: begin
      mbx_dword_t q[$] = '{$urandom};
      `uvm_info(`gfn, "Making an outbound read, whose SRAM response will be corrupted", UVM_LOW)
      write_mem(mbx_config.obmbx_base_addr[top_pkg::TL_AW-1:2], q);
      csr_wr(ral.outbound_object_size, q.size());
    end
  endcase
endtask : trigger_sram_access
