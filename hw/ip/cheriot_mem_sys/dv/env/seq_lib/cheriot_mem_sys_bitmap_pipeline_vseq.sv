// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

class cheriot_mem_sys_bitmap_pipeline_vseq extends cheriot_mem_sys_feature_vseq;
  `uvm_object_utils(cheriot_mem_sys_bitmap_pipeline_vseq)
  `uvm_object_new

  localparam int unsigned NumWords = 16;
  bit [31:0] expected[NumWords];

  protected task read_word(tl_sequencer sqr, int unsigned index);
    tl_seq_item rsp;
    tl_host_access(sqr, tlul_pkg::Get, MetaRevbmBase + 4 * index, 2, 0, 4'hf, 0, rsp, index);
    `DV_CHECK_EQ(rsp.d_error, 0)
    `DV_CHECK_EQ(rsp.d_source, top_pkg::TL_AIW'(index))
    `DV_CHECK_EQ(rsp.d_opcode, tlul_pkg::AccessAckData)
    `DV_CHECK_EQ(rsp.d_data, expected[index])
  endtask

  virtual task body();
    cheriot_on();
    foreach (expected[i]) begin
      expected[i] = $urandom();
      revbm_write(i, expected[i]);
    end
    for (int p = 0; p < 2; p++) begin
      tl_sequencer sqr = bitmap_port_e'(p) == CorePort ?
                         p_sequencer.corerevbm_sqr : p_sequencer.revbm_sqr;
      tl_agent_cfg agent = bitmap_port_e'(p) == CorePort ?
                           cfg.m_corerevbm_agent_cfg : cfg.m_revbm_agent_cfg;
      int saved_a_delay = agent.a_valid_delay_max;
      int saved_d_delay = agent.d_ready_delay_max;
      // Offer the next read as the previous response arrives. This keeps the public
      // host within its one-outstanding-transaction limit, including on stalled reads.
      agent.a_valid_delay_max = 0;
      agent.d_ready_delay_max = 0;
      for (int word = 0; word < NumWords; word += 2) begin
        fork
          read_word(sqr, word);
          begin
            wait (agent.vif.d2h.d_valid && agent.vif.d2h.d_source == top_pkg::TL_AIW'(word));
            read_word(sqr, word + 1);
          end
        join
      end
      agent.a_valid_delay_max = saved_a_delay;
      agent.d_ready_delay_max = saved_d_delay;
      // The address immediately beyond the bitmap is rejected by both access checkers.
      for (int instruction = 0; instruction < 2; instruction++) begin
        tl_seq_item rsp;
        tl_host_access(sqr, tlul_pkg::Get, MetaNvmTagBase, 2, 0, 4'hf, 0, rsp,
                       .instruction(bit'(instruction)));
        `DV_CHECK_EQ(rsp.d_error, 1)
        `DV_CHECK_EQ(rsp.d_opcode, tlul_pkg::AccessAckData)
        `DV_CHECK_EQ(rsp.d_data, instruction ? tlul_pkg::DataWhenInstrError : tlul_pkg::DataWhenError)
      end
    end
    wait_quiet();
  endtask
endclass
