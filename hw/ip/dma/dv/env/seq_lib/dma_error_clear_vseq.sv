// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// Clear STATUS.error around the cycle in which a transfer reports a bus error. A write that is
// accepted before or with the error must not clear it; a later write must.
class dma_error_clear_vseq extends dma_base_vseq;
  `uvm_object_utils(dma_error_clear_vseq)
  `uvm_object_new

  // Response delay (in clock cycles) of the failing read.
  localparam int unsigned RspDelay = 30;
  // Range of delays (in clock cycles) from the read request to calling csr_wr for STATUS. The write
  // then arrives some cycles after the error, with it, or some cycles before it.
  localparam int unsigned MinWrDelay = RspDelay - 12;
  localparam int unsigned MaxWrDelay = RspDelay + 6;

  // Valid single-chunk copy operations, reading from a TL-UL port.
  virtual function void randomize_item(ref dma_seq_item dma_config);
    dma_config.valid_dma_config = 1;
    dma_config.multi_chunk_c.constraint_mode(0);
    `DV_CHECK_RANDOMIZE_WITH_FATAL(
      dma_config,
      src_asid inside {OtInternalAddr, SocControlAddr};
      total_data_size <= 64;
      chunk_data_size == total_data_size;
      handshake == 1'b0;
      opcode == OpcCopy;
      range_regwen == MuBi4True;)
    `uvm_info(`gfn, $sformatf("DMA: Randomized a new transaction:%s",
                              dma_config.convert2string()), UVM_HIGH)
  endfunction

  virtual task body();
    int unsigned num_same_cycle = 0;
    uvm_reg_data_t clr_error = get_csr_val_with_updated_field(ral.status.error, '0, 1'b1);

    super.body();
    // The scoreboard cannot predict the interrupt if the clear and the error share a cycle.
    enable_interrupts(.enable(1'b0));
    // Keep the time from calling csr_wr to the write on the bus constant.
    cfg.m_tl_agent_cfg.a_valid_delay_min = 0;
    cfg.m_tl_agent_cfg.a_valid_delay_max = 0;
    cfg.m_tl_agent_cfg.d_ready_delay_min = 0;
    cfg.m_tl_agent_cfg.d_ready_delay_max = 0;
    set_response_delays(RspDelay, RspDelay);
    enable_bus_errors(100);

    // Start with the latest write, so that the last transfer ends with an error in STATUS. The
    // scoreboard needs to read one to see that the transfer has ended.
    for (int unsigned wr_delay = MaxWrDelay; wr_delay >= MinWrDelay; wr_delay--) begin
      virtual tl_if src_vif;
      virtual tl_if reg_vif = cfg.m_tl_agent_cfg.vif;
      realtime err_time = 0;
      realtime wr_time = 0;
      uvm_reg_data_t status, error_code;
      bit exp_error;

      randomize_item(dma_config);
      `DV_CHECK(dma_config.is_valid_config)
      src_vif = (dma_config.src_asid == OtInternalAddr) ? cfg.tl_agent_dma_host_cfg.vif
                                                        : cfg.tl_agent_dma_ctn_cfg.vif;
      run_common_config(dma_config);
      start_device(dma_config);
      start_chunk(dma_config, 1'b1);
      `DV_SPINWAIT(while (get_bytes_read(dma_config) == 0) delay(1);)

      `DV_SPINWAIT(
        fork
          begin
            do @(src_vif.mon_cb);
            while (!(src_vif.mon_cb.d2h.d_valid && src_vif.mon_cb.h2d.d_ready));
            err_time = $realtime;
          end
          begin
            do @(reg_vif.mon_cb);
            while (!(reg_vif.mon_cb.h2d.a_valid && reg_vif.mon_cb.d2h.a_ready));
            wr_time = $realtime;
          end
          begin
            delay(wr_delay);
            csr_wr(ral.status, clr_error);
          end
        join)
      delay(5);

      exp_error = (wr_time <= err_time);
      if (wr_time == err_time) num_same_cycle++;
      csr_rd(ral.status, status);
      csr_rd(ral.error_code, error_code);
      `uvm_info(`gfn, $sformatf("write - error = %0t, STATUS 0x%0x, ERROR_CODE 0x%0x",
                                wr_time - err_time, status, error_code), UVM_LOW)
      `DV_CHECK_EQ(get_field_val(ral.status.error, status), exp_error)
      if (exp_error) begin
        `DV_CHECK_EQ(get_field_val(ral.error_code.bus_error, error_code), 1'b1)
        csr_wr(ral.status, clr_error);
      end
      // Once the error is cleared, the DMA must be idle again and ERROR_CODE clear.
      csr_rd_check(.ptr(ral.status), .compare_value(0));
      csr_rd_check(.ptr(ral.error_code), .compare_value(0));

      stop_device();
    end
    `DV_CHECK_GT(num_same_cycle, 0, "No STATUS write in the same cycle as an error")
  endtask : body
endclass
