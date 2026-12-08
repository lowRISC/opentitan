// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// The byte counters of the DMA controller advance by whole transactions, so with 2- and 4-byte
// transactions they wrap before they reach the largest few total sizes. This sequence checks that
// the controller rejects each of those sizes.

class dma_oversize_transfer_vseq extends dma_generic_vseq;
  `uvm_object_utils(dma_oversize_transfer_vseq)
  `uvm_object_new

  // Each pair of transfer width and total size that the byte counters cannot reach.
  localparam int unsigned NumOversizes = 4;
  localparam dma_transfer_width_e OversizeWidth[NumOversizes] = '{
    DmaXfer2BperTxn, DmaXfer4BperTxn, DmaXfer4BperTxn, DmaXfer4BperTxn
  };
  localparam bit [31:0] OversizeTotal[NumOversizes] = '{
    32'hFFFF_FFFF, 32'hFFFF_FFFD, 32'hFFFF_FFFE, 32'hFFFF_FFFF
  };
  int unsigned oversize_idx;

  // Each transfer is rejected before it moves any data, so it is quick. Every iteration tries each
  // pair once.
  constraint iters_c {num_iters inside {[2:4]};}
  constraint transactions_c {num_txns == NumOversizes;}

  // Apart from its total size, the configuration is valid, so that the size is the only error.
  virtual function bit pick_if_config_valid();
    return 1'b1;
  endfunction

  // Hardware handshake mode would check the configuration only once a trigger arrives. A buffer
  // that the DMA-enabled memory range restricts must wrap, because otherwise the range would have
  // to hold the whole oversized total, and an address error would join the size error.
  virtual function void randomize_item(ref dma_seq_item dma_config);
    `DV_CHECK_RANDOMIZE_WITH_FATAL(
      dma_config,
      total_data_size < 16;
      handshake == 1'b0;
      per_transfer_width == OversizeWidth[oversize_idx];
      (src_asid == OtInternalAddr && dst_asid != OtInternalAddr) -> src_chunk_wrap;
      (dst_asid == OtInternalAddr && src_asid != OtInternalAddr) -> dst_chunk_wrap;)
    `uvm_info(`gfn, $sformatf("DMA: Randomized a new transaction:%s",
                              dma_config.convert2string()), UVM_HIGH)
  endfunction

  virtual task starting_txn(int unsigned txn, int unsigned num_txns, ref dma_seq_item dma_config);
    // Program the oversized total only now, after the parent has allocated a source buffer for the
    // small size drawn above; the transfer reads none of it.
    dma_config.total_data_size = OversizeTotal[oversize_idx];
    oversize_idx = (oversize_idx + 1) % NumOversizes;
    set_total_size(dma_config.total_data_size);
    super.starting_txn(txn, num_txns, dma_config);
  endtask

  virtual task ending_txn(int unsigned txn, int unsigned num_txns, ref dma_seq_item dma_config,
                          status_t status);
    uvm_reg_data_t error_code;
    super.ending_txn(txn, num_txns, dma_config, status);
    `DV_CHECK(status[StatusError], "Transfer of too large a total size not rejected")
    csr_rd(ral.error_code, error_code);
    `DV_CHECK_EQ(error_code, 1 << ral.error_code.size_error.get_lsb_pos(),
                 "ERROR_CODE does not report the size error alone")
  endtask

  virtual task body();
    `uvm_info(`gfn, "DMA: Starting oversize transfer Sequence", UVM_LOW)
    super.body();
    `uvm_info(`gfn, "DMA: Completed oversize transfer Sequence", UVM_LOW)
  endtask : body
endclass
