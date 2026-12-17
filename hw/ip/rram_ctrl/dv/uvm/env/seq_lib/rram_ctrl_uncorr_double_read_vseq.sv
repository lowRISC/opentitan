// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// Two host reads of one uncorrectable RRAM word in quick succession, then reads of other words:
// both reads of the bad word return an error, and the read buffer keeps serving the other words.
class rram_ctrl_uncorr_double_read_vseq extends rram_ctrl_base_vseq;
  `uvm_object_utils(rram_ctrl_uncorr_double_read_vseq)
  `uvm_object_new

  localparam int unsigned NumCleanRows = 8;

  // RRAM rows (128-bit words) of the data partition used by the test.
  rand bit [9:0] bad_row;
  rand bit [9:0] clean_rows[NumCleanRows];
  constraint rows_c {
    unique {bad_row, clean_rows};
  }

  bit [127:0] clean_data[NumCleanRows];

  // The stored form of `data` in `row`: each 32-bit bus word XORed with its bus-word address
  // (theory of operation, "Address-XOR").
  protected function bit [127:0] infect(bit [127:0] data, bit [9:0] row);
    infect = data;
    for (int unsigned k = 0; k < 4; k++) infect[32 * k +: 32] ^= 32'(row) * 4 + k;
  endfunction

  // A 32-bit host read; returns the response's error flag and data.
  protected task host_read(bit [31:0] byte_addr, output bit err, output bit [31:0] data);
    cip_tl_host_single_seq seq = cip_tl_host_single_seq::type_id::create("seq");
    uvm_reg_addr_t base = cfg.ral_models[cfg.host_ral_name].get_default_map().get_base_addr();
    if (!seq.randomize() with {
          write == 0;
          size == 2;
          mask == 4'hf;
          addr == base + byte_addr;
          instr_type == prim_mubi_pkg::MuBi4False;
        }) begin
      `uvm_fatal(`gfn, "Failed to randomize the host read")
    end
    seq.control_addr_alignment = 1;
    seq.control_rand_size      = 1;
    seq.start(p_sequencer.tl_sequencer_hs[cfg.host_ral_name]);
    err  = seq.rsp.d_error;
    data = seq.rsp.d_data;
  endtask

  task body();
    uvm_reg_data_t fault_status;
    string         bad_path;
    // Two bits in the low 64-bit half of the row: an uncorrectable error.
    bit [rram_ctrl_bkdr_util_pkg::EmulFullRowWidth-1:0] uncorr_mask = '0;
    uncorr_mask[3]  = 1'b1;
    uncorr_mask[40] = 1'b1;

    // The scoreboard does not predict host read errors yet; this sequence checks them itself.
    cfg.en_scb_tl_err_chk = 1'b0;
    // FAULT_STATUS.phy_relbl_err keeps fatal_err firing, so the sequence ends with a reset.
    expect_fatal_alerts = 1'b1;

    // Host reads through the default region, with ECC on and scrambling off.
    ral.default_region.rd_en.set(prim_mubi_pkg::MuBi4True);
    ral.default_region.ecc_en.set(prim_mubi_pkg::MuBi4True);
    ral.default_region.scramble_en.set(prim_mubi_pkg::MuBi4False);
    csr_update(ral.default_region);

    // Preload the words and make the bad one uncorrectable.
    foreach (clean_rows[i]) begin
      bit [127:0] d;
      `DV_CHECK_STD_RANDOMIZE_FATAL(d)
      clean_data[i] = d;
      cfg.m_data_bkdr_util.write(32'(clean_rows[i]) << 4, infect(clean_data[i], clean_rows[i]));
    end
    cfg.m_data_bkdr_util.write(32'(bad_row) << 4,
                               {$urandom(), $urandom(), $urandom(), $urandom()});
    bad_path = $sformatf("%0s[%0d]", cfg.m_data_bkdr_util.get_full_path(0), bad_row);
    rram_ctrl_bkdr_util_pkg::rram_row_flip_bits(bad_path, uncorr_mask);

    repeat (2) begin
      bit        err[2];
      bit [31:0] data[2];
      // The second read arrives while the first one is still in flight.
      fork
        host_read(32'(bad_row) << 4, err[0], data[0]);
        host_read(32'(bad_row) << 4, err[1], data[1]);
      join
      `DV_CHECK_EQ(err[0], 1'b1, "first read of the uncorrectable word: TL-UL error")
      `DV_CHECK_EQ(err[1], 1'b1, "second read of the uncorrectable word: TL-UL error")
      // The read buffer must keep working: each of these misses allocates an entry.
      foreach (clean_rows[i]) begin
        host_read(32'(clean_rows[i]) << 4, err[0], data[0]);
        `DV_CHECK_EQ(err[0], 1'b0, $sformatf("read of clean row %0d: no error", clean_rows[i]))
        `DV_CHECK_EQ(data[0], clean_data[i][31:0], $sformatf("read of clean row %0d: data",
                                                              clean_rows[i]))
      end
    end

    csr_rd(.ptr(ral.fault_status), .value(fault_status));
    `DV_CHECK_EQ(get_field_val(ral.fault_status.phy_relbl_err, fault_status), 1,
                 "FAULT_STATUS.phy_relbl_err after the uncorrectable reads")
    `DV_CHECK_EQ(get_field_val(ral.fault_status.phy_rd_ctrl_err, fault_status), 0,
                 "FAULT_STATUS.phy_rd_ctrl_err")
    `DV_CHECK_EQ(get_field_val(ral.fault_status.phy_rd_intg_err, fault_status), 0,
                 "FAULT_STATUS.phy_rd_intg_err")
  endtask

endclass : rram_ctrl_uncorr_double_read_vseq
