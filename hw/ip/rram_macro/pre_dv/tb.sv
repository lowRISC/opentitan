// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
//
module tb;
  import rram_ctrl_pkg::*;
  import prim_mubi_pkg::MuBi4False;
  import prim_mubi_pkg::MuBi4True;

  logic clk, rst_n;
  logic init_done;
  wire rram_analog;

  tlul_pkg::tl_h2d_t prim_tl_h2d;
  tlul_pkg::tl_d2h_t prim_tl_d2h;

  rram_macro_req_t rram_macro_req;
  rram_macro_rsp_t rram_macro_rsp;

  logic [DataWidth-1:0] rdata, data;
  logic [2:0] ecc_err;
  logic [AddrW-1:0] addr;
  logic info;
  logic ecc_en;
  int num_words;
  int errors = 0;

  // Test ports not exercised by the shared data-path tests below: JTAG, scan, BIST and lifecycle
  // gating.
  // The JTAG inputs (cio_tck/tdi/tms) are driven by the vendor tests include.
  // They are packed into the dut's jtag struct below, with trst_n tied to the tb reset.
  logic cio_tck, cio_tdi, cio_tms, cio_tdo, cio_tdo_en;
  jtag_pkg::jtag_req_t jtag_req;
  jtag_pkg::jtag_rsp_t jtag_rsp;
  assign jtag_req   = '{tck: cio_tck, tms: cio_tms, trst_n: rst_n, tdi: cio_tdi};
  assign cio_tdo    = jtag_rsp.tdo;
  assign cio_tdo_en = jtag_rsp.tdo_oe;
  lc_ctrl_pkg::lc_tx_t lc_nvm_debug_en;
  prim_mubi_pkg::mubi4_t scanmode;
  logic scan_en, scan_rst_n;
  logic rram_analog_pd_en;
  logic rram_power_down_h, rram_disable;

  // rram_analog defaults to a weak pull-down, idle unless a vendor-specific test drives it
  // from run_vendor_tests().
  logic rram_analog_drv, rram_analog_drv_en;
  assign (pull1, pull0) rram_analog = 1'b0;
  assign rram_analog = rram_analog_drv_en ? rram_analog_drv : 1'bz;

  initial begin
    clk = '0;
    rst_n = '0;
    // Power up and enable the RRAM while the reset is still asserted.
    rram_power_down_h = 1'b1;
    rram_disable      = 1'b1;
    #50ns;
    rram_power_down_h = 1'b0;
    rram_disable      = 1'b0;
    #50ns;
    rst_n = 1'b1;

    forever begin
      clk = ~clk;
      #10ns;
    end
  end

  task static wait_ack();
    #1ns;
    while (rram_macro_rsp.ack == 1'b0) begin
      @(posedge clk);
      #1ns;
    end
    if (rram_macro_rsp.done == 0) begin
      @(posedge clk);
      #1ns;
    end
  endtask

  task static wait_done();
    #1ns;
    while (rram_macro_rsp.done == 1'b0) begin
      @(posedge clk);
      #1ns;
    end
  endtask

  // Returns rram_macro_rsp.err, sampled together with done.
  task automatic rram_store_buf(input logic [AddrW-1:0] addr, input logic [DataWidth-1:0] data,
                                output logic err, input logic ecc_en = 1'b0);
    @(posedge clk);
    #1ns;
    rram_macro_req.wr_req = 1'b1;
    rram_macro_req.wr_last = 1'b0;
    rram_macro_req.addr = addr;
    rram_macro_req.ecc_en = ecc_en;
    rram_macro_req.wr_data = data;
    #1ns;
    wait_ack();
    if (rram_macro_rsp.done == 1'b0) begin
      rram_macro_req.wr_req = 1'b0;
      wait_done();
      err = rram_macro_rsp.err;
    end else begin
      err = rram_macro_rsp.err;
      @(posedge clk);
      #1ns;
      rram_macro_req.wr_req = 1'b0;
    end
  endtask

  // Returns rram_macro_rsp.err, sampled together with done.
  task automatic rram_write(input logic [AddrW-1:0] addr, input logic info, output logic err,
                            input logic ecc_en = 1'b0);
    @(posedge clk);
    #1ns;
    rram_macro_req.wr_req = 1'b1;
    rram_macro_req.wr_last = 1'b1;
    rram_macro_req.addr = addr;
    rram_macro_req.ecc_en = ecc_en;
    rram_macro_req.part = info ? RramPartInfo : RramPartData;
    wait_ack();
    rram_macro_req.wr_req = 1'b0;
    rram_macro_req.wr_last = 1'b0;
    wait_done();
    err = rram_macro_rsp.err;
  endtask

  // Also returns the ECC error flags and rram_macro_rsp.err, sampled together with the read data.
  task automatic rram_read(input logic [AddrW-1:0] addr, input logic info,
                           output logic [DataWidth-1:0] rdata, output logic [2:0] ecc_err,
                           output logic err, input logic ecc_en = 1'b0);
    @(posedge clk);
    #1ns;
    rram_macro_req.rd_req = 1'b1;
    rram_macro_req.addr = addr;
    rram_macro_req.ecc_en = ecc_en;
    rram_macro_req.part = info ? RramPartInfo : RramPartData;
    wait_ack();
    rram_macro_req.rd_req = 1'b0;
    wait_done();
    rdata = rram_macro_rsp.rd_data;
    ecc_err = rram_macro_rsp.ecc_err;
    err = rram_macro_rsp.err;
    @(posedge clk);
  endtask

  // Writes num_words words starting at addr and reads them back, all with the given ecc_en.
  // The words are written without errors, so no access may report an error.
  task automatic rram_access_test(input logic [AddrW-1:0] addr, input logic info,
                                  input integer num_words, input logic ecc_en);
    logic err;
    for (int unsigned k = 0; k < num_words; k++) begin
      rram_store_buf(addr + k, addr + k, err, ecc_en);
      if (err !== 1'b0) begin
        $error("RRAM-ERROR: err=%b for store buffer write %0d, exp=0", err, k);
        errors++;
      end
    end
    rram_write(addr, info, err, ecc_en);
    if (err !== 1'b0) begin
      $error("RRAM-ERROR: err=%b for write, exp=0", err);
      errors++;
    end
    for (int unsigned k = 0; k < num_words; k++) begin
      data = addr + k;
      rram_read(addr + k, info, rdata, ecc_err, err, ecc_en);
      if (data !== rdata) begin
        $error("RRAM-ERROR: rdata[%0d]=%x, exp=%x", k, rdata, data);
        errors++;
      end
      if (ecc_err !== 3'b000) begin
        $error("RRAM-ERROR: ecc_err[%0d]=%b with ecc_en=%b, exp=000", k, ecc_err, ecc_en);
        errors++;
      end
      if (err !== 1'b0) begin
        $error("RRAM-ERROR: err[%0d]=%b for read, exp=0", k, err);
        errors++;
      end
    end
  endtask

  // Runs the data-path smoke test (random read/load/write) for `iter` iterations.
  task automatic test_func(input int iter);
    int errors_before;
    $display("Starting test test_func(%0d)", iter);
    errors_before = errors;
    for (int i = 0; i < iter; i++) begin
      @(posedge clk);
      info = $urandom();
      ecc_en = $urandom();
      addr = $urandom();
      addr[4:0] = '0;
      num_words = $urandom_range(1, MaxWrWords);
      rram_access_test(addr, info, num_words, ecc_en);
    end
    $display("test_func(%0d): %s", iter, (errors == errors_before) ? "PASS" : "FAIL");
  endtask

  // Allows a specific vendor implementation to include its own additional tests, run via
  // run_vendor_tests() in the main initial block below.
  `include "rram_macro_vendor_tests.svh"

  initial begin
    rram_analog_drv         = 1'b0;
    rram_analog_drv_en      = 1'b0;
    lc_nvm_debug_en         = lc_ctrl_pkg::Off;
    scanmode                = MuBi4False;
    scan_en                 = 1'b0;
    scan_rst_n              = 1'b0;

    prim_tl_h2d.a_valid   = 1'b0;
    prim_tl_h2d.a_opcode  = tlul_pkg::PutFullData;
    prim_tl_h2d.a_param   = '0;
    prim_tl_h2d.a_size    = 2'h2;
    prim_tl_h2d.a_source  = '0;
    prim_tl_h2d.a_address = '0;
    prim_tl_h2d.a_mask    = '0;
    prim_tl_h2d.a_data    = '0;
    prim_tl_h2d.a_user    = tlul_pkg::TL_A_USER_DEFAULT;
    prim_tl_h2d.d_ready   = 1'b1;

    rram_macro_req.rd_req = '0;
    rram_macro_req.wr_req = '0;
    rram_macro_req.wr_last = '0;
    rram_macro_req.addr = '0;
    rram_macro_req.wr_data = '0;
    rram_macro_req.part = RramPartData;
    rram_macro_req.ecc_en = '0;

    // wait for reset release
    @(rst_n);

    // wait for auto-initialization to complete
    @(init_done == 1'b1);
    #10ns;

    // run functional tests
    test_func(100);

    // run vendor specific tests
    run_vendor_tests();

    #10us;

    if (errors == 0) begin
      $display("TEST PASSED CHECKS");
    end
    $finish();
  end

  rram_macro #(
    .TotalDataPages(rram_ctrl_pkg::TotalDataPages),
    .DataWidth(rram_ctrl_pkg::DataWidth),
    .WordsPerPage(rram_ctrl_pkg::WordsPerPage),
    .TotalInfoPages(rram_ctrl_pkg::TotalInfoPages),
    .MaxWrWords(rram_ctrl_pkg::MaxWrWords)
  ) dut (
    .clk_i              (clk),
    .rst_ni             (rst_n),
    .rram_macro_i       (rram_macro_req),
    .rram_macro_o       (rram_macro_rsp),
    .jtag_i             (jtag_req),
    .jtag_o             (jtag_rsp),
    .lc_nvm_debug_en_i  (lc_nvm_debug_en),
    .scanmode_i         (scanmode),
    .scan_en_i          (scan_en),
    .scan_rst_ni        (scan_rst_n),
    .rram_analog_io     (rram_analog),
    .rram_analog_pd_en_o(rram_analog_pd_en),
    .rram_power_down_h_i(rram_power_down_h),
    .rram_disable_i     (rram_disable),
    .prim_tl_i          (prim_tl_h2d),
    .prim_tl_o          (prim_tl_d2h)
  );

  assign init_done = rram_macro_rsp.init_done;

  // The RRAM_ANALOG pull-down is enabled unless the synchronized lc_nvm_debug_en is On.
  // The synchronizer has two stages, so the output is checked once the input is stable.
  RramAnalogPdEn_A: assert property (@(posedge clk) disable iff (!rst_n)
      $stable(lc_nvm_debug_en)[*3] |->
      rram_analog_pd_en == (lc_nvm_debug_en != lc_ctrl_pkg::On));

endmodule
