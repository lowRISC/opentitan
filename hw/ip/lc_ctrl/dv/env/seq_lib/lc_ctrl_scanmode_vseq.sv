// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// Switch scanmode_i between True, False and invalid values in a random order.
//
// If scanmode_i is True, TCK comes from clk_i and TRST_N comes from scan_rst_ni. Check this by
// reading the TAP's IDCODE. This drives TMS and TDI directly, because the normal JTAG driver uses
// its own TCK. With any other value, check that the normal JTAG driver works.
class lc_ctrl_scanmode_vseq extends lc_ctrl_base_vseq;
  `uvm_object_utils(lc_ctrl_scanmode_vseq)

  // The first IDCODE read can pass without a working scan_rst_ni, so do at least two rounds.
  constraint num_trans_c {num_trans inside {[2 : 20]};}

  function new(string name = "");
    super.new(name);
  endfunction

  // Send one bit. The TAP samples it on the next posedge of clk_i, when it also updates TDO.
  local task send_bit(bit tms, bit tdi, output logic tdo);
    virtual jtag_if vif = cfg.m_jtag_riscv_agent_cfg.m_jtag_agent_cfg.vif;
    vif._tms_internal = tms;
    vif._tdi_internal = tdi;
    cfg.clk_rst_vif.wait_n_clks(1);
    tdo = vif.tdo;
  endtask

  // Reset the TAP with scan_rst_ni, which leaves it in Test-Logic-Reset.
  local task reset_tap();
    cfg.lc_ctrl_vif.scan_rst_ni = 1'b0;
    // The length is arbitrary, because the reset is asynchronous.
    cfg.clk_rst_vif.wait_n_clks($urandom_range(2, 10));
    cfg.lc_ctrl_vif.scan_rst_ni = 1'b1;
  endtask

  // Shift data through the data register that is selected after a reset, which is IDCODE. IDCODE
  // comes out first, followed by the bits that were shifted in.
  //
  // The TAP must be in Test-Logic-Reset when this task starts, so that IDCODE is selected.
  // The task leaves it in Run-Test/Idle.
  local task check_idcode();
    bit [31:0]   data = $urandom();
    logic [63:0] dout;
    logic        unused_tdo;

    send_bit(.tms(0), .tdi(0), .tdo(unused_tdo));  // Run-Test/Idle
    send_bit(.tms(1), .tdi(0), .tdo(unused_tdo));  // Select-DR-Scan
    send_bit(.tms(0), .tdi(0), .tdo(unused_tdo));  // Capture-DR
    send_bit(.tms(0), .tdi(0), .tdo(unused_tdo));  // Shift-DR

    // Send data while IDCODE comes out, then send zeros while data comes out. The last bit moves
    // the TAP to Exit1-DR.
    for (int i = 0; i < 64; i++) begin
      if (i < 32) begin
        send_bit(.tms(0), .tdi(data[i]), .tdo(dout[i]));
      end else begin
        send_bit(.tms(i == 63), .tdi(0), .tdo(dout[i]));
      end
    end
    send_bit(.tms(1), .tdi(0), .tdo(unused_tdo));  // Update-DR
    send_bit(.tms(0), .tdi(0), .tdo(unused_tdo));  // Run-Test/Idle

    if (dout[31:0] !== cfg.parameters_cfg.id_code_value) begin
      `uvm_error("bad_idcode", $sformatf("IDCODE is 0x%0h in scan mode, expected 0x%0h",
                                         dout[31:0], cfg.parameters_cfg.id_code_value))
    end
    if (dout[63:32] !== data) begin
      `uvm_error("bad_shift_data",
                 $sformatf("TDO returned 0x%0h after IDCODE, expected the TDI data 0x%0h",
                           dout[63:32], data))
    end
  endtask

  // Read DEVICE_ID_0 with the normal JTAG driver, which only works outside scan mode.
  local task check_jtag_read();
    uvm_reg_data_t rdata;

    // This must have no effect outside scan mode.
    cfg.lc_ctrl_vif.scan_rst_ni = 1'b0;

    // The driver doesn't know which state scan mode left the TAP in, so reset them both.
    cfg.m_jtag_riscv_agent_cfg.m_jtag_agent_cfg.vif.do_trst_n();

    csr_rd(.ptr(ral.device_id[0]), .value(rdata), .map(cfg.jtag_riscv_map));
    if (rdata !== cfg.otp_device_id[31:0]) begin
      `uvm_error("bad_jtag_read",
                 $sformatf("DEVICE_ID_0 is 0x%0h, expected 0x%0h, with scanmode_i 0x%0h",
                           rdata, cfg.otp_device_id[31:0], cfg.lc_ctrl_vif.scanmode_i))
    end
  endtask

  virtual task body();
    prim_mubi_pkg::mubi4_t values[3];

    repeat (num_trans) begin
      values[0] = prim_mubi_pkg::MuBi4True;
      values[1] = prim_mubi_pkg::MuBi4False;
      values[2] = get_rand_mubi4_val(.t_weight(0), .f_weight(0), .other_weight(1));
      values.shuffle();

      foreach (values[i]) begin
        cfg.clk_rst_vif.wait_n_clks(1);
        cfg.lc_ctrl_vif.scanmode_i = values[i];
        if (values[i] == prim_mubi_pkg::MuBi4True) begin
          reset_tap();
          check_idcode();
        end else begin
          check_jtag_read();
        end
      end
    end
  endtask
endclass : lc_ctrl_scanmode_vseq
