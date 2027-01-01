// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// Access Register commands before and after the switch to CHERIoT mode (cheriot build only).
// The sequence plays the hart on the debug memory and checks the command errors and data moved.
class rv_dm_cheriot_access_register_vseq extends rv_dm_base_vseq;
  `uvm_object_utils(rv_dm_cheriot_access_register_vseq)
  `uvm_object_new

  localparam bit [15:0] GprFirst = 16'h1000;
  localparam bit [15:0] ScrLast = 16'h001f;
  localparam bit [15:0] CsrLast = 16'h0fff;
  localparam bit [15:0] CsrMtvec = 16'h305, CsrMscratch = 16'h340, CsrMepc = 16'h341,
                        CsrMtval = 16'h343, CsrDscratch0 = 16'h7b2, CsrDscratch1 = 16'h7b3;
  localparam bit [15:0] ScrDscratch0 = 16'h19, ScrDscratch1 = 16'h1a, ScrMtcc = 16'h1c,
                        ScrMtdc = 16'h1d, ScrMscratchc = 16'h1e, ScrMepcc = 16'h1f;
  // cgettag a0, ca1 and ebreak, for a program buffer run.
  localparam bit [31:0] CgettagA0Ca1 = (32'h7f << 25) | (32'h4 << 20) | (32'd11 << 15) |
                                       (32'd10 << 7) | 32'h5b;
  localparam bit [31:0] Ebreak = 32'h0010_0073;

  // CSR numbers, besides the named ones, for the refused 64-bit accesses.
  rand bit [15:0] csr_sample[16];
  constraint csr_sample_c {
    foreach (csr_sample[i]) csr_sample[i] inside {[16'h020 : CsrLast]};
  }

  // cheriot_ena_i values besides MuBi4False that must keep RV32I mode.
  rand bit [3:0] non_true[2];
  constraint non_true_c {
    foreach (non_true[i]) non_true[i] != prim_mubi_pkg::MuBi4True;
  }

  int unsigned n_cmds;

  // Writes a command and plays the hart until it ends; returns cmderr and what the hart read.
  protected task run_cmd(ac_ar_cmd_t ar, bit exception, bit [31:0] rd0, bit [31:0] rd1,
                         output cmderr_e err, output bit [31:0] wd0, output bit [31:0] wd1,
                         output bit [31:0] prog[10]);
    abstractcs_t   cs;
    uvm_reg_data_t v;
    n_cmds++;
    csr_wr(.ptr(jtag_dmi_ral.command), .value({AccessRegister, 24'(ar)}), .predict(1'b0),
           .blocking(1'b1));
    read_abstractcs(cs);
    wd0 = 0;
    wd1 = 0;
    foreach (prog[i]) prog[i] = 0;
    if (cs.busy) begin
      // The hart sees "go", acknowledges it, runs the program and re-enters the debug ROM.
      csr_rd(.ptr(tl_mem_ral.flags[0]), .value(v));
      `DV_CHECK_EQ(v[0], 1'b1, $sformatf("go flag of command %0h", ar))
      csr_wr(.ptr(tl_mem_ral.going), .value(0));
      foreach (prog[i]) begin
        csr_rd(.ptr(tl_mem_ral.abstractcmd[i]), .value(v));
        prog[i] = v[31:0];
      end
      if (ar.transfer && !exception) begin
        if (ar.write) begin
          csr_rd(.ptr(tl_mem_ral.dataaddr[0]), .value(v));
          wd0 = v[31:0];
          if (ar.aarsize == 3) begin
            csr_rd(.ptr(tl_mem_ral.dataaddr[1]), .value(v));
            wd1 = v[31:0];
          end
        end else begin
          csr_wr(.ptr(tl_mem_ral.dataaddr[0]), .value(rd0));
          if (ar.aarsize == 3) csr_wr(.ptr(tl_mem_ral.dataaddr[1]), .value(rd1));
        end
      end
      if (exception) csr_wr(.ptr(tl_mem_ral.exception), .value(0));
      csr_wr(.ptr(tl_mem_ral.halted), .value(0));
      for (int i = 0; i < 50 && cs.busy; i++) read_abstractcs(cs);
      `DV_CHECK_EQ(cs.busy, 1'b0, $sformatf("command %0h still busy", ar))
    end
    err = cs.cmderr;
    if (err != CmdErrNone) begin
      csr_wr(.ptr(jtag_dmi_ral.abstractcs), .value(32'h0000_0700), .predict(1'b0),
             .blocking(1'b1));
    end
  endtask

  protected function ac_ar_cmd_t ar_cmd(bit [15:0] regno, bit [2:0] aarsize, bit write,
                                        bit transfer = 1'b1, bit postexec = 1'b0);
    ac_ar_cmd_t ar = '0;
    ar.aarsize = aarsize;
    ar.transfer = transfer;
    ar.write = write;
    ar.postexec = postexec;
    ar.regno = regno;
    return ar;
  endfunction

  // Whether the program saves a scratch register with CSpecialRW (opcode 0x5b, funct7 1).
  protected function bit uses_cspecialrw(bit [31:0] prog[10]);
    foreach (prog[i]) begin
      if (prog[i][6:0] == 7'h5b && prog[i][14:12] == 3'b000 && prog[i][31:25] == 7'h01) return 1;
    end
    return 0;
  endfunction

  // A read and a write that run: the data moves and cmderr stays 0.
  protected task access_ok(string what, bit [15:0] regno, bit [2:0] aarsize, bit cheriot);
    cmderr_e   err;
    bit [31:0] rd0 = $urandom(), rd1 = $urandom(), wr0 = $urandom(), wr1 = $urandom();
    uvm_reg_data_t got0, got1;
    bit [31:0] wd0, wd1;
    bit [31:0] prog[10];
    run_cmd(ar_cmd(regno, aarsize, 1'b0), 1'b0, rd0, rd1, err, wd0, wd1, prog);
    `DV_CHECK_EQ(err, CmdErrNone, $sformatf("%s: %0d-bit read of regno %0h", what,
                                            8 << aarsize, regno))
    `DV_CHECK_EQ(uses_cspecialrw(prog), cheriot,
                 $sformatf("%s: CSpecialRW scratch saves for regno %0h", what, regno))
    csr_rd(.ptr(jtag_dmi_ral.abstractdata[0]), .value(got0));
    `DV_CHECK_EQ(got0[31:0], rd0, $sformatf("%s: data0 after reading regno %0h", what, regno))
    if (aarsize == 3) begin
      csr_rd(.ptr(jtag_dmi_ral.abstractdata[1]), .value(got1));
      `DV_CHECK_EQ(got1[31:0], rd1, $sformatf("%s: data1 after reading regno %0h", what, regno))
    end
    csr_wr(.ptr(jtag_dmi_ral.abstractdata[0]), .value(wr0), .predict(1'b0), .blocking(1'b1));
    if (aarsize == 3) begin
      csr_wr(.ptr(jtag_dmi_ral.abstractdata[1]), .value(wr1), .predict(1'b0), .blocking(1'b1));
    end
    run_cmd(ar_cmd(regno, aarsize, 1'b1), 1'b0, 0, 0, err, wd0, wd1, prog);
    `DV_CHECK_EQ(err, CmdErrNone, $sformatf("%s: %0d-bit write of regno %0h", what,
                                            8 << aarsize, regno))
    `DV_CHECK_EQ(wd0, wr0, $sformatf("%s: data0 the hart reads for regno %0h", what, regno))
    if (aarsize == 3) begin
      `DV_CHECK_EQ(wd1, wr1, $sformatf("%s: data1 the hart reads for regno %0h", what, regno))
    end
  endtask

  // A read and a write that the debug module refuses with cmderr 2 without running them.
  protected task access_refused(string what, bit [15:0] regno, bit [2:0] aarsize);
    cmderr_e   err;
    bit [31:0] wd0, wd1;
    bit [31:0] prog[10];
    for (int w = 0; w < 2; w++) begin
      run_cmd(ar_cmd(regno, aarsize, w), 1'b0, 0, 0, err, wd0, wd1, prog);
      `DV_CHECK_EQ(err, CmdErrNotSupported, $sformatf("%s: %0d-bit %s of regno %0h", what,
                                                      8 << aarsize, w ? "write" : "read", regno))
    end
  endtask

  // A command or program buffer run in which the hart reports an exception: cmderr 3.
  protected task access_exception(string what, ac_ar_cmd_t ar);
    cmderr_e   err;
    bit [31:0] wd0, wd1;
    bit [31:0] prog[10];
    run_cmd(ar, 1'b1, 0, 0, err, wd0, wd1, prog);
    `DV_CHECK_EQ(err, CmdErrorException, $sformatf("%s: cmderr after the hart's exception", what))
  endtask

  protected task resume_hart();
    csr_wr(.ptr(jtag_dmi_ral.dmcontrol), .value(32'h1), .predict(1'b0), .blocking(1'b1));
    csr_wr(.ptr(jtag_dmi_ral.dmcontrol), .value(32'h4000_0001), .predict(1'b0), .blocking(1'b1));
    csr_wr(.ptr(tl_mem_ral.resuming), .value(0));
    csr_wr(.ptr(jtag_dmi_ral.dmcontrol), .value(32'h1), .predict(1'b0), .blocking(1'b1));
  endtask

  // The first 32 words of the debug ROM the hart fetches.
  protected task rom_words(output bit [31:0] words[32]);
    foreach (words[i]) mem_rd(.ptr(tl_mem_ral.rom), .offset(i), .data(words[i]));
  endtask

  // Changes cheriot_ena_i with the hart running, then halts it again.
  protected task set_mode(prim_mubi_pkg::mubi4_t mode);
    resume_hart();
    cfg.m_mode_agent_cfg.vif.cheriot_ena_internal = mode;
    cfg.clk_rst_vif.wait_clks(10);
    request_halt();
  endtask

  task body();
    bit [15:0] named_csrs[$] = '{CsrMtvec, CsrMscratch, CsrMepc, CsrMtval, CsrDscratch0,
                                 CsrDscratch1};
    bit [15:0] scrs[$] = '{ScrDscratch0, ScrDscratch1, ScrMtcc, ScrMtdc, ScrMscratchc, ScrMepcc};
    bit [3:0]  other_modes[$] = '{prim_mubi_pkg::MuBi4False, non_true[0], non_true[1]};
    bit [31:0] rom_rv32i[32], rom[32];
`ifndef RV_DM_CHERIOT_SUPPORT
    `uvm_fatal(`gfn, "rv_dm_cheriot_access_register needs the cheriot build (CheriotSupport)")
`endif
    `DV_CHECK_FATAL(!prim_mubi_pkg::mubi4_test_true_strict(cfg.m_mode_agent_cfg.vif.cheriot_ena),
                    "the test starts in RV32I mode")

    // RV32I mode: 32-bit accesses run, every 64-bit access is refused.
    request_halt();
    for (int r = 0; r < 32; r++) access_ok("RV32I GPR", GprFirst + r, 3'd2, 1'b0);
    foreach (named_csrs[i]) access_ok("RV32I CSR", named_csrs[i], 3'd2, 1'b0);
    for (int r = 0; r < 32; r++) access_refused("RV32I 64-bit GPR", GprFirst + r, 3'd3);
    for (int r = 0; r <= ScrLast; r++) access_refused("RV32I 64-bit CSR", r, 3'd3);
    foreach (named_csrs[i]) access_refused("RV32I 64-bit CSR", named_csrs[i], 3'd3);
    foreach (csr_sample[i]) access_refused("RV32I 64-bit CSR", csr_sample[i], 3'd3);
    access_exception("RV32I GPR read", ar_cmd(GprFirst + 1, 3'd2, 1'b0));

    // Only MuBi4True selects CHERIoT mode: other values keep the RV32I ROM and commands.
    rom_words(rom_rv32i);
    foreach (other_modes[i]) begin
      string what = $sformatf("cheriot_ena_i %h", other_modes[i]);
      set_mode(prim_mubi_pkg::mubi4_t'(other_modes[i]));
      rom_words(rom);
      `DV_CHECK_EQ(rom == rom_rv32i, 1'b1, $sformatf("%s: the RV32I debug ROM", what))
      access_ok({what, ": GPR"}, GprFirst + 1, 3'd2, 1'b0);
      access_refused({what, ": 64-bit GPR"}, GprFirst + 1, 3'd3);
    end

    // Switch with the hart running: the mode must not change while it is halted.
    set_mode(prim_mubi_pkg::MuBi4True);
    `uvm_info(`gfn, "Switched to CHERIoT mode", UVM_LOW)
    rom_words(rom);
    `DV_CHECK_EQ(rom != rom_rv32i, 1'b1, "CHERIoT mode uses its own debug ROM")

    // CHERIoT mode: 64-bit GPR and SCR accesses run, 64-bit CSR accesses are refused.
    for (int r = 0; r < 32; r++) access_ok("CHERIoT 64-bit GPR", GprFirst + r, 3'd3, 1'b1);
    for (int r = 0; r < 16; r++) access_ok("CHERIoT 32-bit GPR", GprFirst + r, 3'd2, 1'b1);
    for (int r = 0; r <= ScrLast; r++) access_ok("CHERIoT SCR", r, 3'd3, 1'b1);
    foreach (scrs[i]) access_ok("CHERIoT SCR", scrs[i], 3'd3, 1'b1);
    foreach (named_csrs[i]) access_ok("CHERIoT 32-bit CSR", named_csrs[i], 3'd2, 1'b1);
    foreach (named_csrs[i]) access_refused("CHERIoT 64-bit CSR", named_csrs[i], 3'd3);
    foreach (csr_sample[i]) access_refused("CHERIoT 64-bit CSR", csr_sample[i], 3'd3);
    // The hart refuses x16 (RV32E): the debug module reports the exception.
    access_exception("CHERIoT 64-bit read of x16", ar_cmd(GprFirst + 16, 3'd3, 1'b0));

    // Program buffer with cgettag and ebreak, run with postexec and no transfer.
    csr_wr(.ptr(jtag_dmi_ral.progbuf[0]), .value(CgettagA0Ca1), .predict(1'b0), .blocking(1'b1));
    csr_wr(.ptr(jtag_dmi_ral.progbuf[1]), .value(Ebreak), .predict(1'b0), .blocking(1'b1));
    begin
      cmderr_e   err;
      bit [31:0] wd0, wd1;
      bit [31:0] prog[10];
      run_cmd(ar_cmd(0, 3'd2, 1'b0, 1'b0, 1'b1), 1'b0, 0, 0, err, wd0, wd1, prog);
      `DV_CHECK_EQ(err, CmdErrNone, "program buffer run that completes")
    end
    access_exception("program buffer run", ar_cmd(0, 3'd2, 1'b0, 1'b0, 1'b1));

    resume_hart();
    `uvm_info(`gfn, $sformatf("%0d commands checked", n_cmds), UVM_LOW)
  endtask

endclass : rv_dm_cheriot_access_register_vseq
