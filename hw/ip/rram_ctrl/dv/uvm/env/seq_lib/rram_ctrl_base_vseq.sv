// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

class rram_ctrl_base_vseq extends cip_base_vseq #(
    .RAL_T               (rram_ctrl_core_reg_block),
    .CFG_T               (rram_ctrl_env_cfg),
    .COV_T               (rram_ctrl_env_cov),
    .VIRTUAL_SEQUENCER_T (rram_ctrl_virtual_sequencer)
  );
  `uvm_object_utils(rram_ctrl_base_vseq)

  rram_macro_prim_reg_block prim_ral;

  // The sequencer that sends commands on the OTP macro interface. Set by the test.
  otp_macro_sequencer m_otp_macro_sequencer;

  // Standard SV/UVM methods
  extern function new(string name="");

  // Class specific methods
  extern function void set_handles();

  // Apply reset to both the primary and OTP clock domains in parallel so that both clock
  // generators get their reset.
  extern virtual task apply_reset(string kind = "HARD");

  // The base apply_resets_concurrently() only resets cfg.clk_rst_vifs, which excludes
  // otp_clk_rst_vif. Reset it here too so both domains stay in sync during rand-reset stress.
  extern virtual task apply_resets_concurrently(int reset_duration_ps = 0);

  // Resets the DUT and brings the RRAM controller out of reset.
  extern virtual task dut_init(string reset_kind = "HARD");

  // Initializes the RRAM controller. Starts its init sequence that reads the scrambling keys
  // from otp_ctrl. Without this initialization, no software/host access is granted.
  extern task rram_ctrl_init();

  // Sends Init on the OTP macro interface. rram_ctrl ignores every other OTP command until then.
  extern protected task otp_macro_init(output otp_macro_rsp_seq_item rsp);

  // Sends Read (or ReadRaw if raw is true) on the OTP macro interface.
  extern protected task otp_macro_read(output otp_macro_rsp_seq_item rsp,
                                       input  otp_macro_addr_t       addr,
                                       input  otp_macro_size_t       size,
                                       input  bit                    raw);

  // Sends Write (or WriteRaw if raw is true) on the OTP macro interface.
  extern protected task otp_macro_write(output otp_macro_rsp_seq_item rsp,
                                        input  otp_macro_addr_t       addr,
                                        input  otp_macro_size_t       size,
                                        input  otp_macro_data_t       wdata,
                                        input  bit                    raw);

  // Makes num_accesses accesses to the OTP, two at a time so that their commands overlap. Each
  // access is a call to otp_macro_rw_location with a random address, and addresses can repeat.
  // saw_reset is set if a reset interrupted a command, in which case the task returns early.
  extern protected task otp_macro_rand_rw(input  int unsigned num_accesses,
                                          output bit          saw_reset);

  // Reads the current contents of an OTP location raw, then writes random bits on top of them 1 to
  // 3 times, reading the location back with the integrity check after each write. One time in
  // four, it then writes the inverse of those bits, then reads the location again. The combination
  // of writes sets every bit and fails if any of them was already set. saw_reset is set if a reset
  // interrupted a command, in which case the task returns early.
  extern protected task otp_macro_rw_location(input  otp_macro_addr_t addr,
                                              input  otp_macro_size_t size,
                                              output bit              saw_reset);

  // Sends one command on the OTP macro interface, as otp_ctrl would, and waits for the response.
  // The response (which holds the request in m_req) is returned in rsp, or null if a reset
  // interrupted the command.
  extern local task otp_macro_req(output otp_macro_rsp_seq_item    rsp,
                                  input  otp_ctrl_macro_pkg::cmd_e cmd,
                                  input  otp_macro_addr_t          addr,
                                  input  otp_macro_size_t          size,
                                  input  otp_macro_data_t          wdata);

endclass : rram_ctrl_base_vseq

function rram_ctrl_base_vseq::new(string name="");
  super.new(name);
endfunction : new

function void rram_ctrl_base_vseq::set_handles();
  super.set_handles();
  `downcast(prim_ral, cfg.ral_models[cfg.prim_ral_name]);
endfunction : set_handles

task rram_ctrl_base_vseq::apply_reset(string kind = "HARD");
  fork
    super.apply_reset(kind);
    cfg.otp_clk_rst_vif.apply_reset();
  join
endtask : apply_reset

task rram_ctrl_base_vseq::apply_resets_concurrently(int reset_duration_ps = 0);
  cfg.otp_clk_rst_vif.drive_rst_pin(0);
  super.apply_resets_concurrently(cfg.otp_clk_rst_vif.clk_period_ps);
  cfg.otp_clk_rst_vif.drive_rst_pin(1);
endtask : apply_resets_concurrently

task rram_ctrl_base_vseq::dut_init(string reset_kind = "HARD");
  // Run super.dut_init() first so rram_ctrl_init() always starts from a DUT that has just
  // settled out of reset.
  super.dut_init(reset_kind);
  rram_ctrl_init();
endtask : dut_init

task rram_ctrl_base_vseq::rram_ctrl_init();
  // poll phy_init_done
  csr_spinwait(.ptr(ral.phy_status.init_done), .exp_data(1'b1));

  // initialize controller
  csr_wr(.ptr(ral.init), .value('b1));

  // poll init_done
  csr_spinwait(.ptr(ral.status.init_done), .exp_data(1'b1));
endtask : rram_ctrl_init

task rram_ctrl_base_vseq::otp_macro_req(output otp_macro_rsp_seq_item    rsp,
                                        input  otp_ctrl_macro_pkg::cmd_e cmd,
                                        input  otp_macro_addr_t          addr,
                                        input  otp_macro_size_t          size,
                                        input  otp_macro_data_t          wdata);
  otp_macro_cmd_seq seq = otp_macro_cmd_seq::type_id::create("otp_macro_cmd_seq");

  if (m_otp_macro_sequencer == null) begin
    `uvm_fatal("no_otp_macro_sequencer", "Cannot send an OTP command: no sequencer.")
  end
  if (!seq.randomize() with {m_req.m_cmd   == local::cmd;
                             m_req.m_addr  == local::addr;
                             m_req.m_size  == local::size;
                             m_req.m_wdata == local::wdata;}) begin
    `uvm_fatal("rand_failed", "Failed to randomize the OTP command.")
  end
  seq.start(m_otp_macro_sequencer);
  rsp = seq.m_rsp;
endtask : otp_macro_req

task rram_ctrl_base_vseq::otp_macro_init(output otp_macro_rsp_seq_item rsp);
  otp_macro_req(rsp, otp_ctrl_macro_pkg::Init, '0, '0, '0);
endtask : otp_macro_init

task rram_ctrl_base_vseq::otp_macro_read(output otp_macro_rsp_seq_item rsp,
                                         input  otp_macro_addr_t       addr,
                                         input  otp_macro_size_t       size,
                                         input  bit                    raw);
  otp_ctrl_macro_pkg::cmd_e cmd = raw ? otp_ctrl_macro_pkg::ReadRaw : otp_ctrl_macro_pkg::Read;
  otp_macro_req(rsp, cmd, addr, size, '0);
endtask : otp_macro_read

task rram_ctrl_base_vseq::otp_macro_write(output otp_macro_rsp_seq_item rsp,
                                          input  otp_macro_addr_t       addr,
                                          input  otp_macro_size_t       size,
                                          input  otp_macro_data_t       wdata,
                                          input  bit                    raw);
  otp_ctrl_macro_pkg::cmd_e cmd = raw ? otp_ctrl_macro_pkg::WriteRaw : otp_ctrl_macro_pkg::Write;
  otp_macro_req(rsp, cmd, addr, size, wdata);
endtask : otp_macro_write

task rram_ctrl_base_vseq::otp_macro_rand_rw(input  int unsigned num_accesses,
                                            output bit          saw_reset);
  // The integrity blocks that a worker is using. Each worker picks a different block, so that the
  // commands of one worker do not change what the other one reads.
  int unsigned busy_intg_idxs[$];
  int unsigned num_left = num_accesses;

  saw_reset = 1'b0;
  fork : isolation_fork begin
    repeat (2) begin
      fork begin
        while (num_left > 0 && !saw_reset) begin
          otp_macro_addr_t addr;
          otp_macro_size_t size;
          int unsigned     intg_idx;
          int              busy_pos[$];
          bit              loc_saw_reset;

          if (!std::randomize(addr, size) with {
                size inside {0, 1, 3};
                (addr % (size + 1)) == 0;
                (addr + size) < OtpDepth;
                !((addr / OtpWordsPerIntgBlock) inside {busy_intg_idxs});
              }) begin
            `uvm_fatal("rand_failed", "Failed to pick an OTP location.")
          end
          intg_idx = addr / OtpWordsPerIntgBlock;
          num_left--;
          busy_intg_idxs.push_back(intg_idx);
          otp_macro_rw_location(addr, size, loc_saw_reset);
          busy_pos = busy_intg_idxs.find_first_index with (item == intg_idx);
          if (busy_pos.size() != 1) begin
            `uvm_fatal("busy_idx_lost", $sformatf("%0d is not in busy_intg_idxs.", intg_idx))
          end
          busy_intg_idxs.delete(busy_pos[0]);
          if (loc_saw_reset) saw_reset = 1'b1;
        end
      end join_none
    end
    wait fork;
  end join
endtask : otp_macro_rand_rw

task rram_ctrl_base_vseq::otp_macro_rw_location(input  otp_macro_addr_t addr,
                                                input  otp_macro_size_t size,
                                                output bit              saw_reset);
  otp_macro_rsp_seq_item rsp;
  otp_macro_data_t       data;
  int unsigned           num_writes;
  bit                    try_clear;

  if (!std::randomize(num_writes, try_clear) with {
        num_writes inside {[1:3]};
        try_clear dist {0 :/ 3, 1 :/ 1};
      }) begin
    `uvm_fatal("rand_failed", "Failed to randomize the OTP writes.")
  end

  saw_reset = 1'b1;
  otp_macro_read(rsp, addr, size, .raw(1'b1));
  if (rsp == null) return;
  data = rsp.m_rdata;

  // Only set extra bits (sometimes none), so that these writes succeed.
  repeat (num_writes) begin
    otp_macro_data_t new_bits;
    if (!std::randomize(new_bits) with {new_bits dist {0 :/ 1, [1:$] :/ 7};}) begin
      `uvm_fatal("rand_failed", "Failed to randomize the OTP write data.")
    end
    data |= new_bits;
    otp_macro_write(rsp, addr, size, data, .raw(1'b0));
    if (rsp == null) return;
    otp_macro_read(rsp, addr, size, .raw(1'b0));
    if (rsp == null) return;
  end

  if (try_clear) begin
    // Misbehave: write the inverse of the bits that are set. This fails with MacroWriteBlankError
    // unless no bit was set.
    otp_macro_write(rsp, addr, size, ~data, .raw(1'b0));
    if (rsp == null) return;
    otp_macro_read(rsp, addr, size, .raw(1'b0));
    if (rsp == null) return;
  end
  saw_reset = 1'b0;
endtask : otp_macro_rw_location
