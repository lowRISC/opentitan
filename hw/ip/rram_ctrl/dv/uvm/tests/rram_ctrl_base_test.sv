// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

class rram_ctrl_base_test extends cip_base_test #(
    .CFG_T(rram_ctrl_env_cfg),
    .ENV_T(rram_ctrl_env)
  );

  `uvm_component_utils(rram_ctrl_base_test)

  extern function new(string name="", uvm_component parent=null);
  extern function void start_of_simulation_phase(uvm_phase phase);
  extern task run_phase(uvm_phase phase);

  // Gives the vseq the sequencers it needs. This function is declared in dv_base_test.
  extern virtual function void configure_sequence(uvm_sequence seq);

  // Fills the OTP region of the RRAM through the backdoor so that it starts partly programmed: some
  // rows blank, the rest random, each with a matching integrity byte.
  extern local function void init_otp_mem();
endclass : rram_ctrl_base_test

function rram_ctrl_base_test::new(string name="", uvm_component parent=null);
  super.new(name, parent);
endfunction : new

function void rram_ctrl_base_test::start_of_simulation_phase(uvm_phase phase);
  super.start_of_simulation_phase(phase);

  // Randomise the contents of the RRAM memory through the backdoor
  env.cfg.m_data_bkdr_util.randomize_mem();
  env.cfg.m_info_bkdr_util.randomize_mem();

  // The OTP region is part of the data array, so this must come after randomize_mem().
  init_otp_mem();
endfunction

task rram_ctrl_base_test::run_phase(uvm_phase phase);
  fork
    super.run_phase(phase);
    env.m_key_agent.run_device_seq();
  join
endtask

function void rram_ctrl_base_test::configure_sequence(uvm_sequence seq);
  rram_ctrl_base_vseq vseq;

  if (!$cast(vseq, seq)) begin
    `uvm_fatal("unknown_sequence", "Cannot cast seq to a rram_ctrl_base_vseq.")
  end

  super.configure_sequence(seq);
  vseq.m_otp_macro_sequencer = env.get_otp_macro_sequencer();
endfunction : configure_sequence

function void rram_ctrl_base_test::init_otp_mem();
  import otp_ctrl_macro_pkg::OtpDepth;
  import otp_ctrl_macro_pkg::OtpWidth;
  import rram_ctrl_pkg::DataWidth;

  // The number of RRAM rows needed to hold the OTP data
  int unsigned otp_rows = (OtpDepth * OtpWidth + DataWidth - 1) / DataWidth;

  for (int unsigned i = 0; i < otp_rows; i++) begin
    bit [DataWidth-1:0] row = '0;
    if ($urandom_range(1)) begin
      if (!std::randomize(row)) `uvm_fatal("rand_failed", "Failed to randomize an OTP row.")
    end
    env.cfg.m_otp_bkdr_util.write(i * env.cfg.m_otp_bkdr_util.get_bytes_per_word(), row);
  end
endfunction : init_otp_mem
