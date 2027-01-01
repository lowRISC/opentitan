// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// The bench side of the Earl Grey 2 scenario channel. The bench sends each command as one SPI TPM
// write to spi_device; the firmware answers on the DV console (eg2_dv_console_if).
class chip_sw_eg2_scenarios_base_vseq extends chip_sw_base_vseq;
  `uvm_object_utils(chip_sw_eg2_scenarios_base_vseq)
  `uvm_object_new

  // TPM_DATA_FIFO_0, locality 0's data FIFO.
  localparam bit [23:0] TpmDataFifo0 = 24'hd40024;
  // The longest console line the protocol allows.
  localparam int unsigned MaxConsoleLineLen = 256;

  // The console lines, in order, until the scenario sequence takes them.
  string console_lines[$];

  // The tag of the one protocol line the bench waits for; empty when none is outstanding.
  string expected_tag;

  // Selects the console's DV channel in the image before the CPU starts.
  protected function void select_dv_console();
    bit [7:0] on[4] = '{8'h01, 8'h00, 8'h00, 8'h00};
    sw_symbol_backdoor_overwrite("kEg2ConsoleDv", on);
  endfunction

  // Takes each console word (bits 7:0 the character, bits 11:8 the line's verbosity), prints each
  // finished line in the log and queues it in `console_lines`. A line is printable ASCII, then LF
  // or CR LF; any other byte or an unknown bit is an error.
  protected task read_dv_console();
    string line;
    // The outstanding request when the line's first byte came.
    string line_tag;
    bit cr_seen;
    uvm_verbosity verbosity = UVM_LOW;
    cfg.eg2_console_vif.console_addr = SW_DV_EG2_CONSOLE_ADDR;
    forever begin
      logic [31:0] word;
      wait (cfg.eg2_console_vif.words.size() > 0);
      word = cfg.eg2_console_vif.words.pop_front();
      if ($isunknown(word)) begin
        `uvm_error("EG2_SW", $sformatf("Console word with unknown bits: %h", word))
        continue;
      end
      if (line.len() == 0) begin
        line_tag = expected_tag;
        case (word[11:8])
          0: verbosity = UVM_NONE;
          1: verbosity = UVM_LOW;
          2: verbosity = UVM_MEDIUM;
          3: verbosity = UVM_HIGH;
          default: verbosity = UVM_DEBUG;
        endcase
      end
      if (word[7:0] == 8'h0a) begin
        `uvm_info("EG2_SW", line, verbosity)
        check_solicited(line, line_tag);
        console_lines.push_back(line);
        line = "";
        cr_seen = 0;
      end else if (word[7:0] == 8'h0d) begin
        if (cr_seen) `uvm_error("EG2_SW", $sformatf("Console CR not followed by LF: %s", line))
        cr_seen = 1;
      end else begin
        if (cr_seen || !(word[7:0] inside {[8'h20 : 8'h7e]})) begin
          `uvm_error("EG2_SW", $sformatf("Console byte %02h inside the line: %s", word[7:0], line))
          cr_seen = 0;
        end
        line = {line, string'(word[7:0])};
        if (line.len() > MaxConsoleLineLen) begin
          `uvm_fatal("EG2_SW", $sformatf("Console line longer than %0d bytes: %s",
                                         MaxConsoleLineLen, line))
        end
      end
    end
  endtask

  // Sends the 13 words of a command as one TPM write of 52 bytes, least significant byte first,
  // with the TPM chip select on IOA2. The SPI agent's settings are restored afterwards.
  protected task tpm_send(bit [31:0] words[13]);
    spi_host_tpm_seq transfer;
    spi_agent_cfg saved = spi_agent_cfg::type_id::create("tpm_send_saved");
    bit host = cfg.chip_vif.enable_spi_host;
    bit tpm = cfg.chip_vif.enable_spi_tpm;
    bit ioa2 = cfg.chip_vif.spi_tpm_csb_ioa2;
    saved.copy(cfg.m_spi_host_agent_cfg);
    check_agent_cfg(saved, "save");
    cfg.chip_vif.spi_tpm_csb_ioa2 = 1;
    cfg.chip_vif.enable_spi_tpm = 1;
    cfg.m_spi_host_agent_cfg.csb_sel_in_cfg = 1;
    cfg.m_spi_host_agent_cfg.csid = 1;
    cfg.m_spi_host_agent_cfg.sck_period_ps = 50_000;
    cfg.m_spi_host_agent_cfg.sck_polarity[1] = 0;
    cfg.m_spi_host_agent_cfg.sck_phase[1] = 0;
    cfg.m_spi_host_agent_cfg.en_extra_dly_btw_sck = 0;
    cfg.m_spi_host_agent_cfg.en_extra_dly_btw_word = 0;
    `uvm_create_on(transfer, p_sequencer.spi_host_sequencer_h)
    transfer.write_command = 1;
    transfer.addr = TpmDataFifo0;
    transfer.read_size = 0;
    transfer.data_q.delete();
    foreach (words[i]) begin
      for (int j = 0; j < 4; j++) transfer.data_q.push_back(words[i][8*j+:8]);
    end
    `uvm_send(transfer)
    // The monitors' subscribers read the agent's mode when they take the finished item.
    #1us;
    cfg.m_spi_host_agent_cfg.copy(saved);
    cfg.chip_vif.enable_spi_tpm   = tpm;
    cfg.chip_vif.enable_spi_host  = host;
    cfg.chip_vif.spi_tpm_csb_ioa2 = ioa2;
    check_agent_cfg(saved, "restore");
  endtask

  // The agent settings tpm_send and spi_host_tpm_seq change must equal `saved`.
  protected function void check_agent_cfg(spi_agent_cfg saved, string what);
    spi_agent_cfg now = cfg.m_spi_host_agent_cfg;
    if (now.spi_func_mode != saved.spi_func_mode || now.csb_sel_in_cfg != saved.csb_sel_in_cfg ||
        now.csid != saved.csid || now.sck_period_ps != saved.sck_period_ps ||
        now.sck_polarity[1] != saved.sck_polarity[1] || now.sck_phase[1] != saved.sck_phase[1] ||
        now.en_extra_dly_btw_sck != saved.en_extra_dly_btw_sck ||
        now.en_extra_dly_btw_word != saved.en_extra_dly_btw_word) begin
      `uvm_error(`gfn, $sformatf("tpm_send: SPI agent settings differ after the %s", what))
    end
  endfunction

  // A protocol line (SC_...) must answer the one outstanding request, which must already have been
  // outstanding at the line's first byte (`line_tag`). Any other protocol line is an error.
  protected function void check_solicited(string line, string line_tag);
    string prefix = {expected_tag, " "};
    bit answers;
    if (line.len() < 3 || line.substr(0, 2) != "SC_") return;
    // SC_OBS is part of an outstanding reply. Keep the request open
    // for SC_DONE. The sequence checks its identity and cardinality.
    if (expected_tag == "SC_DONE" && line_tag == expected_tag &&
        line.substr(0, 6) == "SC_OBS ") return;
    answers = line.substr(0, prefix.len() - 1) == prefix;
    if (expected_tag == "" || line_tag != expected_tag || !answers) begin
      `uvm_error(`gfn, $sformatf("Unexpected protocol line: %s", line))
    end
    expected_tag = "";
  endfunction

  // Parses `line` as `tag` and `count` fields, each a space and eight lowercase hex digits, as the
  // firmware prints them. Returns 0 if the line has any other form.
  protected function bit parse_line(string line, string tag, int unsigned count,
                                    output bit [31:0] fields[$]);
    fields.delete();
    if (line.len() != tag.len() + 9 * count || line.substr(0, tag.len() - 1) != tag) return 0;
    for (int unsigned i = 0; i < count; i++) begin
      int unsigned start = tag.len() + 9 * i;
      bit [31:0] value = 0;
      if (line[start] != 8'h20) return 0;
      for (int unsigned j = start + 1; j <= start + 8; j++) begin
        bit [7:0] c = line[j];
        if (c inside {["0" : "9"]}) value = {value[27:0], 4'(c - "0")};
        else if (c inside {["a" : "f"]}) value = {value[27:0], 4'(c - "a" + 10)};
        else return 0;
      end
      fields.push_back(value);
    end
    return 1;
  endfunction

  // Takes the next console line; a fatal error if none comes within `budget`.
  protected task next_line(output string line, input time budget);
    fork
      begin : isolation
        fork
          wait (console_lines.size() > 0);
          #(budget);
        join_any
        disable fork;
      end : isolation
    join
    if (console_lines.size() == 0) `uvm_fatal(`gfn, "No console line before the deadline")
    line = console_lines.pop_front();
  endtask

  // An acknowledgment echoes all three event fields. The frame carries
  // the current sequence number and a distinct ID reserved for replies.
  protected task acknowledge_event(bit [31:0] fields[$], string next_tag);
    bit [31:0] words[13];
    eg2_scenario_command ack = eg2_scenario_command::type_id::create("ack");
    ack.arg[0] = fields[2];
    ack.arg[1] = fields[3];
    ack.arg[2] = fields[4];
    ack.pack(fields[0], words);
    words[3] = 'ha11;
    words[12] = eg2_scenario_command::crc32(words);
    expected_tag = next_tag;
    tpm_send(words);
  endtask

  // SC_EVENT sequence id event first second. The caller checks the payload
  // before performing the transfer that releases the firmware.
  protected task wait_for_event(int unsigned sequence_id, scenario_id, event_id,
                                time deadline,
                                output bit [31:0] fields[$]);
    string line;
    forever begin
      if ($time >= deadline) `uvm_fatal(`gfn, "Missing scenario event")
      next_line(line, deadline - $time);
      if (line.substr(0, 2) == "SC_") break;
    end
    if (!parse_line(line, "SC_EVENT", 5, fields)) `uvm_fatal(`gfn, {"Bad event: ", line})
    `DV_CHECK_EQ_FATAL(fields[0], sequence_id)
    `DV_CHECK_EQ_FATAL(fields[1], scenario_id)
    `DV_CHECK_EQ_FATAL(fields[2], event_id)
    expected_tag = "SC_DONE";
  endtask

  // Waits for SC_READY and checks the protocol version and the image's execution mode. Call it
  // before the CPU's first console line.
  protected task wait_for_ready(time budget, bit cheriot);
    string line;
    bit [31:0] fields[$];
    time deadline = $time + budget;
    expected_tag = "SC_READY";
    forever begin
      if ($time >= deadline) `uvm_fatal(`gfn, "The firmware did not send SC_READY")
      next_line(line, deadline - $time);
      if (line.substr(0, 7) == "SC_READY") break;
    end
    if (!parse_line(line, "SC_READY", 2, fields)) `uvm_fatal(`gfn, {"Malformed line: ", line})
    `DV_CHECK_EQ(fields[0], 1)
    `DV_CHECK_EQ(fields[1], cheriot)
  endtask
endclass
