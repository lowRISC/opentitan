// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// A virtual sequence that performs a SW operation (using CONTROL / ADDR and the FIFO)

class rram_ctrl_sw_vseq extends uvm_sequence;
  `uvm_object_utils(rram_ctrl_sw_vseq)

  // An enum for the different values of CONTROL.OP
  typedef enum bit [1:0] {
    Read    = 0,
    Write   = 1,
    Rewrite = 2
  } op_t;

  // An enum for the different partitions in CONTROL.PARTITION
  typedef enum bit {
    Data = 0,
    Info = 1
  } partition_t;

  // The operation to perform (written to CONTROL.OP)
  rand op_t m_op;

  // The partition to address (written to CONTROL.PARTITION)
  rand partition_t m_partition;

  // One less than the number of bus words addressed by the operation (written to CONTROL.NUM)
  rand bit [9:0] m_num;

  // The start address for the operation (written to ADDR.START)
  rand bit [20:0] m_addr;

  // If true, the requested operation should generate an error
  rand bit        m_gen_error;

  // A status that accumulates the results of all the register transactions in the sequence. When
  // start finishes, it will either be UVM_IS_OK (if everything worked) or UVM_NOT_OK (if anything
  // failed responded with an error code).
  uvm_status_e m_status = UVM_IS_OK;

  // If this bit is set, the body will abort, completing with m_status = UVM_NOT_OK as soon as any
  // register operation finishes. Set this by calling abort().
  local bit m_abort;

  // The RRAM register block. Set this by calling set_ral() before starting the sequence.
  local rram_ctrl_core_reg_block m_ral;

  // Information about the various configured regions. These give whether each region allows reads
  // and writes.
  //
  // They are computed from the predicted register contents in pre_randomize().
  local bit [NumRegions-1:0]   m_region_rd_en;
  local bit [NumRegions-1:0]   m_region_wr_en;

  // Access rules for the default region (for operations on the data partition that don't touch any
  // enabled region)
  local bit                    m_default_region_rd_en;
  local bit                    m_default_region_wr_en;

  // These values describe the "resolved regions" that result from the enabled regions copied from
  // the register configuration. Computed in pre_randomize.
  local resolved_regions       m_resolved_regions;

  // Information about configured info pages. These give whether each page is enabled and whether it
  // allows reads and writes.
  //
  // They are computed from the predicted register contents in pre_randomize().
  local bit [NumInfoPages-1:0] m_page_en;
  local bit [NumInfoPages-1:0] m_page_rd_en;
  local bit [NumInfoPages-1:0] m_page_wr_en;

  // If the operation targets the data partition, should it target a resolved region or should it
  // aim at a gap (getting the permissions of the default region)?
  //
  // This is constrained to be zero if m_partition == Info (to avoid extra unused state space)
  rand bit m_target_region;

  // The index of the resolved region being addressed (if m_partition is Data).
  //
  // This is constrained to be zero if m_partition == Info or if m_target_region = 0 (to avoid extra
  // unused state space)
  rand int unsigned m_rregion_idx;

  // The index of the page being addressed (if m_partition is Info).
  //
  // This is constrained to be zero if m_partition == Data (to avoid extra unused state space)
  rand int unsigned m_page_idx;

  extern function new(string name="");
  extern function void pre_randomize();

  extern virtual function void do_print(uvm_printer printer);
  extern task pre_start();
  extern task body();

  // Abort this sequence so that it stops running register operations and returns with m_status set
  // to UVM_NOT_OK as soon as the currently running operation finishes.
  extern function void abort();

  // Set the register block that the virtual sequence will configure. Call this before starting the
  // sequence.
  extern function void set_ral(rram_ctrl_core_reg_block ral);

  // Read m_num+1 bus words from the read FIFO
  extern local task read_fifo();

  // Write m_num+1 bus words to the write FIFO
  extern local task write_fifo();

  // A constraint that ensures m_target_region is zero when targeting the Info partition
  extern constraint target_region_c;

  // If the operation targets the Data partition, its top byte must be below the start of the OTP
  // pages (to avoid the access being rejected by the hardware)
  extern constraint not_otp_c;

  // A constraint for when targeting the default region in the Data partition. This guarantees that
  // m_addr and m_num give bytes that lie outside of every enabled region and that the default
  // region allows the given operation.
  extern constraint default_region_c;

  // A constraint for when addressing a resolved region in the Data partition. This guarantees that
  // m_addr and m_num give bytes that lie in the resolved region with index m_rregion_idx and that
  // this region allows the given operation.
  extern constraint region_c;

  // A constraint for when addressing the Info partition. This guarantees that m_addr and m_num give
  // bytes that lie in info m_page_idx and that the page is enabled for the given operation.
  extern constraint page_c;

  // An address alignment constraint. Reads aren't affected but Write and Rewrite operations must be
  // aligned to an RRAM word and have a length (m_num+1) that is a whole number of RRAM words.
  extern constraint addr_align_c;

  // If m_gen_error is true then the operation cannot be Rewrite (because the normal memory
  // protection settings wouldn't block it)
  extern constraint no_rewrites_with_err_c;

  // Control how often to set m_gen_error (one operation in 10)
  extern constraint gen_err_prob_c;
endclass

function rram_ctrl_sw_vseq::new(string name="");
  super.new(name);
  m_resolved_regions = resolved_regions::type_id::create("m_resolved_regions");
endfunction

function void rram_ctrl_sw_vseq::pre_randomize();
  if (m_ral == null) begin
    `uvm_fatal("no_ral", "Register model not set.")
  end

  m_resolved_regions.build(m_ral);

  for (int unsigned i = 0; i < NumRegions; i++) begin
    m_region_rd_en[i] = (m_ral.mp_region_cfg[i].rd_en.get_mirrored_value() == MuBi4True);
    m_region_wr_en[i] = (m_ral.mp_region_cfg[i].wr_en.get_mirrored_value() == MuBi4True);
  end

  m_default_region_rd_en = (m_ral.default_region.rd_en.get_mirrored_value() == MuBi4True);
  m_default_region_wr_en = (m_ral.default_region.wr_en.get_mirrored_value() == MuBi4True);

  for (int unsigned i = 0; i < NumInfoPages; i++) begin
    m_page_en[i] = (m_ral.info_page_cfg[i].en.get_mirrored_value() == MuBi4True);
    m_page_rd_en[i] = (m_ral.info_page_cfg[i].rd_en.get_mirrored_value() == MuBi4True);
    m_page_wr_en[i] = (m_ral.info_page_cfg[i].wr_en.get_mirrored_value() == MuBi4True);
  end
endfunction

function void rram_ctrl_sw_vseq::do_print(uvm_printer printer);
  string op_name = (m_op.name() == "") ? "??" : m_op.name();
  string status_name = (m_status.name() == "") ? "??" : m_status.name();

  super.do_print(printer);

  printer.print_generic("m_op", "op_t", $bits(op_t), $sformatf("%0s (%0d)", op_name, m_op));

  printer.print_generic("m_partition", "partition_t", $bits(partition_t),
                        $sformatf("%0s (%0d)", m_partition.name(), m_partition));

  printer.print_field_int("m_num", m_num, 10);
  printer.print_field_int("m_addr", m_addr, 21);

  printer.print_field_int("m_gen_error", m_gen_error, 1);

  printer.print_generic("m_status", "uvm_status_e", $bits(m_status),
                        $sformatf("%0s (0x%0h)", status_name, m_status));

  // Only print out the configuration inferred from registers under UVM_FULL
  if (uvm_report_enabled(UVM_FULL, UVM_INFO, "config")) begin
    printer.print_field("m_region_rd_en", m_region_rd_en, NumRegions, UVM_BIN);
    printer.print_field("m_region_wr_en", m_region_wr_en, NumRegions, UVM_BIN);

    printer.print_field("m_default_region_rd_en", m_default_region_rd_en, 1, UVM_BIN);
    printer.print_field("m_default_region_wr_en", m_default_region_wr_en, 1, UVM_BIN);

    printer.print_object("m_resolved_regions", m_resolved_regions);

    printer.print_field("m_page_en", m_page_en, NumInfoPages, UVM_BIN);
    printer.print_field("m_page_rd_en", m_page_rd_en, NumInfoPages, UVM_BIN);
    printer.print_field("m_page_wr_en", m_page_wr_en, NumInfoPages, UVM_BIN);
  end

  printer.print_field_int("m_rregion_idx", m_rregion_idx, 32);
  printer.print_field_int("m_page_idx", m_page_idx, 32);
endfunction

task rram_ctrl_sw_vseq::pre_start();
  m_abort = 0;
  super.pre_start();
endtask

task rram_ctrl_sw_vseq::body();
  // At UVM_MEDIUM, print the configuration we're about to write
  if (uvm_report_enabled(UVM_MEDIUM, UVM_INFO, "sw_op")) begin
    `uvm_info("sw_op", "Randomized SW operation:", UVM_MEDIUM)
    print();
  end

  if (m_abort) begin
    m_status = UVM_NOT_OK;
    return;
  end

  // Start by writing ADDR
  m_ral.addr.start.set(m_addr);
  m_ral.addr.update(m_status);
  if (m_abort) m_status = UVM_NOT_OK;
  if (m_status != UVM_IS_OK) return;

  // Now write CONTROL
  m_ral.control.start.set(1);
  m_ral.control.op.set(m_op);
  m_ral.control.partition.set(m_partition);
  m_ral.control.num.set(m_num);
  m_ral.control.update(m_status);
  if (m_status != UVM_IS_OK) return;

  // Note that we don't check m_abort now that the operation has started: we can't drop out without
  // leaving things stuck.

  fork
    // Poll OP_STATUS.DONE, which will also return early if reset is asserted. Note that the "abort"
    // machinery isn't otherwise supported. To make that work without a reset, we'd need to
    // implement a spinwait sequence and port csr_utils_pkg::csr_spinwait to use it.
    csr_spinwait(.ptr(m_ral.op_status.done), .exp_data(1'b1));

    // Read from or write to the FIFO (depending on the operation chosen). Nothing to do here for a
    // Rewrite operation.
    case (m_op)
      Read: read_fifo();
      Write: write_fifo();
      default: begin end
    endcase
  join

  // read_fifo or write_fifo might have seen an error response, in which case there is nothing more
  // for us to do.
  if (m_status != UVM_IS_OK) return;

  // At this point, we've transferred all of the values we expected to/from the FIFO and hardware
  // has asserted OP_STATUS.DONE. Clear that flag again.
  m_ral.op_status.done.set(0);
  m_ral.op_status.update(m_status);
endtask

function void rram_ctrl_sw_vseq::abort();
  m_abort = 1;
endfunction

function void rram_ctrl_sw_vseq::set_ral(rram_ctrl_core_reg_block ral);
  m_ral = ral;
endfunction

task rram_ctrl_sw_vseq::read_fifo();
  rram_ctrl_fifo_read_vseq vseq = rram_ctrl_fifo_read_vseq::type_id::create("vseq");
  vseq.set_window(m_ral.rd_fifo);
  vseq.m_num_words = m_num + 1;

  if (!vseq.randomize()) `uvm_fatal("rand_failed", "Failed to randomize FIFO read vseq.")

  vseq.start(null);

  if (vseq.m_status != UVM_IS_OK) begin
    m_status = UVM_NOT_OK;
  end
endtask

task rram_ctrl_sw_vseq::write_fifo();
  rram_ctrl_fifo_write_vseq vseq = rram_ctrl_fifo_write_vseq::type_id::create("vseq");
  vseq.set_window(m_ral.wr_fifo);
  vseq.m_num_words = m_num + 1;

  if (!vseq.randomize()) `uvm_fatal("rand_failed", "Failed to randomize FIFO write vseq.")

  vseq.start(null);

  if (vseq.m_status != UVM_IS_OK) begin
    m_status = UVM_NOT_OK;
  end
endtask

constraint rram_ctrl_sw_vseq::target_region_c {
  if (m_partition == Info) {
    !m_target_region;
  }
}

constraint rram_ctrl_sw_vseq::not_otp_c {
  if (m_partition == Data) {
    (m_addr + 4 * (1 + m_num)) <= OtpStartPage * WordsPerPage * (DataWidth / 8);
  }
}

constraint rram_ctrl_sw_vseq::default_region_c {
  if ((m_partition == Data) && !m_target_region) {
    // In this case, we are targeting the default region. The chosen operation must be allowed or
    // disallowed by the permissions in DEFAULT_REGION (depending on whether m_gen_error is true)
    (m_op == Read)  -> (m_default_region_rd_en == ~m_gen_error);
    (m_op == Write) -> (m_default_region_wr_en == ~m_gen_error);

    // Pick an address and size that won't overlap with any resolved region. To do so, constrain
    // things so that every resolved region either ends before m_addr or starts after the end
    // address of the operation.
    foreach (m_resolved_regions.m_start_addrs[i]) {
      ((m_resolved_regions.m_end_addrs[i] <= m_addr) ||
       (m_addr + 4 * (1 + m_num) <= m_resolved_regions.m_start_addrs[i]));
    }
  }
}

constraint rram_ctrl_sw_vseq::region_c {
  if (m_target_region) {
    // Choose a valid resolved region index
    m_rregion_idx < m_resolved_regions.m_count;

    // The constraints below only make sense if m_resolved_regions.m_count is positive (because
    // otherwise the previous constraint wouldn't be satisfiable). Qualify them with
    // m_resolved_regions.m_count > 0 to make sure they don't look like they are addressing elements
    // of empty queues.
    if (m_resolved_regions.m_count > 0) {
      // A Read operation needs the region to have rd_en true (if !m_gen_error) or false (else).
      (m_op == Read) ->
        (m_region_rd_en[m_resolved_regions.m_mapping[m_rregion_idx]] == ~m_gen_error);
      // A Write operation needs the region to have wr_en true (if !m_gen_error) or false (else).
      (m_op == Write) ->
        (m_region_wr_en[m_resolved_regions.m_mapping[m_rregion_idx]] == ~m_gen_error);

      // The starting address for the operation needs to be after the start of the region
      m_resolved_regions.m_start_addrs[m_rregion_idx] <= m_addr;

      // The top of the operation also needs to fit in the resolved region. This is encoded by
      // saying that the first address after the operation must be at most the end of the resolved
      // region.
      m_addr + 4 * (1 + m_num) <= m_resolved_regions.m_end_addrs[m_rregion_idx];
    }
  } else {
    m_rregion_idx == 0;
  }
}

constraint rram_ctrl_sw_vseq::page_c {
  if (m_partition == Data) {
    m_page_idx == 0;
  } else {
    // Choose a valid page index
    m_page_idx < NumInfoPages;

    // The page must be enabled
    m_page_en[m_page_idx];

    // A Read operation needs the page to have rd_en true (if !m_gen_error) or false (else).
    (m_op == Read) -> (m_page_rd_en[m_page_idx] == ~m_gen_error);
    // A Write operation needs the page to have wr_en true (if !m_gen_error) or false (else).
    (m_op == Write) -> (m_page_wr_en[m_page_idx] == ~m_gen_error);

    // The starting address for the operation needs to be after the start of the page
    m_page_idx * rram_ctrl_reg_pkg::BytesPerPage <= m_addr;

    // The top of the operation also needs to fit in the page. This is encoded by saying that the
    // first address after the operation minus the start of the page (which must be non-negative
    // because of the previous requirement) must be at most BytesPerPage.
    (m_addr + 4 * (1 + m_num) -
     m_page_idx * rram_ctrl_reg_pkg::BytesPerPage) <= rram_ctrl_reg_pkg::BytesPerPage;
  }
}

constraint rram_ctrl_sw_vseq::addr_align_c {
  if (m_op == Write || m_op == Rewrite) {
    // A Write or Rewrite operation must be aligned to an RRAM word
    m_addr % (DataWidth / 8) == 0;

    // It must also address a whole number of RRAM words.
    (m_num + 1) % (DataWidth / 32) == 0;
  }
}

constraint rram_ctrl_sw_vseq::no_rewrites_with_err_c {
  m_gen_error -> m_op != Rewrite;
}

constraint rram_ctrl_sw_vseq::gen_err_prob_c {
  m_gen_error dist { 1'b1 := 1, 1'b0 := 9 };
}
