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

  // A continuous range of addresses
  typedef struct {
    // The first address in the range of addresses
    uvm_reg_addr_t rng_start;

    // The first address above the range of addresses
    uvm_reg_addr_t rng_end;

  } addr_range_t;

  // The first address in the OTP region (not accessible by SW operations)
  localparam uvm_reg_addr_t OtpStartAddr = OtpStartPage * WordsPerPage * (DataWidth / 8);

  // The operation to perform (written to CONTROL.OP)
  rand op_t m_op;

  // The partition to address (written to CONTROL.PARTITION)
  rand partition_t m_partition;

  // One less than the number of bus words addressed by the operation (written to CONTROL.NUM)
  rand bit [9:0] m_num;

  // The start address for the operation (written to ADDR.START)
  rand bit [20:0] m_addr;

  // If true, the requested operation should generate an MP error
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

  // Resolved ranges of addresses in the data partition where reads / writes are enabled. Computed
  // in pre_randomize.
  local addr_range_t m_readable_ranges[$];
  local addr_range_t m_writable_ranges[$];

  // Information about configured info pages. These give whether each page is enabled and whether it
  // allows reads and writes.
  //
  // They are computed from the predicted register contents in pre_randomize().
  local bit [NumInfoPages-1:0] m_page_en;
  local bit [NumInfoPages-1:0] m_page_rd_en;
  local bit [NumInfoPages-1:0] m_page_wr_en;

  // The index of the readable/writeable range being addressed (if m_partition is Data). This will
  // index into m_readable_ranges or m_writable_ranges, depending on m_op.
  //
  // This is constrained to be zero if m_partition == Info, if m_op == Rewrite or if m_gen_error is
  // true. This constraint avoids extra unused state space.
  rand int unsigned m_range_idx;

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

  // Print the named address range queue to printer
  extern local function void print_addr_range_queue(uvm_printer  printer,
                                                    string       name,
                                                    addr_range_t ranges[$]);

  // If the operation targets the Data partition, the operation's top byte must be below the start
  // of the OTP pages (to avoid the access being rejected by the hardware for non-MP reasons)
  extern constraint not_otp_c;

  // A constraint for when addressing the Data partition.
  //
  // - For a Read or Write operation that shouldn't generate an error, this guarantees that m_addr
  //   and m_num lie in a range which allows that operation.
  //
  // - For a Rewrite operation that shouldn't generate an error, it just guarantees that the top of
  //   the operation lands before the start of OTP data.
  //
  // - For a Read or Write that *should* generate an error, it guarantees that the operation doesn't
  //   lie in any of the ranges that would allow the operation.
  extern constraint data_c;

  // A constraint for when addressing the Info partition. This guarantees that m_addr and m_num give
  // bytes that lie in info m_page_idx and that the page is enabled for the given operation.
  extern constraint info_c;

  // An address alignment constraint. Reads aren't affected but Write and Rewrite operations must be
  // aligned to an RRAM word and have a length (m_num+1) that is a whole number of RRAM words.
  extern constraint addr_align_c;

  // Don't generate Rewrite operations if m_gen_error is true (because the Rewrite operation cannot
  // cause MP errors unless fields in DIS are set, which isn't expected by this sequence)
  extern constraint errors_need_rw_c;
endclass

function rram_ctrl_sw_vseq::new(string name="");
  super.new(name);
endfunction

function void rram_ctrl_sw_vseq::pre_randomize();
  resolved_regions resolved;

  bit default_readable;
  bit default_writable;

  // The first address after the previous resolved region if there is one or 0 if not
  uvm_reg_addr_t end_addr;
  // The start of a contiguous set of readable / writable addresses up to end_addr if not '1. If
  // this is '1, there is no such region.
  uvm_reg_addr_t readable_since, writable_since;

  if (m_ral == null) begin
    `uvm_fatal("no_ral", "Register model not set.")
  end

  m_readable_ranges.delete();
  m_writable_ranges.delete();

  resolved = resolved_regions::type_id::create("resolved");
  resolved.build(m_ral);

  default_readable = (m_ral.default_region.rd_en.get_mirrored_value() == MuBi4True);
  default_writable = (m_ral.default_region.wr_en.get_mirrored_value() == MuBi4True);

  end_addr = 0;
  readable_since = '1;
  writable_since = '1;

  foreach (resolved.m_resolved[i]) begin
    int unsigned region_idx = resolved.m_resolved[i].m_region;
    uvm_reg_addr_t start_addr = resolved.m_resolved[i].m_start_addr;

    // contiguous means that this resolved region starts immediately after the previous one (or
    // starts at address zero if this is the first resolved region)
    bit contiguous = (start_addr == end_addr);

    // old_readable / old_writable means that the previous resolved region was readable / writable.
    // This is not true for the first resolved region (because readable_since / writable_since get
    // initialised to '1).
    bit old_readable = readable_since < end_addr;
    bit old_writable = writable_since < end_addr;

    // new_readable / new_writable means that this resolved region is readable / writable
    bit new_readable = (m_ral.mp_region_cfg[region_idx].rd_en.get_mirrored_value() == MuBi4True);
    bit new_writable = (m_ral.mp_region_cfg[region_idx].wr_en.get_mirrored_value() == MuBi4True);

    // Since we're only computing ranges between 0 and OtpStartAddr, this resolved region only has
    // any effect if its start address is before OtpStartAddr. If not, it (and any later resolved
    // regions) can be ignored.
    if (start_addr >= OtpStartAddr) break;

    // If there was a gap between the two resolved regions (or before the first resolved region),
    // update readable_since/writable_since and push items onto m_readable_ranges/m_writable_ranges
    // to reflect a pretend resolved region for the gap.
    if (!contiguous) begin
      case ({old_readable, default_readable})
        2'b01: readable_since = end_addr;
        2'b10: begin
          m_readable_ranges.push_back('{rng_start: readable_since, rng_end: end_addr});
          readable_since = '1;
        end
        default: begin end
      endcase
      case ({old_writable, default_writable})
        2'b01: writable_since = end_addr;
        2'b10: begin
          m_writable_ranges.push_back('{rng_start: writable_since, rng_end: end_addr});
          writable_since = '1;
        end
        default: begin end
      endcase

      // Update the readable/writable state to match the gap we have just traversed and set end_addr
      // to be the end of the gap.
      old_readable = default_readable;
      old_writable = default_writable;
      end_addr = start_addr;
    end

    // At this point, readable_since/writable_since and old_readable/old_writable hold at the start
    // of the new resolved region. Update readable_since/writable_since and push items onto
    // m_readable_ranges/m_writable_ranges as we travel over the resolved region.
    case ({old_readable, new_readable})
      2'b01: readable_since = start_addr;
      2'b10: begin
        // end_addr gives the end of a range of readable addresses. Push the range into
        // m_readable_ranges
        m_readable_ranges.push_back('{rng_start: readable_since, rng_end: end_addr});
        readable_since = '1;
      end
      default: begin end
    endcase
    case ({old_writable, new_writable})
      2'b01: writable_since = start_addr;
      2'b10: begin
        // end_addr gives the end of a range of writable addresses. Push the range into
        // m_writable_ranges
        m_writable_ranges.push_back('{rng_start: writable_since, rng_end: end_addr});
        writable_since = '1;
      end
      default: begin end
    endcase

    end_addr = resolved.m_resolved[i].m_end_addr;

    // Clamp the end address of this resolved region to OtpStartAddr
    if (end_addr >= OtpStartAddr) end_addr = OtpStartAddr;
  end

  // Possibly complete a "last range". If readable_since / writable_since is less than end_addr,
  // this will already have started. If the default region is readable / writable, the last range
  // will include any gap at the end of the last resolved region.
  if (default_readable) begin
    if (readable_since == '1) readable_since = end_addr;

    if (readable_since < OtpStartAddr) begin
      m_readable_ranges.push_back('{rng_start: readable_since, rng_end: OtpStartAddr});
    end
  end else begin
    if (readable_since < end_addr) begin
      m_readable_ranges.push_back('{rng_start: readable_since, rng_end: end_addr});
    end
  end
  if (default_writable) begin
    if (writable_since == '1) writable_since = end_addr;

    if (writable_since < OtpStartAddr) begin
      m_writable_ranges.push_back('{rng_start: writable_since, rng_end: OtpStartAddr});
    end
  end else begin
    if (writable_since < end_addr) begin
      m_writable_ranges.push_back('{rng_start: writable_since, rng_end: end_addr});
    end
  end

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
    print_addr_range_queue(printer, "m_readable_ranges", m_readable_ranges);
    print_addr_range_queue(printer, "m_writable_ranges", m_writable_ranges);
  end

  printer.print_field_int("m_range_idx", m_range_idx, 32);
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

function void rram_ctrl_sw_vseq::print_addr_range_queue(uvm_printer  printer,
                                                        string       name,
                                                        addr_range_t ranges[$]);
  foreach (ranges[i]) begin
    printer.print_generic($sformatf("%0s[%0d]", name, i),
                          "addr_range_t",
                          $bits(addr_range_t),
                          $sformatf("{rng_start: 0x%0h, rng_end: 0x%0h}",
                                    ranges[i].rng_start, ranges[i].rng_end));
  end
endfunction

constraint rram_ctrl_sw_vseq::not_otp_c {
  if (m_partition == Data && !m_gen_error) {
    (m_addr + 4 * (1 + m_num)) <= OtpStartAddr;
  }
}

constraint rram_ctrl_sw_vseq::data_c {
  if (m_partition == Data) {
    if (!m_gen_error) {
      // We are not trying to generate an error.
      if (m_op == Rewrite) {
        // For Rewrite operations the ranges don't imply any constraint (but we want to constrain
        // m_range_idx to be zero).
        m_range_idx == 0;

        // There is no other constraint needed on the range: keeping in the bounds of the partition
        // is ensured by not_otp_c.
      } else if (m_op == Read) {
        // This is a Read. Pick the index of an addressable range and ensure that the operation only
        // touches addresses in that range
        m_range_idx < m_readable_ranges.size();

        m_readable_ranges[m_range_idx].rng_start <= m_addr;
        m_addr + 4 * (1 + m_num) <= m_readable_ranges[m_range_idx].rng_end;
      } else if (m_op == Write) {
        // This is a Write. Pick the index of an addressable range and ensure that the operation
        // only touches addresses in that range
        m_range_idx < m_writable_ranges.size();

        m_writable_ranges[m_range_idx].rng_start <= m_addr;
        m_addr + 4 * (1 + m_num) <= m_writable_ranges[m_range_idx].rng_end;
      }
    } else {
      // We are trying to generate an error

      // Constrain the address to make sure it fits in the partition itself (length TotalBytes)
      m_addr < rram_ctrl_pkg::TotalBytes;

      // Constrain m_range_idx=0 (because region ranges are not being used)
      m_range_idx == 0;

      if (m_op == Read) {
        // To generate an MP error with a Read operation, we need to make sure that it doesn't only
        // address data inside one of the readable ranges.
        foreach(m_readable_ranges[i]) {
          ((m_addr < m_readable_ranges[i].rng_start) ||
           (m_addr + 4 * (1 + m_num) > m_readable_ranges[i].rng_end));
        }
      } else if (m_op == Write) {
        // To generate an MP error with a Write operation, we need to make sure that it doesn't only
        // address data inside one of the writable ranges.
        foreach(m_writable_ranges[i]) {
          ((m_addr < m_writable_ranges[i].rng_start) ||
           (m_addr + 4 * (1 + m_num) > m_writable_ranges[i].rng_end));
        }
      }
    }
  } else {
    // In the info partition, constrain m_range_idx=0 (because region ranges are not being used)
    m_range_idx == 0;
  }
}

constraint rram_ctrl_sw_vseq::info_c {
  if (m_partition == Data) {
    m_page_idx == 0;
  } else {
    // Choose a valid page index
    m_page_idx < NumInfoPages;

    // The page must be enabled
    m_page_en[m_page_idx];

    // A Read operation needs the page to have rd_en true (if !m_gen_error) or false (else).
    (m_op == Read) -> (m_page_rd_en[m_page_idx] == !m_gen_error);
    // A Write operation needs the page to have wr_en true (if !m_gen_error) or false (else).
    (m_op == Write) -> (m_page_wr_en[m_page_idx] == !m_gen_error);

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

constraint rram_ctrl_sw_vseq::errors_need_rw_c {
  m_gen_error -> m_op != Rewrite;
}
