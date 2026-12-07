// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// A virtual sequence that performs a single "host" operation (using the host_tl ports)
//
// TODO(#32724): Teach this sequence to handle emulated info windows.
//     This sequence currently assumes that there are no enabled emulated info windows (which would
//     block host_tl access). If we wish to use this sequence when there are some emulated info
//     windows, we'll have to constrain things to ensure there are still readable addresses and will
//     have to teach this sequence to avoid the emulated info windows.

class rram_ctrl_host_vseq extends uvm_sequence;
  `uvm_object_utils(rram_ctrl_host_vseq)

  // If true, the access is one that will be rejected by the host (because it lies in a disallowed
  // region)
  //
  // This variable has no weighting in this class, so users randomising this will probably want to
  // constrain it or use a dist constraint to control the fraction of errors.
  rand bit m_error;

  // True if this should be a fetch (rather than a data read).
  //
  // Note: This might need to be constrained to be false when randomising the sequence unless we
  // know that the EXEC register holds the special value that allows fetches.
  rand bit m_fetch;

  // The byte address of the read, relative to the start of the data partition
  rand uvm_reg_addr_t m_addr;

  // The size used for the transaction (this translates to the SIZE value on the A and D TileLink
  // channels, which is the base-2 logarithm of the size in bytes).
  rand int unsigned m_size;

  // The index of the resolved region being addressed. If the stimulus will use the default region
  // instead, this index is constrained to zero.
  rand int unsigned m_resolved_region_idx;

  // If this is set, the host_tl access should target an address that is not in any defined region,
  // so permissions are based on DEFAULT_REGION.
  rand bit m_use_default_region;

  // If this is set, the host_tl access should target an address that lies in the OTP pages. This
  // implies m_error is true (because accessing an OTP page will cause an error)
  rand bit m_target_otp;

  // The RRAM register block. Set this by calling set_ral() before randomising the sequence.
  local rram_ctrl_core_reg_block m_ral;

  // The base address of the host_tl interface on the bus. Set this by calling set_host_base_addr()
  // before randomising the sequence.
  local uvm_reg_addr_t m_host_base_addr;

  // The sequencer for the host interface's tl_agent. Set this by calling set_host_sequencer()
  // before starting the sequence.
  local tl_sequencer m_host_sequencer;

  // Information about which MP regions are configured to allow reads
  local bit [NumRegions-1:0] m_region_rd_en;

  // Does the default region allow reads?
  local bit                  m_default_region_rd_en;

  // These values describe the "resolved regions" that result from the enabled regions copied from
  // the register configuration. Computed in pre_randomize.
  local resolved_regions m_resolved_regions;

  extern function new(string name="");
  extern function void pre_randomize();

  extern virtual function void do_print(uvm_printer printer);
  extern task pre_start();
  extern task body();

  // Set the register block (from which the sequence will get configuration information). Call this
  // before randomising the sequence.
  extern function void set_ral(rram_ctrl_core_reg_block ral);

  // Set the base address for the host_tl interface on the bus. Call this before randomising the
  // sequence.
  extern function void set_host_base_addr(uvm_reg_addr_t base_addr);

  // Set the sequencer for the host_tl interface's tl_agent. Call this before starting the sequence.
  extern function void set_host_sequencer(tl_sequencer sequencer);

  // Check that there is at least one access that will allow a host access that doesn't return an
  // error.
  //
  // This is called by pre_randomize after it has built m_resolved_regions.
  extern local function void check_readable();

  // Constrain the address targeted by the access
  //
  // If m_use_default_region is true, the access must not overlap with any enabled region. If not,
  // this constraint also helps select m_resolved_region_idx. The access must lie entirely in that
  // resolved region.
  //
  // If avoiding errors, the selected region or default region must allow reads. If not, this is not
  // a requirement.
  //
  // If avoiding errors, the whole access must be below the start of OTP pages.
  extern constraint addr_c;

  // Constrain the requested size to be valid (8, 16 or 32 bits) and constrain the address to be
  // naturally aligned for the size.
  extern constraint size_c;
endclass

function rram_ctrl_host_vseq::new(string name="");
  super.new(name);
  m_resolved_regions = resolved_regions::type_id::create("m_resolved_regions");
endfunction

function void rram_ctrl_host_vseq::pre_randomize();
  if (m_ral == null) begin
    `uvm_fatal("no_ral", "Register model not set.")
  end

  m_resolved_regions.build(m_ral);

  // Which regions are readable? Copy region information from the register configuration
  for (int unsigned i = 0; i < NumRegions; i++) begin
    m_region_rd_en[i] = (m_ral.mp_region_cfg[i].rd_en.get_mirrored_value() == MuBi4True);
  end
  m_default_region_rd_en = (m_ral.default_region.rd_en.get_mirrored_value() == MuBi4True);

  // Check that there is at least one address that can be read
  check_readable();
endfunction

function void rram_ctrl_host_vseq::do_print(uvm_printer printer);
  super.do_print(printer);

  printer.print_field_int("m_fetch", m_fetch, 1);
  printer.print_field_int("m_addr", m_addr, $bits(m_addr), UVM_HEX);
  printer.print_field_int("m_size", m_size, $bits(m_size));
  printer.print_field_int("m_host_base_addr", m_host_base_addr, $bits(m_host_base_addr), UVM_HEX);
  printer.print_field_int("m_resolved_region_idx", m_resolved_region_idx, 32);
  printer.print_field_int("m_use_default_region", m_use_default_region, 1);
  printer.print_field_int("m_target_otp", m_target_otp, 1);

  // Only print out the configuration inferred from registers under UVM_FULL
  if (uvm_report_enabled(UVM_FULL, UVM_INFO, "config")) begin
    printer.print_field("m_region_rd_en", m_region_rd_en, NumRegions, UVM_BIN);
    printer.print_field("m_default_region_rd_en", m_default_region_rd_en, 1, UVM_BIN);
    printer.print_object("m_resolved_regions", m_resolved_regions);
  end
endfunction

task rram_ctrl_host_vseq::pre_start();
  if (m_host_sequencer == null) `uvm_fatal("no_sqr", "No sequencer for host_tl interface.")
  super.pre_start();
endtask

task rram_ctrl_host_vseq::body();
  cip_tl_host_single_seq seq = cip_tl_host_single_seq::type_id::create("seq");

  if (!seq.randomize() with {
        write == 0;
        mask == ((1 << (1 << local::m_size)) - 1) << local::m_addr[1:0];
        addr == local::m_addr + local::m_host_base_addr;
        size == local::m_size;
        instr_type == (local::m_fetch ? MuBi4True : MuBi4False);
      }) begin
    `uvm_fatal("rand_failed", "Failed to randomize TL sequence item.")
  end

  // Make sure the item from the sequence obeys the address alignment and size that we have chosen
  seq.control_addr_alignment = 1;
  seq.control_rand_size      = 1;

  seq.start(m_host_sequencer);
endtask

function void rram_ctrl_host_vseq::set_ral(rram_ctrl_core_reg_block ral);
  m_ral = ral;
endfunction

function void rram_ctrl_host_vseq::set_host_base_addr(uvm_reg_addr_t base_addr);
  m_host_base_addr = base_addr;
endfunction

function void rram_ctrl_host_vseq::set_host_sequencer(tl_sequencer sequencer);
  m_host_sequencer = sequencer;
endfunction

function void rram_ctrl_host_vseq::check_readable();
  uvm_reg_addr_t first_otp_addr = OtpStartPage * rram_ctrl_reg_pkg::BytesPerPage;

  // Are there any resolved regions allowing reads that are enabled and contain addresses strictly
  // before the start of the OTP region? If so, there's a way to do a valid access.
  foreach (m_resolved_regions.m_resolved[i]) begin
    int unsigned   region_idx = m_resolved_regions.m_resolved[i].m_region;
    uvm_reg_addr_t start_addr = m_resolved_regions.m_resolved[i].m_start_addr;

    if (m_region_rd_en[region_idx] && start_addr < first_otp_addr) return;
  end

  // If we get here then there aren't any enabled regions that would allow a host read. But maybe
  // there's a gap in the enabled regions and the default region allows read accesses?
  if (m_default_region_rd_en) begin
    resolved_region prev, cur;

    // If there aren't any regions enabled, the whole data partition up to the start of the OTP
    // region is such a gap!
    if (!m_resolved_regions.m_resolved.size()) return;

    // If the first enabled region starts at a positive address, there's a gap beforehand.
    cur = m_resolved_regions.m_resolved[0];
    if (cur.m_start_addr > 0) return;

    for (int i = 1; i < m_resolved_regions.m_resolved.size(); i++) begin
      // The gap after resolved region i-1 starts at address m_resolved[i-1].m_end_addr. If that is
      // strictly less than both m_resolved[i].m_start_addr and first_otp_addr, this gives an
      // address that can be read.
      prev = cur;
      cur =  m_resolved_regions.m_resolved[i];

      if (prev.m_end_addr < cur.m_start_addr && prev.m_end_addr < first_otp_addr) begin
        return;
      end
    end

    // If we get here, the enabled regions were a contiguous block of addresses starting at zero.
    // But maybe there's a gap above the last resolved region before the start of the OTP region.
    if (cur.m_end_addr < first_otp_addr) return;
  end

  // Note that this doesn't need to be fatal. The sequence will still work but m_error will be
  // constrained to 1, which isn't really the design in this environment.
  `uvm_error("no_valid_access",
             {"There are no enabled regions that allow reads and the default region ",
              "is either hidden by enabled regions or doesn't allow reads either."})
endfunction

constraint rram_ctrl_host_vseq::addr_c {
  // Whether or not we want an error, the base of the access must actually start somewhere in the
  // data partition, so m_addr must be less than rram_ctrl_pkg::TotalBytes (the size of the data
  // partition in bytes)
  m_addr < rram_ctrl_pkg::TotalBytes;

  if (m_target_otp) {
    // An access that touches the OTP region should start from its lowest address or higher (we
    // can't overlap the edge because accesses are naturally aligned)
    m_addr >= OtpStartPage * rram_ctrl_reg_pkg::BytesPerPage;

    // If targeting the OTP region, there will always be an error
    m_error;

    // Constrain m_use_default_region and m_resolved_region_idx in this case (they have no effect,
    // so we can avoid the state space)
    m_use_default_region;
    m_resolved_region_idx == 0;

  } else {
    // The access is not targeting the OTP region, so the top of the access must be below the start
    // of the OTP pages.
    m_addr < OtpStartPage * rram_ctrl_reg_pkg::BytesPerPage;
    1 << m_size <= OtpStartPage * rram_ctrl_reg_pkg::BytesPerPage - m_addr;

    // Using the default region will cause an error if m_default_region_rd_en is false. Only allow
    // m_use_default_region if this matches m_error.
    m_use_default_region -> (m_error == !m_default_region_rd_en);

    if (m_use_default_region) {
      foreach (m_resolved_regions.m_resolved[i]) {
        // The access must start after the top of the resolved region, or the top byte of the access
        // must be before the start of the resolved region.
        ((m_resolved_regions.m_resolved[i].m_end_addr <= m_addr) ||
         (m_addr + (1 << m_size) <= (m_resolved_regions.m_resolved[i].m_start_addr)));
      }
      m_resolved_region_idx == 0;
    } else {
      // Choose a valid index for a resolved region.
      m_resolved_region_idx < m_resolved_regions.m_resolved.size();

      // The constraints below only make sense if there is at least one resolved region (because
      // otherwise the previous constraint wouldn't be satisfiable). Qualify them with
      // m_resolved_regions.m_resolved.size() > 0 to make sure they don't look like they are
      // addressing elements of empty queues.
      if (m_resolved_regions.m_resolved.size() > 0) {

        // Access to the region will cause an error if the targeted region's m_region_rd_en is
        // false. Make sure this matches m_error.
        m_error == !m_region_rd_en[m_resolved_regions.m_resolved[m_resolved_region_idx].m_region];

        // The address must be at least equal to the start of the resolved region
        m_resolved_regions.m_resolved[m_resolved_region_idx].m_start_addr <= m_addr;

        // The highest byte in the access must be before the end of the resolved region. This byte
        // has address m_addr + (1 << m_size) - 1.
        (m_addr +
         (1 << m_size) - 1) < m_resolved_regions.m_resolved[m_resolved_region_idx].m_end_addr;
      }
    }
  }
}

constraint rram_ctrl_host_vseq::size_c {
  // The size must be at most 2 (a 32-bit access)
  m_size <= 2;

  // The address must be naturally aligned for m_size, so its bottom m_size bits must all be zero.
  ~|(m_addr & ((1 << m_size) - 1));
}
