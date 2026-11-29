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

  // Information about the various configured regions. These give the byte address and length, then
  // whether the region is enabled and whether it allows reads.
  //
  // These values are copied from predicted register contents in pre_randomize(). Note that the
  // actual behaviour of the regions is more complicated (because overlapping regions can yield more
  // resolved regions). See the next block of variables for the model.
  local uvm_reg_addr_t [NumRegions-1:0] m_region_start_addrs;
  local uvm_reg_addr_t [NumRegions-1:0] m_region_byte_sizes;
  local bit [NumRegions-1:0]            m_region_en;
  local bit [NumRegions-1:0]            m_region_rd_en;
  local bit                             m_default_region_rd_en;

  // These values describe the "resolved regions" that result from the enabled regions copied from
  // the register configuration.
  //
  // For an example of what might happen, suppose that:
  //    - Regions 0 and 1 are enabled.
  //    - Region 1 is addresses 0 ... 0xfff
  //    - Region 0 is addresses 0x100 .. 0x200
  //
  // Because 0 < 1, region 0 will take precedence when both apply and there will be three "resolved
  // regions":
  //
  //    - Addresses 0 .. 0xff behave like region 1
  //    - Addresses 0x100 .. 0x1ff behave like region 0
  //    - Addresses 0x200 .. 0xfff behave like region 1
  //
  // The queues below each have m_num_resolved_regions items and are indexed the same as each other.
  // They are disjoint and are in ascending address order. In the example above, they would be:
  //
  //    m_num_resolved_regions = 3
  //    m_resolved_mapping     = {1, 0, 1};
  //    m_resolved_start_addrs = {0, 0x100, 0x200};
  //    m_resolved_end_addrs   = {0x100, 0x200, 0x1000};
  local int unsigned   m_num_resolved_regions;
  local int unsigned   m_resolved_mapping[$];
  local uvm_reg_addr_t m_resolved_start_addrs[$];
  local uvm_reg_addr_t m_resolved_end_addrs[$];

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

  // Utility structure used in some local functions below
  //
  // This describes an address that's one end of an enabled region. If is_start is true, this is the
  // first address inside the region. If is_start is false, this is the first address above the
  // region.
  typedef struct {
    uvm_reg_addr_t addr;
    bit            is_start;
    int unsigned   region_idx;
  } region_edge_t;

  // Utility structure used in some local functions below
  //
  // This describes the first address of a section of addresses where a particular set of regions
  // are enabled.
  typedef struct {
    uvm_reg_addr_t       addr;
    bit [NumRegions-1:0] enabled_regions;
  } resolved_region_start_t;

  // Queues of region edges and resolved region starts (need typedefs to allow functions to return
  // them)
  typedef region_edge_t           region_edge_queue[$];
  typedef resolved_region_start_t resolved_region_start_queue[$];

  // Return a queue of addresses with the "edges" of enabled regions, ordered by address (and with
  // no claim on ordering if multiple edges land at the same address)
  extern local function region_edge_queue get_enabled_region_edges();

  // Resolve the queue of region edges in edge_queue into a queue of "resolved" regions, which each
  // have a start address and a bit-mask of enabled regions.
  //
  // Note that this will always return a queue with at least one start: the returned queue will end
  // with the start of a region with nothing enabled.
  extern local function resolved_region_start_queue
    resolve_region_edges(region_edge_queue edge_queue);

  // Return the lowest index of a region that is enabled.
  //
  // The enabled argument is assumed to be nonzero.
  extern local function int unsigned region_ffs(bit [NumRegions-1:0] enabled);

  // Check that there is at least one access that will allow a host access that doesn't return an
  // error.
  //
  // This is called by pre_randomize after it has filled in the resolved regions variables
  // (m_num_resolved_regions, m_resolved_start_addrs, m_resolved_end_addrs and m_resolved_mapping)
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
endfunction

function void rram_ctrl_host_vseq::pre_randomize();
  import rram_ctrl_reg_pkg::BytesPerPage;

  region_edge_queue           edge_queue;
  resolved_region_start_queue resolved_start_queue;

  if (m_ral == null) begin
    `uvm_fatal("no_ral", "Register model not set.")
  end

  // Copy region information directly from the register configuration
  for (int unsigned i = 0; i < NumRegions; i++) begin
    m_region_start_addrs[i] = m_ral.mp_region[i].base.get_mirrored_value() * BytesPerPage;
    m_region_byte_sizes[i] = (m_ral.mp_region[i].size.get_mirrored_value() + 1) * BytesPerPage;
    m_region_en[i] = (m_ral.mp_region_cfg[i].en.get_mirrored_value() == MuBi4True);
    m_region_rd_en[i] = (m_ral.mp_region_cfg[i].rd_en.get_mirrored_value() == MuBi4True);
  end
  m_default_region_rd_en = (m_ral.default_region.rd_en.get_mirrored_value() == MuBi4True);

  // Get a queue of edges of regions, sorted by address.
  edge_queue = get_enabled_region_edges();

  // Get a queue of starts of resolved regions, sorted by address
  resolved_start_queue = resolve_region_edges(edge_queue);

  // "Integrate", defining regions between the resolved region edges
  m_num_resolved_regions = 0;
  m_resolved_start_addrs.delete();
  m_resolved_end_addrs.delete();
  m_resolved_mapping.delete();
  for (int unsigned i = 0; i < resolved_start_queue.size() - 1; i++) begin
    if (resolved_start_queue[i].enabled_regions) begin
      m_num_resolved_regions++;
      m_resolved_start_addrs.push_back(resolved_start_queue[i].addr);
      m_resolved_end_addrs.push_back(resolved_start_queue[i + 1].addr);
      m_resolved_mapping.push_back(region_ffs(resolved_start_queue[i].enabled_regions));
    end
  end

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
    for (int unsigned i = 0; i < NumRegions; i++) begin
      printer.print_field_int($sformatf("m_region_start_addrs[%0d]", i),
                              m_region_start_addrs[i],
                              $bits(uvm_reg_addr_t),
                              UVM_HEX);
    end
    for (int unsigned i = 0; i < NumRegions; i++) begin
      printer.print_field_int($sformatf("m_region_byte_sizes[%0d]", i),
                              m_region_byte_sizes[i],
                              $bits(uvm_reg_addr_t),
                              UVM_HEX);
    end
    printer.print_field("m_region_en", m_region_en, NumRegions, UVM_BIN);
    printer.print_field("m_region_rd_en", m_region_rd_en, NumRegions, UVM_BIN);
    printer.print_field("m_default_region_rd_en", m_default_region_rd_en, 1, UVM_BIN);

    printer.print_field_int("m_num_resolved_regions", m_num_resolved_regions, 32);
    for (int unsigned i = 0; i < m_num_resolved_regions; i++) begin
      printer.print_field_int($sformatf("m_resolved_mapping[%0d]", i),
                              m_resolved_mapping[i],
                              32,
                              UVM_DEC);
      printer.print_field_int($sformatf("m_resolved_start_addrs[%0d]", i),
                              m_resolved_start_addrs[i],
                              $bits(uvm_reg_addr_t),
                              UVM_HEX);
      printer.print_field_int($sformatf("m_resolved_end_addrs[%0d]", i),
                              m_resolved_end_addrs[i],
                              $bits(uvm_reg_addr_t),
                              UVM_HEX);
    end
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

function rram_ctrl_host_vseq::region_edge_queue rram_ctrl_host_vseq::get_enabled_region_edges();
  region_edge_t ret[$];

  for (int unsigned i = 0; i < NumRegions; i++) begin
    if (m_region_en[i] && m_region_byte_sizes[i]) begin
      uvm_reg_addr_t lo_addr = m_region_start_addrs[i];
      uvm_reg_addr_t hi_addr = lo_addr + m_region_byte_sizes[i];

      ret.push_back('{addr: lo_addr, is_start: 1, region_idx: i});
      ret.push_back('{addr: hi_addr, is_start: 0, region_idx: i});
    end
  end

  ret.sort(r) with (r.addr);
  return ret;
endfunction

function rram_ctrl_host_vseq::resolved_region_start_queue
  rram_ctrl_host_vseq::resolve_region_edges(region_edge_queue edge_queue);

  resolved_region_start_queue ret;
  bit [NumRegions-1:0]        enabled;
  uvm_reg_addr_t              cur_addr = '1;

  foreach (edge_queue[i]) begin
    if (edge_queue[i].addr == cur_addr) begin
      enabled[edge_queue[i].region_idx] = edge_queue[i].is_start;
    end else begin
      // This edge is the first at a new address. If i > 0, the previous items were being collected
      // at cur_addr. Now that we've moved on, report the change to enabled regions that happened at
      // cur_addr.
      if (i > 0) begin
        ret.push_back('{addr: cur_addr, enabled_regions: enabled});
      end

      cur_addr = edge_queue[i].addr;
      enabled[edge_queue[i].region_idx] = edge_queue[i].is_start;
    end
  end

  ret.push_back('{addr: cur_addr, enabled_regions: enabled});

  return ret;
endfunction

function int unsigned rram_ctrl_host_vseq::region_ffs(bit [NumRegions-1:0] enabled);
  for (int unsigned i = 0; i < NumRegions; i++) begin
    if (enabled[i]) return i;
  end
  `uvm_fatal("none_set", "None of the bits in enabled are set.")
  return 0;
endfunction

function void rram_ctrl_host_vseq::check_readable();
  uvm_reg_addr_t first_otp_addr = OtpStartPage * rram_ctrl_reg_pkg::BytesPerPage;

  // Are there any resolved regions allowing reads that are enabled and contain addresses strictly
  // before the start of the OTP region? If so, there's a way to do a valid access.
  for (int unsigned i = 0; i < m_num_resolved_regions; i++) begin
    int unsigned idx = m_resolved_mapping[i];
    if (m_region_rd_en[idx] && m_resolved_start_addrs[i] < first_otp_addr) return;
  end

  // If we get here then there aren't any enabled regions that would allow a host read. But maybe
  // there's a gap in the enabled regions and the default region allows read accesses?
  if (m_default_region_rd_en) begin
    // If there aren't any regions enabled, the whole data partition up to the start of the OTP
    // region is such a gap!
    if (!m_num_resolved_regions) return;

    // If the first enabled region starts at a positive address, there's a gap beforehand.
    if (m_resolved_start_addrs[0] > 0) return;

    for (int i = 1; i < m_num_resolved_regions; i++) begin
      // The gap after resolved region i-1 starts at address m_resolved_end_addrs[i-1]. If that is
      // strictly less than both m_resolved_start_addrs[i] and first_otp_addr, that gives an address
      // that can be read.
      if (m_resolved_end_addrs[i-1] < m_resolved_start_addrs[i] &&
          m_resolved_end_addrs[i-1] < first_otp_addr) begin
        return;
      end
    end

    // If we get here, the enabled regions were a contiguous block of addresses starting at zero.
    // But maybe there's a gap above the last resolved region before the start of the OTP region.
    if (m_resolved_end_addrs[m_num_resolved_regions-1] < first_otp_addr) return;
  end

  // Note that this doesn't need to fatal. The sequence will still work but m_error will be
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
      foreach (m_resolved_start_addrs[i]) {
        // The access must start after the top of the resolved region, or the top byte of the access
        // must be before the start of the resolved region.
        ((m_resolved_end_addrs[i] <= m_addr) ||
         (m_addr + (1 << m_size) <= (m_resolved_start_addrs[i])));
      }
      m_resolved_region_idx == 0;
    } else {
      // Choose a valid index for a resolved region.
      m_resolved_region_idx < m_num_resolved_regions;

      // The constraints below only make sense if m_num_resolved_regions is positive (because
      // otherwise the previous constraint wouldn't be satisfiable). Qualify them with
      // m_num_resolved_regions > 0 to make sure they don't look like they are addressing elements
      // of empty queues.
      if (m_num_resolved_regions > 0) {

        // Access to the region will cause an error if the targeted region's m_region_rd_en is
        // false. Make sure this matches m_error.
        m_error == !m_region_rd_en[m_resolved_mapping[m_resolved_region_idx]];

        // The address must be at least equal to the start of the resolved region
        m_resolved_start_addrs[m_resolved_region_idx] <= m_addr;

        // The highest byte in the access must be before the end of the resolved region. This byte
        // has address m_addr + (1 << m_size) - 1.
        m_addr + (1 << m_size) - 1 < m_resolved_end_addrs[m_resolved_region_idx];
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
