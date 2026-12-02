// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// A model of "resolved" regions, that can be extracted from the settings in the register model.
//
// For an example of when this might be relevant, suppose that:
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
// The queues each have m_count items and are indexed the same as each other. They are disjoint and
// are in ascending address order. In the example above, the variables would be:
//
//    m_count       = 3
//    m_mapping     = {1, 0, 1};
//    m_start_addrs = {0, 0x100, 0x200};
//    m_end_addrs   = {0x100, 0x200, 0x1000};

class resolved_regions extends uvm_object;
  `uvm_object_utils(resolved_regions)

  // The number of resolved regions. This is the length of the queues below
  int unsigned   m_count;

  // The index of the region to which a range of addresses maps. If m_mapping[i] is R then addresses
  // m_start_addrs[i] .. m_end_addrs[i]-1 all resolve to region R.
  int unsigned   m_mapping[$];

  // The first address in each resolved region
  uvm_reg_addr_t m_start_addrs[$];

  // The first address after each resolved region (if the region covers address 0..0xff, the end
  // address will be 0x100)
  uvm_reg_addr_t m_end_addrs[$];

  extern function new(string name="");
  extern virtual function void do_print(uvm_printer printer);

  extern function void build(rram_ctrl_core_reg_block ral);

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
  } rregion_start_t;

  // Queues of region edges and resolved region starts (need typedefs to allow functions to return
  // them)
  typedef region_edge_t   region_edge_queue[$];
  typedef rregion_start_t rregion_start_queue[$];

  // Return a queue of addresses with the "edges" of enabled regions, ordered by address (and with
  // no claim on ordering if multiple edges land at the same address)
  extern local function region_edge_queue get_enabled_region_edges(rram_ctrl_core_reg_block ral);

  // Resolve the queue of region edges in edge_queue into a queue of "resolved" regions, which each
  // have a start address and a bit-mask of enabled regions.
  //
  // Note that this will always return a queue with at least one start: the returned queue will end
  // with the start of a region with nothing enabled.
  extern local function rregion_start_queue resolve_region_edges(region_edge_queue edge_queue);

  // Return the lowest index of a region that is enabled.
  //
  // The enabled argument is assumed to be nonzero.
  extern local function int unsigned region_ffs(bit [NumRegions-1:0] enabled);
endclass

function resolved_regions::new(string name="");
  super.new(name);
endfunction

function void resolved_regions::do_print(uvm_printer printer);
  super.do_print(printer);

  printer.print_field_int("m_count", m_count, 32);
  for (int unsigned i = 0; i < m_count; i++) begin
    printer.print_field_int($sformatf("m_mapping[%0d]", i),
                            m_mapping[i],
                            32,
                            UVM_HEX);
    printer.print_field_int($sformatf("m_start_addrs[%0d]", i),
                            m_start_addrs[i],
                            $bits(uvm_reg_addr_t),
                            UVM_HEX);
    printer.print_field_int($sformatf("m_end_addrs[%0d]", i),
                            m_end_addrs[i],
                            $bits(uvm_reg_addr_t),
                            UVM_HEX);
  end
endfunction

function void resolved_regions::build(rram_ctrl_core_reg_block ral);
  // A queue of edges of regions, sorted by address.
  region_edge_queue edge_queue = get_enabled_region_edges(ral);

  // Get a queue of starts of resolved regions, sorted by address
  rregion_start_queue starts = resolve_region_edges(edge_queue);

  // "Integrate", defining regions between the resolved region edges
  m_count = 0;
  m_start_addrs.delete();
  m_end_addrs.delete();
  m_mapping.delete();
  for (int unsigned i = 0; i < starts.size() - 1; i++) begin
    if (starts[i].enabled_regions) begin
      m_count++;
      m_start_addrs.push_back(starts[i].addr);
      m_end_addrs.push_back(starts[i + 1].addr);
      m_mapping.push_back(region_ffs(starts[i].enabled_regions));
    end
  end
endfunction

function resolved_regions::region_edge_queue
  resolved_regions::get_enabled_region_edges(rram_ctrl_core_reg_block ral);

  import rram_ctrl_reg_pkg::BytesPerPage;

  region_edge_t ret[$];

  for (int unsigned i = 0; i < NumRegions; i++) begin
    bit enabled = (ral.mp_region_cfg[i].en.get_mirrored_value() == MuBi4True);
    uvm_reg_addr_t byte_size = (ral.mp_region[i].size.get_mirrored_value() + 1) * BytesPerPage;

    if (enabled && byte_size > 0) begin
      uvm_reg_addr_t lo_addr   = ral.mp_region[i].base.get_mirrored_value() * BytesPerPage;
      uvm_reg_addr_t hi_addr   = lo_addr + byte_size;

      ret.push_back('{addr: lo_addr, is_start: 1, region_idx: i});
      ret.push_back('{addr: hi_addr, is_start: 0, region_idx: i});
    end
  end

  ret.sort(r) with (r.addr);
  return ret;
endfunction

function resolved_regions::rregion_start_queue
  resolved_regions::resolve_region_edges(region_edge_queue edge_queue);

  rregion_start_queue  ret;
  bit [NumRegions-1:0] enabled;
  uvm_reg_addr_t       cur_addr = '1;

  foreach (edge_queue[i]) begin
    if (edge_queue[i].addr == cur_addr) begin
      enabled[edge_queue[i].region_idx] = edge_queue[i].is_start;
    end else begin
      // This edge is the first at a new address. If cur_addr is less than that address, we have
      // finished resolving the regions that started applying at cur_addr.
      if (cur_addr < edge_queue[i].addr) begin
        ret.push_back('{addr: cur_addr, enabled_regions: enabled});
      end

      cur_addr = edge_queue[i].addr;
      enabled[edge_queue[i].region_idx] = edge_queue[i].is_start;
    end
  end

  ret.push_back('{addr: cur_addr, enabled_regions: enabled});

  return ret;
endfunction

function int unsigned resolved_regions::region_ffs(bit [NumRegions-1:0] enabled);
  for (int unsigned i = 0; i < NumRegions; i++) begin
    if (enabled[i]) return i;
  end
  `uvm_fatal("none_set", "None of the bits in enabled are set.")
endfunction
