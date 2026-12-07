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
// The resolved regions in m_resolved are disjoint and are in ascending address order. In the
// example above, there would be three resolved regions, with variables as follows:
//
//    resolved[0]: '{m_region: 1, m_start_addr: 'h0,   m_end_addr: 'h100}
//    resolved[1]: '{m_region: 0, m_start_addr: 'h100, m_end_addr: 'h200}
//    resolved[2]: '{m_region: 1, m_start_addr: 'h200, m_end_addr: 'h1000}

class resolved_regions extends uvm_object;
  `uvm_object_utils(resolved_regions)

  // A queue of resolved regions, constructed in build().
  //
  // This queue should be considered read-only, but is publicly visible so that it can be used in
  // constraints.
  resolved_region m_resolved[$];

  extern function new(string name="");
  extern virtual function void do_print(uvm_printer printer);

  // Read region configurations from ral and construct m_resolved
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
  foreach (m_resolved[i]) begin
    printer.print_object($sformatf("m_resolved[%0d]", i), m_resolved[i]);
  end
endfunction

function void resolved_regions::build(rram_ctrl_core_reg_block ral);
  // A queue of edges of regions, sorted by address.
  region_edge_queue edge_queue = get_enabled_region_edges(ral);

  // Get a queue of starts of resolved regions, sorted by address
  rregion_start_queue starts = resolve_region_edges(edge_queue);

  // "Integrate", defining regions between the resolved region edges
  m_resolved.delete();
  for (int unsigned i = 0; i < starts.size() - 1; i++) begin
    if (starts[i].enabled_regions) begin
      string          name = $sformatf("m_resolved[%0d]", m_resolved.size());
      resolved_region res = resolved_region::type_id::create(name);

      res.m_start_addr = starts[i].addr;
      res.m_end_addr   = starts[i + 1].addr;
      res.m_region     = region_ffs(starts[i].enabled_regions);

      m_resolved.push_back(res);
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

function int unsigned resolved_regions::region_ffs(bit [NumRegions-1:0] enabled);
  for (int unsigned i = 0; i < NumRegions; i++) begin
    if (enabled[i]) return i;
  end
  `uvm_fatal("none_set", "None of the bits in enabled are set.")
  return 0;
endfunction
