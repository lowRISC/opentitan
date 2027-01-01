// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

  // The address map the DUT is built with (tb.sv). The feature tests use a small one (build mode
  // cms_map) because they fill and sweep whole regions; otherwise the DUT's Earl Grey 2 defaults.
`ifdef CHERIOT_MEM_SYS_CMS_MAP
  parameter bit [31:0] MainSramBase = 32'h1000_0000;
  parameter bit [31:0] MainSramTop  = 32'h1000_4000;  // 16 KiB
  parameter bit [31:0] NvmBase      = 32'h3000_0000;
  parameter bit [31:0] NvmTop       = 32'h3000_2000;  // 8 KiB
`else
  parameter bit [31:0] MainSramBase = 32'h1000_0000;
  parameter bit [31:0] MainSramTop  = 32'h1003_0000;  // 192 KiB
  parameter bit [31:0] NvmBase      = 32'h3000_0000;
  parameter bit [31:0] NvmTop       = 32'h3020_0000;  // 2 MiB
`endif
  parameter bit [31:0] MetaBase     = 32'h1100_0000;

  parameter int unsigned SramBytes = MainSramTop - MainSramBase;
  parameter int unsigned NvmBytes  = NvmTop - NvmBase;
  parameter int unsigned SramCaps  = SramBytes / 8;
  parameter int unsigned NvmCaps   = NvmBytes / 8;

  // The meta SRAM (theory_of_operation.md, "Meta SRAM Address Map"): the revocation bitmap, the
  // NVM's tags, the SRAM's tags; one bit per 8-byte granule.
  parameter int unsigned RevbmBytes      = SramBytes / 64;
  parameter bit [31:0]   MetaRevbmBase   = MetaBase;
  parameter bit [31:0]   MetaNvmTagBase  = MetaRevbmBase + RevbmBytes;
  parameter bit [31:0]   MetaSramTagBase = MetaNvmTagBase + NvmBytes / 64;
  parameter bit [31:0]   MetaTop         = MetaSramTagBase + SramBytes / 64;

  // Untagged memory behind the crossbar (a peripheral window); its top answers with d_error.
  parameter bit [31:0] UntaggedBase = 32'h2000_0000;
  parameter bit [31:0] UntaggedTop  = 32'h2000_1000;
  parameter bit [31:0] DataErrBase  = 32'h2000_0f00;

  // TBRE_STATUS fields
  parameter int unsigned StatusBusy     = 0;
  parameter int unsigned StatusStartErr = 8;
  parameter int unsigned StatusSweepErr = 9;

  // Compressed permissions of a capability (CHERIoT ISA)
  parameter bit [5:0] PermsMemRw   = 6'b011111;  // memory, read-write
  parameter bit [5:0] PermsMemRo   = 6'b010110;  // memory, read-only
  parameter bit [5:0] PermsExec    = 6'b001111;  // executable
  parameter bit [5:0] PermsSealing = 6'b000111;  // sealing: never revoked
  parameter bit [5:0] PermsNone    = 6'b000000;

  // types

  // A fault the memory devices inject (cheriot_mem_sys_mem_device_seq::inject).
  typedef enum int {InjErr, InjRspIntg, InjDataIntg} inj_kind_e;
  // Which requests an injection matches.
  typedef enum int {InjAny, InjReads, InjWrites} inj_dir_e;

  // Where a core access goes.
  typedef enum int {RegionSram, RegionNvm, RegionUntagged, RegionError, RegionOther} region_e;

  // The two revocation bitmap ports: the software window (revbm_tl_d) and the core's TRVK port
  // (corerevbm_tl).
  typedef enum bit {WindowPort = 1'b0, CorePort = 1'b1} bitmap_port_e;

  // The checker faults the must-fail twins plant (+cheriot_mem_sys_corrupt=<name>, the enum name
  // without "Corrupt" in lower case with underscores; cheriot_mem_sys_env_cfg::corrupt_check).
  // Each one breaks one comparison, which must then fail.
  typedef enum int {
    CorruptNone,
    CorruptData,         // a core read's data
    CorruptLoadTag,      // a core read's tag
    CorruptStickyTag,    // the tag of a capability's W1 read
    CorruptErr,          // a bitmap response's d_error
    CorruptRevbm,        // a bitmap read's data
    CorruptEpoch,        // a TBRE_EPOCH read
    CorruptSweep,        // a meta SRAM tag word after a sweep
    CorruptRace,         // a meta SRAM tag word after a store-during-sweep race
    CorruptLatency,      // the latency test's own check
    CorruptTrvk,         // the TRVK fault test's control sweep
    CorruptBackpressure, // the TRVK back-pressure test's own check
    CorruptForward       // the request forwarded to the crossbar for a core write
  } corrupt_kind_e;

  // functions

  function automatic region_e region_of(bit [31:0] addr);
    if (addr >= MainSramBase && addr < MainSramTop)  return RegionSram;
    if (addr >= NvmBase && addr < NvmTop)            return RegionNvm;
    if (addr >= DataErrBase && addr < UntaggedTop)   return RegionError;
    if (addr >= UntaggedBase && addr < DataErrBase)  return RegionUntagged;
    return RegionOther;
  endfunction

  function automatic bit in_nvm(bit [31:0] addr);
    return addr >= NvmBase && addr < NvmTop;
  endfunction

  function automatic bit [31:0] granule_of(bit [31:0] addr);
    return {addr[31:3], 3'b000};
  endfunction

  // The meta SRAM word that holds the tag of the granule at `addr`.
  function automatic bit [31:0] tag_word_addr(bit [31:0] addr);
    if (in_nvm(addr)) return MetaNvmTagBase + ((addr - NvmBase) >> 8) * 4;
    return MetaSramTagBase + ((addr - MainSramBase) >> 8) * 4;
  endfunction

  // The revocation bit of a capability base: bit b covers the heap granule MainSramBase + 8 * b.
  // A base outside the bitmap has none.
  function automatic bit revbm_index(bit [31:0] base, output int unsigned bit_idx);
    bit_idx = (base - MainSramBase) >> 3;
    return base >= MainSramBase && bit_idx < RevbmBytes * 8;
  endfunction

  // A capability in memory (CHERIoT ISA): word 0 is the address; word 1 is
  // [31] reserved, [30:25] permissions, [24:22] otype, [21:18] exponent (15 means 24),
  // [17:9] top, [8:0] base.
  function automatic int unsigned cap_exp(bit [31:0] w1);
    return (w1[21:18] == 4'hf) ? 24 : int'(w1[21:18]);
  endfunction

  // The base a capability decodes to: its 2^(E+9) block is the address's, or the one below when
  // the address's middle bits are under the base field.
  function automatic bit [31:0] cap_base(bit [31:0] w0, bit [31:0] w1);
    longint unsigned e    = cap_exp(w1);
    longint unsigned b    = w1[8:0];
    longint unsigned top  = 64'(w0) >> (e + 9);
    if (((64'(w0) >> e) & 64'h1ff) < b) top--;
    return 32'((top << (e + 9)) + (b << e));
  endfunction

  // Whether a TL-UL request's command integrity is right (as tlul_pkg computes it).
  function automatic bit tl_a_cmd_intg_ok(tl_seq_item it);
    tlul_pkg::tl_h2d_t    h2d = '0;
    tlul_pkg::tl_a_user_t u   = it.a_user;
    h2d.a_opcode  = tlul_pkg::tl_a_op_e'(it.a_opcode);
    h2d.a_address = it.a_addr;
    h2d.a_mask    = it.a_mask;
    h2d.a_user    = u;
    return u.cmd_intg == tlul_pkg::get_cmd_intg(h2d);
  endfunction

  // Whether a TL-UL request's command and data integrity are right.
  function automatic bit tl_a_intg_ok(tl_seq_item it);
    tlul_pkg::tl_a_user_t u = it.a_user;
    return tl_a_cmd_intg_ok(it) && u.data_intg == tlul_pkg::get_data_intg(it.a_data);
  endfunction

  // Whether a TL-UL response's response and data integrity are right.
  function automatic bit tl_d_intg_ok(tl_seq_item it);
    tlul_pkg::tl_d2h_t    d2h = '0;
    tlul_pkg::tl_d_user_t u   = it.d_user;
    d2h.d_opcode = tlul_pkg::tl_d_op_e'(it.d_opcode);
    d2h.d_size   = it.d_size;
    d2h.d_error  = it.d_error;
    return u.rsp_intg == tlul_pkg::get_rsp_intg(d2h) &&
           u.data_intg == tlul_pkg::get_data_intg(it.d_data);
  endfunction

  // The integrity syndromes of a TL-UL response: the received integrity XOR the integrity of its
  // fields; zero when intact. The subsystem must pass an incoming fault on unchanged, so the
  // checks compare syndromes rather than recompute integrity.
  function automatic void d_intg_syndromes(tlul_pkg::tl_d_op_e opcode, bit [1:0] size, bit error,
                                           bit [31:0] data, tlul_pkg::tl_d_user_t user,
                                           output bit [tlul_pkg::D2HRspIntgWidth-1:0] rsp_syn,
                                           output bit [tlul_pkg::DataIntgWidth-1:0] data_syn);
    tlul_pkg::tl_d2h_t d2h = '0;
    d2h.d_opcode = opcode;
    d2h.d_size   = size;
    d2h.d_error  = error;
    rsp_syn  = user.rsp_intg ^ tlul_pkg::get_rsp_intg(d2h);
    data_syn = user.data_intg ^ tlul_pkg::get_data_intg(data);
  endfunction

  // The data bits a TL-UL byte mask enables.
  function automatic bit [31:0] lanes_bits(bit [3:0] mask);
    return {{8{mask[3]}}, {8{mask[2]}}, {8{mask[1]}}, {8{mask[0]}}};
  endfunction

  // The lowest bit set in `care`: the bit a must-fail twin flips, so the flip lands on a bit the
  // comparison looks at.
  function automatic bit [31:0] lowest_set_bit(bit [31:0] care);
    return care & (~care + 1);
  endfunction

  function automatic bit [31:0] cap_meta(bit [31:0] base, int unsigned e, bit [5:0] perms,
                                         bit [2:0] otype, bit [8:0] top);
    int unsigned ee = (e >= 24) ? 24 : e;
    return {1'b0, perms, otype, (e >= 24) ? 4'hf : 4'(e), top, 9'(base >> ee)};
  endfunction
