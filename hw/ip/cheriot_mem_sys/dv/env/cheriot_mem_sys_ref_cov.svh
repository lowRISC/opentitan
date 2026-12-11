// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

  // ---- Coverage samples (read the model's state; never change it) ----

  protected function int unsigned cov_get(cms_cmodel_pkg::cms_cov_field_e field,
                                          bit [31:0] addr = 0);
    return cms_cmodel_pkg::cms_cov_get(model, int'(field), addr);
  endfunction

  protected function tri_e cov_get_tri(cms_cmodel_pkg::cms_cov_field_e field, bit [31:0] addr = 0);
    return tri_e'(2'(cov_get(field, addr)));
  endfunction

  // One capability as the sweep will judge it.
  protected function cheriot_mem_sys_cov_item cov_cap(bit [31:0] addr);
    cheriot_mem_sys_cov_item c = cheriot_mem_sys_cov_item::type_id::create("cap_cov");
    bit [31:0] w0   = cov_get(cms_cmodel_pkg::CovData, addr);
    bit [31:0] w1   = cov_get(cms_cmodel_pkg::CovData, addr + 4);
    bit [31:0] base = cap_base(w0, w1);
    c.kind      = cheriot_mem_sys_cov_item::SweepCap;
    c.addr      = addr;
    c.s_tag     = cov_get_tri(cms_cmodel_pkg::CovTagSet, addr);
    c.s_sealing = w1[29:28] == 0 && w1[27:25] != 0;
    if (base >= MainSramBase && base < MainSramTop) c.s_base_class = BaseInBitmap;
    else if (base < MainSramBase)                   c.s_base_class = BaseBelowHeap;
    else                                            c.s_base_class = BaseAboveBitmap;
    c.s_bit = cov_get_tri(cms_cmodel_pkg::CovBitmapSet, base);
    // Not revoked: a sealing capability, a base outside the bitmap, no tag, or the bit clear.
    // Revoked: tagged with the bit set. Otherwise either.
    if (c.s_sealing || c.s_base_class != BaseInBitmap || c.s_tag == TriNo || c.s_bit == TriNo) begin
      c.s_revoked = TriNo;
    end else if (c.s_tag == TriYes && c.s_bit == TriYes) begin
      c.s_revoked = TriYes;
    end else begin
      c.s_revoked = TriEither;
    end
    c.s_exp  = cap_exp(w1);
    c.s_corr = ((w0 >> c.s_exp) & 32'h1ff) < {23'b0, w1[8:0]};
    return c;
  endfunction

  protected function start_outcome_e start_outcome(bit start, bit [31:0] base, int unsigned num);
    if (!start)                                              return StartWroteZero;
    if (sweep_active())                                      return StartWhileBusy;
    if (num == 0)                                            return StartNumZero;
    if (base < MainSramBase)                                 return StartBaseLow;
    if (!(region_of(base) inside {RegionSram, RegionNvm}))  return StartBaseHigh;
    if (mode != prim_mubi_pkg::MuBi4True)                    return StartNotCheriot;
    return StartAccepted;
  endfunction

  protected function void cover_start(bit start);
    cheriot_mem_sys_cov_item c = cheriot_mem_sys_cov_item::type_id::create("start_cov");
    bit [31:0]   base = cov_get(cms_cmodel_pkg::CovBase);
    int unsigned num  = cov_get(cms_cmodel_pkg::CovNum);
    c.kind       = cheriot_mem_sys_cov_item::TbreStart;
    c.st_outcome = start_outcome(start, base, num);
    c.st_nvm     = in_nvm(base);
    c.st_clamped = c.st_outcome == StartAccepted && cov_get(cms_cmodel_pkg::CovCaps) < num;
    coverage_port.write(c);
    if (c.st_outcome == StartAccepted) begin
      cov_read_denied = 0;
      cov_other_fault = 0;
    end
  endfunction

  // Every capability of the sweep, as it stands before the model settles the sweep, and the end.
  protected function void cover_sweep_end();
    cheriot_mem_sys_cov_item c;
    bit [31:0]   base = cov_get(cms_cmodel_pkg::CovBase);
    int unsigned caps = cov_get(cms_cmodel_pkg::CovCaps);
    for (int unsigned i = 0; i < caps; i++) coverage_port.write(cov_cap(base + 8 * i));
    c = cheriot_mem_sys_cov_item::type_id::create("end_cov");
    c.kind      = cheriot_mem_sys_cov_item::TbreEnd;
    c.e_failed  = cov_get_tri(cms_cmodel_pkg::CovFailedSet);
    c.e_denied  = cov_read_denied && !cov_other_fault;
    c.e_nvm     = in_nvm(base);
    c.e_intr_en = 1'(cov_get(cms_cmodel_pkg::CovIntrEnable));
    coverage_port.write(c);
  endfunction

  // A capability store to the NVM, against the WTRC's sequence and the NVM's contents.
  protected function nvm_outcome_e nvm_outcome(cheriot_mem_sys_core_item it);
    bit w0_open = cov_get(cms_cmodel_pkg::CovWtrcOpen) != 0;
    bit same_w0 = cov_get(cms_cmodel_pkg::CovWtrcAddr) == (it.addr & ~32'h7);
    bit seq_bad = it.addr[2] ? !(w0_open && same_w0) : w0_open;  // W1 needs its W0; W0 needs none
    bit full    = it.opcode == tlul_pkg::PutFullData && it.size == 2 && it.mask == 4'hf;
    if (seq_bad)                                                 return NvmOutOfSeq;
    if (!full)                                                   return NvmPartial;
    if (it.data != cov_get(cms_cmodel_pkg::CovData, it.addr))  return NvmDiffers;
    return NvmMatch;
  endfunction

  protected function void cover_core(cheriot_mem_sys_core_item it);
    cheriot_mem_sys_cov_item c;
    bit [31:0]   base = cov_get(cms_cmodel_pkg::CovBase);
    int unsigned caps = cov_get(cms_cmodel_pkg::CovCaps);
    if (nvm_cap_store(it)) begin
      c = cheriot_mem_sys_cov_item::type_id::create("nvm_cov");
      c.kind      = cheriot_mem_sys_cov_item::NvmCap;
      c.n_upper   = it.addr[2];
      c.n_old_tag = cov_get_tri(cms_cmodel_pkg::CovTagSet, it.addr);
      c.n_outcome = nvm_outcome(it);
      coverage_port.write(c);
    end
    // A store during a sweep: the capability it overwrites, before the store. The scoreboard adds
    // where the engine's reads were (cheriot_mem_sys_scoreboard::write_model_cov).
    if (it.is_write() && sweep_active()) begin
      c = cov_cap(it.addr & ~32'h7);
      c.kind    = cheriot_mem_sys_cov_item::SweepRace;
      c.addr    = it.addr;
      c.r_kind  = (it.addr >= base && ((it.addr - base) >> 3) < caps) ? RaceInRange : RaceOutside;
      c.w_upper = it.addr[2];
      c.w_nvm   = in_nvm(it.addr);
      c.w_rev   = c.s_revoked;
      coverage_port.write(c);
    end
  endfunction

  protected function meta_outcome_e meta_outcome(tl_seq_item it);
    if (mode != prim_mubi_pkg::MuBi4True)      return MetaNotCheriot;
    if (it.a_addr < MetaBase)                  return MetaBelow;
    if (it.a_addr >= MetaNvmTagBase)           return MetaAbove;
    if (it.a_opcode == tlul_pkg::PutPartialData) return MetaPartial;
    if (it.a_addr[1:0] != 0)                   return MetaMisaligned;
    if (it.a_size != 2)                        return MetaSubword;
    return MetaAllowed;
  endfunction

  protected function void cover_bitmap(tl_seq_item it, bitmap_port_e port);
    cheriot_mem_sys_cov_item c = cheriot_mem_sys_cov_item::type_id::create("meta_cov");
    c.kind      = cheriot_mem_sys_cov_item::MetaAccess;
    c.a_port    = port;
    c.a_write   = it.is_write();
    c.a_outcome = meta_outcome(it);
    coverage_port.write(c);
  endfunction
