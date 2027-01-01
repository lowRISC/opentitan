// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// Count blocks still owed to the consumer, including a stalled final block.
covergroup csrng_gen_abort_cg(int unsigned num_apps) with function sample(
    int unsigned app, bit halted, int unsigned length, int unsigned delivered);
  option.per_instance = 1;
  cp_app: coverpoint app { bins apps[] = {[0:num_apps-1]}; }
  cp_active: coverpoint (length != 0);
  cp_halted: coverpoint halted;
  cp_left: coverpoint (delivered == length ? 0 : delivered == 0 ? 1 :
                       length - delivered == 1 ? 2 : 3) {
    bins none = {0};
    bins all_blocks = {1};
    bins one = {2};
    bins several = {3};
  }
  abort_cross: cross cp_app, cp_active, cp_halted, cp_left {
    ignore_bins idle_with_data = binsof(cp_active) intersect {0} &&
                                 !binsof(cp_left.none);
  }
endgroup

class csrng_env_cov extends cip_base_env_cov #(.CFG_T(csrng_env_cfg));
  `uvm_component_utils(csrng_env_cov)

  csrng_gen_abort_cg gen_abort_cg;

  `uvm_component_new

  virtual function void build_phase(uvm_phase phase);
    super.build_phase(phase);
    if (cfg.en_cov) gen_abort_cg = new(cfg.m_num_apps);
  endfunction
endclass
