// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
//
// Functional coverage of the accesses the scoreboard sees.
class cheriot_mem_sys_env_cov extends cip_base_env_cov #(.CFG_T(cheriot_mem_sys_env_cfg));
  `uvm_component_utils(cheriot_mem_sys_env_cov)
  typedef bit [3:0] mode_bits_t;

  // Every kind of core access, in every mode, to every region, with its outcome.
  `include "cheriot_mem_sys_covergroups.svh"

  function void sample_model(cheriot_mem_sys_cov_item it);
    case (it.kind)
      cheriot_mem_sys_cov_item::SweepCap:   cms_sweep_cap_cg.sample(it);
      cheriot_mem_sys_cov_item::TbreStart:  cms_tbre_start_cg.sample(it);
      cheriot_mem_sys_cov_item::TbreEnd:    cms_tbre_end_cg.sample(it);
      cheriot_mem_sys_cov_item::SweepSnoop: cms_sweep_snoop_cg.sample(it);
      cheriot_mem_sys_cov_item::NvmCap:     cms_nvm_cap_cg.sample(it);
      cheriot_mem_sys_cov_item::MetaAccess: cms_meta_access_cg.sample(it);
      cheriot_mem_sys_cov_item::SweepRace:  cms_sweep_race_cg.sample(it);
      default: ;
    endcase
    model_samples[it.kind.name()]++;
  endfunction

  function void report_phase(uvm_phase phase);
    super.report_phase(phase);
    foreach (model_samples[name])
      `uvm_info("CMS_COVERAGE", $sformatf("%s samples=%0d", name, model_samples[name]), UVM_LOW)
  endfunction

  function new(string name, uvm_component parent);
    super.new(name, parent);
    core_access_cg     = new();
    bitmap_access_cg   = new();
    cms_sweep_cap_cg   = new();
    cms_tbre_start_cg  = new();
    cms_tbre_end_cg    = new();
    cms_sweep_snoop_cg = new();
    cms_nvm_cap_cg     = new();
    cms_meta_access_cg = new();
    cms_sweep_race_cg  = new();
  endfunction

endclass
