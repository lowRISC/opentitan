// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
//
// Runs the formal testbench of the clock manager of top_${topname} on its own.
{
  name: clkmgr_fpv

  flow: formal
  sub_flow: fpv
  import_cfgs: [
    "{proj_root}/hw/formal/tools/dvsim/common_fpv_cfg.hjson"
  ]

  dut: clkmgr_tb
  fusesoc_core: ${instance_vlnv("lowrisc:ip:clkmgr_fpv:0.1")}
  // Maps top_pkg and top_racl_pkg to this top, as the FPV lint entry does.
  sv_flist_gen_flags: ["--mapping=lowrisc:systems:top_${topname}:0.1"]
  rel_path: "hw/top_${topname}/ip_autogen/clkmgr/{sub_flow}/{tool}"
  defines: "FPV_ALERT_NO_SIGINT_ERR"
  cov: false
}
