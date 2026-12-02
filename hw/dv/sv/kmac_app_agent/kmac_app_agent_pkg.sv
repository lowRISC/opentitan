// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

package kmac_app_agent_pkg;
  // dep packages
  import uvm_pkg::*;

  import dv_utils_pkg::Host, dv_utils_pkg::Device, dv_utils_pkg::Monitor;

  import dv_base_agent_pkg::dv_base_agent_cfg;
  import dv_base_agent_pkg::dv_base_agent_cov;
  import dv_base_agent_pkg::dv_base_driver;
  import dv_base_agent_pkg::dv_base_monitor;
  import dv_base_agent_pkg::dv_base_sequencer;
  import dv_base_agent_pkg::dv_base_agent;
  import dv_base_agent_pkg::dv_base_seq;

  import kmac_pkg::MsgStrbW, kmac_pkg::AppDigestW, kmac_pkg::MsgWidth;
  import kmac_pkg::rsp_digest_t;

  typedef class kmac_app_agent_cfg;

  // macro includes
  `include "uvm_macros.svh"
  `include "dv_macros.svh"

  `include "kmac_app_req_item.sv"
  `include "kmac_app_req_packet_item.sv"
  `include "kmac_app_rsp_item.sv"
  `include "kmac_app_mon_item.sv"

  `include "kmac_app_rsp_ready_policy.sv"
  `include "kmac_app_agent_cfg.sv"
  `include "kmac_app_rsp_ready_always_policy.sv"
  `include "kmac_app_rsp_ready_always_with_dip_policy.sv"
  `include "kmac_app_rsp_ready_when_valid_policy.sv"
  `include "kmac_app_rsp_ready_random_policy.sv"
  typedef dv_base_agent_cov #(.CFG_T (kmac_app_agent_cfg)) kmac_app_agent_cov;
  `include "kmac_app_monitor.sv"

  `include "kmac_app_device_driver.sv"
  `include "kmac_app_device_sequencer.sv"

  `include "kmac_app_host_sequencer.sv"
  `include "kmac_app_host_driver.sv"

  `include "seq_lib/kmac_app_device_seq.sv"
  `include "seq_lib/kmac_app_host_seq.sv"

  `include "kmac_app_device_agent.sv"
  `include "kmac_app_host_agent.sv"

endpackage: kmac_app_agent_pkg
