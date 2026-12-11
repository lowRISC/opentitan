// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

module tb;
  import uvm_pkg::*;
  import dv_utils_pkg::*;
  import keymgr_dpe_env_pkg::*;
  import keymgr_dpe_test_pkg::*;
  import keymgr_dpe_reg_pkg::NumAlerts;
  import keymgr_dpe_pkg::KdfEngineBoth;

  `include "uvm_macros.svh"
  `include "dv_macros.svh"

  wire clk;
  wire rst_n;
  wire rst_shadowed_n;

  // Operation done interrupt from keymgr_dpe
  wire                          intr_op_done;
  wire [NUM_MAX_INTERRUPTS-1:0] interrupts;
  assign interrupts = NUM_MAX_INTERRUPTS'(intr_op_done);

  // Alert interface to keymgr_dpe
  wire prim_alert_pkg::alert_rx_t [NumAlerts-1:0] alert_rx;
  wire prim_alert_pkg::alert_tx_t [NumAlerts-1:0] alert_tx;

  clk_rst_if      clk_rst_if (.clk(clk), .rst_n(rst_n));
  rst_shadowed_if rst_shadowed_if (.rst_n(rst_n), .rst_shadowed_n(rst_shadowed_n));
  keymgr_dpe_if   keymgr_dpe_if(.clk(clk), .rst_n(rst_n));

  pins_if #(NUM_MAX_INTERRUPTS) intr_if (interrupts);

  for (genvar k = 0; k < NumAlerts; k++) begin : gen_alert_if
    alert_if alert_if (
      .clk      (clk),
      .rst_n    (rst_n),
      .alert_tx (alert_tx[k]),
      .alert_rx (alert_rx[k])
    );
  end

  `INSTANTIATE_TL_IF_DEFAULT(clk, rst_n)

  keymgr_dpe #(
    .NumInstHwSlot      (DvNumInstHwSlot),
    .NumBootStages      (DvBootStages),
    .NumRomDigestInputs (DvNumRomDigestInputs),
    .KdfEngineSel       (KdfEngineBoth)
  ) dut (
    .clk_i                (clk),
    .rst_ni               (rst_n),
    .rst_shadowed_ni      (rst_shadowed_n),
    .clk_edn_i            (keymgr_dpe_if.edn_clk),
    .rst_edn_ni           (keymgr_dpe_if.edn_rst_n),
    .aes_key_o            (keymgr_dpe_if.aes_key),
    .otbn_key_o           (keymgr_dpe_if.otbn_key),
    .hmac_key_o           (keymgr_dpe_if.hmac_key),
    .kmac_key_o           (keymgr_dpe_if.kmac_key),
    .kmac_app_o           (keymgr_dpe_if.u_kmac_app_if.req),
    .kmac_app_i           (keymgr_dpe_if.u_kmac_app_if.rsp),
    .kmac_sensitive_key_o (),
    .otbn_app_o           (keymgr_dpe_if.u_otbn_app_if.req),
    .otbn_app_i           (keymgr_dpe_if.u_otbn_app_if.rsp),
    .otbn_sensitive_key_o (), // Connect to HKDF agent once it exists.
    .kmac_en_masking_i    (1'b1),
    .lc_keymgr_en_i       (keymgr_dpe_if.keymgr_dpe_en),
    .lc_keymgr_div_i      (keymgr_dpe_if.keymgr_dpe_div),
    .creator_root_key_i   (keymgr_dpe_if.creator_root_key),
    .secondary_root_key_i (keymgr_dpe_if.secondary_root_key),
    .creator_seed_i       (keymgr_dpe_if.creator_seed),
    .owner_seed_i         (keymgr_dpe_if.owner_seed),
    .device_id_i          (keymgr_dpe_if.otp_device_id),
    .field_entropy_i      (keymgr_dpe_if.field_entropy),
    .rom_digest_i         (keymgr_dpe_if.rom_digests),
    .edn_o                (keymgr_dpe_if.edn_if[0].req),
    .edn_i                ({keymgr_dpe_if.edn_if[0].ack, keymgr_dpe_if.edn_if[0].d_data}),
    .intr_op_done_o       (intr_op_done),
    .alert_rx_i           (alert_rx),
    .alert_tx_o           (alert_tx),
    .tl_i                 (tl_h2d),
    .tl_o                 (tl_d2h)
  );

  bind dut.u_ctrl keymgr_dpe_ctrl_if u_if (.clk_i, .rst_ni);

  // Enable the PRNG to track its updates for the EDN assertion.
  assign keymgr_dpe_if.lfsr_en   = dut.lfsr_en;

  // Connect alert pins to alert interface and register VIFs in config_db
  for (genvar i = 0; i < NumAlerts; i++) begin : gen_connect_alert_if
    initial begin
      automatic string agent_path = $sformatf("*.env.m_alert_agent_%0s", LIST_OF_ALERTS[i]);
      uvm_config_db#(virtual alert_if)::set(null, agent_path, "vif", gen_alert_if[i].alert_if);
    end
  end

  assign keymgr_dpe_if.internal_key_slots = dut.u_ctrl.key_slots_q;

  initial begin
    // Drive clk and rst_n from clk_rst_if.
    clk_rst_if.set_active();

    // Set all the interface handles in config_db for their respective agents.
    uvm_config_db#(virtual clk_rst_if)::set(null, "*.env", "clk_rst_vif", clk_rst_if);
    uvm_config_db#(virtual rst_shadowed_if)::set(null,
                                                 "*.env",
                                                 "rst_shadowed_vif",
                                                 rst_shadowed_if);
    uvm_config_db#(virtual keymgr_dpe_ctrl_if)::set(null,
                                                    "*.env",
                                                    "keymgr_dpe_ctrl_vif",
                                                    dut.u_ctrl.u_if);
    uvm_config_db#(virtual keymgr_dpe_if)::set(null, "*.env", "keymgr_dpe_vif", keymgr_dpe_if);
    uvm_config_db#(intr_vif)::set(null, "*.env", "intr_vif", intr_if);
    uvm_config_db#(virtual tl_if)::set(null, "*.env.m_tl_agent*", "vif", tl_if);

    run_test();
  end
endmodule
