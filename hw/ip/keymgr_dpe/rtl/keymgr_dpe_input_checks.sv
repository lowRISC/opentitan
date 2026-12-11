// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
//
// Key manager dpe input checks
// Checks input data for errors

`include "prim_assert.sv"

// We should also check for input validity
module keymgr_dpe_input_checks import keymgr_dpe_pkg::*; #(
  parameter bit          KmacEnMasking      = 1'b1,
  parameter int unsigned NumRomDigestInputs = 1
) (
  input logic clk_i,
  input logic rst_ni,
  input rom_ctrl_pkg::keymgr_data_t [NumRomDigestInputs-1:0] rom_digest_i,
  input logic [KeyVersionWidth-1:0] cur_max_key_version_i,
  input internal_key_t key_i,
  input logic [KeyVersionWidth-1:0] key_version_i,
  input logic [SeedWidth-1:0] creator_seed_i,
  input logic [SeedWidth-1:0] owner_seed_i,
  input logic [SeedWidth-1:0] field_entropy_i,
  input logic [DeviceIdWidth-1:0] devid_i,
  input lc_ctrl_pkg::lc_keymgr_div_t health_state_i,
  output logic creator_seed_vld_o,
  output logic owner_seed_vld_o,
  output logic field_entropy_vld_o,
  output logic devid_vld_o,
  output logic health_state_vld_o,
  output logic key_version_vld_o,
  output logic key_vld_o,
  output logic rom_digest_vld_o
);

  // Common width to which all checked inputs are extended
  localparam int MaxWidth = InternalKeyWidth;
  `ASSERT_INIT(MaxWidthCovers_A, (MaxWidth >= DeviceIdWidth) &&
                                 (MaxWidth >= $bits(lc_ctrl_pkg::lc_keymgr_div_t)) &&
                                 (MaxWidth >= $bits(rom_digest_i[0].data)))

  // checks for all 0's or all 1's of value
  function automatic logic valid_chk (logic [MaxWidth-1:0] value);
    return |value & ~&value;
  endfunction // valid_chk

  // key version must be smaller than or equal to max version
  assign key_version_vld_o = key_version_i <= cur_max_key_version_i;

  // general data check
  logic [MaxWidth-1:0] creator_seed_padded, owner_seed_padded, devid_padded, health_state_padded;
  logic [MaxWidth-1:0] field_entropy_padded;

  prim_msb_extend #(
    .InWidth(SeedWidth),
    .OutWidth(MaxWidth)
  ) u_creator_seed (
    .in_i(creator_seed_i),
    .out_o(creator_seed_padded)
  );

  prim_msb_extend #(
    .InWidth(SeedWidth),
    .OutWidth(MaxWidth)
  ) u_owner_seed (
    .in_i(owner_seed_i),
    .out_o(owner_seed_padded)
  );

  prim_msb_extend #(
    .InWidth(SeedWidth),
    .OutWidth(MaxWidth)
  ) u_field_entropy (
    .in_i(field_entropy_i),
    .out_o(field_entropy_padded)
  );

  prim_msb_extend #(
    .InWidth(DeviceIdWidth),
    .OutWidth(MaxWidth)
  ) u_devid (
    .in_i(devid_i),
    .out_o(devid_padded)
  );

  prim_msb_extend #(
    .InWidth(lc_ctrl_pkg::LcKeymgrDivWidth),
    .OutWidth(MaxWidth)
  ) u_health_state (
    .in_i(health_state_i),
    .out_o(health_state_padded)
  );

  assign creator_seed_vld_o = valid_chk(creator_seed_padded);
  assign owner_seed_vld_o = valid_chk(owner_seed_padded);
  assign field_entropy_vld_o = valid_chk(field_entropy_padded);
  assign devid_vld_o = valid_chk(devid_padded);
  assign health_state_vld_o = valid_chk(health_state_padded);

  // key check
  logic unused_key_vld;
  assign unused_key_vld = key_i.valid;

  localparam int KeyShares = KmacEnMasking ? Shares : 1;
  logic [KeyShares-1:0][MaxWidth-1:0] key_padded;
  logic [KeyShares-1:0] key_chk_d, key_chk_q;

  for (genvar i = 0; i < KeyShares; i++) begin : gen_key_chk
    prim_msb_extend #(
      .InWidth(InternalKeyWidth),
      .OutWidth(MaxWidth)
    ) u_key_pad (
      .in_i(key_i.key[i]),
      .out_o(key_padded[i])
    );

    assign key_chk_d[i] = valid_chk(key_padded[i]);
  end

  // To limit SCA leakage the valid bit of each share is flopped separately
  // and only combined afterwards.
  always_ff @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni) begin
      key_chk_q <= '0;
    end else begin
      key_chk_q <= key_chk_d;
    end
  end
  assign key_vld_o = &key_chk_q;

  logic [NumRomDigestInputs-1:0][MaxWidth-1:0] rom_digest_padded;

  for (genvar k = 0; k < NumRomDigestInputs; k++) begin : gen_digest_pad
    prim_msb_extend #(
      .InWidth($bits(rom_digest_i[k].data)),
      .OutWidth(MaxWidth)
    ) u_rom_digest_pad (
      .in_i(rom_digest_i[k].data),
      .out_o(rom_digest_padded[k])
    );
  end

  always_comb begin
    rom_digest_vld_o = 1'b1;
    for (int k = 0; k < NumRomDigestInputs; k++) begin
      rom_digest_vld_o &= rom_digest_i[k].valid &&
                          valid_chk(rom_digest_padded[k]);
    end
  end

endmodule // keymgr_dpe_input_checks
