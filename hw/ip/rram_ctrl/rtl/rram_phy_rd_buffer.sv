// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
//
// RRAM Phy Read Buffers
//
// This module implements the read buffers
// These buffers are straightforward flip flop storage.
// There are four inputs: alloc, update, invalidate, and verify.
//
// - Alloc:      If the requested data is not in the read-buffer, a new entry will be allocated with
//               the requested address, partition, and a hint that indicates if the data needs to be
//               descrambled or not and if ecc is enabled or not.
// - Update:     Data and error signal is stored in the allocated entry
// - Invalidate: If a write to an address currently present in the read-buffer is seen, the data is
//               wiped from the buffer
// - Verify:     Data in the buffer is compared to the data returned by the second read. In case of
//               a miss match an integrity error is signalled
//

`include "prim_assert.sv"

module rram_phy_rd_buffer import rram_ctrl_pkg::*; (
  input  logic                                       clk_i,
  input  logic                                       rst_ni,
  input  logic                                       alloc_i,
  input  logic                                       update_i,
  input  logic                                       invalidate_i,
  input  logic                                       verify_i,
  input  logic                                       read_i,
  input  logic [AddrW-1:0]                           addr_i,
  input  rram_part_e                                 part_i,
  input  logic                                       descramble_en_i,
  input  logic                                       ecc_en_i,
  input  logic                                       addr_xor_en_i,
  input  logic [WidthMultiple-1:0][BusFullWidth-1:0] data_i,
  input  logic                                       err_i,
  output rd_buf_t                                    rd_buf_o,
  output rd_buf_attr_e                               attr_o,
  output logic                                       intg_err_o,
  output logic                                       state_err_o
);

  rd_buf_t      rd_buf_d, rd_buf_q;
  rd_buf_attr_e attr_d, attr_q;
  logic         attr_err;
  logic         buf_match;

  always_comb begin
    rd_buf_d  = rd_buf_q;
    attr_d    = attr_q;
    buf_match = 1'b0;

    if (verify_i && (data_i == rd_buf_q.data)) begin
      buf_match = 1'b1;
    end

    if (invalidate_i) begin
      rd_buf_d.data          = '0;
      rd_buf_d.addr          = '0;
      rd_buf_d.part          = RramPartData;
      rd_buf_d.err           = 1'b0;
      rd_buf_d.descramble_en = 1'b0;
      rd_buf_d.ecc_en        = 1'b1;
      rd_buf_d.addr_xor_en   = 1'b1;
      attr_d                 = Invalid;
    end else if (alloc_i) begin
      rd_buf_d.data          = '0;
      rd_buf_d.addr          = addr_i;
      rd_buf_d.part          = part_i;
      rd_buf_d.err           = 1'b0;
      rd_buf_d.descramble_en = descramble_en_i;
      rd_buf_d.ecc_en        = ecc_en_i;
      rd_buf_d.addr_xor_en   = addr_xor_en_i;
      attr_d                 = Alloc;
    end else if (update_i) begin
      rd_buf_d.data = data_i;
      rd_buf_d.err  = err_i;
      attr_d        = Valid;
    end else if (verify_i) begin
      if (buf_match) begin // mark as verified
        attr_d = Verified;
      end else begin // invalidate the entry if verification fails
        rd_buf_d.data = '0;
        rd_buf_d.addr = '0;
        rd_buf_d.part = RramPartData;
        rd_buf_d.err  = '0;
        attr_d        = Invalid;
      end
    end
  end

  always_ff @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni) begin
      rd_buf_q.data          <= '0;
      rd_buf_q.addr          <= '0;
      rd_buf_q.part          <= RramPartData;
      rd_buf_q.descramble_en <= 1'b0;
      rd_buf_q.ecc_en        <= 1'b1;
      rd_buf_q.addr_xor_en   <= 1'b1;
      rd_buf_q.err           <= 1'b0;
    end else begin
      rd_buf_q <= rd_buf_d;
    end
  end

  // SEC_CM: PHY_RD_BUF.STATE.SPARSE
  logic [RdBufAttrWidth-1:0] attr_q_raw;
  prim_flop #(
    .Width(RdBufAttrWidth),
    .ResetValue(RdBufAttrWidth'(Invalid))
  ) u_attr_flop (
    .clk_i,
    .rst_ni,
    .d_i(attr_d),
    .q_o(attr_q_raw)
  );
  assign attr_q = rd_buf_attr_e'(attr_q_raw);

  assign intg_err_o = verify_i & ~buf_match;
  assign rd_buf_o   = rd_buf_q;
  assign attr_o     = attr_q;

  // SEC_CM: PHY_RD_BUF.STATE.SPARSE
  // A state register value that does not encode a valid state is an error.
  always_comb begin : p_attr_chk
    unique case (attr_q)
      Invalid,
      Alloc,
      Valid,
      Verified: attr_err = 1'b0;
      default:  attr_err = 1'b1;
    endcase
  end

  // SEC_CM: PHY_RD_BUF.CTRL.CONSISTENCY
  // Update, verify and read operations are only legal in specific buffer states. A mismatch
  // indicates a fault on the meta fifo control fields (buf_sel, update, verify) or on the state.
  // - update: the buffer must be allocated
  // - verify: the buffer must be valid
  // - read (rd-buf hit): the buffer must be valid or verified
  assign state_err_o = attr_err ||
                       (update_i && (attr_q != Alloc)) ||
                       (verify_i && (attr_q != Valid)) ||
                       (read_i   && (attr_q != Valid) && (attr_q != Verified));

  // If a buffer receives an allocate command, it MUST be either invalid or verified
  `ASSERT(AllocCheck_A, alloc_i |-> (attr_q == Verified) || (attr_q == Invalid) )

  // If a buffer receives an update command, it MUST be already allocated
  `ASSERT(UpdateCheck_A, update_i |-> attr_q == Alloc )

  // If a buffer receives a verify command, it MUST be already valid
  `ASSERT(VerifyCheck_A, verify_i |-> attr_q == Valid )

  // If a buffer receives an invalidate command, it MUST be either invalid or verified
  `ASSERT(InvCheck_A, invalidate_i |-> (attr_q == Verified) || (attr_q == Invalid) )

endmodule // rram_phy_rd_buffer
