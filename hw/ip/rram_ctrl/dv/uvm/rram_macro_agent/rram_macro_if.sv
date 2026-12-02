// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
//
// Interface that tracks request / response handshake between rram_ctrl and rram_macro

`include "prim_assert.sv"

interface rram_macro_if (
  input wire clk_i,
  input wire rst_ni
);
  import rram_ctrl_pkg::rram_macro_req_t;
  import rram_ctrl_pkg::rram_macro_rsp_t;

  default clocking @(posedge clk_i); endclocking
  default disable iff (!rst_ni);

  // The core interface signals.
  wire rram_macro_req_t req;
  wire rram_macro_rsp_t rsp;

  clocking mon_cb @(posedge clk_i);
    input req;
    input rsp;
  endclocking

  // Keep track of how many requests have been acked and are currently waiting for a response
  // (probably 0 or 1, but the shape of the protocol doesn't disallow more)
  int unsigned _num_pending_reqs;
  logic        _req, _req_ack, _rsp_done;

  assign _req = (mon_cb.req.rd_req || mon_cb.req.wr_req);
  assign _req_ack = _req & mon_cb.rsp.ack;
  assign _rsp_done = mon_cb.rsp.done;

  always_ff @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni) begin
      _num_pending_reqs <= 0;
    end else begin
      if (_req_ack && !_rsp_done) begin
        _num_pending_reqs <= _num_pending_reqs + 1;
      end else if (_rsp_done && !_req_ack && _num_pending_reqs) begin
        _num_pending_reqs <= _num_pending_reqs - 1;
      end
    end
  end

  // A request should not ask for a read and write at the same time
  NotReadAndWrite_A:
    assert property (!(mon_cb.req.rd_req & mon_cb.req.wr_req))
    else `ASSERT_ERROR(NotReadAndWrite_A)

  // TODO(#32730): This assertion isn't currently true... Uncomment it once the issue is closed.
  //
  //  // A request is stable: once it is valid, it may not change or drop until acked
  //  ReqStable_A:
  //    assert property (_req && !mon_cb.rsp.ack |=> $stable(mon_cb.req))
  //    else `ASSERT_ERROR(ReqStable_A)

  // The request flags should always be known
  ReqKnown_A:
    assert property (!$isunknown({mon_cb.req.rd_req, mon_cb.req.wr_req}))
    else `ASSERT_ERROR(ReqKnown_A)

  // A request being made should have all of its fields known
  ReqFieldsKnown_A:
    assert property (_req |-> !$isunknown(mon_cb.req))
    else `ASSERT_ERROR(ReqFieldsKnown_A)

  // There shouldn't be a response without a request
  RspHasReq_A:
    assert property (_rsp_done |-> _num_pending_reqs > 0)
    else `ASSERT_ERROR(RspHasReq_A)

  // The done and ack flags should always be known
  AckDoneKnown_A:
    assert property (!$isunknown({mon_cb.rsp.ack, mon_cb.rsp.done}))
    else `ASSERT_ERROR(AckDoneKnown_A)

  // If done is true, the response should be known
  RspKnown_A:
    assert property (mon_cb.rsp.done |-> !$isunknown(mon_cb.rsp))
    else `ASSERT_ERROR(RspKnown_A)

endinterface
