// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

`include "prim_assert.sv"

/**
 * Tile-Link UL adapter for SRAM-like devices
 *
 * - Intentionally omitted BaseAddr in case of multiple memory maps are used in a SoC,
 *   it means that aliasing can happen if target device size in TL-UL crossbar is bigger
 *   than SRAM size
 *
 * - To prevent long timing paths through the TL-UL interface, there is no combinational path
 *   between the A channel input signals (incl. a_valid) and a_ready within this module. Similarly,
 *   integrators are advised to avoid combinationally factoring in any of the request signals
 *   of the SRAM interface into the gnt_i signal. In case of SRAMs, the gnt_i signal is meant to
 *   statically indicate the readiness of the memory primitive (e.g. if the scrambling key is
 *   ready in case of scrambled memory primitives).
 *
 * - If the underlying SRAM-like memory primitive is not ready (gnt_i low), this module can still
 *   signal D channel error responses without forwarding the request to the memory primitive, e.g.,
 *   in the case of protocol or integrity errors. To avoid combinational paths between the
 *   A channel input signals and a_ready, the error condition is then registered and a_ready is set
 *   in the following clock cycle. In any case, a D channel response is only sent after observing
 *   an A channel handshake.
 *
 * - Since the TileLink specification allows hosts to change A channel signals (including a_valid)
 *   independent of a_ready in the previous clock cycle, this leads to the following interesting
 *   scenarios:
 *
 *   Cycle 0:  a_valid,  error_internal, !gnt_i, !a_ready -> no handshake, set    missed_err_gnt_q
 *   Cycle 1
 *     a)      a_valid,  error_internal, !gnt_i,  a_ready ->    handshake, signal missed_err_gnt_q
 *     b)      a_valid,  error_internal,  gnt_i,  a_ready ->    handshake, signal missed_err_gnt_q
 *     c)      a_valid, !error_internal, !gnt_i,  a_ready ->    handshake, signal missed_err_gnt_q
 *     d)      a_valid, !error_internal,  gnt_i,  a_ready ->    handshake, drop   missed_err_gnt_q
 *     e)     !a_valid,                           a_ready -> no handshake, drop   missed_err_gnt_q
 *
 *   In Scenarios a) and b), an error response is returned. Whether the A channel signals or the
 *   exact error condition between Cycles 0 and 1 have changed doesn't matter.
 *
 *   In Scenario c), the original error condition has resolved but the memory is still not ready.
 *   The previously registered error is returned. The host should interpret this as the device
 *   not being ready.
 *
 *   In Scenario d), the original error condition has resolved and the memory is now ready. The
 *   current request gets forwarded to the memory and the previously registered error is dropped.
 *
 *   In Scenario e), a_valid is lowered and no handshake happens. The previously registered error
 *   is dropped.
 *
 * - At most one of EnableDataIntgGen / EnableDataIntgPt can be enabled. However it
 *   possible for both to be disabled.
 *   A module can neither generate an integrity response nor pass through any pre-existing
 *   integrity.  This might be the case for non-security critical memories where there is
 *   no stored integrity AND another entity upstream is already generating returning integrity.
 *   There is however no case where EnableDataIntgGen and EnableDataIntgPt are both true.
 */
module tlul_adapter_sram
  import tlul_pkg::*;
  import prim_mubi_pkg::mubi4_t;
#(
  parameter int SramAw            = 12,
  parameter int SramDw            = 32, // Must be multiple of the TL width
  parameter int SramDepth         = 2**SramAw, // Must be <= 2**SramAw
  parameter int Outstanding       = 1,  // Only one request is accepted
  parameter int SramBusBankAW     = 12, // SRAM bus address width of the SRAM bank. Only used
                                        // when DataXorAddr=1.
  parameter bit ByteAccess        = 1,  // 1: Enables sub-word write transactions. Note that this
                                        //    results in read-modify-write operations for integrity
                                        //    re-generation if EnableDataIntgPt is set to 1.
  parameter bit ErrOnWrite        = 0,  // 1: Writes not allowed, automatically error
  parameter bit ErrOnRead         = 0,  // 1: Reads not allowed, automatically error
  parameter bit CmdIntgCheck      = 0,  // 1: Enable command integrity check
  parameter bit EnableRspIntgGen  = 0,  // 1: Generate response integrity
  parameter bit EnableDataIntgGen = 0,  // 1: Generate response data integrity
  parameter bit EnableDataIntgPt  = 0,  // 1: Passthrough command/response data integrity
  parameter bit SecFifoPtr        = 0,  // 1: Duplicated fifo pointers
  parameter bit SecFifo           = 0,  // 1: Duplicated fifos
  parameter bit EnableReadback    = 0,  // 1: Readback and check written/read data.
  parameter bit EnableRmwIntgChk  = 0,  // 1: Check integrity of read data during RMW.
  parameter bit DataXorAddr       = 0,  // 1: XOR data and address for address protection
  localparam int WidthMult        = SramDw / top_pkg::TL_DW,
  localparam int IntgWidth        = tlul_pkg::DataIntgWidth * WidthMult,
  localparam int DataOutW         = EnableDataIntgPt ? SramDw + IntgWidth : SramDw
) (
  input   clk_i,
  input   rst_ni,

  // TL-UL interface
  input   tl_h2d_t          tl_i,
  output  tl_d2h_t          tl_o,

  // control interface
  input   mubi4_t en_ifetch_i,

  // SRAM interface
  output logic                 req_o,
  output mubi4_t               req_type_o,
  input                        gnt_i, // To prevent long timing paths through the TL-UL interface,
                                      // this should be independent of the request output signals.
  output logic                 we_o,
  output logic [SramAw-1:0]    addr_o,
  output logic [DataOutW-1:0]  wdata_o,
  output logic [DataOutW-1:0]  wmask_o,
  output logic                 intg_error_o,
  output logic [RsvdWidth-1:0] user_rsvd_o,
  input        [DataOutW-1:0]  rdata_i,
  input                        rvalid_i,
  input        [1:0]           rerror_i, // 2 bit error [1]: Uncorrectable, [0]: Correctable
  output logic                 compound_txn_in_progress_o,
  input  mubi4_t               readback_en_i,
  output logic                 readback_error_o,
  input  mubi4_t               rmw_intg_chk_en_i,
  output logic                 rmw_intg_error_o,
  input  logic                 wr_collision_i,
  input  logic                 write_pending_i
);

  localparam int SramByte = SramDw/8;
  localparam int DataBitWidth = prim_util_pkg::vbits(SramByte);
  localparam int WoffsetWidth = (SramByte == top_pkg::TL_DBW) ? 1 :
                                DataBitWidth - prim_util_pkg::vbits(top_pkg::TL_DBW);

  logic error_det; // Internal protocol error checker
  logic error_internal; // Internal protocol error checker
  logic wr_attr_error;
  logic instr_error;
  logic wr_vld_error;
  logic rd_vld_error;
  logic rsp_fifo_error;
  logic sramreqfifo_error;
  logic reqfifo_error;
  logic intg_error;
  logic tlul_error;
  logic readback_error;
  logic sram_byte_readback_error;
  logic addr_miss_error;

  // readback check
  logic readback_error_q;
  if (EnableReadback) begin : gen_cmd_readback_check
    assign readback_error = sram_byte_readback_error;
    // permanently latch readback error until reset
    always_ff @(posedge clk_i or negedge rst_ni) begin
      if (!rst_ni) begin
        readback_error_q <= '0;
      end else if (readback_error) begin
        readback_error_q <= 1'b1;
      end
    end
  end else begin : gen_no_readback_check
    logic unused_sram_byte_readback_error;
    assign unused_sram_byte_readback_error = sram_byte_readback_error;
    assign readback_error = '0;
    assign readback_error_q = '0;
  end

  // readback error output is permanent and should be used for alert generation
  // or other downstream effects
  assign readback_error_o = readback_error | readback_error_q;

  // RMW integrity check
  logic sram_byte_rmw_intg_error;
  logic rmw_intg_error, rmw_intg_error_q;
  if (EnableRmwIntgChk) begin : gen_rmw_intg_check
    assign rmw_intg_error = sram_byte_rmw_intg_error;
    // permanently latch RMW integrity error until reset
    always_ff @(posedge clk_i or negedge rst_ni) begin
      if (!rst_ni) begin
        rmw_intg_error_q <= 1'b0;
      end else if (rmw_intg_error) begin
        rmw_intg_error_q <= 1'b1;
      end
    end
  end else begin : gen_no_rmw_intg_check
    logic unused_sram_byte_rmw_intg_error;
    assign unused_sram_byte_rmw_intg_error = sram_byte_rmw_intg_error;
    assign rmw_intg_error = 1'b0;
    assign rmw_intg_error_q = 1'b0;
  end

  // RMW integrity error output is permanent and should be used for alert generation
  // or other downstream effects
  assign rmw_intg_error_o = rmw_intg_error | rmw_intg_error_q;

  localparam bit SramByteEnableIntg = ByteAccess & EnableDataIntgPt & !ErrOnWrite;

  // SEC_CM: MEM.ADDR_INFECTION
  // When DataXorAddr is enabled, we are XORing the address into the read data and removing it
  // later on. For this to be secure, both addresses should be independent from each other.
  // We achieve this in the code below by taking the XOR address from two separately buffered
  // branches of the integrity checked tl_i input port. A fault before the branch
  // point is detected by u_cmd_intg_chk. A fault on one branch only affects a single address,
  // which is then detected by the DataXorAddr countermeasure.
  //
  // This approach only works if tl_i_int is a copy of tl_i. When tlul_sram_byte changes the
  // request (SramByteEnableIntg), the address on tl_i can already belong to the next request, so
  // both copies need to be taken from tl_i_int.
  localparam bit AddrSplit = DataXorAddr && CmdIntgCheck && !SramByteEnableIntg;

  tl_h2d_t                   tl_i_chk;
  logic [top_pkg::TL_AW-1:0] a_address_chk;
  logic [SramBusBankAW-1:0]  a_address_xor;

  if (AddrSplit) begin : gen_addr_split_bufs
    prim_buf #(
      .Width(SramBusBankAW)
    ) u_xor_addr_buf (
      .in_i (tl_i.a_address[DataBitWidth+:SramBusBankAW]),
      .out_o(a_address_xor)
    );

    prim_buf #(
      .Width(top_pkg::TL_AW)
    ) u_chk_addr_buf (
      .in_i (tl_i.a_address),
      .out_o(a_address_chk)
    );

    always_comb begin
      tl_i_chk           = tl_i;
      tl_i_chk.a_address = a_address_chk;
    end
  end else begin : gen_no_addr_split_bufs
    assign tl_i_chk      = tl_i;
    assign a_address_chk = '0;
    assign a_address_xor = '0;

    logic unused_addr_split;
    assign unused_addr_split = ^{a_address_chk, a_address_xor};
  end

  // integrity check
  if (CmdIntgCheck) begin : gen_cmd_intg_check
    tlul_cmd_intg_chk u_cmd_intg_chk (
      .tl_i(tl_i_chk),
      .err_o (intg_error)
    );
  end else begin : gen_no_cmd_intg_check
    assign intg_error = '0;

    logic unused_tl_i_chk;
    assign unused_tl_i_chk = ^tl_i_chk;
  end

  // permanently latch integrity error until reset
  logic intg_error_q;
  always_ff @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni) begin
      intg_error_q <= '0;
    end else if (intg_error || rsp_fifo_error || sramreqfifo_error || reqfifo_error) begin
      intg_error_q <= 1'b1;
    end
  end

  // integrity error output is permanent and should be used for alert generation
  // or other downstream effects
  assign intg_error_o = intg_error | rsp_fifo_error | sramreqfifo_error |
      reqfifo_error | intg_error_q;

  // wr_attr_error is true if this is a PUT with an unsupported request size or mask. This is only
  // possible if ByteAccess is not allowed.
  assign wr_attr_error = (ByteAccess == 0) &&
                         (tl_i.a_opcode == PutFullData || tl_i.a_opcode == PutPartialData) &&
                         (tl_i.a_mask != '1 || tl_i.a_size != 2'h2);

  // An instruction type transaction is only valid if en_ifetch is enabled
  // If the instruction type is completely invalid, also considered an instruction error
  assign instr_error = prim_mubi_pkg::mubi4_test_invalid(tl_i.a_user.instr_type) |
                       (prim_mubi_pkg::mubi4_test_true_strict(tl_i.a_user.instr_type) &
                        prim_mubi_pkg::mubi4_test_false_loose(en_ifetch_i));

  if (ErrOnWrite == 1) begin : gen_no_writes
    assign wr_vld_error = tl_i.a_opcode != Get;
  end else begin : gen_writes_allowed
    assign wr_vld_error = 1'b0;
  end

  if (ErrOnRead == 1) begin: gen_no_reads
    assign rd_vld_error = tl_i.a_opcode == Get;
  end else begin : gen_reads_allowed
    assign rd_vld_error = 1'b0;
  end

  if (2**SramAw == SramDepth) begin : gen_no_addr_chk
    // The depth of the memory is a power of two. Here, we only ever get to see addresses that hit
    // in the memory.
    assign addr_miss_error = 1'b0;
  end else begin : gen_addr_chk
    // The depth of the memory is not a power of two. We have to signal an error if the address
    // hits the unmapped range.
    assign addr_miss_error = tl_i.a_address[DataBitWidth +: SramAw] >= SramDepth;
  end

  // tlul protocol check
  tlul_err u_err (
    .clk_i,
    .rst_ni,
    .tl_i(tl_i),
    .err_o (tlul_error)
  );

  // error return is transactional and thus does not used the "latched" intg_err signal
  assign error_det = wr_attr_error | wr_vld_error | rd_vld_error | instr_error |
                     tlul_error    | intg_error   | addr_miss_error;

  // from sram_byte to adapter logic
  tl_h2d_t tl_i_int;
  // from adapter logic to sram_byte
  tl_d2h_t tl_o_int;
  // from sram_byte to rsp_gen
  tl_d2h_t tl_out;

  // not all parts of tl_i_int are used
  logic unused_tl_i_int;
  assign unused_tl_i_int = ^tl_i_int;

  tlul_rsp_intg_gen #(
    .EnableRspIntgGen(EnableRspIntgGen),
    .EnableDataIntgGen(EnableDataIntgGen),
    .RspIntgInIsZero(1'b1)
  ) u_rsp_gen (
    .tl_i(tl_out),
    .tl_o
  );

  // byte handling for integrity
  tlul_sram_byte #(
    .EnableIntg(SramByteEnableIntg),
    .Outstanding(Outstanding),
    .EnableReadback(EnableReadback),
    .EnableRmwIntgChk(EnableRmwIntgChk)
  ) u_sram_byte (
    .clk_i,
    .rst_ni,
    .tl_i,
    .tl_o(tl_out),
    .tl_sram_o(tl_i_int),
    .tl_sram_i(tl_o_int),
    .error_i(error_det),
    .error_o(error_internal),
    .alert_o(sram_byte_readback_error),
    .compound_txn_in_progress_o,
    .readback_en_i,
    .rmw_intg_chk_en_i,
    .rmw_intg_error_o(sram_byte_rmw_intg_error),
    .wr_collision_i,
    .write_pending_i
  );

  typedef struct packed {
    logic [top_pkg::TL_DBW-1:0] mask ; // Byte mask within the TL-UL word
    logic [WoffsetWidth-1:0]    woffset ; // Offset of the TL-UL word within the SRAM word
  } sram_req_t ;

  typedef struct packed {
    logic [SramBusBankAW-1:0] addr; // Address of the request going to the memory.
  } sram_req_addr_t ;

  typedef struct packed {
    logic                       is_read ;
    logic                       error ;
    prim_mubi_pkg::mubi4_t      instr_type;
    logic [top_pkg::TL_SZW-1:0] size ;
    logic [top_pkg::TL_AIW-1:0] source ;
  } req_t ;

  typedef struct packed {
    logic [top_pkg::TL_DW-1:0] data ;
    logic [DataIntgWidth-1:0]  data_intg ;
    logic                      error ;
  } rsp_t ;

  localparam int SramReqWidth = $bits(sram_req_t);
  localparam int SramReqFifoWidth = SramReqWidth + (DataXorAddr ? SramBusBankAW : 0);
  localparam int ReqFifoWidth = $bits(req_t) ;
  localparam int RspFifoWidth = $bits(rsp_t) ;

  // FIFO signal in case OutStand is greater than 1
  // If request is latched, {write, source} is pushed to req fifo.
  // Req fifo is popped when D channel is acknowledged (v & r)
  // D channel valid is asserted if it is write request or rsp fifo not empty if read.
  logic reqfifo_wvalid, reqfifo_wready;
  logic reqfifo_rvalid, reqfifo_rready;
  req_t reqfifo_wdata,  reqfifo_rdata;

  logic sramreqfifo_wvalid, sramreqfifo_wready;
  logic sramreqfifo_rready;

  // An item in u_sramreqfifo is the request itself, together (if DataXorAddr is nonzero) with some
  // bits of the request address. These values are in sram_req_*data and sram_addr_*data, which get
  // combined to fifo items in sramreqfifo_*data.
  sram_req_t                   sram_req_wdata, sram_req_rdata;
  logic [SramBusBankAW-1:0]    sram_addr_wdata, sram_addr_rdata;
  logic [SramReqFifoWidth-1:0] sramreqfifo_wdata, sramreqfifo_rdata;

  if (DataXorAddr) begin : gen_combine_with_addr
    assign sramreqfifo_wdata = {sram_addr_wdata, sram_req_wdata};
    assign {sram_addr_rdata, sram_req_rdata} = sramreqfifo_rdata;
  end else begin : gen_combine_without_addr
    assign sramreqfifo_wdata = sram_req_wdata;
    assign sram_addr_rdata = '0;
    assign sram_req_rdata = sramreqfifo_rdata;
  end

  logic rspfifo_wvalid, rspfifo_wready;
  logic rspfifo_rvalid, rspfifo_rready;
  rsp_t rspfifo_wdata,  rspfifo_rdata;

  logic a_ack, d_ack, sram_ack;
  assign a_ack    = tl_i_int.a_valid & tl_o_int.a_ready ;
  assign d_ack    = tl_o_int.d_valid & tl_i_int.d_ready ;
  assign sram_ack = req_o        & gnt_i ;

  // Valid handling
  logic d_valid, d_error;
  always_comb begin
    d_valid = 1'b0;

    if (reqfifo_rvalid) begin
      if (reqfifo_rdata.error) begin
        // Return error response. Assume no request went out to SRAM
        d_valid = 1'b1;
      end else if (reqfifo_rdata.is_read) begin
        d_valid = rspfifo_rvalid;
      end else begin
        // Write without error
        d_valid = 1'b1;
      end
    end else begin
      d_valid = 1'b0;
    end
  end



  always_comb begin
    d_error = 1'b0;

    if (reqfifo_rvalid) begin
      if (reqfifo_rdata.is_read) begin
        d_error = rspfifo_rdata.error | reqfifo_rdata.error;
      end else begin
        d_error = reqfifo_rdata.error;
      end
    end else begin
      d_error = 1'b0;
    end
  end

  logic vld_rd_rsp;
  assign vld_rd_rsp = d_valid & rspfifo_rvalid & reqfifo_rdata.is_read;
  // If the response data is not valid, we set it to an illegal blanking value which is determined
  // by whether the current transaction is an instruction fetch or a regular read operation.
  logic [top_pkg::TL_DW-1:0] error_blanking_data;
  assign error_blanking_data = (prim_mubi_pkg::mubi4_test_true_strict(reqfifo_rdata.instr_type)) ?
                                 DataWhenInstrError :
                                 DataWhenError;

  // Since DataWhenInstrError and DataWhenError can be arbitrary parameters
  // we statically calculate the correct integrity values for these parameters here so that
  // they do not have to be supplied externally.
  logic [top_pkg::TL_DW-1:0] unused_instr, unused_data;
  logic [DataIntgWidth-1:0] error_instr_integ, error_data_integ;
  tlul_data_integ_enc u_tlul_data_integ_enc_instr (
    .data_i(DataMaxWidth'(DataWhenInstrError)),
    .data_intg_o({error_instr_integ, unused_instr})
  );
  tlul_data_integ_enc u_tlul_data_integ_enc_data (
    .data_i(DataMaxWidth'(DataWhenError)),
    .data_intg_o({error_data_integ, unused_data})
  );

  logic [DataIntgWidth-1:0] error_blanking_integ;
  assign error_blanking_integ = (prim_mubi_pkg::mubi4_test_true_strict(reqfifo_rdata.instr_type)) ?
                                 error_instr_integ :
                                 error_data_integ;

  logic [top_pkg::TL_DW-1:0] d_data;
  assign d_data = (vld_rd_rsp & ~d_error) ? rspfifo_rdata.data   // valid read
                                          : error_blanking_data; // write or TL-UL error

  // The integrity has to match d_data, so it is selected the same way.
  logic [DataIntgWidth-1:0] data_intg;
  assign data_intg = (vld_rd_rsp & ~d_error) ? rspfifo_rdata.data_intg // valid read
                                             : error_blanking_integ;   // write or error

  // When an error is seen on an incoming transaction it gets an immediate response without
  // performing an SRAM request. It may be the transaction receives a ready the first cycle it is
  // seen, but if not we force a ready the following cycle. This avoids factoring the error
  // calculation into the outgoing ready preventing a feedthrough path from the incoming tilelink
  // signals to the outgoing tilelink signals.
  logic missed_err_gnt_d, missed_err_gnt_q;

  // Track whether we've seen an incoming transaction with an error that didn't get a ready
  assign missed_err_gnt_d = error_internal & tl_i_int.a_valid & ~tl_o_int.a_ready;

  always_ff @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni) begin
      missed_err_gnt_q <= 1'b0;
    end else begin
      missed_err_gnt_q <= missed_err_gnt_d;
    end
  end

  assign tl_o_int = '{
      d_valid  : d_valid ,
      d_opcode : (d_valid && !reqfifo_rdata.is_read) ? AccessAck : AccessAckData,
      d_param  : '0,
      d_size   : (d_valid) ? reqfifo_rdata.size : '0,
      d_source : (d_valid) ? reqfifo_rdata.source : '0,
      d_sink   : 1'b0,
      d_data   : d_data,
      d_user   : '{default: '0, data_intg: data_intg},
      d_error  : d_valid && d_error,
      a_ready  : (gnt_i | missed_err_gnt_q) & reqfifo_wready & sramreqfifo_wready
  };

  // a_ready depends on the FIFO full condition and grant from SRAM (or SRAM arbiter)
  // assemble response, including read response, write response, and error for unsupported stuff

  logic [SramAw-1:0] addr_int;

  // Output to SRAM:
  //    Generate request only when no internal error occurs. If error occurs, the request should be
  //    dropped and returned error response to the host. So, error to be pushed to reqfifo.
  //    In this case, it is assumed the request is granted (may cause ordering issue later?)
  assign req_o       = tl_i_int.a_valid & reqfifo_wready & ~error_internal;
  assign req_type_o  = tl_i_int.a_user.instr_type;
  assign we_o        = tl_i_int.a_valid & (tl_i_int.a_opcode inside {PutFullData, PutPartialData});
  assign addr_o      = (tl_i_int.a_valid) ? addr_int : '0;
  assign user_rsvd_o = (tl_i_int.a_valid) ? tl_i_int.a_user.rsvd : '0;

  // Support SRAMs wider than the TL-UL word width by mapping the parts of the
  // TL-UL address which are more fine-granular than the SRAM width to the
  // SRAM write mask.
  logic [WoffsetWidth-1:0] woffset;
  if (top_pkg::TL_DW != SramDw) begin : gen_wordwidthadapt
    assign woffset = tl_i_int.a_address[DataBitWidth-1:prim_util_pkg::vbits(top_pkg::TL_DBW)];
  end else begin : gen_no_wordwidthadapt
    assign woffset = '0;
  end

  // The size of the data/wmask depends on whether passthrough integrity is enabled.
  // If passthrough integrity is enabled, the data is concatenated with the integrity passed through
  // the user bits.  Otherwise, it is the data only.
  localparam int DataWidth = EnableDataIntgPt ? top_pkg::TL_DW + DataIntgWidth : top_pkg::TL_DW;

  // Final combined wmask / wdata
  logic [WidthMult-1:0][DataWidth-1:0] wmask_combined;
  logic [WidthMult-1:0][DataWidth-1:0] wdata_combined;

  // Original tlul portion
  logic [WidthMult-1:0][top_pkg::TL_DW-1:0] wmask_int;
  logic [WidthMult-1:0][top_pkg::TL_DW-1:0] wdata_int;

  // Integrity portion
  logic [WidthMult-1:0][DataIntgWidth-1:0] wmask_intg;
  logic [WidthMult-1:0][DataIntgWidth-1:0] wdata_intg;

  always_comb begin
    wmask_int = '0;
    wdata_int = '0;

    if (tl_i_int.a_valid) begin
      for (int i = 0 ; i < top_pkg::TL_DW/8 ; i++) begin
        wmask_int[woffset][8*i +: 8] = {8{tl_i_int.a_mask[i]}};
        wdata_int[woffset][8*i +: 8] = (tl_i_int.a_mask[i] && we_o) ? tl_i_int.a_data[8*i+:8] : '0;
      end
    end
  end

  always_comb begin
    wmask_intg  = '0;
    wdata_intg  = '0;

    if (tl_i_int.a_valid) begin
      wmask_intg[woffset] = {DataIntgWidth{1'b1}};
      wdata_intg[woffset] = tl_i_int.a_user.data_intg;
    end
  end

  for (genvar i = 0; i < WidthMult; i++) begin : gen_write_output
    if (EnableDataIntgPt) begin : gen_combined_output
      assign wmask_combined[i] = {wmask_intg[i], wmask_int[i]};
      assign wdata_combined[i] = {wdata_intg[i], wdata_int[i]};
    end else begin : gen_ft_output
      logic unused_w;
      assign wmask_combined[i] = wmask_int[i];
      assign wdata_combined[i] = wdata_int[i];
      assign unused_w = |wmask_intg & |wdata_intg;
    end
  end

  assign wmask_o = wmask_combined;
  assign wdata_o = wdata_combined;

  // The TileLink spec allows hosts to change A channel signals (including the valid signal)
  // independent of the ready signal in the previous clock cycle. See Section 4.1:
  // "Note that a sender may raise valid and then lower it on the following cycle, even if the
  // message was not accepted on the previous cycle."
  // As a consequence, we only signal an error back to the host in case of a missed grant for a
  // request triggering an error if:
  // - The error condition still persists, this is the case if the host did not change its A
  //   channel signals, or
  // - the grant signal is still low, meaning even if the host changed its A channel signals, we
  //   wouldn't be able to accept the request.
  assign reqfifo_wvalid = a_ack ; // Push to FIFO only when granted,
                                  // either due to gnt_i or due to missed_err_gnt_q.
  assign reqfifo_wdata  = '{
    is_read: tl_i_int.a_opcode == Get,
    error:  error_internal | (~gnt_i & missed_err_gnt_q),
    instr_type: tl_i_int.a_user.instr_type,
    size:   tl_i_int.a_size,
    source: tl_i_int.a_source
  }; // Store the request only. Doesn't have to store data
  assign reqfifo_rready = d_ack ;

  // push together with ReqFIFO, pop upon returning read
  assign sram_req_wdata = '{
    mask    : tl_i_int.a_mask,
    woffset : woffset
  };
  assign sramreqfifo_wvalid = sram_ack & ~we_o;
  assign sramreqfifo_rready = rspfifo_wvalid;

  assign rspfifo_wvalid = rvalid_i & reqfifo_rvalid;

  if (AddrSplit) begin : gen_addr_split
    assign addr_int        = a_address_chk[DataBitWidth+:SramAw];
    assign sram_addr_wdata = a_address_xor;
  end else begin : gen_no_addr_split
    assign addr_int        = tl_i_int.a_address[DataBitWidth+:SramAw];
    assign sram_addr_wdata = tl_i_int.a_address[DataBitWidth+:SramBusBankAW];
  end

  // Make sure only requested bytes are forwarded
  logic [WidthMult-1:0][DataWidth-1:0] rdata_reshaped;
  logic [DataWidth-1:0] rdata_tlword;

  // This just changes the array format so that the correct word can be selected by indexing.
  assign rdata_reshaped = rdata_i;

  if (EnableDataIntgPt) begin : gen_no_rmask
    always_comb begin
      // If the read mask is set to zero, all read data is zeroed out by the mask.
      // We have to set the ECC bits accordingly since we are using an inverted Hsiao code.
      rdata_tlword = prim_secded_pkg::SecdedInv3932ZeroWord;
      // Otherwise, if at least one mask bit is nonzero, we are passing through the integrity.
      // In that case we need to feed back the entire word since otherwise the integrity
      // will not calculate correctly.
      if (|sram_req_rdata.mask) begin
        // Select correct word.
        if (DataXorAddr) begin : gen_data_xor_addr
          // When DataXorAddr is enabled, on a read, the address is XORed with the data fetched from
          // the memory in the underlying memory controller (e.g., flash controller). At this point,
          // the address is again removed. If the address in the read transaction has been modified,
          // e.g., due to a fault, rdata now contains faulty data, which is detected by the
          // integrity mechanism.
          rdata_tlword = {
              rdata_reshaped[sram_req_rdata.woffset][DataWidth-1:top_pkg::TL_DW],
              rdata_reshaped[sram_req_rdata.woffset][top_pkg::TL_DW-1:0] ^
                  {{(top_pkg::TL_DW-SramBusBankAW){1'b0}}, sram_addr_rdata}
          };
        end else begin: gen_no_data_xor_addr
          rdata_tlword = rdata_reshaped[sram_req_rdata.woffset];
        end
      end
    end
  end else begin : gen_rmask
    logic [DataWidth-1:0] rmask;
    always_comb begin
      rmask = '0;
      for (int i = 0 ; i < top_pkg::TL_DW/8 ; i++) begin
        rmask[8*i +: 8] = {8{sram_req_rdata.mask[i]}};
      end
    end
    // Select correct word and mask it.
    assign rdata_tlword = rdata_reshaped[sram_req_rdata.woffset] & rmask;
  end

  assign rspfifo_wdata  = '{
    data      : rdata_tlword[top_pkg::TL_DW-1:0],
    data_intg : EnableDataIntgPt ? rdata_tlword[DataWidth-1 -: DataIntgWidth] : '0,
    error     : rerror_i[1] // Only care for Uncorrectable error
  };
  assign rspfifo_rready = reqfifo_rdata.is_read & ~reqfifo_rdata.error & reqfifo_rready;

  // This module only cares about uncorrectable errors.
  logic unused_rerror;
  assign unused_rerror = rerror_i[0];

  // FIFO instance: REQ, RSP

  // ReqFIFO is to store the Access type to match to the Response data.
  //    For instance, SRAM accepts the write request but doesn't return the
  //    acknowledge. In this case, it may be hard to determine when the D
  //    response for the write data should send out if reads/writes are
  //    interleaved. So, to make it in-order (even TL-UL allows out-of-order
  //    responses), storing the request is necessary. And if the read entry
  //    is write op, it is safe to return the response right away. If it is
  //    read request, then D response is waiting until read data arrives.
  if (SecFifo) begin : gen_sec_u_reqfifo
    prim_fifo_sync_redundant #(
      .Width       (ReqFifoWidth),
      .Pass        (1'b0),
      .Depth       (Outstanding),
      .NeverClears (1'b1)
    ) u_reqfifo (
      .clk_i,
      .rst_ni,
      .clr_i   (1'b0),
      .wvalid_i(reqfifo_wvalid),
      .wready_o(reqfifo_wready),
      .wdata_i (reqfifo_wdata),
      .rvalid_o(reqfifo_rvalid),
      .rready_i(reqfifo_rready),
      .rdata_o (reqfifo_rdata),
      .full_o  (),
      .depth_o (),
      .err_o   (reqfifo_error)
    );
  end else begin: gen_no_sec_u_reqfifo
    prim_fifo_sync #(
      .Width       (ReqFifoWidth),
      .Pass        (1'b0),
      .Depth       (Outstanding),
      .NeverClears (1'b1),
      .Secure      (SecFifoPtr)
    ) u_reqfifo (
      .clk_i,
      .rst_ni,
      .clr_i   (1'b0),
      .wvalid_i(reqfifo_wvalid),
      .wready_o(reqfifo_wready),
      .wdata_i (reqfifo_wdata),
      .rvalid_o(reqfifo_rvalid),
      .rready_i(reqfifo_rready),
      .rdata_o (reqfifo_rdata),
      .full_o  (),
      .depth_o (),
      .err_o   (reqfifo_error)
    );
  end

  // sramreqfifo:
  //    While the ReqFIFO holds the request until it is sent back via TL-UL, the
  //    sramreqfifo only needs to hold the mask and word offset until the read
  //    data returns from memory.
  if (SecFifo) begin : gen_sec_u_sramreqfifo
    prim_fifo_sync_redundant #(
      .Width             (SramReqFifoWidth),
      .Pass              (1'b0),
      .Depth             (Outstanding),
      .NeverClears       (1'b1),
      .OutputZeroIfEmpty (1)
    ) u_sramreqfifo (
      .clk_i,
      .rst_ni,
      .clr_i   (1'b0),
      .wvalid_i(sramreqfifo_wvalid),
      .wready_o(sramreqfifo_wready),
      .wdata_i (sramreqfifo_wdata),
      .rvalid_o(),
      .rready_i(sramreqfifo_rready),
      .rdata_o (sramreqfifo_rdata),
      .full_o  (),
      .depth_o (),
      .err_o   (sramreqfifo_error)
    );
  end else begin : gen_no_sec_u_sramreqfifo
    prim_fifo_sync #(
      .Width             (SramReqFifoWidth),
      .Pass              (1'b0),
      .Depth             (Outstanding),
      .NeverClears       (1'b1),
      .Secure            (SecFifoPtr),
      .OutputZeroIfEmpty (1)
    ) u_sramreqfifo (
      .clk_i,
      .rst_ni,
      .clr_i   (1'b0),
      .wvalid_i(sramreqfifo_wvalid),
      .wready_o(sramreqfifo_wready),
      .wdata_i (sramreqfifo_wdata),
      .rvalid_o(),
      .rready_i(sramreqfifo_rready),
      .rdata_o (sramreqfifo_rdata),
      .full_o  (),
      .depth_o (),
      .err_o   (sramreqfifo_error)
    );
  end

  if (!DataXorAddr) begin : gen_no_data_xor_addr_fifo
    // If u_sramreqfifo doesn't contain any address data, nothing will be reading sram_addr_wdata or
    // sram_addr_rdata. Tie them off with an unused signal.
    logic unused_sram_addresses;
    assign unused_sram_addresses = ^{sram_addr_wdata, sram_addr_rdata};
  end

  // Rationale having #Outstanding depth in response FIFO.
  //    In normal case, if the host or the crossbar accepts the response data,
  //    response FIFO isn't needed. But if in any case it has a chance to be
  //    back pressured, the response FIFO should store the returned data not to
  //    lose the data from the SRAM interface. Remember, SRAM interface doesn't
  //    have back-pressure signal such as read_ready.
  if (SecFifo) begin : gen_sec_u_rspfifo
    prim_fifo_sync_redundant #(
      .Width       (RspFifoWidth),
      .Pass        (1'b1),
      .Depth       (Outstanding),
      .NeverClears (1'b1)
    ) u_rspfifo (
      .clk_i,
      .rst_ni,
      .clr_i   (1'b0),
      .wvalid_i(rspfifo_wvalid),
      .wready_o(rspfifo_wready),
      .wdata_i (rspfifo_wdata),
      .rvalid_o(rspfifo_rvalid),
      .rready_i(rspfifo_rready),
      .rdata_o (rspfifo_rdata),
      .full_o  (),
      .depth_o (),
      .err_o   (rsp_fifo_error)
    );
  end else begin : gen_no_sec_u_rspfifo
    prim_fifo_sync #(
      .Width       (RspFifoWidth),
      .Pass        (1'b1),
      .Depth       (Outstanding),
      .NeverClears (1'b1),
      .Secure      (SecFifoPtr)
    ) u_rspfifo (
      .clk_i,
      .rst_ni,
      .clr_i   (1'b0),
      .wvalid_i(rspfifo_wvalid),
      .wready_o(rspfifo_wready),
      .wdata_i (rspfifo_wdata),
      .rvalid_o(rspfifo_rvalid),
      .rready_i(rspfifo_rready),
      .rdata_o (rspfifo_rdata),
      .full_o  (),
      .depth_o (),
      .err_o   (rsp_fifo_error)
    );
  end

  // below assertion fails when SRAM rvalid is asserted even though ReqFifo is empty
  `ASSERT(rvalidHighReqFifoEmpty, rvalid_i |-> reqfifo_rvalid)

  // below assertion fails when outstanding value is too small (SRAM rvalid is asserted
  // even though the RspFifo is full)
  `ASSERT(rvalidHighWhenRspFifoFull, rvalid_i |-> rspfifo_wready)

  // If both ErrOnWrite and ErrOnRead are set, this block is useless
  `ASSERT_INIT(adapterNoReadOrWrite, (ErrOnWrite & ErrOnRead) == 0)

  `ASSERT_INIT(SramDwHasByteGranularity_A, SramDw % 8 == 0)
  `ASSERT_INIT(SramDwIsMultipleOfTlulWidth_A, SramDw % top_pkg::TL_DW == 0)
  // Either the memory has a power-of-two depth and the address width perfectly matches, or the
  // depth is not a power of two but the address width is still minimal.
  `ASSERT_INIT(SramAwCorrectlySizedForDepth_A,
      ((SramDepth & (SramDepth - 1)) == 0) ? (2**SramAw == SramDepth) :
                                             ($clog2(SramDepth) == SramAw))

  // These parameter options cannot both be true at the same time
  `ASSERT_INIT(DataIntgOptions_A, ~(EnableDataIntgGen & EnableDataIntgPt))

  // gen_addr_split_bufs takes the memory address and the XOR address from tl_i, which is only
  // correct while tl_i_int is a plain copy of tl_i.
  if (AddrSplit) begin : gen_addr_split_asserts
    `ASSERT(AddrSplitTlIntIsCopy_A, tl_i.a_valid |-> tl_i_int.a_address == tl_i.a_address)
  end

  // Make sure that outputs are defined (a special case for tl_o is explained separately below)
  `ASSERT_KNOWN(ReqOutKnown_A,   req_o  )
  `ASSERT_KNOWN(WeOutKnown_A,    we_o   )
  `ASSERT_KNOWN(AddrOutKnown_A,  addr_o )
  `ASSERT_KNOWN(WdataOutKnown_A, wdata_o)
  `ASSERT_KNOWN(WmaskOutKnown_A, wmask_o)

  // We'd like to claim that the payload of the TL output is known, but this isn't necessarily true!
  // This block is just an adapter that converts from an SRAM interface to a TL interface. To make
  // the assertion true, we need to weaken it to say that that tl_o is only X if the SRAM supplied
  // that X.
  //
  // This is a bit tricky to track because SRAM responses get stored in u_rspfifo. Assuming that the
  // FIFO doesn't manufacture X's (an assertion in prim_fifo_sync), the only stage of the path
  // needed in this file is the following:
  `ASSERT_KNOWN(TlOutValidKnown_A, tl_o.d_valid)
  `ASSERT(TlOutKnownIfFifoKnown_A, !$isunknown(rspfifo_rdata) -> !$isunknown(tl_o))

  // The definition of d_valid leads to the assertion below.
  `ASSERT(DValidNeedsReqFifoRValid_A, d_valid -> reqfifo_rvalid)
endmodule
