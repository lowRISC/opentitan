// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

`include "prim_assert.sv"

module mbx_imbx #(
  parameter int unsigned CfgSramAddrWidth = 32,
  parameter int unsigned CfgSramDataWidth = 32
) (
  input  logic                        clk_i,
  input  logic                        rst_ni,
  output logic                        imbx_state_error_o,
  output logic                        imbx_pending_o,
  output logic                        imbx_irq_ready_o,
  output logic                        imbx_irq_abort_o,
  output logic                        imbx_status_busy_update_o,
  output logic                        imbx_status_busy_o,
  output logic                        imbx_overflow_error_set_o,
  // Access to the control and status registers of the host interface
  // Writing a 1 to control.abort register clears the abort condition
  input  logic                        hostif_control_abort_clear_i,
  input  logic                        mbx_error_set_i,
  // Range configuration for the private SRAM
  input  logic                        hostif_range_valid_write_i,
  input  logic                        hostif_range_valid_i,
  input  logic [CfgSramAddrWidth-1:0] hostif_base_i,
  input  logic [CfgSramAddrWidth-1:0] hostif_limit_i,
  input  logic                        sys_read_all_i,
  // Device interface from the system side
  input  logic                        sysif_status_busy_i,
  input  logic                        sysif_control_go_set_i,
  input  logic                        sysif_control_abort_set_i,
  input  logic                        sysif_data_write_valid_i,
  // Host interface to the private SRAM
  output logic                        hostif_sram_write_req_o,
  input  logic                        hostif_sram_write_gnt_i,
  input  logic                        hostif_sram_all_vld_rcvd_i,
  output logic [CfgSramAddrWidth-1:0] hostif_sram_write_ptr_o
);
  localparam int unsigned LCFG_SRM_ADDRINC = CfgSramDataWidth / 8;

  logic [CfgSramAddrWidth-1:0] sram_write_ptr_d, sram_write_ptr_q;

  // Status signals from the FSM
  logic mbx_empty, mbx_write, mbx_read, mbx_sys_abort;

  // hostif_sram_write_req_o is actually sticky because the sys-side tlul_adapter_reg is
  // NOT ack'ed until the command is granted by the host-side tlul_adapter_host
  // RW2A = sticky from DEC/RW-stage to (srm command) ACK
  logic write_req;
  assign write_req = (mbx_empty & sysif_data_write_valid_i) |
                     (mbx_write & sysif_data_write_valid_i & (sram_write_ptr_q <= hostif_limit_i));

  // Waiting for a write request to be accepted onto the TL-UL bus; reset state if the host side
  // is acknowledging an Abort request from the SoC side.
  logic awaiting_gnt;
  assign awaiting_gnt = hostif_sram_write_req_o & ~hostif_sram_write_gnt_i &
                       ~hostif_control_abort_clear_i;

  // Raise an error if the requester tries to write beyond the limit
  assign imbx_overflow_error_set_o = mbx_write & sysif_data_write_valid_i &
                                    (sram_write_ptr_q > hostif_limit_i);

  // Create a sticky TL-UL write request until it's granted
  logic req_q;
  assign hostif_sram_write_req_o = write_req | req_q;

  prim_flop #(
    .Width(1)
  ) u_req_state (
    .clk_i ( clk_i        ),
    .rst_ni( rst_ni       ),
    .d_i   ( awaiting_gnt ),
    .q_o   ( req_q        )
  );

  // The abort requested was handled by the host. This re-initializes the write pointer
  logic host_clear_abort;
  assign host_clear_abort = hostif_control_abort_clear_i & mbx_sys_abort;

  logic load_write_ptr, advance_write_ptr;

  // Rewind the write pointer to the base
  // Note: `mbx_empty` and `advance_write_ptr` can both be asserted if bus access is granted
  // immediately on the initial word write of a message, and we must advance the write pointer.
  assign load_write_ptr = (mbx_empty & ~advance_write_ptr) | host_clear_abort |
                          (mbx_read & sys_read_all_i);

  // Advance the write pointer when the valid write command is granted by the tlul_adapter_host
  assign advance_write_ptr = hostif_sram_write_req_o & hostif_sram_write_gnt_i;

  // The SRAM address of the next write. The first DWORD of a request always goes to the base
  // address, as the write pointer can still hold its value from before a firmware-initiated reset
  // or from before the memory ranges became valid.
  logic [CfgSramAddrWidth-1:0] sram_write_addr;
  assign sram_write_addr = mbx_empty ? hostif_base_i : sram_write_ptr_q;

  always_comb begin
    sram_write_ptr_d = sram_write_ptr_q;

    if (load_write_ptr) begin
      sram_write_ptr_d = hostif_base_i;
    end else if (advance_write_ptr) begin
      sram_write_ptr_d = sram_write_addr + LCFG_SRM_ADDRINC;
    end
  end

  prim_flop_en #(
    .Width(CfgSramAddrWidth)
  ) u_sram_write_ptr (
    .clk_i ( clk_i                              ),
    .rst_ni( rst_ni                             ),
    .en_i  ( load_write_ptr | advance_write_ptr ),
    .d_i   ( sram_write_ptr_d                   ),
    .q_o   ( sram_write_ptr_q                   )
  );
  assign hostif_sram_write_ptr_o = sram_write_addr;

  // Backpressure the next write data until the current write data is granted by the TL-UL adapter
  logic set_pending, clear_pending;

  // Block the request from TL-UL until the SRAM write is complete.
  // Reset state if the host side is acknowledging an Abort request.
  assign set_pending   = write_req;
  assign clear_pending = hostif_sram_write_gnt_i | hostif_control_abort_clear_i;

  prim_flop #(
    .Width(1)
  ) u_pending (
    .clk_i ( clk_i                                           ),
    .rst_ni( rst_ni                                          ),
    .d_i   ( ~clear_pending & (set_pending | imbx_pending_o) ),
    .q_o   ( imbx_pending_o                                  )
  );

  // Busy logic
  logic imbx_set_busy, imbx_clear_busy;
  // Busy is set when the requester asserts the go bit and we are not at the same time
  // getting an abort or error request. Busy also gets set when there is an abort
  // request, as this needs to be handled, and initially when the mailbox memory ranges
  // are not yet configured
  assign imbx_set_busy  =
   (mbx_write & sysif_control_go_set_i & ~mbx_error_set_i & ~sysif_control_abort_set_i) |
   sysif_control_abort_set_i | ~hostif_range_valid_i;

  // Clear the busy signal if
  // - the private SRAM range becomes valid, except while a SoC abort waits for its
  //   acknowledgement: busy tells the requester that the abort is still being handled
  // - all data has been been read from the outbound mailbox
  // - the host acknowledges an abort request from the sys
  assign imbx_clear_busy = (hostif_range_valid_write_i & hostif_range_valid_i & ~mbx_sys_abort) |
                           sys_read_all_i                                                       |
                           hostif_control_abort_clear_i;

  // External busy update interface. A firmware-initiated reset overrules a set on the same
  // clock edge, so that the mailbox ends up idle with busy clear while the ranges are valid.
  assign imbx_status_busy_update_o = imbx_set_busy | imbx_clear_busy;
  assign imbx_status_busy_o        = imbx_set_busy &
                                     ~(hostif_control_abort_clear_i & hostif_range_valid_i);

  mbx_fsm #(
    .CfgOmbx ( 0 )
  ) u_mbxfsm(
    .clk_i                     ( clk_i                        ),
    .rst_ni                    ( rst_ni                       ),
    .mbx_range_valid_i         ( hostif_range_valid_i         ),
    .hostif_abort_ack_i        ( hostif_control_abort_clear_i ),
    .mbx_error_set_i           ( mbx_error_set_i              ),
    .sysif_control_abort_set_i ( sysif_control_abort_set_i    ),
    .sys_read_all_i            ( sys_read_all_i               ),
    .writer_close_mbx_i        ( sysif_control_go_set_i       ),
    .writer_last_word_written_i( hostif_sram_all_vld_rcvd_i   ),
    .writer_write_valid_i      ( sysif_data_write_valid_i     ),
    // Status signals
    .mbx_empty_o               ( mbx_empty                    ),
    .mbx_write_o               ( mbx_write                    ),
    .mbx_read_o                ( mbx_read                     ),
    .mbx_sys_abort_o           ( mbx_sys_abort                ),
    .mbx_ready_update_o        (                              ),
    .mbx_ready_o               (                              ),
    .mbx_irq_ready_o           ( imbx_irq_ready_o             ),
    .mbx_irq_abort_o           ( imbx_irq_abort_o             ),
    .mbx_state_error_o         ( imbx_state_error_o           )
  );

  //////////////////////////////////////////////////////////////////////////////
  // Assertions
  //////////////////////////////////////////////////////////////////////////////

  // Don't write to the mailbox if it is full
  `ASSERT_NEVER(NeverWriteMbxIfFull_A, hostif_sram_write_req_o &
                (sram_write_addr > hostif_limit_i))

  // A granted write by the host adapter must advance the write pointer past the address it wrote,
  // unless it's being reloaded because an abort request has been processed.
  `ASSERT_IF(GntMustAdvanceWritePtr_A, (advance_write_ptr &
             (sram_write_ptr_d == sram_write_addr + LCFG_SRM_ADDRINC)) | host_clear_abort,
             hostif_sram_write_gnt_i)

  // Ready IRQ to core should not be asserted whilst there is still pending write traffic
  `ASSERT_NEVER(WrEverythingBeforeReadyIRQ, imbx_irq_ready_o &
                hostif_sram_write_req_o & ~hostif_sram_write_gnt_i)

  // The write pointer should not be advanced if the request has not yet been granted.
  `ASSERT_IF(WrPtrShouldNotAdvanceIfNoAck_A, hostif_sram_write_gnt_i,
             advance_write_ptr & imbx_pending_o)

  // An idle inbox with valid memory ranges is never busy. Busy clears at the end of the cycle in
  // which ADDRESS_RANGE_VALID is written, so that cycle is excluded.
  `ASSERT(EmptyMbxNotBusy_A, mbx_empty & ~hostif_range_valid_write_i |-> ~sysif_status_busy_i)

  // A SoC abort always reaches the firmware: unless a firmware-initiated reset happens on the same
  // clock edge, it takes the inbox to the abort state.
  `ASSERT(SocAbortReachesFw_A, sysif_control_abort_set_i & ~hostif_control_abort_clear_i |=>
          mbx_sys_abort)

  // A SoC abort keeps busy set until the firmware acknowledges it.
  `ASSERT(SysAbortKeepsBusy_A, mbx_sys_abort |-> sysif_status_busy_i)

endmodule
