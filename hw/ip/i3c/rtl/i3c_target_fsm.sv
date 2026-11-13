// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// Target Core state machine for responding to Common Command Codes and Private Reads/Writes.
// This is also responsible for issuing In-Band Interrupts onto the I3C bus, and Asynchronous Events
// back to the software.
module i3c_target_fsm
  import i3c_consts_pkg::*;
  import i3c_pkg::*;
  import i3c_reg_pkg::*;
  import i3c_target_pkg::*;
  import i3c_targ_ext_pkg::*;
#(
  // Number of target(s) presented simultaneously on the I3C bus, including the Standby Controller.
  parameter int unsigned NumTargets = 2,
  parameter int unsigned DataWidth  = 32,
  parameter int unsigned FIFODepthW = i3c_fifo_pkg::DepthW,
  parameter bit          TargetExt  = 1'b0,

  // Derived parameters.
  // Mask of the Virtual Targets implemented by this instance.
  localparam logic [MaxTargets-1:0] TargPresent = MaxTargets'({NumTargets{1'b1}})
) (
  input                     clk_i,
  input                     rst_ni,

  // Reset for transceiver logic.
  input                     trx_rst_ni,

  // Control inputs.
  input                     enable_i,
  input                     sw_reset_i,
  input                     async_evt_rst_i,
  input                     target_rst_det_i,

  // Configuration.
  input  i3c_reg2hw_t       reg2hw_i,
  input               [1:0] stby_cr_enable_init_i,
  input                     stby_cr_cr_req_send_i,
  input               [7:0] stby_cr_dcr_i,
  input               [7:0] stby_cr_bcr_i,
  input              [47:0] stby_cr_pid_i,
  input  i3c_rstact_e       rstact_i, // TODO: Currently unused

  // Status information.
  output logic              virt_targ_det_o,

  // Updating configuration.
  //
  // - for the majority of cases, only the state information pertaining to existing
  //   Virtual Targets is consulted or modified.
  output   [NumTargets-1:0] dynaddr_de_o,
  output                    dynaddr_valid_d_o,
  output              [6:0] dynaddr_d_o[NumTargets],
  output   [NumTargets-1:0] mwl_de_o,
  output   [NumTargets-1:0] mrl_de_o,
  output   [NumTargets-1:0] ibi_de_o,
  output             [15:0] mwl_d_o,
  output             [15:0] mrl_d_o,
  output              [7:0] ibi_d_o,
  output i3c_endis_event_t  endis_event_o,
  // Update the RSTACT in response to CCC.
  output                    rstact_de_o,
  output i3c_rstact_e       rstact_d_o,
  output                    grp_addr_de_o[MaxGroups],
  output                    grp_targ_de_o[MaxGroups],
  output              [6:0] grp_addr_d_o[MaxGroups],
  output   [MaxTargets-1:0] grp_targ_d_o[MaxGroups],  // All VTs, present or not.
  output   [NumTargets-1:0] act_state_de_o,
  output              [1:0] act_state_d_o,
  output   [NumTargets-1:0] endxfer_cand_de_o,
  output              [2:0] endxfer_cand_d_o,
  output   [NumTargets-1:0] endxfer_de_o,
  output              [2:0] endxfer_d_o[NumTargets],
  output                    vend_test_mode_o,
  output                    protocol_error_o,

  // Heart beat signal.
  output                    heart_beat_o,

  // Bus signals, already synchronized to the IP clock domain.
  input                     scl_i,
  input                     sda_i,
  // Bus status signals.
  // TODO: bus_avail_i currently unused
  input                     bus_avail_i,
  input                     bus_idle_i,

  // Standby Controller enabled?
  input                     stby_cr_enabled_i,

  // Target device descriptions.
  input  i3c_targ_dev_t     targ_dev_i[NumTargets],

  // Start request to the transceiver.
  // - SDA lowered to request Start signaling, and partial address phase.
  output                    sreq_sda_od_en_o,
  output                    sreq_sda_o,

  // Status indications from the transceiver.
  input                     rep_start_det_i,
  input                     stop_det_i,
  input                     ddr_mode_i,

  // Transmission from Virtual Target(s) suspended.
  output   [NumTargets-1:0] suspend_tx_o,
  // IBI Transmission suspended.
  output                    ibi_suspend_tx_o,
  // Clear the Abort status when transmission is resumed.
  output   [NumTargets-1:0] abort_clr_o,
  output                    ibi_abort_clr_o,

  // Transmission Descriptor access.
  output                    tx_desc_rready_o[NumTargets],
  input                     tx_desc_rvalid_i[NumTargets],
  input     [DataWidth-1:0] tx_desc_rdata_i[NumTargets],
  input                     tx_desc_rempty_i[NumTargets],
  input      [FIFODepthW:0] tx_desc_rused_i[NumTargets],

  // Reception Descriptor access.
  output                    rx_desc_wvalid_o,
  output    [DataWidth-1:0] rx_desc_wdata_o,
  input                     rx_desc_wready_i,
  // TODO: wused/wfull below currently unused.
  input      [FIFODepthW:0] rx_desc_wused_i,
  input                     rx_desc_wfull_i,

  // In-Band Interrupt Descriptor access.
  output                    ibi_desc_rready_o,
  input                     ibi_desc_rvalid_i,
  input     [DataWidth-1:0] ibi_desc_rdata_i,
  input                     ibi_desc_rempty_i,

  // Reading from Tx Data Buffers.
  output                    txbuf_rready_o[NumTargets],
  input                     txbuf_rvalid_i[NumTargets],
  input     [DataWidth-1:0] txbuf_rdata_i[NumTargets],
  input                     txbuf_rempty_i[NumTargets],
  input      [FIFODepthW:0] txbuf_rused_i[NumTargets],

  // In-Band Interrupt reading.
  output                    ibi_rready_o,
  input                     ibi_rvalid_i,
  input     [DataWidth-1:0] ibi_rdata_i,
  input                     ibi_rempty_i,
  // TODO: rused currently unused
  input      [FIFODepthW:0] ibi_rused_i,

  // Retrying of NACKed IBIs.
  output                    ibi_nacked_o,
  input                     ibi_retry_i,

  // Transmit data for Private Read transfers.
  output logic              txd_toggle_o[NumTargets],
  input                     txd_toggle_i[NumTargets],
  output i3c_targ_trx_txd_t txd_data_o[NumTargets],

  // Transmit data for Direct Read CCCs.
  output logic              txc_toggle_o,
  input                     txc_toggle_i,
  output i3c_targ_trx_txc_t txc_data_o,

  // Arbitration requests to the transceiver.
  output logic              arb_toggle_o,
  input                     arb_toggle_i,
  output i3c_targ_trx_arb_t arb_data_o,

  // Received data, from the transceiver logic; Private Write transfers and CCC handling.
  input                     trx_rvalid_i,
  input  i3c_targ_trx_rxd_t trx_rxd_i,
  output logic              trx_rready_o,

  // Writing to Rx Data Buffer.
  output                    rxbuf_wvalid_o,
  output    [DataWidth-1:0] rxbuf_wdata_o,
  input                     rxbuf_wready_i,
  input      [FIFODepthW:0] rxbuf_wavail_i, // TODO: Currently unused.

  // Asynchronous Event Queue.
  output                    async_wvalid_o,
  output    [DataWidth-1:0] async_wdata_o,
  input                     async_wready_i,

  // Setting the Standby Controller Dynamic Address.
  output                    stby_cr_dynaddr_de_o,
  output              [7:0] stby_cr_dynaddr_d_o,  // Validity indicator in MSB.

  // Broadcast CCCs received in Standby Controller mode.
  output                    stby_bcst_wvalid_o,
  output    [DataWidth-1:0] stby_bcst_wdata_o,
  input                     stby_bcst_wready_i, // TODO: Currently unused.

  // Error events.
  output                    async_evt_ovf_o,
  output                    rx_buffer_ovf_o,
  output                    rx_desc_ovf_o,
  output                    transfer_err_o,
  output                    transfer_aborted_o,

  // Data sink status signals.
  output       [BufAddrW:0] sink_dwords_left_o,
  output                    sink_active_o,
  output                    sink_error_o,

  // Extension hardware.
  output                    ext_present_o,
  output             [15:0] ext_info_o,
  input  i3c_reg2targ_ext_t ext_reg2hw_i,
  output i3c_targ_ext2reg_t ext_hw2reg_o,

  // Diagnostic visibility into Target core state.
  output              [7:0] fsm_state_o
);

  import i3c_async_event_pkg::*;
  import i3c_targ_ccc_pkg::*;
  import i3c_tti_pkg::*;

  // Local parameters.
  // - width of an index over the implemented Virtual Targets; among other uses, this sizes the
  //   DAA arbiter index, which must match `prim_arbiter_fixed`.
  localparam int unsigned Log2NT = prim_util_pkg::vbits(NumTargets);
  // - width of a group index [0,MaxGroups).
  localparam int unsigned MaxGroupsW  = $clog2(MaxGroups);

  // Additional Target info required by the Target Core logic; this is required for CCC handling,
  // but not needed by the transceiver logic.
  i3c_targ_info_t targ_info[NumTargets];
  always_comb begin : drv_targ_info
    for (int unsigned t = 0; t < NumTargets; t++) begin
      targ_info[t] = 'b0;
      targ_info[t].dcr =  reg2hw_i.targ_char[t].dcr.q;
      targ_info[t].bcr =  reg2hw_i.targ_char[t].bcr.q;
      targ_info[t].pid = {reg2hw_i.targ_char[t].pid_hi.q, reg2hw_i.targ_pid_lo[t].q};
    end
    // The Standby Controller configuration may override Target 0 register configuration.
    if (stby_cr_enabled_i) begin
      targ_info[0].dcr = stby_cr_dcr_i;
      targ_info[0].bcr = stby_cr_bcr_i;
      targ_info[0].pid = stby_cr_pid_i;
    end
  end

  // Which Virtual Targets have been configured to provide an IBI payload (including MDB)?
  // - if an IBI payload is not supported, Pending Read Notifications also cannot be sent.
  logic [NumTargets-1:0] targ_payload_cfg;
  for (genvar t = 0; t < NumTargets; t++) begin : gen_payload_cfg
    assign targ_payload_cfg[t] = reg2hw_i.targ_char[t].bcr.q[2];
  end

  // Format the supplied unit data ready for HDR-DDR transmission; this is used to populate
  // both `i3c_targ_trx_txd_t` (Private Read transfers) and `i3c_targ_trx_txc_t` (Direct Read CCCs).
  //
  // TODO: This should perhaps be a function instead; some tools are unhappy with tasks.
  // If re-expressed, handle `rdata_first` externally, since it is not required for CCC/IBI traffic.
  // function automatic logic [19:0] fmt_data_out();
  task automatic fmt_data_out(output logic [8:0] data_nq, output logic [8:0] data_pq,
                              output logic [1:0] rlast, input logic [15:0] unit_data,
                              input logic rdata_first, input logic [1:0] unit_rlast);
    data_nq[8] = 1'b1;
    data_pq[8] = !rdata_first;
    for (int unsigned b = 4; b < 8; b++) begin
      data_nq[b] = unit_data[2*b-7];
      data_pq[b] = unit_data[2*b-8];
    end
    // Ensure that the LS byte of a 16-bit HDR-DDR word is zero if the MS byte is the last byte.
    // - if `unit_rlast[0]` is set, the last valid byte is in `unit_data[7:0]`.
    for (int unsigned b = 0; b < 4; b++) begin
      data_nq[b] = unit_data[2*b+9] & ~unit_rlast[0];
      data_pq[b] = unit_data[2*b+8] & ~unit_rlast[0];
    end
    rlast = unit_rlast;
  endtask

  // Interface to Command Command Code handling.
  i3c_targ_ccc_req_t ccc_req;
  i3c_targ_ccc_rsp_t ccc_rsp;

  // Register state for CCC handling.
  logic [TargCRWidth-1:0] reg_state[TargCR_Count];

  // There is a single 'Virtual Target Detect' bit that is shared among all Virtual Targets
  // (I3C Basic 4.3.7.3.23.2); a Controller may use this to correlate the Virtual Targets.
  logic virt_targ_det;
  always_ff @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni) virt_targ_det <= 1'b0;
    else if (sw_reset_i) virt_targ_det <= 1'b0;
    // TODO(#31337): Other conditions can modify the programmed Reset Action.
    else if (rstact_de_o && rstact_d_o inside {RstAct_VirtualTargDet, RstAct_NoReset}) begin
      if (rstact_d_o == RstAct_NoReset)             virt_targ_det <= 1'b0; // Clear reset action
      else if (rstact_d_o == RstAct_VirtualTargDet) virt_targ_det <= 1'b1; // Set reset action
    end
  end
  assign virt_targ_det_o = virt_targ_det;

  // Vendor Test Mode active/inactive?
  // - this state bit is the only part implemented in hardware; the provision of a random PID is the
  //   responsibility of software.
  logic vend_test_mode_q;
  logic test_mode_de;
  logic test_mode_d;
  always_ff @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni) vend_test_mode_q <= 1'b0;
    else if (sw_reset_i) vend_test_mode_q <= 1'b0;
    else if (test_mode_de) vend_test_mode_q <= test_mode_d;
  end
  assign vend_test_mode_o = vend_test_mode_q;  // to register interface.

  // Protocol Error state.
  logic protocol_error_q;
  logic protocol_error_de;
  logic protocol_error_d;
  always_ff @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni) protocol_error_q <= 1'b0;
    else if (sw_reset_i) protocol_error_q <= 1'b0;
    else if (protocol_error_de) protocol_error_q <= protocol_error_d;
  end
  assign protocol_error_o = protocol_error_q;  // to register interface.

  // TODO(#31333): Protocol errors are not yet detected/set; only the GETSTATUS-triggered clear
  // (Table 27) is connected so far (from the Target CCC handling below).
  logic protocol_error_de_ccc;
  logic protocol_error_d_ccc;
  assign protocol_error_de = protocol_error_de_ccc;
  assign protocol_error_d  = protocol_error_d_ccc;

  // Under software control, the hardware may read and drop DWORDs from any transmit data buffer or
  // descriptor queue.
  // - for each transmission path, the data buffer is at the even-numbered index and the descriptor
  //   queue is odd-indexed.
  // - IBI is source 0, so that it does not vary with the number of configured targets.
  localparam int unsigned SinkBuffers = (MaxTargets + 1) * 2;  // One extra pair for IBI; offset 0.
  logic [SinkBuffers-1:0] sink_rready;

  // Virtual Targets may transmit IBIs only when they are enabled and a Dynamic Address has been
  // assigned.
  logic [NumTargets-1:0] ibi_targ_en;

  // Are there any Pending Read Notifications?
  // - special descriptors are introduced into the Tx Desc queue before the Transfers themselves,
  //   but there must be an ensuing descriptor (assumed to be a Tx Descriptor) before they can be
  //   processed.
  logic [NumTargets-1:0] prn_dispatch;
  // Tx Descriptors and their validity indicators.
  logic [NumTargets-1:0] tx_desc_valid;
  i3c_tti_tx_desc_t tx_desc[NumTargets];

  // Is an I3C bus arbitration request still pending?
  // - an arbitration datum is accepted when it is _no longer required_ by the transceiver, so in
  //   the case of an arbitration request that carries the MDB, acceptance occurs once the MDB has
  //   been captured and is ready to be transmitted; this guves us time to prepare the next datum.
  logic prev_arb_toggle, arb_accepted;
  assign arb_accepted = arb_toggle_i ^ prev_arb_toggle;

  // Completion signals to IBI sources.
  logic [NumTargets+1:0] ibi_tx_complete;

  // The single physical Target and FSM implement a number of Virtual Targets.
  // - each Virtual Target has its own Transmit Data Buffer and Tx Descriptor Queue in order to
  //   be ready to respond promptly to a Private Read transfer from the Active Controller.
  // - Tx Descriptor and Tx Data word are prefetched from shared storage and handled here.
  for (genvar t = 0; t < NumTargets; t++) begin : gen_txd
    logic        prn_desc_avail;
    logic        tx_desc_consumed;
    logic        tx_desc_avail;
    logic  [3:0] tx_start_thld;
    logic        tx_thld_reached;
    logic        tx_desc_len_reached;
    logic        tx_suspended;
    logic [15:0] tx_data_len;
    logic        tx_active;
    logic        tx_start;
    logic        unit_valid;
    logic        unit_ready;
    logic [15:0] unit_data;

    // Reinterpret as a descriptor.
    assign tx_desc[t] = i3c_tti_tx_desc_t'(tx_desc_rdata_i[t]);
    // Descriptor is valid if it is a Pending Read Notification or it's a regular transmission
    // having a valid length. Respect the MRL value specified by the Active Controller for Private
    // Read Transfers.
    // Note that if a Virtual Target has been configured for no IBI payload, PRNs cannot be sent.
    assign tx_desc_valid[t] = tx_desc[t].prn.notify ? (targ_payload_cfg[t] &
                                                       ~&tx_desc[t].prn.len) :  // 0-2 bytes only.
                            (|tx_desc[t].tx.data_length &&
                              tx_desc[t].tx.data_length <= reg2hw_i.targ_rw_len[t].mrl.q);
    // TODO(#31337): Aborting is not yet implemented.
    assign tx_suspended = reg2hw_i.targ_pio_control.tx_suspended.q[t];

    // Have we enough data available to commence transmission? Fire on either
    // - At least as many DWORDs in buffer as dictated in descriptor, or
    // - At least as many DWORDs in buffer as dictated by tx threshold (threshold is power-of-two)
    assign tx_start_thld       = reg2hw_i.targ_tx_thld_ctrl[t].tx_start_thld.q;
    assign tx_desc_len_reached = 16'({txbuf_rused_i[t], 2'b00}) >= tx_desc[t].tx.data_length;
    assign tx_thld_reached     = |(txbuf_rused_i[t][FIFODepthW:1] >> tx_start_thld);

    assign tx_start = (tx_desc_len_reached || tx_thld_reached) && !tx_suspended;

    // Is this Tx Descriptor describing a Read Transfer?
    // - Note: this does not mean that it's been validated.
    assign tx_desc_avail = tx_desc_rvalid_i[t] & !tx_desc[t].tx.notify;
    // Maybe it's a Pending Read Notification?
    assign prn_desc_avail = tx_desc_rvalid_i[t] & tx_desc[t].tx.notify;

    // PRNs are not considered eligible for dispatch until there is at least another queued
    // descriptor available; this avoids a race in which the Active Controller could be notified
    // of Private Read data that is not yet available.
    // - PRNs use the IBI mechanism so may only be dispatched when that is usable.
    assign prn_dispatch[t] = prn_desc_avail & ibi_targ_en[t] & tx_desc_valid[t] &
                            |(tx_desc_rused_i[t] >> 1);

    // Decompose the message buffer data into individual data units for transmission.
    // - note that we don't know whether the Private Read data will be collected in SDR or
    //   HDR-DDR mode, so we must present 16 bits and then consume the data in response to
    //   the bus mode indicated at the moment of transmission.
    i3c_dword_splitter u_dword_split (
      .clk_i     (clk_i),
      .rst_ni    (rst_ni),

      .clr_i     (sw_reset_i | tx_desc_consumed),
      .enable_i  (enable_i),

      // Input DWORDs.
      // - full DWORDs are supplied and `clr_i` is then asserted at the end of the transfer;
      //   this also supports easier recovery.
      .valid_i   (txbuf_rvalid_i[t] & txbuf_rready_o[t]),
      .data_i    (txbuf_rdata_i[t]),

      // Output data units.
      .valid_o   (unit_valid),
      .ready_i   (unit_ready),
      .ddr_mode_i(ddr_mode_i),
      .data_o    (unit_data)
    );

    // Collect DWORD from buffer.
    assign txbuf_rready_o[t] = &{enable_i, tx_desc_avail, !unit_valid, tx_start | tx_active} |
                                (enable_i & sink_rready[2 * (t + 1)]);  // Data Sink.

    // Since we are driving data into an irregularly-clocked domain, new data is supplied by
    // inverting a toggle signal and waiting for it to be echoed back to us.
    logic prev_txd_toggle;
    assign txd_toggle_o[t] = (unit_valid & |tx_data_len) ^ prev_txd_toggle;

    logic rdata_first;
    always_ff @(posedge clk_i or negedge rst_ni) begin
      if (!rst_ni) begin
        prev_txd_toggle <= 1'b0;
        rdata_first <= 1'b1;
      end else if (sw_reset_i) begin
        prev_txd_toggle <= 1'b0;
        rdata_first <= 1'b1;
      end else if (unit_valid & unit_ready) begin
        prev_txd_toggle <= !prev_txd_toggle;
        rdata_first <= 1'b0;
      end else if (&{tx_desc_avail, tx_desc_valid[t], tx_start, !tx_active}) begin
        rdata_first <= 1'b1;
      end
    end
    assign unit_ready = txd_toggle_i[t] ^ prev_txd_toggle;

    // We do not initially know the reception mode (SDR or HDR-DDR) so must provide two 'last byte'
    // indications and leave the transceiver logic to decide whether this concludes the transfer.
    wire  [1:0] unit_rlast = {tx_data_len <= 16'h2, tx_data_len < 16'h2};
    wire [15:0] unit_bytes = {14'b0, ddr_mode_i, !ddr_mode_i};
    wire rlast = unit_rlast[0] | (ddr_mode_i & unit_rlast[1]);   // tx_data_len <= unit_bytes
    always_ff @(posedge clk_i or negedge rst_ni) begin
      if (!rst_ni) begin
        tx_active   <= 1'b0;
        tx_data_len <= 'b0;
      end else if (sw_reset_i) begin
        tx_active   <= 1'b0;
        // Tx data length will be collected when we have something to transmit.
      end else if (enable_i) begin
        if (&{tx_desc_avail, tx_desc_valid[t], tx_start, !tx_active}) begin
          tx_active   <= 1'b1;
          tx_data_len <= tx_desc[t].tx.data_length;
        end else if (tx_active & unit_ready) begin
          // This ensures that `tx_data_len` returns to zero, even if the requested data length is
          // not a multiple of the transfer unit.
          tx_data_len <= {16{!rlast}} & (tx_data_len - unit_bytes);
          // TODO(#31337): I guess we don't have a verdict until there's a reply from the
          // transceiver, so keep tx_active asserted?
          tx_active   <= !rlast;
        end
      end
    end

    // Data for Read Transfers is supplied in anticipation of HDR-DDR collection, and the
    // transceiver reformats it for SDR collection if required.
    always_comb begin : drv_txd_data
      txd_data_o[t] = 'b0;
      fmt_data_out(txd_data_o[t].rdata_nq, txd_data_o[t].rdata_pq, txd_data_o[t].rlast,
                   unit_data, rdata_first, unit_rlast);
    end

    // Consume the descriptor only when all data has been presented for transmission and it is no
    // longer required, or if it's invalid.
    // TODO(#31337): We must receive some kind of verdict from the transceiver, not just wait until
    // accepted
    assign tx_desc_consumed = tx_desc_avail & (tx_suspended | &{tx_active, rlast, unit_ready});
    assign tx_desc_rready_o[t] = enable_i &
                               |{tx_desc_consumed,               // Private Read transfer.
                                 ibi_tx_complete[t + 2],         // Pending Read Notification.
                                 sink_rready[2 * (t + 1) + 1]};  // Data Sink.

    // Suspend transmissions from this Virtual Target in the event of an error.
    // TODO(#31337): This covers only invalid descriptors at present; transmission failures shall
    // also lead to suspension.
    assign suspend_tx_o[t] = tx_desc_rvalid_i[t] & !tx_desc_valid[t];
    // Clear the 'Abort' status when resuming.
    assign abort_clr_o[t]  = reg2hw_i.targ_pio_control.tx_suspended.qe &
                             reg2hw_i.targ_pio_control.tx_suspended.q[t];
  end

  // Similarly, we supply data for Direct GET CCCs using another inverting toggle.
  logic prev_txc_toggle;
  assign txc_toggle_o = ccc_rsp.req_cvalid ^ prev_txc_toggle;

  // We want to supply the next data as soon as possible.
  wire ccc_unit_ready = txc_toggle_i ^ prev_txc_toggle;

  always_ff @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni) prev_txc_toggle <= 1'b0;
    else if (sw_reset_i) prev_txc_toggle <= 1'b0;
    else if (enable_i & ccc_rsp.req_cvalid & ccc_unit_ready) prev_txc_toggle <= !prev_txc_toggle;
  end

  // Steer the DAA properties of the Virtual Target that won internal arbitration onto the first
  // lane of the CCC read data to the transceiver; the transceiver will always use that lane for
  // ENTDAA responses. This avoids introducing MUXing on all lanes.
  logic [Log2NT-1:0] daa_targ_id;
  logic daa_targ_valid;
  wire ccc_daa_steer = (reg_state[TargCR_CCC] == ENTDAA) & daa_targ_valid;

  // Direct Read CCC data for all Targets.
  always_comb begin : drv_txc_data
    // Slices belonging to Virtual Targets that are not present keep this default of zero.
    // Note: we do not support CCC handling in HDR-DDR mode, just SDR modes.
    txc_data_o = 'b0;

    // The first channel carries DAA information too.
    // - CCC logic returns the DAA information for all of the target because it is known at this
    //   point which will win.
    fmt_data_out(txc_data_o.rdata_nq[0], txc_data_o.rdata_pq[0], txc_data_o.rlast[0],
                 {8'b0, ccc_rsp.req_cdata[ccc_daa_steer ? daa_targ_id : 'b0]},
                  1'b0, {1'b0, ccc_rsp.req_clast});

    // Other channels just carry the regular CCC read data.
    for (int unsigned t = 1; t < NumTargets; t++) begin
      fmt_data_out(txc_data_o.rdata_nq[t], txc_data_o.rdata_pq[t], txc_data_o.rlast[t],
                   {8'b0, ccc_rsp.req_cdata[t]}, 1'b0, {1'b0, ccc_rsp.req_clast});
    end
  end

  // A very simple FSM mediates the handling of Common Command Codes (CCCs).
  typedef enum logic [2:0] {
    Inactive,
    // TODO(#31337): Idle may imply that the VT has become enabled and shall respond to queues?
    Idle,

    PrivXfer,
    // PrivRead,
    // PrivWrite,

    // --- IBI delivery ---
    IBI,

    // --- CCC handling ---
    CCC,
    CCC_Tx,
    CCC_Sr,  // repeated start (Sr)
    CCC_P    // stoP
  } state_e;

  // Current and next states.
  state_e state_q, state_d;
  // Index for CCC transmission; we must count the bytes here, whereas for reception the transceiver
  // logic does that for us.
  logic [3:0] ccc_txd_idx;

  wire ccc_active  = state_q inside {CCC, CCC_Tx, CCC_Sr, CCC_P};
  wire ccc_enabled = enable_i & ccc_active;


  logic ccc_rready, prv_rready;

  // Data received from the transceiver logic may be destined for either the Rx buffer or the
  // CCC handling.
  wire ccc_rvalid = trx_rvalid_i & |{// Just starting CCC handling.
                                     state_q == Inactive && trx_rxd_i.ccc_state == CCC_Setup,
                                     // CCC handling is ongoing.
                                     ccc_active};
  wire prv_rvalid = trx_rvalid_i & !ccc_rvalid;

  // Accept responses immediately.
  // TODO(#31333): we should still be detecting and reporting any data loss here, e.g. unresponsive
  // Rx data buffer. Buffer may be full, in particular.
  assign prv_rready = prv_rvalid;

  // TODO(#31333): May need to handle buffer full conditions here; async event queue, perhaps rx
  // buffer for some very specific CCCs with large payloads such as DEFTGTS?
  assign ccc_rready = ccc_rvalid;

  assign trx_rready_o = ccc_rready | prv_rready;

  // Entering CCC Tx in response to a Direct Read request?
  logic ccc_tx_start;

  // Transition to the next state?
  // Note: this is overkill at present since the _trx logic is tracking CCC segments and counting
  // the bytes within each; it just passes this information to us.
  logic proceed;
  always_comb begin : drv_proceed
    proceed = 1'b0;
    unique case (state_q)
      Inactive: proceed = trx_rvalid_i;
      PrivXfer: proceed = stop_det_i;  // TODO(#31337): Want to define here what happens w.r.t. Sr?
                                       //  Important e.g., for the legal combination of
                                       //  S | Addr+W | RegAddr | Sr | Addr+R | ReadData | P
      // TODO(#31333): Shall likely want error-handling.
      CCC:      proceed = ccc_tx_start | stop_det_i | rep_start_det_i;
      CCC_Tx:   proceed = ccc_unit_ready | stop_det_i | rep_start_det_i;
      // All other states are immediately responsive.
      default:  proceed = 1'b1;
    endcase
  end

  always_comb begin
    state_d = state_q;
    unique case (state_q)
      Inactive: begin
          unique case (trx_rxd_i.ccc_state)
            CCC_Setup: state_d = CCC;
            default:   state_d = PrivXfer;
          endcase
        end
      PrivXfer: state_d = Inactive;
      CCC:      state_d = stop_det_i ? CCC_P  :
                     rep_start_det_i ? CCC_Sr : CCC_Tx;
      // TODO(#31333): ENTDAA perhaps requires a transmission back to CCC?
      CCC_Tx:   state_d = stop_det_i ? CCC_P  :
                     rep_start_det_i ? CCC_Sr : (ccc_rsp.req_clast ? CCC : CCC_Tx);
      CCC_Sr:   state_d = CCC;
      CCC_P:    state_d = Inactive;
      default:  state_d = Inactive;
    endcase
  end

  // Target core state machine.
  always_ff @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni) begin
      state_q <= Inactive;
      ccc_txd_idx <= 'b0;
    end else if (sw_reset_i) begin
      state_q <= Inactive;
      ccc_txd_idx <= 'b0;
    end else if (enable_i & proceed) begin  // The progress of the state machine is conditional.
      state_q <= state_d;
      // We must track the current position within transmitted data, for the CCC decoding to use.
      ccc_txd_idx <= ccc_tx_start ? 'b1 : (ccc_txd_idx + ccc_unit_ready);
    end
  end

  // We must start prefetching the read data before the address has been matched.
  // TODO(#31337): Once basically working, I think we need to re-express this - perhaps with the
  // cooperation of the _trx logic - as additional states to indicate whether we're in a
  // read-prefetching segment, a write segment or a setup segment.
  wire ccc_rd_prefetch = direct_get(reg_state[TargCR_CCC]) &&
                         (trx_rxd_i.ccc_state inside {CCC_SegAddr, CCC_SegData});

  assign ccc_tx_start = &{trx_rvalid_i, trx_rxd_i.sr, ccc_rd_prefetch};

  // Construction of request to the CCC handling.
  always_comb begin : drv_ccc_req
    ccc_req = 'b0;
    // TODO(#31337): We could action the P a cycle earlier and drop the additional states?
    // Is there potential for the P to leapfrog the final byte, in which case we
    // perhaps use _P to retain that information and treat `trx_rvalid_i` the same in
    // each state?
    unique case (state_q)
      Inactive: ccc_req.en = trx_rvalid_i & (trx_rxd_i.ccc_state == CCC_Setup);
      CCC:      ccc_req.en = trx_rvalid_i;
      CCC_Tx:   ccc_req.en = ccc_unit_ready;
      CCC_Sr,
      CCC_P:    ccc_req.en = 1'b1;
      default:  ccc_req.en = 1'b0;
    endcase
    // The transceiver logic has already done the CCC phase and index tracking for us.
    // TODO(#31337): Presently the Sr and P processing relies on - for example - the idx being
    //       stable, we may need to capture it, to be certain of the segment/phase length.
    ccc_req.idx = ccc_rd_prefetch + (trx_rxd_i.ccc_state == CCC_SegData) + trx_rxd_i.ccc_idx[3:0];
    unique case (state_q)
      Inactive,
      CCC: begin
        if (trx_rxd_i.sr) begin
          if (ccc_rd_prefetch) begin
            // We must start prefetching the read data before the address has been matched.
            ccc_req.rsn = TargCRsn_TxD;
            ccc_req.idx = 'b0;
          end else ccc_req.rsn = TargCRsn_Sr;
        end else ccc_req.rsn = trx_rxd_i.rnw  ? TargCRsn_TxD : TargCRsn_RxD;
      end
      CCC_Tx: begin
        ccc_req.rsn = TargCRsn_TxD;
        ccc_req.idx = ccc_txd_idx;
      end
      CCC_Sr: ccc_req.rsn = TargCRsn_Sr;
      CCC_P:  ccc_req.rsn = TargCRsn_P;
      default: begin end
    endcase
    ccc_req.sr    = (trx_rxd_i.ccc_state != CCC_Setup);
    ccc_req.rnw   = trx_rxd_i.rnw;
    ccc_req.re    = (state_q == CCC);
    ccc_req.rdata = trx_rxd_i.wdata[7:0];
    // Additional information for the addressing phase (following Sr); the transceiver logic has
    // already done the address matching for us.
    ccc_req.targ_id  = trx_rxd_i.targ_id;
    ccc_req.is_group = trx_rxd_i.is_group;
  end

  // Diagnostic visibility.
  assign fsm_state_o = 8'(state_q);

  // Updating of CCC register state.
  always_ff @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni) begin
      // Register state is zero-initialized but nothing shall depend upon it; no sw reset required.
      for (int unsigned r = 0; r < TargCR_Count; r++) reg_state[r] <= 'b0;
    end else if (enable_i & ccc_rsp.reg_we) begin
      // Update the selected register.
      reg_state[ccc_rsp.reg_widx] <= ccc_rsp.reg_wdata;
      // When capturing the CCC or DEFB we also need to modify other state; since this is true for
      // all Common Command Codes we opt to do it here.
      unique case (ccc_rsp.reg_widx)
        TargCR_CCC: begin
          // Set the initial set of Targets involved in this CCC.
          // - note that a Broadcast CCC affects only the responsive targets, and the transceiver
          //   has already determined this for us.
          reg_state[TargCR_Targets] <= broadcast_ccc(ccc_rsp.reg_wdata) ?
                                       TargCRWidth'(trx_rxd_i.targ_set) : 'b0;
          // Declare 'no DEFB' until it is received.
          reg_state[TargCR_Status][TargStat_HasDEFB] <= 1'b0;
        end
        TargCR_DEFB: reg_state[TargCR_Status][TargStat_HasDEFB] <= 1'b1;
        // Some CCCs need to know whether the addresses is a Group or an individual Target.
        TargCR_Targets: reg_state[TargCR_Status][TargStat_IsGroup] <= trx_rxd_i.is_group;
        default: begin end
      endcase
    end
  end

  // Control signals from CCC handling.
  logic                  grp_set;
  logic                  grp_rst;
  logic [NumTargets-1:0] grp_targets;
  logic                  grp_all;
  logic            [6:0] grp_addr;

  // Target-side Common Command Code handling.
  i3c_target_ccc #(
    .NumTargets(NumTargets)
  ) u_target_ccc (
    // CCC handling enabled and active?
    .enable_i           (ccc_enabled),
    // Whether one or more Virtual Targets wishes to participate in Dynamic Address Assignment.
    // - CCC handling need not know how many or which; read data is always supplied for all targets
    //   because ENTDAA is a read operation with no addressed target.
    .daa_valid_i        (daa_targ_valid),

    // Configuration.
    .reg2hw_i           (reg2hw_i),

    // Register state, including the CCC itself.
    .r_i                (reg_state),

    // Requests from the Target FSM.
    .ccc_req_i          (ccc_req),

    // Responses to the Target FSM.
    .ccc_rsp_o          (ccc_rsp),

    // Writes to register state.
    .dynaddr_de_o       (dynaddr_de_o),
    .dynaddr_valid_d_o  (dynaddr_valid_d_o),
    .dynaddr_d_o        (dynaddr_d_o),
    .mwl_de_o           (mwl_de_o),
    .mrl_de_o           (mrl_de_o),
    .ibi_de_o           (ibi_de_o),
    .mwl_d_o            (mwl_d_o),
    .mrl_d_o            (mrl_d_o),
    .ibi_d_o            (ibi_d_o),
    .endis_event_o      (endis_event_o),
    .rstact_de_o        (rstact_de_o),
    .rstact_d_o         (rstact_d_o),
    .grp_set_o          (grp_set),
    .grp_rst_o          (grp_rst),
    .grp_all_o          (grp_all),
    .grp_addr_o         (grp_addr),
    .grp_targets_o      (grp_targets),
    .act_state_de_o     (act_state_de_o),
    .act_state_d_o      (act_state_d_o),
    .endxfer_cand_de_o  (endxfer_cand_de_o),
    .endxfer_cand_d_o   (endxfer_cand_d_o),
    .endxfer_de_o       (endxfer_de_o),
    .endxfer_d_o        (endxfer_d_o),
    .test_mode_de_o     (test_mode_de),
    .test_mode_d_o      (test_mode_d),
    .protocol_error_de_o(protocol_error_de_ccc),
    .protocol_error_d_o (protocol_error_d_ccc)
  );

  // Transmission outcome; for completion signaling and error reporting.
  logic [Log2NT-1:0] tx_targ_id;
  assign tx_targ_id = 'b0;  // TODO(#31337): FSM Tracks target.
  i3c_tti_tx_desc_t tx_desc_curr;
  assign tx_desc_curr = i3c_tti_tx_desc_t'(tx_desc_rdata_i[Log2NT'(tx_targ_id)]);

  // TODO(#31337): Status outcomes.
  i3c_err_status_e txd_status;
  assign txd_status = ErrStatus_SUCCESS;

  // TODO(#31337): Remaining byte count; this is multiplexed from the various transmission paths.
  logic [15:0] tx_bytes_left;
  assign tx_bytes_left = 16'hffff;

  // Decide which Target, if any, shall participate next in Dynamic Address Assignment.
  logic [NumTargets-1:0] daa_contenders;
  for (genvar t = 0; t < NumTargets; t++) begin : gen_daa_contenders
    assign daa_contenders[t] = reg2hw_i.targ_enable[t].q &&
                              !reg2hw_i.targ_addr[t].dynamic_addr_valid.q;
  end

  // Some tools reject assignment patterns in port connections.
  logic daa_arb_data[NumTargets];
  assign daa_arb_data = '{default: '0};

  // Note that the priority of the Virtual Targets here doesn't really matter; it just happens
  // `prim_arbiter_fix` awards higher priority to lower-numbered VTs. This will typically mean that
  // lower-numbered VTs receive lower dynamic addresses, but - because IBIs are serialized as a
  // single stream - they are never competing with each other using I3C bus arbitration.
  prim_arbiter_fixed #(.N(NumTargets), .DW(1), .EnDataPort(0)) u_daa_arb (
    .clk_i  (clk_i),
    .rst_ni (rst_ni),
    .req_i  (daa_contenders),
    .data_i (daa_arb_data),
    .gnt_o  (),  // Not used
    .idx_o  (daa_targ_id),
    .valid_o(daa_targ_valid),
    .data_o (),  // Not used
    .ready_i(1'b1)
  );

  // Widen the write mask to bit level, so that unused bytes will be written as zeros.
  // - this may be helpful to software, although it shouldn't be using those bytes, but it's mainly
  //   useful in modeling the hardware for verification purposes.
  logic [DataWidth/8-1:0] rxbuf_wmask;
  logic   [DataWidth-1:0] rxbuf_wmask_full;
  for (genvar b = 0; b < DataWidth/8; b++) begin : gen_wmask_full
    assign rxbuf_wmask_full[8*b +: 8] = {8{rxbuf_wmask[b]}};
  end

  // Note also that i3c_dword_collector does not store the DWORD presently, so we do that here.
  // TODO(#31337): Adjust the i3c_dword_collector for a better fit.
  logic                 rxbuf_wvalid;
  logic                 rxbuf_wvalid_q;
  logic [DataWidth-1:0] rxbuf_wdata;
  logic [DataWidth-1:0] rxbuf_wdata_q;
  always_ff @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni) begin
      rxbuf_wvalid_q <= 1'b0;
      rxbuf_wdata_q  <= '0;
    end else if (sw_reset_i) begin
      rxbuf_wvalid_q <= 1'b0;
      // No need to initialize the write data.
    end else if (enable_i) begin
      if (rxbuf_wvalid | rxbuf_wready_i) rxbuf_wvalid_q <= rxbuf_wvalid;
      if (rxbuf_wvalid) rxbuf_wdata_q <= rxbuf_wmask_full & rxbuf_wdata;
    end
  end

  assign rxbuf_wvalid_o = rxbuf_wvalid_q;
  assign rxbuf_wdata_o  = rxbuf_wdata_q;

  // Broadcast CCCs received in Standby Controller Mode.
  // - these must be posted into HCI IBI Queue (HCI 8.6.7)
  assign stby_bcst_wvalid_o = rxbuf_wvalid_q; // TODO(#31308): This must be further qualified.
  assign stby_bcst_wdata_o  = rxbuf_wdata_q;

  // Excess Private Write Data from the Active Controller must just be dropped; there is no
  // accept/reject signaling mechanism on I3C SDR.
  // TODO(#31337): Provide up-front indication to the transceiver of max DDR length transmission?
  logic rx_drop, rx_flush;

  wire dtype_crc  = (trx_rxd_i.dtype == TDType_CRCWord);
  wire dtype_data = (trx_rxd_i.dtype inside {TDType_DataWord, TDType_SDRBytes});
  // TODO(#31337): trx_rready_o is currently OR-wired to prv_rvalid
  wire rx_data_beat = prv_rvalid & dtype_data & trx_rready_o;
  wire rx_accepted  = rx_data_beat & !rx_drop;

  // Flooding error has actually occurred.
  logic rx_flood_q;
  wire rx_flood = rx_data_beat & rx_drop;

  // Construction of TTI Rx Descriptors.
  // - an initial descriptor informs the driver of the addressing information, setting `start.`
  // - zero or more intermediate descriptors are then written, describing the transfer as segments.
  // - the final descriptor for the transfer must include `status` and set `complete.`
  //
  // TODO(#31337): The TTI was extended _after_ this logic was built. It was realized that support
  // for transfers longer than the allocated space will be required, in which case we must construct
  // multiple connected descriptors, see `i3c_tti_pkg`
  i3c_tti_rx_desc_t rx_desc_q, rx_desc_d;
  logic [13:0] next_data_len;
  logic [13:0] rx_data_len;
  logic rx_desc_wvalid, rx_desc_accepted;
  logic rx_desc_stall, rx_active_q;
  always_comb begin
    rx_desc_d = '0;
    rx_desc_d.start       = 1'b1;
    rx_desc_d.complete    = 1'b1;
    // Only the loss of received _data_ is reported here; an inability to write the descriptor
    // itself is reported via `rx_desc_ovf_o` and must not be attributed to this transfer, which
    // is a later one than the transfer whose descriptor was lost.
    rx_desc_d.status      = rx_flood_q ? TTIRxStatus_RxOverflow : trx_rxd_i.status;
    rx_desc_d.targets     = (trx_rxd_i.targ_id < NumTargets) ? MaxTargets'('b1 << trx_rxd_i.targ_id)
                                                             : trx_rxd_i.targ_set;
    rx_desc_d.address     = trx_rxd_i.addr;
    rx_desc_d.is_group    = trx_rxd_i.is_group;
    rx_desc_d.data_length = rx_data_len;
  end

  // The descriptor queue cannot presently accept the descriptor that is already awaiting writing.
  assign rx_desc_stall = rx_desc_wvalid & !rx_desc_wready_i;

  // In DDR mode we receive a pair of bytes per data unit.
  wire rx_max_len = &{rx_data_len[13:1], rx_data_len[0] | ddr_mode_i};

  // Will we have to drop any more read data at this point?
  // - note that `rx_flood_q` makes any drop persistent for the remainder of the transfer,
  //   whatever its cause, so that a transfer is never captured only in part.
  assign rx_drop = |{rxbuf_wvalid_q & !rxbuf_wready_i,  // Transient: Data path full.
                     rx_desc_stall,                     // Transient: Descriptor path full.
                     rx_flood_q, rx_max_len};           // Persistent until the end of the transfer.

  // TODO(#31337): For SDR, flush is currently only triggered on a per-frame basis on a P. This
  //       means that frames which contain segments to multiple targets (separated via Sr), all
  //       traffic ends up in the rx buffer with the address in the descriptor set to the target
  //       that the first block of data was meant for.
  assign rx_flush = (stop_det_i & rx_active_q) ||  // SDR
                    (prv_rvalid & dtype_crc);      // HDR-DDR

  // Descriptor written to buffer
  assign rx_desc_accepted = rx_desc_wvalid & rx_desc_wready_i;

  // TODO(#31337): tx downcounting and rx upcounting could probably be combined if careful,
  // certainly the adder and perhaps the storage too? We'd have to accommodate the prefetching,
  // probably by keeping the descriptor available, but we may want that for 'wroc' et al anyway.
  assign next_data_len = rx_data_len + ((trx_rxd_i.dtype == TDType_SDRBytes) ? 14'h1 : 14'h2);

  // Track the number of bytes of received data and then emit the TTI Rx Descriptor.
  always_ff @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni) begin
      rx_desc_wvalid  <= 1'b0;
      rx_data_len     <= '0;
      rx_desc_q       <= '0;
      rx_flood_q      <= 1'b0;
      rx_active_q     <= 1'b0;
    end else if (sw_reset_i) begin
      rx_desc_wvalid  <= 1'b0;
      rx_data_len     <= '0;
      rx_desc_q       <= '0;
      rx_flood_q      <= 1'b0;
      rx_active_q     <= 1'b0;
    end else if (enable_i) begin
      // Update the count of received bytes.
      if (rx_flush) begin
        rx_data_len <= '0;
      end else if (rx_accepted) begin
        rx_data_len <= next_data_len;
      end
      // Writing of the Rx Descriptor when the transfer outcome is known.
      // Don't write when the previous descriptor hasn't been accepted yet.
      if (rx_flush && (!rx_desc_wvalid || rx_desc_wready_i)) begin
        rx_desc_wvalid  <= 1'b1;
        rx_desc_q       <= rx_desc_d;
      end else if (rx_desc_accepted) begin
        // Rx Descriptor write accepted.
        rx_desc_wvalid  <= 1'b0;
      end
      // Remember that flooding occurred.
      rx_flood_q  <= rx_flood | (rx_flood_q & !rx_flush);
      // Remember that data was received, whether or not it had to be dropped; this guarantees
      // that every transfer terminates and thus that `rx_flood_q` is always cleared.
      rx_active_q <= rx_data_beat | (rx_active_q & !rx_flush);
    end
  end

  assign rx_desc_wvalid_o = rx_desc_wvalid;
  assign rx_desc_wdata_o  = rx_desc_q;

  // Raise an error interrupt when flooding first occurs.
  assign rx_buffer_ovf_o = enable_i & rx_flood & !rx_flood_q;

  // Report the loss of an Rx Descriptor; the transfer had completed but the descriptor describing
  // it could not be written because the previous descriptor was still awaiting acceptance.
  // Note that the associated data has already been dropped, since `rx_desc_stall` is a term into
  // `rx_drop`. This is necessary in order for the descriptor and data streams to remain in step.
  assign rx_desc_ovf_o = enable_i & rx_flush & rx_desc_stall;

  // Collect received bytes to form complete DWORDs for buffer writing.
  i3c_dword_collector u_dword_collect (
    .clk_i     (clk_i),
    .rst_ni    (rst_ni),

    .clr_i     (sw_reset_i),

    // Input SDR bytes/HDR-DDR Data Words.
    .valid_i   (rx_accepted),
    .flush_i   (rx_flush),
    .ddr_mode_i(ddr_mode_i),
    .data_i    (trx_rxd_i.wdata),

    // Output DWORDs.
    .valid_o   (rxbuf_wvalid),
    .mask_o    (rxbuf_wmask),
    .data_o    (rxbuf_wdata)
  );

  /* In-Band Interrupts.
     This logic also handles the following asynchronous requests of the current Active Controller:
     - Controller-Role Requests.
     - Hot-Join Requests.
     - Pending Read Data notifications.
  */

  // Current IBI source.
  localparam int unsigned IBIArbW = $clog2(NumTargets + 2);
  logic [IBIArbW-1:0] ibi_src;
  logic ibi_src_valid;
  logic ibi_dispatch;
  logic ibi_reject;

  // Remove the IBI Status Descriptor from the FIFO only once the IBI transmission has completed;
  // we may need its content in order to post an outcome into the Async Event Queue.
  // TODO(#31337): must handle IBI Data Buffer underrun here.
  wire ibi_txbuf_valid = &{ibi_src_valid, ~|ibi_src, ibi_rvalid_i};
  logic ibi_txbuf_consume;
  assign ibi_desc_rready_o = enable_i & |{ibi_tx_complete[0], sink_rready[1], ibi_reject};
  assign ibi_rready_o = enable_i & (ibi_txbuf_consume | sink_rready[0]);

  // Decompose the DWORDs from the IBI Data Buffer into bytes (IBIs are SDR only), and similarly
  // for the partial DWORD in a PRN Tx Descriptor from a Virtual Target.
  logic [15:0] ibi_unit_data;
  logic        ibi_unit_valid;
  // Data consumption and IBI completion signals.
  logic        ibi_consume_data;
  logic        ibi_completion;
  logic        ibi_tx_last;

  // Collect a DWORD of IBI payload data from the current IBI source.
  logic [DataWidth-1:0] ibi_tx_data;
  logic ibi_tx_valid;
  always_comb begin
    // Most IBI payload data comes from the IBI Data Buffer.
    ibi_tx_valid = ibi_txbuf_valid & ibi_txbuf_consume;
    ibi_tx_data  = ibi_rdata_i;
    for (int unsigned t = 0; t < NumTargets; t++) begin
      // If it's a Pending Read Notification (PRN), there may be up to 2 bytes in the descriptor.
      if (ibi_src == (t + 2)) begin
        ibi_tx_valid = ibi_src_valid & !ibi_unit_valid;
        ibi_tx_data = DataWidth'(tx_desc[t].prn.data);
      end
    end
  end

  i3c_dword_splitter u_ibi_split (
    .clk_i     (clk_i),
    .rst_ni    (rst_ni),

    .clr_i     (sw_reset_i | ibi_completion),
    .enable_i  (enable_i),

    // Input DWORDs.
    // - full DWORDs are supplied and `clr_i` is then asserted at the end of the transfer;
    //   this also supports easier recovery.
    .valid_i   (ibi_tx_valid),
    .data_i    (ibi_tx_data),

    // Output data units.
    .valid_o   (ibi_unit_valid),
    .ready_i   (ibi_consume_data),
    .ddr_mode_i(1'b0),  // IBIs are always sent in SDR mode.
    .data_o    (ibi_unit_data)
  );

  // Only the IBI Data Buffer source requires a data consumption signal.
  // - since the message buffer is shared, this must also be sustained until we receive data or it's
  //   deemed too late arriving.
  assign ibi_txbuf_consume = &{ibi_txbuf_valid, !ibi_tx_last, !ibi_unit_valid};

  // Is the first Target operating as a Standby Controller that requires attention?
  wire hotjoin_stby_ctrl = (stby_cr_enable_init_i == StbyCrEn_SCMHotJoin);
  wire cr_req_stby_ctrl  = stby_cr_cr_req_send_i;
  // We need to support Hot-Join when not in Standby Controller mode, but not CRR.
  wire ibi_stby_ctrl = (stby_cr_enabled_i & cr_req_stby_ctrl) | hotjoin_stby_ctrl;

  // Collect per-Virtual Target configuration relating to In-Band Interrupts, including Hot-Join.
  logic [NumTargets-1:0] hotjoin_targ_en;
  for (genvar t = 0; t < NumTargets; t++) begin : gen_targ_en
    assign hotjoin_targ_en[t] = (reg2hw_i.targ_event_enable[t].enhj.q & daa_contenders[t]) &&
                                (t > 0 || !stby_cr_enabled_i);
    // A Virtual Target must have been assigned a Dynamic Address to send an IBI.
    assign ibi_targ_en[t] = reg2hw_i.targ_enable[t].q & reg2hw_i.targ_addr[t].dynamic_addr_valid.q &
                            reg2hw_i.targ_event_enable[t].enint.q;
  end
  // Target Hot-Join request for use when the Standby Controller is _not_ enabled.
  // - enable sending if _any_ Virtual Target is permitted to send, and lacks a dynamic address.
  wire hotjoin_targ_ctrl = reg2hw_i.targ_control.hj_request.q & |hotjoin_targ_en;

  // Reinterpret IBI Status Queue data as a descriptor.
  i3c_tti_ibi_status_t ibi_stat_desc;
  assign ibi_stat_desc = i3c_tti_ibi_status_t'(ibi_desc_rdata_i);

  // Section 4.3.6.2.1 indicates that the MDB is part of the payload.
  // - when sending the MDB, data length be less than a non-zero `IBI_LEN`.
  // - if configured not to send the MDB, there must be no payload at all.
  wire ibi_targ_valid = (ibi_stat_desc.targ_id < NumTargets);
  wire [Log2NT-1:0] ibi_targ_id = ibi_stat_desc.targ_id[Log2NT-1:0];
  wire ibi_len_ok = targ_payload_cfg[ibi_targ_id] ? (ibi_stat_desc.data_length <
                                                     reg2hw_i.targ_ibi_len[ibi_targ_id].q)
                                                  : ~|ibi_stat_desc.data_length;

  // Auto-suspend IBI transmission in the event of a failed request?
  //
  // TODO(#31337): Presently the rejection of an IBI transfer occurs in place of arbitration; this
  // is appropriate for auto-suspend behavior, but if instead we wish to provide a notification of
  // the failure and then continue with IBI processing, perhaps we should arbitrate and pass through
  // a 'transmit/drop' indication. Then the regular IBI payload fetching mechanism may retrieve and
  // discard the payload data.
  wire ibi_suspend_auto = reg2hw_i.targ_pio_control.ibi_suspend_auto.q;
  // Currently suspended?
  wire ibi_suspended = reg2hw_i.targ_pio_control.ibi_suspended.q;
  wire ibi_stat_desc_valid = &{ibi_targ_valid, ibi_targ_en[ibi_targ_id], ibi_len_ok};
  // An IBI must be neither dispatched nor rejected whilst IBI transmission is suspended.
  assign ibi_dispatch = &{ibi_desc_rvalid_i,  ibi_stat_desc_valid, !ibi_suspended};
  assign ibi_reject   = &{ibi_desc_rvalid_i, !ibi_stat_desc_valid, !ibi_suspended};

  // IBI Transmission suspended.
  // - this is configurable, since suspending IBI transmission impacts _all_ Virtual Targets.
  assign ibi_suspend_tx_o = &{ibi_desc_rvalid_i, ibi_suspend_auto, !ibi_stat_desc_valid};
  // Clear the 'Abort' status when resuming.
  assign ibi_abort_clr_o  = reg2hw_i.targ_pio_control.ibi_suspended.qe &
                            reg2hw_i.targ_pio_control.ibi_suspended.q;

  // Arbitrate amongst IBI, HJ/CRR and any Pending Read Notifications.
  typedef struct packed {
    logic [6:0] addr;      // Address to be used in the IBI transmission.
    logic       ibi;       // IBI indicator (this forms the 'RnW' bit of the address header).
    logic       payload;   // Any IBI payload bytes at all, including the MDB?
    logic [8:0] rdata_nq;  // MDB, if any, followed by the 'more data' indication.
    logic [7:0] data_len;  // The number of additional data bytes, iff `payload` is true.
  } ibi_arb_data_t;

  localparam int unsigned IBIArbDataW = $bits(ibi_arb_data_t);
  ibi_arb_data_t ibi_arb_in[NumTargets + 2];

  logic [NumTargets+1:0] ibi_arb_req;
  always_comb begin : gen_ibi_arb
    for (int unsigned c = 0; c < NumTargets + 2; c++) ibi_arb_in[c] = '0;
    // The highest-priority contender is any In-Band Interrupt from the queue.
    ibi_arb_req[0]         = ibi_dispatch;
    // `ibi_arb_req` determines the validity of `ibi_stat_desc.targ_id` and `ibi_arb_in`; otherwise
    // they will not be used, and the arbiter will not propagate them.
    ibi_arb_in[0].addr     = targ_dev_i[Log2NT'(ibi_stat_desc.targ_id)].addr;
    ibi_arb_in[0].ibi      = 1'b1;
    ibi_arb_in[0].payload  = targ_payload_cfg[Log2NT'(ibi_stat_desc.targ_id)];
    ibi_arb_in[0].rdata_nq = {ibi_stat_desc.mdb, |ibi_stat_desc.data_length};
    ibi_arb_in[0].data_len = ibi_stat_desc.data_length;
    // Hot-Join Request/Controller Role Request; single contender. No associated payload.
    ibi_arb_req[1] = ibi_stby_ctrl | hotjoin_targ_ctrl;
    ibi_arb_in[1].addr = (hotjoin_stby_ctrl | hotjoin_targ_ctrl) ? 7'h02 : targ_dev_i[0].addr;
    // This is followed by any Pending Read Notifications from the Virtual Targets.
    for (int unsigned t = 0; t < NumTargets; t++) begin
      ibi_arb_req[t + 2]         = prn_dispatch[t];
      ibi_arb_in[t + 2].addr     = targ_dev_i[t].addr;
      ibi_arb_in[t + 2].ibi      = 1'b1;
      ibi_arb_in[t + 2].payload  = 1'b1;
      ibi_arb_in[t + 2].rdata_nq = {3'b101, tx_desc[t].prn.lsbs,  // MDB.
                                           |tx_desc[t].prn.len};  // More bytes?
      ibi_arb_in[t + 2].data_len = 8'(tx_desc[t].prn.len);
    end
  end

  // Arbitrate amongst the Virtual Targets that currently want the attention of the Controller.
  // - Pending Read Notifications (1 per target).
  // - Hot-Join/Controller Role Request come from Standby Controller/Virtual Target 0.
  // - All In-Band Interrupts come from the associated queue.
  logic [IBIArbW-1:0] ibi_arb_winner;
  ibi_arb_data_t ibi_arb_data;
  logic ibi_arb_valid;

  prim_arbiter_fixed #(
    .N(NumTargets + 2),
    .DW(IBIArbDataW),
    .EnDataPort(1)
  ) u_ibi_arb (
    .clk_i  (clk_i),
    .rst_ni (rst_ni),

    .req_i  (ibi_arb_req),
    .data_i (ibi_arb_in),
    .gnt_o  (),
    .idx_o  (ibi_arb_winner),

    .valid_o(ibi_arb_valid),
    .data_o (ibi_arb_data),
    .ready_i(1'b1)
  );

  // The Target ID is returned to us by the transceiver logic to indicate the outcome of the IBI
  // transmission attempt; we may map the arbitration winner to a Target ID by co-opting the NoMatch
  // and Broadcast values to represent IBI and Hot-Join, respectively.
  logic [TargIDW-1:0] ibi_arb_targ_id;
  always_comb begin : gen_ibi_arb_targ_id
    // This reshuffle is necessitated by the IBI priority order used during arbitration, see above.
    unique case (ibi_arb_winner)
      0:       ibi_arb_targ_id = TargIDNoMatch;
      1:       ibi_arb_targ_id = TargIDBroadcast;
      default: ibi_arb_targ_id = ibi_arb_winner - IBIArbW'('h2);
    endcase
  end

  // IBI transmission state, augmenting the information in `arb_data_o`.
  logic [7:0] ibi_tx_len;
  assign ibi_tx_last = ~|ibi_tx_len;
  // The number of payload bytes remaining after the current byte.
  wire  [7:0] ibi_next_len = ibi_tx_len - 8'h01;
  assign ibi_consume_data = &{ibi_src_valid, arb_accepted, !ibi_tx_last};

  // Completion of an IBI transmission attempt, whether successful or not; completion shall be
  // signaled only when a final verdict - after any retrying - is reached.
  assign ibi_completion = &{ibi_src_valid, arb_accepted, ibi_tx_last};
  // TODO(#31337): We must accept transceiver responses too to catch all completion events.
  // If the transceiver indicates a NACK then we start the retry timer, to be used in the event that
  // a Controller does not disable the IBI. If it does get disabled, post the outcome immediately.
  assign ibi_nacked_o   = 1'b0;

  // Post the outcome of IBI transmission?
  i3c_err_status_e ibi_status;
  assign ibi_status = ErrStatus_SUCCESS;
  wire ibi_result = ibi_completion & ((ibi_status != ErrStatus_SUCCESS) | ibi_stat_desc.wroc);

  // Present the arbitration request of the winning target to the transceiver.
  // TODO(#31337): Consider whether we shall ever need/want to re-prioritize IBIs. Retraction is
  // certainly required, to handle abort/software reset etc.
  always_ff @(posedge clk_i or negedge trx_rst_ni) begin
    if (!trx_rst_ni) begin
      arb_toggle_o    <= 1'b0;
      arb_data_o      <= 'b0;
      prev_arb_toggle <= 1'b0;
      ibi_src_valid   <= 1'b0;
      ibi_src         <= 'b0;
      ibi_tx_len      <= 'b0;
    end else if (sw_reset_i) begin
      // Reset the arbitration state within the FSM without affecting the transceiver.
      arb_toggle_o    <= arb_toggle_i;
      prev_arb_toggle <= arb_toggle_i;
      // No in-progress IBI.
      ibi_src_valid   <= 1'b0;
    end else if (enable_i) begin
      if (ibi_completion) begin
        ibi_src_valid       <= 1'b0;
      end else if (ibi_consume_data) begin
        // Track the remaining payload bytes.
        ibi_tx_len          <= ibi_next_len;
        // Continue supplying data from this IBI source.
        arb_toggle_o        <= !arb_toggle_o;
        arb_data_o.is_mdb   <= 1'b0;
        arb_data_o.rdata_nq <= {ibi_unit_data[7:0], |ibi_next_len};
      end else if (ibi_arb_valid & (arb_toggle_o == prev_arb_toggle)) begin
        // Capture the source of the IBI request.
        ibi_src_valid       <= 1'b1;
        ibi_src             <= ibi_arb_winner;
        arb_toggle_o        <= !arb_toggle_o;
        // Capture the number of additional payload data bytes, if any.
        ibi_tx_len          <= ibi_arb_data.data_len;
        // Complete the arbitration request to the transceiver.
        arb_data_o.targ_id  <= ibi_arb_targ_id;
        arb_data_o.addr     <= ibi_arb_data.addr;
        arb_data_o.ibi      <= ibi_arb_data.ibi;
        arb_data_o.is_mdb   <= ibi_arb_data.payload;
        arb_data_o.rdata_nq <= ibi_arb_data.rdata_nq;
      end
      // Update toggle state when the transceiver accepts an item.
      if (arb_accepted) prev_arb_toggle <= arb_toggle_o;
    end
  end

  // IBI, CRR/HJ and PRN (one per target) arbitration results.
  wire [NumTargets+1:0] ibi_sel = (NumTargets + 2)'(1'b1) << ibi_src;
  // - signals to the individual IBI sources; note that they must still be qualified with `enable_i`
  //   before they are safe to use as `rready` signals to the external message buffer, for example.
  assign ibi_tx_complete = ibi_sel & {(NumTargets + 2){ibi_completion}};

  // Start request to the transceiver.
  // - this is needed to raise IBI and CRR requests when there is no activity on the I3C bus.
  i3c_targ_start_req u_start_req (
    .clk_i           (clk_i),
    .rst_ni          (rst_ni),

    // Control inputs.
    .enable_i        (enable_i),
    .start_i         (1'b0),  // TODO(#31333) This was ibi_dispatch just for initial testing.
    .reset_i         (|{sw_reset_i, stop_det_i, rep_start_det_i}),

    // IBI/CRR target address.
    .addr_i          (arb_data_o.addr[6:3]),

    // I3C clock signal from the Active Controller.
    .scl_i           (scl_i),
    // I3C data signal from the Active Controller/Targets.
    .sda_i           (sda_i),

    // Start request signaling to the transceiver.
    .sreq_sda_od_en_o(sreq_sda_od_en_o),
    .sreq_sda_o      (sreq_sda_o)
  );

  // Update the dynamic address of the Standby Controller; this is shared with the first
  // Virtual Target.
  assign stby_cr_dynaddr_de_o = dynaddr_de_o[0];
  assign stby_cr_dynaddr_d_o  = {dynaddr_valid_d_o, dynaddr_d_o[0]};

  // Notification of transmission outcomes.
  // - there can only be a single transmission outcome at a time.
  //
  // TODO(#31337): We want a response from the transceiver to indicate the outcome of the
  // transmission. We then have a question what we should do if the transfer did not complete
  // successfully; leave software to purge the Tx and Tx Desc FIFOs? Does it even have the means to
  // do that yet?
  wire txd_result = 1'b0;

  logic [TTIBusEv_Count-1:0] bus_events;
  logic target_rst_detected;
  logic bus_becoming_idle;
  always_comb begin
    bus_events = 'b0;
    bus_events[TTIBusEv_ReadNoSCL] = 1'b0;
    bus_events[TTIBusEv_DeadBus]   = 1'b0;
    bus_events[TTIBusEv_Idle]      = bus_becoming_idle;
    bus_events[TTIBusEv_TargetRst] = target_rst_detected;
  end

  // Report Asynchronous Events for the leading edge of bus condition(s).
  prim_edge_detector #(.Width(2), .ResetValue('0), .EnSync(1'b0)) u_bus_event_edge (
    .clk_i            (clk_i),
    .rst_ni           (rst_ni),
    .d_i              ({target_rst_det_i, bus_idle_i}),
    .q_sync_o         (),
    .q_posedge_pulse_o({target_rst_detected, bus_becoming_idle}),
    .q_negedge_pulse_o()
  );

  // Writing of Asynchronous Events descriptors into the queue.
  i3c_targ_async_events #(
    .NumTargets(NumTargets),
    .DataWidth (DataWidth)
  ) u_async_evt (
    .clk_i           (clk_i),
    .rst_ni          (rst_ni),

    // Control inputs.
    .enable_i        (enable_i),
    .sw_reset_i      (sw_reset_i | async_evt_rst_i),

    // Configuration inputs.
    .reg2hw_i        (reg2hw_i),

    // Transmission outcomes.
    .txd_result_i    (txd_result),
    .txd_status_i    (txd_status),
    .txd_targ_id_i   (tx_targ_id),
    .txd_tid_i       (tx_desc_curr.tx.tid),
    .txd_data_left_i (tx_bytes_left),

    .ibi_result_i    (ibi_result),
    .ibi_status_i    (ibi_status),
    .ibi_targ_id_i   (Log2NT'(ibi_stat_desc.targ_id)),
    .ibi_tid_i       (ibi_stat_desc.tid),
    .ibi_data_left_i (ibi_tx_len),

    // Suspending transmission.
    .suspend_tx_i    (suspend_tx_o),
    .ibi_suspend_tx_i(ibi_suspend_tx_o),

    // CCC request and current state of CCC handling.
    .ccc_req_i       (ccc_req),
    // Register state
    .r_i             (reg_state),

    // Bus Events.
    .bus_events_i    (bus_events),

    // Asynchronous Event Queue.
    .wvalid_o        (async_wvalid_o),
    .wdata_o         (async_wdata_o),
    .wready_i        (async_wready_i),

    // Error events.
    .evt_lost_o      (async_evt_ovf_o)
  );

  // Group Addressing.
  //
  // SETGRPA subscribes only a single Virtual Target to a group at a time (Figure 59).
  // - this may require allocation of a new group description in `TARG_GROUP`.
  // RSTGRPA, addressed to a specific Virtual Target, removes it from all groups (Figure 60).
  // - addressed to a specific group, it disbands that group (Figure 61).
  // - it may also disband all groups (Figure 62).
  logic                  grp_add;        // Add (write) new group?
  logic                  grp_idx_valid;  // Anything found?
  logic [MaxGroupsW-1:0] grp_idx;        // Indicates the chosen entry.
  logic                  grp_match_valid, grp_free_valid; // Address found, unused entry found
  logic [MaxGroupsW-1:0] grp_match_idx,   grp_free_idx;   // Corresponding index
  always_comb begin
    grp_match_valid = 1'b0;  grp_free_valid = 1'b0;
    grp_match_idx   = '0;    grp_free_idx   = '0;
    // Descending, so that the lowest matching/free entry wins.
    for (int grp = MaxGroups - 1; grp >= 0; grp--) begin
      // Note that a `grp_addr` of zero has already been rejected in the transceiver.
      if (reg2hw_i.targ_group[grp].group_addr.q == grp_addr) begin
        // This entry matches against the specified address, but it may be unused (no subscribers).
        grp_match_valid = 1'b1;
        grp_match_idx   = MaxGroupsW'($unsigned(grp));
      end
      // An available entry has no members.
      // - subscriptions of non-existing Virtual Targets, if somehow they occur, are ignored so that
      //   the entry does not become unusable.
      if (~|reg2hw_i.targ_group[grp].targets.q[NumTargets-1:0]) begin
        grp_free_valid  = 1'b1;
        grp_free_idx    = MaxGroupsW'($unsigned(grp));
      end
    end
    // An entry already describing this group address always takes precedence; if it has no
    // subscribers (`targets` is zero) we are simply forming anew a previously-known group.
    grp_add       = !grp_match_valid;
    grp_idx_valid = grp_match_valid | grp_free_valid;
    grp_idx       = grp_match_valid ? grp_match_idx : grp_free_idx;
  end

  // The subscription registers are sized for `MaxTargets`, so trim them to the Virtual Targets
  // that are present.
  logic [MaxTargets-1:0] targs_curr;
  logic [MaxTargets-1:0] targs_set;
  logic [MaxTargets-1:0] targs_rst;
  assign targs_curr = {MaxTargets{~grp_add}} & TargPresent & reg2hw_i.targ_group[grp_idx].targets.q;
  assign targs_set  = {MaxTargets{ grp_set}} & MaxTargets'(grp_targets);
  assign targs_rst  = {MaxTargets{ grp_rst}} & MaxTargets'(grp_targets);

  // Just leave group addresses in place when all targets become unsubscribed; we can reallocate
  // those entries above.
  for (genvar grp = 0; grp < MaxGroups; grp++) begin : gen_grp_addr
    logic [MaxTargets-1:0] grp_curr;
    assign grp_curr           = grp_all ? reg2hw_i.targ_group[grp].targets.q & TargPresent
                                        : targs_curr;
    // Are we adding a new group address?
    assign grp_addr_de_o[grp] = grp_set & grp_add & grp_idx_valid & (grp == grp_idx);
    assign grp_addr_d_o[grp]  = grp_addr;
    // Update the list of subscribed targets.
    assign grp_targ_de_o[grp] = (grp_set | grp_rst) &
                                (grp_all | (grp_idx_valid & (grp == grp_idx)));
    assign grp_targ_d_o[grp]  = (grp_curr | targs_set) & ~targs_rst;
  end

  // Supply the 'data available' indications to the data sink.
  logic [SinkBuffers-1:0] sink_rvalid;
  for (genvar t = 0; t < NumTargets; t++) begin : gen_sink_rvalid
    assign sink_rvalid[2*t + 2] = txbuf_rvalid_i[t];
    assign sink_rvalid[2*t + 3] = tx_desc_rvalid_i[t];
  end
  assign sink_rvalid[0] = ibi_rvalid_i;
  assign sink_rvalid[1] = ibi_desc_rvalid_i;
  // Supply the 'buffer empty' indications to the data sink.
  logic [SinkBuffers-1:0] sink_empty;
  for (genvar t = 0; t < NumTargets; t++) begin : gen_sink_empty
    assign sink_empty[2*t + 2] = txbuf_rempty_i[t];
    assign sink_empty[2*t + 3] = tx_desc_rempty_i[t];
  end
  assign sink_empty[0] = ibi_rempty_i;
  assign sink_empty[1] = ibi_desc_rempty_i;
  // Virtual Targets that are not present.
  for (genvar t = NumTargets; t < MaxTargets; t++) begin : gen_sink_no_vt
    assign sink_rvalid[2*t + 3 -: 2] = 2'b00;
    assign sink_empty[2*t + 3 -: 2] = 2'b11;  // This will raise an error if sw attempts to use it.
  end

  // Software starts the data sink operation.
  wire sink_start = reg2hw_i.targ_sink_control.start.qe & reg2hw_i.targ_sink_control.start.q;

  // Sink for remaining DWORDs when transmission becomes suspended.
  // - this is under software control and shall be used before transmission is re-enabled.
  localparam int unsigned SinkBufW = $clog2(SinkBuffers);
  i3c_data_sink #(
    .NumBuffers (SinkBuffers)
  ) u_data_sink (
    .clk_i        (clk_i),
    .rst_ni       (rst_ni),

    // Control signals.
    .enable_i     (enable_i),
    .sw_reset_i   (sw_reset_i),

    // Start request from controlling logic.
    .start_i      (sink_start),
    // Properties of the request; static throughout operation.
    .buf_i        (reg2hw_i.targ_sink_control.buffer.q[SinkBufW-1:0]),
    .dwords_left_i(reg2hw_i.targ_sink_control.length.q[BufAddrW:0]),

    // Reporting of current state.
    .dwords_left_o(sink_dwords_left_o),

    // Activity indication; remains asserted until all DWORDs consumed, or an error is encountered.
    .active_o     (sink_active_o),
    .error_o      (sink_error_o),

    // Buffer empty indicators.
    .empty_i      (sink_empty),
    // DWORD is available for consumption.
    .rvalid_i     (sink_rvalid),
    // Ready to accept DWORD.
    .rready_o     (sink_rready)
  );

  // Optional Target-side extension logic.
  // - this interface is provided for protocols that must be implemented in hardware in order to
  //   achieve the required response time.
  if (TargetExt) begin : gen_ext
    i3c_target_ext #(
      .Dummy (1)
    ) u_ext (
      .clk_i        (clk_i),
      .rst_ni       (rst_ni),

      // Control signals.
      .enable_i     (enable_i),
      .sw_reset_i   (sw_reset_i),

      // Indicator of hardware extension presence.
      .ext_present_o(ext_present_o),
      // Extension info.
      .ext_info_qe_i(reg2hw_i.targ_ext_status.info.qe),
      .ext_info_q_i (reg2hw_i.targ_ext_status.info.q),
      .ext_info_o   (ext_info_o),

      // Register interface.
      .ext_reg2hw_i (ext_reg2hw_i),
      .ext_hw2reg_o (ext_hw2reg_o)
    );
  end else begin : gen_no_ext
    assign ext_present_o = 1'b0;
    assign ext_info_o    = 'b0;
    assign ext_hw2reg_o  = 'b0;
    logic unused_ext_reg2hw;
    assign unused_ext_reg2hw = ^ext_reg2hw_i;
  end

  // TODO(#31333): Dummy drivers for now.
  assign transfer_err_o = 1'b0;
  assign transfer_aborted_o = 1'b0;
  // - the heart beat signal must be pulsed sufficiently often to present a timeout expiring; it
  //   shall be held only in a steady state when the Target-side logic is not enabled.
  assign heart_beat_o = ~enable_i;  // TODO(#31333) So this is obviously temporary.

  // Signals that the logic does not use (yet).
  // - Target device configuration, information and Tx Descriptor queue levels that the
  //   transceiver uses instead or that are not used yet, and Pending Read Notification fields that
  //   are not used yet.
  logic unused_targ_dev;
  always_comb begin
    unused_targ_dev = 1'b0;
    for (int unsigned t = 0; t < NumTargets; t++) begin
      unused_targ_dev ^= ^{targ_info[t], tx_desc[t].prn.reserved, tx_desc[t].prn.tid,
                           tx_desc[t].prn.wroc, tx_desc_rused_i[t][0], targ_dev_i[t]};
    end
    // - the Direct Read CCC data of the Virtual Targets that are not implemented.
    for (int unsigned t = NumTargets; t < MaxTargets; t++) begin
      unused_targ_dev ^= ^{ccc_rsp.req_cdata[t], sink_rready[2*t + 3 -: 2]};
    end
  end
  // - group descriptions are defined in a package, including non-existent Virtual Targets.
  logic unused_grp_targs;
  always_comb begin
    unused_grp_targs = 1'b0;
    for (int unsigned g = 0; g < NumGroups; g++) begin
      for (int unsigned t = NumTargets; t < MaxTargets; t++) begin
        unused_grp_targs ^= reg2hw_i.targ_group[g].targets.q[t];
      end
    end
  end
  // - IBI-related unused signals:
  logic unused_ibi_signals;
  assign unused_ibi_signals = ^{ibi_tx_complete[1]};
  // - inputs that are not used yet (see the TODOs at their declarations).
  logic unused_fsm_inputs;
  assign unused_fsm_inputs = ^{rstact_i, bus_avail_i, rx_desc_wused_i, rx_desc_wfull_i,
                               ibi_rused_i, rxbuf_wavail_i, stby_bcst_wready_i};
  // - descriptor fields, grants, DAA state and the Virtual Target Detect bit that are not used yet.
  logic unused_fsm_signals;
  assign unused_fsm_signals = ^{ccc_rsp.inc_idx, ccc_rsp.rst_idx,
                                tx_desc_curr.tx.data_length, tx_desc_curr.tx.notify,
                                tx_desc_curr.tx.reserved, tx_desc_curr.tx.wroc, ibi_unit_data[15:8],
                                ibi_stat_desc.reserved, ibi_stat_desc.wroc,
                                ibi_retry_i};

endmodule
