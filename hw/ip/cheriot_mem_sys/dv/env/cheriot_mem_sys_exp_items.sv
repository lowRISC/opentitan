// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
//
// What the reference model expects, sent to the scoreboard.

// The response to one access: the error, the data in the bits of rdata_care, and for the core
// data port the tag values allowed (rtag_set bit 0: tag 0 allowed, bit 1: tag 1 allowed).
class cheriot_mem_sys_rsp_exp extends uvm_object;
  string     what;            // the access, for messages
  bit        err;
  bit        err_care = 1'b1;  // 0: either error value is allowed
  bit [31:0] rdata;
  bit [31:0] rdata_care;
  bit [1:0]  rtag_set = 2'b01;
  // A check the model made against what it saw before (tags of earlier reads, the register values
  // it allows); the message if it failed, else empty.
  string     relation_error;
  // The integrity syndromes the response must carry: zero when intact. The subsystem passes an
  // incoming integrity fault on unchanged, also when it adds d_error, so a nonzero syndrome must
  // arrive as it was sent.
  bit [tlul_pkg::D2HRspIntgWidth-1:0] rsp_intg_syndrome;
  bit [tlul_pkg::DataIntgWidth-1:0]   data_intg_syndrome;
  // The fault may be another request's: an intact response is allowed too.
  bit        intg_optional;
  // A core access: the transfer the subsystem forwarded to the crossbar for it (paired in order)
  // and what that request must carry. The data and its integrity are compared only for a write
  // (fwd_data_care is 0 for a Get).
  tl_seq_item              fwd;
  tlul_pkg::tl_a_op_e      fwd_opcode;
  bit [31:0]               fwd_addr;
  bit [1:0]                fwd_size;
  bit [3:0]                fwd_mask;
  bit [top_pkg::TL_AIW-1:0] fwd_source;
  prim_mubi_pkg::mubi4_t   fwd_instr_type;
  bit [31:0]               fwd_data;
  bit [31:0]               fwd_data_care;
  bit                      fwd_cmd_intg_ok;
  bit                      fwd_data_intg_ok;

  `uvm_object_utils(cheriot_mem_sys_rsp_exp)
  `uvm_object_new
endclass

// An alert the model expects: fatal_fault latched until reset, one alert of an ALERT_TEST write,
// or an alert the documents leave open (allowed, not required).
typedef enum int {AlertExpFatal, AlertExpTest, AlertExpOptional} alert_exp_e;

class cheriot_mem_sys_alert_exp extends uvm_object;
  alert_exp_e kind;

  `uvm_object_utils(cheriot_mem_sys_alert_exp)
  `uvm_object_new
endclass
