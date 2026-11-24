// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// Send a randomized stream of data through the DOE_INTR_MSG_ADDR/DATA registers from the SoC
// to the RoT, since this is just a direct Read Only channel and has no directly observable
// impact on DUT outputs.
// (The supplied _ADDR and _DATA values are intended to be used by firmware via another
//  channel that is not present at block level.)

class mbx_doe_intr_msg_vseq extends mbx_base_vseq;

  `uvm_object_utils(mbx_doe_intr_msg_vseq)

  // We want to see all 64 bits (2 x 32-bit registers) in both states over 5 runs so we need to use
  // a reasonable number of randomized values.
  localparam int unsigned NumRandWords = 'h400;
  // Array of random addresses and data to be sent and checked.
  rand bit [top_pkg::TL_DW-2:0] addr[NumRandWords]; // Leave MSB unused, to indicate changes.
  rand bit [top_pkg::TL_DW-1:0] data[NumRandWords]; // Randomize all data bits.

  // The registers have no handshake, so hold each pair until the RoT has read it.
  semaphore pair_read;

  // Standard SV/UVM methods
  extern function new(string name = "");
  extern virtual task body();

  // Class specific methods

  // Send the randomized data from the SoC side.
  extern task send_data;

  // Poll DOE_INTR_MSG_ADDR on the RoT side until its MSB differs from that of prev_addr, which
  // marks a new pair from the SoC side, and return that address in new_addr. Every poll before
  // then must return the whole of prev_addr.
  extern task await_new_addr(uvm_reg_data_t prev_addr, output uvm_reg_data_t new_addr);

  // Retrieve and check the randomized data on the RoT side.
  extern task check_data;
endclass : mbx_doe_intr_msg_vseq


function mbx_doe_intr_msg_vseq::new(string name = "");
  super.new(name);
endfunction : new

task mbx_doe_intr_msg_vseq::send_data;
  uvm_reg_data_t init_val;
  // Check that we are starting with a MSB-clear register value; the post-reset state of
  // these registers is zero.
  csr_rd(m_mbx_soc_ral.soc_doe_intr_msg_addr, init_val);
  `DV_CHECK_EQ(init_val[top_pkg::TL_DW-1], 1'b0,
               "SOC_DOE_INTR_MSG_ADDR does not have expected initial state")
  foreach (data[i]) begin
    // Supply data before the address so that it will be available when the address changes.
    csr_wr(m_mbx_soc_ral.soc_doe_intr_msg_data, data[i]);
    // Supply the address and toggle the MSB of the register to mark the change.
    csr_wr(m_mbx_soc_ral.soc_doe_intr_msg_addr, {!i[0], addr[i]});
    pair_read.get();
    // Vary the number of RoT polls between pairs.
    delay($urandom_range('h3f, 0));
  end
endtask : send_data

task mbx_doe_intr_msg_vseq::await_new_addr(uvm_reg_data_t prev_addr,
                                           output uvm_reg_data_t new_addr);
  forever begin
    csr_rd(ral.doe_intr_msg_addr, new_addr);
    if (new_addr[top_pkg::TL_DW-1] != prev_addr[top_pkg::TL_DW-1]) begin
      break;
    end
    `DV_CHECK_EQ(new_addr, prev_addr, "DOE_INTR_MSG_ADDR changed without toggling its MSB")
  end
endtask : await_new_addr

task mbx_doe_intr_msg_vseq::check_data;
  uvm_reg_data_t act_addr, act_data;
  uvm_reg_data_t prev_addr = ral.doe_intr_msg_addr.get_reset();
  for (int unsigned i = 0; i < NumRandWords; i++) begin
    await_new_addr(prev_addr, act_addr);
    // The data was sent before the address, so it should already be valid.
    csr_rd(ral.doe_intr_msg_data, act_data);
    pair_read.put();
    // Check both values against expectations.
    // TODO: Ideally we'd leave the scoreboard to check against a prediction but presently we
    // there is no loosely-timed model of register changes and the values can briefly differ on
    // the RoT and SoC sides.
    `DV_CHECK_EQ(act_addr, {!i[0], addr[i]}, "DOE_INTR_MSG_ADDR does not have the expected value")
    `DV_CHECK_EQ(act_data, data[i], "DOE_INTR_MSG_DATA does not have the expected value")
    prev_addr = {!i[0], addr[i]};
  end
endtask : check_data

task mbx_doe_intr_msg_vseq::body();
  `uvm_info(`gfn, "body -- doe_intr_msg test -- Start", UVM_DEBUG)
  pair_read = new(0);
  fork
    send_data();
    check_data();
  join
  `uvm_info(`gfn, "body -- doe_intr_msg test -- End", UVM_DEBUG)
endtask : body
