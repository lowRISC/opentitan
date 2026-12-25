// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

`uvm_analysis_imp_decl(_reg_access)

`ifdef MBX_ENV_COV_32B_ADDR_BINS
  `dv_fatal("Did not expected MBX_ENV_COV_32B_ADDR_BINS to be defined already.");
`else
  `define MBX_ENV_COV_32B_ADDR_BINS \
    bins less_than_1MiB = {[0:'hf_ffff]}; \
    bins between_1MiB_and_2_GiB = {['h10_0000:'h7fff_ffff]}; \
    bins between_2_and_4_GiB = {['h8000_0000:'hffff_ffff]};
`endif

// Check that we have seen all significant Inbound and Outbound mailbox addresses within
// the RoT address space so that there are no restrictions upon the physical memory map,
// e.g. MSB clear as well as MSB set.
covergroup mbx_mem_range_cg with function sample(bit [top_pkg::TL_AW-1:0] imbx_base,
                                                 bit [top_pkg::TL_AW-1:0] ombx_base);
  option.per_instance = 1;
  option.name = "mem_range_cg";

  cp_imbx_base: coverpoint imbx_base {
    `MBX_ENV_COV_32B_ADDR_BINS
  }

  cp_ombx_base: coverpoint ombx_base {
    `MBX_ENV_COV_32B_ADDR_BINS
  }

  cr_imbx_base_X_ombx_base: cross
    cp_imbx_base,
    cp_ombx_base;

endgroup : mbx_mem_range_cg

// Check that all RoT-side CONTROL bits have been stimulated/unstimulated.
covergroup mbx_rot_control_cg with function sample(bit abort,
                                                   bit error,
                                                   bit sys_async_msg);
  option.per_instance = 1;
  option.name = "rot_control_cg";

  cp_abort: coverpoint abort;
  cp_error: coverpoint error;
  cp_sys_async_msg: coverpoint sys_async_msg;

endgroup : mbx_rot_control_cg

// Check that all RoT-side STATUS indicators have been observed both asserted and deasserted.
covergroup mbx_rot_status_cg with function sample(bit busy,
                                                  bit sys_intr_state,
                                                  bit sys_intr_enable,
                                                  bit sys_async_enable);
  option.per_instance = 1;
  option.name = "rot_status_cg";

  cp_busy: coverpoint busy;
  cp_sys_intr_state: coverpoint sys_intr_state;
  cp_sys_intr_enable: coverpoint sys_intr_enable;
  cp_sys_async_enable: coverpoint sys_async_enable;

endgroup : mbx_rot_status_cg

// Check that all SoC-side CONTROL bits have been stimulated.
covergroup mbx_soc_control_cg with function sample(bit abort,
                                                   bit doe_intr_en,
                                                   bit doe_async_msg_en,
                                                   bit go);
  option.per_instance = 1;
  option.name = "soc_control_cg";

  cp_abort: coverpoint abort;
  cp_doe_intr_en: coverpoint doe_intr_en;
  cp_doe_async_msg_en: coverpoint doe_async_msg_en;
  cp_go: coverpoint go;

endgroup : mbx_soc_control_cg

// Ensure that we have observed all SoC-side STATUS indicators both asserted and deasserted.
covergroup mbx_soc_status_cg with function sample(bit busy,
                                                  bit doe_intr_status,
                                                  bit error,
                                                  bit doe_async_msg_status,
                                                  bit ready);
  option.per_instance = 1;
  option.name = "soc_status_cg";

  cp_busy: coverpoint busy;
  cp_doe_intr_status: coverpoint doe_intr_status;
  cp_error: coverpoint error;
  cp_doe_async_msg_status: coverpoint doe_async_msg_status;
  cp_ready: coverpoint ready;

endgroup : mbx_soc_status_cg

// Check that we have observed corner-case response lengths.
covergroup mbx_object_size_cg with function sample(bit [10:0] object_size);
  option.per_instance = 1;
  option.name = "object_size_cg";

  cp_object_size: coverpoint object_size {
    bins one_word = {1};
    bins below_256 = {[2:255]};
    bins above_256 = {[256:1023]};
    bins max_size = {1024};
  }

endgroup : mbx_object_size_cg

// Collect coverage of the interrupt pin(s) on the SoC side.
// RoT-side interrupt pins are sampled in the CIP layer.
covergroup mbx_soc_intr_pins_cg (uint num_interrupts) with function sample(uint intr_pin,
                                                                           bit  intr_pin_value);
  cp_intr_pin: coverpoint intr_pin {
    bins all_pins[] = {[0:num_interrupts-1]};
  }
  cp_intr_pin_value: coverpoint intr_pin_value {
    bins values[] = {0, 1};
    bins transitions[] = (0 => 1), (1 => 0);
  }
  cp_intr_pins_all_values: cross cp_intr_pin, cp_intr_pin_value;
endgroup : mbx_soc_intr_pins_cg

// Check that different DOE interrupt message address/data values have been observed,
// on both register interfaces (RoT- and SoC-side).
//
// The DOE_INTR_MSG_ADDR and DOE_INTR_MSG_DATA registers are simply 32-bit channels
// presented from the SoC interface to the RoT interface; just ensure that each
// bit has independently been seen in both possible states.
covergroup mbx_doe_intr_msg_addr_cg(uint addr_width) with function sample(uint addr_bit,
                                                                          uint addr_bit_value);
  cp_addr_bit: coverpoint addr_bit {
    bins all_bits[] = {[0:addr_width-1]};
  }
  cp_addr_bit_value: coverpoint addr_bit_value {
    bins values[] = {0, 1};
    bins transitions[] = (0 => 1), (1 => 0);
  }
  cr_addr_bit_X_addr_bit_value: cross cp_addr_bit, cp_addr_bit_value;
endgroup : mbx_doe_intr_msg_addr_cg

covergroup mbx_doe_intr_msg_data_cg(uint data_width) with function sample(uint data_bit,
                                                                          uint data_bit_value);
  cp_data_bit: coverpoint data_bit {
    bins all_bits[] = {[0:data_width-1]};
  }
  cp_data_bit_value: coverpoint data_bit_value {
    bins values[] = {0, 1};
    bins transitions[] = (0 => 1), (1 => 0);
  }
  cr_data_bit_X_data_bit_value: cross cp_data_bit, cp_data_bit_value;
endgroup : mbx_doe_intr_msg_data_cg

class mbx_env_cov extends cip_base_env_cov #(.CFG_T(mbx_env_cfg));
  `uvm_component_utils(mbx_env_cov)

  mbx_mem_range_cg mem_range_cg;
  mbx_rot_control_cg rot_control_cg;
  mbx_rot_status_cg rot_status_cg;
  mbx_soc_control_cg soc_control_cg;
  mbx_soc_status_cg soc_status_cg;
  mbx_object_size_cg object_size_cg;
  mbx_doe_intr_msg_addr_cg doe_intr_msg_addr_cg;
  mbx_doe_intr_msg_data_cg doe_intr_msg_data_cg;

  // The register model of the SoC interface
  mbx_soc_reg_block m_mbx_soc_ral;

  // The register accesses that the predictor takes
  uvm_analysis_imp_reg_access #(mbx_reg_access_t, mbx_env_cov) m_reg_access_imp;

  // Standard SV/UVM methods
  extern function new(string name, uvm_component parent);
  extern virtual function void build_phase(uvm_phase phase);

  // Class specific methods

  // Sample the covergroups of a register access, unless the scoreboard is off
  extern function void write_reg_access(mbx_reg_access_t acc);

  // Sample the covergroups of a register access on the core interface
  extern local function void sample_core_access(tl_seq_item item, uvm_reg csr,
                                                bit [MbxCoreError:0] intr_state);

  // Sample the covergroups of a register access on the SoC interface
  extern local function void sample_soc_access(tl_seq_item item, uvm_reg csr, bit presented);
endclass : mbx_env_cov


function mbx_env_cov::new(string name, uvm_component parent);
  super.new(name, parent);
  mem_range_cg = new();
  rot_control_cg = new();
  rot_status_cg = new();
  soc_control_cg = new();
  soc_status_cg = new();
  object_size_cg = new();
  doe_intr_msg_addr_cg = new(top_pkg::TL_AW);
  doe_intr_msg_data_cg = new(top_pkg::TL_DW);
endfunction : new

function void mbx_env_cov::build_phase(uvm_phase phase);
  super.build_phase(phase);
  `downcast(m_mbx_soc_ral, cfg.ral_models[cfg.mbx_soc_ral_name])
  m_reg_access_imp = new("m_reg_access_imp", this);
endfunction : build_phase

function void mbx_env_cov::write_reg_access(mbx_reg_access_t acc);
  if (!cfg.get_en_scb_model()) begin
    return;
  end
  if (acc.csr.get_parent() == m_mbx_soc_ral) begin
    sample_soc_access(acc.item, acc.csr, acc.presented);
  end else begin
    sample_core_access(acc.item, acc.csr, acc.intr_state);
  end
endfunction : write_reg_access

function void mbx_env_cov::sample_core_access(tl_seq_item item, uvm_reg csr,
                                              bit [MbxCoreError:0] intr_state);
  mbx_core_reg_block ral = cfg.ral;

  if (item.is_write()) begin
    case (csr.get_name())
      "intr_test": begin
        // Sample tested interrupts, with INTR_STATE as the write left it
        uvm_reg_data_t intr_enable = `gmv(ral.intr_enable);

        foreach (item.a_data[i]) begin
          intr_test_cg.sample(i, item.a_data[i], intr_enable[i], intr_state[i]);
        end
      end
      "control": begin
        // Collect coverage on stimulation of CONTROL bits.
        rot_control_cg.sample(.abort(get_field_val(ral.control.abort, item.a_data)),
                              .error(get_field_val(ral.control.error, item.a_data)),
                              .sys_async_msg(get_field_val(ral.control.sys_async_msg,
                                                           item.a_data)));
      end
      "outbound_object_size": begin
        object_size_cg.sample(get_field_val(ral.outbound_object_size.cnt, item.a_data));
      end
      default: ;
    endcase
  end else begin
    case (csr.get_name())
      "status": begin
        // Collect coverage for the observed DUT status indicators.
        rot_status_cg.sample(
          .busy(get_field_val(ral.status.busy, item.d_data)),
          .sys_intr_state(get_field_val(ral.status.sys_intr_state, item.d_data)),
          .sys_intr_enable(get_field_val(ral.status.sys_intr_enable, item.d_data)),
          .sys_async_enable(get_field_val(ral.status.sys_async_enable, item.d_data)));
      end
      "intr_state": begin
        uvm_reg_data_t intr_enable = `gmv(ral.intr_enable);
        uvm_reg_data_t intr_state  = item.d_data;

        foreach (item.d_data[i]) begin
          intr_cg.sample(i, intr_enable[i], intr_state[i]);
          intr_pins_cg.sample(i, cfg.intr_vif.pins[i]);
        end
      end
      "doe_intr_msg_addr": begin
        uvm_reg_data_t addr = item.d_data;

        // Collect coverage to be sure that we have seen each of the bits in each of its two
        // possible states.
        foreach (addr[i]) begin
          doe_intr_msg_addr_cg.sample(i, addr[i]);
        end
      end
      "doe_intr_msg_data": begin
        uvm_reg_data_t data = item.d_data;

        foreach (data[i]) begin
          doe_intr_msg_data_cg.sample(i, data[i]);
        end
      end
      default: ;
    endcase
  end
endfunction : sample_core_access

function void mbx_env_cov::sample_soc_access(tl_seq_item item, uvm_reg csr, bit presented);
  mbx_core_reg_block ral = cfg.ral;

  if (item.is_write()) begin
    if (csr.get_name() == "soc_control") begin
      if (presented) begin
        mem_range_cg.sample(`gmv(ral.inbound_base_address), `gmv(ral.outbound_base_address));
      end
      // Collect coverage on stimulation of SOC_CONTROL bits.
      soc_control_cg.sample(
        .abort(get_field_val(m_mbx_soc_ral.soc_control.abort, item.a_data)),
        .doe_intr_en(get_field_val(m_mbx_soc_ral.soc_control.doe_intr_en, item.a_data)),
        .doe_async_msg_en(get_field_val(m_mbx_soc_ral.soc_control.doe_async_msg_en,
                                        item.a_data)),
        .go(get_field_val(m_mbx_soc_ral.soc_control.go, item.a_data)));
    end
  end else if (csr.get_name() == "soc_status") begin
    // Collect coverage for the observed DUT status indicators.
    soc_status_cg.sample(
      .busy(get_field_val(m_mbx_soc_ral.soc_status.busy, item.d_data)),
      .doe_intr_status(get_field_val(m_mbx_soc_ral.soc_status.doe_intr_status, item.d_data)),
      .error(get_field_val(m_mbx_soc_ral.soc_status.error, item.d_data)),
      .doe_async_msg_status(get_field_val(m_mbx_soc_ral.soc_status.doe_async_msg_status,
                                          item.d_data)),
      .ready(get_field_val(m_mbx_soc_ral.soc_status.ready, item.d_data)));
  end
endfunction : sample_soc_access
