// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// An parameterised interface that is bound into the top-level of rom_ctrl.
//
// The rom_ctrl module is parameterised and there's not really a convenient way to avoid the bound
// interface being parameterised as well (because it needs to use upwards hierarchical references in
// a way that depends on the parameters in rom_ctrl).
//
// Unfortunately, that's really annoying for an environment that wants to communicate with the
// interface, because the resulting virtual rom_ctrl_if type would itself need to be parameterised.
//
// To solve the problem, this interface instantiates a copy of rom_ctrl_if inside it called
// u_rom_ctrl_if and the testbench passes *that* (non-parameterised) interface to the environment.
//
// The Bound parameter is passed with a value of 1 whenever this interface is bound into the design
// and everything inside the interface that uses hierarchical references is inside a generate block
// that depends on it. This avoids elaboration-time errors from the EDA tool if we don't happen to
// instantiate the interface anywhere.
//
// To communicate with the signals of rom_ctrl, this interface uses upwards references (connected to
// wires inside the interface). See notes above the block of wires below.

interface rom_ctrl_bound_if
  import prim_rom_pkg::rom_cfg_req_t;
  import prim_rom_pkg::rom_cfg_rsp_t;
#(
  parameter bit Bound = 0,
  parameter bit SecDisableScrambling = 0
)
();

  if (Bound) begin : gen_bound
    // Wires for the ports of rom_ctrl
    //
    // Outputs from the dut are always mirrored to the corresponding wire here.
    //
    // The behaviour for dut inputs depends on u_rom_ctrl_if.is_active. If the interface is active
    // then this is a block-level simulation and we want to drive rom_ctrl's inputs with signals
    // from inside u_rom_ctrl_if. If the interface is passive then we want to consume the dut's view
    // of the signals.
    //
    // This dynamic behaviour behaves the same as these wires being inout ports of the interface,
    // connected up at bind time, except that doing so requires the destination signals to be wires
    // (a constraint that we don't want to make on the RTL).
    wire                             clk_i_port;
    wire                             rst_ni_port;
    wire rom_cfg_req_t               rom_cfg_i_port;
    wire rom_cfg_rsp_t               rom_cfg_o_port;
    wire tlul_pkg::tl_h2d_t          rom_tl_i_port;
    wire tlul_pkg::tl_d2h_t          rom_tl_o_port;
    wire tlul_pkg::tl_h2d_t          regs_tl_i_port;
    wire tlul_pkg::tl_d2h_t          regs_tl_o_port;
    wire prim_alert_pkg::alert_rx_t  alert_rx_i_port;
    wire prim_alert_pkg::alert_tx_t  alert_tx_o_port;
    wire rom_ctrl_pkg::pwrmgr_data_t pwrmgr_data_o_port;
    wire rom_ctrl_pkg::keymgr_data_t keymgr_data_o_port;
    wire kmac_pkg::app_rsp_t         kmac_data_i_port;
    wire kmac_pkg::app_req_t         kmac_data_o_port;

    // The MIRROR_* macros use continuous assignments to ensure that the interface's view of the
    // signals matches that of the dut.
    //
    // NOTE: A continuous assignment takes a delta cycle. This means it won't work to wait on an
    //       edge of the source version of clk_i and then to wait for the next edge on the other
    //       version: the second wait will complete in zero time.
`define MIRROR_PASSIVE(port_name, wire_name)                            \
  assign wire_name = rom_ctrl.port_name;
`define MIRROR_ACTIVE(port_name, wire_name)                             \
  assign wire_name = u_rom_ctrl_if.is_active ? 'z : rom_ctrl.port_name; \
  initial begin                                                         \
    wait(u_rom_ctrl_if.is_active);                                      \
    force rom_ctrl.port_name = wire_name;                               \
    wait(!u_rom_ctrl_if.is_active);                                     \
    release rom_ctrl.port_name;                                         \
  end

    `MIRROR_ACTIVE(clk_i, clk_i_port)
    `MIRROR_ACTIVE(rst_ni, rst_ni_port)
    `MIRROR_PASSIVE(rom_cfg_i, rom_cfg_i_port)
    `MIRROR_PASSIVE(rom_cfg_o, rom_cfg_o_port)
    `MIRROR_ACTIVE(rom_tl_i, rom_tl_i_port)
    `MIRROR_PASSIVE(rom_tl_o, rom_tl_o_port)
    `MIRROR_ACTIVE(regs_tl_i, regs_tl_i_port)
    `MIRROR_PASSIVE(regs_tl_o, regs_tl_o_port)
    `MIRROR_ACTIVE(alert_rx_i, alert_rx_i_port)
    `MIRROR_PASSIVE(alert_tx_o, alert_tx_o_port)
    `MIRROR_PASSIVE(pwrmgr_data_o, pwrmgr_data_o_port)
    `MIRROR_PASSIVE(keymgr_data_o, keymgr_data_o_port)
    `MIRROR_ACTIVE(kmac_data_i, kmac_data_i_port)
    `MIRROR_PASSIVE(kmac_data_o, kmac_data_o_port)

`undef MIRROR_ACTIVE
`undef MIRROR_PASSIVE

    bit force_kmac_rsp_valid;
    bit kmac_rsp_valid_forced;

    if (!SecDisableScrambling) begin : gen_enable_scrambling
      // Force a signal as if kmac_data_i.rsp_valid had been overridden to be high for a cycle.
      //
      // Start this override on a posedge of force_kmac_rsp_valid. The override lasts until the next
      // negedge of the clock or reset is asserted. When the override is complete, this flips
      // kmac_rsp_valid_forced.
      initial begin
        kmac_rsp_valid_forced = 0;
        forever begin
          wait(force_kmac_rsp_valid);
          force gen_fsm_scramble_enabled.u_checker_fsm.kmac_done_i = 1;
          wait_n_clk_or_rst();
          release gen_fsm_scramble_enabled.u_checker_fsm.kmac_done_i;
          kmac_rsp_valid_forced ^= 1;
          wait(!force_kmac_rsp_valid);
        end
      end
    end else begin : gen_disable_scrambling
      // Respond to force_kmac_rsp_valid with kmac_rsp_valid_forced in the same way as the code above
      // does when scrambling is enabled.
      initial begin
        kmac_rsp_valid_forced = 0;
        forever begin
          wait(force_kmac_rsp_valid);
          wait_n_clk_or_rst();
          kmac_rsp_valid_forced ^= 1;
          wait(!force_kmac_rsp_valid);
        end
      end
    end

    // Watch the bus_rom_idx ports in u_rom_ctrl_if. On a posedge of override_bus_rom_idx, use the
    // value from desired_bus_rom_idx to override the next request that comes out of
    // u_tl_adapter_rom. This means that operation will end up asking for the given word instead of
    // the one it expected.
    //
    // The override lasts until the A channel valid signal drops again or reset is asserted. At this
    // point, flip bus_rom_idx_overridden.
    bit          override_bus_rom_idx;
    int unsigned desired_bus_rom_idx;
    bit          bus_rom_idx_overridden;

    initial begin
      bus_rom_idx_overridden = 0;
      forever begin
        wait(override_bus_rom_idx);

        // Wait for the valid signal for the A channel being passed from the rom_tl_i input port (ROM
        // read requests from the bus), but drop out early if reset is asserted.
        fork : isolation_fork0 begin
          fork
            wait(u_tl_adapter_rom.tl_i.a_valid);
            wait(!rst_ni_port);
          join_any
          disable fork;
        end join

        // If reset has not been asserted, a_valid must have been asserted. Override the address
        // coming out of the TL adapter that is being addressed by the A channel we've just seen.
        if (rst_ni_port) begin
          force u_tl_adapter_rom.addr_o = desired_bus_rom_idx;

          // Wait until the valid signal from the A channel drops again, showing that the A channel
          // transaction is complete. Finish early on a reset.
          fork : isolation_fork begin
            fork
              wait(!u_tl_adapter_rom.tl_i.a_valid);
              wait(!rst_ni_port);
            join_any
            disable fork;
          end join

          // Release the override.
          release u_tl_adapter_rom.addr_o;
        end

        // Switch the phase of bus_rom_idx_overridden
        bus_rom_idx_overridden ^= 1;

        wait(!override_bus_rom_idx);
      end
    end

    // Override the sel_bus_qq index that is used in the mux (between bus accesses and the FSM). On a
    // posedge of override_sel_bus_qq, use the value from desired_sel_bus_qq to override the mux
    // select for a single cycle.
    //
    // The override lasts until the next negedge of the clock or reset is asserted. When the override
    // is complete, this flips sel_bus_qq_overridden.
    bit                    override_sel_bus_qq;
    prim_mubi_pkg::mubi4_t desired_sel_bus_qq;
    bit                    sel_bus_qq_overridden;

    initial begin
      sel_bus_qq_overridden = 0;
      forever begin
        wait(override_sel_bus_qq);
        force u_mux.sel_bus_qq = desired_sel_bus_qq;
        wait_n_clk_or_rst();
        release u_mux.sel_bus_qq;
        sel_bus_qq_overridden ^= 1;
        wait(!override_sel_bus_qq);
      end
    end

    // Wait for a single negative edge of the clock, returning early if a reset is asserted.
    task static wait_n_clk_or_rst();
      fork : isolation_fork begin
        fork
          @(negedge clk_i_port);
          wait(!rst_ni_port);
        join_any
        disable fork;
      end join
    endtask

    rom_ctrl_if u_rom_ctrl_if (
      // rom_ctrl port connections
      .clk(clk_i_port),
      .rst_n(rst_ni_port),
      .rom_h2d(rom_tl_i_port),
      .rom_d2h(rom_tl_o_port),
      .regs_h2d(regs_tl_i_port),
      .regs_d2h(regs_tl_o_port),
      .alert_rx(alert_rx_i_port),
      .alert_tx(alert_tx_o_port),
      .pwrmgr_data(pwrmgr_data_o_port),
      .keymgr_data(keymgr_data_o_port),
      .kmac_rsp_data(kmac_data_i_port),
      .kmac_req_data(kmac_data_o_port),

      // Specific ports for communicating with tasks defined above
      .override_bus_rom_idx_o   (override_bus_rom_idx),
      .desired_bus_rom_idx_o    (desired_bus_rom_idx),
      .bus_rom_idx_overridden_i (bus_rom_idx_overridden),
      .override_sel_bus_qq_o    (override_sel_bus_qq),
      .desired_sel_bus_qq_o     (desired_sel_bus_qq),
      .sel_bus_qq_overridden_i  (sel_bus_qq_overridden),
      .force_kmac_rsp_valid_o   (force_kmac_rsp_valid),
      .kmac_rsp_valid_forced_i  (kmac_rsp_valid_forced),

      // Other status signals for rom_ctrl_if
      .scrambling_enabled_i (!SecDisableScrambling),
      .seen_fatal_error_i   (rom_ctrl.internal_alert)
    );
  end

endinterface
