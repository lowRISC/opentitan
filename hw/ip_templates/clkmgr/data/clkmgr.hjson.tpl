// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
<%
from ipgen.clkmgr_gen import (config_clk_meas, get_all_srcs, get_rg_srcs,
                               get_sw_clk_keys)
all_srcs = get_all_srcs(src_clks, derived_clks)
rg_srcs = get_rg_srcs(typed_clocks)
sw_clk_keys = get_sw_clk_keys(typed_clocks)
from ipgen.manager_split import clkmgr_split_srcs
# The partition that receives a source clock hosts its clocks (the clock_srcs of the top). A derived
# clock comes from a source of the primary partition, which has the dividers (clkmgr_gen checks).
primary_srcs, aon_src = clkmgr_split_srcs(src_clks)
# The one always-on source clock, which the secondary partition receives. topgen checks that
# there is exactly one.
aon = aon_src['name']
%>
# CLKMGR register template
#
{
  name:               "clkmgr",
  human_name:         "Clock Manager",
  one_line_desc:      "Derives and monitors on-chip clock signals, handles clock gating requests from power manager and software",
  one_paragraph_desc: '''
  Clock Manager derives on-chip clocks from root clock signals provided by Analog Sensor Top (AST).
  Input and output clocks may be asynchronous to each other.
  During clock derivation, Clock Manager can divide clocks to lower frequencies and gate clocks based on control signals from the power manager and to a limited extent from software.
  For example, the idle status of relevant hardware blocks is tracked and clock gating requests from software are ignored as long as these blocks are active.
  Further security features include switchable clock jitter, continuous monitoring of clock frequencies, and various countermeasures to deter fault injection (FI) attacks.
  '''
  // Unique comportable IP identifier defined under KNOWN_CIP_IDS in the regtool.
  cip_id:             "4",
  design_spec:        "../doc",
  dv_doc:             "../doc/dv",
  hw_checklist:       "../doc/checklist",
  sw_checklist:       "/sw/device/lib/dif/dif_clkmgr",
  revisions: [
    {
      version:            "1.0.1",
      life_stage:         "L1",
      design_stage:       "D3",
      verification_stage: "V2S",
      dif_stage:          "S2",
      commit_id:          "676fe222252f7a9fc4e0f4b2a4c14c53dfff1b96",
    }
    {
      version:            "2.0.0",
      life_stage:         "L1",
      design_stage:       "D2",
      verification_stage: "V1",
      dif_stage:          "S1",
    }
  ]
  // The scan mode enters one partition only (scan_partition), the one in the power domain where the
  // top generates it, and reaches the other partition through intraip_s2p or intraip_p2s. In the
  // current tops that is the secondary partition, in the always-on power domain. A top that
  // generates it in the power domain that powers down would need the primary partition.
  scan: "true",
  scan_partition: "secondary",
  is_split_ip: "true",
  clocking: {
    primary: [
      {clock: "clk_i", reset: "rst_ni", primary: true},
      {reset: "rst_root_ni"},
% for src in primary_srcs:
      {clock: "clk_${src['name']}_i", reset: "rst_${src['name']}_ni"},
% endfor
      // The clock measurement of the primary partition uses the always-on clocks as its reference,
      // so the primary partition also takes their resets.
      {reset: "rst_${aon}_ni"},
% for src in derived_clks.values():
      {clock: "clk_${src['name']}_i", reset: "rst_${src['name']}_ni", internal: true},
% endfor
% for root, clk_family in parent_child_clks.items():
  % for clk in clk_family:
      {reset: "rst_root_${clk}_ni"},
  % endfor
% endfor
    ],
    // The always-on source clock enters the block in the secondary partition, which buffers it and
    // forwards it to the primary partition, gated around the clamp of the primary partition's power
    // domain. Each partition has its own port for the reset of the source.
    secondary: [
      {clock: "clk_${aon}_i", reset: "rst_${aon}_ni", primary: true},
    ],
  },
  bus_interfaces: [
    { protocol: "tlul", direction: "device" }
  ],
  alert_list: [
    { name: "recov_fault",
      desc: '''
      This recoverable alert is triggered when there are measurement errors.
      '''
    }
    { name: "fatal_fault",
      desc: '''
      This fatal alert is triggered when a fatal TL-UL bus integrity fault is detected.
      '''
    }
  ],
  regwidth: "32",
  param_list: [
    { name: "NumGroups",
      desc: "Number of clock groups",
      type: "int",
      default: "${number_of_clock_groups}",
      local: "true"
    },
    { name: "NumSwGateableClocks",
      desc: "Number of SW gateable clocks",
      type: "int",
      default: "${len(typed_clocks['sw_clks'])}",
      local: "true"
    },
    { name: "NumHintableClocks",
      desc: "Number of hintable clocks",
      type: "int",
      default: "${len(hint_names)}",
      local: "true"
    },
  ],

  features: [
% for clk_name in typed_clocks['sw_clks']:
<%
  feature_name = sw_clk_keys[clk_name].upper()
%>\
    { name: "CLKMGR.ENABLE.${feature_name}",
      desc: "Gating of ${feature_name} peripheral clock."
    }
% endfor
% for sig in typed_clocks['hint_clks'].values():
<%
  target_unit = sig['endpoint_ip'].upper()
%>\
    { name: "CLKMGR.HINT.${target_unit}",
      desc: "Gating of ${target_unit} transactional clock."
    }
% endfor
    { name: "CLKMGR.MEAS_CTRL.REGWEN",
      desc: '''Control modification of all clock frequency and timeout
            measurements.
            '''
    }
% for clk in rg_srcs:
    { name: "CLKMGR.MEAS_CTRL.${clk.upper()}",
      desc: "Frequency and timeout measurements of ${clk.upper()} clock."
    }
% endfor
    { name: "CLKMGR.MEAS_CTRL.RECOV_ERR",
      desc: "Frequency and timeout measurements can flag recoverable errors."
    }
% if ext_clk_bypass:
    { name: "CLKMGR.LC_EXTCLK.SPEED",
      desc: "Speed of LC controlled modification of external clock."
    }
    { name: "CLKMGR.SW_EXTCLK.REGWEN",
      desc: "Control software modification of external clock configuration."
    }
    { name: "CLKMGR.SW_EXTCLK.HIGH_SPEED",
      desc: "Software configuration of external clock running at 96 MHz."
    }
    { name: "CLKMGR.SW_EXTCLK.LOW_SPEED",
      desc: "Software configuration of external clock running at 48 MHz."
    }
% endif
    { name: "CLKMGR.JITTER.REGWEN",
      desc: "Control modification of clock jitter enable."
    }
    { name: "CLKMGR.JITTER.ENABLE",
      desc: "Enable clock jitter."
    }
    { name: "CLKMGR.ALERT_HANDLER.CLOCK_STATUS",
      desc: "Inform alert handler about clock enable status for each clock."
    }
]

  inter_signal_list: [
    { struct:  "clkmgr_out_primary",
      type:    "uni",
      name:    "clocks",
      act:     "req",
      partition: "primary",
      package: "clkmgr_pkg",
      desc:    '''
        Primary partition: the clocks that it outputs. See [Signals Between the
        Partitions](#signals-between-the-partitions) for the fields.
      '''
    },

    { struct:  "clkmgr_out_secondary",
      type:    "uni",
      name:    "clocks_secondary",
      act:     "req",
      partition: "secondary",
      package: "clkmgr_pkg",
      desc:    '''
        Secondary partition: the clocks that it outputs. See [Signals Between the
        Partitions](#signals-between-the-partitions) for the fields.
      '''
    },

    { struct:  "clkmgr_cg_en_primary",
      type:    "uni",
      name:    "cg_en",
      act:     "req",
      partition: "primary",
      package: "clkmgr_pkg",
      desc:    '''
        Primary partition: the clock gating indication of every clock, named after the clock
        without `clk_`. True means the clock is gated.
      '''
    },


    { struct:  "logic",
      type:    "uni",
      name:    "main_pd_aon_clk_en",
      act:     "rcv",
      package: "",
      partition: "secondary",
      desc:    '''
        Secondary partition: from the power manager. Gates the copy of the clock from the always-on
        source for the primary partition. The power manager closes the gate one slow clock cycle
        before the Main power domain is clamped, and only when the domain powers down. It opens the
        gate one cycle after the clamp releases. The clock therefore does not glitch at the clamp.
        See the pwrmgr interface definition for more details of main_pd_aon_clk_en_o.
      '''
    },
    // Intra-IP signalling between the partitions. Each direction has a req end in the partition
    // that drives it and a rcv end in the partition that receives it. topgen connects the two ends.
    { struct:  "intraip_s2p",
      type:    "uni",
      name:    "intraip_s2p",
      act:     "req",
      partition: "secondary",
      package: "clkmgr_pkg",
      desc:    '''
        Secondary partition: the signals that it sends to the primary partition. See [Signals
        Between the Partitions](#signals-between-the-partitions) for the fields.
      '''
    },

    { struct:  "intraip_s2p",
      type:    "uni",
      name:    "intraip_s2p",
      act:     "rcv",
      partition: "primary",
      package: "clkmgr_pkg",
      desc:    '''
        Primary partition: the signals that it receives from the secondary partition. See [Signals
        Between the Partitions](#signals-between-the-partitions) for the fields.
      '''
    },

    { struct:  "intraip_p2s",
      type:    "uni",
      name:    "intraip_p2s",
      act:     "req",
      partition: "primary",
      package: "clkmgr_pkg",
      desc:    '''
        Primary partition: the signals that it sends to the secondary partition. See [Signals
        Between the Partitions](#signals-between-the-partitions) for the fields.
      '''
    },

    { struct:  "intraip_p2s",
      type:    "uni",
      name:    "intraip_p2s",
      act:     "rcv",
      partition: "secondary",
      package: "clkmgr_pkg",
      desc:    '''
        Secondary partition: the signals that it receives from the primary partition. See [Signals
        Between the Partitions](#signals-between-the-partitions) for the fields.
      '''
    },
% if ext_clk_bypass:

    { struct:  "lc_tx",
      type:    "uni",
      name:    "lc_hw_debug_en",
      act:     "rcv",
      package: "lc_ctrl_pkg",
      desc:    '''
        Primary partition: from the life cycle controller. Allows the software request for the
        external clock, in [`EXTCLK_CTRL.SEL`](registers.md#extclk_ctrl).
      '''
    },

    { struct:  "mubi4",
      type:    "uni",
      name:    "io_clk_byp_req",
      act:     "req",
      package: "prim_mubi_pkg",
      desc:    '''
        Primary partition: to the AST. Requests that the io source clock is switched to the external
        clock, for the request of the life cycle controller.
      '''
    },

    { struct:  "mubi4",
      type:    "uni",
      name:    "io_clk_byp_ack",
      act:     "rcv",
      package: "prim_mubi_pkg",
      desc:    '''
        Primary partition: from the AST. Acknowledges `io_clk_byp_req`.
      '''
    },

    { struct:  "mubi4",
      type:    "uni",
      name:    "all_clk_byp_req",
      act:     "req",
      package: "prim_mubi_pkg",
      desc:    '''
        Primary partition: to the AST. Requests that every source clock is switched to the external
        clock, for the request of software in [`EXTCLK_CTRL.SEL`](registers.md#extclk_ctrl), while
        `lc_hw_debug_en` allows it.
      '''
    },

    { struct:  "mubi4",
      type:    "uni",
      name:    "all_clk_byp_ack",
      act:     "rcv",
      package: "prim_mubi_pkg",
      desc:    '''
        Primary partition: from the AST. Acknowledges `all_clk_byp_req`. Software reads it in
        [`EXTCLK_STATUS`](registers.md#extclk_status).
      '''
    },

    { struct:  "mubi4",
      type:    "uni",
      name:    "hi_speed_sel",
      act:     "req",
      package: "prim_mubi_pkg",
      desc:    '''
        Primary partition: to the AST. Whether the external clock is high speed, from
        [`EXTCLK_CTRL.HI_SPEED_SEL`](registers.md#extclk_ctrl). True only while `all_clk_byp_req` is
        True, and in reset.
      '''
    },

    { struct:  "mubi4",
      type:    "uni",
      name:    "div_step_down_req",
      act:     "rcv",
      package: "prim_mubi_pkg",
      desc:    '''
        Primary partition: from the AST. Requests that the dividers halve their divisor, which
        doubles the divided clocks' frequency, while the external clock runs at half speed.
      '''
    },

    { struct:  "lc_tx",
      type:    "uni",
      name:    "lc_clk_byp_req",
      act:     "rcv",
      package: "lc_ctrl_pkg",
      desc:    '''
        Primary partition: from the life cycle controller. Requests that the io source clock is
        switched to the external clock.
      '''
    },

    { struct:  "lc_tx",
      type:    "uni",
      name:    "lc_clk_byp_ack",
      act:     "req",
      package: "lc_ctrl_pkg",
      desc:    '''
        Primary partition: to the life cycle controller. Acknowledges `lc_clk_byp_req` once the AST
        has acknowledged `io_clk_byp_req` and the dividers have stepped down.
      '''
    },
  % endif

    { struct:  "mubi4",
      type:    "uni",
      name:    "jitter_en",
      act:     "req",
      package: "prim_mubi_pkg",
      desc:    '''
        Primary partition: to the AST. Enables clock jitter, from
        [`JITTER_ENABLE`](registers.md#jitter_enable).
      '''
    },

  // Exported clocks
% for intf in exported_clks:
    { struct:  "clkmgr_${intf}_out",
      type:    "uni",
      name:    "clocks_${intf}",
      act:     "req",
      package: "clkmgr_pkg",
      desc:    '''
        Primary partition: the clocks exported for the ${intf} interface.
      '''
    },
% endfor

    { struct:  "pwr_clk",
      type:    "req_rsp",
      name:    "pwr",
      act:     "rsp",
      // The power manager is in the same power domain as the secondary partition.
      partition: "secondary",
      desc:    '''
        Secondary partition: from the power manager, the clock enable request of each source clock
        that is not always-on, and to it, the status of each of their root gates.
      '''
    },

    { struct:  "mubi4",
      type:    "uni",
      name:    "idle",
      act:     "rcv",
      package: "prim_mubi_pkg",
      width:   "${len(hint_names)}",
      desc:    '''
        Primary partition: from the units with hinted clocks, one per unit, in the order of
        `clkmgr_pkg::hint_names_e`. True means the unit is idle, so its clock can be gated.
      '''
    },
% if ext_clk_bypass:
    { struct:  "mubi4",
      desc:    '''
        Primary partition: from the AST. Indicates clocks are calibrated and frequencies accurate.
        While False, the measurements are disabled.
      '''
      type:    "uni",
      name:    "calib_rdy",
      act:     "rcv",
      package: "prim_mubi_pkg",
      default: "prim_mubi_pkg::MuBi4True"
    },
% endif
  ],

  countermeasures: [
    { name: "BUS.INTEGRITY",
      desc: "End-to-end bus integrity scheme."
    },
    { name: "TIMEOUT.CLK.BKGN_CHK",
      desc: "Background check for clock timeout."
    },
    { name: "MEAS.CLK.BKGN_CHK",
      desc: "Background check for clock frequency."
    },
    { name: "MEAS.CONFIG.SHADOW",
      desc: "Measurement configurations are shadowed."
    }
    { name: "IDLE.INTERSIG.MUBI",
      desc: "Idle inputs are multibit encoded."
    }
  % if ext_clk_bypass:
    { name: "LC_CTRL.INTERSIG.MUBI",
      desc: "The life cycle control signals are multibit encoded."
    }
    { name: "LC_CTRL_CLK_HANDSHAKE.INTERSIG.MUBI",
      desc: "The life cycle clock req/ack signals are multibit encoded."
    }
    { name: "CLK_HANDSHAKE.INTERSIG.MUBI",
      desc: "The external clock req/ack signals are multibit encoded."
    }
    { name: "DIV.INTERSIG.MUBI",
      desc: "Divider step down request is multibit encoded."
    }
  % endif
    { name: "JITTER.CONFIG.MUBI",
      desc: "The jitter enable configuration is multibit encoded."
    }
    { name: "IDLE.CTR.REDUN",
      desc: "Idle counter is duplicated."
    }
    { name: "MEAS.CONFIG.REGWEN",
      desc: "The measurement controls protected with regwen."
    }
    { name: "CLK_CTRL.CONFIG.REGWEN",
      desc: "Software controlled clock requests are proteced with regwen."
    }
% if main_clk_div:
    { name: "MAIN_CLK_DIV.CONFIG.REGWEN",
      desc: "The divider value of the main clock is protected with regwen."
    }
    { name: "MAIN_CLK_DIV.CONFIG.MUBI",
      desc: "The divider value of the main clock is multibit encoded."
    }
    { name: "MAIN_CLK_DIV.CTR.REDUN",
      desc: "The divider of the main clock is duplicated, and the cycle counts of both copies are compared."
    }
% endif

  ]

  registers: [
  % if ext_clk_bypass:
    { name: "EXTCLK_CTRL_REGWEN",
      desc: "External clock control write enable",
      swaccess: "rw0c",
      hwaccess: "none",
      fields: [
        { bits: "0",
          name: "EN",
          resval: "1"
          desc: '''
            When 1, the value of !!EXTCLK_CTRL can be set.  When 0, writes to !!EXTCLK_CTRL have no
            effect.
          '''
        },
      ]
    },

    { name: "EXTCLK_CTRL",
      desc: '''
        Select external clock
      ''',
      regwen: "EXTCLK_CTRL_REGWEN",
      swaccess: "rw",
      hwaccess: "hro",
      fields: [
        {
          bits: "3:0",
          name: "SEL",
          mubi: true,
          desc: '''
            When the current value is not kMultiBitBool4True, writing a value of kMultiBitBool4True
            selects external clock as clock for the system.  Writing any other value has
            no impact.

            When the current value is kMultiBitBool4True, writing a value of kMultiBitBool4False
            selects internal clock as clock for the system. Writing any other value during this stage
            has no impact.

            While this register can always be programmed, it only takes effect when debug functions are enabled
            in life cycle TEST, DEV or RMA states.
          '''
          resval: "false"
        },
        {
          bits: "7:4",
          name: "HI_SPEED_SEL",
          mubi: true,
          desc: '''
            A value of kMultiBitBool4True selects nominal speed external clock.
            All other values selects low speed clocks.

            Note this field only has an effect when the !!EXTCLK_CTRL.SEL field is set to
            kMultiBitBool4True.

            Nominal speed means the external clock is approximately the same frequency as
            the internal oscillator source.  When this option is used, all clocks operate
            at roughly the nominal frequency.

            Low speed means the external clock is approximately half the frequency of the
            internal oscillator source. When this option is used, the internal dividers are
            stepped down.  As a result, previously undivided clocks now run at half frequency,
            while previously divided clocks run at roughly the nominal frequency.

            See external clock switch support in documentation for more details.
          '''
          resval: false
        }
      ]
      // avoid writing random values to this register as it could trigger transient checks
      // in mubi sync
      tags: ["excl:CsrAllTests:CsrExclWrite"]
    },

    { name: "EXTCLK_STATUS",
      desc: '''
        Status of requested external clock switch
      ''',
      swaccess: "ro",
      hwaccess: "hwo",
      hwext: "true",
      fields: [
        {
          bits: "3:0",
          name: "ACK",
          mubi: true,
          desc: '''
            When !!EXTCLK_CTRL.SEL is set to kMultiBitBool4True, this field reflects
            whether the clock has been switched the external source.

            kMultiBitBool4True indicates the switch is complete.
            kMultiBitBool4False indicates the switch is either not possible or still ongoing.
          '''
          resval: "false"
        },
      ]
    },
    % else:
    // Skip 3 registers for SW compatibility on the register layout if no derived clocks are in use
    { reserved: "3" }
    % endif

    { name: "JITTER_REGWEN",
      desc: "Jitter write enable",
      swaccess: "rw0c",
      hwaccess: "none",
      fields: [
        { bits: "0",
          name: "EN",
          resval: "1"
          desc: '''
            When 1, the value of !!JITTER_ENABLE can be changed.  When 0, writes have no
            effect.
          '''
        },
      ]
    },

    { name: "JITTER_ENABLE",
      desc: '''
        Enable jittery clock
      ''',
      swaccess: "rw",
      hwaccess: "hro",
      regwen: "JITTER_REGWEN"
      fields: [
        {
          mubi: true,
          bits: "3:0",
          name: "VAL",
          desc: '''
            Enable jittery clock.
            A value of kMultiBitBool4False disables the jittery clock,
            while all other values enable jittery clock.
          ''',
          resval: false
          // avoid writing random values to this register as it could trigger transient checks
          // in mubi sync
          tags: ["excl:CsrAllTests:CsrExclWrite"]
        }
      ]
    },

    { name: "CLK_ENABLES",
      desc: '''
        Clock enable for software gateable clocks.
        These clocks are directly controlled by software.
      ''',
      swaccess: "rw",
      hwaccess: "hro",
      fields: [
% for clk in typed_clocks['sw_clks']:
        {
          bits: "${loop.index}",
          name: "${clk.upper()}_EN",
          resval: 1,
          desc: '''
            0 ${clk.upper()} is disabled.
            1 ${clk.upper()} is enabled.
          '''
        }
% endfor
      ]
      // the CLK_ENABLE register cannot be written.
      // During top level randomized tests, it is possible to disable the clocks and then access
      // a register in the disabled block.  This would lead to a top level hang.
      tags: ["excl:CsrAllTests:CsrExclAll"]
    },

    { name: "CLK_HINTS",
      desc: '''
        Clock hint for software gateable transactional clocks during active mode.
        During low power mode, all clocks are gated off regardless of the software hint.

        Transactional clocks are not fully controlled by software.  Instead software provides only a disable hint.

        When software provides a disable hint, the clock manager checks to see if the associated hardware block is idle.
        If the hardware block is idle, then the clock is disabled.
        If the hardware block is not idle, the clock is kept on.

        For the enable case, the software hint is immediately honored and the clock turned on.  Hardware does not provide any
        feedback in this case.
      ''',
      swaccess: "rw",
      hwaccess: "hro",
      fields: [
% for clk in hint_names.keys():
        {
          bits: "${loop.index}",
          name: "${clk.upper()}_HINT",
          resval: 1,
          desc: '''
            0 ${clk.upper()} can be disabled.
            1 ${clk.upper()} is enabled.
          '''
        }
% endfor
      ]
      // the CLK_HINT register cannot be written.
      // During top level randomized tests, it is possible to disable the clocks to transactional blocks
      // and then access a register in the disabled block.  This would lead to a top level hang.
      tags: ["excl:CsrAllTests:CsrExclAll"]
    },

    { name: "CLK_HINTS_STATUS",
      desc: '''
        Since the final state of !!CLK_HINTS is not always determined by software,
        this register provides read feedback for the current clock state.

      ''',
      swaccess: "ro",
      hwaccess: "hwo",
      fields: [
% for clk in hint_names.keys():
        {
          bits: "${loop.index}",
          name: "${clk.upper()}_VAL",
          resval: 1,
          desc: '''
            0 ${clk.upper()} is disabled.
            1 ${clk.upper()} is enabled.
          '''
        }
% endfor
      ]
      // the CLK_HINT_STATUS register is read-only and cannot be checked.
      // This register's value depends on the IDLE inputs, so cannot be predicted.
      tags: ["excl:CsrNonInitTests:CsrExclCheck:CsrExclCheck"]
    },

    { name: "MEASURE_CTRL_REGWEN",
      desc: "Measurement control write enable",
      swaccess: "rw0c",
      hwaccess: "hrw",
      fields: [
        { bits: "0",
          name: "EN",
          resval: "1"
          desc: '''
            When 1, the value of the measurement control can be set.  When 0, writes have no
            effect.
          '''
        },
      ]
    },
% for src in rg_srcs:
    { name: "${src.upper()}_MEAS_CTRL_EN",
      desc: '''
        Enable for measurement control
      ''',
      regwen: "MEASURE_CTRL_REGWEN",
      swaccess: "rw",
      hwaccess: "hrw",
      async: "clk_${src}_i",
      fields: [
        {
          bits: "3:0",
          name: "EN",
          desc: "Enable measurement for ${src}",
          mubi: true,
          resval: false,
        },
      ]
      // Measurements can cause recoverable errors depending on the
      // thresholds which randomized CSR tests will not predict correctly.
      // To provide better CSR coverage we allow writing the threshold
      // fields, but not enabling the counters.
      tags: ["excl:CsrAllTests:CsrExclWrite"]
    },
<%
  width, _, ratio = config_clk_meas(src, all_srcs)
  max_msb = width - 1
  min_msb = (max_msb + 1) + width - 1
%>
    { name: "${src.upper()}_MEAS_CTRL_SHADOWED",
      desc: '''
        Configuration controls for ${src} measurement.

        The threshold fields are made wider than required (by 1 bit) to ensure
        there is room to adjust for measurement inaccuracies.
      ''',
      regwen: "MEASURE_CTRL_REGWEN",
      swaccess: "rw",
      hwaccess: "hro",
      async: "clk_${src}_i",
      shadowed: "true",
      update_err_alert: "recov_fault",
      storage_err_alert: "fatal_fault",
      fields: [
        {
          bits: "${max_msb}:0",
          name: "HI",
          desc: "Max threshold for ${src} measurement",
          resval: "${ratio + 10}"
        },

        {
          bits: "${min_msb}:${max_msb+1}",
          name: "LO",
          desc: "Min threshold for ${src} measurement",
          resval: "${max(ratio - 10, 0)}"
        },
      ]
    },
% endfor

    { name: "RECOV_ERR_CODE",
      desc: "Recoverable Error code",
      swaccess: "rw1c",
      hwaccess: "hwo",
      fields: [
        { bits: "0",
          name: "SHADOW_UPDATE_ERR",
          resval: 0
          desc: '''
            One of the shadow registers encountered an update error.
          '''
        },
% for src in rg_srcs:
        {
          bits: "${loop.index+1}",
          name: "${src.upper()}_MEASURE_ERR",
          resval: 0,
          desc: '''
            ${src} has encountered a measurement error.
          '''
        },
% endfor
% for src in rg_srcs:
        {
          bits: "${loop.index + len(rg_srcs)+1}",
          name: "${src.upper()}_TIMEOUT_ERR",
          resval: 0,
          desc: '''
            ${src} has timed out.
          '''
        }
% endfor
      ]
    },

    { name: "FATAL_ERR_CODE",
      desc: "Error code",
      swaccess: "ro",
      hwaccess: "hrw",
      fields: [
        { bits: "0",
          name: "REG_INTG",
          resval: 0
          desc: '''
            Register file has experienced a fatal integrity error.
          '''
        },
        { bits: "1",
          name: "IDLE_CNT",
          resval: 0
          desc: '''
            One of the idle counts encountered a duplicate error.
          '''
        },
        { bits: "2",
          name: "SHADOW_STORAGE_ERR",
          resval: 0
          desc: '''
            One of the shadow registers encountered a storage error.
          '''
        },
% if main_clk_div:
        { bits: "3",
          name: "MAIN_CLK_DIV_CYCLE_ERR",
          resval: 0
          desc: '''
            The two copies of the main clock divider did not generate the same number of cycles.
          '''
        },
        { bits: "4",
          name: "MAIN_CLK_DIV_VALUE_ERR",
          resval: 0
          desc: '''
            The value of !!MAIN_CLK_DIV was neither kMultiBitBool4True nor kMultiBitBool4False.
          '''
        },
% endif
      ]
    },
% if main_clk_div:

    // These registers are at the end so that the offsets of all other registers do not change.
    { name: "MAIN_CLK_DIV_REGWEN",
      desc: "Main clock divider write enable",
      swaccess: "rw0c",
      hwaccess: "none",
      fields: [
        { bits: "0",
          name: "EN",
          resval: "1"
          desc: '''
            When 1, the value of !!MAIN_CLK_DIV can be changed.  When 0, writes have no
            effect.
          '''
        },
      ]
    },

    { name: "MAIN_CLK_DIV",
      desc: '''
        Divider value of the main clock.

        A change takes effect after a few cycles of the undivided main clock.
        Software must not change this register while the measurement of the main clock is enabled in
        !!MAIN_MEAS_CTRL_EN.
        It must not clear !!MEASURE_CTRL_REGWEN before it divides the clock, because the measurement
        needs new thresholds afterwards.
        Changing the value back to kMultiBitBool4False is not supported.
        Only a reset returns the main clock to its full frequency.
        See the theory of operation for the full sequence.
      ''',
      regwen: "MAIN_CLK_DIV_REGWEN",
      swaccess: "rw",
      hwaccess: "hro",
      fields: [
        { bits: "3:0",
          name: "VAL",
          mubi: true,
          resval: "false"
          desc: '''
            kMultiBitBool4False - The main clock is not divided.

            kMultiBitBool4True - The main clock is divided by 2. It then has a duty cycle of 25%.

            Any other value does not change the clock and causes a fatal error.
          '''
        },
      ]
      // Most random values cause a fatal error.
      tags: ["excl:CsrAllTests:CsrExclWrite"]
    },
% endif
  ]
}
