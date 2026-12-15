// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

<%
  crash_dump_srcs = ['alert', 'cpu']
  # long term change this to a method where the generating function
  # can query the pwrmgr for how many internal resets it has
  peri_reqs = reqs.get("peripheral", [])
  int_reqs = reqs.get("int", [])
  debug_reqs = reqs.get("debug", [])
  total_hw_resets = len(peri_reqs) + len(int_reqs) + len(debug_reqs)
  # por / low power exit / sw reset / hw resets
  total_resets = total_hw_resets + 3
  from ipgen.manager_split import rstmgr_clocks
  split_clks = rstmgr_clocks(clk_freqs, leaf_rsts, rst_ni, aon_clock)
  # Each clock enters one partition, as a port. A partition gets a clock that it uses but does not
  # receive from the other one (internal).
  primary_clk_names = split_clks.ports['primary']
  secondary_fwd_clk_names = split_clks.forwarded['secondary']
%>

# RSTMGR register template
#
{
  name:               "rstmgr",
  human_name:         "Reset Manager",
  one_line_desc:      "Controls the on-chip reset signals, records reset cause and CPU crash dump for software",
  one_paragraph_desc: '''
  Reset Manager controls the on-chip reset.
  It receives one root power-on reset signal for each power domain from AST and feeds one reset signal for each on-chip reset domain to the OpenTitan hardware blocks.
  Resets can be requested by Power Manager, which internally arbitrates peripheral resets, e.g., from AON Timer and Alert Handler, RISC-V Debug Module, and to a limited extent by software.
  Through registers kept in the always-on power domain, software can get information on the reset cause.
  Software can also get the alert and CPU status prior to a triggered reset (crash dump), which a deep sleep clears.
  To deter fault injection (FI) attacks, several countermeasures are implemented, including consistency checks of leaf resets and support for shadow resets.
  '''
  // Unique comportable IP identifier defined under KNOWN_CIP_IDS in the regtool.
  cip_id:             "22",
  design_spec:        "../doc",
  dv_doc:             "../doc/dv",
  hw_checklist:       "../doc/checklist",
  sw_checklist:       "/sw/device/lib/dif/dif_rstmgr",
  revisions: [
    {
      version:            "1.0.0",
      life_stage:         "L1",
      design_stage:       "D3",
      verification_stage: "V2S",
      dif_stage:          "S2",
      commit_id:          "c0a5a9afa7f285b169575541da9a6ebc7b4534dd",
    }
    {
      version:            "2.0.0",
      life_stage:         "L1",
      design_stage:       "D1",
      verification_stage: "V1",
      dif_stage:          "S1",
    }
  ]
  // The secondary partition hosts the reset roots, and the leaf resets of the always-on power
  // domain. The primary partition hosts all the other leaf resets. Every clock except the always-on
  // clock enters the primary partition, which forwards the clocks that the secondary partition
  // uses. Each partition receives the always-on clock of its own power domain from the clkmgr.
  is_split_ip: "true",
  clocking: {
    primary: [
      {clock: "clk_i", reset: "rst_ni", primary: true},
% for clk in primary_clk_names:
      {clock: "clk_${clk}_i"},
% endfor
      // These are the POR clock and the POR reset. The crash dump storage uses them, and this
      // partition forwards the clock to the secondary partition, whose crash dump controls use it,
      // so that the capture and its enable use the same clock.
      {clock: "clk_por_i", reset: "rst_por_ni"},
    ],
    secondary: [
      // The secondary partition has no bus interface and no alerts, and its logic uses its own
      // leaves rather than resets from the top. reggen and topgen require a primary clock that the
      // top connects, with a reset, so rst_aon_ni completes that pair with the always-on POR, and
      // is not used. This is temporary, until a partition can declare no primary pair.
      {clock: "clk_aon_i", reset: "rst_aon_ni", primary: true},
      {clock: "clk_i", internal: true},
% for clk in secondary_fwd_clk_names:
      {clock: "clk_${clk}_i", internal: true},
% endfor
      {clock: "clk_por_i", internal: true},
    ],
  },
  bus_interfaces: [
    { protocol: "tlul", direction: "device" }
  ],
  alert_list: [
    { name: "fatal_fault",
      desc: '''
        This fatal alert is triggered when a fatal structural fault is detected.
        Structural faults include errors such as sparse fsm errors and tlul integrity errors.
      '''
    }
    { name: "fatal_cnsty_fault",
      desc: '''
        This fatal alert is triggered when a reset consistency fault is detected.
        It is separated from the category above for clearer error collection and debug.
      '''
    }
  ],
  countermeasures: [
    { name: "BUS.INTEGRITY",
      desc: "End-to-end bus integrity scheme."
    }
    { name: "SCAN.INTERSIG.MUBI",
      desc: "scan control signals are multibit"
    }
    { name: "LEAF.RST.BKGN_CHK",
      desc: "Background consistency checks for each leaf reset."
    }
    { name: "LEAF.RST.SHADOW",
      desc: "Leaf resets to blocks containing shadow registers are shadowed"
    }
    { name: "LEAF.FSM.SPARSE",
      desc: "Sparsely encoded fsm for each leaf rst check. The Hamming delta is only 3 as there are a significant number of leaf resets"
    }
    { name: "SW_RST.CONFIG.REGWEN",
      desc: "Software reset controls are protected by regwen"
    }
    { name: "DUMP_CTRL.CONFIG.REGWEN",
      desc: "Crash dump controls are protected by regwen"
    }
  ]
  regwidth: "32",
  // The scan signals enter one partition only (scan_partition), the one in the power domain where
  // the top generates them, and reach the other partition through intraip_s2p or intraip_p2s. In
  // the current tops that is the secondary partition, in the always-on power domain. A top that
  // generates them in the power domain that powers down would need the primary partition.
  scan: "true",
  scan_reset: "true",
  scan_partition: "secondary",
  param_list: [
    { name: "RdWidth",
      desc: "Read width for crash info",
      type: "int",
      default: "32",
      local: "true"
    },

    { name: "IdxWidth",
      desc: "Index width for crash info",
      type: "int",
      default: "4",
      local: "true"
    },

    { name: "NumHwResets",
      desc: "Number of hardware reset requests, inclusive of debug resets and pwrmgr's internal resets ",
      type: "int",
      default: "${total_hw_resets}",
      local: "true"
    },

    { name: "NumSwResets",
      desc: "Number of software resets",
      type: "int",
      default: "${len(sw_rsts)}",
      local: "true"
    },

    { name: "NumTotalResets",
      desc: "Number of total reset requests, inclusive of hw/sw, por and low power exit",
      type: "int",
      default: "${total_resets}",
      local: "true"
    },

    { name:    "SecCheck",
      type:    "bit",
      default: "1'b1",
      desc:    '''
        When 1, enable rstmgr reset consistency checks.
        When 0, there are no consistency checks.
      '''
      local:   "false",
      expose:  "true"
      // The secondary partition instantiates leaves too.
      partition: "both",
    },

    { name:    "SecMaxSyncDelay",
      type:    "int",
      default: "2",
      desc:    '''
        The maximum synchronization delay for parent / child reset checks.
      '''
      local:   "false",
      expose:  "true"
      // The secondary partition instantiates leaves too.
      partition: "both",
    },
  ],
  features: [
    { name: "RSTMGR.SW_RST.CHIP_RESET",
      desc: "Cause a reset of all but some AON and system debug blocks via CSR."
    }
% for device in sw_rsts.keys():
    { name: "RSTMGR.SW_RST.${device.upper()}_REQUEST",
      desc: "Trigger reset of ${device.upper()} peripheral via CSR."
    }
    { name: "RSTMGR.SW_RST.${device.upper()}_ENABLE",
      desc: "Enable reset of ${device.upper()} peripheral via CSR."
    }
% endfor
    { name: "RSTMGR.RESET_INFO.CAPTURE",
      desc: "Capture information about the causes of a reset."
    }
    { name: "RSTMGR.RESET_INFO.CLEAR",
      desc: "Clear information about the causes of a reset."
    }
    { name: "RSTMGR.ALERT_INFO.CAPTURE",
      desc: "Capture alert crash dump information upon reset."
    }
    { name: "RSTMGR.ALERT_INFO.ENABLE",
      desc: "Enable capture of alert crash dump information."
    }
    { name: "RSTMGR.CPU_INFO.CAPTURE",
      desc: "Capture cpu crash dump information upon reset."
    }
    { name: "RSTMGR.CPU_INFO.ENABLE",
      desc: "Enable capture of cpu crash dump information."
    }
    { name: "RSTMGR.ALERT_HANDLER.RESET_STATUS",
      desc: "Inform alert handler about reset enable status for each reset."
    }
  ]
  // Define rstmgr struct package
  inter_signal_list: [
    { struct:  "logic",
      type:    "uni",
      name:    "por_n",
      act:     "rcv",
      partition: "secondary",
      width:   "${len(power_domains)}"
      desc:    '''
        Secondary partition: from the AST, the POR of each power domain, indexed by DomainAonSel
        and DomainMainSel.
      '''
    },

    { struct:  "pwr_rst",    // pwr_rst_req_t, pwr_rst_rsp_t
      type:    "req_rsp",
      name:    "pwr",        // resets_o (req), resets_i (rsp)
      act:     "rsp",
      package: "pwrmgr_pkg",
      partition: "secondary",
      desc:    '''
        Secondary partition: from the power manager, the requests of the life cycle and system
        resets of each power domain, their cause and the hardware reset requests, and to it, the
        state of the life cycle and system roots of each power domain.
      '''
    },

    { struct:  "rstmgr_out_primary",
      type:    "uni",
      name:    "resets",
      act:     "req",
      partition: "primary",
      package: "rstmgr_pkg", // Origin package (only needs for the req)
      desc:    '''
        Primary partition: the Main variants of the resets that it outputs.
      '''
    },

    { struct:  "rstmgr_out_secondary",
      type:    "uni",
      name:    "resets_secondary",
      act:     "req",
      partition: "secondary",
      package: "rstmgr_pkg", // Origin package (only needs for the req)
      desc:    '''
        Secondary partition: the Aon variants of the resets, and the Main variants that it outputs
        for modules in Aon.
      '''
    },

    { struct:  "rstmgr_rst_en_primary",
      type:    "uni",
      name:    "rst_en",
      act:     "req",
      partition: "primary",
      package: "rstmgr_pkg", // Origin package (only needs for the req)
      desc:    '''
        Primary partition: the reset asserted indications of the resets of both partitions.
      '''
    },

    { struct:  "alert_crashdump",
      type:    "uni",
      name:    "alert_dump",
      act:     "rcv",
      package: "alert_handler_pkg",
      desc:    '''
        Primary partition: from the alert handler, its crash dump information, which the primary
        partition stores.
      '''
    },

    { struct:  "cpu_crash_dump",
      type:    "uni",
      name:    "cpu_dump",
      act:     "rcv",
      package: "rv_core_ibex_pkg",
      desc:    '''
        Primary partition: from the main processing element, its crash dump information, which the
        primary partition stores.
      '''
    },

    { struct:  "mubi4",
      type:    "uni",
      name:    "sw_rst_req",
      act:     "req",
      package: "prim_mubi_pkg",
      partition: "secondary",
      desc:    '''
        Secondary partition: to the power manager, the software reset request of RESET_REQ.
      '''
    },

    // Intra-IP signalling between the partitions. Each direction has a req end in the partition
    // that drives it and a rcv end in the partition that receives it. topgen connects the two ends.
    { struct:    "intraip_s2p",
      type:      "uni",
      name:      "intraip_s2p",
      act:       "req",
      package:   "rstmgr_pkg",
      partition: "secondary",
      desc:      '''
        Secondary partition: to the primary partition, the roots, the registers kept in Aon, the
        dump captures, the record of ERR_CODE, the reset asserted indications of the secondary
        partition, and the scan signals.
      ''',
    },
    { struct:    "intraip_s2p",
      type:      "uni",
      name:      "intraip_s2p",
      act:       "rcv",
      package:   "rstmgr_pkg",
      partition: "primary",
      desc:      '''
        Primary partition: receives `intraip_s2p` from the secondary partition. See the `req` end of
        `intraip_s2p` for its content.
      ''',
    },
    { struct:    "intraip_p2s",
      type:      "uni",
      name:      "intraip_p2s",
      act:       "req",
      package:   "rstmgr_pkg",
      partition: "primary",
      desc:      '''
        Primary partition: to the secondary partition, the clocks, the software writes to the
        registers kept in Aon, the errors of the primary partition, and the resets that cross to
        Aon.
      ''',
    },
    { struct:    "intraip_p2s",
      type:      "uni",
      name:      "intraip_p2s",
      act:       "rcv",
      package:   "rstmgr_pkg",
      partition: "secondary",
      desc:      '''
        Secondary partition: receives `intraip_p2s` from the primary partition. See the `req` end of
        `intraip_p2s` for its content.
      ''',
    },

    // Exported resets
% for intf in export_rsts:
    { struct:  "rstmgr_${intf}_out",
      type:    "uni",
      name:    "resets_${intf}",
      act:     "req",
      package: "rstmgr_pkg", // Origin package (only needs for the req)
    }
% endfor
  ],

  registers: [

    { name: "RESET_REQ",
      desc: '''
        Software requested system reset.
      ''',
      swaccess: "rw",
      hwaccess: "hrw",
      // The secondary partition keeps the request in the always-on power domain, on the bus clock
      // and the lc reset of that domain, beside the power manager that it requests. The register is
      // external, so the register file keeps no state for it.
      hwext: "true",
      hwqe: "true",
      fields: [
        { bits: "3:0",
          mubi: true
          name: "VAL",
          desc: '''
            When set to kMultiBitBool4True, a reset to power manager is requested.
            Upon completion of reset, this bit is automatically cleared by hardware.
          '''
          resval: false
        },
      ],
      tags: [// This register will cause a system reset, directed test only
        "excl:CsrAllTests:CsrExclWrite"]
    },

    { name: "RESET_INFO",
      desc: '''
            Device reset reason.
            ''',
      swaccess: "rw1c",
      hwaccess: "hrw",
      // The secondary partition keeps the reset reasons in the always-on power domain, on the POR
      // clock and the POR reset. The register is external, so the register file keeps no state for
      // it. The writes come from the register file on the bus clock without synchronization. Thus
      // the bus clock and the POR clock must be the same clock.
      hwext: "true",
      hwqe: "true",
      fields: [
        { bits: "0",
          name: "POR",
          desc: '''
            Indicates when a device has reset due to power up.
            '''
          resval: "1"
        },

        { bits: "1",
          name: "LOW_POWER_EXIT",
          desc: '''
            Indicates when a device has reset due low power exit.
            '''
          resval: "0"
        },

        { bits: "2",
          hwaccess: "hrw",
          name: "SW_RESET",
          desc: '''
            Indicates when a device has reset due to !!RESET_REQ.
            '''
          resval: "0"
        },

        // reset requests include escalation reset, main power glitch,
        // ndm reset request + other peripheral requests
        { bits: "${3 + total_hw_resets - 1}:3",
          hwaccess: "hrw",
          name: "HW_REQ",
          desc: '''
            Indicates when a device has reset due to a hardware requested reset.
            The bit mapping is as follows:
            % for req in (peri_reqs + int_reqs + debug_reqs):
            b${3 + loop.index}: ${f"{req['module']}: {req['desc']}"}
            % endfor
            '''
          resval: "0"
        },
      ]
    },

    % for dump_src in crash_dump_srcs:
    { name: "${dump_src.upper()}_REGWEN",
      desc: "${dump_src.capitalize()} write enable",
      swaccess: "rw0c",
      hwaccess: "hrw",
      // The secondary partition keeps the lock in the always-on power domain, on the bus clock and
      // the lc reset of that domain, so that a deep sleep keeps it. The register is external, so
      // the register file keeps no state for it.
      hwext: "true",
      hwqe: "true",
      fields: [
        { bits: "0",
          name: "EN",
          resval: "1"
          desc: '''
            When 1, !!${dump_src.upper()}_INFO_CTRL can be modified.
          '''
        },
      ]
    }

    { name: "${dump_src.upper()}_INFO_CTRL",
      desc: '''
            ${dump_src.capitalize()} info dump controls.
            ''',
      swaccess: "rw",
      hwaccess: "hrw",
      // The secondary partition keeps the register (EN and INDEX) in the always-on power domain, on
      // the POR clock and the POR reset, so that a deep sleep keeps the dump armed. The register is
      // external, so the register file keeps no state for it.
      hwext: "true",
      hwqe: "true",
      regwen: "${dump_src.upper()}_REGWEN",
      fields: [
        { bits: "0",
          name: "EN",
          hwaccess: "hrw",
          desc: '''
            Enable ${dump_src} dump to capture new information.
            This field is automatically set to 0 upon system reset (even if rstmgr is not reset).
            '''
          resval: "0"
        },

        { bits: "4+IdxWidth-1:4",
          name: "INDEX",
          desc: '''
            Controls which 32-bit value to read.
            '''
          resval: "0"
        },
      ]
    },

    { name: "${dump_src.upper()}_INFO_ATTR",
      desc: '''
            ${dump_src.capitalize()} info dump attributes.
            ''',
      swaccess: "ro",
      hwaccess: "hwo",
      hwext: "true",
      fields: [
        { bits: "IdxWidth-1:0",
          name: "CNT_AVAIL",
          swaccess: "ro",
          hwaccess: "hwo",
          desc: '''
            The number of 32-bit values contained in the ${dump_src} info dump.
            '''
          resval: "0",
          tags: [// This field is tied to a design constant, thus the
                 // default value is never 0.  Since there is not a way
                 // to express this behavior at the moment, exclude from automated checks.
                 "excl:CsrAllTests:CsrExclCheck"]
        },
      ]
    },

    { name: "${dump_src.upper()}_INFO",
      desc: '''
              ${dump_src.capitalize()} dump information prior to last reset.
              Which value read is controlled by the !!${dump_src.upper()}_INFO_CTRL register.
            ''',
      swaccess: "ro",
      hwaccess: "hwo",
      hwext: "true",
      fields: [
        { bits: "31:0",
          name: "VALUE",
          desc: '''
            The current 32-bit value of crash dump.
            '''
          resval: "0",
        },
      ]
    },
    % endfor


    ########################
    # Templated registers for software control
    ########################

    { multireg: {
        cname: "RSTMGR_SW_RST",
        name:  "SW_RST_REGWEN",
        desc:  '''
          Register write enable for software controllable resets.
          When a particular bit value is 0, the corresponding value in !!SW_RST_CTRL_N can no longer be changed.
          When a particular bit value is 1, the corresponding value in !!SW_RST_CTRL_N can be changed.
        ''',
        count: "NumSwResets",
        swaccess: "rw0c",
        hwaccess: "none",
        compact: false,
        fields: [
          {
            bits: "0",
            name: "EN",
            desc: "Register write enable for software controllable resets",
            resval: "1",
          },
        ],
      }
    }

    { multireg: {
        cname: "RSTMGR_SW_RST",
        name:  "SW_RST_CTRL_N",
        desc:  '''
          Software controllable resets.
          When a particular bit value is 0, the corresponding module is held in reset.
          When a particular bit value is 1, the corresponding module is not held in reset.
        ''',
        count: "NumSwResets",
        swaccess: "rw",
        hwaccess: "hro",
        regwen: "SW_RST_REGWEN",
        regwen_multi: true,
        fields: [
          {
            bits: "0",
            name: "VAL",
            desc: "Software reset value",
            resval: "1",
          },
        ],
        tags: [// Don't reset other IPs as it will affect CSR access on these IPs.
               // In addition, rapid flips of these bits can occasionally cause the reset
               // consistency checkers to trigger alerts, which also update err_code bits.
               "excl:CsrAllTests:CsrExclWrite"]
      }
    }

    { name: "ERR_CODE",
      desc: '''
        A bit vector of all the errors that have occurred in reset manager
      ''',
      swaccess: "ro",
      hwaccess: "hwo",
      hwext: "true",
      fields: [
        { bits: "0",
          name: "REG_INTG_ERR",
          desc: '''
            The register file has experienced an integrity error.
          '''
          resval: "0"
        },

        { bits: "1",
          name: "RESET_CONSISTENCY_ERR",
          desc: '''
            A inconsistent parent / child reset was observed.
          '''
          resval: "0"
        },

        { bits: "2",
          name: "FSM_ERR",
          desc: '''
            Sparsely encoded fsm error.
          '''
          resval: "0"
        },

      ]
    },
  ]
}
