// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// Security countermeasures testplan extracted from the IP Hjson using reggen.
//
// This testplan is auto-generated only the first time it is created. This is
// because this testplan needs to be hand-editable. It is possible that these
// testpoints can go out of date if the spec is updated with new
// countermeasures. When `reggen` is invoked when this testplan already exists,
// It checks if the list of testpoints is up-to-date and enforces the user to
// make further manual updates.
//
// These countermeasures and their descriptions can be found here:
// .../${module_instance_name}/data/${module_instance_name}.hjson
//
// It is possible that the testing of some of these countermeasures may already
// be covered as a testpoint in a different testplan. This duplication is ok -
// the test would have likely already been developed. We simply map those tests
// to the testpoints below using the `tests` key.
//
// Please ensure that this testplan is imported in:
// .../${module_instance_name}/data/${module_instance_name}_testplan.hjson
{
  testpoints: [
    {
      name: sec_cm_bus_integrity
      desc: "Verify the countermeasure(s) BUS.INTEGRITY."
      stage: V2S
      tests: []
    }
    {
      name: sec_cm_scramble_key_sideload
      desc: "Verify the countermeasure(s) SCRAMBLE.KEY.SIDELOAD."
      stage: V2S
      tests: []
    }
    {
      name: sec_cm_core_data_reg_sw_sca
      desc: "Verify the countermeasure(s) CORE.DATA_REG_SW.SCA."
      stage: V2S
      tests: []
    }
    {
      name: sec_cm_pc_ctrl_flow_consistency
      desc: "Verify the countermeasure(s) PC.CTRL_FLOW.CONSISTENCY."
      stage: V2S
      tests: []
    }
    {
      name: sec_cm_ctrl_flow_unpredictable
      desc: "Verify the countermeasure(s) CTRL_FLOW.UNPREDICTABLE."
      stage: V2S
      tests: []
    }
    {
      name: sec_cm_data_reg_sw_integrity
      desc: "Verify the countermeasure(s) DATA_REG_SW.INTEGRITY."
      stage: V2S
      tests: []
    }
    {
      name: sec_cm_data_reg_sw_glitch_detect
      desc: "Verify the countermeasure(s) DATA_REG_SW.GLITCH_DETECT."
      stage: V2S
      tests: []
    }
    {
      name: sec_cm_logic_shadow
      desc: "Verify the countermeasure(s) LOGIC.SHADOW."
      stage: V2S
      tests: []
    }
    {
      name: sec_cm_fetch_ctrl_lc_gated
      desc: "Verify the countermeasure(s) FETCH.CTRL.LC_GATED."
      stage: V2S
      tests: []
    }
    {
      name: sec_cm_exception_ctrl_flow_local_esc
      desc: "Verify the countermeasure(s) EXCEPTION.CTRL_FLOW.LOCAL_ESC."
      stage: V2S
      tests: []
    }
    {
      name: sec_cm_exception_ctrl_flow_global_esc
      desc: "Verify the countermeasure(s) EXCEPTION.CTRL_FLOW.GLOBAL_ESC."
      stage: V2S
      tests: []
    }
    {
      name: sec_cm_icache_mem_scramble
      desc: "Verify the countermeasure(s) ICACHE.MEM.SCRAMBLE."
      stage: V2S
      tests: []
    }
    {
      name: sec_cm_icache_mem_integrity
      desc: "Verify the countermeasure(s) ICACHE.MEM.INTEGRITY."
      stage: V2S
      tests: []
    }
    {
      name: sec_cm_icache_mem_addr_infection
      desc: "Verify the countermeasure(s) ICACHE.MEM.ADDR_INFECTION."
      stage: V2S
      tests: []
    }
    {
      name: sec_cm_cored_tlul_bus_lc_gated
      desc: "Verify the countermeasure(s) CORED_TLUL.BUS.LC_GATED."
      stage: V2S
      tests: []
    }
    {
      name: sec_cm_tlul_adapter_logic_shadow
      desc: "Verify the countermeasure(s) TLUL_ADAPTER.LOGIC.SHADOW."
      stage: V2S
      tests: []
    }
    {
      name: sec_cm_mcounteren_writable_ctrl_mubi
      desc: "Verify the countermeasure(s) MCOUNTEREN_WRITABLE.CTRL.MUBI."
      stage: V2S
      tests: []
    }
% if cheriot_available:
    {
      name: sec_cm_cheriot_switch_fsm_sparse
      desc: "Verify the countermeasure(s) CHERIOT_SWITCH.FSM.SPARSE."
      stage: V2S
      tests: []
    }
    {
      name: sec_cm_cheriot_switch_config_redun
      desc: '''
            Verify the countermeasure(s) CHERIOT_SWITCH.CONFIG.REDUN.

            The mode switch (`rv_core_ibex_cheriot_switch`) samples the mode selection, CHERIOT_ENA
            and CHERIOT_ENA_BAR on its `ena_i` and `ena_ni` inputs, in the cycle CHERIOT_LOCK is
            written (`lock_access_i`) and checks it again in each of the four staging cycles that
            follow. From the lock on, CHERIOT_ENA_REGWEN blocks software writes to both registers,
            so only a fault can change the selection in these cycles.

            Select either mode with a valid pair and write CHERIOT_LOCK. In the lock cycle or in a
            randomly chosen staging cycle, force `ena_i`, `ena_ni` or both for one cycle to other
            values, valid or invalid, including the pair that selects the other mode. Check that
            the switch enters its error state and drives all its enables invalid, that the
            `fatal_hw_err` alert is raised, that Ibex sets ERR_STATUS.FATAL_CORE_ERR and stops
            fetching, and that the CHERIoT memory subsystem raises its `fatal_fault` alert.

            Force the same values once the switch has reached its final state, and check that the
            enables stay unchanged and no alert is raised.

            Both registers reset to an invalid value. Write CHERIOT_LOCK with one or both of them
            left at reset, the other one holding either valid value, and check the same error
            response.
            '''
      stage: V2S
      tests: []
    }
    {
      name: sec_cm_cheriot_enable_ctrl_redun
      desc: '''
            Verify the countermeasure(s) CHERIOT_ENABLE.CTRL.REDUN.

            The main core and the lockstep shadow core receive separate CHERIoT enables
            (`cheriot_enable_i` and `cheriot_enable_shadow_i` of `ibex_top`), which Ibex compares
            while the switch keeps the compare enable (`cheriot_enable_cmp_i`) on: at all times
            except in the staging steps of a switch to CHERIoT mode.

            Before the lock, or once the switch has reached its final state in either mode, force
            the enable of one core, anywhere between the switch's enable flop and the receivers in
            Ibex, for one cycle to the other valid value or to an invalid value. Check that Ibex
            sets ERR_STATUS.FATAL_CORE_ERR, raises the `fatal_hw_err` alert and stops fetching. Also
            check that a regular switch to either mode, in which the shadow core's enable trails the
            main core's by one cycle, raises no alert.
            '''
      stage: V2S
      tests: []
    }
    {
      name: sec_cm_cheriot_enable_ctrl_mubi
      desc: '''
            Verify the countermeasure(s) CHERIOT_ENABLE.CTRL.MUBI.

            Lock an invalid CHERIOT_ENA and CHERIOT_ENA_BAR pair, so that the mode switch drives
            invalid enables. Check that Ibex sets ERR_STATUS.FATAL_CORE_ERR and stops fetching.
            The `fatal_hw_err` alert alone does not show this, as the switch raises it by itself.
            '''
      stage: V2S
      // Covered by the chip-level testpoint chip_sw_cheriot_switch_error.
      tests: []
    }
    {
      name: sec_cm_cored_tag_intersig_mubi
      desc: '''
            Verify the countermeasure(s) CORED_TAG.INTERSIG.MUBI.

            Corrupt the tag of an untagged data request or response to an invalid encoding, in
            turn at the input and the output of the data FIFO. Check that each corruption sets
            ERR_STATUS.FATAL_INTG_ERR and raises the `fatal_hw_err` alert, and that a corrupted
            response tag reads as untagged.
            '''
      stage: V2S
      // To be covered by the chip-level testpoint chip_sw_cheriot_cored_tag_mubi.
      tests: []
    }
% endif
  ]
}
