// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
<%
from ipgen.clkmgr_gen import get_rg_srcs
meas_clks = [f'clk_{src}' for src in get_rg_srcs(typed_clocks)]
meas_clk_list = ' and '.join([', '.join(meas_clks[:-1]), meas_clks[-1]]) if len(meas_clks) > 1 else meas_clks[0]
%>\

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
// .../clkmgr/data/clkmgr.hjson
//
// It is possible that the testing of some of these countermeasures may already
// be covered as a testpoint in a different testplan. This duplication is ok -
// the test would have likely already been developed. We simply map those tests
// to the testpoints below using the `tests` key.
//
// Please ensure that this testplan is imported in:
// .../clkmgr/data/clkmgr_testplan.hjson
{
  testpoints: [
    {
      name: sec_cm_bus_integrity
      desc: '''Verify the countermeasure(s) BUS.INTEGRITY.
            This entry is covered by tl_access_test.
            '''
      stage: V2S
      tests: ["clkmgr_tl_intg_err"]
    }
    {
      name: sec_cm_meas_clk_bkgn_chk
      desc: '''Verify the countermeasure(s) MEAS.CLK.BKGN_CHK.
            - Test measurement feature of clkmgr_meas_chk modules.
              For all measured clocks (${meas_clk_list}),
              do measurement with normal configuration.
              Then change either min or max threshold value to see
              whether the module can detect measurement error for each test
              clock.
            - Measurement error should trigger a recoverable alert
            '''
      stage: V2S
      tests: ["clkmgr_frequency"]
    }
    {
      name: sec_cm_timeout_clk_bkgn_chk
      desc: '''Verify the countermeasure(s) TIMEOUT.CLK.BKGN_CHK.
            - Test timeout feature of clkmgr_meas_chk modules.
              While frequency measurement, one of the measured clocks
              (${meas_clk_list}) is chosen
              and stopped. This leads to a timeout event.
            - Timeout should cause a recoverable alert
            '''
      stage: V2S
      tests: ["clkmgr_frequency_timeout"]
    }
    {
      name: sec_cm_meas_config_shadow
      desc: '''
            Verify the countermeasure(s) MEAS.CONFIG.SHADOW.

            This is covered by shadow_reg_errors_tests
            (https://github.com/lowRISC/opentitan/blob/master/
            hw/dv/tools/dvsim/testplans/shadow_reg_errors_testplan.hjson)
            '''
      stage: V2S
      tests: ["clkmgr_shadow_reg_errors"]
    }
    {
      name: sec_cm_idle_intersig_mubi
      desc: '''Verify the countermeasure(s) IDLE.INTERSIG.MUBI.
            It uses true_strict and false_loose.
            **Stimulus**:
            Use same sequence as trans_enables test.
            Randomize dut.idle_i ports with illegal values.
            **Check**:
            - hins_status check:
              When clk_hints update from '1' to '0',
              clk_hints_status has to wait idle becomes 'true'. So check
              clk_hints_status with random idle value, then check again
              after set all idle values to 'true'.

            - clock output check:
              When clk_hints_status go to '0', check clocks_o
              to see if clock is really off
            '''
      stage: V2S
      tests: ["clkmgr_idle_intersig_mubi"]
    }
  % if ext_clk_bypass:
    {
      name: sec_cm_lc_ctrl_intersig_mubi
      desc: '''Verify the countermeasure(s) LC_CTRL.INTERSIG.MUBI.
            It compares to lc_ctrl_pkg::On only.
            Use clkmgr_extclk test as in testplan.extclk but randomize
            dut.lc_hw_debug_en_i s.t. all 16 values can be generated with equal priority.

            **Checks**:
            When dut sees invalid values of lc_hw_debug_en_i,
            all_clk_byp_req should not be asserted. Covered by assertion checker.
            '''
      stage: V2S
      tests: ["clkmgr_lc_ctrl_intersig_mubi"]
    }
    {
      name: sec_cm_lc_ctrl_clk_handshake_intersig_mubi
      desc: '''Verify the countermeasure(s) LC_CTRL_CLK_HANDSHAKE.INTERSIG.MUBI.
            It compared to lc_ctrl_pkg::On only.
            Use clkmgr_extclk test but randomize lc_clk_byp_req s.t.
            all 16 values can be generated with equal priority.
            lc_clk_byp_req drives dut.lc_clk_byp_req_i in the test.
            **Checks**:
            When dut sees invalid values of lc_clk_byp_req_i,
            io_clk_byp_req_o should not be asserted. Covered by assertion checker.
            '''
      stage: V2S
      tests: ["clkmgr_lc_clk_byp_req_intersig_mubi"]
    }
    {
      name: sec_cm_clk_handshake_intersig_mubi
      desc: '''Verify the countermeasure(s) CLK_HANDSHAKE.INTERSIG.MUBI.
            It uses true_strict.
            Use clkmgr_extclk test. Upon receiving [io|all]_clk_byp_req_o from dut,
            assert invalid [io|all]_clk_byp_ack values to dut.

            **Check**:
            all_clk_byp_ack is copied to CLKGMR.EXTCLK_STATUS as is. So read extclk
            status and compare.
            io_clk_byp_ack is evaluated with step_down_acks_syn.
            When both are true, lc_clk_byp_req is assigned to lc_clk_byp_ack.
            Covered by assertion checker.
            '''
      stage: V2S
      tests: ["clkmgr_clk_handshake_intersig_mubi"]
    }
    {
      name: sec_cm_div_intersig_mubi
      desc: '''Verify the countermeasure(s) DIV.INTERSIG.MUBI.
            use true_strict.
            Use clkmgr_extclk test. Before, test drive dut.div_step_down_req_i
            with 'true', sends invalid values.
            **Check**:
            dut should ignore invalid req values. Covered by assertion checker.
            '''
      stage: V2S
      tests: ["clkmgr_div_intersig_mubi"]
    }
  % endif
    {
      name: sec_cm_jitter_config_mubi
      desc: '''Verify the countermeasure(s) JITTER.CONFIG.MUBI.
            use false_strict.
            This doesn't do any function in the dut but indicating
            jittery clock is enabled. So it can be covered by default
            csr test.
            '''
      stage: V2S
      tests: ["clkmgr_csr_rw"]
    }
    {
      name: sec_cm_idle_ctr_redun
      desc: '''Verify the countermeasure(s) IDLE.CTR.REDUN.
            This is triggered by common cm primitives (SecCmPrimCount).
            **Check**:
            read check CLKMGR.FATAL_ERR_CODE.IDLE_CNT == 1
            '''
      stage: V2S
      tests: ["clkmgr_sec_cm"]
    }
    {
      name: sec_cm_meas_config_regwen
      desc: '''Verify the countermeasure(s) MEAS.CONFIG.REGWEN.

            This is covered by auto csr test.
            '''
      stage: V2S
      tests: ["clkmgr_csr_rw"]
    }
    {
      name: sec_cm_clk_ctrl_config_regwen
      desc: '''Verify the countermeasure(s) CLK_CTRL.CONFIG.REGWEN.

            This is covered by auto csr test.
            '''
      stage: V2S
      tests: ["clkmgr_csr_rw"]
    }
% if main_clk_div:
    {
      name: sec_cm_main_clk_div_config_regwen
      desc: '''Verify the countermeasure(s) MAIN_CLK_DIV.CONFIG.REGWEN.
            Once it is locked, a write to the divider value has no effect.
            '''
      stage: V2S
      tests: ["clkmgr_main_clk_div"]
    }
    {
      name: sec_cm_main_clk_div_config_mubi
      desc: '''Verify the countermeasure(s) MAIN_CLK_DIV.CONFIG.MUBI.
            - A fault in one to three bits of the divider value must not change the clock.
            - If this fault lasts, it must cause a fatal alert and set
              CLKMGR.FATAL_ERR_CODE.MAIN_CLK_DIV_VALUE_ERR.
            - If all four bits flip, the clock measurement must report an error.
            '''
      stage: V2S
      tests: ["clkmgr_main_clk_div_fault"]
    }
    {
      name: sec_cm_main_clk_div_ctr_redun
      desc: '''Verify the countermeasure(s) MAIN_CLK_DIV.CTR.REDUN.
            - Skip a cycle, add a cycle or flip the divider value in one copy of the divider.
            - Each of these faults must cause a fatal alert and set
              CLKMGR.FATAL_ERR_CODE.MAIN_CLK_DIV_CYCLE_ERR.
            '''
      stage: V2S
      tests: ["clkmgr_main_clk_div_fault"]
    }
% endif
  ]
}
