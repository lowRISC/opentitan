// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
<%!
import re
import textwrap


def _wrap(text, first, rest):
  return textwrap.wrap(text, 100, initial_indent=first, subsequent_indent=rest,
                       break_long_words=False, break_on_hyphens=False)


def tp(text):
  # Lays out a testpoint description as written below: paragraphs wrapped at 100 columns, the
  # Assumptions, Assertions and Covers headings, a bullet for each line that starts with "- ", and
  # a line of its own for each line indented under a bullet.
  out = []
  for block in re.split(r'\n\s*\n', text.strip('\n')):
    lines = [line.rstrip() for line in block.split('\n') if line.strip()]
    if not lines:
      continue
    if lines[0].strip() in ('Assumptions', 'Assertions', 'Covers'):
      out.append(' ' * 12 + lines[0].strip())
      for line in lines[1:]:
        if line.strip().startswith('- '):
          out += _wrap(line.strip()[2:], ' ' * 14 + '- ', ' ' * 16)
        else:
          out += _wrap(line.strip(), ' ' * 16, ' ' * 16)
    else:
      out += _wrap(' '.join(line.strip() for line in lines), ' ' * 12, ' ' * 12)
    out.append('')
  return '\n'.join(out[:-1])
%>\
<%
from ipgen.clkmgr_gen import config_clk_meas, get_all_srcs, get_rg_srcs
from ipgen.manager_split import clkmgr_out_clks


def and_list(items):
  items = list(items)
  if len(items) < 2:
    return ''.join(items)
  return ', '.join(items[:-1]) + ' and ' + items[-1]


def camel(name):
  return ''.join(part.capitalize() for part in name.split('_'))


all_srcs = get_all_srcs(src_clks, derived_clks)
rg_srcs = get_rg_srcs(typed_clocks)
root_srcs = sorted(name for name, src in src_clks.items() if not src['aon'])
root_ens = and_list(src + '_ip_clk_en' for src in root_srcs)
# Always-on clocks that leave from the always-on partition run freely. Those that leave from the
# primary partition are the always-on clock gated into the Main power domain by
# main_pd_aon_clk_en, so they stop during a power-down.
aon_clks = [clk for clk, sig in typed_clocks['ft_clks'].items()
            if all_srcs[sig['src_name']]['aon']
            and 'secondary' in sig.get('out_partitions', ['secondary'])]
aon_gated_clks = [clk for clk, sig in typed_clocks['ft_clks'].items()
                  if all_srcs[sig['src_name']]['aon']
                  and 'secondary' not in sig.get('out_partitions', ['secondary'])]
powerup_clks = [clk for clk, sig in typed_clocks['ft_clks'].items()
                if not all_srcs[sig['src_name']]['aon']]
sw_clks = list(typed_clocks['sw_clks'])
hint_clks = list(typed_clocks['hint_clks'])
hint_blocks = [clk.split('_')[-1].upper() for clk in hint_clks]
hint0 = hint_blocks[0]
hint0_en = typed_clocks['hint_clks'][hint_clks[0]]['src_name'] + '_ip_clk_en'
divs = and_list(sorted({str(dc['div']) for dc in derived_clks.values()}))
numbers = {1: 'one', 2: 'two', 3: 'three', 4: 'four', 5: 'five', 6: 'six', 7: 'seven', 8: 'eight'}
free = 'free running ' if aon_gated_clks else ''
# The block DV's clock-control checks that the V1 testbench binds.
dv_checks = (['the root enables against the status to pwrmgr', 'the software gates',
              'the clock gating indications'] + (['the division'] if derived_clks else []) +
             (['the external clock requests'] if ext_clk_bypass else []))
# The clocks that both partitions output: the secondary partition passes on the primary's.
out_primary = clkmgr_out_clks(typed_clocks, 'primary')
shared_clks = [clk for clk in clkmgr_out_clks(typed_clocks, 'secondary') if clk in out_primary]

# The first measured clock and its threshold values, computed as clkmgr.hjson.tpl does.
meas = rg_srcs[0]
meas_reg = meas.upper() + '_MEAS_CTRL_SHADOWED'
meas_width, _, meas_ratio = config_clk_meas(meas, all_srcs)
meas_lo = max(meas_ratio - 15, 0)
meas_hi = meas_ratio + 15


def meas_value(lo, hi):
  return '0x%X' % ((lo << meas_width) | hi)


meas_reset_lo = max(meas_ratio - 10, 0)
meas_reset_hi = meas_ratio + 10
meas_reset = meas_value(meas_reset_lo, meas_reset_hi)
meas_example = meas_value(meas_lo, meas_hi)
meas_example_off = meas_value(meas_lo, meas_hi - 1)

# The testbench drives every source clock from the formal clock and the always-on clock at a 32nd
# of it (fpv/tb/clkmgr_tb.sv), so a measured clock counts 32 cycles per always-on period, divided
# by its division if it is a derived clock.
meas_count = 32 // (derived_clks[meas]['div'] if meas in derived_clks else 1)
meas_slow = (meas_count + 8, meas_count + 18)
meas_fast = (max(meas_count - 22, 0), max(meas_count - 12, 0))
meas_in = (max(meas_count - 2, 0), meas_count + 2)

# Register offsets, in the order clkmgr.hjson.tpl gives them: ALERT_TEST, three external clock
# registers (reserved without the external clock), the jitter registers, CLK_ENABLES, CLK_HINTS,
# CLK_HINTS_STATUS, MEASURE_CTRL_REGWEN, an enable and a threshold register for each measured
# clock, RECOV_ERR_CODE and FATAL_ERR_CODE.
clk_enables_addr = 0x18
meas_reg_addr = 0x2c
unmapped_addr = 0x28 + 8 * len(rg_srcs) + 8

sw_all = (1 << len(sw_clks)) - 1
hint_all = (1 << len(hint_clks)) - 1
sw_bits = and_list(['CLK_ENABLES bit 0 runs %s' % sw_clks[0]] +
                   ['bit %d %s' % (i, clk) for i, clk in enumerate(sw_clks) if i])
hint_bits = and_list(['bit 0 is %s' % hint_blocks[0]] +
                     ['%d %s' % (i, block) for i, block in enumerate(hint_blocks) if i])
if sw_all == hint_all:
  all_on = 'CLK_ENABLES and CLK_HINTS at 0x%X' % sw_all
else:
  all_on = 'CLK_ENABLES at 0x%X and CLK_HINTS at 0x%X' % (sw_all, hint_all)
if len(sw_clks) > 1:
  sw_cover = 'CLK_ENABLES is written with 0x%X, then with each bit cleared on its own (%s), then with 0x0.' % (
      sw_all, and_list('0x%X' % (sw_all ^ (1 << i)) for i in range(len(sw_clks))))
else:
  sw_cover = 'CLK_ENABLES is written with 0x%X, then with 0x0.' % sw_all
locks = (['EXTCLK_CTRL_REGWEN'] if ext_clk_bypass else []) + ['JITTER_REGWEN', 'MEASURE_CTRL_REGWEN']
# The registers the generated CSR checker covers: those that hardware never writes (hwaccess none or
# hro in clkmgr.hjson.tpl), except the shadowed threshold registers, which it skips.
csr_regs = ((['EXTCLK_CTRL_REGWEN', 'EXTCLK_CTRL'] if ext_clk_bypass else []) +
            ['JITTER_REGWEN', 'JITTER_ENABLE', 'CLK_ENABLES', 'CLK_HINTS'])
%>\
//
{
  name: "clkmgr"

  import_testplans: ["hw/dv/tools/dvsim/testplans/fpv_csr_testplan.hjson"]
  testpoints: [
    {
      name: hookup
      desc: '''
<%block filter="tp">
            Verify that the formal testbench connects to clkmgr, that the assertions that come with the design and its bus hold, and that the main clock paths work.

            Assumptions
              - The testbench drives every source clock from one formal clock and starts with every reset asserted.
              - The testbench leaves every other input free, with scan mode off and the always on clock to the Main power domain running.
% if ext_clk_bypass:
              - The external clock request from lc_ctrl is Off while the reset is held, and free afterwards.
% endif
              - pwrmgr changes a root enable only once the matching status has followed the last change (assume_StatusAnswers_PwrmgrWaitsForStatus).
              - The alert handler follows the alert protocol, as the alert sender's own assumptions under FPV_ALERT_NO_SIGINT_ERR model it.

            Assertions
              - The design elaborates and every bound module connects.
              - The TLUL rules hold on the register interface.
              - The assertions inside clkmgr and its prim cells hold.
              - The clock control assertions of the block DV hold for ${and_list(dv_checks)}. The same gated clock check holds on each root gated clock.
              - The ${free}always on clocks and the power up clocks of ${and_list(root_srcs)} equal their source clocks${', and the gated always on clocks run while main_pd_aon_clk_en is 1' if aon_gated_clks else ''}.
% if shared_clks:
              - Each clock that the secondary partition passes on equals the primary's.
% endif
              - Each alert leaves differentially encoded once the alert handler's pairs have been differential for four cycles.

            Covers
              - Every output clock rises, one cover per output clock.
</%block>
            '''
      stage: V1
      tests: []
    }
    {
      name: path_free_running
      desc: '''
<%block filter="tp">
            Verify that the ${free}always on clocks never stop, and each power up clock runs whenever its source runs.

            Assumptions
              - Every other input is free.

            Assertions
              - ${and_list(aon_clks)} keep toggling.
                assert_PathFreeRunning_AonClocksRun.
              - ${and_list(powerup_clks)} keep toggling whatever the other inputs do.
                assert_PathFreeRunning_PowerupClocksRun.

            Covers
              - The power up and ${free}always on clocks rise while ${root_ens} are 0 and CLK_ENABLES and CLK_HINTS are 0x0.
</%block>
            '''
      stage: V2
      tests: []
    }
% if aon_gated_clks:
    {
      name: path_aon_gate
      desc: '''
<%block filter="tp">
            Verify that each always on clock gated into the Main power domain runs exactly while main_pd_aon_clk_en is 1, and is gated without a short pulse.

            Assumptions
              - Every other input is free, as in hookup.
              - main_pd_aon_clk_en follows a model of the Main power domain powering down, which replaces the V1 constraint that holds it at 1.

            Assertions
              - ${and_list(aon_gated_clks)} run while main_pd_aon_clk_en is 1, and stop within N cycles once it is 0.
                assert_PathAonGate_FollowsEnable.
              - Every high and low phase of a gated clock lasts a whole phase of the always on clock.
                assert_PathAonGate_NoShortPulse.
              - main_pd_aon_clk_en never stops a free running always on clock.
                assert_PathAonGate_FreeRunningUnaffected.

            Covers
              - main_pd_aon_clk_en falls and rises again, so ${and_list(aon_gated_clks)} stop and start.
              - main_pd_aon_clk_en changes while the always on clock is high and while it is low.
</%block>
            '''
      stage: V2
      tests: []
    }
% endif
    {
      name: path_root_gate
      desc: '''
<%block filter="tp">
            Verify that the security, timer and infrastructural clocks follow only the root enable of their source, ${root_ens}.

            Assumptions
              - Every other input is free, as in hookup.

            Assertions
              - Each such clock runs while its root enable is 1, and stops within N cycles once it is 0, whatever the registers and idle inputs say.
                assert_PathRootGate_FollowsRootEnable.
              - A root enable of 0 stops every gated clock of its source, a busy ${hint0} included.
                assert_PathRootGate_RootOffStopsAll.

            Covers
              - Each of ${root_ens} falls and rises again, with ${all_on}.
              - ${hint0_en} falls while ${hint0} is busy.
</%block>
            '''
      stage: V2
      tests: []
    }
    {
      name: path_software_gate
      desc: '''
<%block filter="tp">
            Verify that each peripheral clock runs exactly while its root enable and its CLK_ENABLES bit are both 1.

            Assumptions
              - Every other input is free, as in hookup.

            Assertions
              - ${sw_bits}.
                assert_PathSoftwareGate_BitRunsItsClock.
              - A write with one bit cleared stops only that bit's clock.
                assert_PathSoftwareGate_ClearedBitStopsOnlyItsClock.
              - With a root enable at 0, the peripheral clocks of that source stop and the others keep running.
                assert_PathSoftwareGate_RootOffStopsItsClocks.

            Covers
              - ${sw_cover}
              - Each root enable falls with CLK_ENABLES at 0x${'%X' % sw_all}.
</%block>
            '''
      stage: V2
      tests: []
    }
    {
      name: path_hint_gate
      desc: '''
<%block filter="tp">
            Verify that each crypto clock (${', '.join(hint_blocks)}) stops only after its hint is 0 and its block has been idle for 10 cycles in a row, and starts again at once. In CLK_HINTS, ${hint_bits}.

            Assumptions
              - Every other input is free, as in hookup.
% if len(hint_clks) > 1:
              - ${and_list(hint_blocks)} each say they are idle only when they have no job running.
% else:
              - ${hint0} says it is idle only when it has no job running.
% endif

            Assertions
              - With the hint at 1, or the block not yet idle for 10 cycles in a row, the clock runs.
                assert_PathHintGate_RunsUntilIdle.
              - With the hint at 0 and idle held, the clock stops within 10 + N cycles.
                assert_PathHintGate_StopsWhenIdle.
              - Setting the hint back to 1, or the block reporting busy, restarts the clock within N cycles.
                assert_PathHintGate_RestartsAtOnce.
              - Any idle value other than True counts as busy.
                assert_PathHintGate_InvalidIdleIsBusy.
% if len(hint_clks) > 1:
              - One block never affects the clock of another.
                assert_PathHintGate_BlocksIndependent.
% endif

            Covers
              - CLK_HINTS is written with 0x${'%X' % (hint_all ^ 1)}, so only the ${hint0} hint is 0, while ${hint0} is idle (0x6) for 9 cycles and then busy, and while it is idle for 10 cycles in a row.
              - The ${hint0} hint is set again, and ${hint0} reports busy, while the ${hint0} clock is stopped.
              - The ${hint0} idle input takes an invalid value, such as 0x0, while its hint is 0.
% if len(hint_clks) > 1:
              - CLK_HINTS is written with 0x0, so all ${numbers.get(len(hint_clks), str(len(hint_clks)))} hints are 0 at once.
% endif
</%block>
            '''
      stage: V2
      tests: []
    }
    {
      name: status_answers
      desc: '''
<%block filter="tp">
            Verify that the status answers to pwrmgr and the CLK_HINTS_STATUS bits match the clocks.

            Assumptions
              - Every other input is free, as in hookup.
              - pwrmgr changes a root enable only once the matching status has followed the last change (assume_StatusAnswers_PwrmgrWaitsForStatus). The verification of pwrmgr checks it.

            Assertions
              - ${and_list(src + '_status' for src in root_srcs)} fall only once every gated clock of that source has stopped, and rise only once they run, within N cycles.
                assert_StatusAnswers_StatusFollowsClocks.
              - A change of one root enable never changes the clocks or status of another source.
                assert_StatusAnswers_SourcesIndependent.
              - Each CLK_HINTS_STATUS bit reads 1 exactly while its crypto clock runs.
                assert_StatusAnswers_HintStatusMatchesClock.

            Covers
              - Each root enable falls and, once its status has fallen, rises again.
              - CLK_HINTS_STATUS bit 0 reads 0 after the ${hint0} clock has stopped, and 1 again after it restarts.
</%block>
            '''
      stage: V2
      tests: []
    }
% if with_alert_handler:
    {
      name: cg_en
      desc: '''
<%block filter="tp">
            Verify that each clock gating indication to the alert handler (cg_en) is True exactly while its clock is stopped.

            Assumptions
              - Every other input is free, as in hookup.
              - The alert handler stops pinging a block while the block's cg_en is True.

            Assertions
              - The cg_en of a clock turns True within N cycles of the clock stopping, and False within N cycles of it running again.
                assert_CgEn_FollowsClock.
              - The cg_en of each ${free}always on clock is always False.
                assert_CgEn_AonNeverGated.

            Covers
              - Each gated clock stops and runs again, through its root enable, its CLK_ENABLES bit or its CLK_HINTS bit.
</%block>
            '''
      stage: V2
      tests: []
    }
% endif
% if derived_clks:
    {
      name: div_ratio
      desc: '''
<%block filter="tp">
            Verify that ${and_list('%s is %s divided by %d%s' % (name, dc['src']['name'], dc['div'], (', or by %d while stepped down' % (dc['div'] // 2)) if ext_clk_bypass else '') for name, dc in derived_clks.items())}.

            Assumptions
              - Every other input is free, as in hookup.

            Assertions
  % for name, dc in derived_clks.items():
              - Between two rising edges of ${name} there are ${dc['div']} rising edges of ${dc['src']['name']}${(', or %d while stepped down' % (dc['div'] // 2)) if ext_clk_bypass else ''}, and never only 1.
                assert_DivRatio_${camel(name.replace('clk_', ''))}Ratio.
              - No high or low phase of ${name} is shorter than one ${dc['src']['name']} period, also while the ratio changes.
                assert_DivRatio_${camel(name.replace('clk_', ''))}NoShortPulse.
  % endfor

            Covers
  % for name, dc in derived_clks.items():
    % if ext_clk_bypass:
              - ${name} runs divided by ${dc['div']}, then by ${dc['div'] // 2}, then by ${dc['div']} again, with each change in the middle of an ${name} phase.
    % else:
              - ${name} runs divided by ${dc['div']}.
    % endif
  % endfor
</%block>
            '''
      stage: V2
      tests: []
    }
  % if ext_clk_bypass:
    {
      name: div_step_down
      desc: '''
<%block filter="tp">
            Verify that the division steps down only when the AST asks for it or confirms a switch to a low speed external clock, and returns to ${divs} when the request or the switch ends.

            Assumptions
              - Every other input is free, as in hookup.

            Assertions
              - The division steps down only while div_step_down_req is exactly True, or after io_clk_byp_ack, or all_clk_byp_ack with HI_SPEED_SEL not True, is exactly True, and a high speed switch alone leaves it at ${divs}.
                assert_DivStepDown_OnlyAfterAck.
              - No register write changes the division by itself.
                assert_DivStepDown_NoWriteAlone.
              - It returns to ${divs} once div_step_down_req is not True and the ack has fallen, and a withdrawn request leaves it at ${divs}.
                assert_DivStepDown_ReturnsAfterAck.

            Covers
              - div_step_down_req turns True on its own, with no external clock request, and falls again.
              - io_clk_byp_ack turns True, and all_clk_byp_ack turns True with HI_SPEED_SEL False (EXTCLK_CTRL = 0x96) and with HI_SPEED_SEL True (0x66).
              - The ack falls after a step down, and a request is withdrawn before its ack comes.
              - EXTCLK_CTRL is written during a step down.
</%block>
            '''
      stage: V2
      tests: []
    }
  % endif
% endif
    {
      name: tl_bus
      desc: '''
<%block filter="tp">
            Verify that clkmgr answers every bus request by the TLUL protocol.

            Assumptions
              - Every other input is free, as in hookup.

            Assertions
              - The TLUL rules hold and each request is answered once.
                tlul_assert.
              - An unmapped address and an 8 bit write to ${meas_reg} get d_error and change nothing, and an 8 bit write to CLK_ENABLES is accepted.
                assert_TlBus_ErrorAnswers.
              - A broken integrity code sets FATAL_ERR_CODE.REG_INTG and raises fatal_fault.
                assert_TlBus_IntegrityErrorIsFatal.

            Covers
              - Requests to the unmapped address 0x${'%x' % unmapped_addr}, after the last register, an 8 bit write to ${meas_reg} (0x${'%x' % meas_reg_addr}) and to CLK_ENABLES (0x${'%x' % clk_enables_addr}), and a request with a broken integrity code.
</%block>
            '''
      stage: V2
      tests: []
    }
% if ext_clk_bypass:
    {
      name: extclk_handshake
      desc: '''
<%block filter="tp">
            Verify that the request and acknowledge handshakes with the AST and lc_ctrl for the external clock follow their rules.

            Assumptions
              - Every other input is free, as in hookup.
              - The AST raises each ack only while its request is True, and may drop it at any time.
              - lc_ctrl allows debug only in TEST_UNLOCKED, DEV and RMA, and asks for the external clock only in RAW, TEST and RMA.

            Assertions
              - io_clk_byp_req is True only while lc_clk_byp_req is On, and all_clk_byp_req only while SEL is True and lc_hw_debug_en is On.
                assert_ExtclkHandshake_RequestsOnlyWhenAllowed.
              - While SEL is True, hi_speed_sel follows HI_SPEED_SEL.
                assert_ExtclkHandshake_HiSpeedSelFollowsRegister.
              - A request completes only on a fresh ack, never on one left over from the last request.
                assert_ExtclkHandshake_FreshAckOnly.
              - lc_clk_byp_ack turns On only after the AST's ack and the step down, within N cycles.
                assert_ExtclkHandshake_LcAckAfterStepDown.
              - EXTCLK_STATUS.ACK reads True only while all_clk_byp_ack is True.
                assert_ExtclkHandshake_StatusAckMatches.

            Covers
              - EXTCLK_CTRL is written with SEL True (0x96) while lc_hw_debug_en is On and while it is Off.
              - lc_clk_byp_req turns On and back Off, and a new request starts while the ack of the last one is still True.
              - EXTCLK_STATUS.ACK is read while all_clk_byp_ack is True and after it falls.
              - HI_SPEED_SEL is written while SEL is True and while it is False.
</%block>
            '''
      stage: V2
      tests: []
    }
% endif
    {
      name: multibit_inputs
      desc: '''
<%block filter="tp">
% if ext_clk_bypass:
            Verify that every multibit input and field acts only on its one exact value. The inputs are idle, div_step_down_req, the AST acks, lc_clk_byp_req and lc_hw_debug_en, and the fields are EXTCLK_CTRL.SEL and JITTER_ENABLE.
% else:
            Verify that every multibit input and field acts only on its one exact value. The input is idle and the field is JITTER_ENABLE.
% endif

            Assumptions
              - Every other input is free, as in hookup.

            Assertions
% if ext_clk_bypass:
              - Every value other than the one that allows the risky action keeps the safe setting, life cycle signals count as On only for 0x5, and jitter_en is off only while JITTER_ENABLE is MuBi4False.
                assert_MultibitInputs_InvalidKeepsSafe.
              - SEL switches to the external clock only on True, and back only on False.
                assert_MultibitInputs_SelExactValues.
% else:
              - Every value other than the one that allows the risky action keeps the safe setting, and jitter_en is off only while JITTER_ENABLE is MuBi4False.
                assert_MultibitInputs_InvalidKeepsSafe.
% endif

            Covers
% if ext_clk_bypass:
              - Each multibit input and field takes MuBi4True (0x6), MuBi4False (0x9) and an invalid value such as 0x0, and lc_clk_byp_req and lc_hw_debug_en take On (0x5), Off (0xA) and an invalid value such as 0x0.
% else:
              - Each multibit input and field takes MuBi4True (0x6), MuBi4False (0x9) and an invalid value such as 0x0.
% endif
              - JITTER_ENABLE is written with 0x9, 0x6 and 0x0.
</%block>
            '''
      stage: V2
      tests: []
    }
    {
      name: locks
      desc: '''
<%block filter="tp">
            Verify that once software clears a lock, the setting it guards stays as it is until reset. The locks are ${and_list(locks)}.

            Assumptions
              - Every other input is free, as in hookup.

            Assertions
              - No write changes a locked register or the outputs it drives.
                assert_Locks_LockedHolds.
              - A lock goes back to 1 only on reset${', or for MEASURE_CTRL_REGWEN when calibration is lost' if ext_clk_bypass else ''}.
                assert_Locks_ReopensOnlyOnReset.

            Covers
              - Each of ${and_list(locks)} is cleared, and then the register it guards is written.
% if ext_clk_bypass:
              - calib_rdy leaves MuBi4True after MEASURE_CTRL_REGWEN is cleared.
% endif
</%block>
            '''
      stage: V2
      tests: []
    }
    {
      name: shadow_regs
      desc: '''
<%block filter="tp">
            Verify that a measurement threshold register changes only after two equal writes in a row. The examples use ${meas_reg}.

            Assumptions
              - Every other input is free, as in hookup.

            Assertions
              - Two equal writes of ${meas_example} set it to LO ${meas_lo} and HI ${meas_hi}.
                assert_ShadowRegs_TwoEqualWritesUpdate.
              - One write of ${meas_example} leaves the reset value ${meas_reset}.
                assert_ShadowRegs_OneWriteHolds.
              - Two different writes, such as ${meas_example} then ${meas_example_off}, set RECOV_ERR_CODE.SHADOW_UPDATE_ERR and keep the old value.
                assert_ShadowRegs_MismatchFlagsError.

            Covers
              - ${meas_reg} is written once with ${meas_example}, twice with ${meas_example}, and with ${meas_example} then ${meas_example_off}.
</%block>
            '''
      stage: V2
      tests: []
    }
    {
      name: error_codes
      desc: '''
<%block filter="tp">
            Verify that software clears recoverable errors by writing 1, and can never clear fatal errors.

            Assumptions
              - Every other input is free, as in hookup.

            Assertions
              - A RECOV_ERR_CODE bit such as ${meas.upper()}_MEASURE_ERR stays 1 until a 1 is written to it, then reads 0.
                assert_ErrorCodes_WriteOneClears.
              - A new error in the cycle of the clear still raises recov_fault.
                assert_ErrorCodes_ErrorDuringClearKept.
              - FATAL_ERR_CODE never changes on a write.
                assert_ErrorCodes_FatalNotWritable.

            Covers
              - ${meas.upper()}_MEASURE_ERR is set and then cleared by writing 0x2 to RECOV_ERR_CODE, and a new error arrives in the cycle of a clear.
              - FATAL_ERR_CODE is written after REG_INTG is set.
</%block>
            '''
      stage: V2
      tests: []
    }
    {
      name: register_block
      desc: '''
<%block filter="tp">
            Verify that each register the generated CSR checker covers reads back its reset value or the last value it accepted, and that an unmapped address gets d_error.

            This testpoint has no assertion of its own. The CSR checker that reggen generates from clkmgr.hjson does the checking. The imported testpoint fpv_csr_rw describes that checker. It covers only the registers that hardware never writes and that are not shadowed, ${and_list(csr_regs)}. The other registers are left to V2.

            Assumptions
              - Every other input is free, as in hookup.

            Assertions
              - Each covered register reads back its reset value or the last value it accepted, and an unmapped address gets d_error.
                clkmgr_csr_assert_fpv.

            Covers
              - Each covered register is written and read back, as fpv_csr_rw describes.
</%block>
            '''
      stage: V2
      tests: []
    }
    {
      name: meas_errors
      desc: '''
<%block filter="tp">
            Verify that while its measurement is on${' and the clocks are calibrated' if ext_clk_bypass else ''}, each measured clock that runs too fast, too slow or not at all sets its error bit in RECOV_ERR_CODE, and a clock inside its thresholds never does. The count is the number of cycles of the measured clock in one always on clock period, and the measured clocks are ${and_list(rg_srcs)}.

            Assumptions
              - Every other input is free, as in hookup.
              - The testbench runs each measured clock at a fixed ratio to the always on clock and leaves the thresholds free, so every threshold is tried against that count.
              - For the timeout checks the testbench must also be able to stop each measured clock.

            Assertions
              - A count above HI sets the *_MEASURE_ERR bit of that clock, such as a count of ${meas_reset_hi + 1} with ${meas_reg} at its reset value, LO ${meas_reset_lo} and HI ${meas_reset_hi}.
                assert_MeasErrors_TooFastFlagged.
              - A count below LO sets the *_MEASURE_ERR bit of that clock, such as a count of ${meas_reset_lo - 1} with ${meas_reg} at its reset value.
                assert_MeasErrors_TooSlowFlagged.
              - A count from LO to HI never sets the *_MEASURE_ERR bit.
                assert_MeasErrors_InRangeNotFlagged.
              - A measured clock that stays stopped sets its *_TIMEOUT_ERR bit within N always on clock cycles.
                assert_MeasErrors_StoppedClockTimesOut.
              - A measured clock that keeps running never sets its *_TIMEOUT_ERR bit.
                assert_MeasErrors_RunningClockNoTimeout.

            Covers
              - With the ${meas} measurement on (${meas.upper()}_MEAS_CTRL_EN = 0x6), ${meas_reg} is written twice with LO ${meas_slow[0]} and HI ${meas_slow[1]} (${meas_value(*meas_slow)}), with LO ${meas_fast[0]} and HI ${meas_fast[1]} (${meas_value(*meas_fast)}) and with LO ${meas_in[0]} and HI ${meas_in[1]} (${meas_value(*meas_in)}), against the count of ${meas_count} that the testbench gives ${meas}.
              - ${meas} stops for longer than the timeout while its measurement is on, and keeps running while it is on.
</%block>
            '''
      stage: V2
      tests: []
    }
% if ext_clk_bypass:
    {
      name: calib_loss
      desc: '''
<%block filter="tp">
            Verify that losing calibration switches every measurement off and unlocks its settings.

            Assumptions
              - Every other input is free, as in hookup.

            Assertions
              - Within N cycles of calib_rdy falling, even for one cycle, MEASURE_CTRL_REGWEN reads 1 and all ${numbers.get(len(rg_srcs), str(len(rg_srcs)))} measurement enables read False.
                assert_CalibLoss_MeasurementsOffAndUnlocked.
              - No measurement or timeout error is recorded while uncalibrated or while a measurement is off.
                assert_CalibLoss_NoErrorWhileOff.
              - The thresholds can be written again while uncalibrated.
                assert_CalibLoss_ThresholdsWritable.

            Covers
              - calib_rdy leaves MuBi4True for one cycle and for longer, with all ${numbers.get(len(rg_srcs), str(len(rg_srcs)))} measurements on and MEASURE_CTRL_REGWEN at 0.
              - A threshold register is written twice while calib_rdy is not MuBi4True.
</%block>
            '''
      stage: V2
      tests: []
    }
% endif
    {
      name: lc_reset
      desc: '''
<%block filter="tp">
            Verify that a life cycle reset restores every setting but never stops the power up clocks.

            Assumptions
              - Every other input is free, as in hookup.
              - The life cycle reset comes with every power on reset, and also on its own with every system reset, through reset inputs separate from the others.

            Assertions
              - The power up clocks keep toggling during the reset.
                assert_LcReset_PowerupClocksRun.
              - Afterwards every register holds its reset value${', both bypass requests are False' if ext_clk_bypass else ''}, jitter is off and FATAL_ERR_CODE is 0${(', and the division returns to %s once the AST drops its ack and its step down request' % divs) if (ext_clk_bypass and derived_clks) else ''}.
                assert_LcReset_SettingsRestored.

            Covers
              - The life cycle reset comes on its own, ${'during a step down, ' if (ext_clk_bypass and derived_clks) else ''}and with registers away from their reset values, such as ${'EXTCLK_CTRL = 0x96, ' if ext_clk_bypass else ''}JITTER_ENABLE = 0x6 and CLK_ENABLES = 0x0.
</%block>
            '''
      stage: V2
      tests: []
    }
    {
      name: alerts
      desc: '''
<%block filter="tp">
            Verify that every error raises its alert.

            Assumptions
              - Every other input is free, as in hookup.

            Assertions
              - Each new recoverable error sends one recov_fault event.
                assert_Alerts_RecovErrorSendsOne.
              - A fatal error keeps fatal_fault asserted until reset.
                assert_Alerts_FatalHeld.
              - Each ALERT_TEST write sends one event for each bit set, until bit 31 is cleared.
                assert_Alerts_TestWriteSends.

            Covers
              - A recoverable error such as ${meas.upper()}_MEASURE_ERR, and a fatal error such as REG_INTG.
              - ALERT_TEST is written with 0x8000_0001, 0x8000_0002 and 0x8000_0003, then with 0x0000_0003, which also clears bit 31, then with 0x8000_0003 again.
</%block>
            '''
      stage: V2
      tests: []
    }
  ]
}
