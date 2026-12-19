<%
from ipgen.clkmgr_gen import get_all_srcs
from ipgen.manager_split import clkmgr_out_clks


def and_list(items):
  items = list(items)
  if len(items) < 2:
    return ''.join(items)
  return ', '.join(items[:-1]) + ' and ' + items[-1]


def code(items):
  return and_list('`%s`' % item for item in items)


top_title = {'earlgrey': 'Earl Grey', 'darjeeling': 'Darjeeling',
             'englishbreakfast': 'English Breakfast'}.get(topname, topname)
all_srcs = get_all_srcs(src_clks, derived_clks)
aon_src = [name for name, src in src_clks.items() if src['aon']][0]
aon_gated_clks = [clk for clk, sig in typed_clocks['ft_clks'].items()
                  if all_srcs[sig['src_name']]['aon']
                  and 'secondary' not in sig.get('out_partitions', ['secondary'])]
n_out = (len(clkmgr_out_clks(typed_clocks, 'primary')) +
         len(clkmgr_out_clks(typed_clocks, 'secondary')))
# The registers the generated CSR checker covers: those that hardware never writes, except the
# shadowed threshold registers.
# The block DV's clock-control checks that the V1 testbench binds, and the root clock sources.
dv_checks = (['the root enables against the status to the power manager', 'the software gates',
              'the clock gating indications'] +
             (['the division with its step-down'] if derived_clks else []) +
             (['the external clock requests'] if ext_clk_bypass else []))
root_srcs = sorted(name for name, src in src_clks.items() if not src['aon'])
# The clocks that both parts output: the secondary part passes on the primary's.
shared_clks = [clk for clk in clkmgr_out_clks(typed_clocks, 'secondary')
               if clk in clkmgr_out_clks(typed_clocks, 'primary')]
# What the testbench's own clock checks show, as one sentence.
clauses = (['the free-running always-on clocks and the power-up clocks of %s equal their source '
            'clocks' % code(root_srcs)] +
           (['the gated always-on clocks run while `main_pd_aon_clk_en` is 1'] if aon_gated_clks
            else []) +
           (["the secondary part passes on the primary's clocks unchanged"] if shared_clks else []))
clock_clauses = (', '.join(clauses[:-1]) + ', and ' + clauses[-1]) if len(clauses) > 1 else clauses[0]
csr_regs = ((['EXTCLK_CTRL_REGWEN', 'EXTCLK_CTRL'] if ext_clk_bypass else []) +
            ['JITTER_REGWEN', 'JITTER_ENABLE', 'CLK_ENABLES', 'CLK_HINTS'])
%>\
# Clock manager FPV

This page describes the formal property verification (FPV) environment of the clock manager for ${top_title}.
FPV uses a formal tool to prove that properties of the design hold in every reachable state.
This is a V1 draft: it covers the testbench, its main assumptions and how to run it.
The [testplan](../../data/clkmgr_fpv_testplan.hjson) lists the checks planned for V2, and the detailed plan follows with them.

${"##"} Scope of the V1 sign-off
The V1 sign-off is for Earl Grey only.
% if topname == 'earlgrey':
The environment is generated for every top from the same templates, but only Earl Grey has an entry in the FPV regression and has been run.
% else:
The environment is generated for ${top_title} from the same templates, but it has no entry in the FPV regression and has not been run.
% endif

V1 proves that:

* the testbench elaborates and every bound checker connects,
* the TL-UL rules hold on the register interface (`tlul_assert`),
* the assertions inside the clock manager and its prim cells hold,
* each register that the generated CSR checker covers, ${code(csr_regs)}, reads back its reset value or the last value it accepted, and an unmapped address gets an error,
* the clock-control assertions of the block DV hold, bound as the DV binds them: ${and_list(dv_checks)},
* the same gated-clock check holds on each root-gated clock, with no software gate,
* ${clock_clauses},
* each alert leaves differentially encoded once the alert handler's pairs have been differential for four cycles,
* every output clock rises, with one cover for each of the ${n_out} output clocks.

The block DV's hint-gate checks${' and lost-calibration checks' if ext_clk_bypass else ''} are not bound in V1, because they rely on how the DV sequences drive the inputs.
DV stops a source clock once the power manager has turned its root off, as the AST does${', and changes `calib_rdy` only between test steps' if ext_clk_bypass else ''}, while formal keeps every source clock running and leaves every input free.
The V2 testpoints `path_hint_gate`${' and `calib_loss`' if ext_clk_bypass else ''} check this behaviour with a model of those inputs.

A check of the cone of influence of these assertions, run on Earl Grey, shows that every input and output takes part in at least one assertion, apart from `lc_clk_byp_ack_o`, which the V2 testpoint `extclk_handshake` checks, and the TL-UL fields `a_param`, `a_source` and `d_source`, which only the assumptions of the bus checkers read.

${"##"} Testbench
The testbench, `clkmgr_tb`, instantiates both parts of the clock manager, `clkmgr_part_primary` and `clkmgr_part_secondary`, and connects them through `intraip_s2p` and `intraip_p2s` as the top does.
Every other port of the two parts is a port of the testbench.
The checkers are bound in, so the design stays unchanged.
The testbench is a template, rendered for every top by the same generator as the clock manager itself.

| File (under [`fpv`](../../fpv)) | What it is |
|---|---|
| [`clkmgr_fpv.core`](../../fpv/clkmgr_fpv.core) | The FuseSoC core. It lists the testbench files and generates the CSR checker from `clkmgr.hjson` |
| [`clkmgr_formal_cfg.hjson`](../../fpv/clkmgr_formal_cfg.hjson) | The dvsim configuration for a run of this environment on its own |
| [`tb/clkmgr_tb.sv`](../../fpv/tb/clkmgr_tb.sv) | The testbench, with the formal clock and reset |
| [`tb/clkmgr_bind_fpv.sv`](../../fpv/tb/clkmgr_bind_fpv.sv) | The binds of `tlul_assert`, the CSR checker, `clkmgr_assert_fpv` and the block DV's clock-control assertion interfaces (`dv/sva`) |
| [`vip/clkmgr_assert_fpv.sv`](../../fpv/vip/clkmgr_assert_fpv.sv) | The environment's own assumptions, its clock and alert checks, and its covers |

${"##"} Main assumptions
Each assumption narrows what the proofs explore, and its last sentence says what it leaves unchecked.

* **One formal clock drives every source clock except `${aon_src}`, which runs at a 32nd of it.**
  A measurement counts the cycles of the measured clock in each always-on clock period, so the always-on clock must be much slower than every measured clock ([Theory of Operation](../theory_of_operation.md)).
  The proofs show the clock manager at this ratio only.
* **Each reset is applied once, at the start, and every reset input is tied to the same reset.**
  The V1 proofs do not show what a later reset does.
* **Scan mode is off** (`ScanmodeOff_M` in `clkmgr_assert_fpv`).
  The proofs do not show scan mode.
% if aon_gated_clks:
* **The Main power domain never powers down**, so `main_pd_aon_clk_en_i` stays 1 (`MainPdAonClkEnOn_M`).
  The measurements in the primary part run against the always-on clock gated by this signal ([Hardware Interfaces](../interfaces.md)).
  The V1 proofs do not show a power-down, which the V2 testpoint `path_aon_gate` adds.
% endif
* **The power manager waits for each root clock request to be acknowledged** (one `StatusAnswers_PwrmgrWaitsForStatus*_M` per root clock in `clkmgr_assert_fpv`).
  It changes a root enable only once the matching status has followed the last change, as the [Theory of Operation](../theory_of_operation.md) describes the interface with the power manager.
  The proofs do not show a request that changes before the clock manager has answered the previous one.
* **The alert handler follows the alert protocol** (`FPV_ALERT_NO_SIGINT_ERR`).
  The define adds the alert sender's own assumptions, which model the alert handler: each acknowledge follows its alert, the ping pair is equal right after reset to start the alert init handshake, and the pings are differential after that.
  It also switches off the alert sender's checks of signal integrity errors, which the alert sender's own FPV testbench covers.
  The proofs do not show how the clock manager answers a signal integrity error after the init handshake.
% if ext_clk_bypass:
* **The life cycle controller holds the external clock request Off during reset.**
  The testbench drives `lc_clk_byp_req` Off while the reset is held, as the life cycle controller's theory of operation says it does for HW_DEBUG_EN and INIT_DONE, and leaves it free afterwards.
  The proofs do not show a request that is already On when the reset ends.
% endif
* **The bus host follows the TL-UL handshake**, which `tlul_assert` assumes.
  Its requests are otherwise free, so they can be legal or illegal.

Every other input is free.

${"##"} Expected unproven results
Some of the design's own assertions guard against faults, such as two copies of a counter that disagree.
Without an injected fault their trigger cannot happen, so their precondition covers are unreachable.
The checks inside the clock measurement that need a count near the top of the measurement counter (`MaxWidth_A`) may not be decided at the clock ratio above, because the measured clocks count only 32 cycles per always-on period.
Which of them stay undecided changes from run to run.

${"##"} Running
The environment runs in JasperGold through dvsim.
The FPV regression of Earl Grey has the entry `clkmgr_fpv`, and the FPV lint of Earl Grey has the entry `top_earlgrey_clkmgr_fpv`.
A full proof takes about two hours, longer than dvsim's default limit of 60 minutes for a job, so the commands below raise the limit.

To run the proofs from the FPV regression, from the top of the repository:

```console
dvsim hw/top_earlgrey/formal/top_earlgrey_fpv_ip_cfgs.hjson --select-cfgs clkmgr_fpv --build-timeout-mins 180
```

To run this environment on its own for ${top_title}:

```console
dvsim hw/top_${topname}/ip_autogen/clkmgr/fpv/clkmgr_formal_cfg.hjson --build-timeout-mins 180
```

To lint the testbench:

```console
dvsim hw/top_earlgrey/lint/top_earlgrey_fpv_lint_cfgs.hjson --tool veriblelint --select-cfgs top_earlgrey_clkmgr_fpv
```

The results are written to `scratch/<branch>/clkmgr_fpv-formal-fpv-jaspergold/default/results.hjson`.

${"##"} Testplan
* [Testplan](../../data/clkmgr_fpv_testplan.hjson): the V1 testpoint `hookup` and the functional testpoints planned for V2.
