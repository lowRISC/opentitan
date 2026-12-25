# Clock Manager HWIP Technical Specification
<!-- BEGIN CMDGEN util/mdbook_regression_links.py --hjson hw/top_${topname}/ip_autogen/clkmgr/data/clkmgr.hjson --top ${topname} -->
<!-- END CMDGEN -->

# Overview

This document specifies the functionality of the OpenTitan clock manager.

${"##"} Features

- Attribute based controls of OpenTitan clocks.
- Minimal software clock controls to reduce risks in clock manipulation.
% if ext_clk_bypass:
- External clock switch support.
% endif
% if main_clk_div:
- Software controlled divide-by-2 of the main clock.
% endif
- Clock frequency/time-out measurement.
- Split into a primary and a secondary partition, which a top can place in different power domains, so that the primary partition can be powered down during deep sleep:
  - The primary partition contains all high-frequency logic: clock division, root/software/transactional gating, frequency measurement, and the CSRs.
  - The secondary partition:
    - Receives the clock from the always-on source.
    - Buffers and outputs the clocks from the always-on source for the Aon power domain.
    - Passes on the clocks from the Main power domain to the Aon power domain, buffering the ungated ones, when the primary partition is in the Main power domain.
    - Gates the copy of the always-on clock for the primary partition.
  - The CSRs lose their values during deep sleep, see [Integration](#integration).

${"##"} Supported Parameter Sets

The clock manager is generated for each top from its configuration, as [Capabilities and Configuration](doc/theory_of_operation.md#capabilities-and-configuration) describes.
Only the configurations of the following tops are supported.
The supported tops have two power domains: Aon, which is always on, and Main, which powers down in a deep sleep.
The rest of the documentation refers to them by these names.

| Top                                                                 | Primary partition power domain | Secondary partition power domain | Primary partition resets | Derived clocks | External clock bypass |
| ------------------------------------------------------------------- | ------------------------------ | -------------------------------- | ------------------------ | -------------- | --------------------- |
| [Earl Grey](../../../top_earlgrey/ip_autogen/clkmgr/README.md)      | Main                           | Aon                              | Main                     | `io_div4`      | Yes                   |
| [Darjeeling](../../../top_darjeeling/ip_autogen/clkmgr/README.md)   | Aon                            | Aon                              | Main                     | None           | No                    |
<%
  def fmt_freq(freq):
      freq = int(freq)
      for div, unit in ((1000000000, 'GHz'), (1000000, 'MHz'), (1000, 'kHz')):
          if freq >= div:
              return f'{freq / div:g} {unit}'
      return f'{freq} Hz'

  def code_list(names):
      return ', '.join(f'`{name}`' for name in names) if names else 'None'

  top = f'top_{topname}'
  # The hand-written descriptions of the connections in a top cover Earl Grey and Darjeeling only.
  documented = topname in ('earlgrey', 'darjeeling')
  aon_name = next(src['name'] for src in src_clks.values() if src['aon'])
  srcs = ', '.join(f"`{src['name']}` {fmt_freq(src['freq'])}" for src in src_clks.values())
  derived = ('; '.join(f"`{name}`: `{clk['src']['name']}` divided by {clk['div']}"
                       for name, clk in derived_clks.items()) or 'None')
  outputs = sum(len(clks) for kind, clks in typed_clocks.items() if kind != 'ast_clks')
  families = '; '.join(f"`{root}`: {code_list(family)}" for root, family in parent_child_clks.items())
  num_sw = len(typed_clocks.get('sw_clks', {}))
  exported = ('; '.join(f"`{intf}`: {code_list([clk for clks in eps.values() for clk in clks])}"
                       for intf, eps in exported_clks.items()) or 'None')
  params = [
      ('`src_clks`', '`clocks.srcs`', srcs,
       f'The source clocks from the AST. `{aon_name}` is the always-on source.'),
      ('`derived_clks`', '`clocks.derived_srcs`', derived,
       'The clocks derived inside the clock manager by dividing a source clock.'),
      ('`typed_clocks`', '`clocks.groups`', f'{outputs} output clocks',
       'The output clocks by type, see the [clock table](doc/theory_of_operation.md#system-overview).'),
      ('`hint_names`', '`clocks.groups`', code_list(list(hint_names.values())),
       'The index name of each hinted clock in `clkmgr_pkg`, one hint each.'),
      ('`number_of_clock_groups`', '`clocks.groups`', str(number_of_clock_groups),
       'The number of clock groups.'),
      ('`parent_child_clks`', '`clocks.srcs`, `clocks.derived_srcs`', families,
       'Each source clock that the power manager controls, with the clocks derived from it, which its root gate stops too.'),
      ('`primary_clk`', '`clock_srcs.clk_i` of the clock manager', f'`{primary_clk}`',
       'The clock of the register interface.'),
      ('`exported_clks`', '`exported_clks`', exported,
       'The clocks exported to top-level interfaces, by interface.'),
      ('`ext_clk_bypass`', '`ipgen_params` of the clock manager, default `true`', f"`{'true' if ext_clk_bypass else 'false'}`",
       'The external clock bypass.'),
      ('`main_clk_div`', '`ipgen_params` of the clock manager, default `false`', f"`{'true' if main_clk_div else 'false'}`",
       'The software controlled divide-by-2 of the main clock.'),
      ('`with_alert_handler`', 'an `alert_handler` module', f"`{'true' if with_alert_handler else 'false'}`",
       'Whether the top has an alert handler, which uses the clock gating indications.'),
  ]
  locals_ = [
      ('`NumGroups`', str(number_of_clock_groups), 'The number of clock groups.'),
      ('`NumSwGateableClocks`', str(num_sw),
       'The number of software-gated clocks, one enable each in [`CLK_ENABLES`](doc/registers.md#clk_enables).'),
      ('`NumHintableClocks`', str(len(hint_names)),
       'The number of hinted clocks, one hint each in [`CLK_HINTS`](doc/registers.md#clk_hints).'),
  ]

  def table(head, rows):
      widths = [max(len(r[i]) for r in rows + [head]) for i in range(len(head))]
      line = lambda cells: '| ' + ' | '.join(c.ljust(w) for c, w in zip(cells, widths)) + ' |'
      return '\n'.join([line(head), line(['-' * w for w in widths])] + [line(r) for r in rows])
%>\

The following template parameters define the configuration of the clock manager in top_${topname}.
topgen sets them from the top's configuration, in the keys given.

${table(['Template parameter', 'Set from', top, 'Description'], params)}

The following parameters are derived from the template parameters, and defined in `clkmgr_reg_pkg`.
They are defined as local in the clock manager's hjson, `data/clkmgr.hjson`, so they cannot be set at instantiation.

${table(['Parameter', top, 'Description'], locals_)}

Each top's block-level testbench is generated from the same template parameters as its clock manager, so it tests that top's configuration.
The design and verification stages are set in the template, so every top's clock manager shows the same stages.

${"##"} Integration

- Clocks: the source clocks come from the AST and are asynchronous to each other.
% if derived_clks:
  The derived clocks are divided inside the clock manager, so they must be constrained as clocks generated from their source.
% endif
- Partitions: a top places the primary partition in the power domain given by `domain` on the clock manager's entry in its modules, and the secondary partition in the one given by `domain_secondary`.
  topgen connects the two partitions through `intraip_s2p` and `intraip_p2s`, see [Signals Between the Partitions](doc/interfaces.md#signals-between-the-partitions).
- Power manager: it drives `main_pd_aon_clk_en`, which gates the copy of the clock from the always-on source for the primary partition.
  It closes the gate one cycle before the clamp of the Main power domain asserts, and only when the domain powers down.
  It opens the gate one cycle after it releases the clamp.
- Scan: the scan mode enters the secondary partition only, and passes through it unchanged to the primary partition, in `intraip_s2p`.
% if documented:
- Deep sleep: the primary partition takes its resets from the Main variant of `por` and `life cycle`, so its CSRs return to their reset values during deep sleep, including [`RECOV_ERR_CODE`](doc/registers.md#recov_err_code) and [`FATAL_ERR_CODE`](doc/registers.md#fatal_err_code).
  Software should read the error codes before entering deep sleep, and should reinitialise the CSRs it uses after returning from it, see the [programmer's guide](doc/programmers_guide.md#deep-sleep).
% else:
- Deep sleep: the reset connections of the primary partition are currently not described for top_${topname}.
% endif
