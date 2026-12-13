# Reset Manager HWIP Technical Specification
<!-- BEGIN CMDGEN util/mdbook_regression_links.py --hjson hw/top_${topname}/ip_autogen/rstmgr/data/rstmgr.hjson --top ${topname} -->
<!-- END CMDGEN -->

# Overview

This document describes the functionality of the reset controller and its interaction with the rest of the OpenTitan system.

${"##"} Features

- Stretch incoming POR.
- Cascaded system resets.
- Peripheral system reset requests.
- RISC-V non-debug-module reset support.
- Limited and selective software controlled module reset.
- Reset information register.
- Alert crash dump register.
- CPU crash dump register.
- Reset consistency checks.
- Split into a primary and a secondary partition, which a top can place in different power domains, so that the primary partition can be powered down during deep sleep:
  - The secondary partition:
    - Generates the `por` root of each power domain from its POR.
    - Generates the `life cycle` and `system` roots of each power domain at the power manager's requests.
    - Generates the Aon variants of the leaf resets.
    - Keeps the registers that a deep sleep does not reset: [`RESET_REQ`](doc/registers.md#reset_req), [`RESET_INFO`](doc/registers.md#reset_info), [`ERR_CODE`](doc/registers.md#err_code), and the crash dump controls.
    - Decides when the crash dumps are captured.
  - The primary partition:
    - Generates the Main variants of the leaf resets, including the software-controlled resets.
    - Contains the register file, the crash dump storage and the alert senders.
    - Outputs the reset asserted indications of both partitions.
  - The other CSRs and the crash dumps return to their reset values during deep sleep, see [Integration](#integration).

${"##"} Supported Parameter Sets

The reset manager is generated for each top from its configuration.
Only the configurations of the following tops are supported.
The supported tops have two power domains: Aon, which is always on, and Main, which powers down in a deep sleep.
The rest of the documentation refers to them by these names.

## The rows are written by hand, one for each supported top. Update them with the tops'
## configurations.
| Top                                                                 | Primary partition power domain | Secondary partition power domain | Primary partition resets | Bus and POR clock |
| ------------------------------------------------------------------- | ------------------------------ | -------------------------------- | ------------------------ | ----------------- |
| [Earl Grey](../../../top_earlgrey/ip_autogen/rstmgr/README.md)      | Main                           | Aon                              | Main                     | `io_div4`         |
| [Darjeeling](../../../top_darjeeling/ip_autogen/rstmgr/README.md)   | Aon                            | Aon                              | Main                     | `io`              |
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
  req_list = [req for kind in ('peripheral', 'int', 'debug') for req in reqs.get(kind, [])]
  n_hw = len(req_list)
  params = [
      ('`clk_freqs`', '`clocks.srcs`, `clocks.derived_srcs`',
       ', '.join(f'`{clk}` {fmt_freq(freq)}' for clk, freq in clk_freqs.items()),
       'The clocks of the leaf resets.'),
      ('`aon_clock`', '`clocks.srcs`', f'`{aon_clock}`',
       'The clock from the always-on source, on which the secondary partition generates the `por` roots.'),
      ('`bus_clk`', '`clock_srcs.clk_i` of the reset manager', f'`{bus_clk}`',
       'The clock of the register interface.'),
      ('`por_clk`', '`clock_srcs.clk_por_i` of the reset manager', f'`{por_clk}`',
       'The clock of the `life cycle` and `system` roots, `RESET_INFO` and the crash dumps.'),
      ('`power_domains`', '`power.domains`', code_list(power_domains),
       'The power domains, one variant of a reset each.'),
      ('`reqs`', '`reset_requests`, and the `reset_request_list` of the modules',
       code_list([f"{req['module']}.{req['name']}" for req in req_list]),
       'The hardware reset requests, one `HW_REQ` bit each in `RESET_INFO`.'),
      ('`output_rsts`', '`resets.nodes`', f'{len(output_rsts)} resets',
       'The resets that the reset manager outputs.'),
      ('`leaf_rsts`', '`resets.nodes`', f'{len(leaf_rsts)} resets',
       'The resets that the reset manager generates as leaves.'),
      ('`sw_rsts`', '`resets.nodes` with `sw: true`', code_list(list(sw_rsts)),
       'The software-controlled resets.'),
      ('`rst_ni`', '`reset_connections.rst_ni` of the reset manager', f'`{rst_ni}`',
       'The reset of the register interface.'),
      ('`export_rsts`', '`exported_rsts`', code_list(list(export_rsts)),
       'The resets exported to top-level interfaces.'),
      ('`with_alert_handler`', 'an `alert_handler` module', f"`{'true' if with_alert_handler else 'false'}`",
       'Whether the top has an alert handler, which uses the reset asserted indications.'),
  ]
  locals_ = [
      ('`NumHwResets`', str(n_hw), 'The number of hardware reset requests.'),
      ('`NumSwResets`', str(len(sw_rsts)),
       'The number of software-controlled resets, one control each in [`SW_RST_CTRL_N`](doc/registers.md#sw_rst_ctrl_n).'),
      ('`NumTotalResets`', str(n_hw + 3),
       'The number of reset reasons: POR, low power exit, software reset and the hardware requests.'),
      # RdWidth and IdxWidth are fixed in data/rstmgr.hjson.tpl. Keep these values in step.
      ('`RdWidth`', '32', 'The read width of the crash dumps.'),
      ('`IdxWidth`', '4', 'The index width of the crash dumps.'),
  ]

  def table(head, rows):
      widths = [max(len(r[i]) for r in rows + [head]) for i in range(len(head))]
      line = lambda cells: '| ' + ' | '.join(c.ljust(w) for c, w in zip(cells, widths)) + ' |'
      return '\n'.join([line(head), line(['-' * w for w in widths])] + [line(r) for r in rows])
%>\

The following template parameters define the configuration of the reset manager in top_${topname}.
topgen sets them from the top's configuration, in the keys given.

${table(['Template parameter', 'Set from', top, 'Description'], params)}

The following parameters are defined in `rstmgr_reg_pkg`.
They are defined as local in the reset manager's hjson, `data/rstmgr.hjson`, so they cannot be set at instantiation.
`NumHwResets`, `NumSwResets` and `NumTotalResets` are derived from the template parameters, and `RdWidth` and `IdxWidth` are fixed.

${table(['Parameter', top, 'Description'], locals_)}

Each top's block-level testbench is generated from the same template parameters as its reset manager, so it tests that top's configuration.
The design and verification stages are set in the template, so every top's reset manager shows the same stages.

${"##"} Integration

- Partitions:
  - A top places the primary partition in the power domain given by `domain` on the reset manager's entry in its modules.
  - It places the secondary partition in the power domain given by `domain_secondary`.
  - topgen connects the two partitions through `intraip_s2p` and `intraip_p2s`, see [Signals Between the Partitions](doc/interfaces.md#signals-between-the-partitions).
- Clocks:
  - Every clock except the one from the always-on source enters the primary partition only.
    The secondary partition gets the clocks it uses from the primary partition, in `intraip_p2s`.
  - The secondary partition receives the clock from the always-on source, and the primary partition the gated copy of it.
  - The bus clock and the POR clock must be the same clock, because some signals pass between them without synchronization.
- Clamp: where the primary partition is in Main, the clamp of Main must hold each field of `intraip_p2s` at a safe value while Main is powered down.
  So no software write and no false error reach the secondary partition.
- POR: `por_n` has one bit for each power domain, from the AST.
- Power manager:
  - Its reset requests, `pwr_i`, request the `life cycle` and `system` roots of each power domain and give the cause.
  - The reset manager returns the roots in `pwr_o`.
  - The reset manager sends the power manager the software reset request, `sw_rst_req`.
- Scan: the scan mode and the scan reset enter the secondary partition only, and pass through it to the primary partition, in `intraip_s2p`.
- Deep sleep:
  - The primary partition takes its resets from the Main variant of `por` and `life cycle`.
    So the CSRs that it keeps and the crash dumps return to their reset values during deep sleep.
  - The registers that the secondary partition keeps survive a deep sleep.
  - Software should read the crash dumps before entering deep sleep, and should reinitialise the CSRs it uses after returning from it, see the [programmer's guide](doc/programmers_guide.md#deep-sleep).
