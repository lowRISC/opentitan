<%
from ipgen.manager_split import (clkmgr_out_clks, clkmgr_generated_clks, clkmgr_routed_nets,
                                 clkmgr_split_srcs)
# The same helpers build the structs in clkmgr_pkg.sv, so the fields listed here match them.
primary_srcs, aon_src = clkmgr_split_srcs(src_clks)
aon = aon_src['name']
generated = {part: clkmgr_generated_clks(typed_clocks, src_clks, part)
             for part in ('primary', 'secondary')}
outputs = {part: clkmgr_out_clks(typed_clocks, part) for part in ('primary', 'secondary')}
p2s_nets = clkmgr_routed_nets(typed_clocks, src_clks, 'secondary')
s2p_cg_en = [clk for clk in generated['secondary'] if clk not in outputs['primary']]

def code_list(names):
    names = [f'`{name}`' for name in names]
    return ' and '.join([', '.join(names[:-1]), names[-1]]) if len(names) > 1 else ''.join(names)
%>\
# Hardware Interfaces

<%
  # These lists follow the clocking in clkmgr.hjson.tpl. Keep the two in step.
  src_names = [src['name'] for src in primary_srcs]
  derived_names = list(derived_clks)
  root_resets = [f'rst_root_{clk}_ni' for family in parent_child_clks.values() for clk in family]
  derived_srcs = list(dict.fromkeys(clk['src']['name'] for clk in derived_clks.values()))
  # The hand-written descriptions of the connections in a top cover Earl Grey and Darjeeling only.
  documented = topname in ('earlgrey', 'darjeeling')
%>\
${"##"} Clocks and Resets

The primary partition:

- `clk_i`, `rst_ni` and `rst_shadowed_ni` clock and reset the register interface and the CSRs.
  In top_${topname}, `clk_i` is `${primary_clk}`.
- ${code_list([f'clk_{n}_i' for n in src_names])} ${'are the source clocks' if len(src_names) > 1 else 'is the source clock'} from the AST.
% if documented:
  ${code_list([f'rst_{n}_ni' for n in src_names + derived_names])} are the `life cycle` resets of the logic on each clock.
% else:
  ${code_list([f'rst_{n}_ni' for n in src_names + derived_names])} are the resets of the logic on each clock.
  Their connections are currently not described for top_${topname}.
% endif
- ${code_list(root_resets)} are the root (`por`) resets of the root gates${' and dividers' if derived_clks else ''}.
- `rst_root_ni` is the root (`por`) reset of the status of the root gates, on `clk_i`.
- `rst_${aon}_ni` is the reset of the measurements' reference logic, on the clock from the always-on source.
% if derived_clks:
- ${code_list(derived_names)} ${'are' if len(derived_names) > 1 else 'is'} derived inside the clock manager, by dividing ${code_list(derived_srcs)}, so ${'they have' if len(derived_names) > 1 else 'it has'} resets but no clock port.
  The interface list below shows ${code_list([f'clk_{n}_i' for n in derived_names])}, but ${'they are' if len(derived_names) > 1 else 'it is'} not a port.
% endif

The secondary partition:

- `clk_${aon}_i` and `rst_${aon}_ni` are the clock from the always-on source and its reset.
  The partition has no state: its one synchronizer, the `prim_mubi4_sync` of the scan mode, has `AsyncOn(0)`, so it has no flops.
  Its reset is used only by its assertions.

The crossings between these clocks use the following synchronization primitives:

- `prim_flop_2sync`
- `prim_mubi4_sync`
% if ext_clk_bypass:
- `prim_lc_sync`
% endif
- `prim_pulse_sync`
- `prim_sync_reqack`
- `prim_reg_cdc`
- `prim_clock_gating_sync`

<!-- BEGIN CMDGEN util/regtool.py --interfaces ./hw/top_${topname}/ip_autogen/clkmgr/data/clkmgr.hjson -->
<!-- END CMDGEN -->

${"##"} Signals Between the Partitions

The clock manager has a primary and a secondary partition, connected inside the clock manager by `intraip_s2p`, from the secondary to the primary, and `intraip_p2s`, from the primary to the secondary.
The fields of these bundles, and of the clock outputs, in top_${topname} are as follows.

${"###"} Clock Outputs

| Port               | Fields |
| ------------------ | ------ |
| `clocks`           | ${code_list(outputs['primary'])} |
| `clocks_secondary` | ${code_list(outputs['secondary'])} |

Each field of `cg_en` is the clock gating indication of one of these clocks, named after the clock without `clk_`.

${"###"} `intraip_s2p`

| Field | Description |
| ----- | ----------- |
| `scanmode` | The scan mode, which enters the secondary partition only and passes through it unchanged to the primary partition. |
| `clk_${aon}` | The clock from the always-on source, gated. It stops while the Main power domain is powered down. |
% for clk in s2p_cg_en:
| `cg_en_${clk.split('clk_')[-1]}` | The clock gating indication of `${clk}`, which the secondary partition generates. The primary partition outputs it in `cg_en`. |
% endfor
% for root in parent_child_clks:
| `${root}_ip_clk_en` | The power manager's clock enable request for the ${root} source clock. |
% endfor

${"###"} `intraip_p2s`

| Field | Description |
| ----- | ----------- |
% for net, info in p2s_nets.items():
| `${net}` | Used in the Aon power domain as ${code_list(info['clocks'])}. |
% endfor
% for root in parent_child_clks:
| `${root}_status` | The status of the ${root} root gate, for the power manager. |
% endfor
