<%
from ipgen.manager_split import (rstmgr_clocks, rstmgr_out_domains, rstmgr_out_rsts,
                                 rstmgr_routed_roots, rstmgr_routed_rsts, rstmgr_rst_en_routed)
# The same helpers build the structs in rstmgr_pkg.sv, so the fields listed here match them.
split_clks = rstmgr_clocks(clk_freqs, leaf_rsts, rst_ni, aon_clock)
fwd = split_clks.forwarded['secondary']
roots = rstmgr_routed_roots(leaf_rsts)
rst_en = rstmgr_rst_en_routed(output_rsts)
routed = rstmgr_routed_rsts(output_rsts, 'secondary')
ROOT_NAMES = {'por_aon': '`por`', 'lc_src': '`life cycle`', 'sys_src': '`system`'}


def code_list(names):
    names = [f'`{name}`' for name in names]
    return ' and '.join([', '.join(names[:-1]), names[-1]]) if len(names) > 1 else ''.join(names)


def out_fields(part):
    fields = []
    for rst in rstmgr_out_rsts(output_rsts, part):
        names = [rst['name']] + ([rst['name'] + '_shadowed'] if rst['shadowed'] else [])
        fields += [f'rst_{n}_n' for n in names if rstmgr_out_domains(rst, part, n)]
    return fields
%>\
# Hardware Interfaces

${"##"} Parameters

The following table lists the instantiation parameters of `rstmgr`.
Both partitions take them, since both generate leaf resets.

Parameter                   | Default       | Description
----------------------------|---------------|---------------
`SecCheck`                  | 1             | Enables reset consistency checks on the leaf reset.  Each check contains a small FSM.
`SecMaxSyncDelay`           | 2             | The default synchronization delay assumptions used in reset consistency checks.  If a design uses a sync cell with more stages of delay, that value should be supplied.

${"##"} Clocks and Resets

The primary partition:

- `clk_i` and `rst_ni` clock and reset the register interface and the CSRs.
  In top_${topname}, `clk_i` is `${bus_clk}`, and `rst_ni` is the Main variant of `${rst_ni}`.
- `clk_por_i` and `rst_por_ni` are the POR clock and the POR reset, of the crash dump storage.
  In top_${topname}, `clk_por_i` is `${por_clk}`, the same clock as `clk_i`.
- ${code_list([f'clk_{c}_i' for c in split_clks.ports['primary']])} are the clocks of the leaf resets.
  Every clock enters the primary partition only, except the clock from the always-on source, which enters both partitions:
  - The primary partition receives the gated copy.
  - The secondary partition receives the ungated one.
- The primary partition forwards ${code_list(['clk_i', 'clk_por_i'] + [f'clk_{c}_i' for c in fwd])} to the secondary partition, in `intraip_p2s`.

The secondary partition:

- `clk_${aon_clock}_i` is the clock from the always-on source, on which the partition generates the `por` roots.
- `rst_${aon_clock}_ni` completes the partition's primary clocking pair, and is not used.
  The partition's own logic uses these leaf resets that it generates:
  - The Aon variant of the POR, on the POR clock, which resets `RESET_INFO` and the crash dump controls.
  - The Aon variant of `life cycle`, on the bus clock, which resets `RESET_REQ`, the locks of the crash dump controls and the record of `ERR_CODE`.
- The partition gets the bus clock, the POR clock and the clocks of its other leaf resets from the primary partition, in `intraip_p2s`.

The crossings between these clocks use the following synchronization primitives:

- `prim_flop_2sync`
- `prim_mubi4_sync`
- `prim_rst_sync`
- `prim_sync_reqack`

<!-- BEGIN CMDGEN util/regtool.py --interfaces ./hw/top_${topname}/ip_autogen/rstmgr/data/rstmgr.hjson -->
<!-- END CMDGEN -->

${"##"} Signals Between the Partitions

The reset manager has a primary and a secondary partition, connected inside the reset manager by `intraip_s2p`, from the secondary to the primary, and `intraip_p2s`, from the primary to the secondary.
The fields of these bundles, and of the reset outputs, in top_${topname} are as follows.

${"###"} Reset Outputs

| Port               | Fields |
| ------------------ | ------ |
| `resets`           | ${code_list(out_fields('primary'))} |
| `resets_secondary` | ${code_list(out_fields('secondary'))} |

A field that a partition outputs for both power domains is an array, indexed by `DomainAonSel` and `DomainMainSel`.

${"###"} `intraip_s2p`

| Field | Description |
| ----- | ----------- |
% for root, domain in roots:
| `rst_${root}_n_${domain.lower()}` | The ${domain} ${ROOT_NAMES.get(root, f'`{root}`')} root, the parent of leaf resets that the primary partition generates. |
% endfor
| `scanmode`, `scan_rst_n` | The scan mode and the scan reset, which enter the secondary partition only. |
| `reset_req_q` | The software reset request of `RESET_REQ`. |
| `reset_info_q` | The reset reasons of `RESET_INFO`. |
| `alert_regwen_q`, `cpu_regwen_q` | The locks `ALERT_REGWEN` and `CPU_REGWEN`. |
| `alert_info_en_q`, `alert_info_idx_q`, `cpu_info_en_q`, `cpu_info_idx_q` | The `EN` and `INDEX` fields of `ALERT_INFO_CTRL` and `CPU_INFO_CTRL`. |
| `alert_dump_capture`, `cpu_dump_capture` | The captures of the alert and CPU dumps, which the primary partition stores. |
| `reg_intg_err_q`, `cnsty_chk_err_q`, `fsm_err_q` | The record of `ERR_CODE`: the integrity error of the register file, and the consistency and FSM errors of the leaf resets of both partitions. |
% for field, name, domain in rst_en:
| `${field}` | The reset asserted indication of the ${domain} variant of `${name}`. The primary partition outputs it in `rst_en`. |
% endfor

${"###"} `intraip_p2s`

| Field | Description |
| ----- | ----------- |
| `clk` | The bus clock, for the consistency checks of the secondary partition's leaf resets, `RESET_REQ`, the locks of the crash dump controls, and the record of `ERR_CODE`. |
| `clk_por` | The POR clock, for the `life cycle` and `system` roots, `RESET_INFO` and the crash dump controls. |
% for clk in fwd:
| `clk_${clk}` | The clock of leaf resets that the secondary partition generates. |
% endfor
| `reset_req_we`, `reset_req_wd` | A software write to `RESET_REQ`. |
| `por_clr`, `low_power_exit_clr`, `sw_reset_clr`, `hw_req_clr` | The software clears of the reasons of `RESET_INFO`, one for each bit. |
| `alert_regwen_clr`, `cpu_regwen_clr` | A software write of 0 to `ALERT_REGWEN` or `CPU_REGWEN`, which clears it. |
| `alert_info_en_set`, `alert_info_en_clr`, `cpu_info_en_set`, `cpu_info_en_clr` | A software write of 1 or of 0 to the `EN` field of `ALERT_INFO_CTRL` or `CPU_INFO_CTRL`. |
| `alert_info_idx_we`, `alert_info_idx_wd`, `cpu_info_idx_we`, `cpu_info_idx_wd` | A software write to the `INDEX` field of `ALERT_INFO_CTRL` or `CPU_INFO_CTRL`. |
| `reg_intg_err`, `cnsty_chk_err`, `fsm_err` | The errors of the primary partition, for the record of `ERR_CODE`. |
% for field in routed:
| `${field}` | A reset that the primary partition generates and the secondary partition outputs, for a module in Aon. |
% endfor

Where the primary partition is in Main, the clamp of Main must hold each field of `intraip_p2s` at a safe value while Main is powered down.
A safe value writes nothing, records no error, stops each clock and asserts each reset.
