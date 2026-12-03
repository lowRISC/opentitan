## Copyright lowRISC contributors (OpenTitan project).
## Licensed under the Apache License, Version 2.0, see LICENSE for details.
## SPDX-License-Identifier: Apache-2.0
<%import topgen.lib as lib%>\
<%from collections import defaultdict%>\
<%from topgen.merge import is_unmanaged_reset%>\
<%from topgen.merge import alert_handler_signals%>\
<%page args="top, feature_info, domain"/>\
<%
## The CIOs of a power domain without a pinmux partition cross the power domains to the primary
## pinmux partition.
if domain in feature_info["pinmux_domains"]:
  cio_suffix_o, cio_suffix_i = ("", "")
else:
  cio_suffix_o, cio_suffix_i = ("_o", "_i")
%>\
  // Instantiation of IPs
<% outgoing_interrupt_idx = defaultdict(int) %>\
% for m in lib.get_all_modules(top, domain=domain):
<%
if not lib.is_inst(m):
  continue

block = name_to_block[m['type']]

%>\
% for partition in lib.get_module_partitions(m, domain):
<%
clock_connections = m[lib.partition_key("clock_connections", partition)]
reset_connections = m[lib.partition_key("reset_connections", partition)]

mod_type = lib.instance_name_for_partition(m["type"], m, partition)
inst_name = lib.instance_name_for_partition(m["name"], m, partition)

inouts, inputs, outputs = block.xputs_for(partition)
interrupts = block.interrupts_for(partition)
inter_signals = [s for s in m.get("inter_signal_list", [])
                 if s.get("partition", lib.PART_PRIMARY) == partition]

port_list = inputs + outputs + inouts
max_sigwidth = max(len(x.name) for x in port_list) if port_list else 0
max_intrwidth = (max(len(x.name) for x in interrupts)
                 if interrupts else 0)

alert_info = top["alert_connections"].get(lib.alert_conn_key(m["name"], partition), {})
has_params, param_items = lib.get_params(top, m, partition)

## Scan / DFT ports are emitted for one partition of a split IP only, the one that the IP names in
## scan_partition (the primary partition by default).
has_scan = (block.scan or block.scan_reset or block.scan_en) and partition == block.scan_partition
scan_src_is_local = feature_info["dft_source_in_domain"][domain]
has_interrupts = len(interrupts) > 0
has_cio_inputs = len(inputs + inouts) > 0
has_cio_outputs = len(outputs + inouts) > 0

## The inter-module signal loop normally emits the comma-less last port. A split IP's secondary
## partition may have neither, so find the earlier section that holds the last port and drop its
## trailing comma. last_section is None for every non-split instance, so their output is unchanged.
emits_terminator = bool(inter_signals) or m.get("template_type") in ["rv_plic", "pinmux", "alert_handler"]
if emits_terminator:
  last_section = None
elif has_cio_outputs:
  last_section = "cio_out"
elif has_cio_inputs:
  last_section = "cio_in"
elif alert_info:
  last_section = "alert"
elif has_interrupts:
  last_section = "intr"
else:
  last_section = "reset"
%>\
  % if has_params:
  ${mod_type} #(
    % if partition == lib.PART_PRIMARY:
<%include file="/toplevel_snippets/racl_parameters.tpl" args="module=m, top=top, block=block"/>\
    % endif
    % for param_name, param_value in param_items:
    ${param_name}(${param_value})${"," if not loop.last else ""}
    % endfor
  ) u_${inst_name} (
  % else:
  ${mod_type} u_${inst_name} (
  % endif
    // Clock and reset connections
  % for k, v in clock_connections.items():
    .${k}(${v}),
  % endfor
  % for port, reset in reset_connections.items():
<%
    is_shadowed_port = lib.is_shadowed_port(block, port)
    unmanaged_reset = is_unmanaged_reset(top, reset['name'])
    reset_port = lib.get_reset_path(top, reset, domain, False, unmanaged_reset)
%>\
  % if is_shadowed_port:
    .${lib.shadow_name(port)}(${lib.get_reset_path(top, reset, domain, True, unmanaged_reset)}),
  % endif
    .${port}(${reset_port})${"" if (last_section == "reset" and loop.last) else ","}
  % endfor

% if has_scan:
    // DFT/scan connections
  % if block.scan:
    ${".scanmode_i(scanmode_o)," if scan_src_is_local else ".scanmode_i,"}
  % endif
  % if block.scan_reset:
    ${".scan_rst_ni(scan_rst_n_o)," if scan_src_is_local else ".scan_rst_ni,"}
  % endif
  % if block.scan_en:
    ${".scan_en_i(scan_en_o)," if scan_src_is_local else ".scan_en_i,"}
  % endif

% endif\

% if has_interrupts:
    // Interrupts
  % for intr in interrupts:
    % if "outgoing_interrupt" in m:
<%
      intr_group = m["outgoing_interrupt"]
      intr_idx = outgoing_interrupt_idx[intr_group]
      intr_slice = str(intr_idx + intr.bits.width() - 1) + ":" + str(intr_idx)
      outgoing_interrupt_idx[intr_group] += intr.bits.width()
%>\
    // External interrupt group "${intr_group}" [${intr_slice}]: ${intr.name}
    .${lib.ljust("intr_"+intr.name+"_o",max_intrwidth+7)}(outgoing_interrupt_${intr_group}_o[${intr_slice}])${"" if (last_section == "intr" and loop.last) else ","}
    % else:
    .${lib.ljust("intr_"+intr.name+"_o",max_intrwidth+7)}(intr_${m["name"]}_${intr.name})${"" if (last_section == "intr" and loop.last) else ","}
    % endif
  % endfor

% endif\

% if alert_info:
    % for comment in alert_info["comments"]:
    // ${comment}
    % endfor
    .alert_tx_o(${alert_info["tx_expr"]}),
    .alert_rx_i(${alert_info["rx_expr"]})${"" if last_section == "alert" else ","}
% endif\

% if partition == lib.PART_PRIMARY:
<%include file="/toplevel_snippets/racl_signals.tpl" args="module=m, top=top, block=block"/>\
% endif

% if has_cio_inputs:
    // CIO inputs
  % for p_in in inputs + inouts:
    .${lib.ljust("cio_"+p_in.name+"_i",max_sigwidth+9)}(cio_${m["name"]}_${p_in.name}_p2d${cio_suffix_i})${"" if (last_section == "cio_in" and loop.last) else ","}
  % endfor

% endif\

% if has_cio_outputs:
    // CIO outputs
  % for p_out in outputs + inouts:
    .${lib.ljust("cio_"+p_out.name+"_o",   max_sigwidth+9)}(cio_${m["name"]}_${p_out.name}_d2p${cio_suffix_o}),
    .${lib.ljust("cio_"+p_out.name+"_en_o",max_sigwidth+9)}(cio_${m["name"]}_${p_out.name}_en_d2p${cio_suffix_o})${"" if (last_section == "cio_out" and loop.last) else ","}
  % endfor

% endif\

% if inter_signals:
    // Inter-module signals
  % for sig in inter_signals:
<%
if m.get("template_type") in ["rv_plic", "pinmux", "alert_handler"]:
  term = ","
elif loop.last:
  term = ""
else:
  term = ","
%>\
    ## TODO: handle below condition in lib.py
    % if sig['type'] == "req_rsp":
    .${lib.im_portname(sig,"req")}(${lib.im_netname(sig, "req")}),
    .${lib.im_portname(sig,"rsp")}(${lib.im_netname(sig, "rsp")})${term}
    % elif sig['type'] == "io":
    .${lib.im_portname(sig,"io")}(${lib.im_netname(sig, "io")})${term}
    % elif sig['type'] == "uni":
    .${lib.im_portname(sig)}(${lib.im_netname(sig)})${term}
    % endif
  % endfor
% endif\

% if m.get("template_type") == "rv_plic":
<% prefix = m["name"] + "_" if len(top["plic_info"]) > 1 else "" %>

    // Interrupt source vector
    .intr_src_i(${prefix}intr_vector)
% elif m.get("template_type") == "pinmux":
<%
  ## The partition handling the CIOs of this domain connects to the CIO vectors. If both pinmux
  ## partitions reside in the same domain, all CIOs connect to the primary partition. The secondary
  ## partition is tied off in this case.
  is_pinmux_primary = partition == lib.PART_PRIMARY
  pinmux_connects_cios = lib.get_pinmux_cio_partition(top, domain) == partition
  def periph_conn(cio, tie_off):
    return cio if pinmux_connects_cios else tie_off
%>\

    .periph_to_mio_i   (${periph_conn("mio_d2p", "'0")}),
    .periph_to_mio_oe_i(${periph_conn("mio_en_d2p", "'0")}),
    .mio_to_periph_o   (${periph_conn("mio_p2d", "")}),
  % if is_pinmux_primary:

    .mio_attr_o,
    .mio_out_o,
    .mio_oe_o,
    .mio_in_i,
  % endif

    .periph_to_dio_i   (${periph_conn("dio_d2p", "'0")}),
    .periph_to_dio_oe_i(${periph_conn("dio_en_d2p", "'0")}),
    .dio_to_periph_o   (${periph_conn("dio_p2d", "")})${"," if is_pinmux_primary else ""}
  % if is_pinmux_primary:

    .dio_attr_o,
    .dio_out_o,
    .dio_oe_o,
    .dio_in_i
  % endif
% elif m.get("template_type") == "alert_handler":
<% alert_tx, alert_rx = alert_handler_signals(m["type"]) %>\

    // Alert signals
    .alert_rx_o(${alert_rx}),
    .alert_tx_i(${alert_tx}),

    // Reset and clock gating indications for each low power group
    .lpg_cg_en_i (lpg_cg_en ),
    .lpg_rst_en_i(lpg_rst_en)
% endif
  );

% endfor
% endfor
