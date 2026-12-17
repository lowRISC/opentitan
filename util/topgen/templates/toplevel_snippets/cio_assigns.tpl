## Copyright lowRISC contributors (OpenTitan project).
## Licensed under the Apache License, Version 2.0, see LICENSE for details.
## SPDX-License-Identifier: Apache-2.0
<%import topgen.lib as lib%>\
<%page args="top, feature_info, cio_info, domain"/>\
% if domain in feature_info["pinmux_domains"]:
<%
  cio_partition = lib.get_pinmux_cio_partition(top, domain)
  ## Returns true if this CIO must be connected to the pinmux partition of this domain.
  def handled_here(sig):
    return lib.get_pinmux_cio_partition(top, sig["domain"]) == cio_partition

  ## Returns the CIO signal name either as local netname (if peripheral in same domain) or with
  ## suffixes for a PD crossing signal.
  def cio_signal(sig, cio_type):
    cross_pd_suffix = "" if sig["domain"] == domain else ("_o" if cio_type == "p2d" else "_i")
    bit_index = f"[{sig['idx']}]" if sig["idx"] != -1 else ""
    return f"cio_{sig['name']}_{cio_type}{cross_pd_suffix}{bit_index}"

  ## Returns the pad to peripheral netname for a CIO connecting to the pinmux partition in this
  ## domain. If it has a follower, it also returns the netname for the follower.
  def p2d_cios(sig):
    ## The CIOs connected here to a muxed input, its own one and the one of its follower.
    sigs = [sig]
    if sig.get("follower"):
      sigs.append({"name": sig["follower"], "domain": sig["follower_domain"], "idx": -1})
    return [cio_signal(s, "p2d") for s in sigs if handled_here(s)]

  ## Returns either the netname or a tie-off value depending on to which pinmux partition this CIO
  ## must connect.
  def d2p_conn(sig, cio_type):
    return cio_signal(sig, cio_type) if sig["type"] != "input" and handled_here(sig) else "1'b0"

  ios = top["pinmux"]["ios"]
  mio_ins = [s for s in ios if s["connection"] == "muxed" and s["type"] in ["input", "inout"]]
  mio_outs = [s for s in ios if s["connection"] == "muxed" and s["type"] in ["output", "inout"]]
  dios = [s for s in ios if s["connection"] != "muxed"]
  unused_mio_ins = [s for s in mio_ins if not p2d_cios(s)]
%>\
  // Pinmux connections
  // All muxed inputs
  % for sig in mio_ins:
    % for cio in p2d_cios(sig):
  assign ${cio} = mio_to_periph[${lib.get_io_enum_literal(sig, 'mio_in')}];
    % endfor
  % endfor
  % if unused_mio_ins:
  logic unused_mio_to_periph;
  assign unused_mio_to_periph = ^{
    % for sig in unused_mio_ins:
    mio_to_periph[${lib.get_io_enum_literal(sig, 'mio_in')}]${"" if loop.last else ","}
    % endfor
  };
  % endif

  // All muxed outputs
  % for sig in mio_outs:
  assign periph_to_mio[${lib.get_io_enum_literal(sig, 'mio_out')}] = ${d2p_conn(sig, "d2p")};
  % endfor

  // All muxed output enables
  % for sig in mio_outs:
  assign periph_to_mio_oe[${lib.get_io_enum_literal(sig, 'mio_out')}] = ${d2p_conn(sig, "en_d2p")};
  % endfor

  // All dedicated inputs
  logic [${cio_info["num_dio_total"]-1}:0] unused_dio_to_periph;
  assign unused_dio_to_periph = dio_to_periph;
  % for sig in dios:
    % if sig["type"] in ["input", "inout"] and handled_here(sig):
  assign ${cio_signal(sig, "p2d")} = dio_to_periph[${lib.get_io_enum_literal(sig, 'dio')}];
    % endif
  % endfor

  // All dedicated outputs
  % for sig in dios:
  assign periph_to_dio[${lib.get_io_enum_literal(sig, 'dio')}] = ${d2p_conn(sig, "d2p")};
  % endfor

  // All dedicated output enables
  % for sig in dios:
  assign periph_to_dio_oe[${lib.get_io_enum_literal(sig, 'dio')}] = ${d2p_conn(sig, "en_d2p")};
  % endfor
% endif\
