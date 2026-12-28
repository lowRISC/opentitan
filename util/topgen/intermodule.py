# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

import logging as log
import re
from collections import OrderedDict
from enum import Enum
from typing import Dict, List, Optional, Tuple

from reggen.ip_block import IpBlock
from reggen.inter_signal import InterSignal
from reggen.params import Parameter
from reggen.lib import PART_PRIMARY
from reggen.validate import check_int
from topgen import lib
from topgen.clocks import ModuleClockRef

IM_TYPES = ['uni', 'req_rsp', 'io']
IM_ACTS = ['req', 'rsp', 'rcv', 'none']
IM_VALID_TYPEACT = {
    'uni': ['req', 'rcv'],
    'req_rsp': ['req', 'rsp'],
    'io': ['none']
}
IM_CONN_TYPE = ['1-to-1', '1-to-N', 'broadcast']


class ImType(Enum):
    Uni = 1
    ReqRsp = 2


class ImAct(Enum):
    Req = 1
    Rsp = 2
    Rcv = 3


class ImConn(Enum):
    OneToOne = 1  # req <-> {rsp,rcv} with same width
    OneToN = 2  # req width N <-> N x {rsp,rcv}s width 1
    Broadcast = 3  # req width 1 <-> N x rcvs width 1


def intersignal_format(req: Dict) -> str:
    """Determine the signal format of the inter-module connections

    @param[req] Request struct. It has instance name, package format
                and etc.
    """

    # TODO: Handle array signal
    result = "{req}_{struct}".format(req=req["inst_name"], struct=req["name"])

    # check signal length if exceeds 100

    # 7 : space + .
    # 3 : _{i|o}(
    # 6 : _{req|rsp}),
    req_length = 7 + len(req["name"]) + 3 + len(result) + 6

    if req_length > 100:
        logmsg = "signal {0} length cannot be greater than 100"
        log.warning(logmsg.format(result))
        log.warning("Please consider shorten the instance name")
    return result


def get_suffixes(ims: OrderedDict, for_type_def: bool = True) -> Tuple[str, str]:
    """Get suffixes of the struct.

    TL-UL struct uses `h2d`, `d2h` suffixes for req, rsp pair.
    Simply return empty string for non-req_rsp type
    """
    if ims["type"] != "req_rsp":
        return ("", "")

    if ims["package"] == "tlul_pkg" and ims["struct"] == "tl":
        return ("_h2d", "_d2h") if for_type_def else ("_req", "_rsp")

    return ("_req", "_rsp")


def add_intermodule_connection(obj: OrderedDict, req_m: str, req_s: str,
                               rsp_m: str, rsp_s: str):
    """Add if doesn't exist the connection

    Add a connection into obj['inter_module']['connect'] dictionary if doesn't exist.

    Parameters:
        obj:   Top dictionary object
        req_m: Requester module name
        req_s: Requester signal name
        rsp_m: Responder module name
        rsp_s: Responder signal name

    Returns:
        No return type for this function
    """
    req_key = "{}.{}".format(req_m, req_s)
    rsp_key = "{}.{}".format(rsp_m, rsp_s)

    connect = obj["inter_module"]["connect"]
    if req_key in connect:
        # check if rsp has data
        if rsp_key in connect[req_key]:
            return
        connect[req_key].append(rsp_key)
        return

    # req_key is not in connect:
    # check if rsp_key
    if rsp_key in connect:
        # check if rsp has data
        if req_key in connect[rsp_key]:
            return
        connect[rsp_key].append(req_key)
        return

    # Add new key and connect
    connect[req_key] = [rsp_key]


def autoconnect_xbar(topcfg: OrderedDict, name_to_block: Dict[str, IpBlock],
                     xbar: OrderedDict) -> None:
    # The crossbar is connecting to modules in topcfg, plus
    # possible external connections. Make indices for the modules and memories
    # for quick lookup and add some assertions to make sure no name appears in
    # multiple places.
    name_to_module = {}
    for mod in topcfg['module']:
        assert mod['name'] not in name_to_module
        if lib.is_inst(mod):
            name_to_module[mod['name']] = mod

    external_names = (set(topcfg['inter_module']['top']) |
                      set(topcfg["inter_module"]["external"].keys()))

    ports = [x for x in xbar["nodes"] if x["type"] in ["host", "device"]]
    for port in ports:
        # Here, we expect port_name to either be a single identifier (in which
        # case, it's taken as the name of some module) to be a dotted
        # pair MOD.INAME where MOD is the name of some module and INAME is the
        # associated interface name.
        name_parts = port['name'].split('.', 1)
        port_base = name_parts[0]
        port_iname = name_parts[1] if len(name_parts) > 1 else None
        esc_name = port['name'].replace('.', '__')

        if port["xbar"]:
            if port_iname is not None:
                log.error('A crossbar connection may not have a target of the '
                          f'form MOD.INAME (saw {port["name"]})')
                continue

            if port["type"] == "host":
                # Skip as device will add connection
                continue

            # Device port adds signal
            add_intermodule_connection(obj=topcfg,
                                       req_m=xbar["name"],
                                       req_s="tl_" + esc_name,
                                       rsp_m=esc_name,
                                       rsp_s="tl_" + xbar["name"])
            continue  # xbar port case

        port_mod = name_to_module.get(port_base)

        if not port_mod:
            # if not in module, should exist in top or ext field
            module_key = "{}.tl_{}".format(xbar["name"], esc_name)
            if module_key not in external_names:
                log.error("Inter-module key {} cannot be found in module, "
                          "memory, top, or external lists.".format(module_key))
            # FIXME is there no check here on the type of signal?
            continue

        is_host = port['type'] == 'host'

        # If the hit is a module, it originally came from reggen (via
        # merge.py's amend_ip() function). In this case, we should have a
        # BusInterfaces object as well as a list of InterSignal objects.
        #
        # If not, this is a memory that will just have a dictionary of inter
        # signals.
        block = name_to_block[port_mod['type']]
        try:
            sig_name = block.bus_interfaces.find_port_name(
                is_host, port_iname)
        except KeyError:
            log.error(
                'Cannot make {} connection for {!r}: the base of the '
                'target module has no matching bus interface.'.format(
                    'host' if is_host else 'device', port['name']))
            continue

        if is_host:
            add_intermodule_connection(obj=topcfg,
                                       req_m=xbar["name"],
                                       req_s="tl_" + esc_name,
                                       rsp_m=port_base,
                                       rsp_s=sig_name)
        else:
            add_intermodule_connection(obj=topcfg,
                                       req_m=port_base,
                                       req_s=sig_name,
                                       rsp_m=xbar["name"],
                                       rsp_s="tl_" + esc_name)


def autoconnect_intra_ip(topcfg: OrderedDict):
    """Auto-connect the intra-IP (inter-partition) signals of split IPs.

    Inter-module signals of a split IP are unique per partition rather than per
    IP. To have unique names, we name the signals: "<inst>.<sig>.<partition>".
    """
    for module in topcfg["module"]:
        if not module.get("is_split_ip"):
            continue

        # Group this IP's inter-module signals by name.
        by_name = OrderedDict()
        for sig in module.get("inter_signal_list", []):
            by_name.setdefault(sig["name"], []).append(sig)

        for name, entries in by_name.items():
            # A driver is the requesting end (act "req"). The receiving end is
            # "rcv" for a uni signal and "rsp" for a req_rsp signal.
            drivers = [e for e in entries if e.get("act") == "req"]
            receivers = [e for e in entries if e.get("act") in ("rcv", "rsp")]
            for drv in drivers:
                drv_partition = drv.get("partition", PART_PRIMARY)
                for rcv in receivers:
                    rcv_partition = rcv.get("partition", PART_PRIMARY)
                    add_intermodule_connection(obj=topcfg,
                                               req_m=module["name"],
                                               req_s=f"{name}.{drv_partition}",
                                               rsp_m=module["name"],
                                               rsp_s=f"{name}.{rcv_partition}")


def autoconnect(topcfg: OrderedDict, name_to_block: Dict[str, IpBlock]):
    """Matching the connection based on the naming rule
    between {memory, module} <-> Xbar as well as intra IP connections for split
    IPs.
    """

    # Auto connect the intra-IP inter-partition signals of split IPs
    autoconnect_intra_ip(topcfg)

    # Add xbar connection to the modules, memories
    for xbar in topcfg["xbar"]:
        autoconnect_xbar(topcfg, name_to_block, xbar)

    # Auto connect RACL subscribing IPs to the associated racl_ctrl IP
    if 'racl' in topcfg:
        # Find the RACL control of the defined group. This currently only works for the default
        # RACL ctrl module when there is a single instance. This limitation currently comes from
        # ipgen and is tracked in #25673
        racl_ctrl = lib.find_module(topcfg['module'], 'racl_ctrl')
        if not racl_ctrl:
            raise ValueError('No RACL Control module found')

        # Determine all subscribing RACL modules
        for m in topcfg['module']:
            for racl_group in m.get('racl_mappings', {}).keys():
                add_intermodule_connection(obj=topcfg,
                                           req_m=racl_ctrl['name'],
                                           req_s="racl_policies",
                                           rsp_m=m['name'],
                                           rsp_s="racl_policies")
                add_intermodule_connection(obj=topcfg,
                                           req_m=racl_ctrl['name'],
                                           req_s="racl_error",
                                           rsp_m=m['name'],
                                           rsp_s="racl_error")


def _get_default_name(sig, suffix):
    """Generate default for a net if one does not already exist.
    """

    # The else case covers the scenario where neither package nor default is provided.
    # Specifically, the interface is 'logic' and has no default value.
    # In this situation, just return 0's
    if sig.get("default"):
        return sig['default']
    elif sig['package']:
        scalar = "{}::{}_DEFAULT".format(sig['package'],
                                         (sig["struct"] + suffix).upper())
        return _array_wrap_default(scalar, sig["width"])
    else:
        if sig["struct"] in ["logic", ""] and sig["width"] == 1:
            return "1'b0"
        else:
            return "'0"


def _array_wrap_default(scalar: str, width) -> str:
    """Replicate a scalar default across an array-typed signal (parametrized width,
    or an integer width > 1). Scalar signals (integer width == 1) are returned
    unchanged, and so are fill literals, which fit any width.

    This avoids '{default: ...} assignment patterns, which some tools reject in
    port connections.
    """
    if (isinstance(width, int) and width == 1) or scalar in ("'0", "'1"):
        return scalar
    if isinstance(width, Parameter):
        count = width.name_top
    elif isinstance(width, int):
        count = str(width)
    else:
        raise ValueError(f"Cannot replicate {scalar} over a width of {width!r}")
    # Do not replicate a default twice.
    if scalar.startswith(f"{{{count}{{"):
        return scalar
    return f"{{{count}{{{scalar}}}}}"


def _make_req_rsp(signal: OrderedDict, default_val: str) -> Tuple[OrderedDict, OrderedDict]:
    req_suffix, rsp_suffix = get_suffixes(signal)
    if default_val:
        (req_default, rsp_default) = (default_val, default_val)
    else:
        req_default = _get_default_name(signal, req_suffix)
        rsp_default = _get_default_name(signal, rsp_suffix)

    signal_rsp = signal.copy()
    signal["struct"] += req_suffix
    signal["default"] = req_default
    signal["signame"] += "_req"
    signal["suffix"] = "req"
    signal_rsp["struct"] += rsp_suffix
    signal_rsp["default"] = rsp_default
    signal_rsp["signame"] += "_rsp"
    signal_rsp["suffix"] = "rsp"

    return (signal, signal_rsp)


def get_signame_chip(topcfg: Dict, sig: OrderedDict, port: str, reqrsp: str = "req",
                     inter_pd: bool = False):
    # Determine all possible suffixes and stub strings
    type_req_suffix, type_rsp_suffix = get_suffixes(sig, True)
    sig_req_suffix, sig_rsp_suffix = get_suffixes(sig, False)
    type_reqrsp_suffix = type_req_suffix if (reqrsp == "req") else type_rsp_suffix
    sig_reqrsp_suffix = sig_req_suffix if (reqrsp == "req") else sig_rsp_suffix

    if sig["type"] == "req_rsp":
        # Output if both are either "req" or "rsp"
        if sig["act"] == reqrsp:
            dir_suffix = "_o"
            direction = "out"
        else:
            dir_suffix = "_i"
            direction = "in"
    elif sig["type"] == "io":
        dir_suffix = "_io"
        direction = "inout"
    elif sig["type"] == "uni":
        if sig["act"] == "req":
            dir_suffix = "_o"
            direction = "out"
        else:
            dir_suffix = "_i"
            direction = "in"
    else:
        raise ValueError(f"Unknown signal type: {sig['type']}")

    # Stub/tieoff string. For outputs: Simply leave open
    if direction == "out":
        stub_str = ""
    else:
        stub_str = _get_default_name(sig, type_reqrsp_suffix)

    # Check if a chip-level signal name is specified, otherwise infer it from port name
    sig_name = port if port != "" else intersignal_format(sig)
    sig_name_chip_stem = sig_name

    # Determine physical power domain
    module = lib.get_module_by_name(topcfg, sig['inst_name'], True)
    assert module is not None, f"Module {sig['inst_name']} associated with signal" \
                               f"{sig['name']} not found in topcfg."
    domain = lib.get_domain_of_signal(module, sig)
    assert domain is not None, f"Module {sig['inst_name']} has no power domain attribute."

    # Make sure to provide a value for the `netname` key
    netname = sig.get("top_signame", sig_name)

    # Add all suffixes to the signal (port) name
    sig_name_full = sig_name + sig_reqrsp_suffix + dir_suffix

    # Construct chiplevel signal name dict; overwrite sig_name_chip on stubbed signals
    sig_name_chip = {}
    port_name = sig["inst_name"] + '.' + sig["name"]
    for tgt in topcfg["targets"]:
        # Use stem + reqrsp-suffix if target does not do any chip-level modifications
        sig_name_chip[tgt["name"]] = sig_name_chip_stem + sig_reqrsp_suffix
        # Check if current target wants to do any modifications
        if "chiplevel" in tgt and port_name in tgt["chiplevel"]["port_overrides"]:
            # Tieoff, override connection name, or feedthrough
            p_ovrd = tgt["chiplevel"]["port_overrides"][port_name]
            # Tieoff logic: Unconnected = 'True' uses infered value for inputs
            if "unused" in p_ovrd:
                if p_ovrd["unused"] is True and "tie_value" in p_ovrd:
                    # Use manual override value, if applicable
                    if sig["type"] == "uni" and sig["act"] == "req":
                        sig_name_chip[tgt["name"]] = ""
                        log.warning("tie_value {} specified for output {} in target {}. "
                                    "Override values do not apply to outputs.".format(
                                        p_ovrd["tie_value"], port_name, tgt["name"]))
                    elif sig["type"] == "req_rsp" and sig["act"] == reqrsp:
                        # Output part of req_rsp signals, prevent using manual override
                        sig_name_chip[tgt["name"]] = ""
                    else:
                        # Legit use case for manual override in all remaining cases
                        sig_name_chip[tgt["name"]] = p_ovrd["tie_value"]
                elif p_ovrd["unused"] is True:
                    sig_name_chip[tgt["name"]] = stub_str
                else:
                    log.warning("unused: {} specified for {} in target {}, which has no "
                                "effect".format(p_ovrd["unused"], port_name, tgt["name"]))
            elif "signal" in p_ovrd:
                sig_name_chip[tgt["name"]] = p_ovrd["signal"] + sig_reqrsp_suffix

            if "feedthrough" in p_ovrd:
                # Simply add the direction suffix for feedthrough
                sig_name_chip[tgt["name"]] += dir_suffix

    # Return the ready-to-add dict and the signal (port) name
    return (OrderedDict([('package', sig["package"]),
                         ('struct', sig["struct"] + type_reqrsp_suffix),
                         ('domain', domain),
                         ('inter_pd', inter_pd),
                         ('signame', sig_name_full),
                         ('signame_chip', sig_name_chip),
                         ('width', sig["width"]),
                         ('type', sig["type"]),
                         ('default', sig["default"]),
                         ('direction', direction),
                         ('conn_type', sig["conn_type"]),
                         ('index', sig["index"]),
                         ('netname', netname + type_reqrsp_suffix)]),
            sig_name)


def handle_multi_pd_intersig(topcfg, definitions, package,
                             lhs_struct, lhs_pd,
                             rhs_structs, rhs_pds):

    # Inter-power-domain dictionary and signal list
    topcfg.setdefault("inter_pd", {})
    topcfg["inter_pd"].setdefault("definitions", [])
    # List of "external" signals of toplevel (ports)
    topcfg["inter_signal"].setdefault("external", [])

    # Create a blueprint for signal definition
    definition = OrderedDict([('package', package),
                              ('struct', lhs_struct["struct"]),
                              ('domain', lhs_pd),
                              ('signame', lhs_struct["top_signame"]),
                              ('width', lhs_struct["width"]),
                              ('type', lhs_struct["type"]),
                              ('end_idx', lhs_struct["end_idx"]),
                              ('act', lhs_struct["act"]),
                              ('suffix', "")])

    # "Main" chiplevel signal

    # Determine cumulative width of all rhs signals in foreign PDs
    # Note: This assumes that the width of all rhs signals is 1. Apart from calculating
    # the total rhs width in check_intermodule() correctly, we do not seem to support
    # this anywhere. For example, lib.index() always returns [i], and never [i+width-1:i].
    # Therefore, check that this condition holds.
    for r in rhs_structs:
        if r['width'] != 1:
            log.error(f"Signal {r['name']} of module {r['inst_name']} is an rhs signal for"
                      f"an intermodule connection, but not of width one (actual: {r['width']})."
                      f"This is currently not supported.")
    width_rhs_sigs = len([r for r in rhs_structs if r['domain'] != lhs_pd])

    # Create definition info
    chiplevel_def = definition.copy()
    chiplevel_def["domain"] = "chip"
    # Subtract lhs signal width on non-broadcast signal
    if lhs_struct['top_type'] != "broadcast":
        # Chiplevel signal must be wide enough to accomodate all rhs signals
        chiplevel_def["width"] = width_rhs_sigs

    # req_rsp requires two definitions, suffixes and defaults
    if lhs_struct["type"] == "req_rsp":
        (chiplevel_def, chiplevel_def_rsp) = _make_req_rsp(chiplevel_def,
                                                           lhs_struct.get("default"))
    else:
        chiplevel_def["default"] = _get_default_name(lhs_struct, "")

    topcfg['inter_pd']['definitions'].append(chiplevel_def)
    if lhs_struct["type"] == "req_rsp":
        topcfg['inter_pd']['definitions'].append(chiplevel_def_rsp)

    # We always need a port in the lhs domain in order to connect to the rhs PD(s)
    lhs_struct["external"] = True

    # Check if a manual port of the LHS signals was specified in the top.hjson
    # In this case, we must create a signal definition in the lhs domain, and
    # then connect both the manual port and the inter-pd port to this signal.
    lhs_manual_port = f"{lhs_struct['inst_name']}.{lhs_struct['name']}" \
        in topcfg["inter_module"]["external"]

    # Check if the lhs signal has unused entries
    lhs_tieoff = lhs_struct['top_type'] == "partial-one-to-N"

    # Create local signal(s) and connections in the lhs domain, if required
    # 1) The lhs signal does not only connect to foreign PD(s), but also to the lhs PD
    # 2) Multiple ports in the lhs domain for the same signal, see comment above
    # 3) partial-one-to-N type and all rhs signals are in foreign PDs (so 1) does not apply)
    if lhs_pd in rhs_pds or lhs_manual_port or lhs_tieoff:
        # Mark this as connect type
        lhs_struct['conn_type'] = True

        # Create signal(s) in lhs domain
        lhs_pd_def = definition.copy()
        lhs_pd_def["act"] = lhs_struct["act"]
        lhs_pd_def["domain"] = lhs_pd

        # req_rsp requires two definitions, suffixes and defaults
        if lhs_struct["type"] == "req_rsp":
            (lhs_pd_def, lhs_pd_def_rsp) = _make_req_rsp(lhs_pd_def,
                                                         lhs_struct.get("default"))
        else:
            lhs_pd_def["default"] = _get_default_name(lhs_struct, "")

        # Append to global definition list
        definitions.append(lhs_pd_def)
        if lhs_struct["type"] == "req_rsp":
            definitions.append(lhs_pd_def_rsp)

        # Create connections in lhs PD
        # If not broadcast, we must filter out the indices for the LHS domain
        if lhs_struct["top_type"] != "broadcast":
            # Prepare an empty assign list
            lhs_struct["index"] = []

        for i, rhs_struct in enumerate(rhs_structs):
            # Advance index but skip struct
            if rhs_struct["domain"] != lhs_pd:
                # Insert current index as assign to/from port
                if lhs_struct["top_type"] != "broadcast":
                    lhs_struct["index"].append(i)
                continue

            rhs_struct["top_signame"] = lhs_struct["top_signame"]
            if lhs_struct["top_type"] == "broadcast":
                rhs_struct["index"] = -1
            else:
                rhs_struct["index"] = i

        if lhs_struct["top_type"] != "broadcast":
            # Make sure the assign list is not empty for non-broadcast
            assert len(lhs_struct["index"]) > 0
            # Don't keep degenerated single-entry list
            if len(lhs_struct["index"]) == 1:
                lhs_struct["index"] = lhs_struct["index"][0]

        # Determine port width
        if lhs_struct['top_type'] == "broadcast":
            lhs_port_width = 1
        else:
            lhs_port_width = width_rhs_sigs

    else:
        # Simple port connect; all rhs are in foreign domains
        # Connect full port width
        lhs_struct["index"] = -1
        # No mixed connection, direct feedthrough to/from module port
        lhs_struct['conn_type'] = False
        # Port width is full lhs signal width
        lhs_port_width = lhs_struct["width"]

    # Create port for lhs PD

    # Obtain port dictionary
    sig_dict, _ = get_signame_chip(topcfg, lhs_struct, "", "req", inter_pd=True)
    sig_dict["width"] = lhs_port_width
    # Add to PD-specific port list
    topcfg['inter_signal']['external'].append(sig_dict)

    # Once more for req_rsp type
    if lhs_struct["type"] == "req_rsp":
        sig_dict, _ = get_signame_chip(topcfg, lhs_struct, "", "rsp", inter_pd=True)
        sig_dict["width"] = lhs_port_width
        topcfg['inter_signal']['external'].append(sig_dict)

    # Create ports and connections in all target (rhs) domains

    # Create a copy of the lhs struct with opposite direction
    lhs_struct_inv = lhs_struct.copy()
    lhs_struct_inv['act'] = lib.invert_signal_act(lhs_struct)
    # Reset connection type to false
    lhs_struct_inv['conn_type'] = False

    for rhs_pd in rhs_pds:
        # lhs pd could be part of the rhs pds - skip, handled above
        if rhs_pd == lhs_pd:
            continue

        # Loop over all rsps, filter for rhs_pd
        rhs_structs_filtered = [r for r in rhs_structs if r['domain'] == rhs_pd]
        if lhs_struct["top_type"] == "broadcast":
            conn_cnt = 1
        else:
            conn_cnt = len(rhs_structs_filtered)

        # Create PD-level port
        sig_dict, _ = get_signame_chip(topcfg, lhs_struct_inv, "", "req", inter_pd=True)
        sig_dict['width'] = conn_cnt
        # Update the PD to the current rhs PD
        sig_dict['domain'] = rhs_pd
        topcfg['inter_signal']['external'].append(sig_dict)

        # Once more for req_rsp type
        if lhs_struct["type"] == "req_rsp":
            sig_dict, _ = get_signame_chip(topcfg, lhs_struct_inv, "", "rsp", inter_pd=True)
            sig_dict['width'] = conn_cnt
            sig_dict['domain'] = rhs_pd
            topcfg['inter_signal']['external'].append(sig_dict)

        # Connect module ports to PD-level port
        for i, rhs_struct in enumerate(rhs_structs_filtered):
            rhs_struct["top_signame"] = lhs_struct["top_signame"]
            if lhs_struct["top_type"] in ["broadcast", "one-to-one"]:
                rhs_struct["index"] = -1
            else:
                rhs_struct["index"] = -1 if conn_cnt == 1 else i

            # Connect to port
            rhs_struct["external"] = True
            rhs_struct["conn_type"] = False


def _cross_domain_clock_port(topcfg: OrderedDict, producer_sig: Dict, consumer_domain: str) -> str:
    """Create a top-level crossing for a single clock signal.

    This creates an inter-pd connection to distribute a clock generated in one partition to a
    consumer in another partition.
    """
    producer_sig.setdefault("package", "")
    producer_sig.setdefault("default", "")
    package = producer_sig["package"]
    producer_sig["top_signame"] = intersignal_format(producer_sig)
    producer_sig["index"] = -1
    producer_sig["conn_type"] = False
    producer_sig["external"] = True

    topcfg.setdefault("inter_pd", {}).setdefault("definitions", []).append(
        OrderedDict([('package', package), ('struct', producer_sig["struct"]), ('domain', "chip"),
                     ('signame', producer_sig["top_signame"]), ('width', producer_sig["width"]),
                     ('type', producer_sig["type"]), ('end_idx', -1),
                     ('default', _get_default_name(producer_sig, ""))]))

    external = topcfg["inter_signal"].setdefault("external", [])

    out_port, _ = get_signame_chip(topcfg, producer_sig, "", "req", inter_pd=True)
    external.append(out_port)

    consumer_sig = producer_sig.copy()
    consumer_sig["act"] = lib.invert_signal_act(producer_sig)
    in_port, _ = get_signame_chip(topcfg, consumer_sig, "", "req", inter_pd=True)
    in_port["width"] = 1
    in_port["domain"] = consumer_domain
    external.append(in_port)

    return in_port["signame"]


def _resolve_module_clock(topcfg: OrderedDict, list_of_intersignals: List[Dict],
                          ref: ModuleClockRef) -> str:
    """Resolve a deferred module-sourced clock to a real net name.

    If the producer lives in the same power domain as the consumer, elab_intermodule() will resolve
    it. Thus the name listed in the producing module's inter-signal list is returned.

    If the producer lives in a different power domain than the consumer, a dedicated top-level
    connection is created.
    """
    sig = find_intermodule_signal(list_of_intersignals, ref.module, ref.signal,
                                  ref.partition)
    producer_module = lib.get_module_by_name(topcfg, sig['inst_name'])
    if producer_module is None:
        raise ValueError(f"The module {sig['inst_name']} is defined to produce a clock but it does "
                         "not exist.")
    producer_domain = lib.get_domain_of_signal(producer_module, sig)

    if producer_domain == ref.consumer_domain:
        if "top_signame" not in sig:
            raise ValueError(
                f"Clock source {ref.module}.{ref.signal} is consumed within its own power domain "
                f"({producer_domain}) but is not listed in inter_module.top - add "
                f"'{ref.module}.{ref.signal}' there so it gets a local net.")
        return sig["top_signame"]

    return _cross_domain_clock_port(topcfg, sig, ref.consumer_domain)


def resolve_module_clocks(topcfg: OrderedDict) -> None:
    """Resolve deferred IP-sourced clock_connections placeholders.

    Must run after `elab_intermodule()`, since it needs the producing
    module's inter-signal list to be known.
    """
    list_of_intersignals = topcfg["inter_signal"]["signals"]

    resolved: Dict[Tuple, str] = {}

    for endpoint in topcfg["module"] + topcfg["xbar"]:
        for key in ("clock_connections", lib.secondary_key("clock_connections")):
            conns = endpoint.get(key)
            if not conns:
                continue
            for port, val in conns.items():
                if not isinstance(val, ModuleClockRef):
                    continue
                cache_key = (val.module, val.signal, val.partition, val.consumer_domain)
                if cache_key not in resolved:
                    resolved[cache_key] = _resolve_module_clock(topcfg, list_of_intersignals, val)
                # Update the endpoint's clock_connections with the resolved net name (conns is a
                # reference)
                conns[port] = resolved[cache_key]


def elab_intermodule(topcfg: OrderedDict):
    """Check the connection of inter-module and categorize them

    In the top template, it uses updated inter_module fields to create
    connections between the modules (incl. memories). This function is to
    create and check the validity of the connections `inter_module` using IPs'
    `inter_signal_list`.
    """

    list_of_intersignals = []

    if "inter_signal" not in topcfg:
        topcfg["inter_signal"] = OrderedDict()

    # Gather the inter_signal_list
    instances = topcfg["module"] + topcfg["xbar"] + topcfg["port"]

    for x in instances:
        old_isl = x.get('inter_signal_list')
        if old_isl is None:
            continue

        new_isl = []
        for entry in old_isl:
            # Convert any InterSignal objects to the expected dictionary format.
            sig = (entry.as_dict()
                   if isinstance(entry, InterSignal) else entry.copy())

            # Add instance name to the entry and add to list_of_intersignals
            sig["inst_name"] = x["name"]
            list_of_intersignals.append(sig)
            new_isl.append(sig)

        x['inter_signal_list'] = new_isl

    # Add field to the topcfg
    topcfg["inter_signal"]["signals"] = list_of_intersignals

    # TODO: Cross check Can be done here not in validate as ipobj is not
    # available in validate
    error = check_intermodule(topcfg, "Inter-module Check")
    assert error == 0, "Inter-module validation is failed cannot move forward."

    # intermodule
    definitions = []

    # Check the originator
    # As inter-module connection allow only 1:1, 1:N, or N:1, pick the most
    # common signals. If a requester connects to multiple responders/receivers,
    # the requester is main connector so that the definition becomes array.
    #
    # For example:
    #  inter_module: {
    #    'connect': {
    #      'pwr_mgr.pwrup': ['lc.pwrup', 'otp.pwrup']
    #    }
    #  }
    # The tool adds `struct [1:0] pwr_mgr_pwrup`
    # It doesn't matter whether `pwr_mgr.pwrup` is requester or responder.
    # If the key is responder type, then the connection is made in reverse,
    # such that `lc.pwrup --> pwr_mgr.pwrup[0]` and
    # `otp.pwrup --> pwr_mgr.pwrup[1]`

    for req, rsps in topcfg["inter_module"]["connect"].items():
        log.info("{req} --> {rsps}".format(req=req, rsps=rsps))

        # Split index
        req_module, req_signal, _, req_partition = filter_index(req)

        # get the module signal
        req_struct = find_intermodule_signal(list_of_intersignals, req_module,
                                             req_signal, req_partition)

        # decide signal format based on the `key`
        sig_name = intersignal_format(req_struct)
        req_struct["top_signame"] = sig_name

        req_struct["index"] = -1

        # Find package in req, rsps
        if "package" in req_struct:
            package = req_struct["package"]
        else:
            for rsp in rsps:
                rsp_module, rsp_signal, _, rsp_partition = filter_index(rsp)
                rsp_struct = find_intermodule_signal(list_of_intersignals,
                                                     rsp_module, rsp_signal,
                                                     rsp_partition)
                if "package" in rsp_struct:
                    package = rsp_struct["package"]
                    break
            if not package:
                package = ""

        # Check multi-PD
        rsp_pds = []
        rsp_structs = []
        req_pd = lib.get_domain_of_signal(
            lib.get_module_by_name(topcfg, req_struct['inst_name'], True),
            req_struct)
        for rsp in rsps:
            rsp_module, rsp_signal, _, rsp_partition = filter_index(rsp)
            rsp_struct = find_intermodule_signal(list_of_intersignals,
                                                 rsp_module, rsp_signal,
                                                 rsp_partition)
            rsp_pd = lib.get_domain_of_signal(
                lib.get_module_by_name(topcfg, rsp_struct['inst_name'], True),
                rsp_struct)
            rsp_struct['domain'] = rsp_pd
            rsp_structs.append(rsp_struct)

            # Add rsp PD if not already there
            if rsp_pd not in rsp_pds:
                rsp_pds.append(rsp_pd)

        # Condition for multi-pd signals; skip regular processing below
        if len(rsp_pds) > 1 or rsp_pds[0] != req_pd:
            handle_multi_pd_intersig(topcfg, definitions, package,
                                     req_struct, req_pd,
                                     rsp_structs, rsp_pds)
            continue

        # Add to definition
        if req_struct["type"] == "req_rsp":
            req_suffix, rsp_suffix = get_suffixes(req_struct)
            req_default = _get_default_name(req_struct, req_suffix)
            rsp_default = _get_default_name(req_struct, rsp_suffix)

            # based on the active direction of the req_struct, one of the directions does not
            # need a default since it will be an output
            if (req_struct["act"] == 'req'):
                req_default = ''
            else:
                rsp_default = ''

            # Add two definitions
            definitions.append(
                OrderedDict([('package', package),
                             ('struct', req_struct["struct"] + req_suffix),
                             ('domain', req_pd),
                             ('signame', sig_name + "_req"),
                             ('width', req_struct["width"]),
                             ('type', req_struct["type"]),
                             ('end_idx', req_struct["end_idx"]),
                             ('act', req_struct["act"]),
                             ('suffix', "req"),
                             ('default', req_default)]))
            definitions.append(
                OrderedDict([('package', package),
                             ('struct', req_struct["struct"] + rsp_suffix),
                             ('domain', req_pd),
                             ('signame', sig_name + "_rsp"),
                             ('width', req_struct["width"]),
                             ('type', req_struct["type"]),
                             ('end_idx', req_struct["end_idx"]),
                             ('act', req_struct["act"]),
                             ('suffix', "rsp"),
                             ('default', rsp_default)]))
        else:
            # unidirection
            default = _get_default_name(req_struct, "")
            definitions.append(
                OrderedDict([('package', package),
                             ('struct', req_struct["struct"]),
                             ('domain', req_pd),
                             ('signame', sig_name),
                             ('width', req_struct["width"]),
                             ('type', req_struct["type"]),
                             ('end_idx', req_struct["end_idx"]),
                             ('act', req_struct["act"]),
                             ('suffix', ""),
                             ('default', default)]))

        for i, rsp in enumerate(rsps):
            # Split index
            rsp_module, rsp_signal, _, rsp_partition = filter_index(rsp)

            rsp_struct = find_intermodule_signal(list_of_intersignals,
                                                 rsp_module, rsp_signal,
                                                 rsp_partition)

            # Determine the signal name
            rsp_struct["top_signame"] = sig_name
            if req_struct["type"] == "uni" and req_struct[
                    "top_type"] == "broadcast":
                rsp_struct["index"] = -1
            elif rsp_struct["width"] == req_struct["width"] and len(rsps) == 1:
                rsp_struct["index"] = -1
            else:
                rsp_struct["index"] = -1 if req_struct["width"] == 1 else i

            # Assume it is logic
            # req_rsp doesn't allow logic
            if req_struct["struct"] == "logic":
                assert req_struct[
                    "type"] != "req_rsp", "logic signal cannot have req_rsp type"

    # TODO: Check unconnected port
    if "top" not in topcfg["inter_module"]:
        topcfg["inter_module"]["top"] = []

    for s in topcfg["inter_module"]["top"]:
        sig_m, sig_s, sig_i, sig_partition = filter_index(s)
        assert sig_i == -1, 'top net connection should not use bit index'
        sig = find_intermodule_signal(list_of_intersignals, sig_m, sig_s,
                                      sig_partition)
        sig_name = intersignal_format(sig)
        domain = lib.get_domain_of_signal(
            lib.get_module_by_name(topcfg, sig['inst_name'], True), sig)
        sig["top_signame"] = sig_name
        if "index" not in sig:
            sig["index"] = -1

        if sig["type"] == "req_rsp":
            req_suffix, rsp_suffix = get_suffixes(sig)
            # Add two definitions
            definitions.append(
                OrderedDict([('package', sig["package"]),
                             ('struct', sig["struct"] + req_suffix),
                             ('domain', domain),
                             ('signame', sig_name + "_req"),
                             ('width', sig["width"]), ('type', sig["type"]),
                             ('end_idx', -1),
                             ('default', sig["default"])]))
            definitions.append(
                OrderedDict([('package', sig["package"]),
                             ('struct', sig["struct"] + rsp_suffix),
                             ('domain', domain),
                             ('signame', sig_name + "_rsp"),
                             ('width', sig["width"]), ('type', sig["type"]),
                             ('end_idx', -1),
                             ('default', sig["default"])]))
        else:  # if sig["type"] == "uni":
            definitions.append(
                OrderedDict([('package', sig["package"]),
                             ('struct', sig["struct"]), ('signame', sig_name),
                             ('domain', domain),
                             ('width', sig["width"]), ('type', sig["type"]),
                             ('end_idx', -1),
                             ('default', sig["default"])]))

    topcfg["inter_module"].setdefault('external', [])
    topcfg["inter_signal"].setdefault('external', [])

    for s, port in topcfg["inter_module"]["external"].items():
        sig_m, sig_s, sig_i, sig_partition = filter_index(s)
        assert sig_i == -1, 'top net connection should not use bit index'
        sig = find_intermodule_signal(list_of_intersignals, sig_m, sig_s,
                                      sig_partition)

        # To append `_o` or `_i` suffix to netname
        sig['external'] = True
        # Set to `True` if sig already has a top_signame
        sig["conn_type"] = "top_signame" in sig

        # Make sure there is an index key
        if "index" not in sig:
            sig["index"] = -1

        # Add the port definition to top external ports
        sig_dict, sig_name = get_signame_chip(topcfg, sig, port, "req")
        topcfg["inter_signal"]["external"].append(sig_dict)

        # If top signame already defined, then a previous connection category
        # is already connected to external pin. Sig name is only used for
        # port definition
        if "top_signame" not in sig:
            sig["top_signame"] = sig_name

        # One more port entry for req_rsp type signals
        if sig["type"] == "req_rsp":
            sig_dict, _ = get_signame_chip(topcfg, sig, port, "rsp")
            topcfg["inter_signal"]["external"].append(sig_dict)

    for sig in topcfg["inter_signal"]["signals"]:
        # Check if it exist in definitions
        if "top_signame" in sig:
            continue

        # Set index to -1
        sig["index"] = -1

        # TODO: Handle the unconnected port rule

    connect_pinmux_signals(topcfg)

    if "definitions" not in topcfg["inter_signal"]:
        topcfg["inter_signal"]["definitions"] = definitions

    # Append inter-pd signals and ports emitted by pinmux
    if topcfg["pinmux"]["inter_pd"] is not None:
        topcfg["inter_signal"]["external"].extend(topcfg["pinmux"]["inter_pd"]["ports"])
        topcfg["inter_pd"]["definitions"].extend(topcfg["pinmux"]["inter_pd"]["definitions"])
        # No longer needed, delete
        del topcfg["pinmux"]["inter_pd"]


# The expected pinmux inter_module signals which connect the pads to the pinmux.
PINMUX_PAD_SIGNALS = ('mio_attr', 'mio_out', 'mio_oe', 'mio_in',
                      'dio_attr', 'dio_out', 'dio_oe', 'dio_in')
# The expected pinmux inter_module signals which connect the peripherals to the pinmux.
PINMUX_PERIPH_SIGNALS = ('periph_to_mio', 'periph_to_mio_oe', 'mio_to_periph',
                         'periph_to_dio', 'periph_to_dio_oe', 'dio_to_periph')


def connect_pinmux_signals(topcfg: OrderedDict) -> None:
    """Connect the pinmux signals to the corresponding pad IOs and peripheral CIOs.

    These signals are defined as inter_module signals of the pinmux IP template. topgen connects
    the pad facing signals to the pad ports of the primary partition of pinmux and the peripheral
    facing signals to the local CIO nets declared by the cio_signals snippet.
    """
    pinmux = lib.find_module(topcfg['module'], 'pinmux')

    # If this top has no pinmux do not infer any inter_module connections.
    if pinmux is None:
        return

    # Check that the pinmux hjson defines all expected inter_module signals. The pad facing signals
    # are expected in the primary partition, the peripheral facing signals in every partition.
    names = PINMUX_PAD_SIGNALS + PINMUX_PERIPH_SIGNALS
    signals = [sig for sig in pinmux.get('inter_signal_list', []) if sig['name'] in names]
    expected = {(name, PART_PRIMARY) for name in PINMUX_PAD_SIGNALS}
    expected |= {(name, partition) for name in PINMUX_PERIPH_SIGNALS
                 for partition in lib.get_partitions_of(pinmux)}
    missing = expected - {(sig['name'], sig.get('partition', PART_PRIMARY)) for sig in signals}
    if missing:
        raise ValueError("pinmux is missing the following expected inter-module signals: "
                         f"{', '.join(f'{name} ({part})' for name, part in sorted(missing))}.")

    # Define that topgen must connect the pinmux inter_module to the respective local nets.
    for sig in signals:
        # Such a net must not be already defined as a top-level net.
        if 'top_signame' in sig:
            raise ValueError(f"pinmux.{sig['name']} is connected by topgen. The top must not "
                             "connect it.")

        if sig['name'] in PINMUX_PAD_SIGNALS:
            # Connect the pad facing signals to the corresponding PD-port net.
            sig['top_signame'] = im_portname(sig)
        else:
            # Connect the peripheral facing signals of the partition which connects the CIOs of its
            # domain. If both partitions are in the same domain, connect to the primary partition
            # and leave the other partition unconnected / tied off.
            partition = sig.get('partition', PART_PRIMARY)
            domain = lib.get_domain_of_partition(pinmux, partition)
            if lib.get_pinmux_cio_partition(topcfg, domain) == partition:
                sig['top_signame'] = sig['name']


def filter_index(signame: str) -> Tuple[str, str, int, Optional[str]]:
    """Split an inter-module signal reference into its parts.

    Format: `module.sig{.partition}{[N]}`

    The optional `.partition` qualifier disambiguates a split IP's per-partition
    inter-module signals.
    If the signal has an array indicator `[N]` the index is returned,
    otherwise -1.

    result (module_name, signal_name, array_index, partition)
    """
    m = re.match(r'(\w+)\.(\w+)(?:\.(\w+))?(?:\[(\d+)\])*', signame)

    if not m:
        # Cannot match the pattern
        return "", "", -1, None

    partition = m.group(3)
    # group(4) is the digits of the (last) `[N]`, if any.
    index = m.group(4) if m.group(4) is not None else -1

    return m.group(1), m.group(2), index, partition


def find_intermodule_signal(sig_list, m_name, s_name,
                            partition: Optional[str] = None) -> Dict:
    """Return the intermodule signal structure

    When `partition` is given, only signals belonging to that partition are
    considered.

    Raise a ValueError if the reference does not resolve to exactly one signal.
    """

    filtered = [
        x for x in sig_list if x["name"] == s_name and x["inst_name"] == m_name
        and (partition is None or x.get("partition", PART_PRIMARY) == partition)
    ]

    if len(filtered) == 1:
        return filtered[0]

    ref = "{}.{}".format(m_name, s_name)
    if partition is not None:
        ref += ".{}".format(partition)

    if not filtered:
        raise ValueError(f"No inter-module signal matches {ref}.")

    partitions = sorted({x.get("partition", PART_PRIMARY) for x in filtered})
    if len(partitions) == 1:
        # The same name is declared multiple times within one partition.
        # Qualifying by partition cannot disambiguate it, so one must be renamed.
        raise ValueError(
            f"Duplicate inter-module signal {ref}: it is declared "
            f"{len(filtered)} times in the {partitions[0]} partition. Rename "
            "one of the signals.")
    raise ValueError(
        f"Ambiguous inter-module reference {ref}: it matches signals in "
        f"multiple partitions ({', '.join(partitions)}). Qualify the reference "
        f"with a partition (e.g. {m_name}.{s_name}.{partitions[0]}) or rename "
        "one of the signals.")


# Validation
def check_intermodule_field(sig: OrderedDict,
                            prefix: str = "") -> Tuple[int, OrderedDict]:
    error = 0

    # type check
    if sig["type"] not in IM_TYPES:
        log.error("{prefix} Inter_signal {name} "
                  "type {type} is incorrect.".format(prefix=prefix,
                                                     name=sig["name"],
                                                     type=sig["type"]))
        error += 1

    if sig["act"] not in IM_ACTS:
        log.error("{prefix} Inter_signal {name} "
                  "act {act} is incorrect.".format(prefix=prefix,
                                                   name=sig["name"],
                                                   act=sig["act"]))
        error += 1

    # Check if type and act are matched
    if error == 0:
        if sig["act"] not in IM_VALID_TYPEACT[sig['type']]:
            log.error("{type} and {act} of {name} are not a valid pair."
                      "".format(type=sig['type'],
                                act=sig['act'],
                                name=sig['name']))
            error += 1
    # Check 'width' field
    raw_width = sig.get("width", 1)
    raw_width_value = raw_width
    if isinstance(raw_width, Parameter):
        raw_width_value = raw_width.default

    width, err = check_int(raw_width_value, sig["name"])
    if err:
        log.error(
            f"{prefix} Inter-module {sig['inst_name']}.{sig['name']} 'width' "
            "should be int type.")
        error += 1

    # We leave parameters as they are. If it's an int, use the converted value
    if not isinstance(raw_width, Parameter):
        sig["width"] = width

    # Add empty string if no explicit default for dangling pins is given.
    # In that case, dangling pins of type struct will be tied to the default
    # parameter in the corresponding package, and dangling pins of type logic
    # will be tied off to '0.
    if "default" not in sig:
        sig["default"] = ""

    if "package" not in sig:
        sig["package"] = ""

    return error, sig


def resolve_intermodule_width(topcfg: OrderedDict, width, module_name: str) -> int:
    """Resolve an inter-module signal width to an int.

    The width may be a plain int or a (possibly exposed) Parameter. Exposed parameters are resolved
    against the given module's param_decl overrides if present.
    """
    if isinstance(width, Parameter):
        if width.expose:
            module = lib.get_module_by_name(topcfg, module_name)
            return int(module.get('param_decl', {}).get(width.name, width.default))
        return int(width.default)
    assert isinstance(width, int)
    return width


def find_otherside_modules(topcfg: OrderedDict, m,
                           s) -> List[Tuple[str, str, str]]:
    """Find far-end port based on given module and signal name
    """
    # TODO: handle special cases
    special_inst_names = {
        ('peri', 'tl_ast'): ('ast', 'tl'),
        ('dbg', 'tl_dbg'): ('dbg', 'tl'),
        ('mbx', 'tl_mbx'): ('mbx', 'tl')
    }
    special_result = special_inst_names.get((m, s))
    if special_result is not None:
        return [('top', special_result[0], special_result[1])]

    signame = "{}.{}".format(m, s)
    for req, rsps in topcfg["inter_module"]["connect"].items():
        if req.startswith(signame):
            # return rsps after splitting module instance name and the port
            result = []
            for rsp in rsps:
                rsp_m, rsp_s, _, _ = filter_index(rsp)
                result.append(('connect', rsp_m, rsp_s))
            return result

        for rsp in rsps:
            if signame == rsp:
                req_m, req_s, _, _ = filter_index(req)
                return [('connect', req_m, req_s)]

    # if reaches here, it means either the format is wrong, or floating port.
    log.error("`find_otherside_modules()`: "
              "No such signal {}.{} exists.".format(m, s))
    return []


def check_intermodule(topcfg: Dict, prefix: str) -> int:
    if "inter_module" not in topcfg:
        return 0

    total_error = 0

    for req, rsps in topcfg["inter_module"]["connect"].items():
        error = 0
        # checking the key, value are in correct format
        # Allowed format
        #   1. module.signal
        #   2. module.signal[index] // Remember array is not yet supported
        #                           // But allow in format checker
        #
        # Example:
        #   inter_module: {
        #     'connect': {
        #       'flash_ctrl.flash': ['eflash.flash_ctrl'],
        #       'life_cycle.provision': ['debug_tap.dbg_en', 'dft_ctrl.en'],
        #       'otp.pwr_hold': ['pwrmgr.peri[0]'],
        #       'flash_ctrl.pwr_hold': ['pwrmgr.peri[1]'],
        #     }
        #   }
        #
        # If length of value list is > 1, then key should be array (width need to match)
        # If key is format #2, then length of value list shall be 1
        # If one of the value is format #2, then the key should be 1 bit width and
        # entries of value list should be 1
        req_m, req_s, req_i, req_partition = filter_index(req)

        if req_s == "":
            log.error(
                "Cannot parse the inter-module signal key '{req}'".format(
                    req=req))
            error += 1

        # Check rsps signal format is list
        if not isinstance(rsps, list):
            log.error("Value of key '{req}' should be a list".format(req=req))
            error += 1
            continue

        req_struct = find_intermodule_signal(topcfg["inter_signal"]["signals"],
                                             req_m, req_s, req_partition)

        err, req_struct = check_intermodule_field(req_struct)
        error += err

        # Resolve the requester width to an int. It may still be a parameter.
        req_width = resolve_intermodule_width(topcfg, req_struct["width"], req_m)

        if req_i != -1 and len(rsps) != 1:
            # Array format should have one entry
            log.error(
                "If key {req} has index, only one entry is allowed.".format(
                    req=req))
            error += 1

        total_width = 0
        widths = []

        # Check rsp format
        for i, rsp in enumerate(rsps):
            rsp_m, rsp_s, rsp_i, rsp_partition = filter_index(rsp)
            if rsp_s == "":
                log.error(
                    "Cannot parse the inter-module signal key '{req}->{rsp}'".
                    format(req=req, rsp=rsp))
                error += 1

            rsp_struct = find_intermodule_signal(
                topcfg["inter_signal"]["signals"], rsp_m, rsp_s, rsp_partition)

            err, rsp_struct = check_intermodule_field(rsp_struct)
            error += err

            width = resolve_intermodule_width(topcfg, rsp_struct["width"], rsp_m)

            total_width += width
            widths.append(width)

            # Type check
            # If no package was declared, it is declared with an empty string
            if not rsp_struct["package"]:
                rsp_struct["package"] = req_struct.get("package", "")
            elif req_struct["package"] != rsp_struct["package"]:
                log.error(
                    "Inter-module package should be matched: "
                    "{req}->{rsp} exp({expected}), actual({actual})".format(
                        req=req_struct["name"],
                        rsp=rsp_struct["name"],
                        expected=req_struct["package"],
                        actual=rsp_struct["package"]))
                error += 1
            if req_struct["type"] != rsp_struct["type"]:
                log.error(
                    "Inter-module type should be matched: "
                    "{req}->{rsp} exp({expected}), actual({actual})".format(
                        req=req_struct["name"],
                        rsp=rsp_struct["name"],
                        expected=req_struct["type"],
                        actual=rsp_struct["type"]))
                error += 1

            # If the requester is an array, each responder must be either a
            # scalar (broadcast) or an array of the same width.
            if req_width != 1:
                if width not in [1, req_width]:
                    log.error(
                        "If req {req} is an array, "
                        "rsp {rsp} shall be non-array or array with same width"
                        .format(req=req, rsp=rsp))
                    error += 1

                elif rsp_i != -1:
                    # If rsp has index, req should be width 1
                    log.error(
                        f"If rsp {rsp} has an array index, only one-to-one "
                        "map is allowed.")
                    error += 1

        # Determine if broadcast or one-to-N
        log.debug("Handling inter-sig {} {}".format(req_struct['name'],
                                                    total_width))

        if isinstance(req_struct["width"], Parameter):
            param = req_struct["width"]
            if param.expose:
                # If it's a top-level exposed parameter, we need to find
                # definition from there
                module = lib.get_module_by_name(topcfg, req_m)
                width = int(module['param_decl'].get(param.name,
                                                     param.default))
            else:
                width = int(req_struct["width"].default)
        else:
            width = req_struct["width"]

        req_struct["end_idx"] = -1
        if width > 1 or len(rsps) != 1:
            # If req width is same to the every width of rsps ==> broadcast
            if len(rsps) * [width] == widths:
                log.debug("broadcast type")
                req_struct["top_type"] = "broadcast"

            # If req width is same as total width of rsps ==> one-to-N
            elif width == total_width:
                log.debug("one-to-N type")
                req_struct["top_type"] = "one-to-N"

            # one-to-N connection is not fully populated
            elif width > total_width:
                log.debug("partial one-to-N type")
                req_struct["top_type"] = "partial-one-to-N"
                req_struct["end_idx"] = len(rsps)

            # If not, error
            else:
                log.error("'uni' type connection {req} should be either "
                          "OneToN or Broadcast".format(req=req))
                error += 1

        elif req_struct["type"] == "uni":
            # one-to-one connection
            req_struct["top_type"] = "broadcast"

        elif req_struct["type"] == "req_rsp":
            # one-to-one connection
            req_struct["top_type"] = "one-to-one"

        # If req is array, it is not allowed to have partial connections.
        # Doing for loop again here: Make code separate from other checker
        # for easier maintenance
        total_error += error

        if error != 0:
            # Skip the check
            continue

    for item in topcfg["inter_module"]["top"] + list(
            topcfg["inter_module"]["external"].keys()):
        sig_m, sig_s, sig_i, sig_partition = filter_index(item)
        if sig_i != -1:
            log.error("{item} cannot have index".format(item=item))
            total_error += 1

        sig_struct = find_intermodule_signal(topcfg["inter_signal"]["signals"],
                                             sig_m, sig_s, sig_partition)
        err, sig_struct = check_intermodule_field(sig_struct)
        total_error += err

    # Check if all ports requested for override exist at the toplevel.
    # This inherently also makes sure that no port is requested for
    # override which does not exist on a module, thanks to the check above.
    for tgt in topcfg["targets"]:
        if "chiplevel" not in tgt:
            continue
        if "port_overrides" not in tgt["chiplevel"]:
            continue

        for p in tgt["chiplevel"]["port_overrides"].keys():
            assert p in topcfg["inter_module"]["external"].keys(), \
                'Port {} was requested for override in target {} but not found ' \
                'in topcfg["inter_module"]["external"]'.format(p, tgt["name"])

        # Check that each entry specifies exactly one (legal) override instruction
        for p in tgt["chiplevel"]["port_overrides"].values():
            if len(p.keys()) == 1:
                assert (list(p.keys())[0] in ["signal", "unused", "feedthrough"]), \
                    'Allowed override instructions are "signal", "unused", "feedthrough"'
            else:
                assert ("unused" in p and "tie_value" in p and len(p.keys()) == 2) or \
                       ("signal" in p and "feedthrough" in p and len(p.keys()) == 2), \
                       'port_overrides only support one instruction out of "signal", ' \
                       '"unused", "feedthrough", or "unused" plus an "tie_value", or ' \
                       '"signal" plus "feedthrough".'

    return total_error


def get_direction(sig):
    if sig["direction"] == "in":
        return "input "
    elif sig["direction"] == "out":
        return "output"
    elif sig["direction"] == "inout":
        return "inout "


# Template functions
def im_defname(obj: OrderedDict) -> str:
    """return definition struct name

    e.g. flash_ctrl::flash_req_t
    """
    if obj["type"] == "io":
        # io type, don't declare anything
        return ""

    if obj["package"] == "":
        # should be logic
        return "logic"

    return "{package}::{struct}_t".format(package=obj["package"],
                                          struct=obj["struct"])


def im_netname(sig: OrderedDict, suffix: str = "", default_name=False) -> str:
    """return top signal name with index

    It also adds suffix for external signal.

    The default name input forces function to return default name, even if object
    has a connection.
    """

    # Basic check and add missing fields
    err, obj = check_intermodule_field(sig)
    assert not err

    # Floating signals
    # TODO: Find smarter way to assign default?
    if "top_signame" not in obj or default_name:
        if obj["act"] == "req" and suffix == "req":
            return ""
        if obj["act"] == "rsp" and suffix == "rsp":
            return ""
        if obj["act"] == "req" and suffix == "rsp":
            # custom default has been specified
            if obj["default"]:
                return obj["default"]
            if obj["package"] == "tlul_pkg" and obj["struct"] == "tl":
                return "{package}::{struct}_D2H_DEFAULT".format(
                    package=obj["package"], struct=obj["struct"].upper())
            return _array_wrap_default(
                "{package}::{struct}_RSP_DEFAULT".format(
                    package=obj["package"], struct=obj["struct"].upper()),
                sig["width"])
        if obj["act"] == "rsp" and suffix == "req":
            # custom default has been specified
            if obj["default"]:
                return obj["default"]
            if obj.get("package") == "tlul_pkg" and obj["struct"] == "tl":
                return "{package}::{struct}_H2D_DEFAULT".format(
                    package=obj["package"], struct=obj["struct"].upper())
            # default is used for dangling ports in definitions.
            # the struct name already has `_req` suffix
            return _array_wrap_default(
                "{package}::{struct}_REQ_DEFAULT".format(
                    package=obj.get("package", ''), struct=obj["struct"].upper()),
                sig["width"])
        if obj["act"] == "rcv" and suffix == "" and obj["struct"] == "logic":
            # custom default has been specified
            if obj["default"]:
                return obj["default"]
            return "'0"
        if obj["act"] == "rcv" and suffix == "":
            # custom default has been specified
            if obj["default"]:
                return obj["default"]

            repetitions = 1
            if sig["width"]:
                if isinstance(sig["width"], Parameter):
                    repetitions = sig["width"].name_top
                else:
                    repetitions = sig["width"]
            # repetitions may be an int (literal) or a string (Parameter)
            if repetitions != 1:
                return "{{{repetitions}{{{package}::{struct}_DEFAULT}}}}".format(
                    repetitions=repetitions,
                    package=obj["package"],
                    struct=obj["struct"].upper())
            else:
                return "{package}::{struct}_DEFAULT".format(
                    package=obj["package"], struct=obj["struct"].upper())

        return ""

    # Connected signals
    assert suffix in ["", "req", "rsp", "io"]

    # io types have no role
    if suffix == "io":
        suffix_s = ""
    else:
        suffix_s = "_{suffix}".format(
            suffix=suffix) if suffix != "" else suffix

    # External signal handling
    if "external" in obj and obj["external"] and not obj["conn_type"]:
        pairs = {
            # act , suffix: additional suffix
            ("req", "req"): "_o",
            ("req", "rsp"): "_i",
            ("rsp", "req"): "_i",
            ("rsp", "rsp"): "_o",
            ("req", ""): "_o",
            ("rcv", ""): "_i",
            ("none", "io"): "_io"
        }
        suffix_s += pairs[(obj['act'], suffix)]

    return "{top_signame}{suffix}{index}".format(
        top_signame=obj["top_signame"],
        suffix=suffix_s,
        index=lib.index(obj))


def im_portname(obj: OrderedDict, suffix: str = "") -> str:
    """return IP's port name

    e.g signame_o for requester req signal
    """

    act = obj['act']
    name = obj['name']

    if suffix == "":
        suffix_s = "_o" if act == "req" else "_i"
    elif suffix == "req":
        suffix_s = "_o" if act == "req" else "_i"
    elif suffix == "io":
        suffix_s = "_io"
    else:
        suffix_s = "_o" if act == "rsp" else "_i"

    return name + suffix_s


def get_dangling_im_def(objs: OrderedDict) -> str:
    """return partial inter-module definitions

    Dangling intermodule connections happen when a one-to-N assignment
    is not fully populated.

    This can result in two types of dangling:
    - outgoing requests not used
    - incoming responses not driven

    The determination of which category we fall into follows similar rules
    as those used by im_netname.

    When the direction of the net is the same as the active direction of the
    connecting module, it is "unused".

    When the direction of the net is opposite of the active direction of the
    connecting module, it is "undriven".

    As an example, edn is defined as "rsp" of a "req_rsp" pair. It is also used
    as the "active" module in inter-module connection. If there are not enough
    connecting modules, the 'req' line is undriven, while the 'rsp' line is
    unused.

    """
    unused_def = [
        obj for obj in objs
        if obj['end_idx'] > 0 and obj['act'] == obj['suffix']
    ]

    undriven_def = [
        obj for obj in objs if obj['end_idx'] > 0 and
        (obj['act'] == 'req' and obj['suffix'] == 'rsp' or
         obj['act'] == 'rsp' and obj['suffix'] == 'req' or obj['act'] == 'rcv')
    ]

    return unused_def, undriven_def
