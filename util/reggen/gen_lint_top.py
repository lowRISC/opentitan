# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
"""Generate a lint-only top module of a split IP.

This generates a module <ip>_lint_top which instantiates all partitions and connects them so that a
single lint run can check the whole IP. The ports of the partitions follow from the IP description.
"""

import importlib.resources
import logging as log
import os

from mako import exceptions  # type: ignore
from mako.template import Template  # type: ignore

from reggen.inter_signal import InterSignal
from reggen.ip_block import IpBlock
from reggen.lib import PART_BOTH
from reggen.params import Parameter

# Direction and type of a port.
Port = tuple[str, str]


def _dims(width: int) -> str:
    return f' [{width - 1}:0]' if width > 1 else ''


def _inter_signal_ports(sig: InterSignal, block_name: str) -> dict[str, Port]:
    '''Return the details of a port that an inter-module signal adds to its partition.'''
    # topgen can take a missing package from the other end of a connection, but not here.
    if not sig.package and sig.struct not in ('', 'logic'):
        raise ValueError(f'Inter-module signal {sig.name} of {block_name} has the struct '
                         f'{sig.struct}, but no package.')

    # The types of the request and the response. A uni or io signal only uses req_type.
    if not sig.package:
        req_type = rsp_type = 'logic'
    elif sig.package == 'tlul_pkg' and sig.struct == 'tl':
        req_type = 'tlul_pkg::tl_h2d_t'
        rsp_type = 'tlul_pkg::tl_d2h_t'
    elif sig.signal_type == 'req_rsp':
        req_type = f'{sig.package}::{sig.struct}_req_t'
        rsp_type = f'{sig.package}::{sig.struct}_rsp_t'
    else:
        req_type = rsp_type = f'{sig.package}::{sig.struct}_t'
    # A width given by a parameter uses the parameter of the lint top.
    dims = _dims(sig.width) if isinstance(sig.width, int) else f' [{sig.width.name}-1:0]'
    req_type += dims
    rsp_type += dims

    # The ports, depending on the type and act of the signal.
    if sig.signal_type == 'io' and sig.act == 'none':
        return {sig.name + '_io': ('inout', req_type)}
    if sig.signal_type == 'uni' and sig.act == 'req':
        return {sig.name + '_o': ('output', req_type)}
    if sig.signal_type == 'uni' and sig.act == 'rcv':
        return {sig.name + '_i': ('input', req_type)}
    if sig.signal_type == 'req_rsp' and sig.act == 'req':
        return {sig.name + '_o': ('output', req_type), sig.name + '_i': ('input', rsp_type)}
    if sig.signal_type == 'req_rsp' and sig.act == 'rsp':
        return {sig.name + '_i': ('input', req_type), sig.name + '_o': ('output', rsp_type)}
    raise ValueError(f'Inter-module signal {sig.name} of {block_name} has the type '
                     f'{sig.signal_type} and the act {sig.act}, which are not a valid pair.')


def _collect_ports(block: IpBlock, partition: str) -> dict[str, Port]:
    '''Return all ports of a partition as a dict.

      The dict is keyed with the port's name and provides the direction and type of the port.'''
    ports: dict[str, Port] = {}

    # Collect clocks and resets
    for item in block.clocking.items_for(partition):
        if item.clock and not item.internal:
            ports[item.clock] = ('input', 'logic')
        if item.reset:
            ports[item.reset] = ('input', 'logic')
            shadowed = block.shadowed_reset_port(item.reset)
            if shadowed:
                ports[shadowed] = ('input', 'logic')

    # Collect scan related ports
    if partition == block.scan_partition:
        if block.scan:
            ports['scanmode_i'] = ('input', 'prim_mubi_pkg::mubi4_t')
        if block.scan_reset:
            ports['scan_rst_ni'] = ('input', 'logic')
        if block.scan_en:
            ports['scan_en_i'] = ('input', 'logic')

    # Collect interrupt ports
    for intr in block.interrupts_for(partition):
        ports[f'intr_{intr.name}_o'] = ('output', 'logic' + _dims(intr.bits.width()))

    # Collect alert ports
    alerts = block.alerts_for(partition)
    if alerts:
        ports['alert_rx_i'] = ('input', f'prim_alert_pkg::alert_rx_t [{len(alerts) - 1}:0]')
        ports['alert_tx_o'] = ('output', f'prim_alert_pkg::alert_tx_t [{len(alerts) - 1}:0]')

    # Collect all CIO ports
    inouts, inputs, outputs = block.xputs_for(partition)
    for sig in inputs + inouts:
        ports[f'cio_{sig.name}_i'] = ('input', 'logic' + _dims(sig.bits.width()))
    for sig in outputs + inouts:
        ports[f'cio_{sig.name}_o'] = ('output', 'logic' + _dims(sig.bits.width()))
        ports[f'cio_{sig.name}_en_o'] = ('output', 'logic' + _dims(sig.bits.width()))

    # Collect inter-module ports
    for inter_sig in block.inter_signals:
        if inter_sig.partition == partition:
            ports.update(_inter_signal_ports(inter_sig, block.name))

    return ports


def gen_lint_top(block: IpBlock, outdir: str) -> int:
    '''Generate <block>_lint_top.sv in outdir if the block is a split IP.'''

    # Do nothing if it's not a split IP.
    if not block.is_split_ip:
        return 0

    lblock = block.name.lower()

    # For each partition, collect for all ports the name, direction and type.
    try:
        ports = {partition: _collect_ports(block, partition) for partition in block.partitions}
    except ValueError as err:
        log.error(str(err))
        return 1

    # The lint top has the parameters of the partitions and forwards them as topgen does. The values
    # of random and memory size parameters come from topgen, so the partitions keep their defaults.
    params = [param for param in block.params.values() if isinstance(param, Parameter)]

    # Intra-IP connections are a pair of request (act req) and receiver (act rcv or rsp) which have
    # the same name. We collect the datatype and both relevant net names.
    intra_ip_connections = []
    for req in block.inter_signals:
        for rcv in block.inter_signals:
            if req.act == 'req' and rcv.act in ('rcv', 'rsp') and rcv.name == req.name:
                if req.partition == rcv.partition:
                    log.error(f'Inter-module signal {req.name} of {block.name} is declared twice '
                              f'in the {req.partition} partition.')
                    return 1
                if req.signal_type != rcv.signal_type:
                    log.error(f'The ends of inter-module signal {req.name} of {block.name} have '
                              f'the types {req.signal_type} and {rcv.signal_type}.')
                    return 1
                # There are 2 connections if type is req_rsp, 1 otherwise.
                ends = [(req, rcv), (rcv, req)] if req.signal_type == 'req_rsp' else [(req, rcv)]
                for out_sig, in_sig in ends:
                    _, data_type = ports[out_sig.partition][out_sig.name + '_o']
                    intra_ip_connections.append((data_type, f'{out_sig.partition}_{out_sig.name}_o',
                                                 f'{in_sig.partition}_{in_sig.name}_i'))

    top_ports, instances = [], []
    for partition in ports:
        # Collect all ports which must be part of the wrapper port list.
        for port, (direction, data_type) in ports[partition].items():
            net = f'{partition}_{port}'
            if not any(net in connection for connection in intra_ip_connections):
                top_ports.append((direction, data_type, net))

        # For each partition collect all port information
        instances.append((f'{lblock}_part_{partition}',
                          [param.name for param in params
                           if param.partition in (partition, PART_BOTH)],
                          [(port, f'{partition}_{port}') for port in ports[partition]]))

    # Render the template and print useful error message if rendering fails
    tpl = Template(filename=str(importlib.resources.files('reggen') / 'lint_top.sv.tpl'))
    try:
        out = tpl.render(module=f'{lblock}_lint_top', params=params, ports=top_ports,
                         intra_ip_connections=intra_ip_connections, instances=instances)
    except Exception:
        log.error(exceptions.text_error_template().render())
        return 1

    # Write rendered template to file
    os.makedirs(outdir, exist_ok=True)
    with open(os.path.join(outdir, f'{lblock}_lint_top.sv'), 'w', encoding='UTF-8') as fout:
        fout.write(out)
    return 0
