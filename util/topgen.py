#!/usr/bin/env python3
# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
r"""Top Module Generator
"""
import argparse
from dataclasses import dataclass
import logging as log
import os
import shutil
import sys
import tempfile
from collections import OrderedDict, defaultdict
from copy import deepcopy
from pathlib import Path
from typing import Any, Callable, Dict, List, NamedTuple, Optional, Tuple

import hjson
import tlgen
import version_file
from basegen.typing import ConfigT, ParamsT
from design.lib.OtpMemMap import OtpMemMap
from design.lib.LcStEnc import LcStEnc
from ipgen import (IpBlockRenderer, IpConfig, IpDescriptionOnlyRenderer,
                   IpTemplate, TemplateRenderError)
from ipgen.clkmgr_gen import get_clkmgr_params
from mako import exceptions
from mako.lookup import TemplateLookup
from mako.template import Template
from raclgen.lib import DEFAULT_RACL_CONFIG
from reggen import (access, gen_lint_top, gen_rtl, gen_sec_cm_testplan, params, reg_block, window,
                    vendor_specific)
from reggen.countermeasure import CounterMeasure
from reggen.ip_block import IpBlock
from reggen.window import Window
from topgen import get_hjsonobj_xbars
from topgen import intermodule as im
from topgen import lib as lib
from topgen import merge_top, validate_top
from topgen.secure_prng import SecurePrngFactory
from topgen.c_test import TopGenCTest
from topgen.clocks import Clocks
from topgen.gen_dv import gen_dv
from topgen.gen_top_docs import gen_top_docs
from topgen.lib import (find_module, find_modules, load_cfg, write_file_secure, get_ipgen_params,
                        get_conns_for, get_domain_of_partition)
from topgen.merge import (
    amend_alert, amend_interrupt, amend_pinmux_io, amend_racl,
    amend_reset_request, amend_resets, amend_wkup, commit_alert_modules,
    commit_interrupt_modules, commit_outgoing_alert_modules,
    commit_outgoing_interrupt_modules, connect_clocks,
    create_alert_lpgs, elaborate_instance, extract_clocks,
    commit_alert_connections, normalize_partition_connections)
from topgen.resets import Resets
from topgen.rust import TopGenRust
from topgen.top import Top
from topgen.typing import IpBlocksT
from topgen.validate import validate_seed_cfg, check_power_domains

# Common header for generated files
warnhdr = """//
// ------------------- W A R N I N G: A U T O - G E N E R A T E D   C O D E !! -------------------//
// PLEASE DO NOT HAND-EDIT THIS FILE. IT HAS BEEN AUTO-GENERATED WITH THE FOLLOWING COMMAND:
"""
lichdr = """// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
"""
genhdr = lichdr + warnhdr

GENCMD = ("// util/topgen.py -t hw/{top_name}/data/{top_name}.hjson\n"
          "//                -o hw/{top_name}/")

SRCTREE_TOP = Path(__file__).parents[1].resolve()

TOPGEN_TEMPLATE_PATH = SRCTREE_TOP / "util" / "topgen" / "templates"
IP_RAW_PATH = SRCTREE_TOP / "hw" / "ip"
IP_TEMPLATES_PATH = SRCTREE_TOP / "hw" / "ip_templates"


@dataclass
class Seed:
    """Holds the seeds value along with its identifier"""
    seed_mode: str
    value: int


class UniquifiedModules(object):
    """This holds the uniquified name for all uniquified modules."""

    def __init__(self):
        self.modules: Dict[str, str] = {}

    def add_module(self, name: str, uniquified_name: str):
        if name == uniquified_name:
            return
        if (name in self.modules and uniquified_name != self.modules[name]):
            raise SystemExit(f"Multiple renames for module {name}")
        self.modules[name] = uniquified_name

    def get_uniq_name(self, name: str) -> Optional[str]:
        return self.modules.get(name)


uniquified_modules = UniquifiedModules()


class IpAttrs(NamedTuple):
    """Hold IP block, and path to hjson."""
    ip_block: IpBlock
    hjson_path: Path
    top_only: bool
    instances: List[object]


def _ipgen_render_prelude(template_name: str, topname: str,
                          params: ParamsT) -> (str, IpTemplate, IpConfig):
    module_name = (params.get("module_instance_name", template_name)
                   if params else template_name)
    top_name = f"top_{topname}"
    instance_name = f"{top_name}_{module_name}"
    ip_template = IpTemplate.from_template_path(IP_TEMPLATES_PATH /
                                                template_name)
    params.update({
        "topname": topname,
        "uniquified_modules": uniquified_modules.modules
    })

    try:
        ip_config = IpConfig(ip_template.params, instance_name, params)
    except ValueError as e:
        log.error(f"Unable to render IP template {template_name!r}: {str(e)}")
        sys.exit(1)
    return (module_name, ip_template, ip_config)


def ipgen_hjson_render(template_name: str, topname: str,
                       params: ParamsT) -> IpBlock:
    """ Render an IP hjson template for a specific toplevel using ipgen.

    Renders the hjson template as a string and returns an IpBlock
    constructed from it.

    Aborts the program execution in case of an error.
    """
    (_module_name, ip_template,
     ip_config) = _ipgen_render_prelude(template_name, topname, params)

    try:
        ip_desc = IpDescriptionOnlyRenderer(ip_template, ip_config).render()
    except TemplateRenderError as e:
        log.error(e.verbose_str())
        sys.exit(1)
    return IpBlock.from_text(
        ip_desc, [], f"ipgen description from {ip_template.template_path}")


def ipgen_render(template_name: str, topname: str, params: ParamsT,
                 out_path: Path) -> None:
    """ Render an IP template for a specific toplevel using ipgen.

    The generated IP block is placed in the "ip_autogen" directory of the
    toplevel.

    Aborts the program execution in case of an error.
    """
    (module_name, ip_template,
     ip_config) = _ipgen_render_prelude(template_name, topname, params)

    try:
        renderer = IpBlockRenderer(ip_template, ip_config)
        renderer.render(out_path / "ip_autogen" / module_name,
                        overwrite_output_dir=True)
    except TemplateRenderError as e:
        log.error(e.verbose_str())
        sys.exit(1)


def generate_top(top: ConfigT, name_to_block: IpBlocksT, tpl_filename: str,
                 **kwargs: Dict[str, object]) -> None:
    top_tpl = Template(filename=tpl_filename,
                       lookup=TemplateLookup([TOPGEN_TEMPLATE_PATH, "/"]))

    try:
        return top_tpl.render(top=top, name_to_block=name_to_block, **kwargs)
    except:  # noqa: E722
        log.error(exceptions.text_error_template().render())
        return ""


def configure_xbars(top: ConfigT) -> None:
    """Complete all xbar configs in the top config.

    Run validate and elaborate, and create the inter_signal_lists.
    """

    def create_inter_signal(name: str, act: str) -> Dict[str, str]:
        name_suffix = name.replace(".", "__")
        inter_signal: OrderedDict() = {
            "name": f"tl_{name_suffix}",
            "struct": "tl",
            "package": "tlul_pkg",
            "type": "req_rsp",
            "act": act,
        }
        return inter_signal

    def create_inter_signal_list(xar):
        isl = []
        for i, node in enumerate(xbar.hosts, 1):
            inter_signal = create_inter_signal(node.name, "rsp")
            isl.append(inter_signal)
        for i, node in enumerate(xbar.devices, 1):
            inter_signal = create_inter_signal(node.name, "req")
            isl.append(inter_signal)
        return isl

    for obj in top["xbar"]:
        objname = obj["name"]
        xbar = tlgen.validate(obj)
        if not tlgen.elaborate(xbar):
            log.error(f"Elaboration of xbar {objname} failed:\n" +
                      repr(vars(xbar)))
            raise SystemExit(sys.exc_info()[1])
        inter_signal_list = create_inter_signal_list(xbar)
        obj["inter_signal_list"] = inter_signal_list


def generate_xbars(top: ConfigT, out_path: Path) -> None:
    """Re-run validate and elaborate to generate the Xbar objects."""
    top_name = "top_" + top["name"]
    gencmd = (f"// util/topgen.py -t hw/{top_name}/data/{top_name}.hjson "
              f"-o hw/{top_name}/\n\n")

    for obj in top["xbar"]:
        objname = obj["name"]
        log.info(f"generating xbar {objname}")
        xbar_path = out_path / "ip" / f"xbar_{objname}" / "data" / "autogen"
        xbar_path.mkdir(parents=True, exist_ok=True)
        xbar = tlgen.validate(obj)
        xbar.ip_path = "/".join(["hw", top_name, "ip", "{dut}"])

        # Generate output of crossbar with complete fields
        xbar_hjson_path = xbar_path / f"xbar_{xbar.name}.gen.hjson"
        xbar_hjson_path.write_text(genhdr + gencmd +
                                   hjson.dumps(obj, for_json=True) + '\n')

        if not tlgen.elaborate(xbar):
            log.error("Elaboration failed." + repr(xbar))

        try:
            results = tlgen.generate(xbar, top_name)
        except:  # noqa: E722
            log.error(exceptions.text_error_template().render())

        ip_path = out_path / "ip" / f"xbar_{objname}"

        for filename, filecontent in results:
            filepath = ip_path / filename
            filepath.parent.mkdir(parents=True, exist_ok=True)
            with filepath.open(mode="w", encoding="UTF-8") as fout:
                fout.write(filecontent)

        dv_path = out_path / "ip" / f"xbar_{objname}" / "dv" / "autogen"
        dv_path.mkdir(parents=True, exist_ok=True)

        # generate testbench for xbar
        tlgen.generate_tb(xbar, dv_path, top_name)


def generate_ipgen(top: ConfigT, module: ConfigT, params: ParamsT,
                   out_path: Path) -> None:
    topname = top["name"]
    template_name = module["template_type"]
    module_name = module["type"]
    module_instance_name = params.get("module_instance_name")
    if module_instance_name and module_instance_name != module_name:
        raise ValueError(
            f"Unexpected module_instance_name: expected {module_name}, got "
            f"{module_instance_name}")
    uniq_name = uniquified_modules.get_uniq_name(template_name)
    if uniq_name and uniq_name != module_instance_name:
        raise ValueError(
            f"Unexpected uniquified name: expected {module_instance_name}, "
            f"got {uniq_name}")
    ipgen_render(module["template_type"], topname, params, out_path)


def _get_alert_handler_params(top: ConfigT, name: str) -> ParamsT:
    """Returns parameters for alert_hander ipgen from top config."""
    # default values
    esc_cnt_dw = 32
    accu_cnt_dw = 16
    # leave this constant
    n_classes = 4

    # Count number of alerts and LPGs, accepting lack of alert_lpgs in top.
    # They are added after the merge pass, so the ip_block won't have them.
    n_alerts = sum(a.get("width", 1) for a in top["alert"] if a.get("handler") == name)
    n_lpgs_int = len(top.get("alert_lpgs", []))
    n_lpgs = n_lpgs_int
    n_lpgs_incoming_offset = n_lpgs
    # Add incoming alerts and their LPGs
    for alerts in top['incoming_alert'].values():
        n_alerts += len(alerts)
        # Number of LPGs is maximum index + 1
        n_lpgs += max(alert['lpg_idx'] for alert in alerts) + 1

    if n_alerts < 1:
        # set number of alerts to 1 such that the config is still valid
        # that input will be tied off
        n_alerts = 1
        log.warning(f"{name} has no alerts attached to it; is it needed?")

    async_on = []
    async_on_format = "1'b{:01b}"
    lpg_map = []
    if n_lpgs:
        # format to print lpg indices in decimal format
        n_lpg_width = n_lpgs.bit_length()
        lpg_idx_format = f"{n_lpg_width}'d{{:d}}"

    for alert in top["alert"]:
        if alert["handler"] != name:
            continue

        for _ in range(alert["width"]):
            async_on.append(async_on_format.format(int(alert["async"])))
            if n_lpgs_int:
                lpg_map.append(lpg_idx_format.format(int(alert["lpg_idx"])))

    if "incoming_alert" in top:
        lpg_prev_offset = n_lpgs_incoming_offset
        for alerts in top['incoming_alert'].values():
            for alert in alerts:
                for _ in range(alert["width"]):
                    async_on.append(async_on_format.format(int(
                        alert["async"])))
                    lpg_map.append(
                        lpg_idx_format.format(lpg_prev_offset +
                                              int(alert["lpg_idx"])))
            lpg_prev_offset += max(alert['lpg_idx'] for alert in alerts) + 1
    module = lib.find_module(top["module"], name, use_base_template_type=False)

    n_esc_sev = module["param_decl"]["EscNumSeverities"]
    ping_cnt_dw = module["param_decl"]["EscPingCountWidth"]
    ipgen_params = get_ipgen_params(module)
    ipgen_params.update({
        "module_instance_name": module["type"],
        "n_alerts": n_alerts,
        "esc_cnt_dw": esc_cnt_dw,
        "accu_cnt_dw": accu_cnt_dw,
        "async_on": async_on,
        "n_classes": n_classes,
        "n_esc_sev": n_esc_sev,
        "ping_cnt_dw": ping_cnt_dw,
        "n_lpg": n_lpgs,
        "lpg_map": lpg_map,
    })
    return ipgen_params


def generate_outgoing_alerts(top: ConfigT, out_path: Path) -> None:
    log.info("Generating outgoing alert definitions")

    def render_template(template_path: Path, rendered_path: Path,
                        **other_info):
        template_contents = generate_top(top, None, str(template_path),
                                         **other_info)

        rendered_path.parent.mkdir(exist_ok=True, parents=True)
        with rendered_path.open(mode="w", encoding="UTF-8") as fout:
            fout.write(template_contents)

    for alert_group, alerts in top['outgoing_alert'].items():
        # Outgoing alert definition
        # 'outgoing_alerts.hjson.tpl' ->
        # 'data/autogen/outgoing_alerts_{alert_group}.hjson'
        render_template(TOPGEN_TEMPLATE_PATH / 'outgoing_alerts.hjson.tpl',
                        out_path / 'data' / 'autogen' /
                        f'outgoing_alerts_{alert_group}.hjson',
                        alert_group=alert_group,
                        alerts=alerts)


def generate_outgoing_interrupts(top: ConfigT, out_path: Path) -> None:
    log.info("Generating outgoing interrupt definitions")

    def render_template(template_path: Path, rendered_path: Path,
                        **other_info):
        template_contents = generate_top(top, None, str(template_path),
                                         **other_info)

        rendered_path.parent.mkdir(exist_ok=True, parents=True)
        with rendered_path.open(mode="w", encoding="UTF-8") as fout:
            fout.write(template_contents)

    for interrupt_group, interrupts in top["outgoing_interrupt"].items():
        # Outgoing interrupt definition
        # "outgoing_interrupts.hjson.tpl" ->
        # "data/autogen/outgoing_interrupts_{interrupt_group}.hjson"
        render_template(TOPGEN_TEMPLATE_PATH / "outgoing_interrupts.hjson.tpl",
                        out_path / "data" / "autogen" /
                        f"outgoing_interrupts_{interrupt_group}.hjson",
                        interrupt_group=interrupt_group,
                        interrupts=interrupts)


def _get_rv_plic_params(top: ConfigT, name: str) -> ParamsT:
    """Gets parameters for plic ipgen from top config."""
    # Get this PLIC instance
    module = lib.find_module_by_name(top["module"], name)

    # Count number of interrupts
    # Interrupt source 0 is tied to 0 to conform RISC-V PLIC spec.
    # So, total number of interrupts are the number of entries in the list + 1
    num_srcs = 1
    for intr in top["interrupt"]:
        if intr.get("plic") == name:
            num_srcs += int(intr["width"]) if "width" in intr else 1

    num_targets = len(module.get("targets", []))
    uniquified_modules.add_module(module["template_type"], module["type"])

    if num_srcs <= 1:
        log.warning(f"no interrupts are connected to {name}, is it needed?")

    if num_srcs > 1024:
        log.error(f"RISC-V PLIC Error: Configured interrupt sources ({num_srcs}) "
                  "exceed the maximum of 1024.")
        return

    if num_targets < 1:
        log.warning(f"{name} specifies no targets, is it needed?")

    ipgen_params = get_ipgen_params(module)
    ipgen_params.update({
        "module_instance_name": name,
        "src": num_srcs,
        "target": num_targets,
        "prio": 3,
    })
    return ipgen_params


def generate_regfile_from_path(hjson_path: Path,
                               generated_rtl_path: Path) -> None:
    """Generate RTL register file and lint-only top from path and check countermeasure labels"""
    obj = IpBlock.from_path(str(hjson_path), [])

    # If this block has countermeasures, we grep for RTL annotations in
    # all .sv implementation files and check whether they match up
    # with what is defined inside the Hjson.
    sv_files = generated_rtl_path.glob("*.sv")
    rtl_names = CounterMeasure.search_rtl_files(sv_files)
    obj.check_cm_annotations(rtl_names, str(hjson_path))
    gen_rtl.gen_rtl(obj, str(generated_rtl_path))
    if gen_lint_top.gen_lint_top(obj, str(generated_rtl_path.parent / 'lint')):
        sys.exit(1)
    if gen_sec_cm_testplan.gen_sec_cm_testplan(obj, hjson_path.parent):
        sys.exit(1)


def _pinmux_io_name(io: Dict) -> str:
    """Returns the name of a pinmux IO including the bit index of a multibit signal."""
    return io['name'] + (f"[{io['idx']}]" if io['idx'] >= 0 else '')


def _gen_mio_periphs(top: ConfigT) -> Tuple[List[Dict], List[Dict]]:
    """Get the connectivity of the muxed peripheral inputs and outputs.

    Returns two lists of dicts, one entry per MIO peripheral input and output ordered by its
    INSEL/OUTSEL index. Each dict has the keys name, pads, partition, and optionally default_pad
    (pad index) or default_const (raw value) if the top defines a default muxing option. pads lists
    the indices of the MIO pads the signal can be muxed to. An empty list means all MIO pads.
    partition defines in which pinmux partition the muxing logic is placed. An input with an empty
    follower or a follower handled by the other partition is muxed in both partitions. The pinmux
    template checks the values."""

    pinmux = top["pinmux"]
    mio_pad_idx = {pad['name']: pad['idx'] for pad in top['pinout']['pads']
                   if pad['connection'] == 'muxed'}

    mio_periph_ins = []
    mio_periph_outs = []
    for io in sorted(pinmux['ios'], key=lambda io: io['glob_idx']):
        if io['connection'] != 'muxed':
            continue

        # An empty list means all MIO pads. Non-muxable pads are not supported. Such a
        # misconfiguration is reported by validate, skip them here.
        pads = [mio_pad_idx[pad] for pad in io['pads'] if pad in mio_pad_idx]

        name = _pinmux_io_name(io)
        io_partition = lib.get_pinmux_cio_partition(top, io['domain'])
        # If a CIO has a follower, the input is also muxed in the partition of its follower. An
        # empty follower muxes it in both partitions.
        input_partition = io_partition
        if io.get('follower') == '':
            input_partition = lib.PART_BOTH
        elif 'follower' in io:
            follower_partition = lib.get_pinmux_cio_partition(top, io['follower_domain'])
            if follower_partition != io_partition:
                input_partition = lib.PART_BOTH
        periph_in = {'name': name, 'pads': pads, 'partition': input_partition}
        periph_out = {'name': name, 'pads': pads, 'partition': io_partition}

        default = io.get('default')
        if isinstance(default, str):
            # Unknown pads are reported by validate, skip them here.
            if default in mio_pad_idx:
                periph_in['default_pad'] = periph_out['default_pad'] = mio_pad_idx[default]
        elif default is not None:
            # A constant only defines the INSEL reset value. Pass it for pure outputs too, the
            # template rejects it.
            periph_in['default_const'] = default
            if io['type'] == 'output':
                periph_out['default_const'] = default

        # io type is view from peripheral (hjson).
        if io['type'] in ['input', 'inout']:
            mio_periph_ins.append(periph_in)
        if io['type'] in ['output', 'inout']:
            mio_periph_outs.append(periph_out)

    return mio_periph_ins, mio_periph_outs


def _get_dio_pads(top: ConfigT) -> List[Tuple[Dict, Optional[Dict]]]:
    """Get the (io, pad) tuple of each DIO, ordered by the DIO index.

    pad is None for manual DIOs because it is not clear to which pad they are connected to.
    """
    dios = sorted((io for io in top['pinmux']['ios'] if io['connection'] != 'muxed'),
                  key=lambda io: io['glob_idx'])
    pads = {pad['name']: pad for pad in top['pinout']['pads']}
    # Invalid pads lists are reported by validate.
    return [(io, pads.get(io['pads'][0]) if io['connection'] == 'direct' and io['pads'] else None)
            for io in dios]


def _gen_dio_partitions(top: ConfigT) -> List[Tuple[str, str]]:
    """For each DIO get the pinmux partition to which the peripheral is connected.

    Returns a list of (name, partition) tuples ordered by the DIO index. A DIO connects to a single
    peripheral, manual DIOs included, so the peripheral defines the partition of the DIO."""
    return [(_pinmux_io_name(io), lib.get_pinmux_cio_partition(top, io['domain']))
            for io, _ in _get_dio_pads(top)]


def _gen_pad_attr_resvals(
        top: ConfigT) -> Tuple[List[Tuple[str, Dict]], List[Tuple[str, Dict]]]:
    """Get the reset values of the pad attributes defined by the pinout of the top.

    Returns a list of (name, attrs) tuples for the MIO pads and one for the DIOs, ordered by their
    PAD_ATTR CSR index. The attrs are passed as defined in the hjson. Pads without attrs and manual
    DIOs get an empty dict.
    """
    mio_attrs = [(pad['name'], pad.get('attrs', {}))
                 for pad in top['pinout']['pads'] if pad['connection'] == 'muxed']
    dio_attrs = [(pad['name'], pad.get('attrs', {})) if pad else (io['name'], {})
                 for io, pad in _get_dio_pads(top)]
    return mio_attrs, dio_attrs


def _gen_pad_wakeup(top: ConfigT) -> Tuple[List[bool], List[bool]]:
    """Get the pads the wakeup detectors can sample as defined by the pinout of the top.

    Returns a list of bools for the MIO pads and one for the DIOs, ordered by their
    WKUP_DETECTOR_PADSEL index. The values are passed as defined in the hjson.

    A special case are manual DIOs / manual pads. For manual pads no DIO index is allocated and
    also it is unknown to which DIO they connect. So topgen allows to define wakeup on manual
    signals instead (they get a DIO index).
    """
    mio_wakeup = [pad.get('wakeup', False)
                  for pad in top['pinout']['pads'] if pad['connection'] == 'muxed']
    # Take information from pad for direct pads and from IO (signal) for manual signals.
    dio_wakeup = [pad.get('wakeup', False) if pad else io.get('wakeup', False)
                  for io, pad in _get_dio_pads(top)]
    return mio_wakeup, dio_wakeup


def _get_pinmux_params(top: ConfigT) -> ParamsT:
    """Gets parameters for pinmux ipgen from top config."""
    # Generation without pinmux and pinout configuration is not supported.
    assert "pinmux" in top
    assert "pinout" in top

    pinmux = top["pinmux"]

    # Get number of wakeup detectors
    if "num_wkup_detect" in pinmux:
        num_wkup_detect = pinmux["num_wkup_detect"]
    else:
        num_wkup_detect = 1

    if num_wkup_detect <= 0:
        # TODO: add support for no wakeup counter case
        log.error("Topgen does currently not support generation of a top " +
                  "without DIOs.")
        return

    if "wkup_cnt_width" in pinmux:
        wkup_cnt_width = pinmux["wkup_cnt_width"]
    else:
        wkup_cnt_width = 8

    if wkup_cnt_width <= 1:
        log.error("Wakeup counter width must be greater equal 2.")
        return

    # MIO Pads
    n_mio_pads = pinmux["io_counts"]["muxed"]["pads"]

    # Total inputs/outputs
    # Reuse the counts from the merge phase
    n_mio_periph_in = (pinmux["io_counts"]["muxed"]["inouts"] +
                       pinmux["io_counts"]["muxed"]["inputs"])
    n_mio_periph_out = (pinmux["io_counts"]["muxed"]["inouts"] +
                        pinmux["io_counts"]["muxed"]["outputs"])
    n_dio_periph_in = (pinmux["io_counts"]["dedicated"]["inouts"] +
                       pinmux["io_counts"]["dedicated"]["inputs"])
    n_dio_periph_out = (pinmux["io_counts"]["dedicated"]["inouts"] +
                        pinmux["io_counts"]["dedicated"]["outputs"])
    n_dio_pads = (pinmux["io_counts"]["dedicated"]["inouts"] +
                  pinmux["io_counts"]["dedicated"]["inputs"] +
                  pinmux["io_counts"]["dedicated"]["outputs"])

    # Generation with zero MIO/DIO pads is currently not supported.
    assert (n_mio_pads > 0)
    assert (n_dio_pads > 0)

    # Determine the MIO muxing connectivity
    mio_periph_ins, mio_periph_outs = _gen_mio_periphs(top)

    # Determine the reset values of the pad attribute CSRs.
    mio_pad_attr_resvals, dio_pad_attr_resvals = _gen_pad_attr_resvals(top)

    # Determine the partition of each DIO.
    dio_partitions = _gen_dio_partitions(top)

    # Determine the pads the wakeup detectors can sample.
    mio_pad_wakeup, dio_pad_wakeup = _gen_pad_wakeup(top)

    log.info("Generating pinmux with following info from hjson:")
    log.info("num_wkup_detect:  %d" % num_wkup_detect)
    log.info("wkup_cnt_width:   %d" % wkup_cnt_width)
    log.info("n_mio_pads:       %d" % n_mio_pads)
    log.info("n_mio_periph_in:  %d" % n_mio_periph_in)
    log.info("n_mio_periph_out: %d" % n_mio_periph_out)
    log.info("n_dio_periph_in:  %d" % n_dio_periph_in)
    log.info("n_dio_periph_out: %d" % n_dio_periph_out)
    log.info("n_dio_pads:       %d" % n_dio_pads)

    # Get the pinmux instance
    pinmux_module = lib.find_module(top["module"], "pinmux")
    ipgen_params = get_ipgen_params(pinmux_module)
    ipgen_params.update({
        "n_wkup_detect": num_wkup_detect,
        "wkup_cnt_width": wkup_cnt_width,
        "n_mio_pads": n_mio_pads,
        "n_mio_periph_in": n_mio_periph_in,
        "n_mio_periph_out": n_mio_periph_out,
        "mio_periph_ins": mio_periph_ins,
        "mio_periph_outs": mio_periph_outs,
        "mio_pad_attr_resvals": mio_pad_attr_resvals,
        "n_dio_pads": n_dio_pads,
        "dio_pad_attr_resvals": dio_pad_attr_resvals,
        "dio_partitions": dio_partitions,
        "mio_pad_wakeup": mio_pad_wakeup,
        "dio_pad_wakeup": dio_pad_wakeup,
        "n_dio_periph_in": n_dio_periph_in,
        "n_dio_periph_out": n_dio_periph_out,
        "enable_usb_wakeup": pinmux['enable_usb_wakeup'],
        "enable_strap_sampling": pinmux['enable_strap_sampling'],
        "enable_rram_tap": pinmux.get('enable_rram_tap', False),
        "enable_boundary_scan_bypass": pinmux.get('enable_boundary_scan_bypass', False),
    })
    return ipgen_params


def _get_pwrmgr_params(top: ConfigT) -> ParamsT:
    """Extracts parameters for pwrmgr ipgen."""
    # Count number of wakeups
    n_wkups = len(top["wakeups"])
    log.info("Found {} wakeup signals".format(n_wkups))

    if n_wkups < 1:
        n_wkups = 1
        log.warning(
            "The design has no wakeup sources. Low power not supported.")

    # Count number of reset requests
    n_rstreqs = len(top["reset_requests"]["peripheral"])
    log.info("Found {} reset request signals".format(n_rstreqs))

    if n_rstreqs < 1:
        n_rstreqs = 1
        log.warning("The design has no reset request sources. "
                    "Reset requests are not supported.")

    n_rom_ctrl = lib.num_rom_ctrl(top['module'])
    assert n_rom_ctrl > 0

    # Add another artificial ROM_CTRL input to allow IBEX halting that input
    if top['power'].get('halt_ibex_via_rom_ctrl', False):
        n_rom_ctrl += 1

    clocks = top["clocks"]
    assert isinstance(clocks, Clocks)
    src_clks = [obj.name for obj in clocks.srcs.values() if not obj.aon]

    pwrmgr = lib.find_module(top["module"], "pwrmgr")
    ipgen_params = get_ipgen_params(pwrmgr)
    ipgen_params.update({
        "NumWkups": n_wkups,
        "Wkups": top["wakeups"],
        "NumRstReqs": n_rstreqs,
        "rst_reqs": top["reset_requests"],
        "wait_for_external_reset": top['power']['wait_for_external_reset'],
        "NumRomInputs": n_rom_ctrl,
        "has_aon_clk": any(obj.aon for obj in clocks.srcs.values()),
        "src_clks": src_clks
    })
    return ipgen_params


def _get_rstmgr_params(top: ConfigT) -> ParamsT:
    """Extracts parameters for rstmgr ipgen."""
    # Parameters needed for generation
    reset_obj = top["resets"]

    # The original resets dict is transformed to the reset class
    assert isinstance(reset_obj, Resets)

    # unique clocks
    clks = reset_obj.get_clocks()
    clocks = top["clocks"]
    assert isinstance(clocks, Clocks)
    src_freqs = {sv.name: sv.freq for sv in clocks.srcs.values()}
    src_freqs.update({dv.name: dv.freq for dv in clocks.derived_srcs.values()})
    # Create a dictionary indexed by clks containing their frequency.
    clk_freqs = {clk: src_freqs[clk] for clk in clks}

    # resets sent to reset struct
    output_rsts = reset_obj.get_top_resets()

    # sw controlled resets: dict indexed by device containing the clock
    sw_rsts = OrderedDict([(r.name, r.clock.name)
                           for r in reset_obj.get_sw_resets()])
    # rst_ni. The rstmgr's registers, and hence its reset tree, live in the
    # primary partition.
    rstmgr = find_module(top["module"], "rstmgr")
    rst_ni = rstmgr["reset_connections"]

    # leaf resets
    leaf_rsts = reset_obj.get_generated_resets()

    # Number of reset requests
    n_rstreqs = len(top["reset_requests"]["peripheral"])

    # Will connect to alert_handler
    with_alert_handler = lib.find_module(top['module'],
                                         'alert_handler') is not None

    # Tell the templates which partition generates each reset and which partitions output it.
    # Check that the rstmgr is split, and that it can generate each of its resets.
    lib.validate_split_rstmgr(top)
    # Record the partitions that output each reset.
    outs = lib.get_rstmgr_reset_out_partitions(top)
    shadowed_outs = lib.get_rstmgr_shadowed_out_partitions(top)

    def with_outputs(rst):
        """Return a reset as a dict, with the partition that generates it and the partitions
        that output it, by power domain."""
        ret = rst._asdict()
        ret["partition"] = {d: lib.get_rstmgr_reset_partition(top, rst.name, d)
                            for d in rst.domains}
        ret["out_partitions"] = {d: outs[(rst.name, d)] for d in rst.domains}
        if rst.shadowed:
            ret["out_partitions_shadowed"] = {d: shadowed_outs[(rst.name, d)] for d in rst.domains}
        return ret
    # Record both for the output resets and the leaf resets.
    output_rsts = [with_outputs(r) for r in output_rsts]
    leaf_rsts = [with_outputs(r) for r in leaf_rsts]

    ipgen_params = get_ipgen_params(rstmgr)
    ipgen_params.update({
        "clk_freqs": clk_freqs,
        # The always-on source clock, which the top marks aon: yes.
        "aon_clock": lib.get_aon_clock(top),
        "reqs": top["reset_requests"],
        "power_domains": top["power"]["domains"],
        "num_rstreqs": n_rstreqs,
        "sw_rsts": sw_rsts,
        "output_rsts": output_rsts,
        "leaf_rsts": leaf_rsts,
        "rst_ni": rst_ni['rst_ni']['name'],
        "export_rsts": top["exported_rsts"],
        "with_alert_handler": with_alert_handler,
        # The source of the bus clock, clk_i. The secondary partition of the rstmgr resets the
        # record of ERR_CODE with the lc leaf reset that it generates on this clock.
        "bus_clk": lib.clock_src_name(rstmgr["clock_srcs"]["clk_i"]),
        # The source of the POR clock, clk_por_i. The secondary partition of the rstmgr resets
        # RESET_INFO with the POR leaf reset that it generates on this clock. The rstmgr requires
        # the same source as the bus clock, because some signals pass between the two clocks without
        # synchronization.
        "por_clk": lib.clock_src_name(rstmgr["clock_srcs"]["clk_por_i"]),
    })
    return ipgen_params


def _get_flash_ctrl_params(top: ConfigT) -> ParamsT:
    """Extracts parameters for flash_ctrl ipgen."""

    # Parameters needed for generation
    flash_mems = find_modules(top["module"], "flash_ctrl", True)
    if len(flash_mems) > 1:
        log.error("This design does not currently support multiple flashes")
        return
    elif len(flash_mems) == 0:
        raise ValueError(
            "In _get_flash_ctrl_params for design with no flash_ctrl")

    ipgen_params = get_ipgen_params(flash_mems[0])
    ipgen_params.update(vars(flash_mems[0]["memory"]["mem"]["config"]))
    # Additional parameters not provided in the top config.
    ipgen_params.update({
        "metadata_width": 12,
        "info_types": 3,
        "infos_per_bank": [10, 1, 2],
    })

    ipgen_params.pop('base_addrs', None)
    return ipgen_params


def _get_otp_ctrl_params(top: ConfigT,
                         out_path: Path) -> ParamsT:

    def has_nvm_keys(parts, path) -> bool:
        """Determines if the SECRET1 partition has nvm key seeds.

        This assumes the nvm keys are in the secret1 partition, and are
        named "nvm*key_seed" (case doesn't matter). If in some future
        otp mmap the location of these keys changes we can revisit this
        detection.
        """
        for p in parts:
            if p["name"].lower() == "secret1":
                secret1_partition = p
                break
        else:
            raise ValueError(f"SECRET1 partition not found in {path}")
        nvm_keys = [i for i in secret1_partition["items"]
                    if i["name"].lower().startswith("nvm")
                    and i["name"].lower().endswith("key_seed")]
        return len(nvm_keys) > 0

    def get_param(name: str, param_list: List[Dict[str, Any]]) -> Dict[str, Any]:
        for p in param_list:
            if p["name"] == name:
                return p
        raise ValueError(f"Parameter {name} not found in {param_list}")

    """Returns the parameters extracted from the otp_mmap.hjson file."""
    otp_mmap_path = out_path / "data" / "otp" / "otp_ctrl_mmap.hjson"
    otp_mmap = OtpMemMap.from_mmap_path(otp_mmap_path, generate_fresh_keys=True).config
    enable_nvm_keys = has_nvm_keys(otp_mmap["partitions"], otp_mmap_path)
    otp_ctrl = lib.find_module(top["module"], "otp_ctrl")

    # Add the full and non-sanitized OTP map for a later dump to the secrets file.
    otp_ctrl["otp_mmap"] = deepcopy(otp_mmap)

    # Now inject the Key/digest/IV/PartInv into the "extdata" randtype params
    # The param list might not be available on the first pass. Only propagate
    # the values if the param list is available.
    if "param_list" in otp_ctrl:
        for i, key in enumerate(otp_mmap["scrambling"]["keys"]):
            p = get_param(f"RndCnstScrmblKey{i}", otp_ctrl["param_list"])
            p["default"] = hex(int(key["value"]))
            key["value"] = "<random>"

        for i, digest in enumerate(otp_mmap["scrambling"]["digests"]):
            p = get_param(f"RndCnstDigestConst{i}", otp_ctrl["param_list"])
            p["default"] = hex(int(digest["cnst_value"]))
            digest["cnst_value"] = "<random>"

        for i, digest in enumerate(otp_mmap["scrambling"]["digests"]):
            p = get_param(f"RndCnstDigestIV{i}", otp_ctrl["param_list"])
            p["default"] = hex(int(digest["iv_value"]))
            digest["iv_value"] = "<random>"

        # Parse the part_inv_default data from the OTP map into a simple dict that we can use
        # when rendering the random constant package.
        part_inv_data = []
        rev_partitions = otp_mmap["partitions"][::-1]
        offset = int(rev_partitions[0]["offset"]) + int(rev_partitions[0]["size"])
        for part in rev_partitions:
            # The partition alignment can leave a gap between two partitions.
            gap = offset - part["offset"] - part["size"]
            if gap:
                part_inv_data.append({
                    "size": gap * 8,
                    "items": [{
                        "comment": "unallocated space",
                        "size": gap * 8,
                        "inv_default": 0
                    }]
                })
                offset -= gap
            part_data = {
                "size": part["size"] * 8,
                "items": []
            }
            for item in part["items"][::-1]:
                if offset != item["offset"] + item["size"]:
                    part_data["items"].append({
                        "comment": "unallocated space",
                        "size": (offset - item["size"] - item["offset"]) * 8,
                        "inv_default": 0
                    })
                    offset = item["offset"] + item["size"]
                part_data["items"].append({
                    "size": item["size"] * 8,
                    "inv_default": item["inv_default"]
                })
                # Sanitize the seed dependent inv_default values.
                if item["inv_default"] != 0:
                    item["inv_default"] = "<random>"
                offset -= item["size"]
            part_inv_data.append(part_data)

        p = get_param("RndCnstPartInvDefault", otp_ctrl["param_list"])
        p["default"] = part_inv_data

    ipgen_params = get_ipgen_params(otp_ctrl)
    ipgen_params.update({
        "otp_mmap": otp_mmap,
        "enable_nvm_key": enable_nvm_keys,
    })
    return ipgen_params


def _get_ac_range_check_params(top: ConfigT) -> ParamsT:
    """Extracts parameters for ac_range_check ipgen."""
    # Determine RACL params from the top-level config, otherwise use ipgen's
    # default values
    racl_params = {}
    if "racl_config" in top:
        racl_params = {
            "nr_role_bits": top["racl"]["nr_role_bits"],
            "nr_ctn_uid_bits": top["racl"]["nr_ctn_uid_bits"]
        }

    # Get the AC Range Check instance
    module = lib.find_module(top['module'], 'ac_range_check')
    uniquified_modules.add_module(module["template_type"], module["type"])
    ipgen_params = get_ipgen_params(module)
    ipgen_params.update(racl_params)
    ipgen_params.update({
        "module_instance_name": module["type"]
    })
    return ipgen_params


def _get_racl_params(top: ConfigT) -> ParamsT:
    """Extracts parameters for racl_ctrl ipgen."""
    module = lib.find_module(top["module"], "racl_ctrl")
    racl_group = module.get("ipgen_params", {}).get("racl_group", "Null")
    if len(top["racl"]["policies"]) == 1:
        # If there is only one set of policies, take the first one
        policies = list(top["racl"]["policies"].values())[0]
    else:
        # More than one policy, we need to find the matching set of policies
        policies = top["racl"]["policies"][racl_group]

    num_subscribing_ips = defaultdict(int)
    for m in top["module"]:
        racl_mappings = m.get("racl_mappings", {})

        for group in set(
            mapping['racl_group'] for mapping in racl_mappings.values()
        ):
            num_subscribing_ips[group] += 1

    uniquified_modules.add_module(module["template_type"], module["type"])
    ipgen_params = get_ipgen_params(module)
    ipgen_params.update({
        "module_instance_name": module["type"],
        "nr_role_bits": top["racl"]["nr_role_bits"],
        "nr_ctn_uid_bits": top["racl"]["nr_ctn_uid_bits"],
        "nr_policies": top["racl"]["nr_policies"],
        'nr_subscribing_ips': num_subscribing_ips[racl_group],
        "racl_group": racl_group,
        "policies": policies
    })
    return ipgen_params


def _get_basic_ipgen_params(topcfg: Dict[str, object], template_type: str) -> Dict[str, object]:
    """Extracts parameters for given ipgen IP."""
    module = lib.find_module(topcfg["module"], template_type)
    uniquified_modules.add_module(module["template_type"], module["type"])

    ipgen_params = get_ipgen_params(module)
    ipgen_params.update({
        "module_instance_name": module["type"]
    })
    return ipgen_params


def generate_top_only(top_only_dict: List[str], out_path: Path, top_name: str) -> None:
    """Generate the regfile for top_only IPs."""
    log.info("Generating top only modules")

    for ip in top_only_dict:
        ip_out_path = out_path / "ip" / ip
        hjson_path = ip_out_path / "data" / f"{ip}.hjson"
        genrtl_dir = ip_out_path / "rtl"
        genrtl_dir.mkdir(parents=True, exist_ok=True)
        log.info(f"Generating registers for top module {ip}, hjson: "
                 f"{hjson_path}, output: {genrtl_dir}")
        generate_regfile_from_path(hjson_path, genrtl_dir)


def generate_top_ral(topname: str, top: ConfigT, name_to_block: IpBlocksT,
                     dv_base_names: List[str], out_path: str) -> None:
    # construct top ral block
    regwidth = int(top["datawidth"])
    assert regwidth % 8 == 0

    # Generate a map from instance name to the block that it instantiates,
    # together with a map of interface addresses.
    inst_to_block: Dict[str, str] = {}
    inst_to_domain: Dict[str, str] = {}
    if_addrs: Dict[Tuple[str, Optional[str]], int] = {}
    attrs: Dict[str, str] = {}

    for module in top["module"]:
        inst_name = module["name"]
        block_name = module["type"]
        block_domain = module["domain"]
        block = name_to_block[block_name]
        if "attr" in module:
            attrs[inst_name] = module["attr"]

        inst_to_block[inst_name] = block_name
        inst_to_domain[inst_name] = block_domain

    # The top-level might customise modules that it instantiates with a dict
    # under the "memory" key. If a module gets instantiated twice with
    # different customisations, we'll need to define a type for each and give
    # them different names.
    #
    # Compute a map from type name to a list of pairs (mod_name, maybe_block)
    # where mod_name is the name of a module instance and block is either None
    # (if that instance was not customised) or an IpBlock that describes the
    # customised version of the type.
    overrides: dict[str, list[tuple[str, None | IpBlock]]] = defaultdict(list)
    for mod_instance in top["module"]:
        mod_name = mod_instance.get("name")
        type_name = mod_instance.get("type")
        maybe_block = get_overridden_block(mod_instance, name_to_block, regwidth)

        overrides[type_name].append((mod_name, maybe_block))

    # Now work through the named types in overrides and update the block types
    # to match.
    for type_name, overrides_for_type in overrides.items():
        original_mod_names: list[str] = []
        other_values: list[tuple[str, IpBlock]] = []
        for mod_name, maybe_block in overrides_for_type:
            if maybe_block is None:
                original_mod_names.append(mod_name)
            else:
                other_values.append((mod_name, maybe_block))

        # If other_values is empty, there were no overrides for the block
        # called type_name and there is nothing to do.
        if not other_values:
            continue

        # If original_mod_names is empty and other_values has only one item
        # then the type was used exactly once and was customised that time. In
        # which case, we can just override the old type with the customized
        # one.
        if len(other_values) == 1 and not original_mod_names:
            name_to_block[type_name] = other_values[0][1]
            continue

        # This is the interesting case. There are multiple instances of the
        # type and at least one of them is customised.
        std_type_name = f"standard_{type_name}"
        name_to_block[std_type_name] = name_to_block[type_name]
        del name_to_block[type_name]

        for mod_name in original_mod_names:
            inst_to_block[mod_name] = std_type_name

        for mod_name, new_block in other_values:
            new_type_name = f"{mod_name}_{type_name}"
            if new_type_name in name_to_block:
                msg = (f"When customizing {type_name} for the module "
                       f"{mod_name}, we would like to define a type called "
                       f"{new_type_name}. But that type already has a block.")
                raise ValueError(msg)

            name_to_block[new_type_name] = new_block
            inst_to_block[mod_name] = new_type_name

    # Now that all the blocks have been adjusted as necessary and given memory
    # windows, compute an appropriate if_addrs list to pass to the Top
    # constructor.
    for module in top["module"]:
        inst_name = module["name"]
        type_name = inst_to_block[inst_name]
        block = name_to_block[type_name]

        for if_name in block.reg_blocks:
            base_addrs = module["base_addrs"].get(if_name)

            # If this interface has no base address, that's fine: it just means
            # that the interface isn't being connected in this top-level. For
            # example, the Earlgrey top-level doesn't connect the DMI TLUL
            # interface (but Darjeeling does).
            if base_addrs is None:
                continue

            if_addr = {asid: int(addr, 0)
                       for (asid, addr) in base_addrs.items()}
            if_addrs[(inst_name, if_name)] = if_addr

    addr_spaces = {addr_space["name"] for addr_space in top["addr_spaces"]}
    chip = Top(topname, regwidth, addr_spaces, name_to_block, inst_to_block, inst_to_domain,
               if_addrs, [], attrs)

    # generate the top ral model with template
    return gen_dv(chip, dv_base_names, str(out_path))


def get_overridden_block(mod_instance: dict[str, object],
                         name_to_block: IpBlocksT,
                         regwidth: int) -> IpBlock | None:
    """Return an overridden version of the block for an instance if there is one.

    If the instance doesn't define "memory" (which defines a window for the
    memory on the block) then this returns None. If it *does* define "memory",
    maybe_block returns a customised version of the block.

    Args:

      mod_instance:  A dictionary describing the instance of the module (parsed
                     from hjson by topgen).

      name_to_block: A map from type name to IpBlock object.

      regwidth:      The number of bits per register.
    """
    mod_name = mod_instance.get("name")
    if not mod_name:
        raise ValueError("Module instance does not have a nonempty name.")

    type_name = mod_instance.get("type")
    if not type_name:
        msg = f"Module instance called {mod_name} has no type."
        raise ValueError(msg)

    new_windows = mod_instance.get("memory", {})

    # Note that this considers there to be no specialised windows if the
    # "memory" field is an empty dictionary. This is necessary because the
    # function gets called on instances that may have attributes that are then
    # applied to the instance by calling the elaborate_instance() function.
    # That function, in turn, always defines an empty list for "memory" if
    # there wasn't one before.
    if not new_windows:
        return None

    if not isinstance(new_windows, dict):
        msg = ("Module instance has a memory field that is not a dict. "
               f"It is actually: {new_windows}")
        raise TypeError(msg)

    # We *do* have a customisation for the memory for this block. Take a copy
    # of the thing that is being modified, which should be an IpBlock.
    old_block = name_to_block.get(type_name)
    if old_block is None:
        msg = (f"Module instance called {mod_name} specifies a type name of "
               f"{type_name}, but that is not in name_to_block.")
        raise ValueError(msg)

    if not isinstance(old_block, IpBlock):
        msg = f"Block for type name {type_name} is not an IpBlock."
        raise TypeError(msg)

    where = (f"in the override for the module type {type_name} "
             f"in module instance {mod_name}")

    new_block = deepcopy(old_block)
    customize_memories(new_block, new_windows, regwidth, where)
    return new_block


def customize_memories(block: IpBlock,
                       new_windows: dict[str, dict],
                       regwidth: int,
                       where: str) -> None:
    """Update the memories in block with the overridden windows.

    This operates in place on block, modifying it by adding the windows
    described in new_windows.

    Args:

      block:       The IpBlock to configure (in place)

      new_windows: A map from memory name to a dictionary defining a window
                   that should be used for the memory (instead of whatever was
                   there before).

      regwidth:    The register width in bits (controls the generated windows).

      where:       A description of where the override is being made (for error
                   messages).
    """
    for mem_name, win_desc in new_windows.items():
        memory = block.memories.get(mem_name)
        if memory is None:
            msg = (f"Cannot add window to the memory called {mem_name} "
                   f"{where}: that block doesn't declare "
                   "a memory with that name.")
            raise ValueError(msg)

        # We only support memories with at most a single window (if there are
        # several, we don't know which one to customise)
        if len(memory.windows) > 1:
            msg = (f"Cannot set a window for the memory called {mem_name} "
                   f"{where}: the block defines multiple windows for that "
                   f"memory, so topgen doesn't know which to configure.")
            raise ValueError(msg)

        # This is the new window to use
        addrsep = (regwidth + 7) // 8
        new_window: Window = create_mem(mem_name, win_desc, addrsep, regwidth)

        # If there was a window before, check that it is consistent with the
        # new one.
        if memory.windows:
            win_where = f"at the window for memory called {mem_name} {where}"
            check_windows_consistent(memory.windows[0], new_window, win_where)

        memory.windows = [new_window]

        # The RAL template doesn't currently know about memories, but it *does*
        # know about windows to memory blocks. To represent the memory, we
        # create an register block with no registers but with the window we
        # just defined.
        if_name = mem_name
        block.reg_blocks[if_name] = reg_block.RegBlock(regwidth, params.ReggenParams(),
                                                       windows = memory.windows)


def check_windows_consistent(old_window: Window, new_window: Window, where: str) -> None:
    """Raise an error if the two windows aren't consistent.

    Args:

      old_window: The window that is being overridden.

      new_window: The replacement for old_window.

      where:      A description of where the override is being made (for error
                  messages).
    """
    # Check we end up with the same number of "items" in the window (the window
    # size divided by addrsep)
    if new_window.items != old_window.items:
        msg = (f"Mismatch in number of items in the window (overriding "
               f"{old_window.items} with {new_window.items}) {where}.")
        raise ValueError(msg)

    # Check the byte_write setting matches
    if new_window.byte_write != old_window.byte_write:
        msg = (f"Mismatch in byte_write setting in the window (overriding "
               f"{old_window.byte_write} with {new_window.byte_write}) "
               f"{where}.")
        raise ValueError(msg)

    # Check the data_intg_passthru setting matches
    if new_window.data_intg_passthru != old_window.data_intg_passthru:
        msg = (f"Mismatch in data_intg_passthru setting in the window "
               f"(overriding {old_window.data_intg_passthru} with "
               f"{new_window.data_intg_passthru}) {where}.")
        raise ValueError(msg)


def create_mem(name: str, item: dict[str, object], addrsep: int, regwidth: int) -> window.Window:
    byte_write = item.get("byte_write", "false").lower() == "true"
    data_intg_passthru = item.get("data_intg_passthru", "false").lower() == "true"

    item_size = item.get("size")
    if item_size is None:
        raise ValueError("Item describing memory window with no size")

    size_in_bytes = int(item_size, 0)
    num_regs = size_in_bytes // addrsep
    swaccess = access.SWAccess("top-level memory", item.get("swaccess", "rw"))

    return window.Window(name=name,
                         desc="(generated from top-level)",
                         unusual=False,
                         byte_write=byte_write,
                         data_intg_passthru=data_intg_passthru,
                         validbits=regwidth,
                         items=num_regs,
                         size_in_bytes=size_in_bytes,
                         offset=int(item.get("base_addr", "0"), 0),
                         swaccess=swaccess)


def generate_rust(topname, completecfg, name_to_block, out_path, version_stamp,
                  src_tree_top, topgen_template_path) -> None:
    # Template render helper
    def render_template(template_path: str, rendered_path: Path, **other_info):
        template_contents = generate_top(completecfg, name_to_block,
                                         str(template_path), **other_info)

        rendered_path.parent.mkdir(exist_ok=True, parents=True)
        with rendered_path.open(mode="w", encoding="UTF-8") as fout:
            fout.write(template_contents)

    # Create Rust output directory
    rsformat_dir = out_path / "sw/autogen/chip/"
    rsformat_dir.mkdir(parents=True, exist_ok=True)

    # Generating Rust device description for external sw usage
    render_template(topgen_template_path / 'toplevel_mod.rs.tpl',
                    rsformat_dir / 'mod.rs')

    for addr_space in completecfg['addr_spaces']:
        addr_space_suffix = lib.get_addr_space_suffix(addr_space)

        # The Rust file needs some complex information, so we initialize this
        # object to store it.
        rs_helper = TopGenRust(completecfg, name_to_block, version_stamp)

        # Generate Rust device-side files
        rsformat_dir = out_path / "sw/autogen/chip/"
        render_template(topgen_template_path / 'toplevel.rs.tpl',
                        rsformat_dir / f"top_{topname}{addr_space_suffix}.rs",
                        addr_space=addr_space['name'],
                        helper=rs_helper)

        # Generate Rust host-side files
        rsformat_dir = src_tree_top / 'sw/host/ot_hal/src/top/autogen'
        rsformat_dir.mkdir(parents=True, exist_ok=True)
        render_template(topgen_template_path / 'host_toplevel.rs.tpl',
                        rsformat_dir / f"{topname}{addr_space_suffix}.rs",
                        addr_space=addr_space['name'],
                        helper=rs_helper)


def _amend_block_reset_connections(end_point: ConfigT,
                                   default_power_domain: str) -> None:
    for partition, reset_connections in get_conns_for(end_point, "reset_connections"):
        domain = get_domain_of_partition(end_point, partition, default_power_domain)
        for port, reset in reset_connections.items():
            if isinstance(reset, str):
                reset_connections[port] = {
                    'name': reset,
                    'domain': domain,
                }


def amend_reset_connections(topcfg: ConfigT) -> None:
    """Complete the reset connections information for each module.

    Add an explicit domain entry for each reset connection.
    The reset_connections are dictionaries keyed by a port name and
    with a value that can be just a string or a dictionary with a name
    and a domain. When the value is just a string determine the domain
    as the domain of the partition it belongs to, or the default domain
    from the topcfg.
    """
    default_power_domain = topcfg["power"]["default"]
    for module in topcfg["module"]:
        _amend_block_reset_connections(module, default_power_domain)
    for xbar in topcfg["xbar"]:
        _amend_block_reset_connections(xbar, default_power_domain)


def create_generic_ip_blocks(topcfg: ConfigT,
                             alias_cfgs: dict[str, ConfigT],
                             cfg_path: Path,
                             alt_hjson_path: Path | None) -> dict[str, IpAttrs]:
    """Return a dictionary mapping each non-ipgen ip type in topcfg to an IpAttrs.

    The IP types in topcfg will be looked up by parsing an hjson file in
    IP_RAW_PATH (hw/ip) unless they are specific to the top-level, in which
    case the hjson file is found under cfg_path.

    If alt_hjson_path is supplied, a file under that path may override the
    default for the type that was found.

    The function raises an exception if any module's "attr" flag is invalid.

    Args:
      topcfg: Top configuration (from which we extract a list of IPs)
      alias_cfgs: Map from IP name to ConfigT which may supply an overridden
                  version of an IP block.
      cfg_path: Path of a directory under which we can find top-specific IP blocks
      alt_hjson_path: If not None, the path of a directory that can supply
                      an overridden version of IP blocks
    """

    def handle_instance(top_only: bool) -> None:
        search_path = (cfg_path / "ip") if top_only else IP_RAW_PATH
        hjson_path = search_path / ip_type / "data" / f"{ip_type}.hjson"
        if alt_hjson_path is not None:
            alt_path = alt_hjson_path / f"{ip_type}.hjson"
            if alt_path.exists():
                hjson_path = alt_path
        attrs = ip_attrs.get(ip_type)
        if attrs is None:
            ip_block = IpBlock.from_path(str(hjson_path), [])
            alias = alias_cfgs.get(ip_type)
            if alias is not None:
                ip_block.alias_from_raw(
                    False, alias, f"alias file for {ip_type}")
            attrs = IpAttrs(ip_block=ip_block,
                            hjson_path=hjson_path,
                            top_only=top_only,
                            instances=[])
            ip_attrs[ip_type] = attrs
        attrs.instances.append(instance)

    ip_attrs = {}
    invalid_attr_instances = []
    for instance in topcfg["module"]:
        ip_type = instance["type"]
        if "attr" not in instance:
            handle_instance(top_only=False)
        elif lib.is_top_reggen(instance):
            handle_instance(top_only=True)
        elif lib.is_ipgen(instance):
            continue
        else:
            invalid_attr_instances.append(instance)
    if invalid_attr_instances:
        log.error("The following instances have invalid attributes, "
                  "listed as (instance, attr):"
                  ", ".join("({}, {})".format(inst, inst["attr"])
                            for inst in invalid_attr_instances))
        raise SystemExit(sys.exc_info()[1])
    return ip_attrs


def create_ipgen_ip_block(topname: str, template_name: str, module_name: str,
                          params: ParamsT,
                          alias_cfgs: Dict[str, ConfigT]) -> IpBlock:
    ip_block = ipgen_hjson_render(template_name, topname, params)
    if module_name in alias_cfgs:
        ip_block.alias_from_raw(False, alias_cfgs[module_name],
                                f"alias file for {module_name}")
    return ip_block


def create_ipgen_blocks(topcfg: ConfigT, alias_cfgs: Dict[str, ConfigT],
                        cfg_path: Path, out_path: Path,
                        name_to_block: IpBlocksT) -> Dict[str, IpAttrs]:
    """Create IpAttrs for each ipgen ip type.

    Most importantly, IpAttrs holds the IpBlock. The order in which
    ipgens are processed is important since they have interdependencies.
    All generic Ip blocks should already be created, so the dependencies
    that matter are only amongst ipgens.

    Prior to the generation of each ip we run some of the merge_top
    functions that provide information to such ip, based on all ips
    that have already been generated. This means the merge_top functions
    need to filter out ip blocks that don't yet have an ip block.

    A non-exhaustive list of edges between blocks follows, with a -> b
    meaning a must precede b:
    - racl_ctrl -> all_others
    - flash_ctrl -> pinmux
    - otp_ctrl -> pinmux
    - pinmux -> pwrmgr
    - pwrmgr -> rstmgr
    - all_others -> alert_handler
    - all_others -> rv_plic

    This implies a circular dependency between alert_handler and rv_plic,
    but it is worked out in the last merge_top pass, since at that point
    the total number of alerts and interrupts is set correctly.
    """

    def insert_ip_attrs(module: ConfigT, params: ParamsT):
        template_name = module["template_type"]
        module_name = module["type"]
        log.info(f"Ipgen for {module_name} from template {template_name}")
        hjson_path = (out_path / "ip_autogen" / module_name / "data" /
                      f"{module_name}.hjson")
        ip_block = create_ipgen_ip_block(topname, template_name, module_name,
                                         params, alias_cfgs)
        name_to_block[module_name] = ip_block
        ip_attrs[module_name] = IpAttrs(
            hjson_path=hjson_path,
            ip_block=ip_block,
            top_only=False,
            instances=ipgen_instances[template_name])

    topname = topcfg["name"]
    ip_attrs = {}
    ipgen_instances = defaultdict(list)
    multi_instance_ipgens = []
    for inst in topcfg["module"]:
        if lib.is_ipgen(inst):
            template_type = inst["template_type"]
            # Multiple GPIO instances must share the generated module, i.e., have the same type and
            # ipgen params. hjson loads the params as an OrderedDict, whose equality depends on key
            # order, so compare the items() views instead, which compare as sets. This is
            # intentionally a shallow comparison and isn't expected to handle nested OrderedDicts.
            shares_module = all(template_type == "gpio" and inst["type"] == other["type"] and
                                get_ipgen_params(inst).items() == get_ipgen_params(other).items()
                                for other in ipgen_instances.get(template_type, []))
            if template_type not in ["rv_plic", "alert_handler"] and not shares_module:
                multi_instance_ipgens.append(inst)
            else:
                ipgen_instances[template_type].append(inst)
    if multi_instance_ipgens:
        raise SystemExit("There are ipgen modules with multiple instances that differ in type or "
                         f"ipgen_params: {multi_instance_ipgens}")

    if "gpio" in ipgen_instances:
        instance = ipgen_instances["gpio"][0]
        insert_ip_attrs(instance, _get_basic_ipgen_params(topcfg, "gpio"))
    if "pwm" in ipgen_instances:
        instance = ipgen_instances["pwm"][0]
        insert_ip_attrs(instance, _get_basic_ipgen_params(topcfg, "pwm"))
    if "racl_config" in topcfg:
        amend_racl(topcfg, name_to_block, allow_missing_blocks=True)
        assert "racl_ctrl" in ipgen_instances
        instance = ipgen_instances["racl_ctrl"][0]
        insert_ip_attrs(instance, _get_racl_params(topcfg))
    if "clkmgr" in ipgen_instances:
        instance = ipgen_instances["clkmgr"][0]
        insert_ip_attrs(instance, get_clkmgr_params(topcfg))
    if "flash_ctrl" in ipgen_instances:
        instance = ipgen_instances["flash_ctrl"][0]
        insert_ip_attrs(instance, _get_flash_ctrl_params(topcfg))
    if "otp_ctrl" in ipgen_instances:
        instance = ipgen_instances["otp_ctrl"][0]
        insert_ip_attrs(instance, _get_otp_ctrl_params(topcfg, cfg_path))
    if "ac_range_check" in ipgen_instances:
        instance = ipgen_instances["ac_range_check"][0]
        insert_ip_attrs(instance, _get_ac_range_check_params(topcfg))

    if "rv_core_ibex" in ipgen_instances:
        instance = ipgen_instances["rv_core_ibex"][0]
        insert_ip_attrs(instance, _get_basic_ipgen_params(topcfg, "rv_core_ibex"))

    # Pinmux depends on flash_ctrl and otp_ctrl
    if "pinmux" in ipgen_instances:
        amend_pinmux_io(topcfg, name_to_block, allow_missing_blocks=True)
        instance = ipgen_instances["pinmux"][0]
        insert_ip_attrs(instance, _get_pinmux_params(topcfg))

    # Pwrmgr depends on pinmux
    # Add pwrmgr after necessary amends
    amend_wkup(topcfg, name_to_block, allow_missing_blocks=True)
    amend_reset_request(topcfg, name_to_block, allow_missing_blocks=True)
    if "pwrmgr" in ipgen_instances:
        insert_ip_attrs(ipgen_instances["pwrmgr"][0],
                        _get_pwrmgr_params(topcfg))
    # Add rstmgr after necessary amends
    amend_resets(topcfg, name_to_block, allow_missing_blocks=True)
    if "rstmgr" in ipgen_instances:
        insert_ip_attrs(ipgen_instances["rstmgr"][0],
                        _get_rstmgr_params(topcfg))
    # Add alert_handler(s)
    amend_alert(topcfg, name_to_block, allow_missing_blocks=True)
    if "alert_handler" in ipgen_instances:
        for alert_handler_inst in ipgen_instances["alert_handler"]:
            name = alert_handler_inst["name"]
            alert_handler_params = _get_alert_handler_params(topcfg, name)
            insert_ip_attrs(alert_handler_inst, alert_handler_params)
    # Add rv_plic
    amend_interrupt(topcfg, name_to_block, allow_missing_blocks=True)
    for inst in ipgen_instances.get("rv_plic", []):
        insert_ip_attrs(inst, _get_rv_plic_params(topcfg, inst["name"]))

    return ip_attrs


def _process_top(
        topcfg: ConfigT, args: argparse.Namespace, cfg_path: Path,
        out_path: Path,
        alias_cfgs: Dict[str,
                         ConfigT]) -> (ConfigT, IpBlocksT, Dict[str, Path]):
    """Generate the full top config file.

    This creates ip_blocks for all ips used by this top config and uses
    them to further populate the top config. It can raise exceptions for
    errors found in the process.
    """
    extract_clocks(topcfg)
    ip_attrs = create_generic_ip_blocks(topcfg, alias_cfgs, cfg_path,
                                        args.hjson_path)
    name_to_block = {name: attrs.ip_block for name, attrs in ip_attrs.items()}
    ipgen_attrs = create_ipgen_blocks(topcfg, alias_cfgs, cfg_path, out_path,
                                      name_to_block)
    ip_attrs.update(ipgen_attrs)

    # Connect idle signals to clkmgr. This could be done right after clkmgr
    # generation if all transactional units are generic or are generated
    # prior to clkmgr.
    for attrs in ip_attrs.values():
        for inst in attrs.instances:
            inst_name = inst["name"]
            log.info(f"elaborating {inst_name}")
            elaborate_instance(inst, attrs.ip_block)
    connect_clocks(topcfg, name_to_block)

    # Read the crossbars under the top directory
    hjson_dir = Path(args.topcfg).parent
    xbar_objs = get_hjsonobj_xbars(hjson_dir)

    log.info("Detected crossbars: " + ", ".join(k for k in xbar_objs.keys()))

    topcfg, error = validate_top(topcfg, name_to_block, xbar_objs)
    if error != 0:
        raise SystemExit("Error occured while validating top.hjson")

    completecfg = merge_top(topcfg, name_to_block, xbar_objs)
    name_to_hjson: Dict[str,
                        Path] = {k: v.hjson_path
                                 for k, v in ip_attrs.items()}
    # rv_plic is generated after alert_handler so the alert_handler ip_block
    # needs to be updated because rv_plic alerts were not visible when the
    # alert_handler ip_block was created.
    alert_handlers = find_modules(topcfg["module"], "alert_handler", True)
    for alert_handler in alert_handlers:
        template_name = alert_handler["template_type"]
        module_name = alert_handler["type"]
        params = _get_alert_handler_params(topcfg, module_name)
        name_to_block[module_name] = create_ipgen_ip_block(
            topcfg["name"], template_name, module_name, params, alias_cfgs)
    return completecfg, name_to_block, name_to_hjson


def complete_topcfg(topcfg: ConfigT, name_to_block: IpBlocksT) -> None:
    commit_alert_modules(topcfg, name_to_block)
    commit_alert_connections(topcfg, name_to_block)
    commit_interrupt_modules(topcfg, name_to_block)
    commit_outgoing_alert_modules(topcfg, name_to_block)
    commit_outgoing_interrupt_modules(topcfg, name_to_block)


def generate_full_ipgens(args: argparse.Namespace, topcfg: ConfigT,
                         name_to_block: Dict[str, ConfigT],
                         alias_cfgs: Dict[str, ConfigT], cfg_path: Path,
                         out_path: Path) -> None:

    # TODO, there are no interdependencies between ips so do them in any
    # order, which means could just iterate over all in the topcfg.

    def generate_modules(template_type: str,
                         single_instance: bool,
                         get_params: Callable[[Dict, Dict, Path], None] = None) -> None:
        modules = ipgens_by_template_type[template_type]
        if len(modules) > 1 and single_instance:
            raise SystemExit(f"Cannot have more than one {template_type} per top")
        for module in modules:
            log.info(f'Generating {module["type"]} with ipgen from template {template_type}')
            if get_params:
                args = (topcfg,) if single_instance else (topcfg, module["name"])
                params = get_params(*args)
            else:
                params = _get_basic_ipgen_params(topcfg, template_type)
            generate_ipgen(topcfg, module, params, out_path)

    ipgens_by_template_type = defaultdict(list)
    for m in topcfg["module"]:
        if m.get("attr") != "ipgen":
            continue
        # Instances sharing a type share the generated module, so render it only once.
        if any(x["type"] == m["type"] for x in ipgens_by_template_type[m["template_type"]]):
            continue
        ipgens_by_template_type[m["template_type"]].append(m)

    generate_modules("clkmgr", single_instance=True, get_params=get_clkmgr_params)
    generate_modules("flash_ctrl", single_instance=True, get_params=_get_flash_ctrl_params)
    if not args.no_plic and \
       not args.alert_handler_only and \
       not args.xbar_only:
        generate_modules("rv_plic", single_instance=False, get_params=_get_rv_plic_params)
    if args.plic_only:
        sys.exit()

    # Generate Alert Handler if there is an instance
    if not args.xbar_only:
        generate_modules("alert_handler",
                         single_instance=False,
                         get_params=_get_alert_handler_params)
    if args.alert_handler_only:
        sys.exit()

    # Generate outgoing alerts
    generate_outgoing_alerts(topcfg, out_path)

    # Generate outgoing interrupts
    generate_outgoing_interrupts(topcfg, out_path)

    # The OTP memory map is read from the source tree (`cfg_path`, as in
    # create_ipgen_blocks), not from the output directory: it is an input to
    # generation, so it is not necessarily present under `out_path`.
    generate_modules("otp_ctrl", single_instance=True,
                     get_params=lambda topcfg: _get_otp_ctrl_params(topcfg, cfg_path))

    # Generate Pinmux
    generate_modules("pinmux", single_instance=True, get_params=_get_pinmux_params)

    # Generate Pwrmgr if there is an instance
    generate_modules("pwrmgr", single_instance=True, get_params=_get_pwrmgr_params)

    # Generate rstmgr if there is an instance
    generate_modules("rstmgr", single_instance=True, get_params=_get_rstmgr_params)

    # Generate gpio if there is an instance
    generate_modules("gpio", single_instance=True)

    # Generate rv_core_ibex if there is an instance
    generate_modules("rv_core_ibex", single_instance=True)
    # Generate pwm if there is an instance
    generate_modules("pwm", single_instance=True)

    # Generate ac_range_check
    generate_modules("ac_range_check",
                     single_instance=True,
                     get_params=_get_ac_range_check_params)

    # Generate RACL collateral
    if "racl_config" in topcfg:
        generate_modules("racl_ctrl", single_instance=True, get_params=_get_racl_params)


def _check_countermeasures(completecfg: ConfigT, name_to_block: IpBlocksT,
                           name_to_hjson: Dict[str, Path]) -> bool:
    success = True
    for name, hjson_path in name_to_hjson.items():
        log.debug("name %s, hjson %s", name, hjson_path)
        sv_files = (hjson_path.parents[1] / 'rtl').glob('*.sv')
        rtl_names = CounterMeasure.search_rtl_files(sv_files)
        log.debug("Checking countermeasures for %s.", name)
        success &= name_to_block[name].check_cm_annotations(
            rtl_names, hjson_path.name)
        success &= name_to_block[name].check_regwens()
    if success:
        log.info("All Hjson declared countermeasures are implemented in RTL.")
    else:
        log.error("Countermeasure checks failed.")
    return success


def dump_completecfg(cfg: ConfigT, out_path: Path) -> None:
    topname = cfg["name"]
    top_name = f"top_{topname}"
    cfg_dir = out_path / "data/autogen"
    cfg_dir.mkdir(parents=True, exist_ok=True)
    genhjson_path = cfg_dir / f"{top_name}.gen.hjson"
    seed_mode = cfg['seed']['topgen_seed'].seed_mode
    secretgenhjson_path = cfg_dir / f"{top_name}.secrets.{seed_mode}.gen.hjson"

    # Sanitize the top config and create separate files for secrets
    dump_cfg = deepcopy(cfg)

    # Seed goes into the secrets file
    secret_cfg = {}
    secret_cfg["seed"] = dump_cfg.pop("seed")
    secret_cfg["module"] = []

    # Filter params list for secret params and move that to the secrets file
    for module in dump_cfg["module"]:
        secret_params = [p for p in module["param_list"] if p.get("randtype")]
        module["param_list"][:] = [p for p in module["param_list"] if not p.get("randtype")]

        if secret_params:
            # Pass a minimal set of information of a module such that tools that
            # consume the .secret.gen.hjson have all necessary information
            module_with_secret_params = {
                "name": module["name"],
                "type": module["type"],
                "base_addrs": module["base_addrs"],
                "memory": module["memory"],
                "param_list": secret_params
            }
            if module.get("template_type"):
                module_with_secret_params["template_type"] = module["template_type"]
            # OTP map contains secret parameters, so we need to pass it to the
            # secrets file.
            if module.get("otp_mmap"):
                module_with_secret_params["otp_mmap"] = module.pop("otp_mmap")
            secret_cfg["module"].append(module_with_secret_params)

    genhjson_path.write_text(genhdr + GENCMD.format(top_name=top_name) + "\n" +
                             hjson.dumps(dump_cfg, for_json=True, default=vars) +
                             '\n')
    # Write secrets file with secure permissions
    secrets_content = (genhdr + GENCMD.format(top_name=top_name) + "\n" +
                       hjson.dumps(secret_cfg, for_json=True, default=vars) + '\n')
    write_file_secure(secretgenhjson_path, secrets_content)


def main():
    parser = argparse.ArgumentParser(prog="topgen")
    parser.add_argument("--topcfg",
                        "-t",
                        required=True,
                        help="`top_{name}.hjson` file.")
    parser.add_argument("--seedcfg",
                        "-s",
                        required=True,
                        help="top_{name} seed configuration file.")
    parser.add_argument(
        "--outdir",
        "-o",
        help="""Target TOP directory.
             Module is created under rtl/. (default: dir(topcfg)/..)
             """)  # yapf: disable
    parser.add_argument("--hjson-path",
                        help="""If defined, topgen uses supplied path to search
                        for ip hjson. This applies only to ip's with the
                        `reggen_only` attribute. If an hjson is located both in
                        the conventional path and the alternate path, the
                        alternate path has priority.""",
                        type=Path)
    parser.add_argument("--verbose", "-v", action="store_true", help="Verbose")
    parser.add_argument(
        '--version-stamp',
        type=Path,
        default=None,
        help=
        'If version stamping, the location of workspace version stamp file.')

    # Generator options: 'no' series. Cannot combine with 'only' series.
    parser.add_argument(
        "--no-top",
        action="store_true",
        help="If defined, topgen doesn't generate top_{name} RTLs.")
    parser.add_argument(
        "--no-xbar",
        action="store_true",
        help="If defined, topgen doesn't generate crossbar RTLs.")
    parser.add_argument(
        "--no-plic",
        action="store_true",
        help="If defined, topgen doesn't generate the interrupt controller RTLs."
    )
    parser.add_argument("--no-rust",
                        action="store_true",
                        help="If defined, topgen doesn't generate Rust code.")

    # Generator options: 'only' series. cannot combined with 'no' series
    parser.add_argument(
        "--top-only",
        action="store_true",
        help="If defined, the tool generates top RTL only")  # yapf:disable
    parser.add_argument("--check-cm",
                        action="store_true",
                        help='''
        Check countermeasures.

        Check countermeasures of all modules in the top config. All
        countermeasures declared in the module's hjson file should
        be implemented in the RTL, and the RTL should only
        contain countermeasures declared there.
        ''')
    parser.add_argument(
        "--xbar-only",
        action="store_true",
        help="If defined, the tool generates crossbar RTLs only")
    parser.add_argument(
        "--plic-only",
        action="store_true",
        help="If defined, the tool generates RV_PLIC RTL and Hjson only")
    parser.add_argument(
        "--alert-handler-only",
        action="store_true",
        help="If defined, the tool generates alert handler hjson only")
    parser.add_argument(
        "--rust-only",
        action="store_true",
        help="If defined, the tool generates top Rust code only")
    # Generator options: generate dv ral model
    parser.add_argument(
        "--top_ral",
        "-r",
        default=False,
        action="store_true",
        help="If set, the tool generates top level RAL model for DV")
    parser.add_argument("--alias-files",
                        nargs="+",
                        type=Path,
                        default=None,
                        help="""
          If defined, topgen uses supplied alias hjson file(s) to override the
          generic register definitions when building the RAL model. This
          argument is only relevant in conjunction with the `--top_ral` switch.
        """)
    parser.add_argument(
        "--dv-base-names",
        nargs="+",
        help="Names or prefix for the DV register classes from which "
        "the register models are derived.")
    # Miscellaneous: only return the list of blocks and exit.
    parser.add_argument("--get_blocks",
                        default=False,
                        action="store_true",
                        help="Only return the list of blocks and exit.")

    parser.add_argument('--vendor-specific-fields',
                        type=str,
                        default=None,
                        help='A hjson file describing vendor defined fields.')

    args = parser.parse_args()

    vendor_specific.extend_optional_fields(args.vendor_specific_fields)

    # check combinations
    if args.top_ral:
        args.no_top = True

    if (args.no_top or args.no_xbar or
            args.no_plic) and (args.top_only or args.xbar_only or
                               args.plic_only or args.alert_handler_only):
        log.error(
            "'no' series options cannot be used with 'only' series options")
        raise SystemExit(sys.exc_info()[1])

    if args.no_rust and args.rust_only:
        log.error(
            "'no' series options cannot be used with 'only' series options")
        raise SystemExit(sys.exc_info()[1])

    # Don't print warnings when querying the list of blocks.
    log_level = (log.ERROR if args.get_blocks or args.check_cm else
                 log.DEBUG if args.verbose else None)

    log.basicConfig(format="%(filename)s:%(lineno)d: %(levelname)s: %(message)s",
                    level=log_level)

    if not args.outdir:
        outdir = Path(args.topcfg).parents[1]
        log.info("TOP directory not given. Using %s", (outdir))
    elif not Path(args.outdir).is_dir():
        log.error("'--outdir' should point to writable directory")
        raise SystemExit(sys.exc_info()[1])
    else:
        outdir = Path(args.outdir)

    if args.hjson_path is not None:
        log.info(f"Alternate hjson path is {args.hjson_path}")

    out_path = Path(outdir)
    cfg_path = Path(args.topcfg).parents[1]

    topcfg = load_cfg(args.topcfg)

    # Flatten a split instance's per-partition connections into the canonical
    # and '_secondary' keys.
    normalize_partition_connections(topcfg)

    # Validate the power domain definitions
    check_power_domains(topcfg)

    # Load the seed config from the separate configuration file
    seed_cfg = load_cfg(args.seedcfg)
    seed_error = validate_seed_cfg(topcfg, seed_cfg)
    if seed_error:
        sys.exit(1)

    seed_mode = seed_cfg.pop("name")
    topcfg["seed"] = {}
    for seed_name, seed_value in seed_cfg.items():
        topcfg["seed"][seed_name] = Seed(seed_mode, seed_value)

    # Add domain information to each module's reset_connections
    amend_reset_connections(topcfg)

    # Read external alert mappings for all available alert handlers and inject
    # them to the alert handler's module definition.
    # TODO: make this part of amend_alert and amend_interrupt
    if 'incoming_alert' not in topcfg:
        topcfg['incoming_alert'] = {}
    if 'incoming_interrupt' not in topcfg:
        topcfg['incoming_interrupt'] = OrderedDict()

    for m in topcfg['module']:
        if m.get('template_type') == 'alert_handler':
            for alert_mappings_path in m.get('incoming_alert', []):
                mapping = load_cfg(
                    Path(args.topcfg).parent / alert_mappings_path)
                for alert_group, alerts in mapping.items():
                    topcfg['incoming_alert'][alert_group] = alerts
        elif m.get('template_type') == 'rv_plic':
            for irq_mappings_path in m.get('incoming_interrupt', []):
                irq_mapping = load_cfg(
                    Path(args.topcfg).parent / irq_mappings_path)
                for irq_group, irqs in irq_mapping.items():
                    topcfg['incoming_interrupt'][irq_group] = irqs

    # Extract version stamp from file
    version_stamp = version_file.VersionInformation(args.version_stamp)

    # The generation of ipgen modules needs to be carefully orchestrated to
    # avoid performing multiple passes when creating the complete top
    # configuration. Please refer to the description in util/topgen/README.md.
    #
    # This performs multiple passes until the complete top configuration
    # doesn't change.
    #
    # This fix is related to #2083
    maximum_passes = 3

    # topgen generates IP blocks and associated Hjson configuration in multiple
    # steps. In each step, the ipgen peripheral's IP Hjson configuration is
    # regenerated from the updated top configuration, which can induce further
    # changes to the toplevel configuration.
    #
    # To generate the chip-level RAL we need to run the full generation step,
    # but ultimately only care about the toplevel configuration (a single Hjson
    # file). Since we don't have a better way at the moment, we dump all output
    # into a temporary directory, and delete it after the fact, retaining only
    # the toplevel configuration.
    #
    # --check-cm does the same: it is a read-only check, so it renders the
    # blocks it inspects into the temporary directory rather than half-
    # regenerating the source tree (see below).
    if args.top_ral or args.check_cm:
        out_path_gen = Path(tempfile.mkdtemp())
    else:
        out_path_gen = out_path

    alias_cfgs: Dict[str, ConfigT] = {}
    if args.alias_files:
        for alias in args.alias_files:
            alias_cfg = load_cfg(alias)
            if 'alias_target' not in alias_cfg:
                raise ValueError('Missing alias_target key '
                                 'in alias file {}.'.format(alias))
            alias_target = alias_cfg['alias_target'].lower()
            if alias_target in alias_cfgs:
                raise ValueError(f"Multiple alias targets for {alias_target}")
            alias_cfgs[alias_target] = alias_cfg

    topname = topcfg["name"]
    cfg_copy = deepcopy(topcfg)
    cfg_last_dump = None
    for pass_idx in range(maximum_passes):
        log.info("Generation pass {}".format(pass_idx + 1))
        # Use the same seed for each pass to have stable random constants.
        SecurePrngFactory.create("topgen", topcfg["seed"]["topgen_seed"].value)
        # Insert the config file path of the HJSON to allow parsing files
        # relative the config directory
        cfg_copy["cfg_path"] = Path(args.topcfg).parent
        completecfg, name_to_block, name_to_hjson = _process_top(
            cfg_copy, args, cfg_path, out_path_gen, alias_cfgs)
        # Delete config path before dumping, not needed
        del completecfg["cfg_path"]
        cfg_dump = hjson.dumps(completecfg, for_json=True, default=vars)
        if pass_idx > 0 and cfg_dump == cfg_last_dump:
            log.info("process_top converged after {} passes".format(pass_idx +
                                                                    1))
            break
        else:
            cfg_last_dump = cfg_dump
        cfg_copy = completecfg
    else:
        log.error("Too many process_top passes without convergence")
        raise SystemExit(sys.exc_info()[1])

    complete_topcfg(completecfg, name_to_block)
    create_alert_lpgs(completecfg, name_to_block)

    configure_xbars(completecfg)

    # All IPs are generated. Connect phase now
    # Find {memory, module} <-> {xbar} connections first.
    im.autoconnect(completecfg, name_to_block)

    # Generic Inter-module connection
    im.elab_intermodule(completecfg)

    # Resolve clock_connections entries sourced by a clock source inside the
    # top. This must happen after elab_intermodule as it requires having loaded
    # all modules and their inter-signal lists.
    im.resolve_module_clocks(completecfg)

    # Check countermeasures for all blocks.
    #
    # This is a check, not a generation step, so it must not touch the source
    # tree. It needs the ipgen blocks' Hjson and RTL and nothing else topgen
    # produces, so render just those, into the temporary directory that
    # `name_to_hjson` already points at (`out_path_gen`, set up above). The
    # remaining generation steps are skipped: they would leave the tree
    # half-generated, because the checked-in files are the output of the *full*
    # `make top_and_cmdgen` flow -- topgen's own later steps (e.g. the pinmux
    # pinout docs from gen_top_docs.py) plus a `cmdgen -u` pass that fills in
    # the CMDGEN blocks the templates emit empty.
    if args.check_cm:
        # Re-set the seed, as the generation below uses the same RNG again from
        # the beginning.
        SecurePrngFactory.create("topgen", topcfg["seed"]["topgen_seed"].value)
        generate_full_ipgens(args, completecfg, name_to_block, alias_cfgs,
                             cfg_path, out_path_gen)

        # Change verbosity to log.INFO to see an okay confirmation message:
        # the log level is set to log.ERROR upon start to avoid the chatter
        # of the regular topgen elaboration.
        log_level = log.DEBUG if args.verbose else log.INFO
        log.basicConfig(format="%(levelname)s: %(message)s",
                        level=log_level,
                        force=True)

        okay = _check_countermeasures(completecfg, name_to_block,
                                      name_to_hjson)
        shutil.rmtree(out_path_gen, ignore_errors=True)
        sys.exit(0 if okay else 1)

    # Dump the complete top config
    dump_completecfg(completecfg, out_path)

    topname = topcfg["name"]
    top_name = f"top_{topname}"

    # Create the chip-level RAL only
    if args.top_ral:
        # See above: we only need `completecfg` and `name_to_block`, not all
        # the other files (e.g. RTL files) generated through topgen.
        shutil.rmtree(out_path_gen, ignore_errors=True)

        exit_code = generate_top_ral(topname, completecfg, name_to_block,
                                     args.dv_base_names, out_path)
        sys.exit(exit_code)

    # Generate top only modules
    # These modules are not ipgen, but are not in hw/ip
    top_only_ips = {
        m["type"]
        for m in completecfg["module"] if lib.is_top_reggen(m)
    }
    generate_top_only(top_only_ips, out_path, top_name)
    # Re-set the seed because generate_full_ipgens uses the same RNG again from the beginning
    SecurePrngFactory.create("topgen", topcfg["seed"]["topgen_seed"].value)

    generate_full_ipgens(args, completecfg, name_to_block, alias_cfgs,
                         cfg_path, out_path)

    if args.get_blocks:
        print("\n".join(name_to_block.keys()))
        sys.exit(0)

    # Generate xbars
    if not args.no_xbar or args.xbar_only:
        generate_xbars(completecfg, out_path)

    # Generate Rust toplevel definitions
    if not args.no_rust:
        generate_rust(topname, completecfg, name_to_block, out_path.resolve(),
                      version_stamp, SRCTREE_TOP, TOPGEN_TEMPLATE_PATH)
        if args.rust_only:
            sys.exit(0)

    if not args.no_top or args.top_only:

        def render_template(template_path: str, rendered_path: Path,
                            secure: bool = False, **other_info):
            """Render template to file, optionally with secure permissions for sensitive files"""
            template_contents = generate_top(completecfg, name_to_block,
                                             str(template_path), **other_info)

            if secure:
                # Use the write_file_secure for writting file with restricted file permissions
                write_file_secure(rendered_path, template_contents)
            else:
                rendered_path.parent.mkdir(exist_ok=True, parents=True)
                rendered_path.write_text(template_contents, encoding="UTF-8")

        # Header for SV files
        gencmd_sv = warnhdr + "//\n" + GENCMD.format(top_name=top_name) + "\n"

        # Top and chiplevel templates are top-specific
        top_template_path = SRCTREE_TOP / "hw" / top_name / "templates"

        # Render all SystemVerilog power domains
        # "{top_name}_pd_{domain}.sv.tpl" -> "rtl/autogen/{top_name}_pd_{domain}.sv"
        for domain in completecfg["power"]["domains"]:
            render_template(top_template_path / f"{topname}_pd_{domain.lower()}.sv.tpl",
                            out_path / "rtl" / "autogen" / f"{topname}_pd_{domain.lower()}.sv",
                            gencmd=gencmd_sv)

        # Top-level wrapper which instantiates all power domains rendered above
        render_template(top_template_path / f"top_{topname}.sv.tpl",
                        out_path / f"rtl/autogen/top_{topname}.sv",
                        gencmd=gencmd_sv)

        # Target-specific (ASIC, FPGA, Verilator, etc) chip-levels. Contain AST, padring,
        # physical cells and the top wrapper above.
        for target in completecfg["targets"]:
            render_template(top_template_path / "chiplevel.sv.tpl",
                            out_path / f"rtl/autogen/chip_{topname}_{target['name']}.sv",
                            gencmd=gencmd_sv,
                            target=target)

        # compile-time random netlist constants
        gencmd_rnd_cnst_sv = gencmd_sv + f"""//
// File is generated based on the following seed configuration:
//   {os.path.relpath(args.seedcfg, SRCTREE_TOP)}
"""
        topgen_seed = completecfg["seed"]["topgen_seed"]
        seed_mode = topgen_seed.seed_mode
        rnd_cnst_path = f"rtl/autogen/{seed_mode}"
        rnd_cnst_file = f"{top_name}_rnd_cnst_pkg"
        rnd_cnst_sv_file = f"{rnd_cnst_file}.sv"
        rnd_cnst_vbl_file = f"{rnd_cnst_file}.vbl"

        # Determine the dependencies for the random netlist constant package. This construction
        # depends on which modules are present in the top configuration and which require random
        # netlist constants.
        rnd_cnst_deps = []
        RND_CNST_DEPENDENCIES = {
            # ipgen-based modules (using template_type)
            "flash_ctrl": [f"lowrisc:{topname}_ip:flash_ctrl"],
            "otp_ctrl": [
                f"lowrisc:{topname}_ip:otp_ctrl_top_specific_pkg",
                "lowrisc:ip:otp_ctrl_pkg"
            ],
            "alert_handler": [f"lowrisc:{topname}_ip:alert_handler_pkg"],
            "rv_core_ibex": ["lowrisc:ibex:ibex_pkg"],

            # Direct IP modules (using type)
            "lc_ctrl": ["lowrisc:ip:lc_ctrl_pkg"],
            "sram_ctrl": ["lowrisc:ip:sram_ctrl_pkg"],
            "aes": ["lowrisc:ip:aes"],
            "kmac": ["lowrisc:ip:kmac_pkg"],
            "otbn": ["lowrisc:ip:otbn_pkg"],
            "keymgr_dpe": ["lowrisc:ip:keymgr_dpe_pkg"],
            "csrng": ["lowrisc:ip:csrng_pkg"],
            "rram_ctrl": ["lowrisc:ip:rram_ctrl_pkg"],
        }

        for m in completecfg["module"]:
            template_type = m.get("template_type", "")
            if template_type and template_type in RND_CNST_DEPENDENCIES:
                deps = RND_CNST_DEPENDENCIES[template_type]
                rnd_cnst_deps.extend(deps)
                continue

            module_type = m["type"]
            if module_type in RND_CNST_DEPENDENCIES:
                deps = RND_CNST_DEPENDENCIES[module_type]
                rnd_cnst_deps.extend(deps)

        # Ensure the dependencies are unique and sorted
        rnd_cnst_deps = sorted(list(set(rnd_cnst_deps)))

        render_template(TOPGEN_TEMPLATE_PATH / "toplevel_rnd_cnst_pkg.sv.tpl",
                        out_path / rnd_cnst_path / rnd_cnst_sv_file,
                        secure=True, gencmd=gencmd_rnd_cnst_sv)

        # Create verible waiver file for the random constant package for long lines.
        rnd_cnst_vbl_file_path = out_path / rnd_cnst_path / f"{rnd_cnst_file}.vbl"
        with rnd_cnst_vbl_file_path.open(mode="w", encoding="UTF-8") as fout:
            fout.write((lichdr + gencmd_rnd_cnst_sv).replace("//", "#") + f"""
# These lines are too long due to templating
waive --rule=line-length --location="{rnd_cnst_sv_file}"
""")
        render_template(TOPGEN_TEMPLATE_PATH / "core_file.core.tpl",
                        out_path / rnd_cnst_path / f"top_{topname}_{seed_mode}_rnd_cnst_pkg.core",
                        package=f"lowrisc:{topname}_constants:{seed_mode}_rnd_cnst_pkg:0.1",
                        description="Random netlist constant package",
                        virtual_package="lowrisc:virtual_constants:rnd_cnst_pkg",
                        dependencies=rnd_cnst_deps,
                        files=[rnd_cnst_sv_file],
                        files_veriblelint_waiver=rnd_cnst_vbl_file)

        racl_config = completecfg.get('racl', DEFAULT_RACL_CONFIG)
        render_template(TOPGEN_TEMPLATE_PATH / 'top_racl_pkg.sv.tpl',
                        out_path / 'rtl' / 'autogen' / 'top_racl_pkg.sv',
                        gencmd=gencmd_sv,
                        topcfg=completecfg,
                        racl_config=racl_config)
        render_template(TOPGEN_TEMPLATE_PATH / 'toplevel_racl_pkg.sv.tpl',
                        out_path / 'rtl' / 'autogen' /
                        f'top_{topname}_racl_pkg.sv',
                        gencmd=gencmd_sv,
                        topcfg=completecfg,
                        racl_config=racl_config)

        if lib.find_module(topcfg["module"], "lc_ctrl"):
            lc_state_def_file = load_cfg(IP_RAW_PATH / "lc_ctrl" / "data" / "lc_ctrl_state.hjson")
            lc_seed = topcfg["seed"]["lc_ctrl_seed"]
            lc_st_enc = LcStEnc(lc_state_def_file, lc_seed.value)
            lc_st_enc_path = f"rtl/autogen/{lc_seed.seed_mode}"
            lc_st_enc_file = "lc_ctrl_token_pkg.sv"
            render_template(IP_RAW_PATH / "lc_ctrl" / "rtl" / "lc_ctrl_state_pkg.sv.tpl",
                            IP_RAW_PATH / "lc_ctrl" / "rtl" / "lc_ctrl_state_pkg.sv",
                            lc_st_enc=lc_st_enc)
            render_template(IP_RAW_PATH / "lc_ctrl" / "rtl" / "lc_ctrl_token_pkg.sv.tpl",
                            out_path / lc_st_enc_path / lc_st_enc_file,
                            secure=True, lc_st_enc=lc_st_enc)
            render_template(TOPGEN_TEMPLATE_PATH / "core_file.core.tpl",
                            out_path / lc_st_enc_path /
                            f"top_{topname}_{lc_seed.seed_mode}_lc_ctrl_token_pkg.core",
                            package=(
                                f"lowrisc:{topname}_constants:"
                                f"{lc_seed.seed_mode}_lc_ctrl_token_pkg:0.1"
                            ),
                            description="LC Controller Token Package",
                            virtual_package="lowrisc:virtual_constants:lc_ctrl_token_pkg",
                            dependencies=["lowrisc:ip:lc_ctrl_state_pkg"],
                            files=[lc_st_enc_file])

        # The C / SV file needs some complex information, so we initialize this
        # object to store it.
        c_helper = TopGenCTest(completecfg, name_to_block)

        # Since SW does not use FuseSoC and instead expects those files always
        # to be in hw/top_{topname}/sw/autogen, we currently create these files
        # twice:
        # - Once under out_path/sw/autogen
        # - Once under hw/top_{topname}/sw/autogen
        root_paths = [out_path.resolve(), SRCTREE_TOP]
        out_paths = [
            out_path.resolve(), (SRCTREE_TOP / "hw" / top_name).resolve()
        ]

        # C Header + C File + Clang-format file
        gencmd_c = warnhdr + GENCMD.format(top_name=top_name)
        gencmd_bzl = gencmd_c.replace("//", "#")

        for addr_space in topcfg['addr_spaces']:
            addr_space_suffix = lib.get_addr_space_suffix(addr_space)

            # "toplevel_pkg.sv.tpl" -> "rtl/autogen/{top_name}{addr_space_suffix}_pkg.sv"
            render_template(TOPGEN_TEMPLATE_PATH / "toplevel_pkg.sv.tpl",
                            out_path / "rtl" / "autogen" /
                            f"{top_name}{addr_space_suffix}_pkg.sv",
                            helper=c_helper,
                            addr_space=addr_space,
                            gencmd=gencmd_sv)

            for idx, path in enumerate(out_paths):

                # "clang-format" -> "sw/autogen/.clang-format"
                cformat_tplpath = TOPGEN_TEMPLATE_PATH / "clang-format"
                cformat_dir = path / "sw" / "autogen"
                cformat_dir.mkdir(parents=True, exist_ok=True)
                cformat_path = cformat_dir / ".clang-format"
                cformat_path.write_text(cformat_tplpath.read_text())

                # Save the header macro prefix into `c_helper`
                rel_header_dir = cformat_dir.relative_to(root_paths[idx])
                c_helper.header_macro_prefix = (
                    "OPENTITAN_" +
                    str(rel_header_dir).replace("/", "_").upper())

                # "toplevel.h.tpl" -> "sw/autogen/{top_name}.h"
                cheader_path = cformat_dir / f"{top_name}{addr_space_suffix}.h"
                render_template(TOPGEN_TEMPLATE_PATH / "toplevel.h.tpl",
                                cheader_path,
                                addr_space=addr_space['name'],
                                helper=c_helper,
                                gencmd=gencmd_c)

                # Save the relative header path into `c_helper`
                rel_header_path = cheader_path.relative_to(root_paths[idx])
                c_helper.header_path = str(rel_header_path)

                # "toplevel.c.tpl" -> "sw/autogen/{top_name}{addr_space_suffix}.c"
                render_template(TOPGEN_TEMPLATE_PATH / "toplevel.c.tpl",
                                cformat_dir /
                                f"{top_name}{addr_space_suffix}.c",
                                helper=c_helper,
                                addr_space=addr_space['name'],
                                gencmd=gencmd_c)

                # "toplevel_memory.h.tpl" -> "sw/autogen/top{addr_space_suffix}_memory.h"
                memory_cheader_path = cformat_dir / f"top{addr_space_suffix}_memory.h"
                render_template(TOPGEN_TEMPLATE_PATH / "toplevel_memory.h.tpl",
                                memory_cheader_path,
                                addr_space=addr_space['name'],
                                helper=c_helper,
                                gencmd=gencmd_c)

        for idx, path in enumerate(out_paths):
            cformat_dir = path / "sw" / "autogen"
            c_helper.header_macro_prefix = (
                "OPENTITAN_" + str(rel_header_dir).replace("/", "_").upper())

            # "toplevel_BUILD.h.tpl" -> "sw/autogen/BUILD"
            memory_cheader_path = cformat_dir / "BUILD"
            render_template(TOPGEN_TEMPLATE_PATH / "toplevel_BUILD.tpl",
                            memory_cheader_path,
                            helper=c_helper,
                            gencmd=gencmd_bzl)

            # "data_BUILD.h.tpl" -> "data/autogen/BUILD"
            render_template(TOPGEN_TEMPLATE_PATH / "data_BUILD.tpl",
                            path / "data" / "autogen" / "BUILD",
                            gencmd=gencmd_bzl)

            # "data_defs.bzl.tpl" -> "data/autogen/defs.bzl"
            render_template(TOPGEN_TEMPLATE_PATH / "data_defs.bzl.tpl",
                            path / "data" / "autogen" / "defs.bzl",
                            gencmd=gencmd_bzl)

            # "toplevel_memory.ld.tpl" ->
            #   "sw/autogen/{top_name}{addr_space_suffix}_memory.ld"
            render_template(
                TOPGEN_TEMPLATE_PATH / "toplevel_memory.ld.tpl",
                cformat_dir / f"{top_name}_memory.ld",
                addr_space='hart',  # TODO: Don't hard-code
                helper=c_helper,
                gencmd=gencmd_c)

            # Auto-generate tests in "sw/device/tests/autogen" area.
            outfile = cformat_dir / "tests" / "BUILD"
            render_template(
                TOPGEN_TEMPLATE_PATH / "BUILD.tpl",
                outfile,
                helper=c_helper,
                addr_space='hart',  # TODO: Don't hard-code
                gencmd=gencmd_bzl)

            outfile = cformat_dir / "tests" / "plic_all_irqs_test.c"
            render_template(
                TOPGEN_TEMPLATE_PATH / "plic_all_irqs_test.c.tpl",
                outfile,
                helper=c_helper,
                addr_space='hart',  # TODO: Don't hard-code
                gencmd=gencmd_c)

            # Render alert tests only if there is really an alert handler
            if lib.find_module(completecfg['module'], 'alert_handler'):
                outfile = cformat_dir / "tests" / "alert_test.c"
                render_template(
                    TOPGEN_TEMPLATE_PATH / "alert_test.c.tpl",
                    outfile,
                    helper=c_helper,
                    addr_space='hart',  # TODO: Don't hard-code
                    gencmd=gencmd_c)

        # generate chip level xbar and alert_handler TB
        tb_files = [
            "xbar_env_pkg__params.sv", "tb__xbar_connect.sv",
            "xbar_tgl_excl.cfg"
        ]
        if completecfg["alert"]:
            tb_files += ["tb__alert_handler_connect.sv"]

        for fname in tb_files:
            tpl_fname = "%s.tpl" % (fname)
            xbar_chip_data_path = TOPGEN_TEMPLATE_PATH / tpl_fname
            template_contents = generate_top(completecfg,
                                             name_to_block,
                                             str(xbar_chip_data_path),
                                             gencmd=gencmd_sv)

            rendered_dir = out_path / "dv/autogen"
            rendered_dir.mkdir(parents=True, exist_ok=True)
            rendered_path = rendered_dir / fname

            with rendered_path.open(mode="w", encoding="UTF-8") as fout:
                fout.write(template_contents)

        # generate parameters for chip-level environment package
        tpl_fname = "chip_env_pkg__params.sv.tpl"
        alert_handler_chip_data_path = TOPGEN_TEMPLATE_PATH / tpl_fname
        template_contents = generate_top(completecfg, name_to_block,
                                         str(alert_handler_chip_data_path))

        rendered_dir = out_path / "dv/env/autogen"
        rendered_dir.mkdir(parents=True, exist_ok=True)
        rendered_path = rendered_dir / "chip_env_pkg__params.sv"

        with rendered_path.open(mode="w", encoding="UTF-8") as fout:
            fout.write(template_contents)

        # generate documentation for toplevel
        gen_top_docs(completecfg, c_helper, out_path)


if __name__ == "__main__":
    main()
