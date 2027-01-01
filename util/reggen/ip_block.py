# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
'''Code representing an IP block for reggen'''

import logging as log
import re
from typing import Any, Mapping, Optional, Sequence
from dataclasses import dataclass

import hjson  # type: ignore
from reggen.alert import Alert
from reggen.bus_interfaces import BusInterfaces
from reggen.clocking import Clocking, ClockingItem
from reggen.countermeasure import CounterMeasure
from reggen.feature import Feature
from reggen.inter_signal import InterSignal
from reggen.interrupt import Interrupt
from reggen.lib import (PART_BOTH, PARTITIONS, PART_PRIMARY, PART_SECONDARY, check_bool,
                        check_int, check_keys, check_list, check_name, check_str,
                        filter_by_partition)
from reggen.memory import Memory
from reggen.params import LocalParam, ReggenParams
from reggen.reg_block import RegBlock
from reggen.signal import Signal
from semantic_version import Version

# Known unique comportable IP names and associated CIP_IDs.
KNOWN_CIP_IDS = {
    1: 'adc_ctrl',
    2: 'aes',
    3: 'aon_timer',
    4: 'clkmgr',
    5: 'csrng',
    6: 'edn',
    7: 'entropy_src',
    8: 'flash_ctrl',
    9: 'gpio',
    10: 'hmac',
    11: 'i2c',
    12: 'keymgr',  # deprecated
    13: 'kmac',
    14: 'lc_ctrl',
    15: 'otbn',
    16: 'otp_ctrl',
    17: 'pattgen',
    18: 'pinmux',
    19: 'pwm',
    20: 'pwrmgr',
    21: 'rom_ctrl',
    22: 'rstmgr',
    23: 'rv_core_ibex',
    24: 'rv_dm',
    25: 'rv_timer',
    26: 'spi_device',
    27: 'spi_host',
    28: 'sram_ctrl',
    29: 'sysrst_ctrl',
    30: 'uart',
    31: 'usbdev',
    32: 'alert_handler',
    33: 'rv_plic',
    34: 'ast',
    35: 'sensor_ctrl',
    36: 'dma',
    37: 'mbx',
    38: 'soc_proxy',
    39: 'keymgr_dpe',
    40: 'ascon',
    41: 'ac_range_check',
    42: 'soc_dbg_ctrl',
    43: 'racl_ctrl',
    44: 'otp_macro',
    45: 'rram_ctrl',
    46: 'rram_macro',
    47: 'i3c',
    48: 'cheriot_mem_sys'
}

REQUIRED_ALIAS_FIELDS = {
    'alias_impl': ['s', "identifier for this alias implementation"],
    'alias_target': ['s', "name of the component to apply the alias file to"],
    'registers': ['l', "list of alias register definition groups"],
    'bus_interfaces': ['l', "bus interfaces for the device"],
}

# TODO: we may want to support for countermeasure and parameter aliases
# in the future.
OPTIONAL_ALIAS_FIELDS: dict[str, list[str]] = {}

REQUIRED_FIELDS = {
    'name': ['s', "name of the component"],
    'cip_id': ['d', "unique comportable IP identifier"],
    'clocking': [
        'l|g', "clocking for the device. Non split IPs have a list. "
        "Split IPs have a dict with a list per partition."
    ],
    'bus_interfaces': ['l', "bus interfaces for the device"],
}

OPTIONAL_FIELDS = {
    'human_name': ['s', "human-readable name of the component"],
    'one_line_desc': ['s', "one-line description of the component"],
    'one_paragraph_desc': ['s', "one-paragraph description of the component"],
    # Note: this revision list may be deprecated in the future.
    'revisions': ['l', "list with revision records"],
    'design_spec':
    ['s', "path to the design specification, relative to repo root"],
    'dv_doc': ['s', "path to the DV document, relative to repo root"],
    'hw_checklist': ['s', "path to the hw_checklist, relative to repo root"],
    'sw_checklist': ['s', "path to the sw_checklist, relative to repo root"],
    'design_stage': ['s', "design stage of module"],
    'dif_stage': ['s', 'DIF stage of module'],
    'verification_stage': ['s', "verification stage of module"],
    'notes': ['s', "random notes"],
    'version': ['s', "module version"],
    'life_stage': ['s', "life stage of module"],
    'commit_id': ['s', "commit ID of last stage sign-off"],
    'reinit_list': ['lnw', "list of register reinitialization inputs"],
    'alert_list': ['lnw', "list of peripheral alerts"],
    'available_inout_list': ['lnw', "list of available peripheral inouts"],
    'available_input_list': ['lnw', "list of available peripheral inputs"],
    'available_output_list': ['lnw', "list of available peripheral outputs"],
    'expose_reg_if': ['pb', 'if set, expose reg interface in reg2hw signal'],
    'interrupt_list': ['lnw', "list of peripheral interrupts"],
    'inter_signal_list': ['l', "list of inter-module signals"],
    'is_split_ip': [
        'pb', "if set, this IP is split into partitions. Defaults to false."
    ],
    'no_auto_alert_regs': [
        's', "Set to true to suppress automatic "
        "generation of alert test registers. "
        "Defaults to true if no alert_list is present. "
        "Otherwise this defaults to false."
    ],
    'no_auto_intr_regs': [
        's', "Set to true to suppress automatic "
        "generation of interrupt registers. "
        "Defaults to true if no interrupt_list is present. "
        "Otherwise this defaults to false."
    ],
    'param_list': ['lp', "list of parameters of the IP"],
    'registers':
    ['l', "list of register definition groups and "
     "offset control groups"],
    'regwidth': ['d', "width of registers in bits (default 32)"],
    'reset_request_list': ['l', 'list of signals requesting reset'],
    'scan': ['pb', 'Indicates the module have `scanmode_i`'],
    'scan_reset': ['pb', 'Indicates the module have `scan_rst_ni`'],
    'scan_en': ['pb', 'Indicates the module has `scan_en_i`'],
    'scan_partition': [
        's', "the partition of a split IP that has the scan ports (`scan`, `scan_reset`, "
        "`scan_en`): primary or secondary, never both. Defaults to primary."
    ],
    'SPDX-License-Identifier': [
        's', "License identifier (if using pure json) "
        "Only use this if unable to put this "
        "information in a comment at the top of the "
        "file."
    ],
    'wakeup_list': ['lnw', "list of peripheral wakeups"],
    'countermeasures': ["ln", "list of countermeasures in this block"],
    'features': ["ln", "list of functional features in this block"],
    'memory': ['l', "list of memory definitions"]
}

# Note that the revisions list may be deprecated in the future.
REQUIRED_REVISIONS_FIELDS = {
    'design_stage': ['s', "design stage of module"],
    'verification_stage': ['s', "verification stage of module"],
    'version': ['s', "semantic module version in the format x.y.z[+res#]"],
    'life_stage': ['s', "life stage of module"],
}

OPTIONAL_REVISIONS_FIELDS = {
    'dif_stage': ['s', 'DIF stage of module'],
    'commit_id': ['s', "commit ID of last stage sign-off"],
    'notes': ['s', "random notes"],
}


def _declared_partitions(clocking: Clocking,
                         alerts: Sequence[Alert],
                         interrupts: Sequence[Interrupt],
                         inter_signals: Sequence[InterSignal],
                         signals: Sequence[Signal]) -> dict[str, list[str]]:
    '''Detect all declared partitions.

    Parameters never declare a partition.

    Return a dict mapping each partition to a list of the names of what has declared it.
    Useful for error reporting.
    '''
    declared: dict[str, list[str]] = {}

    declaring_items: list[tuple[str, Sequence[Any]]] = [
        ("clock", clocking.items_for(None)),
        ("alert", alerts),
        ("interrupt", interrupts),
        ("inter-signal", inter_signals),
        ("signal", signals),
    ]

    for prefix, items in declaring_items:
        for item in items:
            name = item.clock if prefix == "clock" else item.name
            declared.setdefault(item.partition, []).append(f'{prefix} {name}')

    return declared


def _add_generated_localparam(params: ReggenParams, what: str, name: str,
                              desc: str, value: str) -> None:
    '''Add an auto-generated integer localparam to params.'''
    existing = params.get(name)
    if existing is not None:
        if (not isinstance(existing, LocalParam) or
                existing.param_type != 'int' or existing.value != value):
            raise ValueError(f'Conflicting definition of {name} parameter '
                             f'in {what}.')
        return

    params.add(
        LocalParam(name=name,
                   desc=desc,
                   param_type='int',
                   value=value,
                   unpacked_dimensions=None))


def _hjson_loads(txt: str, where: str) -> object:
    '''Parse hjson text, rejecting a key repeated within one object.

    The hook runs on every object at any depth, including objects inside
    lists. A key may still appear in several different objects. The hjson
    parser keeps only the last value of a repeated key, so an earlier value
    would be dropped without any error.
    '''
    def no_duplicates(pairs: list[tuple[str, object]]) -> dict[str, object]:
        ret: dict[str, object] = {}
        for key, value in pairs:
            if key in ret:
                raise ValueError(f'Duplicate key {key!r} in {where}.')
            ret[key] = value
        return ret

    return hjson.loads(txt, use_decimal=True, object_pairs_hook=no_duplicates)


@dataclass
class IpBlock:
    name: str
    cip_id: int
    version: Version
    regwidth: int
    params: ReggenParams
    reg_blocks: dict[str | None, RegBlock]
    memories: dict[str, Memory]
    interrupts: Sequence[Interrupt]
    no_auto_intr: bool
    alerts: list[Alert]
    no_auto_alert: bool
    scan: bool
    inter_signals: list[InterSignal]
    bus_interfaces: BusInterfaces
    clocking: Clocking
    reinit_list: list[Signal]
    xputs: tuple[Sequence[Signal], Sequence[Signal], Sequence[Signal]]
    wakeups: Sequence[Signal]
    reset_requests: Sequence[Signal]
    expose_reg_if: bool
    scan_reset: bool
    scan_en: bool
    countermeasures: list[CounterMeasure]
    features: list[Feature]
    partitions: list[str]
    node: str = ''
    is_split_ip: bool = False
    scan_partition: str = PART_PRIMARY
    alias_impl: str | None = None

    def __post_init__(self) -> None:
        assert isinstance(self.reg_blocks, dict)

        # Filter the interfaces and reg_blocks if request to build only for a
        # specific reg_block node.
        dev_if_names: list[str | None] = []
        if self.node:
            dev_if_names += [
                i for i in self.bus_interfaces.named_devices if i == self.node
            ]
            self.reg_blocks = {k: v for k, v in self.reg_blocks.items()
                               if k == self.node}
        else:
            dev_if_names += self.bus_interfaces.named_devices

        # Check that register blocks are in bijection with device interfaces
        reg_block_names = self.reg_blocks.keys()
        mem_names = self.memories.keys()
        # Check that register blocks and memories do not have conflicting names
        conflicts = set(reg_block_names).intersection(set(mem_names))
        assert not conflicts, ("the following name(s) appears both in register blocks "
                               f"and memories: {list(conflicts)}")
        if self.bus_interfaces.has_unnamed_device:
            dev_if_names.append(None)
        assert set(reg_block_names) | set(mem_names) == set(dev_if_names)

    @staticmethod
    def from_raw(param_defaults: list[tuple[str, str]],
                 raw: object,
                 where: str,
                 node: str = '') -> 'IpBlock':

        rd = check_keys(raw, 'block at ' + where, list(REQUIRED_FIELDS.keys()),
                        list(OPTIONAL_FIELDS.keys()))

        name = check_name(rd['name'], 'name of block at ' + where)

        what = '{} block at {}'.format(name, where)

        r_regwidth = rd.get('regwidth')
        if r_regwidth is None:
            regwidth = 32
        else:
            regwidth = check_int(r_regwidth, 'regwidth field of ' + what)
            if regwidth <= 0:
                raise ValueError('Invalid regwidth field for {}: '
                                 '{} is not positive.'.format(what, regwidth))

        params = ReggenParams.from_raw('parameter list for ' + what,
                                       rd.get('param_list', []))
        try:
            params.apply_defaults(param_defaults)
        except (ValueError, KeyError) as err:
            raise ValueError(
                'Failed to apply defaults to params: {}'.format(err)) from None

        init_block = RegBlock(regwidth, params)

        interrupts = Interrupt.from_raw_list(
            'interrupt_list for block {}'.format(name),
            rd.get('interrupt_list', []))
        alerts = Alert.from_raw_list('alert_list for block {}'.format(name),
                                     rd.get('alert_list', []))
        known_cms = {}
        raw_cms = rd.get('countermeasures', [])

        countermeasures = CounterMeasure.from_raw_list(
            'countermeasure list for block {}'.format(name), raw_cms)

        features = Feature.from_raw_list(
            'feature list for block {}'.format(name), rd.get('features', []))

        # Ensure that the countermeasures are unique
        for x in countermeasures:
            if str(x) in known_cms:
                raise RuntimeError(f"Duplicate countermeasure {str(x)}")
            else:
                known_cms.update({str(x): 1})

        cip_id = check_int(rd.get('cip_id'), 'cip id for ' + what)
        # In case there are multiple past revisions of this IP, always pick the
        # newest one. Note: this revision list may be deprecated in the
        # future.
        version = Version('0.0.0')
        if 'revisions' in rd:
            for rev in check_list(rd['revisions'], what):
                rev = check_keys(rev, 'rev item at ' + what,
                                 list(REQUIRED_REVISIONS_FIELDS.keys()),
                                 list(OPTIONAL_REVISIONS_FIELDS.keys()))
                try:
                    ver = Version(rev['version'])
                except ValueError as err:
                    raise RuntimeError(str(err) + ' in ' + what)
                version = ver if ver >= version else version
        else:
            try:
                version = Version(rd.get('version'))
            except ValueError as err:
                raise RuntimeError(str(err) + ' in ' + what)

        no_auto_intr = check_bool(rd.get('no_auto_intr_regs', not interrupts),
                                  'no_auto_intr_regs field of ' + what)

        no_auto_alert = check_bool(rd.get('no_auto_alert_regs', not alerts),
                                   'no_auto_alert_regs field of ' + what)

        if interrupts and not no_auto_intr:
            if interrupts[-1].bits.msb >= regwidth:
                raise ValueError("Too many interrupts defined for {}: "
                                 "msb is {}, which doesn't fit with a "
                                 "regwidth of {}.".format(
                                     what, interrupts[-1].bits.msb, regwidth))
            init_block.make_intr_regs(interrupts)

        if alerts:
            if not no_auto_alert:
                if len(alerts) > regwidth:
                    raise ValueError(
                        "Too many alerts defined for {}: "
                        "{} alerts don't fit with a regwidth of {}.".format(
                            what, len(alerts), regwidth))
                init_block.make_alert_regs(alerts)

        # Generate a NumAlerts parameter, the IP wide alert count.
        if alerts:
            _add_generated_localparam(params, what, 'NumAlerts',
                                      'Number of alerts', str(len(alerts)))

        scan = check_bool(rd.get('scan', False), 'scan field of ' + what)

        r_inter_signals = check_list(rd.get('inter_signal_list', []),
                                     'inter_signal_list field')
        inter_signals = [
            InterSignal.from_raw(
                params,
                f'entry {idx + 1} of the inter_signal_list field in {what}',
                entry) for idx, entry in enumerate(r_inter_signals)
        ]

        bus_interfaces = (BusInterfaces.from_raw(
            rd['bus_interfaces'], 'bus_interfaces field of ' + where))
        inter_signals += bus_interfaces.inter_signals()

        clocking = Clocking.from_raw(rd['clocking'],
                                     'clocking field of ' + what)

        is_split_ip = check_bool(rd.get('is_split_ip', False),
                                 'is_split_ip field of ' + what)

        # The scan ports go to one partition only, the one in the power domain where the scan
        # signals are generated. That partition passes them to the other partition, as for any input
        # of a split IP. The scan ports are not inter-signals, so this field gives their partition.
        # The default is the primary partition.
        scan_partition = check_str(rd.get('scan_partition', PART_PRIMARY),
                                   'scan_partition field of ' + what)
        if scan_partition not in (PART_PRIMARY, PART_SECONDARY):
            raise ValueError(f'scan_partition field of {what} is {scan_partition!r}, but must be '
                             f'{PART_PRIMARY!r} or {PART_SECONDARY!r}.')
        if scan_partition == PART_SECONDARY and not is_split_ip:
            raise ValueError(f'{what} puts its scan ports in the secondary partition, but it '
                             f'is not a split IP.')

        reinits = Signal.from_raw_list('reinit signals for block ' + name,
                                       rd.get('reinit_list', []))
        for sig in reinits:
            if not sig.name.endswith("_i", 1):
                raise ValueError(
                    f'reinit signal {sig.name} must be of the format <x>_i for comportability.')
        reinit_list = list(reinits)
        init_block.add_reinits(reinit_list)

        # Build register block if IP really defined registers. IPs with an empty list of registers
        # but auto-generated registers should still be built.
        if "registers" in rd:
            reg_blocks = RegBlock.build_blocks(init_block, rd["registers"],
                                               bus_interfaces, clocking, reinit_list, False)
        else:
            reg_blocks = {}

        memories = {
            name: Memory.from_raw(desc)
            for (name, desc) in rd.get('memory', {}).items()  # type: ignore
        }

        # The width of a chip IO may be set by an exposed parameter.
        xputs = (Signal.io_list_from_raw('available_inout_list for block ' + name,
                                         rd.get('available_inout_list', []), params),
                 Signal.io_list_from_raw('available_input_list for block ' + name,
                                         rd.get('available_input_list', []), params),
                 Signal.io_list_from_raw(
                     'available_output_list for block ' + name,
                     rd.get('available_output_list', []), params))
        wakeups = Signal.from_raw_list('wakeup_list for block ' + name,
                                       rd.get('wakeup_list', []))
        rst_reqs = Signal.from_raw_list('reset_request_list for block ' + name,
                                        rd.get('reset_request_list', []))

        # The is_split_ip serves as validation that splitting is intended.
        # Validate that:
        # - All parameters map to declared partitions.
        # - If is_split_ip is set, then the secondary partition must be
        #   declared.
        # - If is_split_ip is not set, then the secondary partition must not be
        #   declared.

        # Detect what partitions are declared by the IP by searching through
        # all applicable fields. Parameters don't declare partitions.
        declared = _declared_partitions(clocking, alerts, interrupts,
                                        inter_signals,
                                        # flatten all signals to a list
                                        [s for x in xputs for s in x] +
                                        list(wakeups) + list(rst_reqs))
        partitions = [p for p in PARTITIONS if p in declared]

        # Validate is_split_ip setting
        if is_split_ip and PART_SECONDARY not in declared:
            raise ValueError(
                f'{what} is marked is_split_ip, but nothing is assigned to '
                'its secondary partition.')
        if is_split_ip and not clocking.has_partition(PART_SECONDARY):
            raise ValueError(
                f'{what} is marked is_split_ip, but its secondary partition '
                'declares no clocking.')
        if not is_split_ip and PART_SECONDARY in declared:
            raise ValueError(
                f'{what} assigns {", ".join(declared[PART_SECONDARY])} to the '
                'secondary partition, but is not marked is_split_ip.')

        # Validate parameters
        for param in params.by_name.values():
            if param.partition == PART_BOTH:
                if not is_split_ip:
                    raise ValueError(
                        f'{what} assigns parameter {param.name} to both '
                        f'partitions, but is not marked is_split_ip.')
            elif param.partition not in partitions:
                raise ValueError(
                    f'{what} assigns parameter {param.name} to the '
                    f'{param.partition} partition, but the block has no such '
                    f'partition.')

        # Auto-generated pwrmgr connections (wakeups and reset requests) refer
        # to the IP's inter-module signal of the same name, qualified by
        # partition for a split IP. A wakeup or reset request must therefore sit
        # in the same partition as its matching inter-module signal.
        im_partitions: dict[str, set[str]] = {}
        for s in inter_signals:
            im_partitions.setdefault(s.name, set()).add(s.partition)
        for kind, sigs in (('wakeup', wakeups), ('reset request', rst_reqs)):
            for sig in sigs:
                parts = im_partitions.get(sig.name)
                if parts is not None and sig.partition not in parts:
                    raise ValueError(
                        f'{what} declares {kind} {sig.name!r} in the '
                        f'{sig.partition} partition, but its inter-module '
                        f'signal is in the {", ".join(sorted(parts))} '
                        'partition. They must be in the same partition.')

        # A split IP additionally needs an alert count per partition, since each
        # partition module carries only its own alerts. Generated here, once the
        # partitions are known.
        if alerts and len(partitions) > 1:
            for partition in partitions:
                count = len([a for a in alerts if a.partition == partition])
                _add_generated_localparam(
                    params, what, f'NumAlerts{partition.capitalize()}',
                    f'Number of alerts in the {partition} partition',
                    str(count))

        expose_reg_if = check_bool(rd.get('expose_reg_if', False),
                                   'expose_reg_if field of ' + what)

        scan_reset = check_bool(rd.get('scan_reset', False),
                                'scan_reset field of ' + what)

        scan_en = check_bool(rd.get('scan_en', False),
                             'scan_en field of ' + what)

        # Check that register blocks are in bijection with device interfaces
        reg_block_names = reg_blocks.keys()
        mem_names = memories.keys()
        dev_if_names = []  # type: list[str | None]
        dev_if_names += bus_interfaces.named_devices
        if bus_interfaces.has_unnamed_device:
            dev_if_names.append(None)

        conflicts = set(reg_block_names).intersection(set(mem_names))
        if conflicts:
            raise ValueError(f"IP block {name} defines some register blocks "
                             f"and memories with the name: {list(conflicts)}")
        if set(reg_block_names) | set(mem_names) != set(dev_if_names):
            raise ValueError("IP block {} defines device interfaces, named {} "
                             "but its registers don't match (they are keyed "
                             "by {}).".format(name, dev_if_names,
                                              list(reg_block_names)))

        return IpBlock(name, cip_id, version, regwidth, params, reg_blocks,
                       memories, interrupts, no_auto_intr, alerts, no_auto_alert,
                       scan, inter_signals, bus_interfaces, clocking, reinit_list,
                       xputs, wakeups, rst_reqs, expose_reg_if, scan_reset, scan_en,
                       countermeasures, features, partitions, node, is_split_ip,
                       scan_partition)

    @staticmethod
    def from_text(txt: str,
                  param_defaults: list[tuple[str, str]],
                  where: str,
                  node: str = '') -> 'IpBlock':
        '''Load an IpBlock from an hjson description in txt'''
        return IpBlock.from_raw(param_defaults, _hjson_loads(txt, where),
                                where, node)

    @staticmethod
    def from_path(path: str,
                  param_defaults: list[tuple[str, str]]) -> 'IpBlock':
        '''Load an IpBlock from an hjson description in a file at path'''
        with open(path, 'r', encoding='utf-8') as handle:
            return IpBlock.from_text(handle.read(), param_defaults,
                                     'file at {!r}'.format(path))

    def alias_from_raw(self, scrub: bool, raw: object, where: str) -> None:
        '''Parses and validates an alias reg block and adds it to this IpBlock.

        The alias register definitions are compared with the corresponding
        generic register definitions in self.reg_blocks to ensure that the
        register and field structure is the same. Only a subset of register
        and field attributes may differ and all other attributes must be
        identical. The overridable attributes are defined in register.py and
        field.py, but typically comprise attributes like 'name', 'desc',
        'resval' and 'tags'.

        The alias register information is then applied to the self.reg_blocks
        datastructure. Generic register descriptions with no associated alias
        register definition just remain unmodified, meaning that the user can
        choose to only provide alias overrides for a subset of all registers.
        The resulting "augmented" register block is therefore always guaranteed
        to be structurally identical to the unmodified generic register block.

        Note that the alias register definition also overrides the hier_path
        variable associated with the corresponding bus interfaces.

        Setting the scrub argument to True will scrub sensitive fields in the
        alias definition and replace the entire register block of the target
        interface with the scrubbed alias reg block. This is helpful to create
        the generic CSR structure matching the alias definition automatically.
        '''
        rd = check_keys(raw, 'block at ' + where,
                        list(REQUIRED_ALIAS_FIELDS.keys()),
                        list(OPTIONAL_ALIAS_FIELDS.keys()))

        alias_bus_interfaces = (BusInterfaces.from_raw(
            rd['bus_interfaces'], 'bus_interfaces of block at ' + where))
        if ((alias_bus_interfaces.has_unnamed_host or
             alias_bus_interfaces.named_hosts)):
            raise ValueError("Alias registers cannot be defined for host "
                             "interfaces (in block at {}).".format(where))
        # Alias register definitions are only compatible with named devices.
        if ((alias_bus_interfaces.has_unnamed_device or
             self.bus_interfaces.has_unnamed_device)):
            raise ValueError("Alias registers must use named devices "
                             "(in block at {}).".format(where))

        # Check that the device interface names are
        # a subset of the already defined register blocks
        bus_device_names = set(self.bus_interfaces.named_devices)
        alias_bus_device_names = set(alias_bus_interfaces.named_devices)
        if not alias_bus_device_names.issubset(bus_device_names):
            raise ValueError("Alias file {} refers to device names {} that "
                             "do not map to device names in {}.".format(
                                 where, list(alias_bus_device_names),
                                 self.name))

        self.alias_impl = check_name(rd['alias_impl'],
                                     'alias_impl of block at ' + where)

        alias_target = check_name(rd['alias_target'],
                                  'alias_target of block at ' + where)

        if alias_target != self.name:
            raise ValueError("Alias target block name {} in {} "
                             "does not match block name {}.".format(
                                 alias_target, where, self.name))

        init_block = RegBlock(self.regwidth, self.params)

        alias_reg_blocks = RegBlock.build_blocks(init_block, rd['registers'],
                                                 self.bus_interfaces,
                                                 self.clocking,
                                                 self.reinit_list, True)

        # Check that alias register block names are
        # a subset of the already defined register blocks
        alias_reg_block_names = set(alias_reg_blocks.keys())

        if not alias_reg_block_names.issubset(set(self.reg_blocks.keys())):
            raise ValueError("Alias file {} refers to register blocks {} that "
                             "do not map to register blocks in {}.".format(
                                 where, list(alias_reg_block_names),
                                 self.name))

        # Check that the alias bus interface names and register blocks match
        if alias_reg_block_names != alias_bus_device_names:
            raise ValueError("Interface and register block names do not match "
                             "in {}.".format(where))

        # Validate alias registers against the generic reg blocks,
        # and enhance the information in the existing datastructures.
        for block_key, alias_block in alias_reg_blocks.items():
            # Double check the interface definition options
            if self.bus_interfaces.device_async:
                if not alias_bus_interfaces.device_async:
                    raise ValueError('Missing device_async key in alias '
                                     'interface {} in {}'.format(
                                         block_key, where))
                if ((alias_bus_interfaces.device_async[block_key] !=
                     self.bus_interfaces.device_async[block_key])):
                    raise ValueError('Inconsistent configuration of interface '
                                     '{} in {}'.format(block_key, where))

            if scrub:
                # scrub alias definitions and replace the entire block.
                alias_block.scrub_alias(where)
                self.reg_blocks[block_key] = alias_block
            else:
                # Override hier path of aliased interface
                hier_path = alias_bus_interfaces.device_hier_paths[block_key]
                self.bus_interfaces.device_hier_paths[block_key] = hier_path

                # Validate and apply alias definitions
                self.reg_blocks[block_key].apply_alias(alias_block, where)

    def alias_from_text(self, scrub: bool, txt: str, where: str) -> None:
        '''Load alias regblocks from an hjson description in txt'''
        self.alias_from_raw(scrub, _hjson_loads(txt, where), where)

    def alias_from_path(self, scrub: bool, path: str) -> None:
        '''Load alias regblocks from an hjson description in a file at path'''
        with open(path, 'r', encoding='utf-8') as handle:
            self.alias_from_text(scrub, handle.read(),
                                 'alias file at {!r}'.format(path))

    def _asdict(self) -> dict[str, object]:
        ret = {'name': self.name, 'regwidth': self.regwidth}
        if len(self.reg_blocks) == 1 and None in self.reg_blocks:
            ret['registers'] = self.reg_blocks[None].as_dicts()
        else:
            ret['registers'] = {
                k: v.as_dicts()
                for k, v in self.reg_blocks.items()
            }

        ret['param_list'] = self.params.as_dicts()
        ret['cip_id'] = self.cip_id
        ret['version'] = str(self.version)
        ret['interrupt_list'] = self.interrupts
        ret['no_auto_intr_regs'] = self.no_auto_intr
        ret['alert_list'] = self.alerts
        ret['no_auto_alert_regs'] = self.no_auto_alert
        ret['scan'] = self.scan
        ret['inter_signal_list'] = self.inter_signals
        ret['bus_interfaces'] = self.bus_interfaces.as_dicts()

        ret['clocking'] = self.clocking.as_raw()

        # Only emitted for split IPs, so non-split IPs see default attribute.
        if self.is_split_ip:
            ret['is_split_ip'] = self.is_split_ip

        if self.reinit_list:
            ret['reinit_list'] = self.reinit_list

        inouts, inputs, outputs = self.xputs
        if inouts:
            ret['available_inout_list'] = inouts
        if inputs:
            ret['available_input_list'] = inputs
        if outputs:
            ret['available_output_list'] = outputs

        if self.wakeups:
            ret['wakeup_list'] = self.wakeups
        if self.reset_requests:
            ret['reset_request_list'] = self.reset_requests

        ret['scan_reset'] = self.scan_reset
        ret['scan_en'] = self.scan_en
        if self.scan_partition != PART_PRIMARY:
            ret['scan_partition'] = self.scan_partition

        return ret

    def get_rnames(self) -> set[str]:
        ret = set()  # type: set[str]
        for rb in self.reg_blocks.values():
            ret = ret.union(set(rb.name_to_offset.keys()))
        return ret

    def get_signals_as_list_of_dicts(
        self, param_values: Optional[Mapping[str, object]] = None
    ) -> list[dict[str, object]]:
        '''Return all chip IO signals

        param_values (e.g. the param_decl field of a top-level instance) resolves
        parameter-dependent signal widths.
        '''
        result = []
        for iodir, xput in zip(('inout', 'input', 'output'), self.xputs):
            for sig in xput:
                result.append(sig.as_nwt_dict(iodir, param_values))
        return result

    def get_signal_by_name_as_dict(
        self, name: str, param_values: Optional[Mapping[str, object]] = None
    ) -> dict[str, object]:
        '''Look up and return signal by name'''
        sig_list = self.get_signals_as_list_of_dicts(param_values)
        for sig in sig_list:
            if sig['name'] == name:
                return sig
        else:
            raise ValueError("Signal {} does not exist in IP block {}".format(
                name, self.name))

    def has_shadowed_reg(self) -> bool:
        '''Return boolean indication whether reg block contains shadowed registers'''

        for rb in self.reg_blocks.values():
            if rb.has_shadowed_reg():
                return True

        # if we are here, then no one has a shadowed register
        return False

    def shadowed_reset_port(self, port: str) -> Optional[str]:
        '''Return the shadowed reset port of the given port if it exists, otherwise None'''
        # Only a block with shadowed registers has a shadowed reset.
        if not self.has_shadowed_reg():
            return None
        # The shadowed reset only comes with the primary reset.
        if port != self.clocking.primary.reset:
            return None

        match = re.match(r'^rst_([A-Za-z0-9_]+)_ni?', port)
        if match:
            return f'rst_{match.group(1)}_shadowed_ni'
        return 'rst_shadowed_ni'

    def get_primary_clock(self, partition: str = PART_PRIMARY) -> Optional[ClockingItem]:
        '''Return the primary clock of the given partition of a block'''

        return self.clocking.get_primary_clock(partition)

    def alerts_for(self, partition: Optional[str] = PART_PRIMARY) -> list[Alert]:
        return filter_by_partition(self.alerts, partition)

    def interrupts_for(self,
                       partition: Optional[str] = PART_PRIMARY) -> list[Interrupt]:
        return filter_by_partition(self.interrupts, partition)

    def xputs_for(
        self, partition: Optional[str] = PART_PRIMARY
    ) -> tuple[list[Signal], list[Signal], list[Signal]]:
        inouts, inputs, outputs = self.xputs
        return (filter_by_partition(inouts, partition),
                filter_by_partition(inputs, partition),
                filter_by_partition(outputs, partition))

    def check_cm_annotations(self, rtl_names: dict[str, list[tuple[str, int]]],
                             hjson_path: str) -> bool:
        '''Check RTL annotations against countermeasure list of this block'''

        return CounterMeasure.check_annotation_list(self.name, hjson_path,
                                                    rtl_names,
                                                    self.countermeasures)

    def check_regwens(self) -> bool:
        """Checks all regwens are used in at least one other CSR

        This relies on the regwen having the string "REGWEN" in its name.
        The uses should be in the "regwen" field of a CSR.
        """
        log.debug(f"Checking regwens for IP {self.name}")
        status: bool = True
        for rb in self.reg_blocks.values():
            rb_name = rb.name if rb.name else "default"
            log.debug(f"Register block: {rb_name}")
            regwen_names: list[str] = [
                reg.name for reg in rb.registers if "REGWEN" in reg.name
            ]
            unused_regwens: list[str] = []
            for regwen in regwen_names:
                regwen_users = []
                for reg in rb.registers:
                    if reg.regwen == regwen:
                        regwen_users.append(reg)
                for multi_reg in rb.multiregs:
                    for reg in multi_reg.pregs:
                        if reg.regwen == regwen:
                            regwen_users.append(reg)
                if not regwen_users:
                    unused_regwens.append(regwen)
                else:
                    log.debug(
                        f"Regwen {regwen} in {self.name}'s {rb_name} register "
                        "block controls the following registers:")
                    for r in regwen_users:
                        log.debug(f"  {r.name}")
            if unused_regwens:
                log.error(f"Unused regwen(s) in {self.name} {rb_name} "
                          f"register block: {', '.join(unused_regwens)}")
                status = False
        return status

    def get_alert_by_name(self, name: str) -> Optional[Alert]:
        for alert in self.alerts:
            if alert.name == name:
                return alert
        return None
