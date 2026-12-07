# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
"""Provides support functions for the pinmux ipgen template."""

from typing import Dict, List, Tuple

from topgen.lib import PART_BOTH, PART_PRIMARY, PART_SECONDARY

# Maps pad attribute names to their pad_attr_t member name and width. This is required because the
# CSR field names and the SV code mismatch.
PAD_ATTR_FIELDS = {
    "invert": ("invert", 1),
    "virtual_od_en": ("virt_od_en", 1),
    "pull_en": ("pull_en", 1),
    "pull_select": ("pull_select", 1),
    "keeper_en": ("keep_en", 1),
    "schmitt_en": ("schmitt_en", 1),
    "od_en": ("od_en", 1),
    "input_disable": ("input_disable", 1),
    "slew_rate": ("slew_rate", 2),
    "drive_strength": ("drive_strength", 4),
}

# Number of constant selection options preceding the pads/peripheral outputs:
# INSEL has 0 and 1.
# OUTSEL has 0, 1, and high-Z.
INSEL_NUM_CONST = 2
OUTSEL_NUM_CONST = 3
# Default reset selections for INSEL and OUTSEL CSRs.
INSEL_RESVAL = 0  # constant 0
OUTSEL_RESVAL = 2  # high-Z

# A mapping to convert topgen partition names to RTL enum.
PARTITIONS_TO_RTL = {
    PART_PRIMARY: "MuxPartPrimary",
    PART_SECONDARY: "MuxPartSecondary",
    PART_BOTH: "MuxPartBoth",
}

ALL_PARTITION_OPTIONS = [PART_PRIMARY, PART_SECONDARY, PART_BOTH]
SINGLE_PARTITION_OPTIONS = [PART_PRIMARY, PART_SECONDARY]


def check_params(n_mio_pads: int, n_dio_pads: int, n_mio_periph_in: int, n_mio_periph_out: int,
                 mio_periph_ins: List[Dict], mio_periph_outs: List[Dict],
                 mio_pad_attr_resvals: List[Tuple[str, Dict]],
                 dio_pad_attr_resvals: List[Tuple[str, Dict]],
                 dio_partitions: List[Tuple[str, str]], mio_pad_wakeup: List[bool],
                 dio_pad_wakeup: List[bool]) -> None:
    """Check the parameters passed to the pinmux template."""
    errors: List[str] = []
    _check_pad_attrs(errors, "mio_pad_attr_resvals", n_mio_pads, mio_pad_attr_resvals)
    _check_pad_attrs(errors, "dio_pad_attr_resvals", n_dio_pads, dio_pad_attr_resvals)
    _check_dio_partitions(errors, n_dio_pads, dio_partitions, SINGLE_PARTITION_OPTIONS)
    # The pad attrs lists have one entry per pad, take the pad names from there.
    mio_pad_names = [name for name, _ in mio_pad_attr_resvals]
    dio_pad_names = [name for name, _ in dio_pad_attr_resvals]
    _check_pad_wakeup(errors, "mio_pad_wakeup", n_mio_pads, mio_pad_names, mio_pad_wakeup)
    _check_pad_wakeup(errors, "dio_pad_wakeup", n_dio_pads, dio_pad_names, dio_pad_wakeup)
    _check_mio_periph_list(errors, "input", n_mio_pads, mio_pad_names, n_mio_periph_in,
                           mio_periph_ins, ALL_PARTITION_OPTIONS, True)
    _check_mio_periph_list(errors, "output", n_mio_pads, mio_pad_names, n_mio_periph_out,
                           mio_periph_outs, SINGLE_PARTITION_OPTIONS, False)
    for pad in range(n_mio_pads):
        outs = [periph.get("name") for periph in mio_periph_outs
                if periph.get("default_pad") == pad]
        if len(outs) > 1:
            errors.append(f"MIO pad {_pad_name(mio_pad_names, pad)} is the default pad of "
                          f"multiple outputs {outs}")
    assert not errors, "\n".join(errors)


def _check_pad_attrs(errors: List[str], param: str, n_pads: int,
                     pad_attrs: List[Tuple[str, Dict]]) -> None:
    """Validate that the pad attribute parameter specifies each pad correctly."""
    if len(pad_attrs) != n_pads:
        errors.append(f"{param} needs {n_pads} entries, got {len(pad_attrs)}")
    for name, attrs in pad_attrs:
        if not isinstance(attrs, dict):
            errors.append(f"pad attrs of {name} must be a dict, got {attrs!r}")
            continue
        for field, value in attrs.items():
            if field not in PAD_ATTR_FIELDS:
                errors.append(f"pad attrs of {name} has unknown field {field}. "
                              f"Valid fields are {list(PAD_ATTR_FIELDS)}")
                continue
            max_value = (1 << PAD_ATTR_FIELDS[field][1]) - 1
            if type(value) is not int or not 0 <= value <= max_value:
                errors.append(f"pad attrs of {name} has {field}: {value!r}. Expected an int in "
                              f"[0, {max_value}]")


def _pad_name(mio_pad_names: List[str], pad: object) -> str:
    return mio_pad_names[pad] if type(pad) is int and 0 <= pad < len(mio_pad_names) else repr(pad)


def _pad_indices(periph: Dict, n_mio_pads: int) -> List[int]:
    """Get the pad indices of all pads a peripheral is muxable to.

    An empty pads entry expands to all MIO pads.
    """
    return periph["pads"] or list(range(n_mio_pads))


def _check_pad_wakeup(errors: List[str], param: str, n_pads: int, pad_names: List[str],
                      pad_wakeup: List[bool]) -> None:
    """Validate that the wakeup parameter has one bool per pad."""
    if len(pad_wakeup) != n_pads:
        errors.append(f"{param} needs {n_pads} entries, got {len(pad_wakeup)}")
    for idx, wakeup in enumerate(pad_wakeup):
        if type(wakeup) is not bool:
            errors.append(f"{param} has {wakeup!r} for pad {_pad_name(pad_names, idx)}. "
                          "Expected a bool")


def _check_mio_periph_list(errors: List[str], kind: str, n_mio_pads: int,
                           mio_pad_names: List[str], n_periphs: int, periphs: List[Dict],
                           partitions: List[str], expect_const_default: bool) -> None:
    """Check a list of dicts defining the muxing, partition and default selection.

    Each list item is for one MIO peripheral input or output.
    """
    if len(periphs) != n_periphs:
        errors.append(f"Expected {n_periphs} MIO {kind}s, got {len(periphs)}")
    for periph in periphs:
        if not {"name", "pads", "partition"} <= set(periph):
            errors.append(f"MIO {kind} {periph} needs a name, pads and partition")
            continue
        name, pads = periph["name"], periph["pads"]
        unknown = set(periph) - {"name", "pads", "partition", "default_pad", "default_const"}
        if unknown:
            errors.append(f"MIO {kind} {name} has unknown keys {sorted(unknown)}")
        if periph["partition"] not in partitions:
            errors.append(f"MIO {kind} {name} has the partition {periph['partition']!r}. Expected "
                          f"one of {partitions}")
        if "default_pad" in periph and "default_const" in periph:
            errors.append(f"MIO {kind} {name} has more than one default")
        for pad in pads:
            if type(pad) is not int or not 0 <= pad < n_mio_pads:
                errors.append(f"MIO {kind} {name} has pad {pad!r}. Expected an int in "
                              f"[0, {n_mio_pads - 1}]")
        dups = sorted({_pad_name(mio_pad_names, pad) for pad in pads if pads.count(pad) > 1})
        if dups:
            errors.append(f"MIO {kind} {name} lists the pads {dups} more than once")
        if "default_pad" in periph:
            default_pad = periph["default_pad"]
            if type(default_pad) is not int:
                errors.append(f"MIO {kind} {name} has the default pad {default_pad!r}. Expected a "
                              "pad index")
            elif default_pad not in _pad_indices(periph, n_mio_pads):
                errors.append(f"MIO {kind} {name} has the default pad "
                              f"{_pad_name(mio_pad_names, default_pad)} which is not one of its "
                              "muxable pads")
        if "default_const" in periph:
            const = periph["default_const"]
            if not expect_const_default:
                errors.append(f"MIO {kind} {name} has the constant default {const!r}. The default "
                              f"of an {kind} must be a pad.")
            elif type(const) is not int or const not in (0, 1):
                errors.append(f"MIO {kind} {name} has the default {const!r}. Expected a pad or the "
                              "constant 0 or 1")


def _check_dio_partitions(errors: List[str], n_dio_pads: int,
                          dio_partitions: List[Tuple[str, str]],
                          partitions: List[str]) -> None:
    """Validate that each DIO is assigned to a valid partition."""
    if len(dio_partitions) != n_dio_pads:
        errors.append(f"dio_partitions needs {n_dio_pads} entries, got {len(dio_partitions)}")
    for name, part in dio_partitions:
        if part not in partitions:
            errors.append(f"DIO {name} has the partition {part!r}. Expected one of "
                          f"{partitions}")


def _sel_mask(idxs: List[int], num_const: int) -> int:
    """Generate the bitmask of legal select values including the constants options."""
    mask = (1 << num_const) - 1
    for idx in idxs:
        mask |= 1 << (idx + num_const)
    return mask


def mio_insel_legal(n_mio_pads: int, mio_periph_ins: List[Dict]) -> List[Tuple[str, int]]:
    """Legal MIO_PERIPH_INSEL values as (name, bitmask), one per peripheral input.

    A 1 in the bitmask allows muxing the pad with that index to the peripheral input.
    """
    return [(periph["name"], _sel_mask(_pad_indices(periph, n_mio_pads), INSEL_NUM_CONST))
            for periph in mio_periph_ins]


def mio_outsel_legal(mio_pad_names: List[str],
                     mio_periph_outs: List[Dict]) -> List[Tuple[str, int]]:
    """Legal MIO_OUTSEL values as (pad name, bitmask), one per MIO pad.

    A 1 in the bitmask allows muxing the peripheral output with that index to the pad.
    """
    out_pads = [_pad_indices(periph, len(mio_pad_names)) for periph in mio_periph_outs]
    return [(name, _sel_mask([idx for idx, pads in enumerate(out_pads) if pad in pads],
                             OUTSEL_NUM_CONST))
            for pad, name in enumerate(mio_pad_names)]


def mio_insel_resvals(mio_periph_ins: List[Dict]) -> List[int]:
    """MIO_PERIPH_INSEL reset values, one per peripheral input."""
    return [periph["default_pad"] + INSEL_NUM_CONST if "default_pad" in periph else
            periph.get("default_const", INSEL_RESVAL) for periph in mio_periph_ins]


def mio_outsel_resvals(n_mio_pads: int, mio_periph_outs: List[Dict]) -> List[int]:
    """MIO_OUTSEL reset values, one per MIO pad."""
    resvals = [OUTSEL_RESVAL] * n_mio_pads
    for idx, periph in enumerate(mio_periph_outs):
        if "default_pad" in periph:
            resvals[periph["default_pad"]] = idx + OUTSEL_NUM_CONST
    return resvals


def mio_periph_in_partition(mio_periph_ins: List[Dict]) -> List[Tuple[str, str]]:
    """Returns (name, muxing_partition_e literal) for each MIO peripheral input."""
    return [(periph["name"], PARTITIONS_TO_RTL[periph["partition"]]) for periph in mio_periph_ins]


def mio_outsel_in_primary(mio_periph_outs: List[Dict]) -> List[Tuple[str, bool]]:
    """Returns (name, OUTSEL is in the primary partition) for each MIO peripheral output."""
    return [(periph["name"], periph["partition"] == PART_PRIMARY) for periph in mio_periph_outs]


def mio_in_muxed_in(mio_periph_ins: List[Dict], partition: str) -> List[bool]:
    """Returns for each MIO peripheral input whether it is muxed in the given partition."""
    return [periph["partition"] in [partition, PART_BOTH] for periph in mio_periph_ins]


def mio_pad_muxed_in(n_mio_pads: int, mio_periph_outs: List[Dict], partition: str) -> List[bool]:
    """Returns for each MIO pad whether its output mux is in the given partition.

    By default, the output mux of a pad is in the primary partition. Only a pad whose legal
    peripheral outputs are all in the secondary partition is muxed there.
    """
    pad_parts = [set() for _ in range(n_mio_pads)]
    for periph in mio_periph_outs:
        for pad in _pad_indices(periph, n_mio_pads):
            pad_parts[pad].add(periph["partition"])
    in_secondary = [parts == {PART_SECONDARY} for parts in pad_parts]
    return in_secondary if partition == PART_SECONDARY else [not s for s in in_secondary]


def dio_pad_source_in_primary(dio_partitions: List[Tuple[str, str]]) -> List[Tuple[str, bool]]:
    """Returns (name, peripheral of the DIO is in primary partition) for each DIO."""
    return [(name, part == PART_PRIMARY) for name, part in dio_partitions]


def gen_index_label(items: List[Tuple], offset: int = 0) -> List[Tuple]:
    """Replace the name of each (name, ...) tuple by a label with the right aligned index of the
    item, starting at offset."""
    width = len(str(max(len(items) + offset - 1, 0)))
    return [(f"{idx + offset:>{width}}: {name}", *rest) for idx, (name, *rest) in enumerate(items)]


def pad_attr_sv(attrs: Dict[str, int]) -> str:
    """Render the attrs of a pad as pad_attr_t constant."""
    members = [f"{PAD_ATTR_FIELDS[field][0]}: {PAD_ATTR_FIELDS[field][1]}'h{value:x}"
               for field, value in attrs.items()]
    return "pad_attr_t'{" + ", ".join(members + ["default: '0"]) + "}"


def sv_hex(value: int, width: int) -> str:
    """Render value as sized SV hex literal."""
    return f"{width}'h{value:0{(width + 3) // 4}x}"


def render_resval(vals: List[int]) -> object:
    """Render a multireg reset value, indexed per instance if the values differ."""
    return vals[0] if len(set(vals)) == 1 else f'"{vals}[multireg_idx]"'


def render_attr_resval(pad_attrs: List[Tuple[str, Dict]], field: str) -> object:
    """Render the reset value of a pad attribute field, indexed per pad if the pads differ."""
    return render_resval([attrs.get(field, 0) for _, attrs in pad_attrs])
