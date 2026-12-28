#!/usr/bin/env python3
# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
"""Tests for the OTP memory map and image generators."""

import unittest
from pathlib import Path

import hjson
from lib.OtpMemMap import OtpMemMap
from mako.template import Template


def _part(name: str, size: str = "16", **kwargs) -> dict:
    '''Returns a partition with a single item.'''
    return {
        "name": name,
        "bkout_type": False,
        "integrity": False,
        "items": [{"name": f"{name}_ITEM", "size": size}],
    } | kwargs


def _mmap(*parts: dict, **kwargs) -> OtpMemMap:
    '''Returns a map of 128 bytes with the given partitions and LIFE_CYCLE, which gets kwargs.'''
    return OtpMemMap({
        "otp": {"width": "2", "depth": "64", "part_align": "16"},
        "scrambling": {"keys": [], "digests": []},
        "partitions": [*parts, _part("LIFE_CYCLE", variant="LifeCycle", **kwargs)],
    })


def _layout(mmap: OtpMemMap) -> list:
    return [(part["offset"], part["size"]) for part in mmap.config["partitions"]]


class TestOtpMemMap(unittest.TestCase):

    def test_default_offsets(self) -> None:
        mmap = _mmap(_part("A"), _part("B"))
        self.assertEqual(_layout(mmap), [(0, 16), (16, 16), (32, 16)])

    def test_explicit_offset(self) -> None:
        mmap = _mmap(_part("A"), _part("B", offset="64"), _part("C", absorb=True))
        # C only absorbs the space behind B. The gap in front of B stays unused.
        self.assertEqual(_layout(mmap), [(0, 16), (64, 16), (80, 32), (112, 16)])
        self.assertEqual(mmap.get_item("B", "B_ITEM")["offset"], 64)

    def test_absorb_before_explicit_offset(self) -> None:
        # A fills the space up to B, also when there is none.
        for offset, layout in [("64", [(0, 64), (64, 16), (80, 16)]),
                               ("16", [(0, 16), (16, 16), (32, 16)])]:
            with self.subTest(offset):
                mmap = _mmap(_part("A", absorb=True), _part("B", offset=offset))
                self.assertEqual(_layout(mmap), layout)

    def test_absorb_shared(self) -> None:
        # A and B share the two free blocks in front of C. C gets the two in front of LIFE_CYCLE.
        mmap = _mmap(_part("A", "8", offset="0", absorb=True), _part("B", absorb=True),
                     _part("C", "8", offset="64", absorb=True), offset="112")
        self.assertEqual(_layout(mmap), [(0, 24), (32, 32), (64, 40), (112, 16)])

    def test_default_offset_made_explicit(self) -> None:
        # Fixing the last partition where it already is must not change the layout.
        path = Path(__file__).parents[2] / "hw/top_darjeeling/data/otp/otp_ctrl_mmap.hjson"
        mmap = OtpMemMap.from_mmap_path(path)
        config = hjson.loads(path.read_text())
        config["partitions"][-1]["offset"] = mmap.config["partitions"][-1]["offset"]
        self.assertEqual(_layout(OtpMemMap(config)), _layout(mmap))

    def test_invalid_offsets(self) -> None:
        for parts, error in [
            ([_part("A", offset="8")], "first partition must start at offset 0"),
            ([_part("A"), _part("B", offset="24")], "not a multiple of 16 bytes"),
            ([_part("A"), _part("B", offset="0")], "previous partition ends at offset 16"),
            ([_part("A"), _part("B", offset=False)], "cannot start at offset 0"),
        ]:
            with self.subTest(error), self.assertRaisesRegex(RuntimeError, error):
                _mmap(*parts)

    def test_map_too_large(self) -> None:
        with self.assertRaisesRegex(RuntimeError, "available 128, bytes required 144"):
            _mmap(*[_part(f"P{k}") for k in range(8)])


class TestOtpImgTemplate(unittest.TestCase):

    def test_invalid_alignment(self) -> None:
        template = Template(filename=str(Path(__file__).parent / "data" / "otp_ctrl_img.c.tpl"))
        item = {"name": "ITEM", "num_items": 1, "values": ["0x0"]}
        data = {"PART": {"alignment": 16, "items": [item]}}
        with self.assertRaisesRegex(ValueError, "Invalid alignment: 16"):
            template.render(fileheader="", data=data)


if __name__ == "__main__":
    unittest.main()
