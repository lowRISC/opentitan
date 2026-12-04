#!/usr/bin/env python3
# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
"""Flip a single bit in CREATOR_SW_CFG_IMMUTABLE_ROM_EXT_SHA384_HASH."""

import json
import sys

_PARTITION = "CREATOR_SW_CFG"
_FIELD = "CREATOR_SW_CFG_IMMUTABLE_ROM_EXT_SHA384_HASH"


def main() -> None:
    if len(sys.argv) != 4:
        sys.exit(f"Usage: {sys.argv[0]} <in.json> <out.json> <bit_index>")

    in_path, out_path, bit_index = sys.argv[1], sys.argv[2], int(sys.argv[3])
    if not 0 <= bit_index < 384:
        raise ValueError(f"bit_index out of range [0, 384): {bit_index}")

    with open(in_path, "r") as f:
        data = json.load(f)

    found = False
    for part in data["partitions"]:
        if part["name"] == _PARTITION:
            for item in part["items"]:
                if item["name"] == _FIELD:
                    if found:
                        raise ValueError(f"Duplicate {_FIELD} entry")
                    raw = item["value"]
                    orig = int(raw, 16)
                    if not 0 <= orig < (1 << 384):
                        raise ValueError(f"Unexpected digest value: {raw}")
                    item["value"] = f"0x{orig ^ (1 << bit_index):096x}"
                    found = True

    if not found:
        raise ValueError(f"{_FIELD} not found in {_PARTITION}")

    with open(out_path, "w") as f:
        json.dump(data, f, indent=4)


if __name__ == "__main__":
    main()
