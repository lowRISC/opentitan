# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

"""Compare private transfers with the data supplied over TL-UL or I3C."""
from tti import VT_ADDR


def check_write(transfer, expected, vt=0):
    for desc in transfer.descriptors:
        assert desc.targets == 1 << vt, desc
        assert desc.address == VT_ADDR[vt] and not desc.is_group, desc
    assert transfer.descriptors[-1].status == 0, transfer.descriptors[-1]
    assert transfer.data == expected, f"RX payload: {transfer.data.hex()} != {expected.hex()}"


async def check_read(bus, payload, vt=0, *, send_rsvd=True):
    # Leave room for one extra byte so only the target can end the read
    # at the expected length by driving the final T-bit low.
    result = await bus.i3c_read(VT_ADDR[vt], len(payload) + 1, send_rsvd=send_rsvd)
    assert not result.nack, f"VT{vt} NACKed private read"
    actual = bytes(result.data)
    assert len(actual) == len(payload), (
        f"Expected target to end read at byte {len(payload)}, received {len(actual)}"
    )
    assert actual == payload, f"TX payload: {actual.hex()} != {payload.hex()}"
