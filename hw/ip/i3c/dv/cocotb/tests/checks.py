# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

"""Compare private transfers with the data supplied over TL-UL or I3C."""
from tti import VT_ADDR


def check_write(transfer, expected, vt=0):
    """Check that a received private write went to virtual target vt and carried expected.

    Every descriptor must name vt's address alone (no group address), the last one must
    report success, and the payload must match byte for byte.
    """
    for desc in transfer.descriptors:
        assert desc.targets == 1 << vt, desc
        assert desc.address == VT_ADDR[vt] and not desc.is_group, desc
    assert transfer.descriptors[-1].status == 0, transfer.descriptors[-1]
    assert transfer.data == expected, f"RX payload: {transfer.data.hex()} != {expected.hex()}"


async def check_read(bus, payload, vt=0, *, send_rsvd=True):
    """Read from virtual target vt over I3C and check that it returns exactly payload.

    The controller asks for one byte more than payload, so the read only has the expected
    length if the target ends it on the final T-bit.
    """
    result = await bus.i3c_read(VT_ADDR[vt], len(payload) + 1, send_rsvd=send_rsvd)
    assert not result.nack, f"VT{vt} NACKed private read"
    actual = bytes(result.data)
    assert len(actual) == len(payload), (
        f"Expected target to end read at byte {len(payload)}, received {len(actual)}"
    )
    assert actual == payload, f"TX payload: {actual.hex()} != {payload.hex()}"
