# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

"""Response status must catch a late entry even when a queue count lies."""
from types import SimpleNamespace
import unittest
from unittest.mock import AsyncMock, patch

from scenario import no_late_response


class QuietIntervalTest(unittest.IsolatedAsyncioTestCase):
    async def observe(self, count=0, ready=False, enabled=0x200, ignore_write=False):
        reg = SimpleNamespace(PIO_INTR_STATUS_ENABLE=4, PIO_INTR_STATUS=8)
        values = {4: enabled, 8: 0x10 if ready else 0}
        writes = []

        async def write(address, value):
            writes.append((address, value))
            if not ignore_write:
                values[address] = value

        async def read(address):
            if address == 8:
                self.assertEqual(values[4], enabled | 0x10)
            return values[address]

        tl = SimpleNamespace(read=read, write=write)
        hci = SimpleNamespace(levels=AsyncMock(return_value=(16, count, 0, 64)))
        with patch("scenario.Timer", new_callable=AsyncMock):
            try:
                await no_late_response(SimpleNamespace(reg=reg, tl=tl, hci=hci))
            finally:
                self.assertEqual(values[4], enabled)
        return writes

    async def test_preserve_masks(self):
        self.assertEqual(await self.observe(), [(4, 0x210), (4, 0x200)])
        self.assertEqual(await self.observe(enabled=0x210), [])

    async def test_inconsistent_status(self):
        with self.assertRaisesRegex(AssertionError, "RESP_READY_STAT"):
            await self.observe(ready=True)
        with self.assertRaisesRegex(AssertionError, "late or duplicate"):
            await self.observe(count=1)
        with self.assertRaisesRegex(AssertionError, "RESP_READY enable"):
            await self.observe(ignore_write=True)
