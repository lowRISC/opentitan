# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

"""Steady pin watch on a scripted pin. No simulator required."""
import asyncio
from itertools import count
from types import SimpleNamespace
import unittest
from unittest import mock

from cocotb.binary import BinaryValue

from watch import Steady


class Pin:
    """A pin whose changes wake the watcher, as Edge does in the simulator."""

    def __init__(self, value):
        self.value = BinaryValue(value)
        self._edge = None

    def edge(self):
        """Return a future that the next change of the pin completes."""
        self._edge = asyncio.get_running_loop().create_future()
        return self._edge

    async def set(self, value):
        """Change the pin to value and wake the watcher."""
        await asyncio.sleep(0)  # simulation time advances only after the watcher waits
        self.value = BinaryValue(value)
        if self._edge is not None and not self._edge.done():
            self._edge.set_result(None)
        await asyncio.sleep(0)


class SteadyTest(unittest.IsolatedAsyncioTestCase):
    """Steady records departures at start, on every change and at stop."""

    def setUp(self):
        """Run the watcher on asyncio in place of the cocotb scheduler."""
        self.tasks = []

        def start_soon(coro):
            self.tasks.append(asyncio.ensure_future(coro))
            return SimpleNamespace(kill=self.tasks[-1].cancel)

        for name, kw in (("watch.Edge", {"side_effect": lambda pin: pin.edge()}),
                         ("watch.get_sim_time", {"side_effect": count(10, 10)}),
                         ("watch.cocotb.start_soon", {"side_effect": start_soon})):
            patcher = mock.patch(name, **kw)
            patcher.start()
            self.addCleanup(patcher.stop)

    async def window(self, initial, level, changes):
        """Start watching a pin at initial for level, then apply changes."""
        pin = Pin(initial)
        steady = Steady(pin, level, "Masked pin").start()
        for value in changes:
            await pin.set(value)
        return pin, steady

    async def test_steady(self):
        """No departure passes, and stop() ends the watch."""
        for level in (0, 1):
            with self.subTest(level=level):
                pin, steady = await self.window(str(level), level, [])
                steady.stop()
                await asyncio.sleep(0)
                self.assertTrue(self.tasks[-1].cancelled())
                # The window is over: later changes are not recorded.
                await pin.set(str(1 - level))
                self.assertEqual(steady.departures, [])

    async def test_pulse_back_at_level(self):
        """A pulse fails even when the pin is back at level by stop()."""
        for initial, level, changes in (("0", 0, ["1", "0"]), ("1", 1, ["0", "1"]),
                                        ("0", 0, ["x", "0"])):
            with self.subTest(level=level, changes=changes):
                pin, steady = await self.window(initial, level, changes)
                self.assertEqual(int(pin.value), level)
                with self.assertRaisesRegex(AssertionError,
                                            rf"Masked pin: expected {level} throughout, "
                                            rf"saw 1 departures: \['{changes[0]} at \d+ ns'\]"):
                    steady.stop()

    async def test_window_edges(self):
        """Departures at start and in the same step as stop() are caught."""
        # Already wrong at start, before any edge.
        _, steady = await self.window("1", 0, ["0"])
        with self.assertRaisesRegex(AssertionError, r"saw 1 departures: \['1 at"):
            steady.stop()
        # Changed in the same step as stop(), before the watcher could run.
        pin, steady = await self.window("0", 0, [])
        pin.value = BinaryValue("1")
        with self.assertRaisesRegex(AssertionError, r"saw 1 departures: \['1 at"):
            steady.stop()


if __name__ == "__main__":
    unittest.main()
