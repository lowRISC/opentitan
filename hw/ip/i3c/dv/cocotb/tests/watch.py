# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

"""Check that a DUT pin keeps one level for a whole window of a test."""
import cocotb
from cocotb.triggers import Edge
from cocotb.utils import get_sim_time


class Steady:
    """Record every departure of pin from level between start() and stop().

    The pin is sampled at start(), on every change and at stop(), so a pulse of any
    width fails even when the pin is back at level by the end. The background task
    only records; stop() raises in the test itself, so no failure is lost with the
    task. Stop before the operation that may legitimately change the pin.
    """

    def __init__(self, pin, level, what):
        self.pin, self.level, self.what = pin, level, what
        self.departures = []
        self._task = None

    def _sample(self):
        value = self.pin.value
        if not value.is_resolvable or int(value) != self.level:
            self.departures.append(f"{value} at {get_sim_time('ns')} ns")

    async def _watch(self):
        while True:
            await Edge(self.pin)
            self._sample()

    def start(self):
        """Sample the pin and start watching it; return self."""
        # The task is waiting on the pin before simulation time advances.
        self._sample()
        self._task = cocotb.start_soon(self._watch())
        return self

    def stop(self):
        """Stop watching, sample the pin once more and fail if it ever left level."""
        self._task.kill()
        self._sample()
        assert not self.departures, (
            f"{self.what}: expected {self.level} throughout, saw {len(self.departures)} "
            f"departures: {self.departures[:4]}")
