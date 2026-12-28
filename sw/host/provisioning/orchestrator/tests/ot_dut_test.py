# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
"""Unittests for ot_dut.py module."""

import json
import tempfile
import unittest
from unittest import mock

import ot_dut
from device_id import DeviceId, DeviceIdentificationNumber
from sku_config import SkuConfig

_SKU_CONFIG = "sw/host/provisioning/orchestrator/configs/skus/emulation.json"


class TestOtDutSilicon(unittest.TestCase):

    def setUp(self):
        with open(_SKU_CONFIG, "r") as fp:
            sku_config = SkuConfig(**json.load(fp))
        din = DeviceIdentificationNumber(year=4,
                                         week=49,
                                         lot=343,
                                         wafer=72,
                                         wafer_x_coord=635,
                                         wafer_y_coord=242)
        log_dir = tempfile.TemporaryDirectory()
        self.addCleanup(log_dir.cleanup)
        self.dut = ot_dut.OtDut(logs_root_dir=log_dir.name,
                                sku_config=sku_config,
                                device_id=DeviceId(sku_config, din),
                                test_unlock_token=0,
                                test_exit_token=0,
                                fpga=None,
                                ate_mode=False,
                                fpga_dont_clear_bitstream=False,
                                log_ujson_payloads=False,
                                require_confirmation=False)
        self.dut._make_log_dir()

    def _run(self, stage, output):
        """Runs a stage with a host program that only prints `output`.

        Returns:
            The command line of the host program.
        """

        def fake_run(cmd, stdout_logfile, stderr_logfile):
            with open(stdout_logfile, "w") as f:
                f.write(output)
            open(stderr_logfile, "w").close()
            return mock.Mock(returncode=0)

        with mock.patch.object(ot_dut, "resolve_runfile", lambda path: path), \
                mock.patch.object(ot_dut, "run", side_effect=fake_run) as run:
            stage()
        return run.call_args.args[0]

    def test_cp_and_ft_interface(self):
        device_id = self.dut.device_id.to_hexstr()
        cp_data = {"cp_device_id": device_id[-32:]}
        cmd = self._run(self.dut.run_cp, f"CHIP_PROBE_DATA: {json.dumps(cp_data)}")
        self.assertIn("--interface=teacup", cmd)

        ft_data = {"device_id": device_id}
        cmd = self._run(self.dut.run_ft, f"PROVISIONING_DATA: {json.dumps(ft_data)}")
        self.assertIn("--interface=teacup", cmd)

    def test_cp_without_device_id(self):
        for output in ("", "CHIP_PROBE_DATA: {}",
                       'CHIP_PROBE_DATA: {"cp_device_id": }'):
            with self.subTest(output=output), \
                    mock.patch.object(ot_dut, "confirm") as confirm:
                with self.assertRaises(SystemExit) as e:
                    self._run(self.dut.run_cp, output)
                self.assertEqual(e.exception.code, 1)
                confirm.assert_not_called()


if __name__ == '__main__':
    unittest.main()
