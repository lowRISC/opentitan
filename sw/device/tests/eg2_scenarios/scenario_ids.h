// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_TESTS_EG2_SCENARIOS_SCENARIO_IDS_H_
#define OPENTITAN_SW_DEVICE_TESTS_EG2_SCENARIOS_SCENARIO_IDS_H_

// The scenario numbers a command can carry.
enum {
  kScenarioStop = 0,
  kScenarioColdBoot = 1,
  kScenarioHandover = 3,
  kScenarioHandoverInterrupt = 4,
  kScenarioJtag = 32,
  kScenarioSysrst = 66,
  kScenarioConnectivity = 7,
  kScenarioBusError = 8,
  kScenarioConcurrent = 10,
  kScenarioInterrupt = 11,
  kScenarioAlertRoute = 12,
  kScenarioSram = 13,
  kScenarioCapability = 15,
  kScenarioMmioCapability = 16,
  kScenarioRevoke = 18,
  kScenarioRevokeTraffic = 19,
  kScenarioRramOps = 21,
  kScenarioRramPaths = 22,
  kScenarioRramRepair = 24,
  kScenarioOtpWindow = 28,
  kScenarioOtpLock = 29,
  kScenarioDebugRun = 33,
  kScenarioClock = 41,
  kScenarioHmac = 45,
  kScenarioDataControl = 61,
  kScenarioGpio = 50,
  kScenarioUart = 51,
  kScenarioI2c = 55,
  kScenarioAdc = 58,
};

#endif  // OPENTITAN_SW_DEVICE_TESTS_EG2_SCENARIOS_SCENARIO_IDS_H_
