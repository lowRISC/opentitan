// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/tests/eg2_scenarios/scenario_internal.h"

scenario_result_t scenario_run(const scenario_command_t *command) {
  if (!scenario_arguments_valid(command)) {
    return (scenario_result_t){.status = kScenarioBadArgument};
  }
  switch (command->id) {
    case kScenarioColdBoot:
      return scenario_cold_boot(command);
    case kScenarioHandover:
    case kScenarioHandoverInterrupt:
      return scenario_handover(command);
    case kScenarioDebugRun:
    case kScenarioJtag:
      return scenario_jtag(command);
    case kScenarioSysrst:
      return scenario_sysrst(command);
    case kScenarioBusError:
    case kScenarioConcurrent:
    case kScenarioConnectivity:
      return scenario_fabric(command);
    case kScenarioInterrupt:
      return scenario_interrupt(command);
    case kScenarioAlertRoute:
      return scenario_alert_route(command);
    case kScenarioSram:
      return scenario_sram(command);
    case kScenarioCapability:
    case kScenarioMmioCapability:
      return scenario_capability(command);
    case kScenarioRevoke:
    case kScenarioRevokeTraffic:
      return scenario_revoke(command);
    case kScenarioRramOps:
    case kScenarioRramPaths:
    case kScenarioRramRepair:
      return scenario_rram(command);
    case kScenarioOtpWindow:
    case kScenarioOtpLock:
      return scenario_otp(command);
    case kScenarioClock:
      return scenario_clock(command);
    case kScenarioHmac:
      return scenario_hmac(command);
    case kScenarioDataControl:
      return scenario_data_control(command);
    case kScenarioGpio:
      return scenario_gpio(command);
    case kScenarioUart:
      return scenario_uart(command);
    case kScenarioI2c:
      return scenario_i2c(command);
    case kScenarioAdc:
      return scenario_adc(command);
    default:
      return (scenario_result_t){.status = kScenarioUnsupported};
  }
}
