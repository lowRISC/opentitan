// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// The scenario session: the bench sends each command as one SPI TPM write, the
// firmware runs the command's scenario and replies with one SC_DONE line on the
// test console, until STOP.

#include <stddef.h>

#include "hw/top/top_earlgrey.h"
#include "sw/device/lib/arch/device.h"
#include "sw/device/lib/dif/dif_spi_device.h"
#include "sw/device/lib/testing/eg2/eg2_test.h"
#include "sw/device/tests/eg2_scenarios/scenario_internal.h"

#include "hw/top/pinmux_regs.h"
#include "hw/top/spi_device_regs.h"

EG2_TEST_CONFIG();

enum {
  // TPM_DATA_FIFO_0: locality 0's data FIFO.
  kTpmCommandAddress = 0xd40024,
  // A TPM write (bit 7 clear) of one command's 52 bytes, encoded as length - 1.
  kTpmCommandWrite = kScenarioWords * 4 - 1,
  kTpmCommandMask = 0xbf,
  // How long the firmware waits for the next command.
  kCommandTimeoutMs = 1,
};

static dif_spi_device_handle_t tpm;

// The CPU cycle counter, for the timeout.
static uint32_t cycles(void) {
  uint32_t value;
  __asm__ volatile("csrr %0, mcycle" : "=r"(value));
  return value;
}

// The TPM chip select on pad IOA2, pulled up so that it idles high while the
// bench does not drive it, and spi_device's TPM interface in FIFO mode with
// every register access passed to software.
static void tpm_start(void) {
  eg2_dev_write32(
      kDtInstanceIdPinmux,
      PINMUX_MIO_PAD_ATTR_0_REG_OFFSET + 4 * kTopEarlgreyMuxedPadsIoa2,
      (1u << PINMUX_MIO_PAD_ATTR_0_PULL_EN_0_BIT) |
          (1u << PINMUX_MIO_PAD_ATTR_0_PULL_SELECT_0_BIT));
  eg2_dev_write32(kDtInstanceIdPinmux,
                  PINMUX_MIO_PERIPH_INSEL_0_REG_OFFSET +
                      4 * kTopEarlgreyPinmuxPeripheralInSpiDeviceTpmCsb,
                  kTopEarlgreyPinmuxInselIoa2);
  dif_spi_device_tpm_config_t config = {
      .interface = kDifSpiDeviceTpmInterfaceFifo,
      .disable_return_by_hardware = true,
      .disable_address_prefix_check = false,
      .disable_locality_check = false,
  };
  (void)dif_spi_device_init_handle(
      mmio_region_from_addr(TOP_EARLGREY_SPI_DEVICE_BASE_ADDR), &tpm);
  (void)dif_spi_device_tpm_configure(&tpm, kDifToggleEnabled, config);
}

// Reads one command: a 52-byte TPM write to TPM_DATA_FIFO_0. Returns NULL, or
// why no command was read.
static const char *receive_command(uint32_t words[kScenarioWords]) {
  const uint32_t ready = (1u << SPI_DEVICE_TPM_STATUS_CMDADDR_NOTEMPTY_BIT) |
                         (1u << SPI_DEVICE_TPM_STATUS_WRFIFO_PENDING_BIT);
  const uint32_t limit = (uint32_t)kClockFreqCpuHz / 1000 * kCommandTimeoutMs;
  const uint32_t start = cycles();
  while ((eg2_dev_read32(kDtInstanceIdSpiDevice,
                         SPI_DEVICE_TPM_STATUS_REG_OFFSET) &
          ready) != ready) {
    if (cycles() - start >= limit) {
      return "timeout";
    }
  }
  uint8_t command = 0;
  uint32_t address = 0;
  const char *error = NULL;
  if (dif_spi_device_tpm_get_command(&tpm, &command, &address) != kDifOk) {
    error = "driver error";
  } else if ((command & kTpmCommandMask) != kTpmCommandWrite ||
             address != kTpmCommandAddress) {
    error = "not a 52-byte write to TPM_DATA_FIFO_0";
  } else if (dif_spi_device_tpm_read_data(&tpm, kScenarioWords * 4,
                                          (uint8_t *)words) != kDifOk) {
    error = "driver error";
  }
  if (dif_spi_device_tpm_free_write_fifo(&tpm) != kDifOk && error == NULL) {
    error = "driver error";
  }
  eg2_dev_write32(kDtInstanceIdSpiDevice, SPI_DEVICE_INTR_STATE_REG_OFFSET,
                  1u << SPI_DEVICE_INTR_STATE_TPM_HEADER_NOT_EMPTY_BIT);
  return error;
}

// Prints a line: the tag, then each field as a space and eight hex digits.
static void put_line(const char *tag, const uint32_t *fields, size_t count) {
  eg2_puts(tag);
  for (size_t i = 0; i < count; ++i) {
    eg2_puts(" ");
    eg2_puthex(fields[i]);
  }
  eg2_puts("\r\n");
}

void scenario_send_event(const scenario_command_t *command, uint32_t event,
                         uint32_t first, uint32_t second) {
  const uint32_t fields[] = {command->sequence, command->id, event, first,
                             second};
  put_line("SC_EVENT", fields, sizeof(fields) / sizeof(fields[0]));
}

bool scenario_bench_sync(const scenario_command_t *command, uint32_t event,
                         uint32_t first, uint32_t second) {
  scenario_send_event(command, event, first, second);
  return scenario_read_ack(command, event, first, second);
}

bool scenario_reply_available(void) {
  return (eg2_dev_read32(kDtInstanceIdSpiDevice,
                         SPI_DEVICE_TPM_STATUS_REG_OFFSET) &
          (1u << SPI_DEVICE_TPM_STATUS_CMDADDR_NOTEMPTY_BIT)) != 0;
}

bool scenario_read_ack(const scenario_command_t *command, uint32_t event,
                       uint32_t first, uint32_t second) {
  uint32_t words[kScenarioWords];
  return receive_command(words) == NULL &&
         scenario_ack_valid(words, command->sequence, event, first, second);
}

// SC_DONE sequence id status checks digest failed_check injected_check.
static void reply(uint32_t sequence, uint32_t id, scenario_result_t result) {
  const uint32_t fields[] = {
      sequence,
      id,
      result.status,
      result.checks,
      result.digest,
      result.failed_check,
      result.injected_check,
  };
  // Report only checked observations. Always send the original result,
  // including the first failed check when the handler reports an error.
  if (result.has_observation && result.status == kScenarioOk) {
    const uint32_t observed[] = {sequence, id, result.observation};
    put_line("SC_OBS", observed, sizeof(observed) / sizeof(observed[0]));
  }
  put_line("SC_DONE", fields, sizeof(fields) / sizeof(fields[0]));
}

// Reads commands in sequence, runs each and replies, until STOP. Passes when
// STOP is valid and no scenario failed.
bool eg2_test_main(void) {
  tpm_start();
  // SC_READY: the protocol version, then 1 in CHERIoT mode, 0 in RISC-V mode.
#ifdef __CHERIOT__
  const uint32_t ready[] = {kScenarioVersion, 1};
#else
  const uint32_t ready[] = {kScenarioVersion, 0};
#endif
  put_line("SC_READY", ready, sizeof(ready) / sizeof(ready[0]));

  bool any_failed = false;
  for (uint32_t sequence = 1; sequence <= kScenarioMaxCommands + 1;
       ++sequence) {
    uint32_t words[kScenarioWords];
    scenario_command_t command;
    scenario_result_t result = {.status = kScenarioBadFrame};
    const char *error = receive_command(words);
    if (error != NULL) {
      eg2_puts("SC_FAIL command ");
      eg2_puts(error);
      eg2_puts("\r\n");
      return false;
    }
    if (!scenario_decode(words, sequence, &command)) {
      reply(sequence, 0, result);
      eg2_puts("SC_FAIL command framing\r\n");
      return false;
    }
    if (!scenario_arguments_valid(&command)) {
      result.status = kScenarioBadArgument;
    } else if (command.id == kScenarioStop) {
      result.status =
          scenario_stop_valid(sequence) ? kScenarioOk : kScenarioBadArgument;
      reply(sequence, command.id, result);
      return result.status == kScenarioOk && !any_failed;
    } else if (sequence <= kScenarioMaxCommands) {
      result = scenario_run(&command);
      scenario_finish(&result);
    }
    // A command past the limit that is not STOP keeps kScenarioBadFrame.
    reply(sequence, command.id, result);
    bool passed = command.id == kScenarioDataControl
                      ? scenario_control_detected(&result)
                      : result.status == kScenarioOk;
    if (!passed) {
      // The session goes on, so one run reports every failing scenario.
      eg2_puts("SC_FAIL scenario\r\n");
      any_failed = true;
    }
  }
  eg2_puts("SC_FAIL missing stop\r\n");
  return false;
}
