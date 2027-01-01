// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/lib/testing/eg2/eg2_dev.h"
#include "sw/device/tests/eg2_scenarios/scenario_internal.h"

#include "hw/top/hmac_regs.h"

// SHA-256 of "abcd" repeated 1, 14 or 16 times. The last two messages
// reach the padding boundary and the end of a block respectively.
// Reproduce with hashlib.sha256(b"abcd" * n).hexdigest().
static const uint32_t kWords[] = {1, 14, 16};
static const uint32_t kDigest[][8] = {
    {0x88d4266fu, 0xd4e6338du, 0x13b845fcu, 0xf289579du, 0x209c8978u,
     0x23b9217du, 0xa3e16193u, 0x6f031589u},
    {0x17599532u, 0xaceecf5fu, 0x325c2476u, 0x806fa2f9u, 0x25e1d5dcu,
     0x2f18e41au, 0x3ad7b18au, 0x5a387883u},
    {0x625b4149u, 0x0b883891u, 0x943c5fa5u, 0x4ad45d7cu, 0x900b9b6eu,
     0x91e15933u, 0x4e320b1fu, 0x5215a209u},
};

static uint32_t wait_for_result(void) {
  const uint32_t mask = (1u << HMAC_INTR_STATE_HMAC_DONE_BIT) |
                        (1u << HMAC_INTR_STATE_HMAC_ERR_BIT);
  for (uint32_t i = 0; i < 20000; ++i) {
    uint32_t state =
        eg2_dev_read32(kDtInstanceIdHmac, HMAC_INTR_STATE_REG_OFFSET);
    if (state & mask)
      return state & mask;
  }
  return 0;
}

scenario_result_t scenario_hmac(const scenario_command_t *c) {
  const dt_instance_id_t dev = kDtInstanceIdHmac;
  const uint32_t vector = c->arg[0];
  const uint32_t done = 1u << HMAC_INTR_STATE_HMAC_DONE_BIT;
  const uint32_t clear = done | (1u << HMAC_INTR_STATE_HMAC_ERR_BIT);
  const uint32_t saved = eg2_dev_read32(dev, HMAC_CFG_REG_OFFSET);
  scenario_result_t r = {.digest = kScenarioHashStart};

  eg2_dev_write32(dev, HMAC_INTR_STATE_REG_OFFSET, clear);
  scenario_equal(&r, eg2_dev_read32(dev, HMAC_INTR_STATE_REG_OFFSET) & clear,
                 0);
  if (r.status != kScenarioOk)
    goto restore;

  eg2_dev_write32(
      dev, HMAC_CFG_REG_OFFSET,
      (1u << HMAC_CFG_SHA_EN_BIT) |
          (HMAC_CFG_DIGEST_SIZE_VALUE_SHA2_256 << HMAC_CFG_DIGEST_SIZE_OFFSET));
  eg2_dev_write32(dev, HMAC_CMD_REG_OFFSET, 1u << HMAC_CMD_HASH_START_BIT);
  for (unsigned i = 0; i < kWords[vector]; ++i) {
    eg2_dev_write32(dev, HMAC_MSG_FIFO_REG_OFFSET, 0x64636261);
  }
  eg2_dev_write32(dev, HMAC_CMD_REG_OFFSET, 1u << HMAC_CMD_HASH_PROCESS_BIT);
  uint32_t result = wait_for_result();
  if (!scenario_check(&r, result != 0, true, kScenarioTimeout))
    goto restore;
  scenario_equal(&r, result, done);
  scenario_equal(&r, eg2_dev_read32(dev, HMAC_MSG_LENGTH_LOWER_REG_OFFSET),
                 32 * kWords[vector]);
  scenario_equal(&r, eg2_dev_read32(dev, HMAC_MSG_LENGTH_UPPER_REG_OFFSET), 0);
  for (unsigned i = 0; i < 8; ++i) {
    scenario_equal(&r, eg2_dev_read32(dev, HMAC_DIGEST_0_REG_OFFSET + 4 * i),
                   kDigest[vector][i]);
  }
restore:
  eg2_dev_write32(dev, HMAC_INTR_STATE_REG_OFFSET, clear);
  eg2_dev_write32(dev, HMAC_CFG_REG_OFFSET, saved);
  scenario_check(&r, eg2_dev_read32(dev, HMAC_INTR_STATE_REG_OFFSET) & clear, 0,
                 kScenarioCleanupFailure);
  scenario_check(&r, eg2_dev_read32(dev, HMAC_CFG_REG_OFFSET), saved,
                 kScenarioCleanupFailure);
  return r;
}
