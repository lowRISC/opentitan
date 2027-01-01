// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "hw/top/dt/i2c.h"
#include "hw/top/top_earlgrey.h"
#include "sw/device/lib/arch/device.h"
#include "sw/device/lib/dif/dif_i2c.h"
#include "sw/device/lib/testing/eg2/eg2_dev.h"
#include "sw/device/tests/eg2_scenarios/scenario_internal.h"

#include "hw/top/i2c_regs.h"
#include "hw/top/pinmux_regs.h"

static bool scenario_wait(dt_instance_id_t dev, uint32_t offset, uint32_t mask,
                          uint32_t expected) {
  for (uint32_t i = 0; i < 100000; ++i) {
    if ((eg2_dev_read32(dev, offset) & mask) == expected)
      return true;
  }
  return false;
}

// Data byte i of a transfer: the bytes of arg3, repeating.
static uint32_t byte_at(const scenario_command_t *c, unsigned i) {
  return (c->arg[3] >> (8 * (i % 4))) & 255;
}

// Reads the target's next ACQDATA entry, checked against `expected` (only its
// signal for a STOP); false if none came.
static bool acquired(scenario_result_t *r, dt_instance_id_t dev,
                     uint32_t expected, bool stop) {
  if (!scenario_wait(dev, I2C_STATUS_REG_OFFSET, 1u << I2C_STATUS_ACQEMPTY_BIT,
                     0)) {
    scenario_check(r, false, true, kScenarioTimeout);
    return false;
  }
  uint32_t data = eg2_dev_read32(dev, I2C_ACQDATA_REG_OFFSET);
  // STOP carries a symbol but no defined data byte (I2C register description).
  scenario_equal(r, stop ? data >> 8 : data, expected);
  return true;
}

// ACQDATA SIGNAL values (i2c.hjson).
enum { kAcqStart = 1, kAcqStop = 2 };

// arg0 picks the (host, target) pair. Each instance sits on its own SDA/SCL
// pads (I2C0 IOA7/IOA8, I2C1 IOB12/IOB11, I2C2 IOB10/IOB9; the top muxes each
// I2C to a few pads only), and the bench joins the pair's pads (chip_if
// enable_i2c_loopback).
static const uint8_t kPairs[6][2] = {{1, 2}, {2, 1}, {0, 2},
                                     {2, 0}, {0, 1}, {1, 0}};

scenario_result_t scenario_i2c(const scenario_command_t *c) {
  scenario_result_t r = {.digest = kScenarioHashStart};
  const dt_instance_id_t all_devs[3] = {kDtInstanceIdI2c0, kDtInstanceIdI2c1,
                                        kDtInstanceIdI2c2};
  const dt_i2c_t all_dts[3] = {kDtI2c0, kDtI2c1, kDtI2c2};
  // SDA and SCL pads of each instance.
  const unsigned inst_pads[3][2] = {
      {kTopEarlgreyPinmuxMioOutIoa7, kTopEarlgreyPinmuxMioOutIoa8},
      {kTopEarlgreyPinmuxMioOutIob12, kTopEarlgreyPinmuxMioOutIob11},
      {kTopEarlgreyPinmuxMioOutIob10, kTopEarlgreyPinmuxMioOutIob9}};
  const unsigned used[2] = {kPairs[c->arg[0]][0], kPairs[c->arg[0]][1]};
  const dt_instance_id_t devs[2] = {all_devs[used[0]], all_devs[used[1]]};
  // Entry 2 * i + j: SDA (j = 0) or SCL (j = 1) of devs[i], its pad and its
  // pinmux selectors.
  unsigned pads[4], ins[4], outs[4];
  for (unsigned i = 0; i < 2; ++i) {
    for (unsigned j = 0; j < 2; ++j) {
      pads[2 * i + j] = inst_pads[used[i]][j];
      ins[2 * i + j] = kTopEarlgreyPinmuxPeripheralInI2c0Sda + 2 * used[i] + j;
      outs[2 * i + j] = kTopEarlgreyPinmuxOutselI2c0Sda + 2 * used[i] + j;
    }
  }
  const uint32_t regs[] = {
      I2C_CTRL_REG_OFFSET,      I2C_INTR_ENABLE_REG_OFFSET,
      I2C_TIMING0_REG_OFFSET,   I2C_TIMING1_REG_OFFSET,
      I2C_TIMING2_REG_OFFSET,   I2C_TIMING3_REG_OFFSET,
      I2C_TIMING4_REG_OFFSET,   I2C_TARGET_ID_REG_OFFSET,
      I2C_FIFO_CTRL_REG_OFFSET, I2C_HOST_NACK_HANDLER_TIMEOUT_REG_OFFSET};
  enum { kRegs = sizeof(regs) / sizeof(regs[0]) };
  uint32_t saved[2][kRegs], pin_in[4], pin_out[4];
  const uint32_t empty =
      (1u << I2C_STATUS_FMTEMPTY_BIT) | (1u << I2C_STATUS_RXEMPTY_BIT) |
      (1u << I2C_STATUS_TXEMPTY_BIT) | (1u << I2C_STATUS_ACQEMPTY_BIT);
  const uint32_t resets =
      (1u << I2C_FIFO_CTRL_FMTRST_BIT) | (1u << I2C_FIFO_CTRL_RXRST_BIT) |
      (1u << I2C_FIFO_CTRL_TXRST_BIT) | (1u << I2C_FIFO_CTRL_ACQRST_BIT);
  for (unsigned i = 0; i < 2; ++i) {
    for (unsigned j = 0; j < kRegs; ++j)
      saved[i][j] = eg2_dev_read32(devs[i], regs[j]);
    scenario_equal(&r, saved[i][0], 0);
    scenario_equal(&r, eg2_dev_read32(devs[i], I2C_STATUS_REG_OFFSET) & empty,
                   empty);
  }
  if (r.status != kScenarioOk)
    return r;
  for (unsigned i = 0; i < 4; ++i) {
    unsigned in = PINMUX_MIO_PERIPH_INSEL_0_REG_OFFSET + 4 * ins[i];
    unsigned out = PINMUX_MIO_OUTSEL_0_REG_OFFSET + 4 * pads[i];
    pin_in[i] = eg2_dev_read32(kDtInstanceIdPinmux, in);
    pin_out[i] = eg2_dev_read32(kDtInstanceIdPinmux, out);
    eg2_dev_write32(kDtInstanceIdPinmux, in, pads[i] + 2);
    eg2_dev_write32(kDtInstanceIdPinmux, out, outs[i]);
  }
  if (!scenario_bench_sync(c, 6, c->arg[0], 1)) {
    scenario_check(&r, false, true, kScenarioTimeout);
    goto cleanup;
  }
  // arg4: Standard-mode, Fast-mode or Fast-mode Plus.
  static const dif_i2c_speed_t speeds[3] = {
      kDifI2cSpeedStandard, kDifI2cSpeedFast, kDifI2cSpeedFastPlus};
  static const uint32_t periods[3] = {10000, 2500, 1000};
  dif_i2c_timing_config_t timing = {
      .lowest_target_device_speed = speeds[c->arg[4]],
      .clock_period_nanos =
          (uint32_t)((1000000000u + kClockFreqPeripheralHz - 1) /
                     kClockFreqPeripheralHz),
      .sda_rise_nanos = 10,
      .sda_fall_nanos = 10,
      .scl_period_nanos = periods[c->arg[4]],
  };
  dif_i2c_config_t config;
  if (dif_i2c_compute_timing(timing, &config) != kDifOk) {
    scenario_check(&r, false, true, kScenarioBadArgument);
    goto disconnect;
  }
  for (unsigned i = 0; i < 2; ++i) {
    dif_i2c_t handle;
    if (dif_i2c_init_from_dt(all_dts[used[i]], &handle) != kDifOk ||
        dif_i2c_configure(&handle, config) != kDifOk) {
      scenario_check(&r, false, true, kScenarioBadArgument);
      goto disconnect;
    }
    eg2_dev_write32(devs[i], I2C_INTR_ENABLE_REG_OFFSET, 0);
    eg2_dev_write32(devs[i], I2C_INTR_STATE_REG_OFFSET, UINT32_MAX);
    eg2_dev_write32(devs[i], I2C_FIFO_CTRL_REG_OFFSET, resets);
  }
  dt_instance_id_t host = devs[0], target = devs[1];
  eg2_dev_write32(target, I2C_TARGET_ID_REG_OFFSET,
                  c->arg[2] | (127u << I2C_TARGET_ID_MASK0_OFFSET));
  eg2_dev_write32(target, I2C_CTRL_REG_OFFSET, 1u << I2C_CTRL_ENABLETARGET_BIT);
  eg2_dev_write32(host, I2C_HOST_NACK_HANDLER_TIMEOUT_REG_OFFSET,
                  (1u << I2C_HOST_NACK_HANDLER_TIMEOUT_EN_BIT) | 2000u);
  eg2_dev_write32(host, I2C_CTRL_REG_OFFSET, 1u << I2C_CTRL_ENABLEHOST_BIT);
  // Check the target FIFO, including the START address and STOP symbol.
  eg2_dev_write32(host, I2C_FDATA_REG_OFFSET,
                  (c->arg[2] << 1) | (1u << I2C_FDATA_START_BIT));
  for (unsigned i = 0; i < c->arg[1]; ++i)
    eg2_dev_write32(
        host, I2C_FDATA_REG_OFFSET,
        byte_at(c, i) | (i + 1 == c->arg[1] ? 1u << I2C_FDATA_STOP_BIT : 0));
  if (!acquired(&r, target, (kAcqStart << 8) | (c->arg[2] << 1), false))
    goto disconnect;
  for (unsigned i = 0; i < c->arg[1]; ++i)
    if (!acquired(&r, target, byte_at(c, i), false))
      goto disconnect;
  if (!acquired(&r, target, kAcqStop, true))
    goto disconnect;
  scenario_check(
      &r,
      scenario_wait(
          host, I2C_STATUS_REG_OFFSET,
          (1u << I2C_STATUS_FMTEMPTY_BIT) | (1u << I2C_STATUS_HOSTIDLE_BIT),
          (1u << I2C_STATUS_FMTEMPTY_BIT) | (1u << I2C_STATUS_HOSTIDLE_BIT)),
      true, kScenarioTimeout);
  // The read response differs from the write so a stale echo cannot pass.
  for (unsigned i = 0; i < c->arg[1]; ++i)
    eg2_dev_write32(target, I2C_TXDATA_REG_OFFSET, byte_at(c, i) ^ 255);
  eg2_dev_write32(host, I2C_FDATA_REG_OFFSET,
                  (c->arg[2] << 1) | 1u | (1u << I2C_FDATA_START_BIT));
  eg2_dev_write32(
      host, I2C_FDATA_REG_OFFSET,
      c->arg[1] | (1u << I2C_FDATA_READB_BIT) | (1u << I2C_FDATA_STOP_BIT));
  for (unsigned i = 0; i < c->arg[1]; ++i) {
    if (!scenario_wait(host, I2C_STATUS_REG_OFFSET,
                       1u << I2C_STATUS_RXEMPTY_BIT, 0)) {
      scenario_check(&r, false, true, kScenarioTimeout);
      goto disconnect;
    }
    scenario_equal(&r, eg2_dev_read32(host, I2C_RDATA_REG_OFFSET),
                   byte_at(c, i) ^ 255);
  }
  if (!acquired(&r, target, (kAcqStart << 8) | (c->arg[2] << 1) | 1, false) ||
      !acquired(&r, target, kAcqStop, true))
    goto disconnect;
  scenario_check(
      &r,
      scenario_wait(
          host, I2C_STATUS_REG_OFFSET,
          (1u << I2C_STATUS_FMTEMPTY_BIT) | (1u << I2C_STATUS_HOSTIDLE_BIT),
          (1u << I2C_STATUS_FMTEMPTY_BIT) | (1u << I2C_STATUS_HOSTIDLE_BIT)),
      true, kScenarioTimeout);
  for (unsigned i = 0; i < 2; ++i) {
    scenario_equal(&r, eg2_dev_read32(devs[i], I2C_STATUS_REG_OFFSET) & empty,
                   empty);
    scenario_equal(&r,
                   eg2_dev_read32(devs[i], I2C_INTR_STATE_REG_OFFSET) &
                       (1u << I2C_INTR_STATE_CMD_COMPLETE_BIT),
                   1u << I2C_INTR_STATE_CMD_COMPLETE_BIT);
  }
disconnect:
  for (unsigned i = 0; i < 2; ++i)
    eg2_dev_write32(devs[i], I2C_CTRL_REG_OFFSET, 0);
  scenario_check(&r, scenario_bench_sync(c, 6, c->arg[0], 0), true,
                 kScenarioCleanupFailure);
cleanup:
  for (unsigned i = 0; i < 2; ++i) {
    eg2_dev_write32(devs[i], I2C_CTRL_REG_OFFSET, 0);
    eg2_dev_write32(devs[i], I2C_FIFO_CTRL_REG_OFFSET, resets);
    eg2_dev_write32(devs[i], I2C_INTR_STATE_REG_OFFSET, UINT32_MAX);
    eg2_dev_write32(devs[i], I2C_OVRD_REG_OFFSET, 0);
    eg2_dev_write32(devs[i], I2C_CONTROLLER_EVENTS_REG_OFFSET, UINT32_MAX);
    for (unsigned j = 1; j < kRegs; ++j)
      eg2_dev_write32(devs[i], regs[j], saved[i][j]);
    eg2_dev_write32(devs[i], regs[0], saved[i][0]);
    for (unsigned j = 0; j < kRegs; ++j)
      scenario_check(&r, eg2_dev_read32(devs[i], regs[j]), saved[i][j],
                     kScenarioCleanupFailure);
  }
  for (unsigned i = 0; i < 4; ++i) {
    unsigned in = PINMUX_MIO_PERIPH_INSEL_0_REG_OFFSET + 4 * ins[i];
    unsigned out = PINMUX_MIO_OUTSEL_0_REG_OFFSET + 4 * pads[i];
    eg2_dev_write32(kDtInstanceIdPinmux, in, pin_in[i]);
    eg2_dev_write32(kDtInstanceIdPinmux, out, pin_out[i]);
    scenario_check(&r, eg2_dev_read32(kDtInstanceIdPinmux, in), pin_in[i],
                   kScenarioCleanupFailure);
    scenario_check(&r, eg2_dev_read32(kDtInstanceIdPinmux, out), pin_out[i],
                   kScenarioCleanupFailure);
  }
  return r;
}
