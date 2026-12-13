# Programmer's Guide

This guide covers what software does around a deep sleep.

## Deep Sleep

The reset manager's primary partition is reset in every deep sleep, so the CSRs that it keeps return to their reset values, and the crash dumps are cleared.
The secondary partition keeps the following registers in Aon, so a deep sleep does not reset them:

- [`RESET_REQ`](registers.md#reset_req).
- [`RESET_INFO`](registers.md#reset_info).
- [`ERR_CODE`](registers.md#err_code).
- [`ALERT_REGWEN`](registers.md#alert_regwen) and [`ALERT_INFO_CTRL`](registers.md#alert_info_ctrl).
- [`CPU_REGWEN`](registers.md#cpu_regwen) and [`CPU_INFO_CTRL`](registers.md#cpu_info_ctrl).

Before a deep sleep, software should read the crash dumps that it needs, through [`ALERT_INFO`](registers.md#alert_info) and [`CPU_INFO`](registers.md#cpu_info).

After every wake-up from a deep sleep:

- [`RESET_INFO`](registers.md#reset_info) has `LOW_POWER_EXIT` set.
  It also holds any reason recorded before the deep sleep that software has not cleared.
- Software should reinitialise [`SW_RST_CTRL_N`](registers.md#sw_rst_ctrl_n) and [`SW_RST_REGWEN`](registers.md#sw_rst_regwen), if it uses them.

## Device Interface Functions (DIFs)

- [Device Interface Functions](../../../../../sw/device/lib/dif/dif_rstmgr.h)
