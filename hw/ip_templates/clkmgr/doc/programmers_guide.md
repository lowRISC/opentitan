# Programmer's Guide

This guide covers the clock controls software can use, and what software does around a deep sleep.

## Transactional Clock Hints

To enable a transactional clock, set the corresponding hint in [`CLK_HINTS`](registers.md#clk_hints) to `1`.
To disable a transactional clock, set the corresponding hint in [`CLK_HINTS`](registers.md#clk_hints) to `0`.
Note, a `0` does not indicate clock is actually disabled, software can thus check [`CLK_HINTS_STATUS`](registers.md#clk_hints_status) for the actual state of the clock.

## Peripheral Clock Controls
To control peripheral clocks, directly change the bits in [`CLK_ENABLES`](registers.md#clk_enables).

## Deep Sleep

The clock manager's primary partition is reset in every deep sleep, so all its CSRs return to their reset values.
Before a deep sleep, software should read [`RECOV_ERR_CODE`](registers.md#recov_err_code) and [`FATAL_ERR_CODE`](registers.md#fatal_err_code).
After every wake-up from a deep sleep, software should reinitialise the CSRs it uses:

- [`CLK_ENABLES`](registers.md#clk_enables).
- [`CLK_HINTS`](registers.md#clk_hints).
- [`JITTER_ENABLE`](registers.md#jitter_enable).
- The measurement controls, `*_MEAS_CTRL_EN` and `*_MEAS_CTRL_SHADOWED`.
- `EXTCLK_CTRL`, where the top has the external clock bypass.
- `MAIN_CLK_DIV`, where the top has the main clock divider.
  Software must follow the supported sequence in the theory of operation to set it.
- The register locks, `*_REGWEN`, that it sets.

## Device Interface Functions (DIFs)

- [Device Interface Functions](../../../../../sw/device/lib/dif/dif_clkmgr.h)
