// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_SILICON_CREATOR_ROM_EXT_ROM_EXT_CLK_H_
#define OPENTITAN_SW_DEVICE_SILICON_CREATOR_ROM_EXT_ROM_EXT_CLK_H_

#ifdef __cplusplus
extern "C" {
#endif

/**
 * Mode of the main clock.
 *
 * Encoding generated with
 * $ ./util/design/sparse-fsm-encode.py -d 6 -m 2 -n 32 \
 *     -s 2718281828 --language=c --avoid-zero
 */
typedef enum rom_ext_main_clk_mode {
  /**
   * The main clock runs at the full frequency of its source.
   */
  kRomExtMainClkModeFast = 0x800ed5e2,
  /**
   * The main clock runs at half the frequency of its source.
   */
  kRomExtMainClkModeSlow = 0x084dcd38,
} rom_ext_main_clk_mode_t;

enum {
/**
 * The mode that ROM_EXT selects.
 *
 * It is fixed when ROM_EXT is built. The Bazel flag
 * `//sw/device/silicon_creator/rom_ext:main_clk_mode` selects it.
 */
#ifdef ROM_EXT_MAIN_CLK_SLOW
  kRomExtMainClkMode = kRomExtMainClkModeSlow,
#else
  kRomExtMainClkMode = kRomExtMainClkModeFast,
#endif
};

/**
 * Configures and locks the main clock.
 *
 * This sets the divider of the main clock and the divider of the RRAM macro,
 * and locks both until the next reset. It also sets the thresholds of the main
 * clock measurement for the selected mode. It does not enable or lock the
 * measurement. Owner firmware can do both.
 *
 * The main clock must run at its full frequency when this function is called,
 * and no RRAM program or erase operation may be in progress.
 *
 * @param mode Mode of the main clock.
 */
void rom_ext_clk_init(rom_ext_main_clk_mode_t mode);

#ifdef __cplusplus
}  // extern "C"
#endif

#endif  // OPENTITAN_SW_DEVICE_SILICON_CREATOR_ROM_EXT_ROM_EXT_CLK_H_
