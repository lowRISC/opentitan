# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

load("//hw/top:defs.bzl", "opentitan_require_top")
load("//rules/opentitan:defs.bzl", "OPENTITAN_CPU")

package(default_visibility = ["//visibility:public"])

cc_library(
    name = "dev",
    srcs = ["eg2_dev.c"],
    hdrs = ["eg2_dev.h"],
    target_compatible_with = [OPENTITAN_CPU] + opentitan_require_top("earlgrey"),
    deps = [
        "//hw/top:top_lib",
        "//hw/top/dt",
    ],
)

cc_library(
    name = "console",
    srcs = ["eg2_console.c"],
    hdrs = ["eg2_console.h"],
    target_compatible_with = [OPENTITAN_CPU] + opentitan_require_top("earlgrey"),
    deps = [
        ":dev",
        "//hw/top:rv_core_ibex_c_regs",
        "//hw/top:uart_c_regs",
        "//sw/device/lib/arch:device",
        "//sw/device/lib/base:macros",
    ],
)

cc_library(
    name = "status",
    srcs = [
        "eg2_result.c",
        "eg2_status.c",
    ],
    hdrs = [
        "eg2_result.h",
        "eg2_status.h",
    ],
    target_compatible_with = [OPENTITAN_CPU] + opentitan_require_top("earlgrey"),
    deps = [
        ":console",
        ":dev",
        "//hw/top:adc_ctrl_c_regs",
        "//hw/top:aes_c_regs",
        "//hw/top:alert_handler_c_regs",
        "//hw/top:aon_timer_c_regs",
        "//hw/top:cheriot_mem_sys_c_regs",
        "//hw/top:clkmgr_c_regs",
        "//hw/top:csrng_c_regs",
        "//hw/top:edn_c_regs",
        "//hw/top:entropy_src_c_regs",
        "//hw/top:gpio_c_regs",
        "//hw/top:hmac_c_regs",
        "//hw/top:i2c_c_regs",
        "//hw/top:i3c_c_regs",
        "//hw/top:keymgr_dpe_c_regs",
        "//hw/top:kmac_c_regs",
        "//hw/top:lc_ctrl_c_regs",
        "//hw/top:otbn_c_regs",
        "//hw/top:otp_ctrl_c_regs",
        "//hw/top:pinmux_c_regs",
        "//hw/top:pwrmgr_c_regs",
        "//hw/top:rom_ctrl_c_regs",
        "//hw/top:rram_ctrl_c_regs",
        "//hw/top:rstmgr_c_regs",
        "//hw/top:rv_core_ibex_c_regs",
        "//hw/top:rv_dm_c_regs",
        "//hw/top:rv_plic_c_regs",
        "//hw/top:rv_timer_c_regs",
        "//hw/top:sensor_ctrl_c_regs",
        "//hw/top:spi_device_c_regs",
        "//hw/top:spi_host_c_regs",
        "//hw/top:sram_ctrl_c_regs",
        "//hw/top:sysrst_ctrl_c_regs",
        "//hw/top:uart_c_regs",
        "//hw/top:usbdev_c_regs",
        "//hw/top/dt",
        "//sw/device/lib/arch:device",
        "//sw/device/lib/base:macros",
        "//sw/device/lib/base:multibits",
    ],
)
