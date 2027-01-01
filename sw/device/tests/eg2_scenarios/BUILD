# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

load("//rules/opentitan:defs.bzl", "CHERIOT_PLATFORM", "opentitan_test")

package(default_visibility = ["//visibility:public"])

cc_library(
    name = "scenario_protocol",
    srcs = ["scenario_protocol.c"],
    hdrs = [
        "scenario.h",
        "scenario_ids.h",
        "scenario_protocol.h",
    ],
)

cc_test(
    name = "scenario_protocol_unittest",
    srcs = ["scenario_protocol_unittest.cc"],
    deps = [
        ":scenario_protocol",
        "@googletest//:gtest_main",
    ],
)

# The session and the scenario switch; a test image adds its scenarios.
cc_library(
    name = "dispatcher",
    srcs = [
        "eg2_scenarios.c",
        "scenario_dispatch.c",
    ],
    hdrs = ["scenario_internal.h"],
    deps = [
        ":scenario_protocol",
        "//hw/top:pinmux_c_regs",
        "//hw/top:spi_device_c_regs",
        "//hw/top:top_lib",
        "//sw/device/lib/arch:device",
        "//sw/device/lib/dif:spi_device",
        "//sw/device/lib/testing/eg2:test",
    ],
    alwayslink = True,
)

# The scenario image, for RISC-V mode and for CHERIoT mode.
[
    opentitan_test(
        name = "eg2_scenarios" + suffix,
        srcs = [
            "scenario_adc.c",
            "scenario_boot.c",
            "scenario_capability.c",
            "scenario_clock.c",
            "scenario_crypto.c",
            "scenario_data_control.c",
            "scenario_debug.c",
            "scenario_gpio.c",
            "scenario_i2c.c",
            "scenario_interrupt.c",
            "scenario_load_word.S",
            "scenario_memory.c",
            "scenario_memory_system.c",
            "scenario_otp.c",
            "scenario_revoke.c",
            "scenario_rram.c",
            "scenario_sysrst.c",
            "scenario_uart.c",
        ] + extra_srcs,
        exec_env = {
            "//hw/top_earlgrey:sim_dv": None,
        },
        platform = platform,
        deps = [
            ":dispatcher",
            "//hw/top:adc_ctrl_c_regs",
            "//hw/top:alert_handler_c_regs",
            "//hw/top:cheriot_mem_sys_c_regs",
            "//hw/top:clkmgr_c_regs",
            "//hw/top:gpio_c_regs",
            "//hw/top:hmac_c_regs",
            "//hw/top:i2c_c_regs",
            "//hw/top:kmac_c_regs",
            "//hw/top:lc_ctrl_c_regs",
            "//hw/top:otp_ctrl_c_regs",
            "//hw/top:pinmux_c_regs",
            "//hw/top:rram_ctrl_c_regs",
            "//hw/top:rstmgr_c_regs",
            "//hw/top:rv_core_ibex_c_regs",
            "//hw/top:rv_plic_c_regs",
            "//hw/top:rv_timer_c_regs",
            "//hw/top:sram_ctrl_c_regs",
            "//hw/top:sysrst_ctrl_c_regs",
            "//hw/top:top_lib",
            "//hw/top:uart_c_regs",
            "//sw/device/lib/arch:device",
            "//sw/device/lib/base:multibits",
            "//sw/device/lib/dif:adc_ctrl",
            "//sw/device/lib/dif:i2c",
            "//sw/device/lib/testing/eg2:dev",
            "//sw/device/lib/testing/eg2:status",
            "//sw/device/silicon_creator/lib/drivers:retention_sram",
        ],
    )
    for suffix, platform, extra_srcs in [
        ("", None, []),
        ("_cheriot", CHERIOT_PLATFORM, []),
        (
            "_handover_cheriot",
            CHERIOT_PLATFORM,
            ["handover_timer.S"],
        ),
    ]
]
