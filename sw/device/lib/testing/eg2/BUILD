# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

load("//hw/top:defs.bzl", "opentitan_require_top")
load("//rules/opentitan:defs.bzl", "OPENTITAN_CPU")

package(default_visibility = ["//visibility:public"])

# eg2_mmio.c gives mmio.h and abs_mmio.h their capabilities in CHERIoT mode.
cc_library(
    name = "dev",
    srcs = [
        "eg2_dev.c",
        "eg2_mmio.c",
    ],
    hdrs = ["eg2_dev.h"],
    target_compatible_with = [OPENTITAN_CPU] + opentitan_require_top("earlgrey"),
    deps = [
        "//hw/top:top_lib",
        "//hw/top/dt",
        "//sw/device/lib/base:mmio",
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

cc_library(
    name = "params",
    srcs = [
        "eg2_params.c",
        "eg2_params_none.c",
    ],
    hdrs = ["eg2_params.h"],
    target_compatible_with = [OPENTITAN_CPU] + opentitan_require_top("earlgrey"),
    deps = [
        ":status",
        "//sw/device/lib/base:macros",
    ],
)

# The framework's test_main: parameters, status, the test's eg2_test_main, the final sweep. OTTF
# starts it in RISC-V mode, the start-up code in cheriot/ in CHERIoT mode.
cc_library(
    name = "test",
    srcs = ["eg2_test.c"],
    hdrs = ["eg2_test.h"],
    target_compatible_with = [OPENTITAN_CPU] + opentitan_require_top("earlgrey"),
    deps = [
        ":params",
        ":status",
    ] + select({
        "//toolchain:isa_cheriot": [":cheriot_crt"],
        "//conditions:default": [
            "//sw/device/lib/arch:device",
            "//sw/device/lib/testing/test_framework:ottf_main",
            "//sw/device/lib/testing/test_framework:ottf_test_config",
        ],
    }),
    alwayslink = True,
)

# The runtime switch to CHERIoT mode, as Ibex documents it.
cc_library(
    name = "cheriot_switch",
    hdrs = ["cheriot/eg2_cheriot_switch.h"],
    deps = ["//sw/device/lib/base:csr"],
)

# The CHERIoT start-up code: from reset to the test with CHERIoT mode locked.
cc_library(
    name = "cheriot_crt",
    srcs = [
        "cheriot/eg2_cheriot_main.c",
        "cheriot/eg2_cheriot_start.S",
    ],
    target_compatible_with = ["//toolchain:isa_cheriot"],
    deps = [
        ":cheriot_switch",
        ":status",
        "//hw/top:rv_core_ibex_c_regs",
        "//hw/top:sram_ctrl_c_regs",
        "//hw/top:top_lib",
        "//hw/top:uart_c_regs",
        "//sw/device/lib/base:multibits",
        "//sw/device/silicon_creator/lib:manifest_def",
    ],
    alwayslink = True,
)
