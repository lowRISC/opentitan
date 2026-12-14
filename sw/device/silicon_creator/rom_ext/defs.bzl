# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

load("//hw/top_earlgrey:defs.bzl", "EARLGREY_MLDSA_SLOTS")

def secver_write_selection():
    """Return the secver_write value based on the configuration setting."""
    return select({
        "//sw/device/silicon_creator/rom_ext:secver_write_true": "true",
        "//conditions:default": "false",
    })

# The ROM_EXT version number to encode into the manifest.
# NOTE: the version numbers are integers, but have to be encoded as strings
# because of how the bazel rule accepts attributes.

_ROM_EXT_DATE = "20261124"

# Most significant digit for release candidate (reserved for future purposes)
_ROM_EXT_RC_MSD = "0"
ROM_EXT_VERSION = struct(
    MAJOR = "0",
    # We've introduced a numbering scheme within the minor version number to
    # differentiate between 88K PQ-DICE rom_ext versus 64K rom_exts using the
    # least significant digit
    MINOR = _ROM_EXT_DATE + _ROM_EXT_RC_MSD + "0",
    MINOR_88K = _ROM_EXT_DATE + _ROM_EXT_RC_MSD + "1",
    SECURITY = "0",
)

ROM_EXT_VARIATIONS = {
    "dice_x509": struct(
        deps = [
            "//sw/device/silicon_creator/lib/cert:dice_cdi",
        ],
        slot_spec = {},
        imm_exports = [],
    ),
    "dice_cwt": struct(
        deps = [
            "//sw/device/silicon_creator/lib/cert:dice_cwt",
        ],
        slot_spec = {},
        imm_exports = [],
    ),
    "dice_mldsa": struct(
        deps = [
            "//sw/device/silicon_creator/lib/cert:dice_mldsa_cdi",
        ],
        slot_spec = EARLGREY_MLDSA_SLOTS,
        imm_exports = [
            "dice_attest_next_cdi",
            "mldsa44_tiny_pub_from_seed",
            "mldsa44_tiny_sign",
            "mldsa87_tiny_pub_from_seed",
            "mldsa87_tiny_sign",
        ],
    ),
}

SLOTS = [
    "a",
    "b",
    "virtual",
]

# Rescue timeout delay in seconds for USBDFU.
USBDFU_RESCUE_TIMEOUT_SECS = 20

TEST_OWNER_CONFIGS = {
    "on_change_dice_mldsa": {
        "dice_variation": "dice_mldsa",
        "manifest": ":manifest",
        "rescue_module": ["//sw/device/silicon_creator/lib/rescue:rescue_xmodem"],
        "owner_defines": [
            # 0x58 is 'X'modem.
            "WITH_RESCUE_PROTOCOL=0x58",
        ],
    },
    "on_demand_dice_mldsa": {
        "dice_variation": "dice_mldsa",
        "manifest": ":manifest_on_demand",
        "rescue_module": ["//sw/device/silicon_creator/lib/rescue:rescue_xmodem"],
        "owner_defines": [],
    },
    "on_demand_dice_mldsa87": {
        "dice_variation": "dice_mldsa",
        "manifest": ":manifest_on_demand_mldsa87",
        "rescue_module": ["//sw/device/silicon_creator/lib/rescue:rescue_xmodem"],
        "owner_defines": [],
    },
    "dice_mldsa87": {
        "dice_variation": "dice_mldsa",
        "manifest": ":manifest_mldsa87",
        "rescue_module": ["//sw/device/silicon_creator/lib/rescue:rescue_xmodem"],
        "owner_defines": [],
    },
    "boot_svc_after_wakeup": {
        "owner_defines": ["TEST_OWNER_BOOT_SVC_AFTER_WAKEUP=kHardenedBoolTrue"],
        "rescue_module": ["//sw/device/silicon_creator/lib/rescue:rescue_xmodem"],
    },
    "hybrid_owner_keys": {
        # Enable hybrid ECDSA/SPX+ ownership.
        "owner_defines": ["TEST_OWNER_KEY_ALG_HYBRID_SPX_PURE=1"],
        "rescue_module": ["//sw/device/silicon_creator/lib/rescue:rescue_xmodem"],
    },
    "hybrid_owner_update_newversion": {
        # Enable hybrid ECDSA/SPX+ ownership.
        "owner_defines": [
            "TEST_OWNER_UPDATE_MODE=kOwnershipUpdateModeNewVersion",
            "TEST_OWNER_KEY_ALG_HYBRID_SPX_PREHASH=1",
        ],
        "rescue_module": ["//sw/device/silicon_creator/lib/rescue:rescue_xmodem"],
    },
    "spx_pure_owner_keys": {
        # Enable SPX+ ownership.
        "owner_defines": ["TEST_OWNER_KEY_ALG_SPX_PURE=1"],
        "rescue_module": ["//sw/device/silicon_creator/lib/rescue:rescue_xmodem"],
    },
    "corrupted_owner_key_alg": {
        # Overwrite the ownership_key_alg to 0x0.
        "owner_defines": ["TEST_OWNER_KEY_ALG_CORRUPTED=1"],
        "rescue_module": ["//sw/device/silicon_creator/lib/rescue:rescue_xmodem"],
    },
    "default_ownership_state_recovery": {
        "owner_defines": [
            "TEST_OWNER_UPDATE_MODE=kOwnershipUpdateModeNewVersion",
            "TEST_OWNERSHIP_STATE=kOwnershipStateRecovery",
        ],
        "rescue_module": ["//sw/device/silicon_creator/lib/rescue:rescue_xmodem"],
    },
    "default_ownership_state_unlock_any": {
        "owner_defines": [
            "TEST_OWNER_UPDATE_MODE=kOwnershipUpdateModeNewVersion",
            "TEST_OWNERSHIP_STATE=kOwnershipStateUnlockedAny",
        ],
        "rescue_module": ["//sw/device/silicon_creator/lib/rescue:rescue_xmodem"],
    },
    "invalid_key_alg": {
        "owner_defines": [
            "TEST_OWNER_UPDATE_MODE=kOwnershipUpdateModeNewVersion",
            "TEST_OWNER_KEY_ALG_CORRUPTED=1",
            "TEST_OWNERSHIP_STATE=kOwnershipStateUnlockedAny",
        ],
        "rescue_module": ["//sw/device/silicon_creator/lib/rescue:rescue_xmodem"],
    },
    "owner_update_newversion": {
        # Enable the NewVersion update mode of ownership.
        "owner_defines": ["TEST_OWNER_UPDATE_MODE=kOwnershipUpdateModeNewVersion"],
        "rescue_module": ["//sw/device/silicon_creator/lib/rescue:rescue_xmodem"],
    },
    "owner_update_anyversion": {
        # Enable the AnyVersion update mode of ownership.
        "owner_defines": ["TEST_OWNER_UPDATE_MODE=kOwnershipUpdateModeAnyVersion"],
        "rescue_module": ["//sw/device/silicon_creator/lib/rescue:rescue_xmodem"],
    },
    "owner_sram_exec_enabled": {
        "owner_defines": [
            "TEST_OWNER_SRAM_EXEC_MODE=kOwnerSramExecModeEnabled",
        ],
        "rescue_module": ["//sw/device/silicon_creator/lib/rescue:rescue_xmodem"],
    },
    "owner_sram_exec_disabled": {
        "owner_defines": [
            "TEST_OWNER_SRAM_EXEC_MODE=kOwnerSramExecModeDisabled",
        ],
        "rescue_module": ["//sw/device/silicon_creator/lib/rescue:rescue_xmodem"],
    },
    "usbdfu": {
        # Enable USB-DFU triggered by SW_STRAPS value 3.
        "owner_defines": [
            # 0x55 is 'U'sb.
            "WITH_RESCUE_PROTOCOL=0x55",
            # Trigger 2 is strap pins combination.
            "WITH_RESCUE_TRIGGER=2",
            # Strapping value of 3.
            "WITH_RESCUE_INDEX=3",
            # Timeout: 0x80=enter_on_fail, 0x7f=timeout mask in seconds.
            "WITH_RESCUE_TIMEOUT={}".format(0x80 + USBDFU_RESCUE_TIMEOUT_SECS),
        ],
        "rescue_module": ["//sw/device/silicon_creator/lib/rescue:rescue_usbdfu"],
    },
    "usbdfu_anyversion": {
        # Enable USB-DFU triggered by SW_STRAPS value 0x33.
        "owner_defines": [
            # Enable the AnyVersion ownership update mode.
            "TEST_OWNER_UPDATE_MODE=kOwnershipUpdateModeAnyVersion",
            # 0x55 is 'U'sb.
            "WITH_RESCUE_PROTOCOL=0x55",
            # Trigger 2 is strap pins combination.
            "WITH_RESCUE_TRIGGER=2",
            # Strapping value of 0x33.
            "WITH_RESCUE_INDEX=0x33",
            # Timeout: 0x80=enter_on_fail, 0x7f=timeout mask in seconds.
            "WITH_RESCUE_TIMEOUT={}".format(0x80 + USBDFU_RESCUE_TIMEOUT_SECS),
        ],
        "rescue_module": ["//sw/device/silicon_creator/lib/rescue:rescue_usbdfu"],
    },
    "spidfu": {
        "owner_defines": [
            # 0x53 is 'S'pi.
            "WITH_RESCUE_PROTOCOL=0x53",
            # Trigger 3 is GPIO pin.
            "WITH_RESCUE_TRIGGER=3",
            # When the trigger is GPIO, the index is the MuxedPad to us as the sense
            # input. Index 2 is kTopEarlgreyMuxedPadsIoa2.
            "WITH_RESCUE_INDEX=2",
            # GPIO param 3 means enable the internal pull resistor and trigger
            # rescue when the GPIO is high.
            "WITH_RESCUE_MISC_GPIO_PARAM=3",
            # Timeout: 0x80=enter_on_fail, 0x05 = 5 seconds.
            "WITH_RESCUE_TIMEOUT=0x85",
        ],
        "rescue_module": ["//sw/device/silicon_creator/lib/rescue:rescue_spidfu"],
    },
    "xmodem_timeout": {
        # Enable Xmodem rescue with enter-on-fail and a timeout.
        "owner_defines": [
            # 0x58 is 'X'modem.
            "WITH_RESCUE_PROTOCOL=0x58",
            # Timeout: 0x80=enter_on_fail, 0x05 = 5 seconds.
            "WITH_RESCUE_TIMEOUT=0x85",
        ],
        "rescue_module": ["//sw/device/silicon_creator/lib/rescue:rescue_xmodem"],
    },
    "xmodem_restricted_commands": {
        # Enable Xmodem rescue with enter-on-fail and a timeout.
        "owner_defines": [
            # 0x58 is 'X'modem.
            "WITH_RESCUE_PROTOCOL=0x58",
            # Restrict rescue to only one command
            "WITH_RESCUE_COMMAND_ALLOW=kRescueModeOpenTitanID",
        ],
        "rescue_module": ["//sw/device/silicon_creator/lib/rescue:rescue_xmodem"],
    },
    "xmodem_enter_on_watchdog": {
        # Enable Xmodem rescue with enter-on-fail and a timeout.
        "owner_defines": [
            # 0x58 is 'X'modem.
            "WITH_RESCUE_PROTOCOL=0x58",
            # Rescue can be triggered by watchdog even if rescue detect is set to None.
            "WITH_RESCUE_TRIGGER=0",
            # misc_gpio: 0x80=enter_on_watchdog.
            "WITH_RESCUE_MISC_GPIO_PARAM=0x80",
        ],
        "rescue_module": ["//sw/device/silicon_creator/lib/rescue:rescue_xmodem"],
    },
    "spidfu_restricted_commands": {
        # Enable USB-DFU triggered by SW_STRAPS value 3.
        "owner_defines": [
            # 0x53 is 'S'pi.
            "WITH_RESCUE_PROTOCOL=0x53",
            # Trigger 3 is GPIO pin.
            "WITH_RESCUE_TRIGGER=3",
            # When the trigger is GPIO, the index is the MuxedPad to us as the sense
            # input. Index 2 is kTopEarlgreyMuxedPadsIoa2.
            "WITH_RESCUE_INDEX=2",
            # GPIO param 3 means enable the internal pull resistor and trigger
            # rescue when the GPIO is high.
            "WITH_RESCUE_MISC_GPIO_PARAM=3",
            # Timeout: 0x80=enter_on_fail, 0x00 = No timeout.
            "WITH_RESCUE_TIMEOUT=0x80",
            # Restrict rescue to only one command
            "WITH_RESCUE_COMMAND_ALLOW=kRescueModeOpenTitanID",
        ],
        "rescue_module": ["//sw/device/silicon_creator/lib/rescue:rescue_spidfu"],
    },
    "xmodem_rescue_disability": {
        # Enable Xmodem rescue with enter-on-fail and a timeout.
        "owner_defines": [
            # 0x58 is 'X'modem.
            "WITH_RESCUE_PROTOCOL=0x58",
            # Disallow all the rescue commands.
            "WITH_RESCUE_COMMAND_ALLOW",
        ],
        "rescue_module": ["//sw/device/silicon_creator/lib/rescue:rescue_xmodem"],
    },
    "xmodem_erase_both": {
        # Enable Xmodem rescue with erase both slots enabled.
        "owner_defines": [
            # 0x58 is 'X'modem.
            "WITH_RESCUE_PROTOCOL=0x58",
            "WITH_RESCUE_MISC_GPIO_PARAM=(1<<RESCUE_ERASE_BOTH_SLOTS_BIT)",
        ],
        "rescue_module": ["//sw/device/silicon_creator/lib/rescue:rescue_xmodem"],
    },
    "spidfu_rescue_disability": {
        "owner_defines": [
            # 0x53 is 'S'pi.
            "WITH_RESCUE_PROTOCOL=0x53",
            # Trigger 3 is GPIO pin.
            "WITH_RESCUE_TRIGGER=3",
            # When the trigger is GPIO, the index is the MuxedPad to us as the sense
            # input. Index 2 is kTopEarlgreyMuxedPadsIoa2.
            "WITH_RESCUE_INDEX=2",
            # GPIO param 3 means enable the internal pull resistor and trigger
            # rescue when the GPIO is high.
            "WITH_RESCUE_MISC_GPIO_PARAM=3",
            # Timeout: 0x80=enter_on_fail, 0x05 = 5 seconds.
            "WITH_RESCUE_TIMEOUT=0x85",
            # Disallow all the rescue commands.
            "WITH_RESCUE_COMMAND_ALLOW",
        ],
        "rescue_module": ["//sw/device/silicon_creator/lib/rescue:rescue_spidfu"],
    },
    "rescue_config_module_mismatch": {
        "owner_defines": [
            # 0x53 is 'S'pi.
            "WITH_RESCUE_PROTOCOL=0x53",
            # Timeout: 0x80=enter_on_fail, 0x05 = 5 seconds.
            "WITH_RESCUE_TIMEOUT=0x85",
        ],
        # Set a rescue module that is not matched with the specified rescue protocol.
        "rescue_module": ["//sw/device/silicon_creator/lib/rescue:rescue_xmodem"],
    },
    "spidfu_rescue_boot_svc_req_disability": {
        "owner_defines": [
            # 0x53 is 'S'pi.
            "WITH_RESCUE_PROTOCOL=0x53",
            # Trigger 3 is GPIO pin.
            "WITH_RESCUE_TRIGGER=3",
            # When the trigger is GPIO, the index is the MuxedPad to us as the sense
            # input. Index 2 is kTopEarlgreyMuxedPadsIoa2.
            "WITH_RESCUE_INDEX=2",
            # GPIO param 3 means enable the internal pull resistor and trigger
            # rescue when the GPIO is high.
            "WITH_RESCUE_MISC_GPIO_PARAM=3",
            # Timeout: 0x80=enter_on_fail, 0x05 = 5 seconds.
            "WITH_RESCUE_TIMEOUT=0x85",
            "WITH_RESCUE_COMMAND_ALLOW=kRescueModeBootSvcReq",
        ],
        "rescue_module": ["//sw/device/silicon_creator/lib/rescue:rescue_spidfu"],
    },
    "spidfu_flash_limit_zero": {
        "owner_defines": [
            # 0x53 is 'S'pi.
            "WITH_RESCUE_PROTOCOL=0x53",
            # Trigger 3 is GPIO pin.
            "WITH_RESCUE_TRIGGER=3",
            # When the trigger is GPIO, the index is the MuxedPad to us as the sense
            # input. Index 2 is kTopEarlgreyMuxedPadsIoa2.
            "WITH_RESCUE_INDEX=2",
            # GPIO param 3 means enable the internal pull resistor and trigger
            # rescue when the GPIO is high.
            "WITH_RESCUE_MISC_GPIO_PARAM=3",
            # Timeout: 0x80=enter_on_fail, 0x05 = 5 seconds.
            "WITH_RESCUE_TIMEOUT=0x85",
            # Set rescue start and size to 0 to test writing past the end of the flash.
            "WITH_RESCUE_START=0",
            "WITH_RESCUE_SIZE=0",
            # Disable the owner block check in test_owner.c so that the rescue start addr can be 0.
            "TEST_OWNER_DISABLE_OWNER_BLOCK_CHECK=1",
        ],
        "rescue_module": ["//sw/device/silicon_creator/lib/rescue:rescue_spidfu"],
    },
    "isfb": {
        "owner_defines": [
            "WITH_ISFB=1",
        ],
        "isfb_module": ["//sw/device/silicon_creator/lib/ownership:isfb"],
        "rescue_module": ["//sw/device/silicon_creator/lib/rescue:rescue_xmodem"],
    },
    "isfb_error": {
        # Intended to use the default isfb_null for testing the case that the
        # rom_ext is accidentally linked to isfb_null.
        "owner_defines": [
            "WITH_ISFB=1",
        ],
        "rescue_module": ["//sw/device/silicon_creator/lib/rescue:rescue_xmodem"],
    },
    "custom_fallback_owner": {
        "owner_defines": [
            # Enable fallback default owner override.
            "WITH_FALLBACK_OWNER=1",
            # 0x53 is 'S'pi.
            "WITH_RESCUE_PROTOCOL=0x53",
            # Trigger 3 is GPIO pin.
            "WITH_RESCUE_TRIGGER=3",
            # When the trigger is GPIO, the index is the MuxedPad to us as the sense
            # input. Index 2 is kTopEarlgreyMuxedPadsIoa2.
            "WITH_RESCUE_INDEX=2",
            # GPIO param 3 means enable the internal pull resistor and trigger
            # rescue when the GPIO is high.
            "WITH_RESCUE_MISC_GPIO_PARAM=3",
            # Timeout: 0x80=enter_on_fail, 0x05 = 5 seconds.
            "WITH_RESCUE_TIMEOUT=0x85",
        ],
        "rescue_module": ["//sw/device/silicon_creator/lib/rescue:rescue_spidfu"],
    },
    "fault_to_fallback_owner": {
        "owner_defines": [
            # Fault to skip parsing owner blocks.
            # (e.g. simulating boot data corruption)
            "TEST_FAULT_NO_OWNER=1",
            # Enable fallback default owner override.
            "WITH_FALLBACK_OWNER=1",
            # 0x53 is 'S'pi.
            "WITH_RESCUE_PROTOCOL=0x53",
            # Trigger 3 is GPIO pin.
            "WITH_RESCUE_TRIGGER=3",
            # When the trigger is GPIO, the index is the MuxedPad to us as the sense
            # input. Index 2 is kTopEarlgreyMuxedPadsIoa2.
            "WITH_RESCUE_INDEX=2",
            # GPIO param 3 means enable the internal pull resistor and trigger
            # rescue when the GPIO is high.
            "WITH_RESCUE_MISC_GPIO_PARAM=3",
            # No timeout.
            "WITH_RESCUE_TIMEOUT=0",
        ],
        "rescue_module": ["//sw/device/silicon_creator/lib/rescue:rescue_spidfu"],
    },
    "owner_flash_ecc_off": {
        # A scramble-off, ECC-off region at pages 224..255 of each slot, and a
        # rescue range that targets that region.
        "owner_defines": [
            "WITH_FLASH_CONFIG=1",
            "WITH_FLASH_START=224",
            "WITH_FLASH_SIZE=32",
            "WITH_FLASH_SCRAMBLE=kMultiBitBool4False",
            "WITH_FLASH_ECC=kMultiBitBool4False",
            # 0x58 is 'X'modem.
            "WITH_RESCUE_PROTOCOL=0x58",
            "WITH_RESCUE_START=224",
            "WITH_RESCUE_SIZE=32",
        ],
        "rescue_module": ["//sw/device/silicon_creator/lib/rescue:rescue_xmodem"],
    },
    "owner_flash_scr_ecc": {
        # Scrambled, ECC-protected regions over the firmware area of each slot.
        "owner_defines": ["WITH_FLASH_CONFIG=1"],
        "rescue_module": ["//sw/device/silicon_creator/lib/rescue:rescue_xmodem"],
    },
}
