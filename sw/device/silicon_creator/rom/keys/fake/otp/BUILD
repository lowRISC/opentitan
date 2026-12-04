# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

load("//rules:const.bzl", "CONST")
load(
    "//rules:otp.bzl",
    "otp_hex",
    "otp_json_rot_keys",
    "otp_partition",
)

package(default_visibility = ["//visibility:public"])

# Must match `ownership_key_alg_t` in
# `sw/device/silicon_creator/lib/ownership/datatypes.h`.
_KEY_ALG_ECDSA_P256 = 0x36353250

_KEY_ALG_HYBRID_SPX_PURE = 0x75502b48

_KEY_ALG_HYBRID_SPX_PREHASH = 0x32532b48

# Shared fake ECDSA P-256 public keys (OTP little-endian hex representation).
_FAKE_ECDSA_TEST_KEY_0 = "0xdeb1e092bb56aeb4a5d7eb1df773fc51012abb223c413ac2444da9ded8e17e502e66e6cb6937e2375bcb453d845024cfe9e0f4807bfccca80bba6de3ee07109a"

_FAKE_ECDSA_DEV_KEY_0 = "0xce8c4b5b70df4ad0c9dbc64bf7a103fdb1dfa2cc40529329ba9eb9172fbccaafd0b7ee1365a85787b9e7bf8aa742ec258ce157388a01ceb04f7ed1a3c11c931c"

_FAKE_ECDSA_PROD_KEY_0 = "0x7e571d04866f12e00a5b3c2e734ebd05611a0325ef6d90140e3cd2091ddda9bd8277988ce6557b33923499d90eeeff0028a525c10fa3a5a438daf96b9bf2dafd"

_FAKE_ECDSA_PROD_KEY_1 = "0xb70fd07db1c79bbb87f974e6d3ea06e1f120582d2e8abaf1ddd1167aac4d7547fbf0b76ae2838f6cec711f34204d24202fccd456ad9f2278d80fe551423e545e"

# Shared fake SPHINCS+ public keys (OTP little-endian hex representation).
_FAKE_SPX_TEST_KEY_0 = "0xa7fd92541005bf04f172710eaafa228220ce5b2a73e009c74fdc04eefa2a1ba6"

_FAKE_SPX_DEV_KEY_0 = "0x594087c53775908295afa7000d11eec6fc430f8e7858e774e595f1d161f34ce4"

_FAKE_SPX_PROD_KEY_0 = "0x789b490a8c50f4dadee29c091dfe267bfedece98519c46bdb2ade5d32d3e6e02"

_FAKE_SPX_PROD_KEY_1 = "0x4d83c8d10356fbb033ae5f9a3ee242a21f5a1a8b8c9a5579496271faad63458a"

# Default ROT Creator Auth OTP overlay: 4 unified 52-byte ECDSA-only root key
# commitment slots (TEST, DEV, PROD_0, PROD_1).
otp_json_rot_keys(
    name = "json_rot_keys",
    partitions = [
        otp_partition(
            name = "ROT_CREATOR_AUTH_CODESIGN",
            items = {
                # Slot 0: //sw/device/silicon_creator/rom/keys/fake/ecdsa:ecdsa_keyset "test_key_0"
                "ROT_CREATOR_AUTH_CODESIGN_ROOT_KEY_TYPE0": otp_hex(CONST.SIGVERIFY.KEY_TYPE.TEST),
                "ROT_CREATOR_AUTH_CODESIGN_ROOT_KEY_ALG0": otp_hex(_KEY_ALG_ECDSA_P256),
                "ROT_CREATOR_AUTH_CODESIGN_ROOT_KEY_ECDSA0": _FAKE_ECDSA_TEST_KEY_0,

                # Slot 1: //sw/device/silicon_creator/rom/keys/fake/ecdsa:ecdsa_keyset "dev_key_0"
                "ROT_CREATOR_AUTH_CODESIGN_ROOT_KEY_TYPE1": otp_hex(CONST.SIGVERIFY.KEY_TYPE.DEV),
                "ROT_CREATOR_AUTH_CODESIGN_ROOT_KEY_ALG1": otp_hex(_KEY_ALG_ECDSA_P256),
                "ROT_CREATOR_AUTH_CODESIGN_ROOT_KEY_ECDSA1": _FAKE_ECDSA_DEV_KEY_0,

                # Slot 2: //sw/device/silicon_creator/rom/keys/fake/ecdsa:ecdsa_keyset "prod_key_0"
                "ROT_CREATOR_AUTH_CODESIGN_ROOT_KEY_TYPE2": otp_hex(CONST.SIGVERIFY.KEY_TYPE.PROD),
                "ROT_CREATOR_AUTH_CODESIGN_ROOT_KEY_ALG2": otp_hex(_KEY_ALG_ECDSA_P256),
                "ROT_CREATOR_AUTH_CODESIGN_ROOT_KEY_ECDSA2": _FAKE_ECDSA_PROD_KEY_0,

                # Slot 3: //sw/device/silicon_creator/rom/keys/fake/ecdsa:ecdsa_keyset "prod_key_1"
                "ROT_CREATOR_AUTH_CODESIGN_ROOT_KEY_TYPE3": otp_hex(CONST.SIGVERIFY.KEY_TYPE.PROD),
                "ROT_CREATOR_AUTH_CODESIGN_ROOT_KEY_ALG3": otp_hex(_KEY_ALG_ECDSA_P256),
                "ROT_CREATOR_AUTH_CODESIGN_ROOT_KEY_ECDSA3": _FAKE_ECDSA_PROD_KEY_1,
            },
        ),
        otp_partition(
            name = "ROT_CREATOR_AUTH_STATE",
            items = {
                "ROT_CREATOR_AUTH_STATE_ROOT_KEY0": otp_hex(CONST.SIGVERIFY.KEY_STATE.PROVISIONED),
                "ROT_CREATOR_AUTH_STATE_ROOT_KEY1": otp_hex(CONST.SIGVERIFY.KEY_STATE.PROVISIONED),
                "ROT_CREATOR_AUTH_STATE_ROOT_KEY2": otp_hex(CONST.SIGVERIFY.KEY_STATE.PROVISIONED),
                "ROT_CREATOR_AUTH_STATE_ROOT_KEY3": otp_hex(CONST.SIGVERIFY.KEY_STATE.PROVISIONED),
            },
        ),
    ],
)

# Hybrid ECDSA P-256 + SPHINCS+ Direct Boot ROT Creator Auth OTP overlay for
# tests that enable `CREATOR_SW_CFG_SIGVERIFY_SPX_EN`.
otp_json_rot_keys(
    name = "json_rot_keys_hybrid_spx",
    partitions = [
        otp_partition(
            name = "ROT_CREATOR_AUTH_CODESIGN",
            items = {
                # Slot 0: TEST ECDSA + SPX SHA2_128S
                "ROT_CREATOR_AUTH_CODESIGN_ROOT_KEY_TYPE0": otp_hex(CONST.SIGVERIFY.KEY_TYPE.TEST),
                "ROT_CREATOR_AUTH_CODESIGN_ROOT_KEY_ALG0": otp_hex(_KEY_ALG_HYBRID_SPX_PURE),
                "ROT_CREATOR_AUTH_CODESIGN_ROOT_KEY_ECDSA0": _FAKE_ECDSA_TEST_KEY_0,
                "ROT_CREATOR_AUTH_CODESIGN_ROOT_KEY_SPX0": _FAKE_SPX_TEST_KEY_0,
                "ROT_CREATOR_AUTH_CODESIGN_ROOT_KEY_SPX_CONFIG0": otp_hex(CONST.SPX_CONFIG_ID.SHA2_128S),

                # Slot 1: DEV ECDSA + SPX SHA2_128S
                "ROT_CREATOR_AUTH_CODESIGN_ROOT_KEY_TYPE1": otp_hex(CONST.SIGVERIFY.KEY_TYPE.DEV),
                "ROT_CREATOR_AUTH_CODESIGN_ROOT_KEY_ALG1": otp_hex(_KEY_ALG_HYBRID_SPX_PURE),
                "ROT_CREATOR_AUTH_CODESIGN_ROOT_KEY_ECDSA1": _FAKE_ECDSA_DEV_KEY_0,
                "ROT_CREATOR_AUTH_CODESIGN_ROOT_KEY_SPX1": _FAKE_SPX_DEV_KEY_0,
                "ROT_CREATOR_AUTH_CODESIGN_ROOT_KEY_SPX_CONFIG1": otp_hex(CONST.SPX_CONFIG_ID.SHA2_128S),

                # Slot 2: PROD_0 ECDSA + SPX SHA2_128S
                "ROT_CREATOR_AUTH_CODESIGN_ROOT_KEY_TYPE2": otp_hex(CONST.SIGVERIFY.KEY_TYPE.PROD),
                "ROT_CREATOR_AUTH_CODESIGN_ROOT_KEY_ALG2": otp_hex(_KEY_ALG_HYBRID_SPX_PURE),
                "ROT_CREATOR_AUTH_CODESIGN_ROOT_KEY_ECDSA2": _FAKE_ECDSA_PROD_KEY_0,
                "ROT_CREATOR_AUTH_CODESIGN_ROOT_KEY_SPX2": _FAKE_SPX_PROD_KEY_0,
                "ROT_CREATOR_AUTH_CODESIGN_ROOT_KEY_SPX_CONFIG2": otp_hex(CONST.SPX_CONFIG_ID.SHA2_128S),

                # Slot 3: PROD_1 ECDSA + SPX SHA2_128S_PREHASH
                "ROT_CREATOR_AUTH_CODESIGN_ROOT_KEY_TYPE3": otp_hex(CONST.SIGVERIFY.KEY_TYPE.PROD),
                "ROT_CREATOR_AUTH_CODESIGN_ROOT_KEY_ALG3": otp_hex(_KEY_ALG_HYBRID_SPX_PREHASH),
                "ROT_CREATOR_AUTH_CODESIGN_ROOT_KEY_ECDSA3": _FAKE_ECDSA_PROD_KEY_1,
                "ROT_CREATOR_AUTH_CODESIGN_ROOT_KEY_SPX3": _FAKE_SPX_PROD_KEY_1,
                "ROT_CREATOR_AUTH_CODESIGN_ROOT_KEY_SPX_CONFIG3": otp_hex(CONST.SPX_CONFIG_ID.SHA2_128S_PREHASH),
            },
        ),
        otp_partition(
            name = "ROT_CREATOR_AUTH_STATE",
            items = {
                "ROT_CREATOR_AUTH_STATE_ROOT_KEY0": otp_hex(CONST.SIGVERIFY.KEY_STATE.PROVISIONED),
                "ROT_CREATOR_AUTH_STATE_ROOT_KEY1": otp_hex(CONST.SIGVERIFY.KEY_STATE.PROVISIONED),
                "ROT_CREATOR_AUTH_STATE_ROOT_KEY2": otp_hex(CONST.SIGVERIFY.KEY_STATE.PROVISIONED),
                "ROT_CREATOR_AUTH_STATE_ROOT_KEY3": otp_hex(CONST.SIGVERIFY.KEY_STATE.PROVISIONED),
            },
        ),
    ],
)
