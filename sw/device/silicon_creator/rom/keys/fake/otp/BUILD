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

otp_json_rot_keys(
    name = "json_rot_keys",
    partitions = [
        otp_partition(
            name = "ROT_CREATOR_AUTH_CODESIGN",
            items = {
                # All 8 unified slots store a 4-byte (lc, mode) key type and a
                # 48-byte big-endian "OT-ROOT-v1" SHA-384 commitment
                # (byte-reversed here for OtpMemImg.py).
                #
                # Slot 0: Test ML-DSA-only (mldsa test_key_0)
                "ROT_CREATOR_AUTH_CODESIGN_KEY_TYPE0": otp_hex(CONST.SIGVERIFY.KEY_TYPE.TEST_MLDSA_ONLY),
                "ROT_CREATOR_AUTH_CODESIGN_KEY0": "0xa6140464f5f59c6acd981a28cd4caf6f619e03795d77f2130e7a48a2851118ab10136c4be7e12038534151d8cd49c591",

                # Slot 1: Test Hybrid (mldsa test_key_1 + spx test_key_0)
                "ROT_CREATOR_AUTH_CODESIGN_KEY_TYPE1": otp_hex(CONST.SIGVERIFY.KEY_TYPE.TEST_HYBRID),
                "ROT_CREATOR_AUTH_CODESIGN_KEY1": "0x92912534dea0c2a63804a96b40f204ba819d165ac70d20ab9ec8b86f1e61a560f0aa703011ea26c68a935782f50ec2b2",

                # Slot 2: Dev ML-DSA-only (mldsa dev_key_0)
                "ROT_CREATOR_AUTH_CODESIGN_KEY_TYPE2": otp_hex(CONST.SIGVERIFY.KEY_TYPE.DEV_MLDSA_ONLY),
                "ROT_CREATOR_AUTH_CODESIGN_KEY2": "0xb12e4db98f8e6544dbb3cb281f5579fe829040d3b0e6942cbf7d681961eefe4e3cc262626f68a055e50449dd2fb7ce42",

                # Slot 3: Dev Hybrid (mldsa dev_key_1 + spx dev_key_0)
                "ROT_CREATOR_AUTH_CODESIGN_KEY_TYPE3": otp_hex(CONST.SIGVERIFY.KEY_TYPE.DEV_HYBRID),
                "ROT_CREATOR_AUTH_CODESIGN_KEY3": "0xb0c4edd16876f96b3fdb07ff27dfec841b9ab1d81280f320cb6f8efc86777266bb606baa8bcb778fb2a26b2429cf0e27",

                # Slot 4: Prod ML-DSA-only (mldsa prod_key_0)
                "ROT_CREATOR_AUTH_CODESIGN_KEY_TYPE4": otp_hex(CONST.SIGVERIFY.KEY_TYPE.PROD_MLDSA_ONLY),
                "ROT_CREATOR_AUTH_CODESIGN_KEY4": "0x7f7c13dabb34041e26419b7c117f4c733952b517bb4b6d0a153db359c52099f6e0c3441ebf9c1f22a3966e482989a38b",

                # Slot 5: Prod ML-DSA-only (mldsa prod_key_1)
                "ROT_CREATOR_AUTH_CODESIGN_KEY_TYPE5": otp_hex(CONST.SIGVERIFY.KEY_TYPE.PROD_MLDSA_ONLY),
                "ROT_CREATOR_AUTH_CODESIGN_KEY5": "0x848efcc92aeb84bf451df3e834cdb63de82d08f2f32c157947fc12739f51c96e41dab6cee6bd2107344a9f49b570ea16",

                # Slot 6: Prod Hybrid (mldsa prod_key_2 + spx prod_key_0)
                "ROT_CREATOR_AUTH_CODESIGN_KEY_TYPE6": otp_hex(CONST.SIGVERIFY.KEY_TYPE.PROD_HYBRID),
                "ROT_CREATOR_AUTH_CODESIGN_KEY6": "0xd1fd7884e65b164f050ea69b732b42de709e11561c13ed5fdba042f471759ca67552528c9062f1529872f6d4ab16bf38",

                # Slot 7: Prod Hybrid (mldsa prod_key_3 + spx prod_key_1)
                "ROT_CREATOR_AUTH_CODESIGN_KEY_TYPE7": otp_hex(CONST.SIGVERIFY.KEY_TYPE.PROD_HYBRID),
                "ROT_CREATOR_AUTH_CODESIGN_KEY7": "0x6c9f15e3034243c5c521daa59597af7ca4db25141c0180ef6a62c0c55640fe1ebf08079e38f0e7dc6f8e1e5b9c353130",
            },
        ),
        otp_partition(
            name = "ROT_CREATOR_AUTH_STATE",
            items = {
                "ROT_CREATOR_AUTH_STATE_KEY0": otp_hex(CONST.SIGVERIFY.KEY_STATE.PROVISIONED),
                "ROT_CREATOR_AUTH_STATE_KEY1": otp_hex(CONST.SIGVERIFY.KEY_STATE.PROVISIONED),
                "ROT_CREATOR_AUTH_STATE_KEY2": otp_hex(CONST.SIGVERIFY.KEY_STATE.PROVISIONED),
                "ROT_CREATOR_AUTH_STATE_KEY3": otp_hex(CONST.SIGVERIFY.KEY_STATE.PROVISIONED),
                "ROT_CREATOR_AUTH_STATE_KEY4": otp_hex(CONST.SIGVERIFY.KEY_STATE.PROVISIONED),
                "ROT_CREATOR_AUTH_STATE_KEY5": otp_hex(CONST.SIGVERIFY.KEY_STATE.PROVISIONED),
                "ROT_CREATOR_AUTH_STATE_KEY6": otp_hex(CONST.SIGVERIFY.KEY_STATE.PROVISIONED),
                "ROT_CREATOR_AUTH_STATE_KEY7": otp_hex(CONST.SIGVERIFY.KEY_STATE.PROVISIONED),
            },
        ),
    ],
)
