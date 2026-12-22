# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

load("//rules:otbn.bzl", "otbn_consttime_test", "otbn_library", "otbn_sim_test", "otbn_sim_test_suite")

package(default_visibility = ["//visibility:public"])

otbn_sim_test(
    name = "div_large_test",
    srcs = [
        "div_large_test.s",
    ],
    exp = "div_large_test.exp",
    deps = [
        "//sw/otbn/crypto:div",
    ],
)

otbn_sim_test(
    name = "div_medium_test",
    srcs = [
        "div_medium_test.s",
    ],
    exp = "div_medium_test.exp",
    deps = [
        "//sw/otbn/crypto:div",
    ],
)

otbn_sim_test(
    name = "div_small_test",
    srcs = [
        "div_small_test.s",
    ],
    exp = "div_small_test.exp",
    deps = [
        "//sw/otbn/crypto:div",
    ],
)

otbn_consttime_test(
    name = "div_consttime",
    # All secrets are stored in DMEM; timing is permitted to depend on the
    # number of limbs.
    secrets = ["dmem"],
    subroutine = "div",
    deps = [
        ":div_small_test",
    ],
)

otbn_sim_test(
    name = "ed25519_ext_add_test",
    srcs = [
        "ed25519_ext_add_test.s",
    ],
    exp = "ed25519_ext_add_test.exp",
    deps = [
        "//sw/otbn/crypto:25519",
        "//sw/otbn/crypto:25519_scalar",
        "//sw/otbn/crypto:field25519",
    ],
)

otbn_sim_test(
    name = "ed25519_ext_scmul_test",
    srcs = [
        "ed25519_ext_scmul_test.s",
    ],
    testcase = "ed25519_ext_scmul_test.hjson",
    deps = [
        "//sw/otbn/crypto:25519",
        "//sw/otbn/crypto:25519_scalar",
        "//sw/otbn/crypto:field25519",
    ],
)

otbn_consttime_test(
    name = "ed25519_ext_add_consttime",
    subroutine = "ext_add",
    deps = [
        ":ed25519_ext_add_test",
    ],
)

otbn_consttime_test(
    name = "ed25519_check_isoncurve_consttime",
    subroutine = "ed25519_check_isoncurve",
    deps = [
        "//sw/otbn/crypto:run_curve25519",
    ],
)

otbn_sim_test_suite(
    name = "ed25519_check_isoncurve_test",
    binary = "//sw/otbn/crypto:run_curve25519",
    tests = [
        "ed25519_check_isoncurve_not_on_curve.hjson",
        "ed25519_check_isoncurve_valid.hjson",
        "ed25519_check_isoncurve_y_too_large.hjson",
    ],
)

otbn_sim_test(
    name = "ed25519_ext_is_on_curve_test",
    srcs = [
        "ed25519_ext_is_on_curve_test.s",
    ],
    testcase = "ed25519_ext_is_on_curve_test.hjson",
    deps = [
        "//sw/otbn/crypto:25519",
        "//sw/otbn/crypto:25519_scalar",
        "//sw/otbn/crypto:field25519",
    ],
)

otbn_sim_test(
    name = "ed25519_encode_decode_test",
    srcs = [
        "ed25519_encode_decode_test.s",
    ],
    deps = [
        "//sw/otbn/crypto:25519",
        "//sw/otbn/crypto:25519_scalar",
        "//sw/otbn/crypto:field25519",
    ],
)

otbn_sim_test(
    name = "ed25519_scalar_test",
    srcs = [
        "ed25519_scalar_test.s",
    ],
    exp = "ed25519_scalar_test.exp",
    deps = [
        "//sw/otbn/crypto:25519_scalar",
    ],
)

otbn_sim_test(
    name = "ed25519_sc_reduce_test",
    srcs = [
        "ed25519_sc_reduce_test.s",
    ],
    testcase = "ed25519_sc_reduce_test.hjson",
    deps = [
        "//sw/otbn/crypto:25519_scalar",
    ],
)

otbn_sim_test(
    name = "ed25519_sign_test",
    srcs = [
        "ed25519_sign_test.s",
    ],
    deps = [
        "//sw/otbn/crypto:25519",
        "//sw/otbn/crypto:25519_scalar",
        "//sw/otbn/crypto:field25519",
    ],
)

otbn_sim_test(
    name = "ed25519_verify_test",
    srcs = [
        "ed25519_verify_test.s",
    ],
    deps = [
        "//sw/otbn/crypto:25519",
        "//sw/otbn/crypto:25519_scalar",
        "//sw/otbn/crypto:field25519",
    ],
)

otbn_sim_test(
    name = "field25519_test",
    srcs = [
        "field25519_test.s",
    ],
    exp = "field25519_test.exp",
    deps = [
        "//sw/otbn/crypto:field25519",
    ],
)

otbn_consttime_test(
    name = "field25519_fe_inv_consttime",
    subroutine = "fe_inv",
    deps = [
        ":field25519_test",
    ],
)

otbn_consttime_test(
    name = "field25519_fe_mul_consttime",
    subroutine = "fe_mul",
    deps = [
        ":field25519_test",
    ],
)

otbn_consttime_test(
    name = "field25519_fe_square_consttime",
    subroutine = "fe_square",
    deps = [
        ":field25519_test",
    ],
)

otbn_sim_test(
    name = "gcd_small_test",
    srcs = [
        "gcd_small_test.s",
    ],
    exp = "gcd_small_test.exp",
    deps = [
        "//sw/otbn/crypto:gcd",
    ],
)

otbn_sim_test(
    name = "gcd_large_test",
    srcs = [
        "gcd_large_test.s",
    ],
    exp = "gcd_large_test.exp",
    deps = [
        "//sw/otbn/crypto:gcd",
    ],
)

otbn_consttime_test(
    name = "gcd_consttime",
    # All inputs are in DMEM; no registers are secret.
    secrets = ["dmem"],
    subroutine = "gcd",
    deps = [
        ":gcd_small_test",
    ],
)

otbn_sim_test(
    name = "lcm_test",
    srcs = [
        "lcm_test.s",
    ],
    exp = "lcm_test.exp",
    deps = [
        "//sw/otbn/crypto:div",
        "//sw/otbn/crypto:gcd",
        "//sw/otbn/crypto:lcm",
        "//sw/otbn/crypto:mul",
    ],
)

otbn_consttime_test(
    name = "lcm_consttime",
    # All inputs are in DMEM; no registers are secret.
    secrets = ["dmem"],
    subroutine = "lcm",
    deps = [
        ":lcm_test",
    ],
)

otbn_sim_test(
    name = "mul_test",
    srcs = [
        "mul_test.s",
    ],
    dexp = "mul_test.dexp",
    deps = [
        "//sw/otbn/crypto:mul",
    ],
)

otbn_consttime_test(
    name = "mul_consttime",
    # All inputs are in DMEM; no registers are secret.
    secrets = ["dmem"],
    subroutine = "bignum_mul",
    deps = [
        ":mul_test",
    ],
)

otbn_sim_test(
    name = "p256_base_mult_test",
    srcs = [
        "p256_base_mult_test.s",
    ],
    exp = "p256_base_mult_test.exp",
    deps = [
        "//sw/otbn/crypto:p256_base",
        "//sw/otbn/crypto:p256_isoncurve",
    ],
)

otbn_consttime_test(
    name = "p256_base_mult_consttime",
    ignore = [
        "trigger_fault_if_fg0_z",
        "trigger_fault_if_fg0_not_z",
    ],
    subroutine = "p256_base_mult",
    deps = [
        "//sw/otbn/crypto:run_p256",
    ],
)

otbn_consttime_test(
    name = "p256_isoncurve_consttime",
    subroutine = "p256_isoncurve",
    deps = [
        "//sw/otbn/crypto:run_p256",
    ],
)

otbn_consttime_test(
    name = "p256_check_isoncurve_consttime",
    subroutine = "p256_check_isoncurve",
    deps = [
        "//sw/otbn/crypto:run_p256",
    ],
)

otbn_consttime_test(
    name = "p256_key_from_seed_consttime",
    subroutine = "p256_key_from_seed",
    deps = [
        "//sw/otbn/crypto:run_p256",
    ],
)

otbn_sim_test(
    name = "p256_key_from_seed_test",
    srcs = [
        "p256_key_from_seed_test.s",
    ],
    exp = "p256_key_from_seed_test.exp",
    deps = [
        "//sw/otbn/crypto:p256_base",
        "//sw/otbn/crypto:p256_isoncurve",
    ],
)

otbn_sim_test(
    name = "p256_mul_modp_test",
    srcs = [
        "p256_mul_modp_test.s",
    ],
    exp = "p256_mul_modp_test.exp",
    deps = [
        "//sw/otbn/crypto:p256_base",
        "//sw/otbn/crypto:p256_isoncurve",
    ],
)

otbn_consttime_test(
    name = "p256_proj_add_consttime",
    subroutine = "proj_add",
    deps = [
        "//sw/otbn/crypto:run_p256",
    ],
)

otbn_sim_test(
    name = "p256_scalar_reblind_test",
    srcs = [
        "p256_scalar_reblind_test.s",
    ],
    exp = "p256_scalar_reblind_test.exp",
    deps = [
        "//sw/otbn/crypto:p256_base",
        "//sw/otbn/crypto:p256_isoncurve",
    ],
)

otbn_consttime_test(
    name = "p256_shared_key_consttime",
    ignore = [
        "trigger_fault_if_fg0_z",
        "trigger_fault_if_fg0_not_z",
    ],
    subroutine = "p256_shared_key",
    deps = [
        "//sw/otbn/crypto:run_p256",
    ],
)

# TODO: Add more fine-grained DMEM tracing to the constant-time checker. This
# test fails because p256_sign branches based on some non-secret values from
# DMEM. However, since there are also secret values in DMEM, it's not safe to
# mark DMEM non-secret, and the constant-time checker doesn't currently have
# the ability to track different DMEM regions separately.
#
# otbn_consttime_test(
#   name = "p256_sign_consttime",
#   deps = [
#       "//sw/otbn/crypto:run_p256"
#   ],
#   subroutine = "p256_sign",
# )

otbn_sim_test(
    name = "p256_ecdsa_sign_test",
    srcs = [
        "p256_ecdsa_sign_test.s",
    ],
    exp = "p256_ecdsa_sign_test.exp",
    deps = [
        "//sw/otbn/crypto:p256_base",
        "//sw/otbn/crypto:p256_isoncurve",
        "//sw/otbn/crypto:p256_sign",
    ],
)

otbn_sim_test(
    name = "p256_ecdsa_verify_test",
    srcs = [
        "p256_ecdsa_verify_test.s",
    ],
    exp = "p256_ecdsa_verify_test.exp",
    deps = [
        "//sw/otbn/crypto:p256_base",
        "//sw/otbn/crypto:p256_isoncurve",
        "//sw/otbn/crypto:p256_verify",
    ],
)

otbn_sim_test(
    name = "p256_isoncurve_test",
    srcs = [
        "p256_isoncurve_test.s",
    ],
    exp = "p256_isoncurve_test.exp",
    deps = [
        "//sw/otbn/crypto:p256_base",
        "//sw/otbn/crypto:p256_isoncurve",
    ],
)

otbn_sim_test(
    name = "p256_isoncurve_proj_test",
    srcs = [
        "p256_isoncurve_proj_test.s",
    ],
    exp = "p256_isoncurve_proj_test.exp",
    deps = [
        "//sw/otbn/crypto:p256_base",
        "//sw/otbn/crypto:p256_isoncurve",
        "//sw/otbn/crypto:p256_isoncurve_proj",
    ],
)

otbn_sim_test(
    name = "p256_proj_add_test",
    srcs = [
        "p256_proj_add_test.s",
    ],
    exp = "p256_proj_add_test.exp",
    deps = [
        "//sw/otbn/crypto:p256_base",
        "//sw/otbn/crypto:p256_isoncurve",
    ],
)

otbn_sim_test(
    name = "p256_proj_double_test",
    srcs = [
        "p256_proj_double_test.s",
    ],
    exp = "p256_proj_double_test.exp",
    deps = [
        "//sw/otbn/crypto:p256_base",
        "//sw/otbn/crypto:p256_isoncurve",
    ],
)

otbn_sim_test(
    name = "p256_scalar_mult_test",
    srcs = [
        "p256_scalar_mult_test.s",
    ],
    exp = "p256_scalar_mult_test.exp",
    deps = [
        "//sw/otbn/crypto:p256_base",
        "//sw/otbn/crypto:p256_isoncurve",
    ],
)

otbn_sim_test(
    name = "p256_ecdh_shared_key_test",
    srcs = [
        "p256_ecdh_shared_key_test.s",
    ],
    exp = "p256_ecdh_shared_key_test.exp",
    deps = [
        "//sw/otbn/crypto:p256_base",
        "//sw/otbn/crypto:p256_isoncurve",
        "//sw/otbn/crypto:p256_isoncurve_proj",
        "//sw/otbn/crypto:p256_shared_key",
    ],
)

otbn_sim_test(
    name = "p256_arithmetic_to_boolean_test",
    srcs = [
        "p256_arithmetic_to_boolean_test.s",
    ],
    testcase = "p256_arithmetic_to_boolean_test.hjson",
    deps = [
        "//sw/otbn/crypto:p256_base",
        "//sw/otbn/crypto:p256_isoncurve",
        "//sw/otbn/crypto:p256_isoncurve_proj",
        "//sw/otbn/crypto:p256_shared_key",
    ],
)

otbn_sim_test(
    name = "p256_arithmetic_to_boolean_mod_test",
    srcs = [
        "p256_arithmetic_to_boolean_mod_test.s",
    ],
    testcase = "p256_arithmetic_to_boolean_mod_test.hjson",
    deps = [
        "//sw/otbn/crypto:p256_base",
        "//sw/otbn/crypto:p256_isoncurve",
        "//sw/otbn/crypto:p256_isoncurve_proj",
        "//sw/otbn/crypto:p256_shared_key",
    ],
)

otbn_sim_test_suite(
    name = "p256_test",
    binary = "//sw/otbn/crypto:run_p256",
    tests = [
        "p256_check_isoncurve_x_reduces_to_valid.hjson",
        "p256_check_public_key_not_on_curve.hjson",
        "p256_check_public_key_valid.hjson",
        "p256_check_public_key_x_too_large.hjson",
        "p256_check_public_key_y_too_large.hjson",
        "p256_isoncurve_valid.hjson",
        "p256_keygen_valid.hjson",
    ],
)

otbn_sim_test(
    name = "p384_base_mult_test",
    srcs = [
        "p384_base_mult_test.s",
    ],
    testcase = "p384_base_mult_test.hjson",
    deps = [
        "//sw/otbn/crypto:p384_base",
        "//sw/otbn/crypto:p384_base_mult",
        "//sw/otbn/crypto:p384_internal_mult",
        "//sw/otbn/crypto:p384_isoncurve",
        "//sw/otbn/crypto:p384_mem",
        "//sw/otbn/crypto:p384_modinv",
    ],
)

otbn_sim_test(
    name = "p384_boolean_to_arithmetic_test",
    srcs = [
        "p384_boolean_to_arithmetic_test.s",
    ],
    testcase = "p384_boolean_to_arithmetic_test.hjson",
    deps = [
        "//sw/otbn/crypto:p384_b2a",
    ],
)

otbn_sim_test(
    name = "p384_arithmetic_to_boolean_test",
    srcs = [
        "p384_arithmetic_to_boolean_test.s",
    ],
    testcase = "p384_arithmetic_to_boolean_test.hjson",
    deps = [
        "//sw/otbn/crypto:p384_a2b",
        "//sw/otbn/crypto:p384_base",
        "//sw/otbn/crypto:p384_modinv",
    ],
)

otbn_sim_test(
    name = "p384_arithmetic_to_boolean_mod_test",
    srcs = [
        "p384_arithmetic_to_boolean_mod_test.s",
    ],
    testcase = "p384_arithmetic_to_boolean_mod_test.hjson",
    deps = [
        "//sw/otbn/crypto:p384_a2b",
        "//sw/otbn/crypto:p384_base",
        "//sw/otbn/crypto:p384_modinv",
    ],
)

otbn_sim_test(
    name = "p384_ecdh_shared_key_test",
    srcs = [
        "p384_ecdh_shared_key_test.s",
    ],
    testcase = "p384_ecdh_shared_key_test.hjson",
    deps = [
        "//sw/otbn/crypto:p384_a2b",
        "//sw/otbn/crypto:p384_base",
        "//sw/otbn/crypto:p384_internal_mult",
        "//sw/otbn/crypto:p384_isoncurve",
        "//sw/otbn/crypto:p384_isoncurve_proj",
        "//sw/otbn/crypto:p384_mem",
        "//sw/otbn/crypto:p384_modinv",
        "//sw/otbn/crypto:p384_scalar_mult",
    ],
)

otbn_sim_test(
    name = "p384_ecdsa_sign_test",
    srcs = [
        "p384_ecdsa_sign_test.s",
    ],
    testcase = "p384_ecdsa_sign_test.hjson",
    deps = [
        "//sw/otbn/crypto:p384_base",
        "//sw/otbn/crypto:p384_internal_mult",
        "//sw/otbn/crypto:p384_isoncurve",
        "//sw/otbn/crypto:p384_mem",
        "//sw/otbn/crypto:p384_modinv",
        "//sw/otbn/crypto:p384_sign",
    ],
)

otbn_sim_test(
    name = "p384_ecdsa_verify_test",
    srcs = [
        "p384_ecdsa_verify_test.s",
    ],
    testcase = "p384_ecdsa_verify_test.hjson",
    deps = [
        "//sw/otbn/crypto:p384_base",
        "//sw/otbn/crypto:p384_isoncurve",
        "//sw/otbn/crypto:p384_mem",
        "//sw/otbn/crypto:p384_modinv",
        "//sw/otbn/crypto:p384_verify",
    ],
)

otbn_sim_test(
    name = "p384_isoncurve_test",
    srcs = [
        "p384_isoncurve_test.s",
    ],
    testcase = "p384_isoncurve_test.hjson",
    deps = [
        "//sw/otbn/crypto:p384_base",
        "//sw/otbn/crypto:p384_isoncurve",
        "//sw/otbn/crypto:p384_mem",
        "//sw/otbn/crypto:p384_modinv",
    ],
)

otbn_sim_test(
    name = "p384_isoncurve_proj_test",
    srcs = [
        "p384_isoncurve_proj_test.s",
    ],
    testcase = "p384_isoncurve_proj_test.hjson",
    deps = [
        "//sw/otbn/crypto:p384_base",
        "//sw/otbn/crypto:p384_isoncurve",
        "//sw/otbn/crypto:p384_isoncurve_proj",
        "//sw/otbn/crypto:p384_mem",
        "//sw/otbn/crypto:p384_modinv",
    ],
)

otbn_sim_test_suite(
    name = "p384_check_public_key_invalid_test",
    binary = "//sw/otbn/crypto:run_p384",
    tests = [
        "p384_check_public_key_not_on_curve.hjson",
        "p384_check_public_key_x_reduces_to_valid.hjson",
        "p384_check_public_key_x_too_large.hjson",
        "p384_check_public_key_y_too_large.hjson",
    ],
)

otbn_sim_test(
    name = "p384_curve_point_valid_test",
    srcs = [
        "p384_curve_point_valid_test.s",
    ],
    testcase = "p384_curve_point_valid_test.hjson",
    deps = [
        "//sw/otbn/crypto:p384_base",
        "//sw/otbn/crypto:p384_isoncurve",
        "//sw/otbn/crypto:p384_mem",
        "//sw/otbn/crypto:p384_modinv",
    ],
)

otbn_sim_test(
    name = "p384_internal_mult_test",
    srcs = [
        "p384_internal_mult_test.s",
    ],
    testcase = "p384_internal_mult_test.hjson",
    deps = [
        "//sw/otbn/crypto:p384_base",
        "//sw/otbn/crypto:p384_internal_mult",
        "//sw/otbn/crypto:p384_mem",
        "//sw/otbn/crypto:p384_modinv",
    ],
)

otbn_sim_test(
    name = "p384_keygen_test",
    srcs = [
        "p384_keygen_test.s",
    ],
    testcase = "p384_keygen_test.hjson",
    deps = [
        "//sw/otbn/crypto:p384_base",
        "//sw/otbn/crypto:p384_keygen",
        "//sw/otbn/crypto:p384_mem",
        "//sw/otbn/crypto:p384_modinv",
    ],
)

otbn_sim_test(
    name = "p384_keygen_from_seed_test",
    srcs = [
        "p384_keygen_from_seed_test.s",
    ],
    testcase = "p384_keygen_from_seed_test.hjson",
    deps = [
        "//sw/otbn/crypto:p384_b2a",
        "//sw/otbn/crypto:p384_base",
        "//sw/otbn/crypto:p384_keygen_from_seed",
        "//sw/otbn/crypto:p384_mem",
        "//sw/otbn/crypto:p384_modinv",
    ],
)

otbn_sim_test(
    name = "p384_proj_add_test",
    srcs = [
        "p384_proj_add_test.s",
    ],
    exp = "p384_proj_add_test.exp",
    deps = [
        "//sw/otbn/crypto:p384_base",
        "//sw/otbn/crypto:p384_modinv",
    ],
)

otbn_sim_test(
    name = "p384_masked_scalar_reblind_test",
    testcase = "p384_masked_scalar_reblind_test.hjson",
    deps = [
        "//sw/otbn/crypto:p384_base",
        "//sw/otbn/crypto:p384_internal_mult",
        "//sw/otbn/crypto:p384_mem",
        "//sw/otbn/crypto:p384_modinv",
    ],
)

otbn_sim_test(
    name = "p384_scalar_mult_test",
    srcs = [
        "p384_scalar_mult_test.s",
    ],
    testcase = "p384_scalar_mult_test.hjson",
    deps = [
        "//sw/otbn/crypto:p384_base",
        "//sw/otbn/crypto:p384_internal_mult",
        "//sw/otbn/crypto:p384_isoncurve",
        "//sw/otbn/crypto:p384_isoncurve_proj",
        "//sw/otbn/crypto:p384_mem",
        "//sw/otbn/crypto:p384_modinv",
        "//sw/otbn/crypto:p384_scalar_mult",
    ],
)

otbn_sim_test(
    name = "p384_mulmod448x128_test",
    srcs = [
        "p384_mulmod448x128_test.s",
    ],
    exp = "p384_mulmod448x128_test.exp",
    deps = [
        "//sw/otbn/crypto:p384_base",
        "//sw/otbn/crypto:p384_modinv",
    ],
)

otbn_consttime_test(
    name = "p384_base_mult_consttime",
    ignore = [
        "mod_inv_n_p384",
    ],
    subroutine = "p384_base_mult",
    deps = [
        ":p384_base_mult_test",
    ],
)

otbn_consttime_test(
    name = "p384_scalar_mult_consttime",
    ignore = [
        "trigger_fault_if_fg0_z",
        "trigger_fault_if_fg0_not_z",
        "mod_inv_n_p384",
    ],
    subroutine = "p384_scalar_mult",
    deps = [
        ":p384_scalar_mult_test",
    ],
)

otbn_consttime_test(
    name = "p384_mulmod_p_consttime",
    subroutine = "p384_mulmod_p",
    deps = [
        ":p384_ecdsa_sign_test",
    ],
)

otbn_consttime_test(
    name = "p384_mulmod_n_consttime",
    subroutine = "p384_mulmod_n",
    deps = [
        ":p384_ecdsa_sign_test",
    ],
)

# TODO: Add more fine-grained DMEM tracing to the constant-time checker. This
# test fails because p384_sign branches based on some non-secret values from
# DMEM. However, since there are also secret values in DMEM, it's not safe to
# mark DMEM non-secret, and the constant-time checker doesn't currently have
# the ability to track different DMEM regions separately.
#
# otbn_consttime_test(
#   name = "p384_sign_consttime",
#   deps = [
#       ":p384_ecdsa_sign_test"
#   ],
#   subroutine = "p384_sign",
# )

otbn_consttime_test(
    name = "proj_add_p384_consttime",
    initial_constants = [
        "x22:10",
        "x23:11",
        "x24:16",
        "x25:17",
    ],
    subroutine = "proj_add_p384",
    deps = [
        ":p384_ecdsa_sign_test",
    ],
)

otbn_library(
    name = "fake_primality",
    srcs = [
        "fake_primality.s",
    ],
)

otbn_sim_test(
    name = "rsa_miller_rabin_test",
    timeout = "long",
    srcs = [
        "rsa_miller_rabin_test.s",
    ],
    tags = ["nightly"],  # slow, do not run in CI
    testcase = "rsa_miller_rabin_test.hjson",
    deps = [
        "//sw/otbn/crypto:gcd",
        "//sw/otbn/crypto:modexp",
        "//sw/otbn/crypto:montmul",
        "//sw/otbn/crypto:rsa_primality",
        "//sw/otbn/crypto:run_rsa_mem",
    ],
)

otbn_sim_test(
    name = "rsa_miller_rabin_negative_test",
    timeout = "long",
    srcs = [
        "rsa_miller_rabin_negative_test.s",
    ],
    tags = ["nightly"],  # slow, do not run in CI
    testcase = "rsa_miller_rabin_negative_test.hjson",
    deps = [
        "//sw/otbn/crypto:gcd",
        "//sw/otbn/crypto:modexp",
        "//sw/otbn/crypto:montmul",
        "//sw/otbn/crypto:rsa_primality",
        "//sw/otbn/crypto:run_rsa_mem",
    ],
)

otbn_sim_test(
    name = "rsa_2048_check_modulus_test",
    timeout = "eternal",  # runs a full 2048-bit exponentiation
    srcs = [
        "rsa_2048_check_modulus_test.s",
    ],
    tags = ["nightly"],  # slow, do not run in CI
    testcase = "rsa_2048_check_modulus_test.hjson",
    deps = [
        "//sw/otbn/crypto:gcd",
        "//sw/otbn/crypto:modexp",
        "//sw/otbn/crypto:montmul",
        "//sw/otbn/crypto:rsa_primality",
        "//sw/otbn/crypto:run_rsa_mem",
    ],
)

otbn_sim_test(
    name = "rsa_2048_check_modulus_negative_test",
    timeout = "eternal",  # runs a full 2048-bit exponentiation
    srcs = [
        "rsa_2048_check_modulus_test.s",
    ],
    tags = ["nightly"],  # slow, do not run in CI
    testcase = "rsa_2048_check_modulus_negative_test.hjson",
    deps = [
        "//sw/otbn/crypto:gcd",
        "//sw/otbn/crypto:modexp",
        "//sw/otbn/crypto:montmul",
        "//sw/otbn/crypto:rsa_primality",
        "//sw/otbn/crypto:run_rsa_mem",
    ],
)

otbn_sim_test(
    name = "rsa_primality_test",
    timeout = "long",  # runs a primality test
    srcs = [
        "rsa_primality_test.s",
    ],
    tags = ["nightly"],  # slow, do not run in CI,
    testcase = "rsa_primality_test.hjson",
    deps = [
        "//sw/otbn/crypto:div",
        "//sw/otbn/crypto:gcd",
        "//sw/otbn/crypto:lcm",
        "//sw/otbn/crypto:modexp",
        "//sw/otbn/crypto:montmul",
        "//sw/otbn/crypto:mul",
        "//sw/otbn/crypto:rsa_primality",
        "//sw/otbn/crypto:run_rsa_mem",
    ],
)

otbn_sim_test(
    name = "rsa_primality_negative_test",
    timeout = "long",  # runs a primality test
    srcs = [
        "rsa_primality_negative_test.s",
    ],
    tags = ["nightly"],  # slow, do not run in CI
    testcase = "rsa_primality_negative_test.hjson",
    deps = [
        "//sw/otbn/crypto:div",
        "//sw/otbn/crypto:gcd",
        "//sw/otbn/crypto:lcm",
        "//sw/otbn/crypto:modexp",
        "//sw/otbn/crypto:montmul",
        "//sw/otbn/crypto:mul",
        "//sw/otbn/crypto:rsa_primality",
        "//sw/otbn/crypto:run_rsa_mem",
    ],
)

otbn_sim_test(
    name = "rsa_sieve_test",
    srcs = [
        "rsa_sieve_test.s",
    ],
    testcase = "rsa_sieve_test.hjson",
    deps = [
        "//sw/otbn/crypto:div_word",
        "//sw/otbn/crypto:rsa_sieve",
    ],
)

otbn_consttime_test(
    name = "rsa_sieve_gcd_256_consttime",
    initial_constants = [
        "x3:510",
    ],
    secrets = [
        "w24",
        "w25",
    ],
    subroutine = "gcd_256",
    deps = [
        ":rsa_sieve_test",
    ],
)

otbn_consttime_test(
    name = "rsa_sieve_mont_red_256_consttime",
    secrets = [
        "w26",
        "w27",
    ],
    subroutine = "mont_red_256",
    deps = [
        ":rsa_sieve_test",
    ],
)

otbn_sim_test(
    name = "rsa_distance_negative_test",
    srcs = [
        "rsa_distance_negative_test.s",
    ],
    testcase = "rsa_distance_negative_test.hjson",
    deps = [
        "//sw/otbn/crypto:div",
        "//sw/otbn/crypto:gcd",
        "//sw/otbn/crypto:lcm",
        "//sw/otbn/crypto:modexp",
        "//sw/otbn/crypto:montmul",
        "//sw/otbn/crypto:mul",
        "//sw/otbn/crypto:rsa_keygen",
        "//sw/otbn/crypto:rsa_modinv_f4",
        "//sw/otbn/crypto:rsa_primality",
        "//sw/otbn/crypto:rsa_sieve",
        "//sw/otbn/crypto:run_rsa_mem",
    ],
)

otbn_sim_test(
    name = "rsa_512_dec_test",
    timeout = "long",
    srcs = [
        "rsa_512_dec_test.s",
    ],
    testcase = "rsa_512_dec_test.hjson",
    deps = [
        "//sw/otbn/crypto:modexp",
        "//sw/otbn/crypto:montmul",
        "//sw/otbn/crypto:run_rsa_mem",
    ],
)

otbn_sim_test(
    name = "rsa_1024_dec_test",
    timeout = "long",
    srcs = [
        "rsa_1024_dec_test.s",
    ],
    tags = ["nightly"],  # slow, do not run in CI
    testcase = "rsa_1024_dec_test.hjson",
    deps = [
        "//sw/otbn/crypto:modexp",
        "//sw/otbn/crypto:montmul",
        "//sw/otbn/crypto:run_rsa_mem",
    ],
)

otbn_sim_test(
    name = "rsa_1024_enc_test",
    srcs = [
        "rsa_1024_enc_test.s",
    ],
    testcase = "rsa_1024_enc_test.hjson",
    deps = [
        "//sw/otbn/crypto:modexp",
        "//sw/otbn/crypto:montmul",
        "//sw/otbn/crypto:run_rsa_mem",
    ],
)

otbn_sim_test(
    name = "rsa_2048_dec_test",
    timeout = "eternal",
    srcs = [
        "rsa_2048_dec_test.s",
    ],
    tags = ["nightly"],  # slow, do not run in CI
    testcase = "rsa_2048_dec_test.hjson",
    deps = [
        "//sw/otbn/crypto:modexp",
        "//sw/otbn/crypto:montmul",
        "//sw/otbn/crypto:run_rsa_mem",
    ],
)

otbn_sim_test(
    name = "rsa_2048_enc_test",
    srcs = [
        "rsa_2048_enc_test.s",
    ],
    testcase = "rsa_2048_enc_test.hjson",
    deps = [
        "//sw/otbn/crypto:modexp",
        "//sw/otbn/crypto:montmul",
        "//sw/otbn/crypto:run_rsa_mem",
    ],
)

otbn_sim_test(
    name = "rsa_3072_enc_test",
    srcs = [
        "rsa_3072_enc_test.s",
    ],
    testcase = "rsa_3072_enc_test.hjson",
    deps = [
        "//sw/otbn/crypto:modexp",
        "//sw/otbn/crypto:montmul",
        "//sw/otbn/crypto:run_rsa_mem",
    ],
)

otbn_sim_test(
    name = "rsa_4096_enc_test",
    srcs = [
        "rsa_4096_enc_test.s",
    ],
    testcase = "rsa_4096_enc_test.hjson",
    deps = [
        "//sw/otbn/crypto:modexp",
        "//sw/otbn/crypto:montmul",
        "//sw/otbn/crypto:run_rsa_mem",
    ],
)

otbn_sim_test(
    name = "rsa_2048_enc_verify_test",
    srcs = [
        "rsa_2048_enc_test.s",
    ],
    testcase = "rsa_2048_enc_test.hjson",
    deps = [
        "//sw/otbn/crypto:modexp_verify",
        "//sw/otbn/crypto:montmul",
        "//sw/otbn/crypto:run_rsa_mem",
    ],
)

otbn_sim_test(
    name = "rsa_3072_enc_verify_test",
    srcs = [
        "rsa_3072_enc_test.s",
    ],
    testcase = "rsa_3072_enc_test.hjson",
    deps = [
        "//sw/otbn/crypto:modexp_verify",
        "//sw/otbn/crypto:montmul",
        "//sw/otbn/crypto:run_rsa_mem",
    ],
)

otbn_sim_test(
    name = "rsa_4096_enc_verify_test",
    srcs = [
        "rsa_4096_enc_test.s",
    ],
    testcase = "rsa_4096_enc_test.hjson",
    deps = [
        "//sw/otbn/crypto:modexp_verify",
        "//sw/otbn/crypto:montmul",
        "//sw/otbn/crypto:run_rsa_mem",
    ],
)

otbn_sim_test(
    name = "rsa_2048_check_modulus_verify_test",
    timeout = "long",
    srcs = [
        "rsa_2048_check_modulus_test.s",
    ],
    testcase = "rsa_2048_check_modulus_test.hjson",
    deps = [
        "//sw/otbn/crypto:gcd",
        "//sw/otbn/crypto:modexp_verify",
        "//sw/otbn/crypto:montmul",
        "//sw/otbn/crypto:rsa_check_modulus",
        "//sw/otbn/crypto:run_rsa_mem",
    ],
)

otbn_sim_test(
    name = "rsa_2048_check_modulus_verify_negative_test",
    timeout = "long",
    srcs = [
        "rsa_2048_check_modulus_test.s",
    ],
    testcase = "rsa_2048_check_modulus_negative_test.hjson",
    deps = [
        "//sw/otbn/crypto:gcd",
        "//sw/otbn/crypto:modexp_verify",
        "//sw/otbn/crypto:montmul",
        "//sw/otbn/crypto:rsa_check_modulus",
        "//sw/otbn/crypto:run_rsa_mem",
    ],
)

otbn_sim_test(
    name = "sha256_test",
    srcs = [
        "sha256_test.s",
    ],
    exp = "sha256_test.exp",
    deps = [
        "//sw/otbn/crypto:sha256",
    ],
)

otbn_consttime_test(
    name = "sha256_consttime",
    # All secrets are stored in DMEM; timing is permitted to depend on the
    # number of message chunks.
    secrets = ["dmem"],
    subroutine = "sha256",
    deps = [
        ":sha256_test",
    ],
)

otbn_sim_test(
    name = "sha512_test",
    srcs = [
        "sha512_test.s",
    ],
    exp = "sha512_test.exp",
    deps = [
        "//sw/otbn/crypto:sha512",
    ],
)

otbn_sim_test(
    name = "sha512_compact_test",
    srcs = [
        "sha512_compact_test.s",
    ],
    exp = "sha512_compact_test.exp",
    deps = [
        "//sw/otbn/crypto:sha512_compact",
    ],
)

otbn_sim_test(
    name = "sha384_test",
    srcs = [
        "sha384_test.s",
    ],
    exp = "sha384_test.exp",
    deps = [
        "//sw/otbn/crypto:sha512",
    ],
)

otbn_sim_test(
    name = "sha3_shake_test",
    srcs = [
        "sha3_shake_test.s",
    ],
    exp = "sha3_shake_test.exp",
    deps = [
        "//sw/otbn/crypto:sha3_shake",
    ],
)

otbn_sim_test(
    name = "x25519_test",
    srcs = [
        "x25519_test.s",
    ],
    deps = [
        "//sw/otbn/crypto:25519",
        "//sw/otbn/crypto:25519_scalar",
        "//sw/otbn/crypto:field25519",
    ],
)

otbn_consttime_test(
    name = "x25519_consttime",
    ignore = [
        "trigger_fault_if_fg0_z",
        "trigger_fault_if_fg0_not_z",
    ],
    secrets = [
        "w8",
    ],
    subroutine = "x25519",
    deps = [
        ":x25519_test",
    ],
)

test_suite(
    name = "cryptolib_sim_test_suite",
    tests = [
        # ED25519
        ":ed25519_ext_add_test",
        ":ed25519_ext_add_consttime",
        ":ed25519_encode_decode_test",
        ":ed25519_scalar_test",
        ":ed25519_sc_reduce_test",
        ":ed25519_sign_test",
        ":ed25519_verify_test",
        ":ed25519_check_isoncurve_consttime",
        ":ed25519_check_isoncurve_test",
        ":ed25519_ext_is_on_curve_test",

        # X25519,
        ":x25519_test",
        ":x25519_consttime",

        # P256
        ":p256_base_mult_test",
        ":p256_base_mult_consttime",
        ":p256_check_isoncurve_consttime",
        ":p256_isoncurve_consttime",
        ":p256_key_from_seed_consttime",
        ":p256_key_from_seed_test",
        ":p256_mul_modp_test",
        ":p256_proj_add_consttime",
        ":p256_scalar_reblind_test",
        ":p256_shared_key_consttime",
        ":p256_ecdsa_sign_test",
        ":p256_ecdsa_verify_test",
        ":p256_isoncurve_test",
        ":p256_isoncurve_proj_test",
        ":p256_proj_add_test",
        ":p256_proj_double_test",
        ":p256_scalar_mult_test",
        ":p256_ecdh_shared_key_test",
        ":p256_arithmetic_to_boolean_test",
        ":p256_arithmetic_to_boolean_mod_test",
        ":p256_test",

        # P384
        ":p384_base_mult_test",
        ":p384_boolean_to_arithmetic_test",
        ":p384_arithmetic_to_boolean_test",
        ":p384_arithmetic_to_boolean_mod_test",
        ":p384_ecdh_shared_key_test",
        ":p384_ecdsa_sign_test",
        ":p384_ecdsa_verify_test",
        ":p384_isoncurve_test",
        ":p384_isoncurve_proj_test",
        ":p384_check_public_key_invalid_test",
        ":p384_curve_point_valid_test",
        ":p384_internal_mult_test",
        ":p384_keygen_test",
        ":p384_keygen_from_seed_test",
        ":p384_proj_add_test",
        ":p384_masked_scalar_reblind_test",
        ":p384_scalar_mult_test",
        ":p384_mulmod448x128_test",
        ":p384_base_mult_consttime",
        ":p384_scalar_mult_consttime",
        ":p384_mulmod_p_consttime",
        ":p384_mulmod_n_consttime",
        ":proj_add_p384_consttime",

        # RSA
        ":rsa_miller_rabin_test",
        ":rsa_miller_rabin_negative_test",
        ":rsa_2048_check_modulus_test",
        ":rsa_2048_check_modulus_negative_test",
        ":rsa_primality_test",
        ":rsa_primality_negative_test",
        ":rsa_sieve_test",
        ":rsa_sieve_gcd_256_consttime",
        ":rsa_sieve_mont_red_256_consttime",
        ":rsa_distance_negative_test",
        ":rsa_512_dec_test",
        ":rsa_1024_dec_test",
        ":rsa_1024_enc_test",
        ":rsa_2048_dec_test",
        ":rsa_2048_enc_test",
        ":rsa_3072_enc_test",
        ":rsa_4096_enc_test",
    ],
)

otbn_sim_test_suite(
    name = "boot_test",
    binary = "//sw/otbn/crypto:boot",
    tests = [
        "boot_key_endorse_valid.hjson",
        "boot_key_save_valid.hjson",
        "boot_keygen_valid.hjson",
        "boot_mode_invalid.hjson",
        "boot_sigverify_valid.hjson",
    ],
)

otbn_sim_test(
    name = "xof_shake128_test",
    srcs = [
        "xof_shake128_test.s",
    ],
    testcase = "xof_shake128_test.hjson",
    deps = [
        "//sw/otbn/crypto:xof",
    ],
)

otbn_sim_test(
    name = "xof_shake256_test",
    srcs = [
        "xof_shake256_test.s",
    ],
    testcase = "xof_shake256_test.hjson",
    deps = [
        "//sw/otbn/crypto:xof",
    ],
)

otbn_sim_test(
    name = "xof_sha3_256_test",
    srcs = [
        "xof_sha3_256_test.s",
    ],
    testcase = "xof_sha3_256_test.hjson",
    deps = [
        "//sw/otbn/crypto:xof",
    ],
)

otbn_sim_test(
    name = "xof_sha3_512_test",
    srcs = [
        "xof_sha3_512_test.s",
    ],
    testcase = "xof_sha3_512_test.hjson",
    deps = [
        "//sw/otbn/crypto:xof",
    ],
)

otbn_sim_test(
    name = "sec_a2b_test",
    srcs = [
        "sec_a2b_test.s",
    ],
    testcase = "sec_a2b_test.hjson",
    deps = [
        "//sw/otbn/crypto:mai_gadgets",
    ],
)

otbn_sim_test(
    name = "sec_b2a_test",
    srcs = [
        "sec_b2a_test.s",
    ],
    testcase = "sec_b2a_test.hjson",
    deps = [
        "//sw/otbn/crypto:mai_gadgets",
    ],
)

otbn_sim_test(
    name = "sec_add_test",
    srcs = [
        "sec_add_test.s",
    ],
    testcase = "sec_add_test.hjson",
    deps = [
        "//sw/otbn/crypto:mai_gadgets",
    ],
)

otbn_sim_test(
    name = "sec_unmask_test",
    srcs = [
        "sec_unmask_test.s",
    ],
    testcase = "sec_unmask_test.hjson",
    deps = [
        "//sw/otbn/crypto:mai_gadgets",
    ],
)

otbn_sim_test(
    name = "sec_leq_test",
    srcs = [
        "sec_leq_test.s",
    ],
    testcase = "sec_leq_test.hjson",
    deps = [
        "//sw/otbn/crypto:mai_gadgets",
    ],
)
