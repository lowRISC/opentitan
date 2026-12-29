// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_TESTS_CRYPTO_CMVP_CMVP_TEST_UTILS_H_
#define OPENTITAN_SW_DEVICE_TESTS_CRYPTO_CMVP_CMVP_TEST_UTILS_H_

#include <stddef.h>
#include <stdint.h>

#include "sw/device/lib/base/hardened.h"
#include "sw/device/lib/base/status.h"
#include "sw/device/lib/crypto/include/datatypes.h"
#include "sw/device/lib/crypto/include/integrity.h"
#include "sw/device/lib/runtime/log.h"
#include "sw/device/lib/testing/test_framework/check.h"

/**
 * Mirrors internal `crypto_state_t` (see `sw/device/lib/crypto/impl/state.h`)
 * so CMVP tests can observe `kat_state`, `self_check_state`, and force the
 * error/locked state without adding test-only hooks to the production ABI.
 */
typedef struct cmvp_crypto_state_layout {
  uint32_t imem_cache;
  uint32_t kat_state;
  uint16_t security_level;
  uint8_t self_check_state;
  uint8_t locked_state;
  uint8_t csrng_instantiated;
  uint8_t csrng_is_manual;
  uint8_t cmvp_service_indicator;
  uint8_t cmvp_call_depth;
} cmvp_crypto_state_layout_t;

static_assert(sizeof(cmvp_crypto_state_layout_t) == 16,
              "cmvp_crypto_state_layout_t must match crypto_state_t (16 B)");
static_assert(sizeof(otcrypto_state_t) >= sizeof(cmvp_crypto_state_layout_t),
              "otcrypto_state_t must hold cmvp_crypto_state_layout_t");

/**
 * Bit positions matching `kat_bits_t` in `sw/device/lib/crypto/impl/kats.h`.
 */
enum {
  kCmvpKatHashSha256Bit = 0,
  kCmvpKatHmacSha256Bit = 1,
  kCmvpKatHashSha512Bit = 2,
  kCmvpKatHmacSha512Bit = 3,
  kCmvpKatRngBit = 4,
  kCmvpKatP256BasePointMulBit = 5,
  kCmvpKatP256PointOnCurveBit = 6,
  kCmvpKatP256SignBit = 7,
  kCmvpKatP256VerifyBit = 8,
  kCmvpKatRsa2048VerifyBit = 9,
  kCmvpKatP384SignBit = 10,
  kCmvpKatP384VerifyBit = 11,
  kCmvpKatP384BasePointMulBit = 12,
  kCmvpKatP384PointOnCurveBit = 13,
  kCmvpKatAesGcm256EncryptBit = 14,
  kCmvpKatAesGcm256DecryptBit = 15,
  kCmvpKatAesEcb256DecryptBit = 16,
  kCmvpKatRsa4096VerifyBit = 17,
  kCmvpKatRsa4096SignBit = 18,
  kCmvpKatShake256Bit = 19,
  kCmvpKatKmac256Bit = 20,
  kCmvpKatEd25519SignBit = 21,
  kCmvpKatEd25519VerifyBit = 22,
  kCmvpKatKdfCtrHmacBit = 23,
  kCmvpKatKmacKdfBit = 24,
  kCmvpKatP256EcdhBit = 25,
  kCmvpKatP384EcdhBit = 26,
  kCmvpKatNumBits = 27,
};

static inline cmvp_crypto_state_layout_t *cmvp_state_view(
    otcrypto_state_t *state) {
  return (cmvp_crypto_state_layout_t *)state;
}

static inline const cmvp_crypto_state_layout_t *cmvp_state_cview(
    const otcrypto_state_t *state) {
  return (const cmvp_crypto_state_layout_t *)state;
}

/**
 * Forces the cryptolib into the hard-locked error state (for error-state
 * rejection and zero-output tests, rows 44-46).
 */
static inline void cmvp_force_hard_lock(otcrypto_state_t *state) {
  cmvp_state_view(state)->locked_state = kHardenedByteBoolTrue;
}

const char *cmvp_indicator_str(otcrypto_cmvp_service_indicator_t indicator);
const char *cmvp_lock_state_str(uint8_t locked_state);
const char *cmvp_kat_bit_name(uint32_t bit);

/**
 * Logs every KAT bit that transitioned from 0 to 1 between `before` and
 * `after`.
 */
void cmvp_log_kat_diff(uint32_t before, uint32_t after, const char *label);

/**
 * Logs a hex buffer (up to 64 bytes) with the given label.
 */
void cmvp_log_hex(const char *label, const uint8_t *data, size_t len);

/**
 * Invokes `fun(__VA_ARGS__)` while in the hard-locked error state and verifies
 * that it returns a non-OK status.
 */
#define CMVP_FAULT_TEST(fun, ...)                                          \
  do {                                                                     \
    otcrypto_status_t _cmvp_st = fun(__VA_ARGS__);                         \
    CHECK(!status_ok(_cmvp_st), #fun " succeeded while locked (0x%08x)",   \
          _cmvp_st.value);                                                 \
    LOG_INFO("Result: " #fun " rejected (status=0x%08x)", _cmvp_st.value); \
  } while (false)

/**
 * Verifies that every byte of `buf[0..len)` is zero (no data output in error
 * state).
 */
#define CMVP_CHECK_OUTPUT_ZERO(buf, len)                          \
  do {                                                            \
    const uint8_t *_cmvp_p = (const uint8_t *)(buf);              \
    for (size_t _cmvp_i = 0; _cmvp_i < (len); ++_cmvp_i) {        \
      CHECK(_cmvp_p[_cmvp_i] == 0,                                \
            "Output buffer " #buf " non-zero at byte %u: 0x%02x", \
            (unsigned int)_cmvp_i, _cmvp_p[_cmvp_i]);             \
    }                                                             \
  } while (false)

#endif  // OPENTITAN_SW_DEVICE_TESTS_CRYPTO_CMVP_CMVP_TEST_UTILS_H_
