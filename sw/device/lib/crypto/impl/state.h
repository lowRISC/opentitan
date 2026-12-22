// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_LIB_CRYPTO_IMPL_STATE_H_
#define OPENTITAN_SW_DEVICE_LIB_CRYPTO_IMPL_STATE_H_

#include "sw/device/lib/crypto/impl/kats.h"
#include "sw/device/lib/crypto/impl/status.h"
#include "sw/device/lib/crypto/include/datatypes.h"

#ifdef __cplusplus
extern "C" {
#endif  // __cplusplus

typedef struct crypto_state {
  uint32_t imem_cache;
  uint32_t kat_state;
  uint16_t security_level;
  uint8_t self_check_state;
  uint8_t locked_state;
  uint8_t csrng_instantiated;
  uint8_t csrng_is_manual;
  uint8_t cmvp_service_indicator;
  uint8_t cmvp_call_depth;
} crypto_state_t;

static_assert(sizeof(crypto_state_t) == 16,
              "crypto_state_t size must be 128 bits (16 bytes)");
static_assert(sizeof(otcrypto_state_t) >= sizeof(crypto_state_t),
              "Unmatching size of internal and external state definition");

/**
 * Initializes the state structure.
 *
 * @param state Pointer to the state to initialize.
 * @param security_level The security level that is used for the cryptolib
 * itself.
 * @return error on failure.
 */
OT_WARN_UNUSED_RESULT
otcrypto_status_t init_state(otcrypto_state_t *state,
                             otcrypto_key_security_level_t security_level);

/**
 * Stores the state pointer stashed in the EXTHT threshold registers of the
 * entropy_src.
 *
 * @param state Pointer to the state to store.
 * @return error on failure.
 */
OT_WARN_UNUSED_RESULT
otcrypto_status_t store_state(otcrypto_state_t *state);

/**
 * Retrieves the state pointer stashed in the EXTHT threshold registers of the
 * entropy_src.
 *
 * @param[out] state Pointer to receive the reconstructed memory address.
 * @return error on failure.
 */
OT_WARN_UNUSED_RESULT
status_t read_state_pointer(crypto_state_t **state);

/**
 * @brief Ensures the specified Known Answer Test (KAT) is executed exactly
 * once. Checks the state of the cryptolib whether it is locked or whether the
 * self integrity passed.
 *
 * This function provides stateful, lazy evaluation of KATs depending on the
 * build configuration:
 *
 * - **FIPS Build (`FIPS_MODE` defined):** It retrieves the KAT state
 *   pointer previously stashed in the hardware entropy complex during
 *   initialization. It checks this state to verify if the KAT corresponding
 *   to `kat_bit` has already passed. If not, it executes the KAT and securely
 *   updates the state bitmask.
 * - **Standard Build (`FIPS_MODE` undefined):** The function simply returns
 * OTCRYPTO_OK and performs no checks.
 *
 * @param kat_bit The specific KAT identifier to execute.
 * @return Result of the operation. Returns `OTCRYPTO_OK` on success, if the
 *         KAT already passed, or if lazy evaluation is disabled. Returns
 *         `OTCRYPTO_FATAL_ERR` if the KAT fails or if the stashed state
 *         pointer cannot be recovered from hardware.
 */
#ifndef FIPS_MODE

// Standard build: Locked state check is disabled (non FIPS).
static inline otcrypto_status_t locked_state_check(void) { return OTCRYPTO_OK; }

// Standard build: Stateful KAT evaluation is disabled (non FIPS).
static inline otcrypto_status_t stateful_health_check(kat_bits_t kat_bit,
                                                      kat_fn_t kat_fn) {
  (void)kat_bit;
  (void)kat_fn;
  return OTCRYPTO_OK;
}

#define OTCRYPTO_HEALTH_CHECK(kat_bit) ((void)(kat_bit))
#define OTCRYPTO_HEALTH_CHECK_COND(cond, true_bit, false_bit) \
  ((void)(cond), (void)(true_bit), (void)(false_bit))
#define OTCRYPTO_LOCKED_STATE_CHECK() ((void)0)

#else

// FIPS build: Checks if the cryptolib is in an error/locked state.
otcrypto_status_t locked_state_check(void);

// FIPS build: Evaluates a KAT in a stateful manner by direct function pointer.
otcrypto_status_t stateful_health_check(kat_bits_t kat_bit, kat_fn_t kat_fn);

#define OTCRYPTO_HEALTH_CHECK(kat_bit)                                        \
  do {                                                                        \
    status_t res_ = stateful_health_check(kat_bit, OTCRYPTO_KAT_FN(kat_bit)); \
    if (res_.value < 0) {                                                     \
      return res_;                                                            \
    }                                                                         \
  } while (0)

#define OTCRYPTO_HEALTH_CHECK_COND(cond, true_bit, false_bit)            \
  do {                                                                   \
    bool cond_ = (cond);                                                 \
    status_t res_ = stateful_health_check(                               \
        cond_ ? (true_bit) : (false_bit),                                \
        cond_ ? OTCRYPTO_KAT_FN(true_bit) : OTCRYPTO_KAT_FN(false_bit)); \
    if (res_.value < 0) {                                                \
      return res_;                                                       \
    }                                                                    \
  } while (0)

#define OTCRYPTO_LOCKED_STATE_CHECK()     \
  do {                                    \
    status_t res_ = locked_state_check(); \
    if (res_.value < 0) {                 \
      return res_;                        \
    }                                     \
  } while (0)

#endif  // FIPS_MODE

#ifdef __cplusplus
}  // extern "C"
#endif  // __cplusplus

#endif  // OPENTITAN_SW_DEVICE_LIB_CRYPTO_IMPL_STATE_H_
