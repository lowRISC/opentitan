// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_LIB_CRYPTO_IMPL_CONFIG_INTERNAL_H_
#define OPENTITAN_SW_DEVICE_LIB_CRYPTO_IMPL_CONFIG_INTERNAL_H_

#include "sw/device/lib/crypto/include/config.h"
#include "sw/device/lib/crypto/include/datatypes.h"

#ifdef __cplusplus
extern "C" {
#endif  // __cplusplus

#ifdef FIPS_MODE

/**
 * Exit evaluation helper for non-crypto-service APIs.
 *
 * Performs the same entropy health-test configuration and alert/sensor checks
 * as `otcrypto_eval_exit`, without modifying `cmvp_service_indicator` or
 * decrementing `cmvp_call_depth`.
 *
 * @param status The status returned by the operation.
 * @return `status` if security checks pass, or `OTCRYPTO_FATAL_ERR` / error on
 * failure.
 */
OT_WARN_UNUSED_RESULT
otcrypto_status_t eval_exit_non_service(otcrypto_status_t status);

#else  // !defined(FIPS_MODE)

static inline OT_WARN_UNUSED_RESULT otcrypto_status_t
eval_exit_non_service(otcrypto_status_t status) {
  return otcrypto_eval_exit(status);
}

#endif  // FIPS_MODE

#ifdef __cplusplus
}  // extern "C"
#endif  // __cplusplus

#endif  // OPENTITAN_SW_DEVICE_LIB_CRYPTO_IMPL_CONFIG_INTERNAL_H_
