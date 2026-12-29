// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// Minimal host-driven ujson firmware for CMVP mode/reset/sequence tests
// (rows 7, 33, 42, 43, 47). Intentionally does NOT call otcrypto_init() at
// boot so the host harness can verify pre-operational rejection.

#include <stdbool.h>
#include <stdint.h>

#include "sw/device/lib/base/csr.h"
#include "sw/device/lib/base/macros.h"
#include "sw/device/lib/base/status.h"
#include "sw/device/lib/crypto/include/config.h"
#include "sw/device/lib/crypto/include/datatypes.h"
#include "sw/device/lib/crypto/include/self_integrity.h"
#include "sw/device/lib/crypto/include/sha2.h"
#include "sw/device/lib/runtime/log.h"
#include "sw/device/lib/testing/test_framework/check.h"
#include "sw/device/lib/testing/test_framework/ottf_main.h"
#include "sw/device/lib/testing/test_framework/ujson_ottf.h"
#include "sw/device/lib/ujson/ujson.h"
#include "sw/device/tests/crypto/cmvp/cmvp_test_utils.h"
#include "sw/device/tests/crypto/cmvp/mode_commands.h"

#include "hw/top_earlgrey/sw/autogen/top_earlgrey.h"

OTTF_DEFINE_TEST_CONFIG(.console.type = kOttfConsoleSpiDevice,
                        .console.base_addr = TOP_EARLGREY_SPI_DEVICE_BASE_ADDR,
                        .console.test_may_clobber = false,
                        .console.putbuf_buffered = true, );

static otcrypto_state_t g_crypto_state = {0};

static cmvp_mode_output_t make_output(otcrypto_status_t st) {
  const cmvp_crypto_state_layout_t *view = cmvp_state_cview(&g_crypto_state);
  return (cmvp_mode_output_t){
      .status = (uint32_t)st.value,
      .status_ok = status_ok(st),
      .show_status = otcrypto_show_status(&g_crypto_state),
      .kat_state = view->kat_state,
      .self_check_state = view->self_check_state,
  };
}

static status_t process_cmd(ujson_t *uj) {
  while (true) {
    cmvp_mode_operation_t op;
    TRY(ujson_deserialize_cmvp_mode_operation_t(uj, &op));
    otcrypto_status_t st = OK_STATUS();
    switch (op) {
      case kCmvpModeOperationInit:
        st = otcrypto_init(kOtcryptoKeySecurityLevelHigh, &g_crypto_state);
        CSR_CLEAR_BITS(CSR_REG_CPUCTRL, 0x4);
        break;
      case kCmvpModeOperationIntegrityCheck:
        st = otcrypto_integrity_check();
        break;
      case kCmvpModeOperationShowStatus:
        st = OK_STATUS();
        break;
      case kCmvpModeOperationForceFault:
        cmvp_force_hard_lock(&g_crypto_state);
        st = OK_STATUS();
        break;
      case kCmvpModeOperationTrySha256: {
        static const uint8_t kMsg[] = {'a', 'b', 'c'};
        uint32_t digest_data[8] = {0};
        otcrypto_const_byte_buf_t msg =
            OTCRYPTO_MAKE_BUF(otcrypto_const_byte_buf_t, kMsg, sizeof(kMsg));
        otcrypto_hash_digest_t digest = {
            .mode = kOtcryptoHashModeSha256,
            .len = ARRAYSIZE(digest_data),
            .data = digest_data,
        };
        st = otcrypto_sha2_256(&msg, &digest);
        break;
      }
      case kCmvpModeOperationQuit:
        return OK_STATUS();
      default:
        LOG_ERROR("Unrecognized CMVP mode operation: %d", op);
        return INVALID_ARGUMENT();
    }
    cmvp_mode_output_t out = make_output(st);
    RESP_OK(ujson_serialize_cmvp_mode_output_t, uj, &out);
  }
}

bool test_main(void) {
  ujson_t uj = ujson_ottf_console();
  return status_ok(process_cmd(&uj));
}
