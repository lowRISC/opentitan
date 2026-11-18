// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
#include <stdbool.h>

#include "sw/device/lib/base/csr.h"
#include "sw/device/lib/crypto/include/config.h"
#include "sw/device/lib/testing/test_framework/check.h"
#include "sw/device/lib/testing/test_framework/ottf_main.h"
#include "sw/device/lib/testing/test_framework/ujson_ottf.h"
#include "sw/device/lib/ujson/ujson.h"

#include "hw/top_earlgrey/sw/autogen/top_earlgrey.h"

// Include commands
#include "sw/device/tests/crypto/cryptotest/json/aes_commands.h"
#include "sw/device/tests/crypto/cryptotest/json/aes_gcm_commands.h"
#include "sw/device/tests/crypto/cryptotest/json/aes_kwp_commands.h"
#include "sw/device/tests/crypto/cryptotest/json/cmac_commands.h"
#include "sw/device/tests/crypto/cryptotest/json/commands.h"
#include "sw/device/tests/crypto/cryptotest/json/drbg_commands.h"
#include "sw/device/tests/crypto/cryptotest/json/ecc_acvp_commands.h"
#include "sw/device/tests/crypto/cryptotest/json/ecdh_commands.h"
#include "sw/device/tests/crypto/cryptotest/json/ecdsa_commands.h"
#include "sw/device/tests/crypto/cryptotest/json/ed25519_commands.h"
#include "sw/device/tests/crypto/cryptotest/json/gmac_commands.h"
#include "sw/device/tests/crypto/cryptotest/json/hash_commands.h"
#include "sw/device/tests/crypto/cryptotest/json/hkdf_commands.h"
#include "sw/device/tests/crypto/cryptotest/json/hmac_commands.h"
#include "sw/device/tests/crypto/cryptotest/json/hmac_drbg_commands.h"
#include "sw/device/tests/crypto/cryptotest/json/kdf_commands.h"
#include "sw/device/tests/crypto/cryptotest/json/kmac_commands.h"
#include "sw/device/tests/crypto/cryptotest/json/mct_commands.h"
#include "sw/device/tests/crypto/cryptotest/json/mlkem_commands.h"
#include "sw/device/tests/crypto/cryptotest/json/rsa_commands.h"
#include "sw/device/tests/crypto/cryptotest/json/sha_commands.h"
#include "sw/device/tests/crypto/cryptotest/json/sphincsplus_commands.h"
#include "sw/device/tests/crypto/cryptotest/json/stream_commands.h"
#include "sw/device/tests/crypto/cryptotest/json/x25519_commands.h"

// Include handlers
#include "aes.h"
#include "aes_gcm.h"
#include "aes_kwp.h"
#include "cmac.h"
#include "drbg.h"
#include "ecc_acvp.h"
#include "ecdh.h"
#include "ecdsa.h"
#include "ed25519.h"
#include "gmac.h"
#include "hash.h"
#include "hkdf.h"
#include "hmac.h"
#include "hmac_drbg.h"
#include "kdf.h"
#include "kmac.h"
#include "mct.h"
#include "mldsa.h"
#include "mlkem.h"
#include "rsa.h"
#include "sha.h"
#include "sphincsplus.h"
#include "stream.h"
#include "x25519.h"

OTTF_DEFINE_TEST_CONFIG(.console.type = kOttfConsoleSpiDevice,
                        .console.base_addr = TOP_EARLGREY_SPI_DEVICE_BASE_ADDR,
                        .console.test_may_clobber = false,
                        .console.putbuf_buffered = true, );

status_t process_cmd(ujson_t *uj) {
  while (true) {
    cryptotest_cmd_t cmd;
    TRY(ujson_deserialize_cryptotest_cmd_t(uj, &cmd));
    switch (cmd) {
      case kCryptotestCommandAes:
        RESP_ERR(uj, handle_aes(uj));
        break;
      case kCryptotestCommandAesGcm:
        RESP_ERR(uj, handle_aes_gcm(uj));
        break;
      case kCryptotestCommandAesKwp:
        RESP_ERR(uj, handle_aes_kwp(uj));
        break;
      case kCryptotestCommandCmac:
        RESP_ERR(uj, handle_cmac(uj));
        break;
      case kCryptotestCommandGmac:
        RESP_ERR(uj, handle_gmac(uj));
        break;
      case kCryptotestCommandDrbg:
        RESP_ERR(uj, handle_drbg(uj));
        break;
      case kCryptotestCommandEcdsa:
        RESP_ERR(uj, handle_ecdsa(uj));
        break;
      case kCryptotestCommandEcdh:
        RESP_ERR(uj, handle_ecdh(uj));
        break;
      case kCryptotestCommandEccAcvp:
        RESP_ERR(uj, handle_ecc_acvp(uj));
        break;
      case kCryptotestCommandEd25519:
        RESP_ERR(uj, handle_ed25519(uj));
        break;
      case kCryptotestCommandHash:
        RESP_ERR(uj, handle_hash(uj));
        break;
      case kCryptotestCommandHkdf:
        RESP_ERR(uj, handle_hkdf(uj));
        break;
      case kCryptotestCommandHmac:
        RESP_ERR(uj, handle_hmac(uj));
        break;
      case kCryptotestCommandHmacDrbg:
        RESP_ERR(uj, handle_hmac_drbg(uj));
        break;
      case kCryptotestCommandKdf:
        RESP_ERR(uj, handle_kdf(uj));
        break;
      case kCryptotestCommandKmac:
        RESP_ERR(uj, handle_kmac(uj));
        break;
      case kCryptotestCommandMct:
        RESP_ERR(uj, handle_mct(uj));
        break;
      case kCryptotestCommandMldsa:
        RESP_ERR(uj, handle_mldsa(uj));
        break;
      case kCryptotestCommandMlkem:
        RESP_ERR(uj, handle_mlkem(uj));
        break;
      case kCryptotestCommandQuit:
        return OK_STATUS(0);
      case kCryptotestCommandRsa:
        RESP_ERR(uj, handle_rsa(uj));
        break;
      case kCryptotestCommandSha:
        RESP_ERR(uj, handle_sha(uj));
        break;
      case kCryptotestCommandSphincsPlus:
        RESP_ERR(uj, handle_sphincsplus(uj));
        break;
      case kCryptotestCommandStream:
        RESP_ERR(uj, handle_stream(uj));
        break;
      case kCryptotestCommandX25519:
        RESP_ERR(uj, handle_x25519(uj));
        break;
      default:
        LOG_ERROR("Unrecognized command: %d", cmd);
        RESP_ERR(uj, INVALID_ARGUMENT());
    }
  }

  return OK_STATUS(0);
}

bool test_main(void) {
  CHECK_STATUS_OK(otcrypto_init(kOtcryptoKeySecurityLevelHigh));
  // Disable Ibex dummy instructions (CSR_REG_CPUCTRL[2]) to avoid timing noise
  // and SPI console flakiness over long test runs.
  CSR_CLEAR_BITS(CSR_REG_CPUCTRL, 0x4);
  ujson_t uj = ujson_ottf_console();
  return status_ok(process_cmd(&uj));
}
