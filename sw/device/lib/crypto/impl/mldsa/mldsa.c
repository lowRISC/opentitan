// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/lib/crypto/impl/mldsa/mldsa.h"

#include "sw/device/lib/base/hardened.h"
#include "sw/device/lib/base/hardened_memory.h"
#include "sw/device/lib/crypto/drivers/otbn.h"

#include "hw/top_earlgrey/sw/autogen/top_earlgrey.h"

// Module ID for status codes.
#define MODULE_ID MAKE_MODULE_ID('m', 'l', 'd')

// ML-DSA-87 app.
OTBN_DECLARE_APP_SYMBOLS(run_mldsa87);
// Mode.
OTBN_DECLARE_SYMBOL_ADDR(run_mldsa87, mldsa87_mode);
// Keygen inputs.
OTBN_DECLARE_SYMBOL_ADDR(run_mldsa87, mldsa87_keygen_xi_share0);
// Keygen outputs, sign inputs.
OTBN_DECLARE_SYMBOL_ADDR(run_mldsa87, mldsa87_sk_rho);
// Keygen outputs, verify inputs.
OTBN_DECLARE_SYMBOL_ADDR(run_mldsa87, mldsa87_pk_rho);
// Sign and verify inputs.
OTBN_DECLARE_SYMBOL_ADDR(run_mldsa87, mldsa87_mu);
// Sign outputs, verify inputs.
OTBN_DECLARE_SYMBOL_ADDR(run_mldsa87, mldsa87_sig_c_tilde);
OTBN_DECLARE_SYMBOL_ADDR(run_mldsa87, mldsa87_sig_z);
OTBN_DECLARE_SYMBOL_ADDR(run_mldsa87, mldsa87_sig_h);
// Verify outputs.
OTBN_DECLARE_SYMBOL_ADDR(run_mldsa87, mldsa87_verify_res_ok);
OTBN_DECLARE_SYMBOL_ADDR(run_mldsa87, mldsa87_verify_res_c_tilde_prime);

/**
 * Internal modes.
 */
enum {
  // Keygen.
  kMldsa87KeygenRndMode = 0x5514edb7,
  kMldsa87KeygenDetMode = 0xfaacd725,
  // Sign.
  kMldsa87SignAbridgedMode = 0x29d8e5c9,
  // Verify.
  kMldsa87VerifyMode = 0x1f9b0e52,
};

/**
 * Variable sizes.
 */
enum {
  kMldsa87CTildePrimeBytes = 64,
  kMldsa87CTildePrimeWords = kMldsa87CTildePrimeBytes / sizeof(uint32_t),

  kMldsa87CTildeBytes = 64,
  kMldsa87CTildeWords = kMldsa87CTildeBytes / sizeof(uint32_t),

  kMldsa87ZBytes = 4480,
  kMldsa87ZWords = kMldsa87ZBytes / sizeof(uint32_t),

  kMldsa87HBytes = 83 + 1,
  kMldsa87HWords = kMldsa87HBytes / sizeof(uint32_t),

  kMldsa87SigBytes = 4627 + 1,
  kMldsa87SigWords = kMldsa87SigBytes / sizeof(uint32_t),
};

/**
 * Verification status codes.
 */
enum {
  kMldsa87StatusOk = 0x7baf73d2,
  kMldsa87StatusFail = 0xadf1aebd,
};

static status_t read_signature(uint32_t *sig) {
  // Read c_tilde_prime.
  const otbn_addr_t kOtbnCTilde =
      OTBN_ADDR_T_INIT(run_mldsa87, mldsa87_sig_c_tilde);
  HARDENED_TRY(otbn_dmem_read(kMldsa87CTildeWords, kOtbnCTilde, sig));

  // Read Z.
  const otbn_addr_t kOtbnZ = OTBN_ADDR_T_INIT(run_mldsa87, mldsa87_sig_z);
  HARDENED_TRY(
      otbn_dmem_read(kMldsa87ZWords, kOtbnZ, sig + kMldsa87CTildeWords));

  // Read hint.
  const otbn_addr_t kOtbnH = OTBN_ADDR_T_INIT(run_mldsa87, mldsa87_sig_h);
  HARDENED_TRY(otbn_dmem_read(kMldsa87HWords, kOtbnH,
                              sig + kMldsa87CTildeWords + kMldsa87ZWords));

  // Clear the Z vector.
  HARDENED_TRY(otbn_dmem_set(kMldsa87ZWords, 0, kOtbnZ));

  return OTCRYPTO_OK;
}

static status_t read_verify_result(uint32_t *c_tilde_prime) {
  // Load the status flag and make sure no error has been thrown by the app.
  uint32_t ok;
  const otbn_addr_t kOtbnOk =
      OTBN_ADDR_T_INIT(run_mldsa87, mldsa87_verify_res_ok);
  HARDENED_TRY(otbn_dmem_read(1, kOtbnOk, &ok));
  if (launder32(ok) != kMldsa87StatusOk) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(ok, kMldsa87StatusOk);

  // Load c_tilde_prime.
  const otbn_addr_t kOtbnCTildePrime =
      OTBN_ADDR_T_INIT(run_mldsa87, mldsa87_verify_res_c_tilde_prime);
  HARDENED_TRY(otbn_dmem_read(kMldsa87CTildePrimeWords, kOtbnCTildePrime,
                              c_tilde_prime));

  // Clear the status flag and c_tilde_prime.
  HARDENED_TRY(otbn_dmem_set(1, 0, kOtbnOk));
  HARDENED_TRY(otbn_dmem_set(kMldsa87CTildePrimeWords, 0, kOtbnCTildePrime));

  return OTCRYPTO_OK;
}

status_t mldsa87_keygen_internal_start(void) {
  // Load the ML-DSA-87 app.
  const otbn_app_t kOtbnAppMldsa87 = OTBN_APP_T_INIT(run_mldsa87);
  HARDENED_TRY(otbn_load_app(kOtbnAppMldsa87));

  // Write the random mode flag to DMEM.
  uint32_t mode = kMldsa87KeygenRndMode;
  const otbn_addr_t kOtbnMode = OTBN_ADDR_T_INIT(run_mldsa87, mldsa87_mode);
  HARDENED_TRY(otbn_dmem_write_public(1, &mode, kOtbnMode));

  return otbn_execute();
}

status_t mldsa87_det_keygen_internal_start(const otcrypto_blinded_key_t *xi) {
  // Load the ML-DSA-87 app and write the seed.
  const otbn_app_t kOtbnAppMldsa87 = OTBN_APP_T_INIT(run_mldsa87);
  HARDENED_TRY(otbn_load_app(kOtbnAppMldsa87));

  // Write the deterministic mode flag to DMEM.
  uint32_t mode = kMldsa87KeygenDetMode;
  const otbn_addr_t kOtbnMode = OTBN_ADDR_T_INIT(run_mldsa87, mldsa87_mode);
  HARDENED_TRY(otbn_dmem_write_public(1, &mode, kOtbnMode));

  // Write both shares of the seed to DMEM.
  const otbn_addr_t kOtbnXi =
      OTBN_ADDR_T_INIT(run_mldsa87, mldsa87_keygen_xi_share0);
  HARDENED_TRY(otbn_dmem_write(xi->keyblob_length / sizeof(uint32_t),
                               xi->keyblob, kOtbnXi));

  return otbn_execute();
}

status_t mldsa87_keygen_internal_finalize(otcrypto_unblinded_key_t *public_key,
                                          otcrypto_blinded_key_t *secret_key) {
  // Stall until the OTBN finishes.
  HARDENED_TRY(otbn_busy_wait_for_done());

  // Read out public and secret key.
  const otbn_addr_t kOtbnPk = OTBN_ADDR_T_INIT(run_mldsa87, mldsa87_pk_rho);
  HARDENED_TRY(otbn_dmem_read(public_key->key_length / sizeof(uint32_t),
                              kOtbnPk, public_key->key));
  const otbn_addr_t kOtbnSk = OTBN_ADDR_T_INIT(run_mldsa87, mldsa87_sk_rho);
  HARDENED_TRY(otbn_dmem_read(secret_key->keyblob_length / sizeof(uint32_t),
                              kOtbnSk, secret_key->keyblob));

  return OTCRYPTO_OK;
}

status_t mldsa87_sign_internal_start(const otcrypto_blinded_key_t *secret_key,
                                     const otcrypto_hash_digest_t *mu,
                                     uint32_t mode) {
  // Load the ML-DSA-87 app and write the inputs.
  const otbn_app_t kOtbnAppMldsa87 = OTBN_APP_T_INIT(run_mldsa87);
  HARDENED_TRY(otbn_load_app(kOtbnAppMldsa87));

  const otbn_addr_t kOtbnMode = OTBN_ADDR_T_INIT(run_mldsa87, mldsa87_mode);
  HARDENED_TRY(otbn_dmem_write_public(1, &mode, kOtbnMode));

  const otbn_addr_t kOtbnSk = OTBN_ADDR_T_INIT(run_mldsa87, mldsa87_sk_rho);
  HARDENED_TRY(otbn_dmem_write(secret_key->keyblob_length / sizeof(uint32_t),
                               secret_key->keyblob, kOtbnSk));

  const otbn_addr_t kOtbnMu = OTBN_ADDR_T_INIT(run_mldsa87, mldsa87_mu);
  HARDENED_TRY(otbn_dmem_write_public(mu->len, mu->data, kOtbnMu));

  return otbn_execute();
}

status_t mldsa87_sign_internal_finalize(otcrypto_word32_buf_t *signature,
                                        mldsa_sign_redundancy_t redundancy) {
  // Stall until the OTBN finishes.
  HARDENED_TRY(otbn_busy_wait_for_done());

  // Read back the signature.
  HARDENED_TRY(read_signature(signature->data));

  // Return if single-sign redundancy is selected.
  if (launder32(redundancy) == kMldsa87SingleSign) {
    HARDENED_CHECK_EQ(redundancy, kMldsa87SingleSign);
    return OTCRYPTO_OK;
  }
  HARDENED_CHECK_EQ(redundancy, kMldsa87DoubleSign);

  /*
   * To thwart FI attacks, we execute a second sign operation in abridged mode
   * without clearing the secret key, nonce KAPPA, RND and RHO_PRIME. After
   * the completion of the second sign the entire DMEM is wiped.
   */

  uint32_t mode = kMldsa87SignAbridgedMode;
  const otbn_addr_t kOtbnMode = OTBN_ADDR_T_INIT(run_mldsa87, mldsa87_mode);
  HARDENED_TRY(otbn_dmem_write_public(1, &mode, kOtbnMode));

  // Buffer for the second signature value.
  uint32_t sig_cmp_data[kMldsa87SigWords];

  // Execute the second abridged sign and wait for its completion.
  HARDENED_TRY(otbn_execute());
  HARDENED_TRY(otbn_busy_wait_for_done());

  // Read back the second signature.
  HARDENED_TRY(read_signature(sig_cmp_data));

  // Make sure both signature values are equal.
  if (hardened_memeq(signature->data, sig_cmp_data, kMldsa87SigWords) !=
      kHardenedBoolTrue) {
    HARDENED_TRAP();
  }
  HARDENED_CHECK_EQ(
      hardened_memeq(signature->data, sig_cmp_data, kMldsa87SigWords),
      kHardenedBoolTrue);

  return OTCRYPTO_OK;
}

status_t mldsa87_verify_internal_start(
    const otcrypto_unblinded_key_t *public_key,
    const otcrypto_const_word32_buf_t *signature,
    const otcrypto_hash_digest_t *mu) {
  // Load the ML-DSA-87 app, select the verification mode and write the
  // inputs.
  const otbn_app_t kOtbnAppMldsa87 = OTBN_APP_T_INIT(run_mldsa87);
  HARDENED_TRY(otbn_load_app(kOtbnAppMldsa87));

  uint32_t mode = kMldsa87VerifyMode;
  const otbn_addr_t kOtbnMode = OTBN_ADDR_T_INIT(run_mldsa87, mldsa87_mode);
  HARDENED_TRY(otbn_dmem_write_public(1, &mode, kOtbnMode));

  const otbn_addr_t kOtbnPk = OTBN_ADDR_T_INIT(run_mldsa87, mldsa87_pk_rho);
  HARDENED_TRY(otbn_dmem_write_public(public_key->key_length / sizeof(uint32_t),
                                      public_key->key, kOtbnPk));

  const otbn_addr_t kOtbnSig =
      OTBN_ADDR_T_INIT(run_mldsa87, mldsa87_sig_c_tilde);
  HARDENED_TRY(
      otbn_dmem_write_public(signature->len, signature->data, kOtbnSig));

  const otbn_addr_t kOtbnMu = OTBN_ADDR_T_INIT(run_mldsa87, mldsa87_mu);
  HARDENED_TRY(otbn_dmem_write_public(mu->len, mu->data, kOtbnMu));

  return otbn_execute();
}

status_t mldsa87_verify_internal_finalize(
    const otcrypto_const_word32_buf_t *signature,
    mldsa_verify_redundancy_t redundancy, hardened_bool_t *result) {
  // Stall until the OTBN finishes.
  HARDENED_TRY(otbn_busy_wait_for_done());

  *result = kHardenedBoolFalse;

  // Read back the status flag and c_tilde_prime.
  uint32_t c_tilde_prime[kMldsa87CTildePrimeWords];
  HARDENED_TRY(read_verify_result(c_tilde_prime));

  // Skip the second verification if single-verify redundancy is selected.
  if (launder32(redundancy) == kMldsa87SingleVerify) {
    HARDENED_CHECK_EQ(redundancy, kMldsa87SingleVerify);
  } else {
    HARDENED_CHECK_EQ(redundancy, kMldsa87DoubleVerify);

    /*
     * To thwart FI attacks, we execute a second verify operation. The public
     * key and mu are still in DMEM, but the decoding of the signature
     * overwrites Z, hence the signature needs to be written again. After the
     * completion of the second verify the entire DMEM is wiped.
     */

    uint32_t mode = kMldsa87VerifyMode;
    const otbn_addr_t kOtbnMode = OTBN_ADDR_T_INIT(run_mldsa87, mldsa87_mode);
    HARDENED_TRY(otbn_dmem_write_public(1, &mode, kOtbnMode));

    const otbn_addr_t kOtbnSig =
        OTBN_ADDR_T_INIT(run_mldsa87, mldsa87_sig_c_tilde);
    HARDENED_TRY(
        otbn_dmem_write_public(signature->len, signature->data, kOtbnSig));

    // Buffer for the second c_tilde_prime value.
    uint32_t c_tilde_prime_cmp[kMldsa87CTildePrimeWords];

    // Execute the second verify and wait for its completion.
    HARDENED_TRY(otbn_execute());
    HARDENED_TRY(otbn_busy_wait_for_done());

    // Read back the second status flag and c_tilde_prime.
    HARDENED_TRY(read_verify_result(c_tilde_prime_cmp));

    // Make sure both c_tilde_prime values are equal.
    if (hardened_memeq(c_tilde_prime, c_tilde_prime_cmp,
                       kMldsa87CTildePrimeWords) != kHardenedBoolTrue) {
      HARDENED_TRAP();
    }
    HARDENED_CHECK_EQ(hardened_memeq(c_tilde_prime, c_tilde_prime_cmp,
                                     kMldsa87CTildePrimeWords),
                      kHardenedBoolTrue);
  }

  // Compare c_tilde_prime against the signature.
  *result =
      hardened_memeq(signature->data, c_tilde_prime, kMldsa87CTildePrimeWords);

  return OTCRYPTO_OK;
}
