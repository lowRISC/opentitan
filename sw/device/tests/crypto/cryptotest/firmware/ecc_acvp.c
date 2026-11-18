// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/tests/crypto/cryptotest/firmware/ecc_acvp.h"

#include "sw/device/lib/base/hardened_memory.h"
#include "sw/device/lib/base/memory.h"
#include "sw/device/lib/crypto/include/cmvp.h"
#include "sw/device/lib/crypto/include/cryptolib_build_info.h"
#include "sw/device/lib/crypto/include/datatypes.h"
#include "sw/device/lib/crypto/include/ecc_curve25519.h"
#include "sw/device/lib/crypto/include/ecc_p256.h"
#include "sw/device/lib/crypto/include/ecc_p384.h"
#include "sw/device/lib/crypto/include/integrity.h"
#include "sw/device/lib/crypto/include/key_transport.h"
#include "sw/device/lib/runtime/log.h"
#include "sw/device/lib/testing/test_framework/ujson_ottf.h"
#include "sw/device/lib/ujson/ujson.h"
#include "sw/device/tests/crypto/cryptotest/json/ecc_acvp_commands.h"

enum {
  kEccAcvpMaxFieldBytes = ECC_ACVP_CMD_MAX_FIELD_BYTES,
  kEccAcvpMaxFieldWords = kEccAcvpMaxFieldBytes / sizeof(uint32_t),
  // A masked private key share carries 64 extra bits.
  kEccAcvpMaxMaskedShareWords = kEccAcvpMaxFieldWords + 2,
  kEd25519PointBytes = 32,
  kEd25519PointWords = kEd25519PointBytes / sizeof(uint32_t),
};

/**
 * Per-curve parameters for the NIST curves.
 */
typedef struct ecc_acvp_nist_curve {
  // Bytes in a field element / scalar.
  size_t field_bytes;
  // Key modes for ECDH and ECDSA keys on this curve.
  otcrypto_key_mode_t ecdh_mode;
  otcrypto_key_mode_t ecdsa_mode;
} ecc_acvp_nist_curve_t;

static const ecc_acvp_nist_curve_t kP256 = {
    .field_bytes = 32,
    .ecdh_mode = kOtcryptoKeyModeEcdhP256,
    .ecdsa_mode = kOtcryptoKeyModeEcdsaP256,
};

static const ecc_acvp_nist_curve_t kP384 = {
    .field_bytes = 48,
    .ecdh_mode = kOtcryptoKeyModeEcdhP384,
    .ecdsa_mode = kOtcryptoKeyModeEcdsaP384,
};

static status_t nist_curve_get(cryptotest_ecc_acvp_curve_t curve,
                               const ecc_acvp_nist_curve_t **out) {
  switch (curve) {
    case kCryptotestEccAcvpCurveP256:
      *out = &kP256;
      return OK_STATUS();
    case kCryptotestEccAcvpCurveP384:
      *out = &kP384;
      return OK_STATUS();
    default:
      LOG_ERROR("Unsupported curve for this operation: %d", curve);
      return INVALID_ARGUMENT();
  }
}

static uint32_t cmvp_indicator_read(void) {
  otcrypto_cmvp_service_indicator_t indicator = kOtcryptoCmvpNoService;
  if (otcrypto_cmvp_service_indicator(&indicator).value !=
      kOtcryptoStatusValueOk) {
    return UINT32_MAX;
  }
  return (uint32_t)indicator;
}

/**
 * Loads a little-endian integer of `len` bytes into a zero-padded buffer of
 * `field_bytes` bytes.
 *
 * Returns false (without failing) if the integer does not fit, i.e. any byte
 * at index >= `field_bytes` is non-zero. Such a value cannot be a valid
 * coordinate or scalar for the curve.
 */
static bool load_le(uint32_t *dst, size_t field_bytes, const uint8_t *src,
                    size_t len) {
  memset(dst, 0, field_bytes);
  for (size_t i = field_bytes; i < len; i++) {
    if (src[i] != 0) {
      return false;
    }
  }
  memcpy(dst, src, len < field_bytes ? len : field_bytes);
  return true;
}

/**
 * Computes the ECDH shared secret z (x-coordinate of d * Q) on the device.
 *
 * @param curve Curve parameters.
 * @param private_key ECDH private key (already constructed).
 * @param qx Peer public key x (little-endian words, field_bytes long).
 * @param qy Peer public key y (little-endian words, field_bytes long).
 * @param[out] z Shared secret x-coordinate (field_bytes long).
 * @param[out] ok False if the cryptolib rejected the inputs.
 * @param[out] indicator CMVP indicator read right after the ECDH call.
 */
static status_t ecdh_compute_z(const ecc_acvp_nist_curve_t *curve,
                               const otcrypto_blinded_key_t *private_key,
                               const uint32_t *qx, const uint32_t *qy,
                               uint32_t *z, bool *ok, uint32_t *indicator) {
  size_t field_words = curve->field_bytes / sizeof(uint32_t);
  *ok = false;
  memset(z, 0, curve->field_bytes);

  uint32_t public_key_buf[2 * kEccAcvpMaxFieldWords];
  otcrypto_unblinded_key_t public_key = {
      .key_mode = curve->ecdh_mode,
      .key_length = 2 * curve->field_bytes,
      .key = public_key_buf,
  };
  otcrypto_const_word32_buf_t x =
      OTCRYPTO_MAKE_BUF(otcrypto_const_word32_buf_t, qx, field_words);
  otcrypto_const_word32_buf_t y =
      OTCRYPTO_MAKE_BUF(otcrypto_const_word32_buf_t, qy, field_words);
  otcrypto_status_t pub_status =
      curve == &kP256 ? otcrypto_ecc_p256_public_key_import(x, y, &public_key)
                      : otcrypto_ecc_p384_public_key_import(x, y, &public_key);
  if (pub_status.value == kOtcryptoStatusValueBadArgs) {
    *indicator = cmvp_indicator_read();
    return OK_STATUS();
  }
  TRY(pub_status);

  // The shared secret is the affine point (x || y) in Boolean shares.
  size_t point_words = 2 * field_words;
  uint32_t shared_secretblob[2 * 2 * kEccAcvpMaxFieldWords];
  memset(shared_secretblob, 0, sizeof(shared_secretblob));
  otcrypto_blinded_key_t shared_secret = {
      .config =
          {
              .version = otcrypto_lib_version(),
              .key_mode = kOtcryptoKeyModeAesCtr,
              .key_length = 2 * curve->field_bytes,
              .hw_backed = kHardenedBoolFalse,
              .exportable = kHardenedBoolTrue,
              .security_level = kOtcryptoKeySecurityLevelLow,
          },
      .keyblob_length = 2 * point_words * sizeof(uint32_t),
      .keyblob = shared_secretblob,
  };

  otcrypto_status_t status =
      curve == &kP256
          ? otcrypto_ecdh_p256(private_key, &public_key, &shared_secret)
          : otcrypto_ecdh_p384(private_key, &public_key, &shared_secret);
  *indicator = cmvp_indicator_read();
  if (status.value == kOtcryptoStatusValueBadArgs) {
    // The peer public key failed validation inside the cryptolib.
    return OK_STATUS();
  }
  TRY(status);

  uint32_t share0[2 * kEccAcvpMaxFieldWords];
  uint32_t share1[2 * kEccAcvpMaxFieldWords];
  otcrypto_word32_buf_t share0_buf =
      OTCRYPTO_MAKE_BUF(otcrypto_word32_buf_t, share0, point_words);
  otcrypto_word32_buf_t share1_buf =
      OTCRYPTO_MAKE_BUF(otcrypto_word32_buf_t, share1, point_words);
  TRY(otcrypto_export_blinded_key(&shared_secret, &share0_buf, &share1_buf));
  uint32_t point[2 * kEccAcvpMaxFieldWords];
  TRY(hardened_xor(share0, share1, point_words, point));

  // z is the x-coordinate of the shared point (SP 800-56Ar3 5.7.1.2).
  memcpy(z, point, curve->field_bytes);
  hardened_memshred(point, point_words);
  hardened_memshred(share0, point_words);
  hardened_memshred(share1, point_words);
  *ok = true;
  return OK_STATUS();
}

/**
 * KAS-ECC-SSC AFT: generate the IUT ephemeral key pair on the device, compute
 * z against the server's ephemeral public key and return both.
 */
static status_t handle_kas_ssc_aft(ujson_t *uj) {
  cryptotest_ecc_acvp_curve_t uj_curve;
  cryptotest_ecc_acvp_point_t uj_server;
  TRY(ujson_deserialize_cryptotest_ecc_acvp_curve_t(uj, &uj_curve));
  TRY(ujson_deserialize_cryptotest_ecc_acvp_point_t(uj, &uj_server));

  const ecc_acvp_nist_curve_t *curve;
  TRY(nist_curve_get(uj_curve, &curve));
  size_t field_words = curve->field_bytes / sizeof(uint32_t);

  cryptotest_ecc_acvp_kas_aft_resp_t uj_output;
  memset(&uj_output, 0, sizeof(uj_output));

  uint32_t qx[kEccAcvpMaxFieldWords];
  uint32_t qy[kEccAcvpMaxFieldWords];
  if (!load_le(qx, curve->field_bytes, uj_server.x, uj_server.x_len) ||
      !load_le(qy, curve->field_bytes, uj_server.y, uj_server.y_len)) {
    // Not representable as a field element: cannot be a valid public key.
    RESP_OK(ujson_serialize_cryptotest_ecc_acvp_kas_aft_resp_t, uj, &uj_output);
    return OK_STATUS();
  }

  // Generate the IUT ephemeral key pair (SP 800-56Ar3 5.6.1.2, with PCT).
  uint32_t private_keyblob[2 * kEccAcvpMaxMaskedShareWords];
  otcrypto_blinded_key_t private_key = {
      .config =
          {
              .version = otcrypto_lib_version(),
              .key_mode = curve->ecdh_mode,
              .key_length = curve->field_bytes,
              .hw_backed = kHardenedBoolFalse,
              .exportable = kHardenedBoolFalse,
              .security_level = kOtcryptoKeySecurityLevelLow,
          },
      .keyblob_length = 2 * (field_words + 2) * sizeof(uint32_t),
      .keyblob = private_keyblob,
  };
  uint32_t iut_public_buf[2 * kEccAcvpMaxFieldWords];
  otcrypto_unblinded_key_t iut_public = {
      .key_mode = curve->ecdh_mode,
      .key_length = 2 * curve->field_bytes,
      .key = iut_public_buf,
  };
  if (curve == &kP256) {
    TRY(otcrypto_ecdh_p256_keygen(&private_key, &iut_public));
  } else {
    TRY(otcrypto_ecdh_p384_keygen(&private_key, &iut_public));
  }

  uint32_t z[kEccAcvpMaxFieldWords];
  bool ok;
  TRY(ecdh_compute_z(curve, &private_key, qx, qy, z, &ok,
                     &uj_output.cmvp_indicator));
  hardened_memshred(private_keyblob, ARRAYSIZE(private_keyblob));

  uj_output.ok = ok;
  // The unblinded public key is laid out as x || y.
  memcpy(uj_output.qx, iut_public_buf, curve->field_bytes);
  uj_output.qx_len = curve->field_bytes;
  memcpy(uj_output.qy, iut_public_buf + field_words, curve->field_bytes);
  uj_output.qy_len = curve->field_bytes;
  if (ok) {
    memcpy(uj_output.z, z, curve->field_bytes);
    uj_output.z_len = curve->field_bytes;
  }
  hardened_memshred(z, field_words);
  RESP_OK(ujson_serialize_cryptotest_ecc_acvp_kas_aft_resp_t, uj, &uj_output);
  return OK_STATUS();
}

/**
 * KAS-ECC-SSC VAL: recompute z from the supplied IUT ephemeral private key and
 * the server's ephemeral public key, then compare it with the supplied z.
 */
static status_t handle_kas_ssc_val(ujson_t *uj) {
  cryptotest_ecc_acvp_curve_t uj_curve;
  cryptotest_ecc_acvp_point_t uj_server;
  cryptotest_ecc_acvp_scalar_t uj_d;
  cryptotest_ecc_acvp_scalar_t uj_z;
  TRY(ujson_deserialize_cryptotest_ecc_acvp_curve_t(uj, &uj_curve));
  TRY(ujson_deserialize_cryptotest_ecc_acvp_point_t(uj, &uj_server));
  TRY(ujson_deserialize_cryptotest_ecc_acvp_scalar_t(uj, &uj_d));
  TRY(ujson_deserialize_cryptotest_ecc_acvp_scalar_t(uj, &uj_z));

  const ecc_acvp_nist_curve_t *curve;
  TRY(nist_curve_get(uj_curve, &curve));
  size_t field_words = curve->field_bytes / sizeof(uint32_t);
  size_t share_words = field_words + 2;

  cryptotest_ecc_acvp_result_t uj_output = {
      .test_passed = false,
      .cmvp_indicator = kOtcryptoCmvpNoService,
  };

  uint32_t qx[kEccAcvpMaxFieldWords];
  uint32_t qy[kEccAcvpMaxFieldWords];
  uint32_t expected_z[kEccAcvpMaxFieldWords];
  uint32_t share0_data[kEccAcvpMaxMaskedShareWords] = {0};
  uint32_t share1_data[kEccAcvpMaxMaskedShareWords] = {0};
  if (!load_le(qx, curve->field_bytes, uj_server.x, uj_server.x_len) ||
      !load_le(qy, curve->field_bytes, uj_server.y, uj_server.y_len) ||
      !load_le(expected_z, curve->field_bytes, uj_z.value, uj_z.value_len) ||
      !load_le(share0_data, curve->field_bytes, uj_d.value, uj_d.value_len)) {
    RESP_OK(ujson_serialize_cryptotest_ecc_acvp_result_t, uj, &uj_output);
    return OK_STATUS();
  }

  // Import d as the share pair (d, 0).
  uint32_t private_keyblob[2 * kEccAcvpMaxMaskedShareWords];
  otcrypto_blinded_key_t private_key = {
      .config =
          {
              .version = otcrypto_lib_version(),
              .key_mode = curve->ecdh_mode,
              .key_length = curve->field_bytes,
              .hw_backed = kHardenedBoolFalse,
              .exportable = kHardenedBoolFalse,
              .security_level = kOtcryptoKeySecurityLevelLow,
          },
      .keyblob_length = 2 * share_words * sizeof(uint32_t),
      .keyblob = private_keyblob,
  };
  otcrypto_const_word32_buf_t share0 =
      OTCRYPTO_MAKE_BUF(otcrypto_const_word32_buf_t, share0_data, share_words);
  otcrypto_const_word32_buf_t share1 =
      OTCRYPTO_MAKE_BUF(otcrypto_const_word32_buf_t, share1_data, share_words);
  otcrypto_status_t priv_status =
      curve == &kP256
          ? otcrypto_ecc_p256_private_key_import(share0, share1, &private_key)
          : otcrypto_ecc_p384_private_key_import(share0, share1, &private_key);
  hardened_memshred(share0_data, ARRAYSIZE(share0_data));
  if (priv_status.value == kOtcryptoStatusValueBadArgs) {
    RESP_OK(ujson_serialize_cryptotest_ecc_acvp_result_t, uj, &uj_output);
    return OK_STATUS();
  }
  TRY(priv_status);

  uint32_t z[kEccAcvpMaxFieldWords];
  bool ok;
  TRY(ecdh_compute_z(curve, &private_key, qx, qy, z, &ok,
                     &uj_output.cmvp_indicator));
  hardened_memshred(private_keyblob, ARRAYSIZE(private_keyblob));
  if (ok) {
    uj_output.test_passed =
        hardened_memeq(z, expected_z, field_words) == kHardenedBoolTrue;
  }
  hardened_memshred(z, field_words);
  RESP_OK(ujson_serialize_cryptotest_ecc_acvp_result_t, uj, &uj_output);
  return OK_STATUS();
}

/**
 * ECDSA keyVer: validate (Qx, Qy) with the cryptolib point-on-curve check,
 * which verifies 0 <= x, y < p and the curve equation in OTBN.
 */
static status_t handle_ecdsa_keyver(ujson_t *uj) {
  cryptotest_ecc_acvp_curve_t uj_curve;
  cryptotest_ecc_acvp_point_t uj_point;
  TRY(ujson_deserialize_cryptotest_ecc_acvp_curve_t(uj, &uj_curve));
  TRY(ujson_deserialize_cryptotest_ecc_acvp_point_t(uj, &uj_point));

  const ecc_acvp_nist_curve_t *curve;
  TRY(nist_curve_get(uj_curve, &curve));
  size_t field_words = curve->field_bytes / sizeof(uint32_t);

  cryptotest_ecc_acvp_result_t uj_output = {
      .test_passed = false,
      .cmvp_indicator = kOtcryptoCmvpNoService,
  };

  uint32_t point_buf[2 * kEccAcvpMaxFieldWords];
  if (!load_le(point_buf, curve->field_bytes, uj_point.x, uj_point.x_len) ||
      !load_le(point_buf + field_words, curve->field_bytes, uj_point.y,
               uj_point.y_len)) {
    // A coordinate >= 2^(8 * field_bytes) is necessarily out of range.
    RESP_OK(ujson_serialize_cryptotest_ecc_acvp_result_t, uj, &uj_output);
    return OK_STATUS();
  }
  otcrypto_unblinded_key_t point = {
      .key_mode = curve->ecdsa_mode,
      .key_length = 2 * curve->field_bytes,
      .key = point_buf,
  };
  point.checksum = otcrypto_integrity_unblinded_checksum(&point);

  hardened_bool_t on_curve = kHardenedBoolFalse;
  otcrypto_status_t status =
      curve == &kP256 ? otcrypto_ecc_p256_point_on_curve(&point, &on_curve)
                      : otcrypto_ecc_p384_point_on_curve(&point, &on_curve);
  uj_output.cmvp_indicator = cmvp_indicator_read();
  if (status.value != kOtcryptoStatusValueBadArgs) {
    TRY(status);
    uj_output.test_passed = on_curve == kHardenedBoolTrue;
  }
  RESP_OK(ujson_serialize_cryptotest_ecc_acvp_result_t, uj, &uj_output);
  return OK_STATUS();
}

/**
 * EdDSA keyVer: validate an encoded Ed25519 point with the cryptolib
 * point-on-curve check (RFC 8032 5.1.3 decoding in OTBN).
 */
static status_t handle_eddsa_keyver(ujson_t *uj) {
  cryptotest_ecc_acvp_curve_t uj_curve;
  cryptotest_ecc_acvp_point_t uj_point;
  TRY(ujson_deserialize_cryptotest_ecc_acvp_curve_t(uj, &uj_curve));
  TRY(ujson_deserialize_cryptotest_ecc_acvp_point_t(uj, &uj_point));
  if (uj_curve != kCryptotestEccAcvpCurveEd25519) {
    LOG_ERROR("EdDSA keyVer only supports Ed25519 (got %d)", uj_curve);
    return INVALID_ARGUMENT();
  }

  cryptotest_ecc_acvp_result_t uj_output = {
      .test_passed = false,
      .cmvp_indicator = kOtcryptoCmvpNoService,
  };
  if (uj_point.x_len != kEd25519PointBytes) {
    // An Ed25519 public key encoding is exactly 32 bytes.
    RESP_OK(ujson_serialize_cryptotest_ecc_acvp_result_t, uj, &uj_output);
    return OK_STATUS();
  }

  uint32_t point_buf[kEd25519PointWords];
  memcpy(point_buf, uj_point.x, kEd25519PointBytes);
  otcrypto_unblinded_key_t point = {
      .key_mode = kOtcryptoKeyModeEd25519,
      .key_length = kEd25519PointBytes,
      .key = point_buf,
  };
  point.checksum = otcrypto_integrity_unblinded_checksum(&point);

  hardened_bool_t on_curve = kHardenedBoolFalse;
  otcrypto_status_t status = otcrypto_ed25519_point_on_curve(&point, &on_curve);
  uj_output.cmvp_indicator = cmvp_indicator_read();
  if (status.value != kOtcryptoStatusValueBadArgs) {
    TRY(status);
    uj_output.test_passed = on_curve == kHardenedBoolTrue;
  }
  RESP_OK(ujson_serialize_cryptotest_ecc_acvp_result_t, uj, &uj_output);
  return OK_STATUS();
}

status_t handle_ecc_acvp(ujson_t *uj) {
  cryptotest_ecc_acvp_operation_t uj_op;
  TRY(ujson_deserialize_cryptotest_ecc_acvp_operation_t(uj, &uj_op));
  switch (uj_op) {
    case kCryptotestEccAcvpOperationKasSscAft:
      return handle_kas_ssc_aft(uj);
    case kCryptotestEccAcvpOperationKasSscVal:
      return handle_kas_ssc_val(uj);
    case kCryptotestEccAcvpOperationEcdsaKeyVer:
      return handle_ecdsa_keyver(uj);
    case kCryptotestEccAcvpOperationEddsaKeyVer:
      return handle_eddsa_keyver(uj);
    default:
      LOG_ERROR("Unrecognized ECC ACVP operation: %d", uj_op);
      return INVALID_ARGUMENT();
  }
}
