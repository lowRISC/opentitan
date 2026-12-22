// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_LIB_CRYPTO_IMPL_KATS_H_
#define OPENTITAN_SW_DEVICE_LIB_CRYPTO_IMPL_KATS_H_

#include "sw/device/lib/crypto/impl/status.h"
#include "sw/device/lib/crypto/include/datatypes.h"

#ifdef __cplusplus
extern "C" {
#endif  // __cplusplus

typedef enum {
  kTestHashSha256Bit = 0,
  kTestHmacSha256Bit,
  kTestHashSha512Bit,
  kTestHmacSha512Bit,
  kTestRngBit,
  kTestP256BasePointMulBit,
  kTestP256PointOnCurveBit,
  kTestP256SignBit,
  kTestP256VerifyBit,
  kTestRsa2048VerifyBit,
  kTestP384SignBit,
  kTestP384VerifyBit,
  kTestP384BasePointMulBit,
  kTestP384PointOnCurveBit,
  kTestAesGcm256EncryptBit,
  kTestAesGcm256DecryptBit,
  kTestAesEcb256DecryptBit,
  kTestAesKwp256WrapBit,
  kTestAesKwp256UnwrapBit,
  kTestRsa4096VerifyBit,
  kTestRsa4096SignBit,
  kTestShake256Bit,
  kTestKmac256Bit,
  kTestEd25519SignBit,
  kTestEd25519VerifyBit,
  kTestKdfCtrHmacBit,
  kTestKmacKdfBit,
  kTestP256EcdhBit,
  kTestP384EcdhBit,
  // Last entry used for mask calculation
  kTestLastBit,
} kat_bits_t;

#define _FLAG(flag) (1UL << kTest##flag##Bit)

/**
 * Define bit flags for Known-Answer Tests.
 */
#define OTCRYPTO_KAT_HASH_SHA256 _FLAG(HashSha256)
#define OTCRYPTO_KAT_HMAC_SHA256 _FLAG(HmacSha256)
#define OTCRYPTO_KAT_HASH_SHA512 _FLAG(HashSha512)
#define OTCRYPTO_KAT_HMAC_SHA512 _FLAG(HmacSha512)
#define OTCRYPTO_KAT_RNG _FLAG(Rng)
#define OTCRYPTO_KAT_P256_BASE_POINT_MUL _FLAG(P256BasePointMul)
#define OTCRYPTO_KAT_P256_POINT_ON_CURVE _FLAG(P256PointOnCurve)
#define OTCRYPTO_KAT_P256_SIGN _FLAG(P256Sign)
#define OTCRYPTO_KAT_P256_VERIFY _FLAG(P256Verify)
#define OTCRYPTO_KAT_RSA2048_VERIFY _FLAG(Rsa2048Verify)
#define OTCRYPTO_KAT_RSA4096_VERIFY _FLAG(Rsa4096Verify)
#define OTCRYPTO_KAT_RSA4096_SIGN _FLAG(Rsa4096Sign)
#define OTCRYPTO_KAT_P384_BASE_POINT_MUL _FLAG(P384BasePointMul)
#define OTCRYPTO_KAT_P384_POINT_ON_CURVE _FLAG(P384PointOnCurve)
#define OTCRYPTO_KAT_P384_SIGN _FLAG(P384Sign)
#define OTCRYPTO_KAT_P384_VERIFY _FLAG(P384Verify)
#define OTCRYPTO_KAT_AES_GCM_256_ENCRYPT _FLAG(AesGcm256Encrypt)
#define OTCRYPTO_KAT_AES_GCM_256_DECRYPT _FLAG(AesGcm256Decrypt)
#define OTCRYPTO_KAT_AES_ECB_256_DECRYPT _FLAG(AesEcb256Decrypt)
#define OTCRYPTO_KAT_AES_KWP_256_WRAP _FLAG(AesKwp256Wrap)
#define OTCRYPTO_KAT_AES_KWP_256_UNWRAP _FLAG(AesKwp256Unwrap)
#define OTCRYPTO_KAT_SHAKE_256 _FLAG(Shake256)
#define OTCRYPTO_KAT_KMAC_256 _FLAG(Kmac256)
#define OTCRYPTO_KAT_ED25519_SIGN _FLAG(Ed25519Sign)
#define OTCRYPTO_KAT_ED25519_VERIFY _FLAG(Ed25519Verify)
#define OTCRYPTO_KAT_KDF_CTR_HMAC _FLAG(KdfCtrHmac)
#define OTCRYPTO_KAT_KMAC_KDF _FLAG(KmacKdf)
#define OTCRYPTO_KAT_P256_ECDH _FLAG(P256Ecdh)
#define OTCRYPTO_KAT_P384_ECDH _FLAG(P384Ecdh)

typedef struct {
  uint64_t flags;
} kat_id_t;

#define OTCRYPTO_KAT_FLAGS(_flags) ((kat_id_t){.flags = _flags})

#define OTCRYPTO_KAT_ALL_TESTS OTCRYPTO_KAT_FLAGS(((1UL << kTestLastBit) - 1))

/**
 * @brief Run Known-Answer Test (KAT) for the requested algorithms
 *
 * @param tests_to_run bit mask with tests to run
 * @return OK if the requested KATs passed.
 */
typedef otcrypto_status_t (*kat_fn_t)(void);

otcrypto_status_t kat_sha256_hash(void);
otcrypto_status_t kat_sha256_hmac(void);
otcrypto_status_t kat_sha512_hash(void);
otcrypto_status_t kat_sha512_hmac(void);
otcrypto_status_t kat_rng(void);
otcrypto_status_t kat_p256_base_point_mul(void);
otcrypto_status_t kat_p256_point_on_curve(void);
otcrypto_status_t kat_p256_sign(void);
otcrypto_status_t kat_p256_verify(void);
otcrypto_status_t kat_rsa2048_verify(void);
otcrypto_status_t kat_p384_sign(void);
otcrypto_status_t kat_p384_verify(void);
otcrypto_status_t kat_p384_base_point_mul(void);
otcrypto_status_t kat_p384_point_on_curve(void);
otcrypto_status_t kat_aes_gcm_256_encrypt(void);
otcrypto_status_t kat_aes_gcm_256_decrypt(void);
otcrypto_status_t kat_aes_ecb_256_decrypt(void);
otcrypto_status_t kat_aes_kwp_256_wrap(void);
otcrypto_status_t kat_aes_kwp_256_unwrap(void);
otcrypto_status_t kat_rsa4096_verify(void);
otcrypto_status_t kat_rsa4096_sign(void);
otcrypto_status_t kat_shake_256(void);
otcrypto_status_t kat_kmac_256(void);
otcrypto_status_t kat_ed25519_sign(void);
otcrypto_status_t kat_ed25519_verify(void);
otcrypto_status_t kat_kdf_ctr_hmac(void);
otcrypto_status_t kat_kmac_kdf(void);
otcrypto_status_t kat_p256_ecdh(void);
otcrypto_status_t kat_p384_ecdh(void);

#define OTCRYPTO_KAT_FN_kTestHashSha256Bit kat_sha256_hash
#define OTCRYPTO_KAT_FN_kTestHmacSha256Bit kat_sha256_hmac
#define OTCRYPTO_KAT_FN_kTestHashSha512Bit kat_sha512_hash
#define OTCRYPTO_KAT_FN_kTestHmacSha512Bit kat_sha512_hmac
#define OTCRYPTO_KAT_FN_kTestRngBit kat_rng
#define OTCRYPTO_KAT_FN_kTestP256BasePointMulBit kat_p256_base_point_mul
#define OTCRYPTO_KAT_FN_kTestP256PointOnCurveBit kat_p256_point_on_curve
#define OTCRYPTO_KAT_FN_kTestP256SignBit kat_p256_sign
#define OTCRYPTO_KAT_FN_kTestP256VerifyBit kat_p256_verify
#define OTCRYPTO_KAT_FN_kTestRsa2048VerifyBit kat_rsa2048_verify
#define OTCRYPTO_KAT_FN_kTestP384SignBit kat_p384_sign
#define OTCRYPTO_KAT_FN_kTestP384VerifyBit kat_p384_verify
#define OTCRYPTO_KAT_FN_kTestP384BasePointMulBit kat_p384_base_point_mul
#define OTCRYPTO_KAT_FN_kTestP384PointOnCurveBit kat_p384_point_on_curve
#define OTCRYPTO_KAT_FN_kTestAesGcm256EncryptBit kat_aes_gcm_256_encrypt
#define OTCRYPTO_KAT_FN_kTestAesGcm256DecryptBit kat_aes_gcm_256_decrypt
#define OTCRYPTO_KAT_FN_kTestAesEcb256DecryptBit kat_aes_ecb_256_decrypt
#define OTCRYPTO_KAT_FN_kTestAesKwp256WrapBit kat_aes_kwp_256_wrap
#define OTCRYPTO_KAT_FN_kTestAesKwp256UnwrapBit kat_aes_kwp_256_unwrap
#define OTCRYPTO_KAT_FN_kTestRsa4096VerifyBit kat_rsa4096_verify
#define OTCRYPTO_KAT_FN_kTestRsa4096SignBit kat_rsa4096_sign
#define OTCRYPTO_KAT_FN_kTestShake256Bit kat_shake_256
#define OTCRYPTO_KAT_FN_kTestKmac256Bit kat_kmac_256
#define OTCRYPTO_KAT_FN_kTestEd25519SignBit kat_ed25519_sign
#define OTCRYPTO_KAT_FN_kTestEd25519VerifyBit kat_ed25519_verify
#define OTCRYPTO_KAT_FN_kTestKdfCtrHmacBit kat_kdf_ctr_hmac
#define OTCRYPTO_KAT_FN_kTestKmacKdfBit kat_kmac_kdf
#define OTCRYPTO_KAT_FN_kTestP256EcdhBit kat_p256_ecdh
#define OTCRYPTO_KAT_FN_kTestP384EcdhBit kat_p384_ecdh
#define OTCRYPTO_KAT_FN(kat_bit) OTCRYPTO_KAT_FN_##kat_bit

otcrypto_status_t run_kats(kat_id_t tests_to_run);

#ifdef __cplusplus
}  // extern "C"
#endif  // __cplusplus

#endif  // OPENTITAN_SW_DEVICE_LIB_CRYPTO_IMPL_KATS_H_
