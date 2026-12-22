// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/lib/crypto/impl/kats.h"

#include "sw/device/lib/base/hardened_memory.h"
#include "sw/device/lib/crypto/drivers/aes.h"
#include "sw/device/lib/crypto/drivers/entropy.h"
#include "sw/device/lib/crypto/drivers/entropy_kat.h"
#include "sw/device/lib/crypto/impl/aes_kwp/aes_kwp.h"
#include "sw/device/lib/crypto/impl/hash.h"
#include "sw/device/lib/crypto/impl/keyblob.h"
#include "sw/device/lib/crypto/impl/state.h"
#include "sw/device/lib/crypto/impl/status.h"
#include "sw/device/lib/crypto/include/aes.h"
#include "sw/device/lib/crypto/include/aes_gcm.h"
#include "sw/device/lib/crypto/include/cryptolib_build_info.h"
#include "sw/device/lib/crypto/include/drbg.h"
#include "sw/device/lib/crypto/include/ecc_curve25519.h"
#include "sw/device/lib/crypto/include/ecc_p256.h"
#include "sw/device/lib/crypto/include/ecc_p384.h"
#include "sw/device/lib/crypto/include/hmac.h"
#include "sw/device/lib/crypto/include/integrity.h"
#include "sw/device/lib/crypto/include/kdf_ctr.h"
#include "sw/device/lib/crypto/include/kmac.h"
#include "sw/device/lib/crypto/include/kmac_kdf.h"
#include "sw/device/lib/crypto/include/rsa.h"
#include "sw/device/lib/crypto/include/sha2.h"
#include "sw/device/lib/crypto/include/sha3.h"

// We first provide all configs and test vectors
static const uint32_t kTestMask[] = {
    0x8cb847c3, 0xc6d34f36, 0x72edbf7b, 0x9bc0317f, 0x8f003c7f, 0x1d7ba049,
    0xfd463b63, 0xbb720c44, 0x784c215e, 0xeb101d65, 0x35beb911, 0xab481345,
    0xa7ebc3e3, 0x04b2a1b9, 0x764a9630, 0x78b8f9c5, 0x3f2a1d8e,
};

// FIPS 180-4 SHA Test Vectors for Hashing Byte-Oriented Messages SHA-256
// ShortMsg Len = 8 Msg = d3 MD =
// 28969cdfa74a12c82f3bad960b0b000aca2ac329deea5c2328ebc6f2ba9802c1
static const uint8_t sha256_in[] = {0xd3};

static const uint8_t sha256_ans[32] = {
    0x28, 0x96, 0x9c, 0xdf, 0xa7, 0x4a, 0x12, 0xc8, 0x2f, 0x3b, 0xad,
    0x96, 0x0b, 0x0b, 0x00, 0x0a, 0xca, 0x2a, 0xc3, 0x29, 0xde, 0xea,
    0x5c, 0x23, 0x28, 0xeb, 0xc6, 0xf2, 0xba, 0x98, 0x02, 0xc1};

// RFC 4231 Test case 3
// https://datatracker.ietf.org/doc/html/rfc4231#section-4.4
//    Key            aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
//                   aaaaaaaa                          (20 bytes)
//    Data =         dddddddddddddddddddddddddddddddd
//                   dddddddddddddddddddddddddddddddd
//                   dddddddddddddddddddddddddddddddd
//                   dddd                              (50 bytes)
//    HMAC-SHA-224 = 7fb3cb3588c6c1f6ffa9694d7d6ad264
//                   9365b0c1f65d69d1ec8333ea
//    HMAC-SHA-256 = 773ea91e36800e46854db8ebd09181a7
//                   2959098b3ef8c122d9635514ced565fe
//    HMAC-SHA-384 = 88062608d3e6ad8a0aa2ace014c8a86f
//                   0aa635d947ac9febe83ef4e55966144b
//                   2a5ab39dc13814b94e3ab6e101a34f27
//    HMAC-SHA-512 = fa73b0089d56a284efb0f0756c890be9
//                   b1b5dbdd8ee81a3655f83e33b2279d39
//                   bf3e848279a722c806b485a47e67c807
//                   b946a337bee8942674278859e13292fb

static const uint8_t hmac_sha256_ans[32] = {
    0x77, 0x3e, 0xa9, 0x1e, 0x36, 0x80, 0x0e, 0x46, 0x85, 0x4d, 0xb8,
    0xeb, 0xd0, 0x91, 0x81, 0xa7, 0x29, 0x59, 0x09, 0x8b, 0x3e, 0xf8,
    0xc1, 0x22, 0xd9, 0x63, 0x55, 0x14, 0xce, 0xd5, 0x65, 0xfe};

static const uint8_t hmac_sha512_ans[64] = {
    0xfa, 0x73, 0xb0, 0x08, 0x9d, 0x56, 0xa2, 0x84, 0xef, 0xb0, 0xf0,
    0x75, 0x6c, 0x89, 0x0b, 0xe9, 0xb1, 0xb5, 0xdb, 0xdd, 0x8e, 0xe8,
    0x1a, 0x36, 0x55, 0xf8, 0x3e, 0x33, 0xb2, 0x27, 0x9d, 0x39, 0xbf,
    0x3e, 0x84, 0x82, 0x79, 0xa7, 0x22, 0xc8, 0x06, 0xb4, 0x85, 0xa4,
    0x7e, 0x67, 0xc8, 0x07, 0xb9, 0x46, 0xa3, 0x37, 0xbe, 0xe8, 0x94,
    0x26, 0x74, 0x27, 0x88, 0x59, 0xe1, 0x32, 0x92, 0xfb};

static const uint8_t sha512_ans[64] = {
    0x38, 0x31, 0xa6, 0xa6, 0x15, 0x5e, 0x50, 0x9d, 0xee, 0x59, 0xa7,
    0xf4, 0x51, 0xeb, 0x35, 0x32, 0x4d, 0x8f, 0x8f, 0x2d, 0xf6, 0xe3,
    0x70, 0x88, 0x94, 0x74, 0x0f, 0x98, 0xfd, 0xee, 0x23, 0x88, 0x9f,
    0x4d, 0xe5, 0xad, 0xb0, 0xc5, 0x01, 0x0d, 0xfb, 0x55, 0x5c, 0xda,
    0x77, 0xc8, 0xab, 0x5d, 0xc9, 0x02, 0x09, 0x4c, 0x52, 0xde, 0x32,
    0x78, 0xf3, 0x5a, 0x75, 0xeb, 0xc2, 0x5f, 0x09, 0x3a};

// P-256,SHA-256 CAVP vector (186-4ecdsatestvectors/SigGen.txt)
// Msg =
// 5905238877c77421f73e43ee3da6f2d9e2ccad5fc942dcec0cbd25482935faaf416983fe165b1a045ee2bcd2e6dca3bdf46c4310a7461f9a37960ca672d3feb5473e253605fb1ddfd28065b53cb5858a8ad28175bf9bd386a5e471ea7a65c17cc934a9d791e91491eb3754d03799790fe2d308d16146d5c9b0d0debd97d79ce8
// Digest = 44acf6b7e36c1342c2c5897204fe09504e1e2efb1a900377dbc4e7a6a133ec56
// d = 519b423d715f8b581f4fa8ee59f4771a5b44c8130b4e3eacca54a56dda72b464
// Qx = 1ccbe91c075fc7f4f033bfa248db8fccd3565de94bbfb12f3c59ff46c271bf83
// Qy = ce4014c68811f9a21a1fdb2c0e6113e06db7ca93b7404e78dc7ccd5ca89a4ca9
// k = 94a1bbb14b906a61a280f245f9e93c7f3b4a6247824f5d33b9670787642a68de
// R = f3ac8061b514795b8843e3d6629527ed2afd6b1f6a555a7acabb5e6f79c8c2ac
// S = 8bf77819ca05a6b2786c76262bf7371cef97b218e96f175a3ccdda2acc058903

static const uint8_t p256_msg[128] = {
    0x59, 0x05, 0x23, 0x88, 0x77, 0xc7, 0x74, 0x21, 0xf7, 0x3e, 0x43, 0xee,
    0x3d, 0xa6, 0xf2, 0xd9, 0xe2, 0xcc, 0xad, 0x5f, 0xc9, 0x42, 0xdc, 0xec,
    0x0c, 0xbd, 0x25, 0x48, 0x29, 0x35, 0xfa, 0xaf, 0x41, 0x69, 0x83, 0xfe,
    0x16, 0x5b, 0x1a, 0x04, 0x5e, 0xe2, 0xbc, 0xd2, 0xe6, 0xdc, 0xa3, 0xbd,
    0xf4, 0x6c, 0x43, 0x10, 0xa7, 0x46, 0x1f, 0x9a, 0x37, 0x96, 0x0c, 0xa6,
    0x72, 0xd3, 0xfe, 0xb5, 0x47, 0x3e, 0x25, 0x36, 0x05, 0xfb, 0x1d, 0xdf,
    0xd2, 0x80, 0x65, 0xb5, 0x3c, 0xb5, 0x85, 0x8a, 0x8a, 0xd2, 0x81, 0x75,
    0xbf, 0x9b, 0xd3, 0x86, 0xa5, 0xe4, 0x71, 0xea, 0x7a, 0x65, 0xc1, 0x7c,
    0xc9, 0x34, 0xa9, 0xd7, 0x91, 0xe9, 0x14, 0x91, 0xeb, 0x37, 0x54, 0xd0,
    0x37, 0x99, 0x79, 0x0f, 0xe2, 0xd3, 0x08, 0xd1, 0x61, 0x46, 0xd5, 0xc9,
    0xb0, 0xd0, 0xde, 0xbd, 0x97, 0xd7, 0x9c, 0xe8};

static const uint8_t p256_d[32] = {
    0x64, 0xb4, 0x72, 0xda, 0x6d, 0xa5, 0x54, 0xca, 0xac, 0x3e, 0x4e,
    0x0b, 0x13, 0xc8, 0x44, 0x5b, 0x1a, 0x77, 0xf4, 0x59, 0xee, 0xa8,
    0x4f, 0x1f, 0x58, 0x8b, 0x5f, 0x71, 0x3d, 0x42, 0x9b, 0x51};

static const uint8_t p256_k[32] = {
    0xde, 0x68, 0x2a, 0x64, 0x87, 0x07, 0x67, 0xb9, 0x33, 0x5d, 0x4f,
    0x82, 0x47, 0x62, 0x4a, 0x3b, 0x7f, 0x3c, 0xe9, 0xf9, 0x45, 0xf2,
    0x80, 0xa2, 0x61, 0x6a, 0x90, 0x4b, 0xb1, 0xbb, 0xa1, 0x94};

static const uint8_t p256_Q[64] = {
    // Qx (Reversed)
    0x83, 0xbf, 0x71, 0xc2, 0x46, 0xff, 0x59, 0x3c, 0x2f, 0xb1, 0xbf, 0x4b,
    0xe9, 0x5d, 0x56, 0xd3, 0xcc, 0x8f, 0xdb, 0x48, 0xa2, 0xbf, 0x33, 0xf0,
    0xf4, 0xc7, 0x5f, 0x07, 0x1c, 0xe9, 0xcb, 0x1c,
    // Qy (Reversed)
    0xa9, 0x4c, 0x9a, 0xa8, 0x5c, 0xcd, 0x7c, 0xdc, 0x78, 0x4e, 0x40, 0xb7,
    0x93, 0xca, 0xb7, 0x6d, 0xe0, 0x13, 0x61, 0x0e, 0x2c, 0xdb, 0x1f, 0x1a,
    0xa2, 0xf9, 0x11, 0x88, 0xc6, 0x14, 0x40, 0xce};

static const uint8_t p256_sig[64] = {
    // R (Reversed)
    0xac, 0xc2, 0xc8, 0x79, 0x6f, 0x5e, 0xbb, 0xca, 0x7a, 0x5a, 0x55, 0x6a,
    0x1f, 0x6b, 0xfd, 0x2a, 0xed, 0x27, 0x95, 0x62, 0xd6, 0xe3, 0x43, 0x88,
    0x5b, 0x79, 0x14, 0xb5, 0x61, 0x80, 0xac, 0xf3,
    // S (Reversed)
    0x03, 0x89, 0x05, 0xcc, 0x2a, 0xda, 0xcd, 0x3c, 0x5a, 0x17, 0x6f, 0xe9,
    0x18, 0xb2, 0x97, 0xef, 0x1c, 0x37, 0xf7, 0x2b, 0x26, 0x76, 0x6c, 0x78,
    0xb2, 0xa6, 0x05, 0xca, 0x19, 0x78, 0xf7, 0x8b};

// P-384,SHA-384 CAVP vector (186-4ecdsatestvectors/SigGen.txt)
// Msg =
// 6b45d88037392e1371d9fd1cd174e9c1838d11c3d6133dc17e65fa0c485dcca9f52d41b60161246039e42ec784d49400bffdb51459f5de654091301a09378f93464d52118b48d44b30d781eb1dbed09da11fb4c818dbd442d161aba4b9edc79f05e4b7e401651395b53bd8b5bd3f2aaa6a00877fa9b45cadb8e648550b4c6cbe
// Digest =
// 31a452d6164d904bb5724c878280231eae705c29ce9d4bc7d58e020e1085f17eebcc1a38f0ed0bf2b344d81fbd896825
// d =
// 201b432d8df14324182d6261db3e4b3f46a8284482d52e370da41e6cbdf45ec2952f5db7ccbce3bc29449f4fb080ac97
// Qx =
// c2b47944fb5de342d03285880177ca5f7d0f2fcad7678cce4229d6e1932fcac11bfc3c3e97d942a3c56bf34123013dbf
// Qy =
// 37257906a8223866eda0743c519616a76a758ae58aee81c5fd35fbf3a855b7754a36d4a0672df95d6c44a81cf7620c2d
// k =
// dcedabf85978e090f733c6e16646fa34df9ded6e5ce28c6676a00f58a25283db8885e16ce5bf97f917c81e1f25c9c771
// R =
// 50835a9251bad008106177ef004b091a1e4235cd0da84fff54542b0ed755c1d6f251609d14ecf18f9e1ddfe69b946e32
// S =
// 0475f3d30c6463b646e8d3bf2455830314611cbde404be518b14464fdb195fdcc92eb222e61f426a4a592c00a6a89721

static const uint8_t p384_msg[128] = {
    0x6b, 0x45, 0xd8, 0x80, 0x37, 0x39, 0x2e, 0x13, 0x71, 0xd9, 0xfd, 0x1c,
    0xd1, 0x74, 0xe9, 0xc1, 0x83, 0x8d, 0x11, 0xc3, 0xd6, 0x13, 0x3d, 0xc1,
    0x7e, 0x65, 0xfa, 0x0c, 0x48, 0x5d, 0xcc, 0xa9, 0xf5, 0x2d, 0x41, 0xb6,
    0x01, 0x61, 0x24, 0x60, 0x39, 0xe4, 0x2e, 0xc7, 0x84, 0xd4, 0x94, 0x00,
    0xbf, 0xfd, 0xb5, 0x14, 0x59, 0xf5, 0xde, 0x65, 0x40, 0x91, 0x30, 0x1a,
    0x09, 0x37, 0x8f, 0x93, 0x46, 0x4d, 0x52, 0x11, 0x8b, 0x48, 0xd4, 0x4b,
    0x30, 0xd7, 0x81, 0xeb, 0x1d, 0xbe, 0xd0, 0x9d, 0xa1, 0x1f, 0xb4, 0xc8,
    0x18, 0xdb, 0xd4, 0x42, 0xd1, 0x61, 0xab, 0xa4, 0xb9, 0xed, 0xc7, 0x9f,
    0x05, 0xe4, 0xb7, 0xe4, 0x01, 0x65, 0x13, 0x95, 0xb5, 0x3b, 0xd8, 0xb5,
    0xbd, 0x3f, 0x2a, 0xaa, 0x6a, 0x00, 0x87, 0x7f, 0xa9, 0xb4, 0x5c, 0xad,
    0xb8, 0xe6, 0x48, 0x55, 0x0b, 0x4c, 0x6c, 0xbe};

static const uint8_t p384_d[48] = {
    0x97, 0xac, 0x80, 0xb0, 0x4f, 0x9f, 0x44, 0x29, 0xbc, 0xe3, 0xbc, 0xcc,
    0xb7, 0x5d, 0x2f, 0x95, 0xc2, 0x5e, 0xf4, 0xbd, 0x6c, 0x1e, 0xa4, 0x0d,
    0x37, 0x2e, 0xd5, 0x82, 0x44, 0x28, 0xa8, 0x46, 0x3f, 0x4b, 0x3e, 0xdb,
    0x61, 0x62, 0x2d, 0x18, 0x24, 0x43, 0xf1, 0x8d, 0x2d, 0x43, 0x1b, 0x20};

static const uint8_t p384_k[48] = {
    0x71, 0xc7, 0xc9, 0x25, 0x1f, 0x1e, 0xc8, 0x17, 0xf9, 0x97, 0xbf, 0xe5,
    0x6c, 0xe1, 0x85, 0x88, 0xdb, 0x83, 0x52, 0xa2, 0x58, 0x0f, 0xa0, 0x76,
    0x66, 0x8c, 0xe2, 0x5c, 0x6e, 0xed, 0x9d, 0xdf, 0x34, 0xfa, 0x46, 0x66,
    0xe1, 0xc6, 0x33, 0xf7, 0x90, 0xe0, 0x78, 0x59, 0xf8, 0xab, 0xed, 0xdc};

static const uint8_t p384_Q[96] = {
    // Qx (Reversed)
    0xbf, 0x3d, 0x01, 0x23, 0x41, 0xf3, 0x6b, 0xc5, 0xa3, 0x42, 0xd9, 0x97,
    0x3e, 0x3c, 0xfc, 0x1b, 0xc1, 0xca, 0x2f, 0x93, 0xe1, 0xd6, 0x29, 0x42,
    0xce, 0x8c, 0x67, 0xd7, 0xca, 0x2f, 0x0f, 0x7d, 0x5f, 0xca, 0x77, 0x01,
    0x88, 0x85, 0x32, 0xd0, 0x42, 0xe3, 0x5d, 0xfb, 0x44, 0x79, 0xb4, 0xc2,
    // Qy (Reversed)
    0x2d, 0x0c, 0x62, 0xf7, 0x1c, 0xa8, 0x44, 0x6c, 0x5d, 0xf9, 0x2d, 0x67,
    0xa0, 0xd4, 0x36, 0x4a, 0x75, 0xb7, 0x55, 0xa8, 0xf3, 0xfb, 0x35, 0xfd,
    0xc5, 0x81, 0xee, 0x8a, 0xe5, 0x8a, 0x75, 0x6a, 0xa7, 0x16, 0x96, 0x51,
    0x3c, 0x74, 0xa0, 0xed, 0x66, 0x38, 0x22, 0xa8, 0x06, 0x79, 0x25, 0x37};

static const uint8_t p384_sig[96] = {
    // R (Reversed)
    0x32, 0x6e, 0x94, 0x9b, 0xe6, 0xdf, 0x1d, 0x9e, 0x8f, 0xf1, 0xec, 0x14,
    0x9d, 0x60, 0x51, 0xf2, 0xd6, 0xc1, 0x55, 0xd7, 0x0e, 0x2b, 0x54, 0x54,
    0xff, 0x4f, 0xa8, 0x0d, 0xcd, 0x35, 0x42, 0x1e, 0x1a, 0x09, 0x4b, 0x00,
    0xef, 0x77, 0x61, 0x10, 0x08, 0xd0, 0xba, 0x51, 0x92, 0x5a, 0x83, 0x50,
    // S (Reversed)
    0x21, 0x97, 0xa8, 0xa6, 0x00, 0x2c, 0x59, 0x4a, 0x6a, 0x42, 0x1f, 0xe6,
    0x22, 0xb2, 0x2e, 0xc9, 0xdc, 0x5f, 0x19, 0xdb, 0x4f, 0x46, 0x14, 0x8b,
    0x51, 0xbe, 0x04, 0xe4, 0xbd, 0x1c, 0x61, 0x14, 0x03, 0x83, 0x55, 0x24,
    0xbf, 0xd3, 0xe8, 0x46, 0xb6, 0x63, 0x64, 0x0c, 0xd3, 0xf3, 0x75, 0x04};

// Test vector comes from the rsa_2048_signature_functest
static const uint32_t rsa2048_mod[64] = {
    0x40d984b1, 0x3611356d, 0x9eb2f35c, 0x031a892c, 0x16354662, 0x6a260bad,
    0xb2b807d6, 0xb7de7ccb, 0x278492e0, 0x41adab06, 0x9e60110f, 0x1414eeff,
    0x8b80e14e, 0x5eb5ae79, 0x0d98fa5b, 0x58bece1f, 0xcf6bdca8, 0x82f5611f,
    0x351e3869, 0x075005d6, 0xe813fe23, 0xdd967a37, 0x682d1c41, 0x9fdd2d8c,
    0x21bdd5fc, 0x4fc459c7, 0x508c9293, 0x1f9ac759, 0x55aacb04, 0x58389f05,
    0x0d0b00fb, 0x59bb4141, 0x68f9e0bf, 0xc2f1a546, 0x0a71ad19, 0x9c400301,
    0xa4f8ecb9, 0xcdf39538, 0xaabe9cb0, 0xd9f7b2dc, 0x0e8b292d, 0x8ef6c717,
    0x720e9520, 0xb0c6a23e, 0xda1e92b1, 0x8b6b4800, 0x2f25082b, 0x7f2d6711,
    0x426fc94f, 0x9926ba5a, 0x89bd4d2b, 0x977718d5, 0x5a8406be, 0x87d090f3,
    0x639f9975, 0x5948488b, 0x1d3d9cd7, 0x28c7956b, 0xebb97a3e, 0x1edbf4e2,
    0x105cc797, 0x924ec514, 0x146810df, 0xb1ab4a49,
};

static const uint32_t rsa2048_sig[64] = {
    0xab66c6c7, 0x97effc0a, 0x9869cdba, 0x7b6c09fe, 0x2124d28f, 0x793084b3,
    0x4da24b72, 0x4f6c8659, 0x63e3a27b, 0xbbe8d120, 0x8789190f, 0x1722fe46,
    0x25573178, 0x3accbdb3, 0x1eb7ca00, 0xe8eb40aa, 0x1d3b21a8, 0x9997925e,
    0x1793f81d, 0x12728f54, 0x66e40608, 0x4b1057a0, 0xba433eb3, 0x702c73b2,
    0xa9391740, 0xf838710f, 0xf33cf109, 0x595cee1d, 0x07341be9, 0xcfce52b1,
    0x5b48ba7a, 0xf70e5a0e, 0xdbb98c42, 0x85fd6979, 0xcdb760fc, 0xd2e09553,
    0x70bba417, 0x04e52609, 0xc215420e, 0x2407242e, 0x4f19674b, 0x5d996a9d,
    0xf2fb1d05, 0x88e0fc14, 0xe1a38f0c, 0xd111935d, 0xd23bf5b3, 0xdcd7a882,
    0x0f242315, 0xd7247d51, 0xc247d6ec, 0xe2492739, 0x3dfb115c, 0x031aea7a,
    0xcdcb09c0, 0x29318ddb, 0xd0a10dd8, 0x3307018e, 0xe13c5616, 0x98d4db80,
    0x50692a42, 0x41e94a74, 0x0a6f79eb, 0x1c405c66,
};

// Message = "Test message."
static const uint8_t rsa_msg[13] = {0x54, 0x65, 0x73, 0x74, 0x20, 0x6d, 0x65,
                                    0x73, 0x73, 0x61, 0x67, 0x65, 0x2e};

// Test vector comes from the rsa_4096_signature_functest
static const uint32_t rsa4096_mod[128] = {
    0x3114efe5, 0x85c4bdcf, 0x02cdc82c, 0xde80fc8b, 0xea50031c, 0x7c4ceeb0,
    0x17488f53, 0xf071b30b, 0xb1d4b69c, 0xa86ad866, 0xd33d1707, 0xa970c3dc,
    0xf22b2197, 0x2ab3eb21, 0xf9699bf2, 0x4f473ba5, 0xef92361d, 0xcf348dfb,
    0x8dfeae93, 0xc7b2b40c, 0x4ab8c5fc, 0x964c7c04, 0x74fe316c, 0x3a9c60c4,
    0xdea0d12f, 0xff3fed73, 0xf9ae495a, 0xcaacc7d0, 0x19567c96, 0xebead54f,
    0x8ad109a2, 0xa272f676, 0x6398b8b1, 0x3cdee7b2, 0x065717ba, 0x43a405d3,
    0xd476a753, 0x5428afc5, 0x69c52607, 0x0b87bef1, 0x95e0d71a, 0xf63d8d44,
    0xcc710705, 0x43957974, 0x04c40c5f, 0xb02f8766, 0x0d87195e, 0x4a690b24,
    0x21712525, 0xbf4a036b, 0xef593e46, 0x69f8e760, 0x1f538ee5, 0x456b541d,
    0x9d589400, 0x59c05b94, 0x5b26d7fb, 0xb9543c03, 0x78fc971e, 0xd214c970,
    0x87bf02a1, 0xf405ca03, 0x678acef1, 0x9ead0010, 0x92da7874, 0x68ae9ea5,
    0x5d772fa1, 0xae584a1c, 0xa341b921, 0xf9795da6, 0x84137166, 0xd94c6f9a,
    0xe9366e3f, 0xf7b2fe46, 0x371e6534, 0x9a16aa5e, 0x741a0a13, 0xcf2c938d,
    0x164bdfe9, 0xf41e8e1a, 0x76b81c66, 0xfb970138, 0xe4605201, 0x6c4bc2bc,
    0x48ba51ca, 0x910a8698, 0x52b6aeb4, 0x301ba271, 0x7d4b42e4, 0x9a20f366,
    0x456d1b34, 0x2ac2bfcf, 0xa9db50ec, 0x5e2494c3, 0xda83238c, 0x0733ddac,
    0xc11a4611, 0xe6f54599, 0xa080a8de, 0xa83522b7, 0x28f41846, 0xc5c7c09e,
    0xdf176908, 0x2797e007, 0x78c11056, 0xe616c668, 0xf7d34763, 0x94274031,
    0x81890d97, 0xb7975de6, 0xcaa24b43, 0xee537161, 0x5096eb55, 0xc93741ae,
    0xf3b55b92, 0xa911acb9, 0xca9ec1c8, 0x8711d18b, 0xbdff524f, 0x149f474a,
    0xca455764, 0xf5cff3d6, 0x74a00192, 0xbb56c41e, 0xb7b12778, 0xc52ceccb,
    0xb8100867, 0x923d26b1,
};

static const uint32_t rsa4096_exp[128] = {
    0x2605e651, 0x2109108d, 0x4c0f18d0, 0xed4cacbe, 0x6b11c61d, 0xbdbc9c78,
    0x2fcbfb38, 0xe077dea9, 0x4a977ff1, 0x90a218e0, 0x010cc1af, 0xed1cf5db,
    0x0a86efb9, 0xf0f0ec3a, 0xdb656795, 0xa6bca8d4, 0x1fc075d6, 0xccb95bca,
    0x1707763e, 0xdb82a4c1, 0x9255f7ad, 0x252a9da3, 0xf3c16658, 0x248f7d36,
    0xcf40085e, 0x01204058, 0xea48ce78, 0x9d1bf875, 0xa40c8a12, 0x4eb8bd8a,
    0xe62df4f6, 0xf29cbee4, 0xe3a10c0e, 0x6a6ed6f1, 0xbd010750, 0xf87aa3cc,
    0x1aa75fe8, 0xfb339c32, 0x7af1eeb7, 0x9e895046, 0xff0f46e5, 0xeeb31968,
    0x3130ab1b, 0xeda00eb9, 0x7955470f, 0xcda8258a, 0x3409f25c, 0x087d75f5,
    0xe9371f6d, 0x73fb2898, 0x1b146fdb, 0x9c7269f6, 0xbc4e0726, 0x3a019ce8,
    0x63a211a9, 0x53d53ac4, 0x56bc03a5, 0x7a62418a, 0x008462ec, 0x08edc6ec,
    0x9ea004b7, 0x297fec02, 0x658a898c, 0x17fecf98, 0xbbdf8614, 0x35d62e48,
    0x732733f0, 0xfab68add, 0xd5f33769, 0x20c3e544, 0x6fb994e6, 0xd6e33454,
    0xe5f47481, 0xd71feec2, 0xfa652698, 0x3f799a71, 0x7c3a04ca, 0x30486fe6,
    0x431e12a1, 0x2c603f8b, 0x5a7d0299, 0x99f6bd53, 0x524c38a0, 0x8282029e,
    0xca2f0fa3, 0xaadc68d6, 0x7ceeccf7, 0xe138bc78, 0x5013f95b, 0x1ac64d4a,
    0xb1280f06, 0x08c35154, 0x145b46d7, 0xcbde4a51, 0x9870bb78, 0x47a61a12,
    0xdd537df8, 0xd4333901, 0x13a2f960, 0xe4d19cb4, 0xc1d4e3fc, 0x787050b5,
    0x16a63e7c, 0x145c7309, 0x1611b6cb, 0x5739689e, 0x87d2a8bd, 0xfd442d5f,
    0x5f977d4f, 0x6b291165, 0xb5fee9cc, 0x450616c8, 0x1ede7a54, 0x4f45584d,
    0x22ab1275, 0x0d47a9a4, 0xd732a9ab, 0xeb225cbf, 0xd043c3bf, 0xd673c558,
    0x71829dad, 0x5bc721d2, 0x66375e47, 0x63a53d3b, 0x16d9ec66, 0x18a2c3b6,
    0x965d9408, 0x19aacb83,
};

static const uint32_t rsa4096_sig[128] = {
    0x431579e6, 0x4a4dc3fd, 0xdd82ee92, 0xee94982b, 0xc005f7e2, 0x85e5b717,
    0x60c59ff2, 0x201ddff2, 0x96f581be, 0x503fe3aa, 0xef0f8180, 0xb47ff82c,
    0xc8a823f8, 0x71738ca0, 0xb83dcf25, 0x17b990c7, 0xd9f1d7fa, 0x80d3ba14,
    0x13ff422f, 0x9d6e56de, 0xb62b47e0, 0xa4f0b9bc, 0x940a9c71, 0x69b2071c,
    0xdbe34edb, 0xfe63d932, 0xccd9c16f, 0x5ef4ed25, 0x1ec79846, 0x07211158,
    0x8cae2c9d, 0x62e2ef5a, 0x252cc4e0, 0xe8baadda, 0xae429633, 0x429f0843,
    0x40dd6200, 0x04c836b0, 0x8c409adf, 0x73b2add1, 0x36aa0a74, 0xfadaef9b,
    0xacee1f74, 0x5b7b180f, 0x8fad3140, 0xcec646a2, 0x408ddf5c, 0x1d38ee7f,
    0xf240d459, 0xfadfc25c, 0x97647ee4, 0x42d965d5, 0xdbf6ee16, 0xc479cf35,
    0x87e33cd3, 0xac88bfce, 0x6f32526e, 0xea801ce0, 0x74feee71, 0x00a6c464,
    0x8eb97ada, 0xb8b03e2e, 0x2743d233, 0x4b013bca, 0x9fe1a670, 0x20a987c8,
    0x0ee01ece, 0xadd617cc, 0xa3fa54ef, 0x52097d80, 0x0a9563a2, 0xb9dbfd84,
    0xf09435ce, 0x98eb3ae0, 0x51bfae20, 0x6a8b4d79, 0x4734e7d8, 0x0ec9625c,
    0x966491e2, 0xb93d5f9d, 0x1ed39811, 0x817e1eff, 0x509fa18f, 0x7662c2f9,
    0x6bc87f86, 0x75790027, 0xa75af1ad, 0x3f7b359e, 0x0e8b0f7a, 0x2812be5d,
    0xcf22b0bf, 0xe8b8a9a1, 0xa4d1270b, 0x990f2b58, 0xd604d2fa, 0x0c0150dd,
    0x98573b4b, 0x26e911fe, 0xc3c16e49, 0x6e32d3b3, 0x74190631, 0x464c406b,
    0x8124ce62, 0x446c3ec5, 0xde5a2c08, 0xd0cf9f9b, 0x1b5b66ca, 0x6e59e9fa,
    0x9b96724a, 0x8ca5eee1, 0xe9a31ba6, 0xd7820685, 0x77f97af5, 0x3f0bb945,
    0xbae35f12, 0xd2cf54e8, 0xe0b58909, 0xa2ae9943, 0x1eb03456, 0x5dcac40b,
    0x05bf5fa0, 0xc745d2c2, 0x624004fb, 0x445c1918, 0x3853399d, 0x738f2ae2,
    0xd31ca0a5, 0x2daf5e53,
};

// NIST CAVP vector
// Count = 0
// Key = 5fe01c4baf01cbe07796d5aaef6ec1f45193a98a223594ae4f0ef4952e82e330
// IV = bd587321566c7f1a5dd8652d
// PT =
// 881dc6c7a5d4509f3c4bd2daab08f165ddc204489aa8134562a4eac3d0bcad7965847b102733bb63d1e5c598ece0c3e5dadddd
// AAD = 9013617817dda947e135ee6dd3653382
// CT =
// 16e375b4973b339d3f746c1c5a568bc7526e909ddff1e19c95c94a6ccff210c9a4a40679de5760c396ac0e2ceb1234f9f5fe26
// Tag = abd3d26d65a6275f7a4f56b422acab49
static const uint8_t aes_gcm_256_key[] = {
    0x5f, 0xe0, 0x1c, 0x4b, 0xaf, 0x01, 0xcb, 0xe0, 0x77, 0x96, 0xd5,
    0xaa, 0xef, 0x6e, 0xc1, 0xf4, 0x51, 0x93, 0xa9, 0x8a, 0x22, 0x35,
    0x94, 0xae, 0x4f, 0x0e, 0xf4, 0x95, 0x2e, 0x82, 0xe3, 0x30};

static const uint8_t aes_gcm_256_iv[] = {0xbd, 0x58, 0x73, 0x21, 0x56, 0x6c,
                                         0x7f, 0x1a, 0x5d, 0xd8, 0x65, 0x2d};

static const uint8_t aes_gcm_256_aad[] = {0x90, 0x13, 0x61, 0x78, 0x17, 0xdd,
                                          0xa9, 0x47, 0xe1, 0x35, 0xee, 0x6d,
                                          0xd3, 0x65, 0x33, 0x82};

static const uint8_t aes_gcm_256_pt[] = {
    0x88, 0x1d, 0xc6, 0xc7, 0xa5, 0xd4, 0x50, 0x9f, 0x3c, 0x4b, 0xd2,
    0xda, 0xab, 0x08, 0xf1, 0x65, 0xdd, 0xc2, 0x04, 0x48, 0x9a, 0xa8,
    0x13, 0x45, 0x62, 0xa4, 0xea, 0xc3, 0xd0, 0xbc, 0xad, 0x79, 0x65,
    0x84, 0x7b, 0x10, 0x27, 0x33, 0xbb, 0x63, 0xd1, 0xe5, 0xc5, 0x98,
    0xec, 0xe0, 0xc3, 0xe5, 0xda, 0xdd, 0xdd};

static const uint8_t aes_gcm_256_ct[] = {
    0x16, 0xe3, 0x75, 0xb4, 0x97, 0x3b, 0x33, 0x9d, 0x3f, 0x74, 0x6c,
    0x1c, 0x5a, 0x56, 0x8b, 0xc7, 0x52, 0x6e, 0x90, 0x9d, 0xdf, 0xf1,
    0xe1, 0x9c, 0x95, 0xc9, 0x4a, 0x6c, 0xcf, 0xf2, 0x10, 0xc9, 0xa4,
    0xa4, 0x06, 0x79, 0xde, 0x57, 0x60, 0xc3, 0x96, 0xac, 0x0e, 0x2c,
    0xeb, 0x12, 0x34, 0xf9, 0xf5, 0xfe, 0x26};

static const uint8_t aes_gcm_256_tag[] = {0xab, 0xd3, 0xd2, 0x6d, 0x65, 0xa6,
                                          0x27, 0x5f, 0x7a, 0x4f, 0x56, 0xb4,
                                          0x22, 0xac, 0xab, 0x49};

// ACVP vector /acvp/v1/testSessions/665366/vectorSets/3483386 tcId = 21
static const uint8_t aes_256_key[32] = {0};

static const uint8_t aes_256_pt[] = {0x91, 0xfb, 0xef, 0x2d, 0x15, 0xa9,
                                     0x78, 0x16, 0x06, 0x0b, 0xee, 0x1f,
                                     0xea, 0xa4, 0x9a, 0xfe};

static const uint8_t aes_256_ct[] = {0x1b, 0xc7, 0x04, 0xf1, 0xbc, 0xe1,
                                     0x35, 0xce, 0xb8, 0x10, 0x34, 0x1b,
                                     0x21, 0x6d, 0x7a, 0xbe};

// NIST CAVP vector (KWP_AE_256.txt, [PLAINTEXT LENGTH = 72], COUNT = 0)
// K = 70da43aac823c6dd37d1109f5b18feb4503c973288989745e2cc1cc21d9570c6
// P = edf17d966ed896aee3
// C = d67b5b2ad15c645450e23b5e7b6d682f8ae20e716d470db7
enum {
  kAesKwp256PtBytes = 9,
};

static const uint32_t aes_kwp_256_key[8] = {
    0xaa43da70, 0xddc623c8, 0x9f10d137, 0xb4fe185b,
    0x32973c50, 0x45979888, 0xc21ccce2, 0xc670951d,
};

static const uint32_t aes_kwp_256_pt[3] = {
    0x967df1ed,
    0xae96d86e,
    0x000000e3,
};

static const uint32_t aes_kwp_256_ct[6] = {
    0x2a5b7bd6, 0x54645cd1, 0x5e3be250, 0x2f686d7b, 0x710ee28a, 0xb70d476d,
};

// SHAKE256 CAVP vector
// Len = 8
// Msg = 0f
// Output = aabb07488ff9edd05d6a603b7791b60a16d45093608f1badc0c9cc9a9154f215

static const uint8_t shake256_in[] = {0x0f};

static const uint8_t shake256_ans[] = {
    0xaa, 0xbb, 0x07, 0x48, 0x8f, 0xf9, 0xed, 0xd0, 0x5d, 0x6a, 0x60,
    0x3b, 0x77, 0x91, 0xb6, 0x0a, 0x16, 0xd4, 0x50, 0x93, 0x60, 0x8f,
    0x1b, 0xad, 0xc0, 0xc9, 0xcc, 0x9a, 0x91, 0x54, 0xf2, 0x15};

// KMAC256 CAVP vector
// https://csrc.nist.gov/CSRC/media/Projects/Cryptographic-Standards-and-Guidelines/documents/examples/KMAC_samples.pdf
// Sample #4
// Security Strength: 256-bits
// Length of Key is 256-bits
// Key is
// 40 41 42 43 44 45 46 47 48 49 4A 4B 4C 4D 4E 4F
// 50 51 52 53 54 55 56 57 58 59 5A 5B 5C 5D 5E 5F
// Length of data is 32-bits
// Data is
// 00 01 02 03
// Requested output length is 512-bits
// S (as a character string) is
// "My Tagged Application"

static const uint8_t kmac_256_in[] = {0x00, 0x01, 0x02, 0x03};

static const char kmac_256_custom[] = "My Tagged Application";

static const uint8_t kmac_256_ans[] = {
    0x20, 0xC5, 0x70, 0xC3, 0x13, 0x46, 0xF7, 0x03, 0xC9, 0xAC, 0x36,
    0xC6, 0x1C, 0x03, 0xCB, 0x64, 0xC3, 0x97, 0x0D, 0x0C, 0xFC, 0x78,
    0x7E, 0x9B, 0x79, 0x59, 0x9D, 0x27, 0x3A, 0x68, 0xD2, 0xF7, 0xF6,
    0x9D, 0x4C, 0xC3, 0xDE, 0x9D, 0x10, 0x4A, 0x35, 0x16, 0x89, 0xF2,
    0x7C, 0xF6, 0xF5, 0x95, 0x1F, 0x01, 0x03, 0xF3, 0x3F, 0x4F, 0x24,
    0x87, 0x10, 0x24, 0xD9, 0xC2, 0x77, 0x73, 0xA8, 0xDD};

// Helper function to make the data be loaded dynamically making the code PIC
static inline otcrypto_unblinded_key_t make_unblinded_key(
    otcrypto_key_mode_t mode, size_t len, const uint32_t *key) {
  otcrypto_unblinded_key_t k;
  k.key_mode = mode;
  k.key_length = len;
  k.key = (uint32_t *)key;
  k.checksum = 0;
  return k;
}

// The functions to run the kats
otcrypto_status_t kat_sha256_hash(void) {
  otcrypto_const_byte_buf_t msg_buf =
      otcrypto_make_const_byte_buf(sha256_in, sizeof(sha256_in));

  uint32_t act_digest[256 / 32];
  HARDENED_TRY(sha2_message(kOtcryptoHashModeSha256, &msg_buf, act_digest));

  if (memcmp(act_digest, sha256_ans, 256 / 8)) {
    // COVERAGE (HW ERR) KAT output mismatch only occurs on hardware fault or
    // FI.
    return OTCRYPTO_FATAL_ERR;
  }

  return OTCRYPTO_OK;
}

otcrypto_status_t kat_sha512_hash(void) {
  // FIPS 180-4 SHA Test Vectors for Hashing Byte-Oriented Messages SHA-512
  // ShortMsg Len = 8 Msg = 21 MD =
  // 3831a6a6155e509dee59a7f451eb35324d8f8f2df6e3708894740f98fdee23889f4de5adb0c5010dfb555cda77c8ab5dc902094c52de3278f35a75ebc25f093a
  const uint8_t sha512_in[] = {0x21};
  otcrypto_const_byte_buf_t msg_buf = OTCRYPTO_MAKE_BUF(
      otcrypto_const_byte_buf_t, sha512_in, sizeof(sha512_in));

  uint32_t act_digest[512 / 32];
  HARDENED_TRY(sha2_message(kOtcryptoHashModeSha512, &msg_buf, act_digest));

  if (memcmp(act_digest, sha512_ans, 512 / 8)) {
    // COVERAGE (HW ERR) KAT output mismatch only occurs on hardware fault or
    // FI.
    return OTCRYPTO_FATAL_ERR;
  }

  return OTCRYPTO_OK;
}

otcrypto_status_t kat_sha256_hmac(void) {
  const otcrypto_key_config_t kSha256Config = {

      .version = otcrypto_lib_version(),
      .key_mode = kOtcryptoKeyModeHmacSha256,
      .key_length = 20,
      .hw_backed = kHardenedBoolFalse,
      .exportable = kHardenedBoolFalse,
      .security_level = kOtcryptoKeySecurityLevelLow,
  };
  // Generate the 50-byte 0xDD message dynamically
  uint8_t hmac_sha256_in[50];
  memset(hmac_sha256_in, 0xDD, sizeof(hmac_sha256_in));

  otcrypto_const_byte_buf_t msg_buf =
      otcrypto_make_const_byte_buf(hmac_sha256_in, sizeof(hmac_sha256_in));

  // Generate the 20-byte 0xAA key dynamically.
  uint32_t hmac_sha256_key[20];
  memset(hmac_sha256_key, 0xAA, sizeof(hmac_sha256_key));

  otcrypto_key_config_t config = kSha256Config;

  uint32_t keyblob[keyblob_num_words(config)];

  HARDENED_TRY(
      keyblob_from_key_and_mask(hmac_sha256_key, kTestMask, config, keyblob));

  otcrypto_blinded_key_t blinded_key = {
      .config = config,
      .keyblob = keyblob,
      .keyblob_length = sizeof(keyblob),
      .checksum = 0,
  };
  blinded_key.checksum = otcrypto_integrity_blinded_checksum(&blinded_key);

  uint32_t act_tag[32 / 4];
  otcrypto_word32_buf_t tag_buf = otcrypto_make_word32_buf(act_tag, 32 / 4);

  HARDENED_TRY(otcrypto_hmac(&blinded_key, &msg_buf, &tag_buf));

  if (memcmp(act_tag, hmac_sha256_ans, 32)) {
    // COVERAGE (HW ERR) KAT output mismatch only occurs on hardware fault or
    // FI.
    return OTCRYPTO_FATAL_ERR;
  }

  return OTCRYPTO_OK;
}

otcrypto_status_t kat_sha512_hmac(void) {
  const otcrypto_key_config_t kSha512Config = {

      .version = otcrypto_lib_version(),
      .key_mode = kOtcryptoKeyModeHmacSha512,
      .key_length = 20,
      .hw_backed = kHardenedBoolFalse,
      .exportable = kHardenedBoolFalse,
      .security_level = kOtcryptoKeySecurityLevelLow,
  };
  // Generate the 50-byte 0xDD message dynamically
  uint8_t hmac_sha512_in[50];
  memset(hmac_sha512_in, 0xDD, sizeof(hmac_sha512_in));

  otcrypto_const_byte_buf_t msg_buf =
      otcrypto_make_const_byte_buf(hmac_sha512_in, sizeof(hmac_sha512_in));

  // Generate the 20-byte 0xAA key dynamically
  uint8_t hmac_sha512_key[20];
  memset(hmac_sha512_key, 0xAA, sizeof(hmac_sha512_key));

  otcrypto_key_config_t config = kSha512Config;

  uint32_t keyblob[keyblob_num_words(config)];
  HARDENED_TRY(keyblob_from_key_and_mask((uint32_t *)hmac_sha512_key, kTestMask,
                                         config, keyblob));

  otcrypto_blinded_key_t blinded_key = {
      .config = config,
      .keyblob = keyblob,
      .keyblob_length = sizeof(keyblob),
      .checksum = 0,
  };
  blinded_key.checksum = otcrypto_integrity_blinded_checksum(&blinded_key);

  uint32_t act_tag[64 / 4];
  otcrypto_word32_buf_t tag_buf = otcrypto_make_word32_buf(act_tag, 64 / 4);

  HARDENED_TRY(otcrypto_hmac(&blinded_key, &msg_buf, &tag_buf));

  if (memcmp(act_tag, hmac_sha512_ans, 64)) {
    // COVERAGE (HW ERR) KAT output mismatch only occurs on hardware fault or
    // FI.
    return OTCRYPTO_FATAL_ERR;
  }

  return OTCRYPTO_OK;
}

otcrypto_status_t kat_rng(void) {
  HARDENED_TRY(entropy_csrng_kat());
  return entropy_csrng_uninstantiate();
}

otcrypto_status_t kat_p256_sign(void) {
  const otcrypto_key_config_t kP256Config = {

      .version = otcrypto_lib_version(),
      .key_mode = kOtcryptoKeyModeEcdsaP256,
      .key_length = 32,
      .hw_backed = kHardenedBoolFalse,
      .security_level = kOtcryptoKeySecurityLevelLow,
  };
  uint32_t keyblob_sk[20] = {0};
  otcrypto_blinded_key_t private_key = {
      .config = kP256Config,
      .keyblob_length = sizeof(keyblob_sk),
      .keyblob = keyblob_sk,
      .checksum = 0,
  };
  memcpy(keyblob_sk, p256_d, 32);
  private_key.checksum = otcrypto_integrity_blinded_checksum(&private_key);

  uint32_t keyblob_scalar[20] = {0};
  otcrypto_blinded_key_t secret_scalar = {
      .config = kP256Config,
      .keyblob_length = sizeof(keyblob_scalar),
      .keyblob = keyblob_scalar,
      .checksum = 0,
  };
  memcpy(keyblob_scalar, p256_k, 32);
  secret_scalar.checksum = otcrypto_integrity_blinded_checksum(&secret_scalar);

  otcrypto_const_byte_buf_t msg_buf =
      otcrypto_make_const_byte_buf(p256_msg, sizeof(p256_msg));
  uint32_t digest_data[8] = {0};
  otcrypto_hash_digest_t digest;
  HARDENED_TRY(
      hash_message(kOtcryptoHashModeSha256, &msg_buf, digest_data, &digest));

  uint32_t sig[16];
  otcrypto_word32_buf_t sig_buf = otcrypto_make_word32_buf(sig, 16);

  HARDENED_TRY(otcrypto_ecdsa_p256_sign_config_k(&private_key, &secret_scalar,
                                                 digest, &sig_buf));

  if (memcmp(sig, p256_sig, 64)) {
    // COVERAGE (HW ERR) KAT output mismatch only occurs on hardware fault or
    // FI.
    return OTCRYPTO_FATAL_ERR;
  }

  return OTCRYPTO_OK;
}

otcrypto_status_t kat_p256_base_point_mul(void) {
  const otcrypto_key_config_t kP256Config = {

      .version = otcrypto_lib_version(),
      .key_mode = kOtcryptoKeyModeEcdsaP256,
      .key_length = 32,
      .hw_backed = kHardenedBoolFalse,
      .security_level = kOtcryptoKeySecurityLevelLow,
  };
  uint32_t keyblob_sk[20] = {0};
  otcrypto_blinded_key_t private_key = {
      .config = kP256Config,
      .keyblob_length = sizeof(keyblob_sk),
      .keyblob = keyblob_sk,
  };
  memcpy(keyblob_sk, p256_d, 32);
  private_key.checksum = otcrypto_integrity_blinded_checksum(&private_key);

  uint32_t pk_act[16] = {0};
  otcrypto_unblinded_key_t public_key = make_unblinded_key(
      kOtcryptoKeyModeEcdsaP256, sizeof(pk_act), (const uint32_t *)pk_act);
  public_key.checksum = otcrypto_integrity_unblinded_checksum(&public_key);

  HARDENED_TRY(otcrypto_ecc_p256_base_point_mult(&private_key, &public_key));

  if (memcmp(pk_act, p256_Q, 64)) {
    // COVERAGE (HW ERR) KAT output mismatch only occurs on hardware fault or
    // FI.
    return OTCRYPTO_FATAL_ERR;
  }

  return OTCRYPTO_OK;
}

otcrypto_status_t kat_p256_verify(void) {
  hardened_bool_t result;

  otcrypto_unblinded_key_t public_key = make_unblinded_key(
      kOtcryptoKeyModeEcdsaP256, sizeof(p256_Q), (const uint32_t *)p256_Q);
  public_key.checksum = otcrypto_integrity_unblinded_checksum(&public_key);

  otcrypto_const_byte_buf_t msg_buf =
      otcrypto_make_const_byte_buf(p256_msg, sizeof(p256_msg));

  uint32_t sig_data[16] = {0};
  otcrypto_const_word32_buf_t sig_buf =
      otcrypto_make_const_word32_buf(sig_data, 16);
  memcpy(sig_data, p256_sig, 64);

  otcrypto_hash_context_t ctx;
  HARDENED_TRY(otcrypto_hash_init(&ctx, kOtcryptoHashModeSha256));
  HARDENED_TRY(otcrypto_hash_update(&ctx, &msg_buf));
  HARDENED_TRY(otcrypto_ecdsa_p256_hash_verify_final(&public_key, &ctx,
                                                     &sig_buf, &result));
  if (result != kHardenedBoolTrue) {
    // COVERAGE (HW ERR) KAT output mismatch only occurs on hardware fault or
    // FI.
    return OTCRYPTO_FATAL_ERR;
  }

  sig_data[15] ^= 0x1;
  HARDENED_TRY(otcrypto_hash_init(&ctx, kOtcryptoHashModeSha256));
  HARDENED_TRY(otcrypto_hash_update(&ctx, &msg_buf));
  HARDENED_TRY(otcrypto_ecdsa_p256_hash_verify_final(&public_key, &ctx,
                                                     &sig_buf, &result));
  if (result != kHardenedBoolFalse) {
    // COVERAGE (HW ERR) KAT output mismatch only occurs on hardware fault or
    // FI.
    return OTCRYPTO_FATAL_ERR;
  }

  return OTCRYPTO_OK;
}

otcrypto_status_t kat_p256_point_on_curve(void) {
  hardened_bool_t result;

  otcrypto_unblinded_key_t point = make_unblinded_key(
      kOtcryptoKeyModeEcdsaP256, sizeof(p256_Q), (const uint32_t *)p256_Q);
  point.checksum = otcrypto_integrity_unblinded_checksum(&point);

  HARDENED_TRY(otcrypto_ecc_p256_point_on_curve(&point, &result));
  if (result != kHardenedBoolTrue) {
    // COVERAGE (HW ERR) KAT output mismatch only occurs on hardware fault or
    // FI.
    return OTCRYPTO_FATAL_ERR;
  }

  uint32_t bad_point_data[16] = {0};
  memcpy(bad_point_data, p256_Q, 32);
  bad_point_data[0] ^= 0x1;

  otcrypto_unblinded_key_t bad_point = {.key_mode = kOtcryptoKeyModeEcdsaP256,
                                        .key = bad_point_data,
                                        .key_length = sizeof(bad_point_data)};
  bad_point.checksum = otcrypto_integrity_unblinded_checksum(&bad_point);

  HARDENED_TRY(otcrypto_ecc_p256_point_on_curve(&bad_point, &result));
  if (result != kHardenedBoolFalse) {
    // COVERAGE (HW ERR) KAT output mismatch only occurs on hardware fault or
    // FI.
    return OTCRYPTO_FATAL_ERR;
  }

  return OTCRYPTO_OK;
}

otcrypto_status_t kat_p384_sign(void) {
  const otcrypto_key_config_t kP384Config = {

      .version = otcrypto_lib_version(),
      .key_mode = kOtcryptoKeyModeEcdsaP384,
      .key_length = 48,
      .hw_backed = kHardenedBoolFalse,
      .security_level = kOtcryptoKeySecurityLevelLow,
  };
  uint32_t keyblob_sk[28] = {0};
  otcrypto_blinded_key_t private_key = {
      .config = kP384Config,
      .keyblob_length = sizeof(keyblob_sk),
      .keyblob = keyblob_sk,
      .checksum = 0,
  };

  memcpy(keyblob_sk, p384_d, 48);
  private_key.checksum = otcrypto_integrity_blinded_checksum(&private_key);

  uint32_t keyblob_scalar[28] = {0};
  otcrypto_blinded_key_t secret_scalar = {
      .config = kP384Config,
      .keyblob_length = sizeof(keyblob_scalar),
      .keyblob = keyblob_scalar,
      .checksum = 0,
  };
  memcpy(keyblob_scalar, p384_k, 48);
  secret_scalar.checksum = otcrypto_integrity_blinded_checksum(&secret_scalar);

  otcrypto_const_byte_buf_t msg_buf =
      otcrypto_make_const_byte_buf(p384_msg, sizeof(p384_msg));
  uint32_t digest_data[12] = {0};
  otcrypto_hash_digest_t digest;
  HARDENED_TRY(
      hash_message(kOtcryptoHashModeSha384, &msg_buf, digest_data, &digest));

  uint32_t sig[24];
  otcrypto_word32_buf_t sig_buf = otcrypto_make_word32_buf(sig, 24);

  HARDENED_TRY(otcrypto_ecdsa_p384_sign_config_k(&private_key, &secret_scalar,
                                                 digest, &sig_buf));

  if (memcmp(sig, p384_sig, 96)) {
    // COVERAGE (HW ERR) KAT output mismatch only occurs on hardware fault or
    // FI.
    return OTCRYPTO_FATAL_ERR;
  }

  return OTCRYPTO_OK;
}

otcrypto_status_t kat_p384_base_point_mul(void) {
  const otcrypto_key_config_t kP384Config = {

      .version = otcrypto_lib_version(),
      .key_mode = kOtcryptoKeyModeEcdsaP384,
      .key_length = 48,
      .hw_backed = kHardenedBoolFalse,
      .security_level = kOtcryptoKeySecurityLevelLow,
  };
  uint32_t keyblob_sk[28] = {0};
  otcrypto_blinded_key_t private_key = {
      .config = kP384Config,
      .keyblob_length = sizeof(keyblob_sk),
      .keyblob = keyblob_sk,
      .checksum = 0,
  };
  memcpy(keyblob_sk, p384_d, 48);
  private_key.checksum = otcrypto_integrity_blinded_checksum(&private_key);

  uint32_t pk_act[24] = {0};
  otcrypto_unblinded_key_t public_key = {
      .key_mode = kOtcryptoKeyModeEcdsaP384,
      .key_length = sizeof(pk_act),
      .key = pk_act,
  };

  HARDENED_TRY(otcrypto_ecc_p384_base_point_mult(&private_key, &public_key));

  if (memcmp(pk_act, p384_Q, 96)) {
    // COVERAGE (HW ERR) KAT output mismatch only occurs on hardware fault or
    // FI.
    return OTCRYPTO_FATAL_ERR;
  }

  return OTCRYPTO_OK;
}

otcrypto_status_t kat_p384_verify(void) {
  hardened_bool_t result;

  otcrypto_unblinded_key_t public_key = make_unblinded_key(
      kOtcryptoKeyModeEcdsaP384, sizeof(p384_Q), (const uint32_t *)p384_Q);
  public_key.checksum = otcrypto_integrity_unblinded_checksum(&public_key);

  otcrypto_const_byte_buf_t msg_buf =
      otcrypto_make_const_byte_buf(p384_msg, sizeof(p384_msg));

  uint32_t sig_data[24] = {0};
  otcrypto_const_word32_buf_t sig_buf =
      otcrypto_make_const_word32_buf(sig_data, 24);
  memcpy(sig_data, p384_sig, 96);

  otcrypto_hash_context_t ctx;
  HARDENED_TRY(otcrypto_hash_init(&ctx, kOtcryptoHashModeSha384));
  HARDENED_TRY(otcrypto_hash_update(&ctx, &msg_buf));
  HARDENED_TRY(otcrypto_ecdsa_p384_hash_verify_final(&public_key, &ctx,
                                                     &sig_buf, &result));
  if (result != kHardenedBoolTrue) {
    // COVERAGE (HW ERR) KAT output mismatch only occurs on hardware fault or
    // FI.
    return OTCRYPTO_FATAL_ERR;
  }

  sig_data[23] ^= 0x1;
  HARDENED_TRY(otcrypto_hash_init(&ctx, kOtcryptoHashModeSha384));
  HARDENED_TRY(otcrypto_hash_update(&ctx, &msg_buf));
  HARDENED_TRY(otcrypto_ecdsa_p384_hash_verify_final(&public_key, &ctx,
                                                     &sig_buf, &result));
  if (result != kHardenedBoolFalse) {
    // COVERAGE (HW ERR) KAT output mismatch only occurs on hardware fault or
    // FI.
    return OTCRYPTO_FATAL_ERR;
  }

  return OTCRYPTO_OK;
}

otcrypto_status_t kat_p384_point_on_curve(void) {
  hardened_bool_t result;

  otcrypto_unblinded_key_t point = make_unblinded_key(
      kOtcryptoKeyModeEcdsaP384, sizeof(p384_Q), (const uint32_t *)p384_Q);
  point.checksum = otcrypto_integrity_unblinded_checksum(&point);

  HARDENED_TRY(otcrypto_ecc_p384_point_on_curve(&point, &result));
  if (result != kHardenedBoolTrue) {
    // COVERAGE (HW ERR) KAT output mismatch only occurs on hardware fault or
    // FI.
    return OTCRYPTO_FATAL_ERR;
  }

  uint32_t bad_point_data[24] = {0};
  memcpy(bad_point_data, p384_Q, 48);
  bad_point_data[0] ^= 0x1;

  otcrypto_unblinded_key_t bad_point = {.key_mode = kOtcryptoKeyModeEcdsaP384,
                                        .key = bad_point_data,
                                        .key_length = sizeof(bad_point_data)};
  bad_point.checksum = otcrypto_integrity_unblinded_checksum(&bad_point);

  HARDENED_TRY(otcrypto_ecc_p384_point_on_curve(&bad_point, &result));
  if (result != kHardenedBoolFalse) {
    // COVERAGE (HW ERR) KAT output mismatch only occurs on hardware fault or
    // FI.
    return OTCRYPTO_FATAL_ERR;
  }

  return OTCRYPTO_OK;
}

otcrypto_status_t kat_rsa2048_verify(void) {
  otcrypto_const_word32_buf_t modulus_buf =
      otcrypto_make_const_word32_buf(rsa2048_mod, 64);

  uint32_t public_key_data[64];
  otcrypto_unblinded_key_t public_key = {
      .key_mode = kOtcryptoKeyModeRsaSignPkcs,
      .key_length = kOtcryptoRsa2048PublicKeyBytes,
      .key = public_key_data,
  };

  HARDENED_TRY(otcrypto_rsa_public_key_construct(kOtcryptoRsaSize2048,
                                                 &modulus_buf, &public_key));

  otcrypto_const_byte_buf_t msg_buf =
      otcrypto_make_const_byte_buf(rsa_msg, sizeof(rsa_msg));
  otcrypto_const_word32_buf_t sig_buf =
      otcrypto_make_const_word32_buf(rsa2048_sig, 64);

  otcrypto_hash_context_t ctx;
  HARDENED_TRY(otcrypto_hash_init(&ctx, kOtcryptoHashModeSha256));
  HARDENED_TRY(otcrypto_hash_update(&ctx, &msg_buf));

  hardened_bool_t result = kHardenedBoolFalse;
  HARDENED_TRY(otcrypto_rsa_hash_verify_final(
      &public_key, &ctx, kOtcryptoRsaPaddingPkcs, &sig_buf, &result));

  if (result != kHardenedBoolTrue) {
    // COVERAGE (HW ERR) KAT output mismatch only occurs on hardware fault or
    // FI.
    return OTCRYPTO_FATAL_ERR;
  }

  return OTCRYPTO_OK;
}

otcrypto_status_t kat_rsa4096_sign(void) {
  otcrypto_const_word32_buf_t d_share0 =
      otcrypto_make_const_word32_buf(rsa4096_exp, 128);
  uint32_t zero_share[128] = {0};
  otcrypto_const_word32_buf_t d_share1 =
      otcrypto_make_const_word32_buf(zero_share, 128);
  otcrypto_const_word32_buf_t modulus =
      otcrypto_make_const_word32_buf(rsa4096_mod, 128);

  uint32_t keyblob[kOtcryptoRsa4096PrivateKeyblobBytes / 4];

  const otcrypto_key_config_t kRsa4096Config = {
      .version = otcrypto_lib_version(),
      .key_mode = kOtcryptoKeyModeRsaSignPkcs,
      .key_length = kOtcryptoRsa4096PrivateKeyBytes,
      .hw_backed = kHardenedBoolFalse,
      .security_level = kOtcryptoKeySecurityLevelLow,
  };

  otcrypto_blinded_key_t private_key = {
      .config = kRsa4096Config,
      .keyblob = keyblob,
      .keyblob_length = kOtcryptoRsa4096PrivateKeyblobBytes,
  };

  HARDENED_TRY(otcrypto_rsa_private_key_from_exponents(
      kOtcryptoRsaSize4096, &modulus, &d_share0, &d_share1, &private_key));

  uint32_t public_key_data[kOtcryptoRsa4096PublicKeyBytes / 4];
  otcrypto_unblinded_key_t public_key = {
      .key_mode = kOtcryptoKeyModeRsaSignPkcs,
      .key_length = kOtcryptoRsa4096PublicKeyBytes,
      .key = public_key_data,
  };
  HARDENED_TRY(otcrypto_rsa_public_key_construct(kOtcryptoRsaSize4096, &modulus,
                                                 &public_key));

  otcrypto_const_byte_buf_t msg_buf =
      otcrypto_make_const_byte_buf(rsa_msg, sizeof(rsa_msg));
  uint32_t act_sig[128];
  otcrypto_word32_buf_t sig_buf = otcrypto_make_word32_buf(act_sig, 128);

  otcrypto_hash_context_t ctx;
  HARDENED_TRY(otcrypto_hash_init(&ctx, kOtcryptoHashModeSha512));
  HARDENED_TRY(otcrypto_hash_update(&ctx, &msg_buf));
  HARDENED_TRY(otcrypto_rsa_hash_sign_verify_final(
      &private_key, &public_key, &ctx, kOtcryptoRsaPaddingPkcs, &sig_buf));

  if (memcmp(act_sig, rsa4096_sig, 512)) {
    // COVERAGE (HW ERR) KAT output mismatch only occurs on hardware fault or
    // FI.
    return OTCRYPTO_FATAL_ERR;
  }

  return OTCRYPTO_OK;
}

otcrypto_status_t kat_rsa4096_verify(void) {
  otcrypto_const_word32_buf_t modulus_buf =
      otcrypto_make_const_word32_buf(rsa4096_mod, 128);
  uint32_t public_key_data[kOtcryptoRsa4096PublicKeyBytes / 4];
  otcrypto_unblinded_key_t public_key = {
      .key_mode = kOtcryptoKeyModeRsaSignPkcs,
      .key_length = kOtcryptoRsa4096PublicKeyBytes,
      .key = public_key_data,
  };
  HARDENED_TRY(otcrypto_rsa_public_key_construct(kOtcryptoRsaSize4096,
                                                 &modulus_buf, &public_key));

  otcrypto_const_byte_buf_t msg_buf =
      otcrypto_make_const_byte_buf(rsa_msg, sizeof(rsa_msg));
  otcrypto_const_word32_buf_t sig_buf =
      otcrypto_make_const_word32_buf(rsa4096_sig, 128);

  otcrypto_hash_context_t ctx;
  HARDENED_TRY(otcrypto_hash_init(&ctx, kOtcryptoHashModeSha512));
  HARDENED_TRY(otcrypto_hash_update(&ctx, &msg_buf));

  hardened_bool_t result = kHardenedBoolFalse;
  HARDENED_TRY(otcrypto_rsa_hash_verify_final(
      &public_key, &ctx, kOtcryptoRsaPaddingPkcs, &sig_buf, &result));
  if (result != kHardenedBoolTrue) {
    // COVERAGE (HW ERR) KAT output mismatch only occurs on hardware fault or
    // FI.
    return OTCRYPTO_FATAL_ERR;
  }

  return OTCRYPTO_OK;
}

otcrypto_status_t kat_aes_gcm_256_encrypt(void) {
  const otcrypto_key_config_t kAesGcm256Config = {

      .version = otcrypto_lib_version(),
      .key_mode = kOtcryptoKeyModeAesGcm,
      .key_length = 32,
      .hw_backed = kHardenedBoolFalse,
      .security_level = kOtcryptoKeySecurityLevelLow,
  };
  uint32_t keyblob[keyblob_num_words(kAesGcm256Config)];
  HARDENED_TRY(keyblob_from_key_and_mask((uint32_t *)aes_gcm_256_key, kTestMask,
                                         kAesGcm256Config, keyblob));
  otcrypto_blinded_key_t key = {
      .config = kAesGcm256Config,
      .keyblob = keyblob,
      .keyblob_length = sizeof(keyblob),
      .checksum = 0,
  };
  key.checksum = otcrypto_integrity_blinded_checksum(&key);

  otcrypto_const_byte_buf_t pt_buf =
      otcrypto_make_const_byte_buf(aes_gcm_256_pt, sizeof(aes_gcm_256_pt));
  otcrypto_const_byte_buf_t aad_buf =
      otcrypto_make_const_byte_buf(aes_gcm_256_aad, sizeof(aes_gcm_256_aad));
  otcrypto_const_word32_buf_t iv_buf =
      otcrypto_make_const_word32_buf((uint32_t *)aes_gcm_256_iv, 3);

  uint8_t ct_act[51];
  otcrypto_byte_buf_t ct_buf = otcrypto_make_byte_buf(ct_act, 51);

  uint32_t tag_act[4];
  otcrypto_word32_buf_t tag_buf = otcrypto_make_word32_buf(tag_act, 4);

  HARDENED_TRY(otcrypto_aes_gcm_encrypt(&key, &pt_buf, &iv_buf, &aad_buf,
                                        kOtcryptoAesGcmTagLen128, &ct_buf,
                                        &tag_buf));

  if (memcmp(ct_act, aes_gcm_256_ct, sizeof(aes_gcm_256_ct))) {
    // COVERAGE (HW ERR) KAT output mismatch only occurs on hardware fault or
    // FI.
    return OTCRYPTO_FATAL_ERR;
  }
  if (memcmp(tag_act, aes_gcm_256_tag, sizeof(aes_gcm_256_tag))) {
    // COVERAGE (HW ERR) KAT output mismatch only occurs on hardware fault or
    // FI.
    return OTCRYPTO_FATAL_ERR;
  }

  return OTCRYPTO_OK;
}

otcrypto_status_t kat_aes_gcm_256_decrypt(void) {
  const otcrypto_key_config_t kAesGcm256Config = {

      .version = otcrypto_lib_version(),
      .key_mode = kOtcryptoKeyModeAesGcm,
      .key_length = 32,
      .hw_backed = kHardenedBoolFalse,
      .security_level = kOtcryptoKeySecurityLevelLow,
  };
  uint32_t keyblob[keyblob_num_words(kAesGcm256Config)];
  HARDENED_TRY(keyblob_from_key_and_mask((uint32_t *)aes_gcm_256_key, kTestMask,
                                         kAesGcm256Config, keyblob));
  otcrypto_blinded_key_t key = {
      .config = kAesGcm256Config,
      .keyblob = keyblob,
      .keyblob_length = sizeof(keyblob),
      .checksum = 0,
  };
  key.checksum = otcrypto_integrity_blinded_checksum(&key);

  otcrypto_const_byte_buf_t ct_buf =
      otcrypto_make_const_byte_buf(aes_gcm_256_ct, sizeof(aes_gcm_256_ct));
  otcrypto_const_byte_buf_t aad_buf =
      otcrypto_make_const_byte_buf(aes_gcm_256_aad, sizeof(aes_gcm_256_aad));
  otcrypto_const_word32_buf_t iv_buf =
      otcrypto_make_const_word32_buf((uint32_t *)aes_gcm_256_iv, 3);
  otcrypto_const_word32_buf_t tag_buf =
      otcrypto_make_const_word32_buf((uint32_t *)aes_gcm_256_tag, 4);

  uint8_t pt_act[51];
  otcrypto_byte_buf_t pt_buf = otcrypto_make_byte_buf(pt_act, 51);

  hardened_bool_t success;
  HARDENED_TRY(otcrypto_aes_gcm_decrypt(&key, &ct_buf, &iv_buf, &aad_buf,
                                        kOtcryptoAesGcmTagLen128, &tag_buf,
                                        &pt_buf, &success));
  if (success != kHardenedBoolTrue) {
    // COVERAGE (HW ERR) KAT output mismatch only occurs on hardware fault or
    // FI.
    return OTCRYPTO_FATAL_ERR;
  }

  if (memcmp(pt_act, aes_gcm_256_pt, sizeof(aes_gcm_256_pt))) {
    // COVERAGE (HW ERR) KAT output mismatch only occurs on hardware fault or
    // FI.
    return OTCRYPTO_FATAL_ERR;
  }

  return OTCRYPTO_OK;
}

otcrypto_status_t kat_aes_ecb_256_decrypt(void) {
  const otcrypto_key_config_t kAes256Config = {

      .version = otcrypto_lib_version(),
      .key_mode = kOtcryptoKeyModeAesEcb,
      .key_length = 32,
      .hw_backed = kHardenedBoolFalse,
      .security_level = kOtcryptoKeySecurityLevelLow,
  };
  uint32_t keyblob[keyblob_num_words(kAes256Config)];
  HARDENED_TRY(keyblob_from_key_and_mask((uint32_t *)aes_256_key, kTestMask,
                                         kAes256Config, keyblob));
  otcrypto_blinded_key_t key = {
      .config = kAes256Config,
      .keyblob = keyblob,
      .keyblob_length = sizeof(keyblob),
      .checksum = 0,
  };
  key.checksum = otcrypto_integrity_blinded_checksum(&key);

  otcrypto_const_byte_buf_t ct_buf =
      otcrypto_make_const_byte_buf((const uint8_t *)aes_256_ct, 16);

  uint32_t pt_act[4] = {0};
  otcrypto_byte_buf_t pt_buf = otcrypto_make_byte_buf((uint8_t *)pt_act, 16);

  uint32_t dummy_iv_data[4] = {0};
  otcrypto_word32_buf_t dummy_iv = otcrypto_make_word32_buf(dummy_iv_data, 4);

  HARDENED_TRY(otcrypto_aes(&key, &dummy_iv, kOtcryptoAesModeEcb,
                            kOtcryptoAesOperationDecrypt, &ct_buf,
                            kOtcryptoAesPaddingNull, &pt_buf));

  if (memcmp(pt_act, aes_256_pt, 16)) {
    // COVERAGE (HW ERR) KAT output mismatch only occurs on hardware fault or
    // FI.
    return OTCRYPTO_FATAL_ERR;
  }

  return OTCRYPTO_OK;
}

static aes_key_t make_aes_kwp_kat_key(uint32_t share0[8], uint32_t share1[8]) {
  for (size_t i = 0; i < 8; ++i) {
    share1[i] = kTestMask[i];
    share0[i] = aes_kwp_256_key[i] ^ share1[i];
  }
  aes_key_t kek = {
      .mode = kAesCipherModeEcb,
      .sideload = kHardenedBoolFalse,
      .key_len = 8,
      .key_shares = {share0, share1},
  };
  kek.checksum = aes_key_integrity_checksum(&kek);
  return kek;
}

otcrypto_status_t kat_aes_kwp_256_wrap(void) {
  uint32_t share0[8];
  uint32_t share1[8];
  aes_key_t kek = make_aes_kwp_kat_key(share0, share1);

  uint32_t ct_act[ARRAYSIZE(aes_kwp_256_ct)] = {0};
  status_t res = aes_kwp_wrap(kek, aes_kwp_256_pt, kAesKwp256PtBytes, ct_act);
  HARDENED_TRY(aes_clear());
  HARDENED_TRY(res);

  if (memcmp(ct_act, aes_kwp_256_ct, sizeof(aes_kwp_256_ct))) {
    // COVERAGE (HW ERR) KAT output mismatch only occurs on hardware fault or
    // FI.
    return OTCRYPTO_FATAL_ERR;
  }

  return OTCRYPTO_OK;
}

otcrypto_status_t kat_aes_kwp_256_unwrap(void) {
  uint32_t share0[8];
  uint32_t share1[8];
  aes_key_t kek = make_aes_kwp_kat_key(share0, share1);

  uint32_t pt_act[ARRAYSIZE(aes_kwp_256_pt)] = {0};
  hardened_bool_t success = kHardenedBoolFalse;
  size_t pt_len = 0;
  status_t res = aes_kwp_unwrap(kek, aes_kwp_256_ct, sizeof(aes_kwp_256_ct),
                                &success, pt_act, &pt_len);
  HARDENED_TRY(aes_clear());
  HARDENED_TRY(res);

  if (success != kHardenedBoolTrue || pt_len != kAesKwp256PtBytes ||
      memcmp(pt_act, aes_kwp_256_pt, kAesKwp256PtBytes)) {
    // COVERAGE (HW ERR) KAT output mismatch only occurs on hardware fault or
    // FI.
    return OTCRYPTO_FATAL_ERR;
  }

  return OTCRYPTO_OK;
}

otcrypto_status_t kat_shake_256(void) {
  otcrypto_const_byte_buf_t msg_buf =
      otcrypto_make_const_byte_buf(shake256_in, sizeof(shake256_in));

  uint32_t act_digest[256 / 32];
  otcrypto_hash_digest_t digest_buf = {
      .data = act_digest,
      .len = 256 / 32,
  };
  HARDENED_TRY(otcrypto_shake256(&msg_buf, &digest_buf));

  if (memcmp(act_digest, shake256_ans, 256 / 8)) {
    // COVERAGE (HW ERR) KAT output mismatch only occurs on hardware fault or
    // FI.
    return OTCRYPTO_FATAL_ERR;
  }

  return OTCRYPTO_OK;
}

otcrypto_status_t kat_kmac_256(void) {
  const otcrypto_key_config_t kKmac256Config = {

      .version = otcrypto_lib_version(),
      .key_mode = kOtcryptoKeyModeKmac256,
      .key_length = 32,
      .hw_backed = kHardenedBoolFalse,
      .exportable = kHardenedBoolFalse,
      .security_level = kOtcryptoKeySecurityLevelLow,
  };
  uint32_t keyblob[keyblob_num_words(kKmac256Config)];
  // {0x40, 0x41, 0x42, 0x43, 0x44, 0x45, 0x46, 0x47, 0x48, 0x49, 0x4a, 0x4b,
  // 0x4c, 0x4d, 0x4e, 0x4f, 0x50, 0x51, 0x52, 0x53, 0x54, 0x55, 0x56, 0x57,
  // 0x58, 0x59, 0x5a, 0x5b, 0x5c, 0x5d, 0x5e, 0x5f};
  uint8_t kmac_256_key_bytes[32];
  for (uint8_t i = 0; i < 32; i++) {
    kmac_256_key_bytes[i] = 0x40 + i;
  }
  HARDENED_TRY(keyblob_from_key_and_mask((uint32_t *)kmac_256_key_bytes,
                                         kTestMask, kKmac256Config, keyblob));

  otcrypto_blinded_key_t blinded_key = {
      .config = kKmac256Config,
      .keyblob = keyblob,
      .keyblob_length = sizeof(keyblob),
      .checksum = 0,
  };
  blinded_key.checksum = otcrypto_integrity_blinded_checksum(&blinded_key);

  otcrypto_const_byte_buf_t msg_buf =
      otcrypto_make_const_byte_buf(kmac_256_in, sizeof(kmac_256_in));

  otcrypto_const_byte_buf_t custom_buf = otcrypto_make_const_byte_buf(
      (const uint8_t *)kmac_256_custom, sizeof(kmac_256_custom) - 1);

  uint32_t act_tag[16] = {0};
  otcrypto_word32_buf_t tag_buf = otcrypto_make_word32_buf(act_tag, 16);

  HARDENED_TRY(
      otcrypto_kmac(&blinded_key, &msg_buf, &custom_buf, 64, &tag_buf));

  if (memcmp(act_tag, kmac_256_ans, 64)) {
    // COVERAGE (HW ERR) KAT output mismatch only occurs on hardware fault or
    // FI.
    return OTCRYPTO_FATAL_ERR;
  }

  return OTCRYPTO_OK;
}

// Ed25519 CAVP / RFC 8032 Section 7.1 Test 2
static const uint32_t ed25519_sk[] = {
    0x9b08cd4c, 0xda96ff28, 0x46c3b69d, 0x0f4e11ec,
    0x9f318a5b, 0x24a6ab35, 0xedf68cda, 0xfba6b84f,
};

static const uint32_t ed25519_pk[] = {
    0xc317403d, 0x5a8943e8, 0xa70ab792, 0xbc7e1b4d,
    0xcf2c989c, 0x8c96c42e, 0xf155cdc0, 0x0c66f42a,
};

static const uint32_t ed25519_sig[] = {
    // R
    0xa909a092,
    0xb8cad4f0,
    0x0b820e72,
    0x4025645f,
    0x547bb2a2,
    0x8f3f5016,
    0x232276b3,
    0xda69dbeb,
    // S
    0xe4c15a08,
    0x6e99153e,
    0x13368f45,
    0x8c1df1d0,
    0xae2e7b38,
    0xee2a30b4,
    0x16290db0,
    0x000cbb12,
};

static const uint8_t ed25519_msg[] = {0x72};

otcrypto_status_t kat_ed25519_sign(void) {
  const otcrypto_key_config_t kEd25519Config = {

      .version = otcrypto_lib_version(),
      .key_mode = kOtcryptoKeyModeEd25519,
      .key_length = sizeof(ed25519_sk),
      .hw_backed = kHardenedBoolFalse,
      .security_level = kOtcryptoKeySecurityLevelLow,
  };
  uint32_t keyblob[keyblob_num_words(kEd25519Config)];

  memset(keyblob, 0, sizeof(keyblob));

  memcpy(keyblob, ed25519_sk, sizeof(ed25519_sk));

  otcrypto_blinded_key_t private_key = {
      .config = kEd25519Config,
      .keyblob_length = sizeof(keyblob),
      .keyblob = keyblob,
      .checksum = 0,
  };
  private_key.checksum = otcrypto_integrity_blinded_checksum(&private_key);

  otcrypto_const_byte_buf_t msg =
      otcrypto_make_const_byte_buf(ed25519_msg, sizeof(ed25519_msg));

  uint32_t sig_act[16];
  memset(sig_act, 0, sizeof(sig_act));
  otcrypto_word32_buf_t sig_buf =
      otcrypto_make_word32_buf(sig_act, ARRAYSIZE(sig_act));

  HARDENED_TRY(otcrypto_ed25519_sign(&private_key, &msg,
                                     kOtcryptoEddsaSignModeEddsa, &sig_buf));

  if (memcmp(sig_act, ed25519_sig, sizeof(ed25519_sig))) {
    // COVERAGE (HW ERR) KAT output mismatch only occurs on hardware fault or
    // FI.
    return OTCRYPTO_FATAL_ERR;
  }

  return OTCRYPTO_OK;
}

otcrypto_status_t kat_ed25519_verify(void) {
  hardened_bool_t result;

  uint32_t pk_data[8];
  memcpy(pk_data, ed25519_pk, sizeof(ed25519_pk));

  otcrypto_unblinded_key_t public_key = {
      .key_mode = kOtcryptoKeyModeEd25519,
      .key_length = sizeof(ed25519_pk),
      .key = pk_data,
  };
  public_key.checksum = otcrypto_integrity_unblinded_checksum(&public_key);

  otcrypto_const_byte_buf_t msg =
      otcrypto_make_const_byte_buf(ed25519_msg, sizeof(ed25519_msg));

  uint32_t sig_data[16];
  memcpy(sig_data, ed25519_sig, sizeof(ed25519_sig));
  otcrypto_const_word32_buf_t sig_buf =
      otcrypto_make_const_word32_buf(sig_data, ARRAYSIZE(sig_data));

  HARDENED_TRY(otcrypto_ed25519_verify(
      &public_key, &msg, kOtcryptoEddsaSignModeEddsa, &sig_buf, &result));
  if (result != kHardenedBoolTrue) {
    // COVERAGE (HW ERR) KAT output mismatch only occurs on hardware fault or
    // FI.
    return OTCRYPTO_FATAL_ERR;
  }

  // Negative test: Modify a word in the signature array to ensure verification
  // fails
  sig_data[15] ^= 0x1;
  HARDENED_TRY(otcrypto_ed25519_verify(
      &public_key, &msg, kOtcryptoEddsaSignModeEddsa, &sig_buf, &result));
  if (result != kHardenedBoolFalse) {
    // COVERAGE (HW ERR) KAT output mismatch only occurs on hardware fault or
    // FI.
    return OTCRYPTO_FATAL_ERR;
  }

  return OTCRYPTO_OK;
}

// NIST SP 800-108r1 KDF-CTR with HMAC-SHA256 (ACVP vsId = 4098935, tcId = 1)
// KDK = 8991314c829a0499d743545e6faf970f5f993feff51ab170c9ae974e59ef30ac
// Label = 4b44464c6162656c ("KDFLabel", no 0x00 bytes)
// Context = 0102030405060708090a0b0c (12 bytes)
// L = 384 bits (48 bytes)
// fixedData = 4b44464c6162656c000102030405060708090a0b0c00000180
static const uint8_t kdf_ctr_hmac_kdk[32] = {
    0x89, 0x91, 0x31, 0x4c, 0x82, 0x9a, 0x04, 0x99, 0xd7, 0x43, 0x54,
    0x5e, 0x6f, 0xaf, 0x97, 0x0f, 0x5f, 0x99, 0x3f, 0xef, 0xf5, 0x1a,
    0xb1, 0x70, 0xc9, 0xae, 0x97, 0x4e, 0x59, 0xef, 0x30, 0xac};

static const uint8_t kdf_ctr_hmac_label[8] = {0x4b, 0x44, 0x46, 0x4c,
                                              0x61, 0x62, 0x65, 0x6c};

static const uint8_t kdf_ctr_hmac_context[12] = {
    0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0a, 0x0b, 0x0c};

static const uint8_t kdf_ctr_hmac_ans[48] = {
    0x38, 0x8b, 0x24, 0xc8, 0x38, 0x34, 0x33, 0x2d, 0x21, 0xa0, 0x3f, 0xb6,
    0x01, 0x72, 0xb2, 0x71, 0xfd, 0x5e, 0x66, 0x89, 0xec, 0x71, 0x2e, 0xc1,
    0xc0, 0xdc, 0x53, 0xb1, 0x40, 0x48, 0x0b, 0x13, 0x6a, 0x54, 0x29, 0xfd,
    0x6f, 0x45, 0x5c, 0xde, 0xb4, 0x7b, 0xc4, 0x8c, 0xc5, 0xa8, 0xad, 0x6e};

// NIST SP 800-108r1 KMAC-KDF with KMAC256 (ACVP vsId = 4098936, tcId = 1)
// KDK = f5fe0847085742c8ebb438b12faccea9e9750084d4ef8f7d242f5d34eff009bc
// Label = 75dd2606f127045583c529361f44fc50 (16 bytes)
// Context = acfdabb618f6edb590c2a74f55941d9b (16 bytes)
// L = 384 bits (48 bytes)
static const uint8_t kmac_kdf_kdk[32] = {
    0xf5, 0xfe, 0x08, 0x47, 0x08, 0x57, 0x42, 0xc8, 0xeb, 0xb4, 0x38,
    0xb1, 0x2f, 0xac, 0xce, 0xa9, 0xe9, 0x75, 0x00, 0x84, 0xd4, 0xef,
    0x8f, 0x7d, 0x24, 0x2f, 0x5d, 0x34, 0xef, 0xf0, 0x09, 0xbc};

static const uint8_t kmac_kdf_label[16] = {0x75, 0xdd, 0x26, 0x06, 0xf1, 0x27,
                                           0x04, 0x55, 0x83, 0xc5, 0x29, 0x36,
                                           0x1f, 0x44, 0xfc, 0x50};

static const uint8_t kmac_kdf_context[16] = {0xac, 0xfd, 0xab, 0xb6, 0x18, 0xf6,
                                             0xed, 0xb5, 0x90, 0xc2, 0xa7, 0x4f,
                                             0x55, 0x94, 0x1d, 0x9b};

static const uint8_t kmac_kdf_ans[48] = {
    0xbf, 0x8a, 0x4a, 0x29, 0x50, 0x20, 0x30, 0xde, 0x8b, 0xa9, 0xbd, 0xe2,
    0x3d, 0x27, 0x67, 0xbc, 0x73, 0x2a, 0x2c, 0x8d, 0xa4, 0x79, 0xc2, 0xae,
    0x17, 0xf5, 0xfa, 0x42, 0xf0, 0xb3, 0xa9, 0xf2, 0x05, 0x52, 0x64, 0xdc,
    0x16, 0xa3, 0x07, 0x8d, 0x62, 0xd0, 0xb8, 0xb9, 0x23, 0xf6, 0xf7, 0xad};

otcrypto_status_t kat_kdf_ctr_hmac(void) {
  const otcrypto_key_config_t kKdkConfig = {
      .version = otcrypto_lib_version(),
      .key_mode = kOtcryptoKeyModeHmacSha256,
      .key_length = sizeof(kdf_ctr_hmac_kdk),
      .hw_backed = kHardenedBoolFalse,
      .exportable = kHardenedBoolFalse,
      .security_level = kOtcryptoKeySecurityLevelLow,
  };
  uint32_t kdk_words[8];
  memcpy(kdk_words, kdf_ctr_hmac_kdk, sizeof(kdk_words));

  uint32_t kdk_keyblob[keyblob_num_words(kKdkConfig)];
  HARDENED_TRY(
      keyblob_from_key_and_mask(kdk_words, kTestMask, kKdkConfig, kdk_keyblob));

  otcrypto_blinded_key_t kdk = {
      .config = kKdkConfig,
      .keyblob = kdk_keyblob,
      .keyblob_length = sizeof(kdk_keyblob),
      .checksum = 0,
  };
  kdk.checksum = otcrypto_integrity_blinded_checksum(&kdk);

  const otcrypto_key_config_t kOkmConfig = {
      .version = otcrypto_lib_version(),
      .key_mode = kOtcryptoKeyModeHmacSha384,
      .key_length = sizeof(kdf_ctr_hmac_ans),
      .hw_backed = kHardenedBoolFalse,
      .exportable = kHardenedBoolFalse,
      .security_level = kOtcryptoKeySecurityLevelLow,
  };
  uint32_t okm_keyblob[keyblob_num_words(kOkmConfig)];
  memset(okm_keyblob, 0, sizeof(okm_keyblob));
  otcrypto_blinded_key_t okm = {
      .config = kOkmConfig,
      .keyblob = okm_keyblob,
      .keyblob_length = sizeof(okm_keyblob),
      .checksum = 0,
  };

  otcrypto_const_byte_buf_t label_buf = otcrypto_make_const_byte_buf(
      kdf_ctr_hmac_label, sizeof(kdf_ctr_hmac_label));
  otcrypto_const_byte_buf_t context_buf = otcrypto_make_const_byte_buf(
      kdf_ctr_hmac_context, sizeof(kdf_ctr_hmac_context));

  HARDENED_TRY(otcrypto_kdf_ctr_hmac(&kdk, &label_buf, &context_buf, &okm));
  if (otcrypto_integrity_blinded_key_check(&okm) != kHardenedBoolTrue) {
    // COVERAGE (HW ERR) KAT output mismatch only occurs on hardware fault or
    // FI.
    return OTCRYPTO_FATAL_ERR;
  }

  uint32_t act_okm[12] = {0};
  HARDENED_TRY(keyblob_key_unmask(&okm, ARRAYSIZE(act_okm), act_okm));

  if (memcmp(act_okm, kdf_ctr_hmac_ans, sizeof(kdf_ctr_hmac_ans))) {
    // COVERAGE (HW ERR) KAT output mismatch only occurs on hardware fault or
    // FI.
    return OTCRYPTO_FATAL_ERR;
  }

  return OTCRYPTO_OK;
}

otcrypto_status_t kat_kmac_kdf(void) {
  const otcrypto_key_config_t kKdkConfig = {
      .version = otcrypto_lib_version(),
      .key_mode = kOtcryptoKeyModeKdfKmac256,
      .key_length = sizeof(kmac_kdf_kdk),
      .hw_backed = kHardenedBoolFalse,
      .exportable = kHardenedBoolFalse,
      .security_level = kOtcryptoKeySecurityLevelLow,
  };
  uint32_t kdk_words[8];
  memcpy(kdk_words, kmac_kdf_kdk, sizeof(kdk_words));

  uint32_t kdk_keyblob[keyblob_num_words(kKdkConfig)];
  HARDENED_TRY(
      keyblob_from_key_and_mask(kdk_words, kTestMask, kKdkConfig, kdk_keyblob));

  otcrypto_blinded_key_t kdk = {
      .config = kKdkConfig,
      .keyblob = kdk_keyblob,
      .keyblob_length = sizeof(kdk_keyblob),
      .checksum = 0,
  };
  kdk.checksum = otcrypto_integrity_blinded_checksum(&kdk);

  const otcrypto_key_config_t kOkmConfig = {
      .version = otcrypto_lib_version(),
      .key_mode = kOtcryptoKeyModeKdfKmac256,
      .key_length = sizeof(kmac_kdf_ans),
      .hw_backed = kHardenedBoolFalse,
      .exportable = kHardenedBoolFalse,
      .security_level = kOtcryptoKeySecurityLevelLow,
  };
  uint32_t okm_keyblob[keyblob_num_words(kOkmConfig)];
  memset(okm_keyblob, 0, sizeof(okm_keyblob));
  otcrypto_blinded_key_t okm = {
      .config = kOkmConfig,
      .keyblob = okm_keyblob,
      .keyblob_length = sizeof(okm_keyblob),
      .checksum = 0,
  };

  otcrypto_const_byte_buf_t label_buf =
      otcrypto_make_const_byte_buf(kmac_kdf_label, sizeof(kmac_kdf_label));
  otcrypto_const_byte_buf_t context_buf =
      otcrypto_make_const_byte_buf(kmac_kdf_context, sizeof(kmac_kdf_context));

  HARDENED_TRY(otcrypto_kmac_kdf(&kdk, &label_buf, &context_buf, &okm));
  if (otcrypto_integrity_blinded_key_check(&okm) != kHardenedBoolTrue) {
    // COVERAGE (HW ERR) KAT output mismatch only occurs on hardware fault or
    // FI.
    return OTCRYPTO_FATAL_ERR;
  }

  uint32_t act_okm[12] = {0};
  HARDENED_TRY(keyblob_key_unmask(&okm, ARRAYSIZE(act_okm), act_okm));

  if (memcmp(act_okm, kmac_kdf_ans, sizeof(kmac_kdf_ans))) {
    // COVERAGE (HW ERR) KAT output mismatch only occurs on hardware fault or
    // FI.
    return OTCRYPTO_FATAL_ERR;
  }

  return OTCRYPTO_OK;
}

// ECDH P-256 shared secret Z = ([p256_d] * p256_Q).x
// Z = a8bd0a009a1175331d5b81aca8e76e82a123b836bc9aeab834984bcd3f44fc92
static const uint8_t ecdh_p256_z[32] = {
    0x92, 0xfc, 0x44, 0x3f, 0xcd, 0x4b, 0x98, 0x34, 0xb8, 0xea, 0x9a,
    0xbc, 0x36, 0xb8, 0x23, 0xa1, 0x82, 0x6e, 0xe7, 0xa8, 0xac, 0x81,
    0x5b, 0x1d, 0x33, 0x75, 0x11, 0x9a, 0x00, 0x0a, 0xbd, 0xa8};

// ECDH P-384 shared secret Z = ([p384_d] * p384_Q).x
// Z =
// 7265e7dd2b9a2cb304efd2b16aceeab559402d234dc41452bf28e60c698aedffb14326b6d1142b5ce11f3471b29a7070
static const uint8_t ecdh_p384_z[48] = {
    0x70, 0x70, 0x9a, 0xb2, 0x71, 0x34, 0x1f, 0xe1, 0x5c, 0x2b, 0x14, 0xd1,
    0xb6, 0x26, 0x43, 0xb1, 0xff, 0xed, 0x8a, 0x69, 0x0c, 0xe6, 0x28, 0xbf,
    0x52, 0x14, 0xc4, 0x4d, 0x23, 0x2d, 0x40, 0x59, 0xb5, 0xea, 0xce, 0x6a,
    0xb1, 0xd2, 0xef, 0x04, 0xb3, 0x2c, 0x9a, 0x2b, 0xdd, 0xe7, 0x65, 0x72};

otcrypto_status_t kat_p256_ecdh(void) {
  const otcrypto_key_config_t kP256EcdhPrivateKeyConfig = {
      .version = otcrypto_lib_version(),
      .key_mode = kOtcryptoKeyModeEcdhP256,
      .key_length = sizeof(p256_d),
      .hw_backed = kHardenedBoolFalse,
      .security_level = kOtcryptoKeySecurityLevelLow,
  };
  uint32_t keyblob_sk[20] = {0};
  otcrypto_blinded_key_t private_key = {
      .config = kP256EcdhPrivateKeyConfig,
      .keyblob_length = sizeof(keyblob_sk),
      .keyblob = keyblob_sk,
      .checksum = 0,
  };
  memcpy(keyblob_sk, p256_d, sizeof(p256_d));
  private_key.checksum = otcrypto_integrity_blinded_checksum(&private_key);

  otcrypto_unblinded_key_t public_key = make_unblinded_key(
      kOtcryptoKeyModeEcdhP256, sizeof(p256_Q), (const uint32_t *)p256_Q);
  public_key.checksum = otcrypto_integrity_unblinded_checksum(&public_key);

  const otcrypto_key_config_t kP256EcdhSharedKeyConfig = {
      .version = otcrypto_lib_version(),
      .key_mode = kOtcryptoKeyModeAesCtr,
      .key_length = sizeof(p256_Q),
      .hw_backed = kHardenedBoolFalse,
      .exportable = kHardenedBoolFalse,
      .security_level = kOtcryptoKeySecurityLevelLow,
  };
  uint32_t shared_keyblob[2 * sizeof(p256_Q) / sizeof(uint32_t)];
  otcrypto_blinded_key_t shared_secret = {
      .config = kP256EcdhSharedKeyConfig,
      .keyblob_length = sizeof(shared_keyblob),
      .keyblob = shared_keyblob,
      .checksum = 0,
  };

  HARDENED_TRY(otcrypto_ecdh_p256(&private_key, &public_key, &shared_secret));

  uint32_t act_ss[16] = {0};
  HARDENED_TRY(keyblob_key_unmask(&shared_secret, ARRAYSIZE(act_ss), act_ss));

  if (memcmp(act_ss, ecdh_p256_z, sizeof(ecdh_p256_z))) {
    // COVERAGE (HW ERR) KAT output mismatch only occurs on hardware fault or
    // FI.
    return OTCRYPTO_FATAL_ERR;
  }

  return OTCRYPTO_OK;
}

otcrypto_status_t kat_p384_ecdh(void) {
  const otcrypto_key_config_t kP384EcdhPrivateKeyConfig = {
      .version = otcrypto_lib_version(),
      .key_mode = kOtcryptoKeyModeEcdhP384,
      .key_length = sizeof(p384_d),
      .hw_backed = kHardenedBoolFalse,
      .security_level = kOtcryptoKeySecurityLevelLow,
  };
  uint32_t keyblob_sk[28] = {0};
  otcrypto_blinded_key_t private_key = {
      .config = kP384EcdhPrivateKeyConfig,
      .keyblob_length = sizeof(keyblob_sk),
      .keyblob = keyblob_sk,
      .checksum = 0,
  };
  memcpy(keyblob_sk, p384_d, sizeof(p384_d));
  private_key.checksum = otcrypto_integrity_blinded_checksum(&private_key);

  otcrypto_unblinded_key_t public_key = make_unblinded_key(
      kOtcryptoKeyModeEcdhP384, sizeof(p384_Q), (const uint32_t *)p384_Q);
  public_key.checksum = otcrypto_integrity_unblinded_checksum(&public_key);

  const otcrypto_key_config_t kP384EcdhSharedKeyConfig = {
      .version = otcrypto_lib_version(),
      .key_mode = kOtcryptoKeyModeAesCtr,
      .key_length = sizeof(p384_Q),
      .hw_backed = kHardenedBoolFalse,
      .exportable = kHardenedBoolFalse,
      .security_level = kOtcryptoKeySecurityLevelLow,
  };
  uint32_t shared_keyblob[2 * sizeof(p384_Q) / sizeof(uint32_t)];
  otcrypto_blinded_key_t shared_secret = {
      .config = kP384EcdhSharedKeyConfig,
      .keyblob_length = sizeof(shared_keyblob),
      .keyblob = shared_keyblob,
      .checksum = 0,
  };

  HARDENED_TRY(otcrypto_ecdh_p384(&private_key, &public_key, &shared_secret));

  uint32_t act_ss[24] = {0};
  HARDENED_TRY(keyblob_key_unmask(&shared_secret, ARRAYSIZE(act_ss), act_ss));

  if (memcmp(act_ss, ecdh_p384_z, sizeof(ecdh_p384_z))) {
    // COVERAGE (HW ERR) KAT output mismatch only occurs on hardware fault or
    // FI.
    return OTCRYPTO_FATAL_ERR;
  }

  return OTCRYPTO_OK;
}

otcrypto_status_t run_kats(kat_id_t tests) {
  if (tests.flags == 0 || tests.flags >= (1UL << kTestLastBit)) {
    return OTCRYPTO_BAD_ARGS;
  }

  crypto_state_t state;
  HARDENED_TRY(read_state(&state));
  state.kat_state |= (uint32_t)tests.flags;  // Re-entrance lock
  HARDENED_TRY(store_state(&state));

  if ((tests.flags & OTCRYPTO_KAT_HASH_SHA256) != 0) {
    HARDENED_TRY(kat_sha256_hash());
  }
  if ((tests.flags & OTCRYPTO_KAT_HASH_SHA512) != 0) {
    HARDENED_TRY(kat_sha512_hash());
  }
  if ((tests.flags & OTCRYPTO_KAT_HMAC_SHA256) != 0) {
    HARDENED_TRY(kat_sha256_hmac());
  }
  if ((tests.flags & OTCRYPTO_KAT_HMAC_SHA512) != 0) {
    HARDENED_TRY(kat_sha512_hmac());
  }
  if ((tests.flags & OTCRYPTO_KAT_RNG) != 0) {
    HARDENED_TRY(kat_rng());
  }
  if ((tests.flags & OTCRYPTO_KAT_P256_SIGN) != 0) {
    HARDENED_TRY(kat_p256_sign());
  }
  if ((tests.flags & OTCRYPTO_KAT_P256_VERIFY) != 0) {
    HARDENED_TRY(kat_p256_verify());
  }
  if ((tests.flags & OTCRYPTO_KAT_P256_BASE_POINT_MUL) != 0) {
    HARDENED_TRY(kat_p256_base_point_mul());
  }
  if ((tests.flags & OTCRYPTO_KAT_P256_POINT_ON_CURVE) != 0) {
    HARDENED_TRY(kat_p256_point_on_curve());
  }
  if ((tests.flags & OTCRYPTO_KAT_P384_SIGN) != 0) {
    HARDENED_TRY(kat_p384_sign());
  }
  if ((tests.flags & OTCRYPTO_KAT_P384_VERIFY) != 0) {
    HARDENED_TRY(kat_p384_verify());
  }
  if ((tests.flags & OTCRYPTO_KAT_P384_BASE_POINT_MUL) != 0) {
    HARDENED_TRY(kat_p384_base_point_mul());
  }
  if ((tests.flags & OTCRYPTO_KAT_P384_POINT_ON_CURVE) != 0) {
    HARDENED_TRY(kat_p384_point_on_curve());
  }
  if ((tests.flags & OTCRYPTO_KAT_RSA2048_VERIFY) != 0) {
    HARDENED_TRY(kat_rsa2048_verify());
  }
  if ((tests.flags & OTCRYPTO_KAT_RSA4096_VERIFY) != 0) {
    HARDENED_TRY(kat_rsa4096_verify());
  }
  if ((tests.flags & OTCRYPTO_KAT_RSA4096_SIGN) != 0) {
    HARDENED_TRY(kat_rsa4096_sign());
  }
  if ((tests.flags & OTCRYPTO_KAT_AES_GCM_256_ENCRYPT) != 0) {
    HARDENED_TRY(kat_aes_gcm_256_encrypt());
  }
  if ((tests.flags & OTCRYPTO_KAT_AES_GCM_256_DECRYPT) != 0) {
    HARDENED_TRY(kat_aes_gcm_256_decrypt());
  }
  if ((tests.flags & OTCRYPTO_KAT_AES_ECB_256_DECRYPT) != 0) {
    HARDENED_TRY(kat_aes_ecb_256_decrypt());
  }
  if ((tests.flags & OTCRYPTO_KAT_AES_KWP_256_WRAP) != 0) {
    HARDENED_TRY(kat_aes_kwp_256_wrap());
  }
  if ((tests.flags & OTCRYPTO_KAT_AES_KWP_256_UNWRAP) != 0) {
    HARDENED_TRY(kat_aes_kwp_256_unwrap());
  }
  if ((tests.flags & OTCRYPTO_KAT_SHAKE_256) != 0) {
    HARDENED_TRY(kat_shake_256());
  }
  if ((tests.flags & OTCRYPTO_KAT_KMAC_256) != 0) {
    HARDENED_TRY(kat_kmac_256());
  }
  if ((tests.flags & OTCRYPTO_KAT_ED25519_SIGN) != 0) {
    HARDENED_TRY(kat_ed25519_sign());
  }
  if ((tests.flags & OTCRYPTO_KAT_ED25519_VERIFY) != 0) {
    HARDENED_TRY(kat_ed25519_verify());
  }
  if ((tests.flags & OTCRYPTO_KAT_KDF_CTR_HMAC) != 0) {
    HARDENED_TRY(kat_kdf_ctr_hmac());
  }
  if ((tests.flags & OTCRYPTO_KAT_KMAC_KDF) != 0) {
    HARDENED_TRY(kat_kmac_kdf());
  }
  if ((tests.flags & OTCRYPTO_KAT_P256_ECDH) != 0) {
    HARDENED_TRY(kat_p256_ecdh());
  }
  if ((tests.flags & OTCRYPTO_KAT_P384_ECDH) != 0) {
    HARDENED_TRY(kat_p384_ecdh());
  }

  return OTCRYPTO_OK;
}
