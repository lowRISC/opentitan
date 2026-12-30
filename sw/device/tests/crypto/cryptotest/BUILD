# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

load(":cryptotest.bzl", "cryptotest")

package(default_visibility = ["//visibility:public"])

filegroup(
    name = "doc_files",
    srcs = glob(["**/*.md"]),
)

# Special Cryptotest firmware and harness used to run ACVP test vectors. The
# test_args are left empty by default. This allows the user to manually specify
# paths to the input and output ACVP JSON files that should be used.
#
# Example usage:
# ./bazelisk.sh run \
#     //sw/device/tests/crypto/cryptotest:acvp_fpga_cw340_sival_rom_ext -- \
#         --input=${ACVP_DIR}/hmac_sha2_256_vectors.json \
#         --output=${ACVP_DIR}/hmac_sha2_256_results.json
cryptotest(
    name = "acvp",
    test_args = "",
    test_harness = "//sw/host/tests/crypto/acvp:harness",
    test_vectors = [],
)

cryptotest(
    name = "hmac_sha256_acvp",
    slow_test = True,
    test_args = " ".join([
        "--input=\"$(rootpath //sw/host/cryptotest/testvectors/acvp:hmac_sha256_vectors.json)\"",
        "--expected=\"$(rootpath //sw/host/cryptotest/testvectors/acvp:hmac_sha256_expected.json)\"",
    ]),
    test_harness = "//sw/host/tests/crypto/acvp:harness",
    test_vectors = [
        "//sw/host/cryptotest/testvectors/acvp:hmac_sha256_vectors.json",
        "//sw/host/cryptotest/testvectors/acvp:hmac_sha256_expected.json",
    ],
)

cryptotest(
    name = "kmac_acvp",
    slow_test = True,
    test_args = " ".join([
        "--input=\"$(rootpath //sw/host/cryptotest/testvectors/acvp:kmac_vectors.hjson)\"",
        "--expected=\"$(rootpath //sw/host/cryptotest/testvectors/acvp:kmac_expected.hjson)\"",
    ]),
    test_harness = "//sw/host/tests/crypto/acvp:harness",
    test_vectors = [
        "//sw/host/cryptotest/testvectors/acvp:kmac_vectors.hjson",
        "//sw/host/cryptotest/testvectors/acvp:kmac_expected.hjson",
    ],
)

cryptotest(
    name = "kdf_acvp",
    test_args = " ".join([
        "--input=\"$(rootpath //sw/host/cryptotest/testvectors/acvp:kdf_vectors.json)\"",
        "--expected=\"$(rootpath //sw/host/cryptotest/testvectors/acvp:kdf_expected.json)\"",
    ]),
    test_harness = "//sw/host/tests/crypto/acvp:harness",
    test_vectors = [
        "//sw/host/cryptotest/testvectors/acvp:kdf_vectors.json",
        "//sw/host/cryptotest/testvectors/acvp:kdf_expected.json",
    ],
)

cryptotest(
    name = "cshake_acvp",
    slow_test = True,
    test_args = " ".join([
        "--input=\"$(rootpath //sw/host/cryptotest/testvectors/acvp:cshake_vectors.json)\"",
        "--expected=\"$(rootpath //sw/host/cryptotest/testvectors/acvp:cshake_expected.json)\"",
    ]),
    test_harness = "//sw/host/tests/crypto/acvp:harness",
    test_vectors = [
        "//sw/host/cryptotest/testvectors/acvp:cshake_vectors.json",
        "//sw/host/cryptotest/testvectors/acvp:cshake_expected.json",
    ],
)

cryptotest(
    name = "ecdsa_sigver_acvp",
    slow_test = True,
    test_args = " ".join([
        "--input=\"$(rootpath //sw/host/cryptotest/testvectors/acvp:ecdsa_vectors.hjson)\"",
        "--expected=\"$(rootpath //sw/host/cryptotest/testvectors/acvp:ecdsa_expected.hjson)\"",
    ]),
    test_harness = "//sw/host/tests/crypto/acvp:harness",
    test_vectors = [
        "//sw/host/cryptotest/testvectors/acvp:ecdsa_vectors.hjson",
        "//sw/host/cryptotest/testvectors/acvp:ecdsa_expected.hjson",
    ],
)

cryptotest(
    name = "ecdsa_siggen_acvp",
    slow_test = True,
    test_args = " ".join([
        "--input=\"$(rootpath //sw/host/cryptotest/testvectors/acvp:ecdsa_vectors.hjson)\"",
        "--run-siggen",
    ]),
    test_harness = "//sw/host/tests/crypto/acvp:harness",
    test_vectors = [
        "//sw/host/cryptotest/testvectors/acvp:ecdsa_vectors.hjson",
    ],
)

cryptotest(
    name = "ecdsa_keygen_acvp",
    slow_test = True,
    test_args = " ".join([
        "--input=\"$(rootpath //sw/host/cryptotest/testvectors/acvp:ecdsa_vectors.hjson)\"",
        "--run-keygen",
    ]),
    test_harness = "//sw/host/tests/crypto/acvp:harness",
    test_vectors = [
        "//sw/host/cryptotest/testvectors/acvp:ecdsa_vectors.hjson",
    ],
)

cryptotest(
    name = "eddsa_siggen_acvp",
    slow_test = True,
    test_args = " ".join([
        "--input=\"$(rootpath //sw/host/cryptotest/testvectors/acvp:eddsa_vectors.hjson)\"",
        "--run-siggen",
    ]),
    test_harness = "//sw/host/tests/crypto/acvp:harness",
    test_vectors = [
        "//sw/host/cryptotest/testvectors/acvp:eddsa_vectors.hjson",
    ],
)

cryptotest(
    name = "eddsa_keygen_acvp",
    slow_test = True,
    test_args = " ".join([
        "--input=\"$(rootpath //sw/host/cryptotest/testvectors/acvp:eddsa_vectors.hjson)\"",
        "--run-keygen",
    ]),
    test_harness = "//sw/host/tests/crypto/acvp:harness",
    test_vectors = [
        "//sw/host/cryptotest/testvectors/acvp:eddsa_vectors.hjson",
    ],
)

cryptotest(
    name = "eddsa_sigver_acvp",
    slow_test = True,
    test_args = " ".join([
        "--input=\"$(rootpath //sw/host/cryptotest/testvectors/acvp:eddsa_vectors.hjson)\"",
        "--expected=\"$(rootpath //sw/host/cryptotest/testvectors/acvp:eddsa_expected.hjson)\"",
    ]),
    test_harness = "//sw/host/tests/crypto/acvp:harness",
    test_vectors = [
        "//sw/host/cryptotest/testvectors/acvp:eddsa_vectors.hjson",
        "//sw/host/cryptotest/testvectors/acvp:eddsa_expected.hjson",
    ],
)

cryptotest(
    name = "rsa_acvp",
    slow_test = True,
    test_args = " ".join([
        "--input=\"$(rootpath //sw/host/cryptotest/testvectors/acvp:rsa_vectors.json)\"",
        "--expected=\"$(rootpath //sw/host/cryptotest/testvectors/acvp:rsa_expected.json)\"",
    ]),
    test_harness = "//sw/host/tests/crypto/acvp:harness",
    test_vectors = [
        "//sw/host/cryptotest/testvectors/acvp:rsa_vectors.json",
        "//sw/host/cryptotest/testvectors/acvp:rsa_expected.json",
    ],
)

cryptotest(
    name = "rsa_acvp_siggen",
    slow_test = True,
    test_args = " ".join([
        "--input=\"$(rootpath //sw/host/cryptotest/testvectors/acvp:rsa_vectors.json)\"",
        "--run-siggen",
        "--timeout=500s",
    ]),
    test_harness = "//sw/host/tests/crypto/acvp:harness",
    test_vectors = [
        "//sw/host/cryptotest/testvectors/acvp:rsa_vectors.json",
    ],
)

cryptotest(
    name = "rsa_keygen_acvp",
    slow_test = True,
    test_args = " ".join([
        "--input=\"$(rootpath //sw/host/cryptotest/testvectors/acvp:rsa_keygen_vectors.json)\"",
        "--run-keygen",
        "--timeout=500s",
    ]),
    test_harness = "//sw/host/tests/crypto/acvp:harness",
    test_vectors = [
        "//sw/host/cryptotest/testvectors/acvp:rsa_keygen_vectors.json",
    ],
)

# Runs AES-ECB and AES-GCM ACVP test vectors and compares against expected
# results.  To also save the results to a file, append --output=<path> when
# invoking with `bazelisk.sh run`:
#
#   ./bazelisk.sh run \
#       //sw/device/tests/crypto/cryptotest:aes_acvp_fpga_cw340_sival_rom_ext -- \
#           --output=/tmp/aes_acvp_results.json
cryptotest(
    name = "aes_acvp",
    slow_test = True,
    test_args = " ".join([
        "--input=\"$(rootpath //sw/host/cryptotest/testvectors/acvp:aes_vectors.hjson)\"",
        "--expected=\"$(rootpath //sw/host/cryptotest/testvectors/acvp:aes_expected.hjson)\"",
    ]),
    test_harness = "//sw/host/tests/crypto/acvp:harness",
    test_vectors = [
        "//sw/host/cryptotest/testvectors/acvp:aes_vectors.hjson",
        "//sw/host/cryptotest/testvectors/acvp:aes_expected.hjson",
    ],
)

# CMAC-AES (RFC 4493), ACVP-AES-GMAC (96/128-bit IV) and ACVP-AES-KWP (RFC 5649)
# sample vectors, checked against expected results.
cryptotest(
    name = "aes_mac_kwp_acvp",
    slow_test = True,
    test_args = " ".join([
        "--input=\"$(rootpath //sw/host/cryptotest/testvectors/acvp:aes_mac_kwp_vectors.json)\"",
        "--expected=\"$(rootpath //sw/host/cryptotest/testvectors/acvp:aes_mac_kwp_expected.json)\"",
    ]),
    test_harness = "//sw/host/tests/crypto/acvp:harness",
    test_vectors = [
        "//sw/host/cryptotest/testvectors/acvp:aes_mac_kwp_vectors.json",
        "//sw/host/cryptotest/testvectors/acvp:aes_mac_kwp_expected.json",
    ],
)

cryptotest(
    name = "sha_acvp",
    slow_test = True,
    test_args = " ".join([
        "--input=\"$(rootpath //sw/host/cryptotest/testvectors/acvp:sha_vectors.hjson)\"",
        "--expected=\"$(rootpath //sw/host/cryptotest/testvectors/acvp:sha_expected.hjson)\"",
    ]),
    test_harness = "//sw/host/tests/crypto/acvp:harness",
    test_vectors = [
        "//sw/host/cryptotest/testvectors/acvp:sha_vectors.hjson",
        "//sw/host/cryptotest/testvectors/acvp:sha_expected.hjson",
    ],
)

AES_TESTVECTOR_TARGETS = [
    "//sw/host/cryptotest/testvectors/data:nist_cavp_aes_kat_{}_{}_{}_json".format(alg, kat_type, key_len)
    for alg in ("cbc", "cfb128", "ecb", "ofb")
    for kat_type in ("varkey", "gfsbox", "vartxt", "keysbox")
    for key_len in ("128", "192", "256")
]

AES_TESTVECTOR_ARGS = " ".join([
    "--aes-json=\"$(rootpath {})\"".format(target)
    for target in AES_TESTVECTOR_TARGETS
])

cryptotest(
    name = "aes_kat",
    slow_test = True,
    test_args = AES_TESTVECTOR_ARGS,
    test_harness = "//sw/host/tests/crypto/aes_nist_kat:harness",
    test_vectors = AES_TESTVECTOR_TARGETS,
)

AES_GCM_TESTVECTOR_TARGETS = [
    "//sw/host/cryptotest/testvectors/data:nist_cavp_aes_gcm_{}_{}_json".format(operation, key_len)
    for operation in ("encryptextiv", "decrypt")
    for key_len in ("128", "192", "256")
]

AES_GCM_TESTVECTOR_ARGS = " ".join([
    "--aes-gcm-json=\"$(rootpath {})\"".format(target)
    for target in AES_GCM_TESTVECTOR_TARGETS
])

cryptotest(
    name = "aes_gcm_kat",
    slow_test = True,
    test_args = AES_GCM_TESTVECTOR_ARGS,
    test_harness = "//sw/host/tests/crypto/aes_gcm_nist_kat:harness",
    test_vectors = AES_GCM_TESTVECTOR_TARGETS,
)

ECDSA_TESTVECTOR_TARGETS = [
    "//sw/host/cryptotest/testvectors/data:wycheproof_ecdsa_{}.json".format(config)
    for config in [
        "p256_sha256",
        "p256_sha512",
        "p256_sha3_256",
        "p256_sha3_512",
        "p384_sha384",
        "p384_sha512",
        "p384_sha3_384",
        "p384_sha3_512",
    ]
] + [
    "//sw/host/cryptotest/testvectors/data:nist_cavp_ecdsa_fips_186_4_sig_ver_json",
    "//sw/host/cryptotest/testvectors/data:nist_cavp_ecdsa_fips_186_4_sign_json",
] + [
    "//sw/host/cryptotest/testvectors/data:random_ecdsa_{}".format(random_target)
    for random_target in [
        "p256_sha256",
        "p256_sha384",
        "p256_sha512",
        "p256_sha3_256",
        "p256_sha3_384",
        "p256_sha3_512",
        "p384_sha384",
        "p384_sha512",
        "p384_sha3_384",
        "p384_sha3_512",
    ]
]

ECDSA_TESTVECTOR_ARGS = " ".join([
    "--ecdsa-json=\"$(rootpath {})\"".format(target)
    for target in ECDSA_TESTVECTOR_TARGETS
])

cryptotest(
    name = "ecdsa_kat",
    slow_test = True,
    test_args = ECDSA_TESTVECTOR_ARGS,
    test_harness = "//sw/host/tests/crypto/ecdsa_kat:harness",
    test_vectors = ECDSA_TESTVECTOR_TARGETS,
)

ECDH_TESTVECTOR_TARGETS = [
    "//sw/host/cryptotest/testvectors/data:wycheproof_ecdh_{}".format(mode)
    for mode in [
        "p256",
        "p384",
    ]
] + [
    "//sw/host/cryptotest/testvectors/data:nist_cavp_ecdh_sp_800_56a_json",
]

ECDH_TESTVECTOR_ARGS = " ".join([
    "--ecdh-json=\"$(rootpath {})\"".format(target)
    for target in ECDH_TESTVECTOR_TARGETS
])

cryptotest(
    name = "ecdh_kat",
    slow_test = True,
    test_args = ECDH_TESTVECTOR_ARGS,
    test_harness = "//sw/host/tests/crypto/ecdh_kat:harness",
    test_vectors = ECDH_TESTVECTOR_TARGETS,
)

ED25519_TESTVECTOR_TARGETS = [
    "//sw/host/cryptotest/testvectors/data:wycheproof_ed25519_json",
    "//sw/host/cryptotest/testvectors/data:wycheproof_ed25519_sign_json",
]

ED25519_TESTVECTOR_ARGS = " ".join([
    "--ed25519-json=\"$(rootpath {})\"".format(target)
    for target in ED25519_TESTVECTOR_TARGETS
])

cryptotest(
    name = "ed25519_kat",
    slow_test = True,
    test_args = ED25519_TESTVECTOR_ARGS,
    test_harness = "//sw/host/tests/crypto/ed25519_kat:harness",
    test_vectors = ED25519_TESTVECTOR_TARGETS,
)

ED25519_RANDOM_TESTVECTOR_TARGETS = [
    "//sw/host/cryptotest/testvectors/data:random_ed25519_json",
]

ED25519_RANDOM_TESTVECTOR_ARGS = " ".join([
    "--ed25519-json=\"$(rootpath {})\"".format(target)
    for target in ED25519_RANDOM_TESTVECTOR_TARGETS
])

cryptotest(
    name = "ed25519_random_kat",
    slow_test = True,
    test_args = ED25519_RANDOM_TESTVECTOR_ARGS,
    test_harness = "//sw/host/tests/crypto/ed25519_kat:harness",
    test_vectors = ED25519_RANDOM_TESTVECTOR_TARGETS,
)

X25519_TESTVECTOR_TARGETS = [
    "//sw/host/cryptotest/testvectors/data:wycheproof_x25519_json",
]

X25519_TESTVECTOR_ARGS = " ".join([
    "--x25519-json=\"$(rootpath {})\"".format(target)
    for target in X25519_TESTVECTOR_TARGETS
])

cryptotest(
    name = "x25519_kat",
    slow_test = True,
    test_args = X25519_TESTVECTOR_ARGS,
    test_harness = "//sw/host/tests/crypto/x25519_kat:harness",
    test_vectors = X25519_TESTVECTOR_TARGETS,
)

MLKEM_TESTVECTOR_TARGETS = [
    "//sw/host/cryptotest/testvectors/data:wycheproof_mlkem_1024_encaps_json",
    "//sw/host/cryptotest/testvectors/data:wycheproof_mlkem_1024_decaps_json",
]

MLKEM_TESTVECTOR_ARGS = " ".join([
    "--mlkem-json=\"$(rootpath {})\"".format(target)
    for target in MLKEM_TESTVECTOR_TARGETS
])

cryptotest(
    name = "mlkem_kat",
    slow_test = True,
    test_args = MLKEM_TESTVECTOR_ARGS,
    test_harness = "//sw/host/tests/crypto/mlkem_kat:harness",
    test_vectors = MLKEM_TESTVECTOR_TARGETS,
)

cryptotest(
    name = "x25519_acvp",
    slow_test = True,
    test_args = "--input=\"$(rootpath //sw/host/cryptotest/testvectors/acvp:x25519_vectors.hjson)\"",
    test_harness = "//sw/host/tests/crypto/acvp:harness",
    test_vectors = [
        "//sw/host/cryptotest/testvectors/acvp:x25519_vectors.hjson",
    ],
)

RSA_TESTVECTOR_TARGETS = [
    "//sw/host/cryptotest/testvectors/data:wycheproof_rsa_pkcs1_1.5_2048_{}.json".format(hash)
    for hash in [
        "sha256",
        "sha384",
        "sha512",
        "sha3_256",
        "sha3_384",
        "sha3_512",
    ]
] + [
    "//sw/host/cryptotest/testvectors/data:wycheproof_rsa_pkcs1_1.5_3072_{}.json".format(hash)
    for hash in [
        "sha256",
        "sha384",
        "sha512",
        "sha3_256",
        "sha3_384",
        "sha3_512",
    ]
] + [
    "//sw/host/cryptotest/testvectors/data:wycheproof_rsa_pkcs1_1.5_4096_{}.json".format(hash)
    for hash in [
        "sha256",
        "sha384",
        "sha512",
    ]
] + [
    "//sw/host/cryptotest/testvectors/data:wycheproof_rsa_pss_2048_{}.json".format(hash)
    for hash in [
        "sha256_mgf1_32",
        "sha384_mgf1_48",
    ]
] + [
    "//sw/host/cryptotest/testvectors/data:wycheproof_rsa_pss_3072_sha256_mgf1_32.json",
] + [
    "//sw/host/cryptotest/testvectors/data:wycheproof_rsa_pss_4096_{}.json".format(hash)
    for hash in [
        "sha256_mgf1_32",
        "sha384_mgf1_48",
        "sha512_mgf1_64",
    ]
] + [
    "//sw/host/cryptotest/testvectors/data:wycheproof_rsa_oaep_2048_{}.json".format(hash)
    for hash in [
        "sha256_mgf1sha256",
        "sha384_mgf1sha384",
        "sha512_mgf1sha512",
    ]
] + [
    "//sw/host/cryptotest/testvectors/data:wycheproof_rsa_oaep_3072_{}.json".format(hash)
    for hash in [
        "sha256_mgf1sha256",
        "sha512_mgf1sha512",
    ]
] + [
    "//sw/host/cryptotest/testvectors/data:wycheproof_rsa_oaep_4096_{}.json".format(hash)
    for hash in [
        "sha256_mgf1sha256",
        "sha512_mgf1sha512",
    ]
] + [
    "//sw/host/cryptotest/testvectors/data:wycheproof_rsa_{}_{}_{}_sign.json".format(
        padding_mode,
        security_level,
        hash_suffix,
    )
    for security_level, hash_suffixes in [
        (
            2048,
            [
                "sha256",
                "sha384",
                "sha512",
            ],
        ),
        (
            3072,
            [
                "sha256",
                "sha512",
            ],
        ),
        (
            4096,
            [
                "sha256",
                "sha512",
            ],
        ),
    ]
    for hash_suffix in hash_suffixes
    for padding_mode in [
        "pkcs1_1.5",
        "pss",
    ]
] + [
    "//sw/host/cryptotest/testvectors/data:wycheproof_rsa_pkcs1_1.5_{}_{}_sign.json".format(
        security_level,
        hash_suffix,
    )
    for security_level in [
        2048,
        3072,
        4096,
    ]
    for hash_suffix in [
        "sha3_256",
        "sha3_384",
        "sha3_512",
    ]
]

RSA_TESTVECTOR_ARGS = " ".join([
    "--rsa-json=\"$(rootpath {})\"".format(target)
    for target in RSA_TESTVECTOR_TARGETS
])

cryptotest(
    name = "rsa_kat",
    slow_test = True,
    test_args = RSA_TESTVECTOR_ARGS,
    test_harness = "//sw/host/tests/crypto/rsa_kat:harness",
    test_vectors = RSA_TESTVECTOR_TARGETS,
)

RSA_RANDOM_TESTVECTOR_TARGETS = [
    "//sw/host/cryptotest/testvectors/data:random_rsa_{}_{}_{}.json".format(
        padding_mode,
        security_level,
        hash_suffix,
    )
    for security_level in [
        2048,
        3072,
        4096,
    ]
    for padding_mode in [
        "pkcs1_1.5",
        "pss",
        "oaep",
    ]
    for hash_suffix in [
        "sha256",
        "sha384",
        "sha512",
    ]
] + [
    "//sw/host/cryptotest/testvectors/data:random_rsa_pkcs1_1.5_{}_{}.json".format(
        security_level,
        hash_suffix,
    )
    for security_level in [
        2048,
        3072,
        4096,
    ]
    for hash_suffix in [
        "sha3_256",
        "sha3_384",
        "sha3_512",
    ]
]

RSA_RANDOM_TESTVECTOR_ARGS = " ".join([
    "--rsa-json=\"$(rootpath {})\"".format(target)
    for target in RSA_RANDOM_TESTVECTOR_TARGETS
])

cryptotest(
    name = "rsa_random_kat",
    slow_test = True,
    test_args = RSA_RANDOM_TESTVECTOR_ARGS,
    test_harness = "//sw/host/tests/crypto/rsa_kat:harness",
    test_vectors = RSA_RANDOM_TESTVECTOR_TARGETS,
)

cryptotest(
    name = "rsa_keygen_kat",
    slow_test = True,
    test_args = "--run-keygen",
    test_harness = "//sw/host/tests/crypto/rsa_kat:harness",
    test_vectors = [],
)

SHA256_TESTVECTOR_TARGETS = [
    "//sw/host/cryptotest/testvectors/data:nist_cavp_sha2_fips_180_4_sha256_{}_json".format(
        msg_type.lower(),
    )
    for msg_type in [
        "ShortMsg",
        "LongMsg",
    ]
]

SHA256_TESTVECTOR_ARGS = " ".join([
    "--hash-json=\"$(rootpath {})\"".format(target)
    for target in SHA256_TESTVECTOR_TARGETS
])

cryptotest(
    name = "sha256_kat",
    slow_test = True,
    test_args = SHA256_TESTVECTOR_ARGS,
    test_harness = "//sw/host/tests/crypto/hash_kat:harness",
    test_vectors = SHA256_TESTVECTOR_TARGETS,
)

cryptotest(
    name = "sha256_otbn_kat",
    slow_test = True,
    test_args = SHA256_TESTVECTOR_ARGS,
    test_harness = "//sw/host/tests/crypto/hash_kat:harness",
    test_vectors = SHA256_TESTVECTOR_TARGETS,
    use_otbn_hash = True,
)

SHA384_TESTVECTOR_TARGETS = [
    "//sw/host/cryptotest/testvectors/data:nist_cavp_sha2_fips_180_4_sha384_{}_json".format(
        msg_type.lower(),
    )
    for msg_type in [
        "ShortMsg",
        "LongMsg",
    ]
]

SHA384_TESTVECTOR_ARGS = " ".join([
    "--hash-json=\"$(rootpath {})\"".format(target)
    for target in SHA384_TESTVECTOR_TARGETS
])

cryptotest(
    name = "sha384_kat",
    slow_test = True,
    test_args = SHA384_TESTVECTOR_ARGS,
    test_harness = "//sw/host/tests/crypto/hash_kat:harness",
    test_vectors = SHA384_TESTVECTOR_TARGETS,
)

cryptotest(
    name = "sha384_otbn_kat",
    slow_test = True,
    test_args = SHA384_TESTVECTOR_ARGS,
    test_harness = "//sw/host/tests/crypto/hash_kat:harness",
    test_vectors = SHA384_TESTVECTOR_TARGETS,
    use_otbn_hash = True,
)

SHA512_TESTVECTOR_TARGETS = [
    "//sw/host/cryptotest/testvectors/data:nist_cavp_sha2_fips_180_4_sha512_{}_json".format(
        msg_type.lower(),
    )
    for msg_type in [
        "ShortMsg",
        "LongMsg",
    ]
]

SHA512_TESTVECTOR_ARGS = " ".join([
    "--hash-json=\"$(rootpath {})\"".format(target)
    for target in SHA512_TESTVECTOR_TARGETS
])

cryptotest(
    name = "sha512_kat",
    slow_test = True,
    test_args = SHA512_TESTVECTOR_ARGS,
    test_harness = "//sw/host/tests/crypto/hash_kat:harness",
    test_vectors = SHA512_TESTVECTOR_TARGETS,
)

cryptotest(
    name = "sha512_otbn_kat",
    slow_test = True,
    test_args = SHA512_TESTVECTOR_ARGS,
    test_harness = "//sw/host/tests/crypto/hash_kat:harness",
    test_vectors = SHA512_TESTVECTOR_TARGETS,
    use_otbn_hash = True,
)

SHA3_224_TESTVECTOR_TARGETS = [
    "//sw/host/cryptotest/testvectors/data:nist_cavp_sha3_fips_202_sha3_224_{}_json".format(
        msg_type.lower(),
    )
    for msg_type in [
        "ShortMsg",
        "LongMsg",
    ]
]

SHA3_224_TESTVECTOR_ARGS = " ".join([
    "--hash-json=\"$(rootpath {})\"".format(target)
    for target in SHA3_224_TESTVECTOR_TARGETS
])

cryptotest(
    name = "sha3_224_kat",
    slow_test = True,
    test_args = SHA3_224_TESTVECTOR_ARGS,
    test_harness = "//sw/host/tests/crypto/hash_kat:harness",
    test_vectors = SHA3_224_TESTVECTOR_TARGETS,
)

SHA3_256_TESTVECTOR_TARGETS = [
    "//sw/host/cryptotest/testvectors/data:nist_cavp_sha3_fips_202_sha3_256_{}_json".format(
        msg_type.lower(),
    )
    for msg_type in [
        "ShortMsg",
        "LongMsg",
    ]
]

SHA3_256_TESTVECTOR_ARGS = " ".join([
    "--hash-json=\"$(rootpath {})\"".format(target)
    for target in SHA3_256_TESTVECTOR_TARGETS
])

cryptotest(
    name = "sha3_256_kat",
    slow_test = True,
    test_args = SHA3_256_TESTVECTOR_ARGS,
    test_harness = "//sw/host/tests/crypto/hash_kat:harness",
    test_vectors = SHA3_256_TESTVECTOR_TARGETS,
)

SHA3_384_TESTVECTOR_TARGETS = [
    "//sw/host/cryptotest/testvectors/data:nist_cavp_sha3_fips_202_sha3_384_{}_json".format(
        msg_type.lower(),
    )
    for msg_type in [
        "ShortMsg",
        "LongMsg",
    ]
]

SHA3_384_TESTVECTOR_ARGS = " ".join([
    "--hash-json=\"$(rootpath {})\"".format(target)
    for target in SHA3_384_TESTVECTOR_TARGETS
])

cryptotest(
    name = "sha3_384_kat",
    slow_test = True,
    test_args = SHA3_384_TESTVECTOR_ARGS,
    test_harness = "//sw/host/tests/crypto/hash_kat:harness",
    test_vectors = SHA3_384_TESTVECTOR_TARGETS,
)

SHA3_512_TESTVECTOR_TARGETS = [
    "//sw/host/cryptotest/testvectors/data:nist_cavp_sha3_fips_202_sha3_512_{}_json".format(
        msg_type.lower(),
    )
    for msg_type in [
        "ShortMsg",
        "LongMsg",
    ]
]

SHA3_512_TESTVECTOR_ARGS = " ".join([
    "--hash-json=\"$(rootpath {})\"".format(target)
    for target in SHA3_512_TESTVECTOR_TARGETS
])

cryptotest(
    name = "sha3_512_kat",
    slow_test = True,
    test_args = SHA3_512_TESTVECTOR_ARGS,
    test_harness = "//sw/host/tests/crypto/hash_kat:harness",
    test_vectors = SHA3_512_TESTVECTOR_TARGETS,
)

SHAKE128_TESTVECTOR_TARGETS = [
    "//sw/host/cryptotest/testvectors/data:nist_cavp_shake_fips_202_shake128_{}_json".format(
        msg_type.lower(),
    )
    for msg_type in [
        "ShortMsg",
        "LongMsg",
        "VariableOut",
    ]
]

SHAKE128_TESTVECTOR_ARGS = " ".join([
    "--hash-json=\"$(rootpath {})\"".format(target)
    for target in SHAKE128_TESTVECTOR_TARGETS
])

cryptotest(
    name = "shake128_kat",
    slow_test = True,
    test_args = SHAKE128_TESTVECTOR_ARGS,
    test_harness = "//sw/host/tests/crypto/hash_kat:harness",
    test_vectors = SHAKE128_TESTVECTOR_TARGETS,
)

SHAKE256_TESTVECTOR_TARGETS = [
    "//sw/host/cryptotest/testvectors/data:nist_cavp_shake_fips_202_shake256_{}_json".format(
        msg_type.lower(),
    )
    for msg_type in [
        "ShortMsg",
        "LongMsg",
        "VariableOut",
    ]
]

SHAKE256_TESTVECTOR_ARGS = " ".join([
    "--hash-json=\"$(rootpath {})\"".format(target)
    for target in SHAKE256_TESTVECTOR_TARGETS
])

cryptotest(
    name = "shake256_kat",
    slow_test = True,
    test_args = SHAKE256_TESTVECTOR_ARGS,
    test_harness = "//sw/host/tests/crypto/hash_kat:harness",
    test_vectors = SHAKE256_TESTVECTOR_TARGETS,
)

CSHAKE_TESTVECTOR_TARGETS = [
    "//sw/host/cryptotest/testvectors/data:cshake_nist_example_values_json",
]

CSHAKE_TESTVECTOR_ARGS = " ".join([
    "--hash-json=\"$(rootpath {})\"".format(target)
    for target in CSHAKE_TESTVECTOR_TARGETS
])

cryptotest(
    name = "cshake_kat",
    slow_test = True,
    test_args = CSHAKE_TESTVECTOR_ARGS,
    test_harness = "//sw/host/tests/crypto/hash_kat:harness",
    test_vectors = CSHAKE_TESTVECTOR_TARGETS,
)

DRBG_TESTVECTOR_TARGETS = [
    "//sw/host/cryptotest/testvectors/data:nist_cavp_drbg_sp_800_90a_reseed_json",
    "//sw/host/cryptotest/testvectors/data:nist_cavp_drbg_sp_800_90a_no_reseed_json",
]

DRBG_TESTVECTOR_ARGS = " ".join([
    "--drbg-json=\"$(rootpath {})\"".format(target)
    for target in DRBG_TESTVECTOR_TARGETS
])

cryptotest(
    name = "drbg_kat",
    slow_test = True,
    test_args = DRBG_TESTVECTOR_ARGS,
    test_harness = "//sw/host/tests/crypto/drbg_kat:harness",
    test_vectors = DRBG_TESTVECTOR_TARGETS,
)

HMAC_DRBG_TESTVECTOR_TARGETS = [
    "//sw/host/cryptotest/testvectors/data:nist_cavp_hmac_drbg_sp_800_90a_reseed_json",
    "//sw/host/cryptotest/testvectors/data:nist_cavp_hmac_drbg_sp_800_90a_no_reseed_json",
]

HMAC_DRBG_TESTVECTOR_ARGS = " ".join([
    "--drbg-json=\"$(rootpath {})\"".format(target)
    for target in HMAC_DRBG_TESTVECTOR_TARGETS
])

cryptotest(
    name = "hmac_drbg_kat",
    slow_test = True,
    test_args = HMAC_DRBG_TESTVECTOR_ARGS,
    test_harness = "//sw/host/tests/crypto/hmac_drbg_kat:harness",
    test_vectors = HMAC_DRBG_TESTVECTOR_TARGETS,
)

HMAC_SHA256_TESTVECTOR_TARGETS = [
    "//sw/host/cryptotest/testvectors/data:wycheproof_hmac_sha256.json",
    "//sw/host/cryptotest/testvectors/data:nist_cavp_hmac_sha256_fips_198_1_json",
] + [
    "//sw/host/cryptotest/testvectors/data:random_hmac_64_sha256",
    "//sw/host/cryptotest/testvectors/data:random_hmac_512_sha256",
    "//sw/host/cryptotest/testvectors/data:random_hmac_520_sha256",
]

HMAC_SHA256_TESTVECTOR_ARGS = " ".join([
    "--hmac-json=\"$(rootpath {})\"".format(target)
    for target in HMAC_SHA256_TESTVECTOR_TARGETS
])

cryptotest(
    name = "hmac_sha256_kat",
    slow_test = True,
    test_args = HMAC_SHA256_TESTVECTOR_ARGS,
    test_harness = "//sw/host/tests/crypto/hmac_kat:harness",
    test_vectors = HMAC_SHA256_TESTVECTOR_TARGETS,
)

HMAC_SHA384_TESTVECTOR_TARGETS = [
    "//sw/host/cryptotest/testvectors/data:wycheproof_hmac_sha384.json",
    "//sw/host/cryptotest/testvectors/data:nist_cavp_hmac_sha384_fips_198_1_json",
] + [
    "//sw/host/cryptotest/testvectors/data:random_hmac_64_sha384",
    "//sw/host/cryptotest/testvectors/data:random_hmac_1024_sha384",
    "//sw/host/cryptotest/testvectors/data:random_hmac_1032_sha384",
]

HMAC_SHA384_TESTVECTOR_ARGS = " ".join([
    "--hmac-json=\"$(rootpath {})\"".format(target)
    for target in HMAC_SHA384_TESTVECTOR_TARGETS
])

cryptotest(
    name = "hmac_sha384_kat",
    slow_test = True,
    test_args = HMAC_SHA384_TESTVECTOR_ARGS,
    test_harness = "//sw/host/tests/crypto/hmac_kat:harness",
    test_vectors = HMAC_SHA384_TESTVECTOR_TARGETS,
)

HMAC_SHA512_TESTVECTOR_TARGETS = [
    "//sw/host/cryptotest/testvectors/data:wycheproof_hmac_sha512.json",
    "//sw/host/cryptotest/testvectors/data:nist_cavp_hmac_sha512_fips_198_1_json",
] + [
    "//sw/host/cryptotest/testvectors/data:random_hmac_64_sha512",
    "//sw/host/cryptotest/testvectors/data:random_hmac_1024_sha512",
    "//sw/host/cryptotest/testvectors/data:random_hmac_1032_sha512",
]

HMAC_SHA512_TESTVECTOR_ARGS = " ".join([
    "--hmac-json=\"$(rootpath {})\"".format(target)
    for target in HMAC_SHA512_TESTVECTOR_TARGETS
])

cryptotest(
    name = "hmac_sha512_kat",
    slow_test = True,
    test_args = HMAC_SHA512_TESTVECTOR_ARGS,
    test_harness = "//sw/host/tests/crypto/hmac_kat:harness",
    test_vectors = HMAC_SHA512_TESTVECTOR_TARGETS,
)

HKDF_SHA256_TESTVECTOR_TARGETS = [
    "//sw/host/cryptotest/testvectors/data:wycheproof_hkdf_sha256.json",
]

HKDF_SHA256_TESTVECTOR_ARGS = " ".join([
    "--hkdf-json=\"$(rootpath {})\"".format(target)
    for target in HKDF_SHA256_TESTVECTOR_TARGETS
])

cryptotest(
    name = "hkdf_sha256_kat",
    slow_test = True,
    test_args = HKDF_SHA256_TESTVECTOR_ARGS,
    test_harness = "//sw/host/tests/crypto/hkdf_kat:harness",
    test_vectors = HKDF_SHA256_TESTVECTOR_TARGETS,
)

cryptotest(
    name = "hkdf_sha256_otbn_kat",
    slow_test = True,
    test_args = HKDF_SHA256_TESTVECTOR_ARGS,
    test_harness = "//sw/host/tests/crypto/hkdf_kat:harness",
    test_vectors = HKDF_SHA256_TESTVECTOR_TARGETS,
    use_otbn_hash = True,
)

HKDF_SHA384_TESTVECTOR_TARGETS = [
    "//sw/host/cryptotest/testvectors/data:wycheproof_hkdf_sha384.json",
]

HKDF_SHA384_TESTVECTOR_ARGS = " ".join([
    "--hkdf-json=\"$(rootpath {})\"".format(target)
    for target in HKDF_SHA384_TESTVECTOR_TARGETS
])

cryptotest(
    name = "hkdf_sha384_kat",
    slow_test = True,
    test_args = HKDF_SHA384_TESTVECTOR_ARGS,
    test_harness = "//sw/host/tests/crypto/hkdf_kat:harness",
    test_vectors = HKDF_SHA384_TESTVECTOR_TARGETS,
)

cryptotest(
    name = "hkdf_sha384_otbn_kat",
    slow_test = True,
    test_args = HKDF_SHA384_TESTVECTOR_ARGS,
    test_harness = "//sw/host/tests/crypto/hkdf_kat:harness",
    test_vectors = HKDF_SHA384_TESTVECTOR_TARGETS,
    use_otbn_hash = True,
)

HKDF_SHA512_TESTVECTOR_TARGETS = [
    "//sw/host/cryptotest/testvectors/data:wycheproof_hkdf_sha512.json",
]

HKDF_SHA512_TESTVECTOR_ARGS = " ".join([
    "--hkdf-json=\"$(rootpath {})\"".format(target)
    for target in HKDF_SHA512_TESTVECTOR_TARGETS
])

cryptotest(
    name = "hkdf_sha512_kat",
    slow_test = True,
    test_args = HKDF_SHA512_TESTVECTOR_ARGS,
    test_harness = "//sw/host/tests/crypto/hkdf_kat:harness",
    test_vectors = HKDF_SHA512_TESTVECTOR_TARGETS,
)

cryptotest(
    name = "hkdf_sha512_otbn_kat",
    slow_test = True,
    test_args = HKDF_SHA512_TESTVECTOR_ARGS,
    test_harness = "//sw/host/tests/crypto/hkdf_kat:harness",
    test_vectors = HKDF_SHA512_TESTVECTOR_TARGETS,
    use_otbn_hash = True,
)

KDF_RANDOM_TESTVECTOR_TARGETS = [
    "//sw/host/cryptotest/testvectors/data:random_kdf_{}.json".format(config)
    for config in [
        "hkdf_sha256",
        "hkdf_sha384",
        "hkdf_sha512",
        "kmac128",
        "kmac256",
    ]
]

KDF_RANDOM_TESTVECTOR_ARGS = " ".join([
    "--kdf-json=\"$(rootpath {})\"".format(target)
    for target in KDF_RANDOM_TESTVECTOR_TARGETS
])

cryptotest(
    name = "kdf_random_kat",
    slow_test = True,
    test_args = KDF_RANDOM_TESTVECTOR_ARGS,
    test_harness = "//sw/host/tests/crypto/kdf_kat:harness",
    test_vectors = KDF_RANDOM_TESTVECTOR_TARGETS,
)

KMAC_TESTVECTOR_TARGETS = [
    "//sw/host/cryptotest/testvectors/data:wycheproof_kmac_{}.json".format(config)
    for config in [
        "128",
        "256",
    ]
]

KMAC_TESTVECTOR_ARGS = " ".join([
    "--kmac-json=\"$(rootpath {})\"".format(target)
    for target in KMAC_TESTVECTOR_TARGETS
])

cryptotest(
    name = "kmac_kat",
    slow_test = True,
    test_args = KMAC_TESTVECTOR_ARGS,
    test_harness = "//sw/host/tests/crypto/kmac_kat:harness",
    test_vectors = KMAC_TESTVECTOR_TARGETS,
)

SPHINCSPLUS_TESTVECTOR_TARGETS = [
    "//sw/host/cryptotest/testvectors/data:{}".format(target)
    for target in [
        "rsp_sphincsplus_sha256_128s_simple_json",
    ]
]

SPHINCSPLUS_TESTVECTOR_ARGS = " ".join([
    "--sphincsplus-json=\"$(rootpath {})\"".format(target)
    for target in SPHINCSPLUS_TESTVECTOR_TARGETS
])

cryptotest(
    name = "sphincsplus_kat",
    slow_test = True,
    test_args = SPHINCSPLUS_TESTVECTOR_ARGS,
    test_harness = "//sw/host/tests/crypto/sphincsplus_kat:harness",
    test_vectors = SPHINCSPLUS_TESTVECTOR_TARGETS,
)

MLDSA_TESTVECTOR_TARGETS = [
    "//sw/host/cryptotest/testvectors/data:wycheproof_mldsa_87_sign_json",
    "//sw/host/cryptotest/testvectors/data:wycheproof_mldsa_87_verify_json",
]

MLDSA_TESTVECTOR_ARGS = " ".join([
    "--mldsa-json=\"$(rootpath {})\"".format(target)
    for target in MLDSA_TESTVECTOR_TARGETS
])

cryptotest(
    name = "mldsa_kat",
    slow_test = True,
    test_args = MLDSA_TESTVECTOR_ARGS,
    test_harness = "//sw/host/tests/crypto/mldsa_kat:harness",
    test_vectors = MLDSA_TESTVECTOR_TARGETS,
)

# Use the following command to run the entire test suite in a given target:
# $ export OT_EXEC_ENV=silicon_owner_sival_rom_ext
# $ bazel test --//signing:token=//signing/tokens:cloud_kms \
#    --cache_test_results=no --test_output=errors --local_test_jobs=1 \
#    --build_tag_filters=${OT_EXEC_ENV} \
#    --test_tag_filters=${OT_EXEC_ENV}  \
#    --test_output=errors \
#     //sw/device/tests/crypto/cryptotest:crypto_kat_test_suite
test_suite(
    name = "crypto_kat_test_suite",
    tests = [
        ":aes_gcm_kat",
        ":aes_kat",
        ":cshake_kat",
        ":drbg_kat",
        ":ecdh_kat",
        ":ecdsa_kat",
        ":ed25519_kat",
        ":ed25519_random_kat",
        ":hmac_drbg_kat",
        ":hmac_sha256_kat",
        ":hmac_sha384_kat",
        ":hmac_sha512_kat",
        ":kdf_random_kat",
        ":kmac_kat",
        ":mldsa_kat",
        ":mlkem_kat",
        ":rsa_kat",
        ":rsa_keygen_kat",
        ":rsa_random_kat",
        ":sha256_kat",
        ":sha384_kat",
        ":sha3_224_kat",
        ":sha3_256_kat",
        ":sha3_384_kat",
        ":sha3_512_kat",
        ":sha512_kat",
        ":shake128_kat",
        ":shake256_kat",
        ":sphincsplus_kat",
        ":x25519_kat",
    ],
)

test_suite(
    name = "crypto_acvp_test_suite",
    tests = [
        ":aes_acvp",
        ":cshake_acvp",
        ":ecdsa_keygen_acvp",
        ":ecdsa_siggen_acvp",
        ":ecdsa_sigver_acvp",
        ":eddsa_keygen_acvp",
        ":eddsa_siggen_acvp",
        ":eddsa_sigver_acvp",
        ":hmac_sha256_acvp",
        ":rsa_acvp",
        ":rsa_acvp_siggen",
        ":rsa_keygen_acvp",
        ":x25519_acvp",
    ],
)
