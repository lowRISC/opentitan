# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

load("//rules:otbn.bzl", "otbn_fi_sim_test")

package(default_visibility = ["//visibility:public"])

# Look for collisions in 'r' with different nonces
otbn_fi_sim_test(
    name = "p256_ecdsa_sign_fi_nonce_test",
    timeout = "eternal",
    attack_mode = "collision",
    col_threshold = "0.75",
    collision_size = 32,
    collision_symbol = "r",
    fixed_instruction_count = True,
    ignore_outputs = ["0x0"],
    ok_size = 4,
    ok_symbol = "ok",
    ok_value = "0x739",
    tags = ["manual"],
    target = "//sw/otbn/crypto:run_p256",
    target_a_secrets = {
        "mode": "unmasked:4:0x563",
        "msg": "unmasked:32:0x06d712076ce90fefb028ad8a90d4d90b17d015f1b54d7452400bdd7d4456fd21",
        "d0_io,d1_io": "additive:64:0x112233445566778899aabbccddeeff00112233445566778899aabbccddeeff00:0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551",
        "k0_io,k1_io": "scalar_blind:64:0x1111111111111111111111111111111111111111111111111111111111111111:0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551",
    },
    target_b_secrets = {
        "mode": "unmasked:4:0x563",
        "msg": "unmasked:32:0x06d712076ce90fefb028ad8a90d4d90b17d015f1b54d7452400bdd7d4456fd21",
        "d0_io,d1_io": "additive:64:0x112233445566778899aabbccddeeff00112233445566778899aabbccddeeff00:0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551",
        "k0_io,k1_io": "scalar_blind:64:0x2222222222222222222222222222222222222222222222222222222222222222:0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551",
    },
)

# Look for collisions of the output x_r between two separate messages while needing the ok status
otbn_fi_sim_test(
    name = "p256_ecdsa_verify_msg_fi_test",
    timeout = "eternal",
    attack_mode = "collision",
    col_threshold = "0.75",  # We call a collision of r if they match 75%
    collision_size = 32,  # x_r is a 256-bit word
    collision_symbol = "x_r",
    fixed_instruction_count = False,  # Verify is a variable time algorithm
    ignore_outputs = ["0x0"],
    ok_size = 4,  # ok is a 32-bit word
    ok_symbol = "ok",
    ok_value = "0x739",
    tags = ["manual"],
    target = "//sw/otbn/crypto:run_p256",
    # Correct signature
    target_a_secrets = {
        "mode": "unmasked:4:0x5D8",
        "msg": "unmasked:32:0x06d712076ce90fefb028ad8a90d4d90b17d015f1b54d7452400bdd7d4456fd21",
        "r": "unmasked:32:0x815215ad7dd27f336b35843cbe064de299504edd0c7d87dd1147ea5680a9674a",
        "s": "unmasked:32:0xa3991e01c444042086e30cd999e589ad4dad9404e90a6d17d0b1051ec93fd605",
        "x": "unmasked:32:0xb5511a6afacdc5461628ce58db6c8bf36ec0c0b2f36b06899773b7b3bfa8c334",
        "y": "unmasked:32:0x42a1c6971f31c14343dd09eab53a17fa7f7a11d0ab9c6924a87070589e008c2e",
    },
    target_b_secrets = {
        "mode": "unmasked:4:0x5D8",
        "msg": "unmasked:32:0x5382475239bc5abae57df8dfdb818c5e428540a4e018210715ee88281103a874",
        "r": "unmasked:32:0x815215ad7dd27f336b35843cbe064de299504edd0c7d87dd1147ea5680a9674a",
        "s": "unmasked:32:0xa3991e01c444042086e30cd999e589ad4dad9404e90a6d17d0b1051ec93fd605",
        "x": "unmasked:32:0xb5511a6afacdc5461628ce58db6c8bf36ec0c0b2f36b06899773b7b3bfa8c334",
        "y": "unmasked:32:0x42a1c6971f31c14343dd09eab53a17fa7f7a11d0ab9c6924a87070589e008c2e",
    },
)

# Look for collisions of the output x_r between two separate public keys while needing the ok status
otbn_fi_sim_test(
    name = "p256_ecdsa_verify_pubkey_fi_test",
    timeout = "eternal",
    attack_mode = "collision",
    col_threshold = "0.75",
    collision_size = 32,
    collision_symbol = "x_r",
    fixed_instruction_count = False,
    ignore_outputs = ["0x0"],
    ok_size = 4,
    ok_symbol = "ok",
    ok_value = "0x739",
    tags = ["manual"],
    target = "//sw/otbn/crypto:run_p256",
    # Correct signature and public key
    target_a_secrets = {
        "mode": "unmasked:4:0x5D8",
        "msg": "unmasked:32:0x06d712076ce90fefb028ad8a90d4d90b17d015f1b54d7452400bdd7d4456fd21",
        "r": "unmasked:32:0x815215ad7dd27f336b35843cbe064de299504edd0c7d87dd1147ea5680a9674a",
        "s": "unmasked:32:0xa3991e01c444042086e30cd999e589ad4dad9404e90a6d17d0b1051ec93fd605",
        "x": "unmasked:32:0xb5511a6afacdc5461628ce58db6c8bf36ec0c0b2f36b06899773b7b3bfa8c334",
        "y": "unmasked:32:0x42a1c6971f31c14343dd09eab53a17fa7f7a11d0ab9c6924a87070589e008c2e",
    },
    # Same msg, r, s, but different public key
    target_b_secrets = {
        "mode": "unmasked:4:0x5D8",
        "msg": "unmasked:32:0x06d712076ce90fefb028ad8a90d4d90b17d015f1b54d7452400bdd7d4456fd21",
        "r": "unmasked:32:0x815215ad7dd27f336b35843cbe064de299504edd0c7d87dd1147ea5680a9674a",
        "s": "unmasked:32:0xa3991e01c444042086e30cd999e589ad4dad9404e90a6d17d0b1051ec93fd605",
        "x": "unmasked:32:0x2927b10512bae3eddcfe467828128bad2903269919f7086069c8c4df6c732838",
        "y": "unmasked:32:0xc7787964eaac00e5921fb1498a60f4606766b3d9685001558d1a974e7341513e",
    },
)

# Look for collisions of the shared secret between two different secret keys
otbn_fi_sim_test(
    name = "p256_ecdh_fi_test",
    timeout = "eternal",
    attack_mode = "collision",
    col_threshold = "0.75",
    collision_mode = "boolean",
    collision_size = 32,
    collision_symbol = "ecdh_x0,ecdh_x1",
    fixed_instruction_count = True,
    ignore_outputs = ["0x0"],
    ok_size = 4,
    ok_symbol = "ok",
    ok_value = "0x739",
    tags = ["manual"],
    target = "//sw/otbn/crypto:run_p256",
    # Secret A
    target_a_secrets = {
        "mode": "unmasked:4:0x1AD",
        "d0_io,d1_io": "additive:64:0x1420fc41742102631b76ebe83fdfa3799590ef5db0b2c78121d0a016fe6d1071:0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551",
        "x": "unmasked:32:0xb5511a6afacdc5461628ce58db6c8bf36ec0c0b2f36b06899773b7b3bfa8c334",
        "y": "unmasked:32:0x42a1c6971f31c14343dd09eab53a17fa7f7a11d0ab9c6924a87070589e008c2e",
    },
    # Secret B (different private key, same public key)
    target_b_secrets = {
        "mode": "unmasked:4:0x1AD",
        "d0_io,d1_io": "additive:64:0x112233445566778899aabbccddeeff00112233445566778899aabbccddeeff00:0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551",
        "x": "unmasked:32:0xb5511a6afacdc5461628ce58db6c8bf36ec0c0b2f36b06899773b7b3bfa8c334",
        "y": "unmasked:32:0x42a1c6971f31c14343dd09eab53a17fa7f7a11d0ab9c6924a87070589e008c2e",
    },
)

# Look for collisions in 'r' with different nonces for P384
otbn_fi_sim_test(
    name = "p384_ecdsa_sign_fi_nonce_test",
    timeout = "eternal",
    attack_mode = "collision",
    col_threshold = "0.75",
    collision_size = 48,  # P384 r is 48 bytes
    collision_symbol = "r",
    fixed_instruction_count = True,
    ignore_outputs = ["0x0"],
    ok_size = 4,
    ok_symbol = "ok",
    ok_value = "0x0",
    tags = ["manual"],
    target = "//sw/otbn/crypto:run_p384",
    target_a_secrets = {
        "mode": "unmasked:4:0x655",
        "msg": "unmasked:64:0x00000000000000000000000000000000555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555",
        "d0_io,d1_io": "additive:64:0x32f9e2b08677a5f2adb9ce1be14cd8df800a4c9416f5c1ee1e9d19e796d2f9e05b7d3b0f4de8344e6e0012819a0c1b763eb17c275c832a51:0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973",
        "k0_io,k1_io": "scalar_blind:64:0x111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111:0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973",
    },
    target_b_secrets = {
        "mode": "unmasked:4:0x655",
        "msg": "unmasked:64:0x00000000000000000000000000000000555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555",
        "d0_io,d1_io": "additive:64:0x32f9e2b08677a5f2adb9ce1be14cd8df800a4c9416f5c1ee1e9d19e796d2f9e05b7d3b0f4de8344e6e0012819a0c1b763eb17c275c832a51:0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973",
        "k0_io,k1_io": "scalar_blind:64:0x222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222:0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973",
    },
)

# Look for collisions of the output x_r between two separate messages while needing the ok status
otbn_fi_sim_test(
    name = "p384_ecdsa_verify_msg_fi_test",
    timeout = "eternal",
    attack_mode = "collision",
    col_threshold = "0.75",
    collision_size = 48,
    collision_symbol = "x_r",
    fixed_instruction_count = False,
    ignore_outputs = ["0x0"],
    ok_size = 4,
    ok_symbol = "ok",
    ok_value = "0x739",
    tags = ["manual"],
    target = "//sw/otbn/crypto:run_p384",
    # Correct signature and message A
    target_a_secrets = {
        "mode": "unmasked:4:0x0BD",
        "msg": "unmasked:64:0x00000000000000000000000000000000555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555",
        "r": "unmasked:64:0x00000000000000000000000000000000b2fcf95c7c0d8125b45990dbd3c4305349d29eef0235d77ec16c09de12d35b3856e186cf9a1a30fc2b23ce3ab68c28d8",
        "s": "unmasked:64:0x000000000000000000000000000000001a72ebdde34d88c1fa9554e0f19a653d80eb391d3e7f68950016f9c3a78101eb77e415a198144c27752042f524bc1bf9",
        "x": "unmasked:64:0x00000000000000000000000000000000ca230836b439d7011a9ea916cf60d89e394d8b7047e806616c30f2d8ee0e2beb5869de54b1cac6097b8294604877f3d1",
        "y": "unmasked:64:0x00000000000000000000000000000000aaafcad203afe2c268eef2d1d65e905d82b63bf3928c3e92cea028a9ec18818cc7e55880bf3aff6ec31ef079c181f90f",
    },
    # Same pubkey, r, s, but different message B
    target_b_secrets = {
        "mode": "unmasked:4:0x0BD",
        "msg": "unmasked:64:0x00000000000000000000000000000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
        "r": "unmasked:64:0x00000000000000000000000000000000b2fcf95c7c0d8125b45990dbd3c4305349d29eef0235d77ec16c09de12d35b3856e186cf9a1a30fc2b23ce3ab68c28d8",
        "s": "unmasked:64:0x000000000000000000000000000000001a72ebdde34d88c1fa9554e0f19a653d80eb391d3e7f68950016f9c3a78101eb77e415a198144c27752042f524bc1bf9",
        "x": "unmasked:64:0x00000000000000000000000000000000ca230836b439d7011a9ea916cf60d89e394d8b7047e806616c30f2d8ee0e2beb5869de54b1cac6097b8294604877f3d1",
        "y": "unmasked:64:0x00000000000000000000000000000000aaafcad203afe2c268eef2d1d65e905d82b63bf3928c3e92cea028a9ec18818cc7e55880bf3aff6ec31ef079c181f90f",
    },
)

# Look for collisions of the output x_r between two separate public keys while needing the ok status
otbn_fi_sim_test(
    name = "p384_ecdsa_verify_pubkey_fi_test",
    timeout = "eternal",
    attack_mode = "collision",
    col_threshold = "0.75",
    collision_size = 48,
    collision_symbol = "x_r",
    fixed_instruction_count = False,
    ignore_outputs = ["0x0"],
    ok_size = 4,
    ok_symbol = "ok",
    ok_value = "0x739",
    tags = ["manual"],
    target = "//sw/otbn/crypto:run_p384",
    # Correct signature and public key A
    target_a_secrets = {
        "mode": "unmasked:4:0x0BD",
        "msg": "unmasked:64:0x00000000000000000000000000000000555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555",
        "r": "unmasked:64:0x00000000000000000000000000000000b2fcf95c7c0d8125b45990dbd3c4305349d29eef0235d77ec16c09de12d35b3856e186cf9a1a30fc2b23ce3ab68c28d8",
        "s": "unmasked:64:0x000000000000000000000000000000001a72ebdde34d88c1fa9554e0f19a653d80eb391d3e7f68950016f9c3a78101eb77e415a198144c27752042f524bc1bf9",
        "x": "unmasked:64:0x00000000000000000000000000000000ca230836b439d7011a9ea916cf60d89e394d8b7047e806616c30f2d8ee0e2beb5869de54b1cac6097b8294604877f3d1",
        "y": "unmasked:64:0x00000000000000000000000000000000aaafcad203afe2c268eef2d1d65e905d82b63bf3928c3e92cea028a9ec18818cc7e55880bf3aff6ec31ef079c181f90f",
    },
    # Same msg, r, s, but public key B (base point G)
    target_b_secrets = {
        "mode": "unmasked:4:0x0BD",
        "msg": "unmasked:64:0x00000000000000000000000000000000555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555",
        "r": "unmasked:64:0x00000000000000000000000000000000b2fcf95c7c0d8125b45990dbd3c4305349d29eef0235d77ec16c09de12d35b3856e186cf9a1a30fc2b23ce3ab68c28d8",
        "s": "unmasked:64:0x000000000000000000000000000000001a72ebdde34d88c1fa9554e0f19a653d80eb391d3e7f68950016f9c3a78101eb77e415a198144c27752042f524bc1bf9",
        "x": "unmasked:64:0x00000000000000000000000000000000aa87ca22be8b05378eb1c71ef320ad746e1d3b628ba79b9859f741e082542a385502f25dbf55296c3a545e3872760ab7",
        "y": "unmasked:64:0x000000000000000000000000000000003617de4a96262c6f5d9e98bf9292dc29f8f41dbd289a147ce9da3113b5f0b8c00a60b1ce1d7e819d7a431d7c90ea0e5f",
    },
)

# Look for collisions of the shared secret between two different public keys
otbn_fi_sim_test(
    name = "curve25519_ecdh_fi_test",
    timeout = "eternal",
    attack_mode = "collision",
    col_threshold = "0.75",
    collision_mode = "boolean",
    collision_size = 64,
    collision_symbol = "x25519_shared_key",
    fixed_instruction_count = True,
    ignore_outputs = ["0x0"],
    ok_size = 4,
    ok_symbol = "x25519_ok",
    ok_value = "0x739",
    tags = ["manual"],
    target = "//sw/otbn/crypto:run_curve25519",
    # Secret A
    target_a_secrets = {
        "mode": "unmasked:4:0x695",
        "ed25519_s0,ed25519_s1": "additive:32:0x112233445566778899aabbccddeeff00112233445566778899aabbccddeeff00:0x10000000000000000000000000000000000000000000000000000000000000000",
        "x25519_public_key": "unmasked:32:0x4c1cabd0a603a9103b35b326ec2466727c5fb124a4c19435db3030586768dbe6",
    },
    # Secret B (different private key, same public key)
    target_b_secrets = {
        "mode": "unmasked:4:0x695",
        "ed25519_s0,ed25519_s1": "additive:32:0x44776611003322ddccffeedd88bbaa5544776611003322ddccffeedd88bbaa55:0x10000000000000000000000000000000000000000000000000000000000000000",
        "x25519_public_key": "unmasked:32:0x4c1cabd0a603a9103b35b326ec2466727c5fb124a4c19435db3030586768dbe6",
    },
)

# # Look for collisions in RSA 512 decryption
otbn_fi_sim_test(
    name = "rsa_512_fi_test",
    timeout = "eternal",
    attack_mode = "collision",
    col_threshold = "0.75",
    collision_size = 64,
    collision_symbol = "inout",
    fixed_instruction_count = True,
    ignore_outputs = ["0x0"],
    ok_size = 4,
    ok_symbol = "ok",
    ok_value = "0x739",
    tags = ["manual"],
    target = "//sw/otbn/crypto:run_rsa",
    target_a_secrets = {
        "mode": "unmasked:4:0x3ad",  # MODE_RSA_512_MODEXP
        "rsa_n": "unmasked:64:0x906ce5d361397c1ce1f5b75760a23b20786e52ca82f66ec7216e982b5945a19afe4aba4e1c59d1aa020b035ef4c08da0658e9702c9bb46392d3b81ce594dec21",
        "rsa_d0": "unmasked:64:0x354d9c10865d447ebaac7fe326a9d65724726953c74d2e9098051a5b9148bcfed742487a13f0350dbb897a967fb872e83acd05430c8ba533fe8b2e91e902ef79",
        "rsa_d1": "unmasked:64:0x07618e6fa119246ed63e813a12581081b1adacc6e532f9369fc5289555113fcbca4943b2e02fc6bb722402a4a2a0a685b86b12799e910ab9242e9d8e49d29004",
        "inout": "unmasked:64:0xd487ce1eaf19922ad9b8a714e61a441c12e0c8b2bad640fb19488dec4f65d4d9259f4329e6f4590b9a164106cf6a659eb4862b21fb97d43588561712e8e5216a",
    },
    # Different ciphertext
    target_b_secrets = {
        "mode": "unmasked:4:0x3ad",
        "rsa_n": "unmasked:64:0x906ce5d361397c1ce1f5b75760a23b20786e52ca82f66ec7216e982b5945a19afe4aba4e1c59d1aa020b035ef4c08da0658e9702c9bb46392d3b81ce594dec21",
        "rsa_d0": "unmasked:64:0x354d9c10865d447ebaac7fe326a9d65724726953c74d2e9098051a5b9148bcfed742487a13f0350dbb897a967fb872e83acd05430c8ba533fe8b2e91e902ef79",
        "rsa_d1": "unmasked:64:0x07618e6fa119246ed63e813a12581081b1adacc6e532f9369fc5289555113fcbca4943b2e02fc6bb722402a4a2a0a685b86b12799e910ab9242e9d8e49d29004",
        "inout": "unmasked:64:0x81d29b4bfa4cc77f8cedf241b34f114947b59de7ef8315ae4c1dd8b91a30818c70ca167cb3a10c5ec44314539a3f30cbe1d37e74aec28160dd034247bdbe743f",
    },
)

# Look for collisions in RSA 512 decryption between two different exponents
otbn_fi_sim_test(
    name = "rsa_512_fi_exp_test",
    timeout = "eternal",
    attack_mode = "collision",
    col_threshold = "0.75",
    collision_size = 64,
    collision_symbol = "inout",
    fixed_instruction_count = True,
    ignore_outputs = ["0x0"],
    ok_size = 4,
    ok_symbol = "ok",
    ok_value = "0x739",
    tags = ["manual"],
    target = "//sw/otbn/crypto:run_rsa",
    target_a_secrets = {
        "mode": "unmasked:4:0x3ad",  # MODE_RSA_512_MODEXP
        "rsa_n": "unmasked:64:0x906ce5d361397c1ce1f5b75760a23b20786e52ca82f66ec7216e982b5945a19afe4aba4e1c59d1aa020b035ef4c08da0658e9702c9bb46392d3b81ce594dec21",
        "rsa_d0": "unmasked:64:0x354d9c10865d447ebaac7fe326a9d65724726953c74d2e9098051a5b9148bcfed742487a13f0350dbb897a967fb872e83acd05430c8ba533fe8b2e91e902ef79",
        "rsa_d1": "unmasked:64:0x07618e6fa119246ed63e813a12581081b1adacc6e532f9369fc5289555113fcbca4943b2e02fc6bb722402a4a2a0a685b86b12799e910ab9242e9d8e49d29004",
        "inout": "unmasked:64:0xd487ce1eaf19922ad9b8a714e61a441c12e0c8b2bad640fb19488dec4f65d4d9259f4329e6f4590b9a164106cf6a659eb4862b21fb97d43588561712e8e5216a",
    },
    # Same ciphertext, different exponent share (d0 modified)
    target_b_secrets = {
        "mode": "unmasked:4:0x3ad",
        "rsa_n": "unmasked:64:0x906ce5d361397c1ce1f5b75760a23b20786e52ca82f66ec7216e982b5945a19afe4aba4e1c59d1aa020b035ef4c08da0658e9702c9bb46392d3b81ce594dec21",
        "rsa_d0": "unmasked:64:0x6018c945d308112bef592ab673fc830271273cc092187bc5cd504ff0ec41deaa82171d2f46a56058ee7cc2fc2aee27bdeffd501659deff06aa3efbc4bc57ba29",
        "rsa_d1": "unmasked:64:0x07618e6fa119246ed63e813a12581081b1adacc6e532f9369fc5289555113fcbca4943b2e02fc6bb722402a4a2a0a685b86b12799e910ab9242e9d8e49d29004",
        "inout": "unmasked:64:0xd487ce1eaf19922ad9b8a714e61a441c12e0c8b2bad640fb19488dec4f65d4d9259f4329e6f4590b9a164106cf6a659eb4862b21fb97d43588561712e8e5216a",
    },
)

# Look for collisions in RSA 512 verification (different signatures)
otbn_fi_sim_test(
    name = "rsa_512_verify_fi_test",
    timeout = "eternal",
    attack_mode = "collision",
    col_threshold = "0.75",
    collision_size = 64,
    collision_symbol = "inout",
    fixed_instruction_count = True,
    ignore_outputs = ["0x0"],
    ok_size = 4,
    ok_symbol = "ok",
    ok_value = "0x739",
    tags = ["manual"],
    target = "//sw/otbn/crypto:run_rsa",
    target_a_secrets = {
        "mode": "unmasked:4:0x37f",  # MODE_RSA_512_MODEXP_F4
        "rsa_n": "unmasked:64:0x906ce5d361397c1ce1f5b75760a23b20786e52ca82f66ec7216e982b5945a19afe4aba4e1c59d1aa020b035ef4c08da0658e9702c9bb46392d3b81ce594dec21",
        "inout": "unmasked:64:0xd487ce1eaf19922ad9b8a714e61a441c12e0c8b2bad640fb19488dec4f65d4d9259f4329e6f4590b9a164106cf6a659eb4862b21fb97d43588561712e8e5216a",
    },
    # Different signature
    target_b_secrets = {
        "mode": "unmasked:4:0x37f",
        "rsa_n": "unmasked:64:0x906ce5d361397c1ce1f5b75760a23b20786e52ca82f66ec7216e982b5945a19afe4aba4e1c59d1aa020b035ef4c08da0658e9702c9bb46392d3b81ce594dec21",
        "inout": "unmasked:64:0x81d29b4bfa4cc77f8cedf241b34f114947b59de7ef8315ae4c1dd8b91a30818c70ca167cb3a10c5ec44314539a3f30cbe1d37e74aec28160dd034247bdbe743f",
    },
)

# Look for collisions in RSA 512 verification between two different public keys
otbn_fi_sim_test(
    name = "rsa_512_verify_fi_pubkey_test",
    timeout = "eternal",
    attack_mode = "collision",
    col_threshold = "0.75",
    collision_size = 64,
    collision_symbol = "inout",
    fixed_instruction_count = True,
    ignore_outputs = ["0x0"],
    ok_size = 4,
    ok_symbol = "ok",
    ok_value = "0x739",
    tags = ["manual"],
    target = "//sw/otbn/crypto:run_rsa",
    target_a_secrets = {
        "mode": "unmasked:4:0x37f",  # MODE_RSA_512_MODEXP_F4
        "rsa_n": "unmasked:64:0x906ce5d361397c1ce1f5b75760a23b20786e52ca82f66ec7216e982b5945a19afe4aba4e1c59d1aa020b035ef4c08da0658e9702c9bb46392d3b81ce594dec21",
        "inout": "unmasked:64:0xd487ce1eaf19922ad9b8a714e61a441c12e0c8b2bad640fb19488dec4f65d4d9259f4329e6f4590b9a164106cf6a659eb4862b21fb97d43588561712e8e5216a",
    },
    # Same signature, different public modulus (rsa_n modified)
    target_b_secrets = {
        "mode": "unmasked:4:0x37f",
        "rsa_n": "unmasked:64:0xc539b086346c2949b4a0e20235f76e752d3b079fd7a33b92743bcd7e0c10f4cfab1feffbc90c84ff5755560ba1955df530dbcd259cee136c778ed49b0c18b971",
        "inout": "unmasked:64:0xd487ce1eaf19922ad9b8a714e61a441c12e0c8b2bad640fb19488dec4f65d4d9259f4329e6f4590b9a164106cf6a659eb4862b21fb97d43588561712e8e5216a",
    },
)

# Look for collisions in 'R' with different nonces for Ed25519
otbn_fi_sim_test(
    name = "ed25519_sign_fi_nonce_test",
    timeout = "eternal",
    attack_mode = "collision",
    col_threshold = "0.75",
    collision_size = 32,
    collision_symbol = "ed25519_sig_R",
    fixed_instruction_count = True,
    ignore_outputs = ["0x0"],
    ok_size = 4,
    ok_symbol = "x25519_ok",
    ok_value = "0x0",
    tags = ["manual"],
    target = "//sw/otbn/crypto:run_curve25519",
    target_a_secrets = {
        "mode": "unmasked:4:0x669",
        "ed25519_s0,ed25519_s1": "additive:64:0x512233445566778899aabbccddeeff00112233445566778899aabbccddeeff00:0x1000000000000000000000000000000014def9dea2f79cd65812631a5cf5d3ed",
        "ed25519_r0,ed25519_r1": "additive:96:0x1111111111111111111111111111111111111111111111111111111111111111:0x1000000000000000000000000000000014def9dea2f79cd65812631a5cf5d3ed",
    },
    target_b_secrets = {
        "mode": "unmasked:4:0x669",
        "ed25519_s0,ed25519_s1": "additive:64:0x512233445566778899aabbccddeeff00112233445566778899aabbccddeeff00:0x1000000000000000000000000000000014def9dea2f79cd65812631a5cf5d3ed",
        "ed25519_r0,ed25519_r1": "additive:96:0x2222222222222222222222222222222222222222222222222222222222222222:0x1000000000000000000000000000000014def9dea2f79cd65812631a5cf5d3ed",
    },
)

# Ed25519 Verification FI test (message collision)
otbn_fi_sim_test(
    name = "ed25519_verify_fi_msg_collision_test",
    timeout = "eternal",
    attack_mode = "collision",
    collision_size = 32,
    collision_symbol = "ed25519_verify_rhs",
    fixed_instruction_count = True,
    ignore_outputs = ["0x0"],
    ok_size = 4,
    ok_symbol = "ed25519_verify_result",
    ok_value = "0x739",
    tags = ["manual"],
    target = "//sw/otbn/crypto:run_curve25519",
    target_a_secrets = {
        "mode": "unmasked:4:0x54E",
        "ed25519_hash_k": "unmasked:64:0x9f0e3ca07bee6837283462046ae8b109acf2337c37117420c7228a98dc5bf10ec2a4a7bc4df02282f0f34d280df15d037b82c32003dabdffe76f536b2b067127",
        "ed25519_sig_R": "unmasked:32:0x5501492265e073d874d9e5b81e7f87848a826e80cce2869072ac60c3004356e5",
        "ed25519_sig_S": "unmasked:32:0x0b107a8e4341516524be5b59f0f55bd26bb4f91c70391ec6ac3ba3901582b85f",
        "ed25519_public_key": "unmasked:32:0x1a5107f7681a02af2523a6daf372e10e3a0764c9d3fe4bd5b70ab18201985ad7",
    },
    target_b_secrets = {
        "mode": "unmasked:4:0x54E",
        "ed25519_hash_k": "unmasked:64:0xca5b69f52ebb3d627d6137513fbde45cf9a76629964421759277dfcd890ea45b97ff2df918a577d7a5a6187d58a408562ed79675568fe8aa22b2063e7e532472",
        "ed25519_sig_R": "unmasked:32:0x5501492265e073d874d9e5b81e7f87848a826e80cce2869072ac60c3004356e5",
        "ed25519_sig_S": "unmasked:32:0x0b107a8e4341516524be5b59f0f55bd26bb4f91c70391ec6ac3ba3901582b85f",
        "ed25519_public_key": "unmasked:32:0x1a5107f7681a02af2523a6daf372e10e3a0764c9d3fe4bd5b70ab18201985ad7",
    },
)

# Ed25519 Verification FI test (public key collision)
otbn_fi_sim_test(
    name = "ed25519_verify_fi_pubkey_collision_test",
    timeout = "eternal",
    attack_mode = "collision",
    collision_size = 32,
    collision_symbol = "ed25519_verify_rhs",
    fixed_instruction_count = True,
    ignore_outputs = ["0x0"],
    ok_size = 4,
    ok_symbol = "ed25519_verify_result",
    ok_value = "0x739",
    tags = ["manual"],
    target = "//sw/otbn/crypto:run_curve25519",
    target_a_secrets = {
        "mode": "unmasked:4:0x54E",
        "ed25519_hash_k": "unmasked:64:0x9f0e3ca07bee6837283462046ae8b109acf2337c37117420c7228a98dc5bf10ec2a4a7bc4df02282f0f34d280df15d037b82c32003dabdffe76f536b2b067127",
        "ed25519_sig_R": "unmasked:32:0x5501492265e073d874d9e5b81e7f87848a826e80cce2869072ac60c3004356e5",
        "ed25519_sig_S": "unmasked:32:0x0b107a8e4341516524be5b59f0f55bd26bb4f91c70391ec6ac3ba3901582b85f",
        "ed25519_public_key": "unmasked:32:0x1a5107f7681a02af2523a6daf372e10e3a0764c9d3fe4bd5b70ab18201985ad7",
    },
    target_b_secrets = {
        "mode": "unmasked:4:0x54E",
        "ed25519_hash_k": "unmasked:64:0x9f0e3ca07bee6837283462046ae8b109acf2337c37117420c7228a98dc5bf10ec2a4a7bc4df02282f0f34d280df15d037b82c32003dabdffe76f536b2b067127",
        "ed25519_sig_R": "unmasked:32:0x5501492265e073d874d9e5b81e7f87848a826e80cce2869072ac60c3004356e5",
        "ed25519_sig_S": "unmasked:32:0x0b107a8e4341516524be5b59f0f55bd26bb4f91c70391ec6ac3ba3901582b85f",
        "ed25519_public_key": "unmasked:32:0x5501492265e073d874d9e5b81e7f87848a826e80cce2869072ac60c3004356e5",
    },
)

# Look for collisions of output c_tilde_prime between two separate messages in ML-DSA-87 verify
otbn_fi_sim_test(
    name = "mldsa87_verify_msg_fi_test",
    timeout = "eternal",
    attack_mode = "collision",
    col_threshold = "0.75",
    collision_size = 64,
    collision_symbol = "mldsa87_verify_res_c_tilde_prime",
    fixed_instruction_count = False,
    ok_size = 4,
    ok_symbol = "mldsa87_verify_res_ok",
    ok_value = "0x7baf73d2",
    tags = ["manual"],
    target = "//sw/otbn/crypto/mldsa87:run_mldsa87",
    target_a_secrets = {
        "mldsa87_mode": "unmasked:4:0x1f9b0e52",
        "mldsa87_pk_rho": "unmasked:32:0x2c5196092f075794742e9e0eb2e6d461ae5a4a391c137008c483e3412427f485",
        "mldsa87_pk_t1": "unmasked:2560:0x1e57ffd9eeec962f4ddb70969f5b71799a1c3f01ebdb6729047ac66b1cf83884d5915c72278ba36c58058a880bf1c2c9e554fd703fc3a1ca5462b132fbb441b5630cbb258ad6d025716768c928097765e3b6b4f1a76b02128f06cae567b478566f7ad5ec2862c70b455db6a8cb400a6cccc5b48694f051a13bfdfb080af7a3997ef7620fea3bec390cfb92a7b06d600455250b7cde988007be49cfce31b0a70356cf24199973c761fb4a6df16cb201957ab529f788bc4e4b7d2a93c218655a3a58834860d42f44d00e0394e5f5f388de3b17f45bd0354ef1485a819a60a1ca90e11300b4f032eea2f3f48ea0fa7a1c2c6741f8e632ab8e6504a23eee02945ab659727a5676cc39e29159cfad12751ad6ab67978311c7d856f753941774fa16e4fd9cbe7339052726404f062679eaed4837ca3061e811dcf20fa9f95d755cc9163e03023a57cc5dcb7a5fa27f54365fd04d5803f393569af10e64dc0860ece3cdf44a4cd45f4201c03c8e671faa01a343be77f593ee67ca490f9594a8f8ab3b6055ba2ff9d69d75b0014cf74323215714dd5a9b18d64a7332115960442aefdfc19705a5ffb74fa1ba1b03b3b1d786ee85774d6d1f48d548ed2d92c72461ac71308ac63727a424f93c9899b456583b284886121da51a2cfecd756a66c64ad22af846b117a422ea18f1321d0aeca48bce64317227df1d7b4653370cd9aaccf8212a97441dcec5084e93387a1907a55aa7bac9c0c49eb39149bdb3286825f360ad6ef97f51f0ee9652cc0af916362546672ee7ff36a8958c0e80c630deb12f8698e8d96dc376b8db42b9e131d4dc95f061521223d5e5b50263aa10447f97eefde6c876c0b3c83323c7beec0800a5f5516924cb56786b79073f12cfc914879e68258b55f0252527b3838a9496e165aa69ac2ce60097fefb2ef3a66cc7ff7a10f2c64978674ffe535249feb74d90ccae15bb106b736638ede7056c67c3fdfca8fa93b989d6d796eb63375b3ef550d342e5d8625f33650e9340a991f50691b70db27064f20500c85ca297b1e97591ef7b7c831e7cd6041dd1979e5a6048ea596f07197d0daccae9ab4cb3deaeca53442455f8d7d74524b3923dd6646533e72cc1d2675c53de8cf5d33042b5f146347fc9306aafb847c333a9e968672462baa1a0ab08825ab4a891f1143664629d7232757aa4dd82660ed403e1d479b6cb183d664085f4b21237505f56af986078ca0074d446c9592605916379aa4154e2fb95d40fd049b0ed059aff7a873f28404e42f1f552e499d12283af9048004f35d58512a6fd3790951bf1f3e3c1695e9ea86e000517bdcc80a75f5455c2631e707221396576db292863a2e5f5d66ea7d1968ed1e3223a993bf596c58502735982294c747cce3fc84cbd8eacee7af6d1f68236690187559276bada10a9af2e86a5995be0d7814bfdad2ec6a1e787b7f33c875dcf8d274d7b40f33c1290917d6d28be6971886e8bbe40013b6629dea15953cced067fbdaf1cbf1f3199e8bd2325f665d8f9b272bad8bdc413a73fab9f1437988da960534092e9b960ace950aab4bf36665b1ca17a5e19f416e28c1657d69ecd5a3bc48fb82c68363dcdb4071ad80dc7d29064a5a1b6c38e78074f74f6062d5c34169fe5336164b855be0d25713b48b57a2f0dd902bc67741b6a3e014c434b7dfb056b8831f218c9e77d11decac71c82d2204db5208935974d71c8f1ae2e1d3165ae892969ba286a59566661c2360b5190c3c21cdcdfc06d34d9634abcd4fed6de6f8c6f58e235f109289f5adda55294f70a606df8a793d03f7d26b351ad77bb9e501e94c0ff0ad970050e1f80b5334de354d58368ac7da42a35465e0582e23cf0e078599ad1df1aeb880cb21d1e78ef056a7196c87560deb1fedc47186bbf8a6869ae867bd612d5dca7eb60cd8c638228a6d767871e6f270decfcb13ace7b5cb33970c22481f2e3b4cd7b9018d7f070666bd1f723697484bf428e0ddb1d77b32528c99a686b973b7b0fe98eb83aa3605ff878bb881eb63addc1c9f6ec018bf78de29483aa9fe6ec700aa742b33545adc542d21f11d3c3e41ef20df396b0aea57756cea61f3df613cca03b7c2536abc4131460fa283325b614b3587394a0125c717431356d85632478159b6c4683031781ddfcd197c8302002d294c4a29751d81b6c2de05d9a10e4048293288d315da744c6f2d6c6dceab056c45034083d5586a625cb32675e33af7635db41ed8db317acf1f42f983458cc61253aa44f0f74b651ab1fc02de346d5388a7fa838dc5710ce99900185fb04c9d7322d4b4a5fe23243f68636ed5ca4c7c6c0c1b756f12572f9005591db1628cb6744c7e20347433fd8eefddc10376e58f5cf20b678a6162d1852c16cc5206e354c345bcdbbcb99cadf9839e43f078190dc2d5f5933a0791feb625856a424367181da039e16a237965e58a15d632044daf5670be2b1d8009046ae77c362596f46d8f7d1afb399677672d7d63261cf80d482b2e8ec33bc97b7ecae22cf33cc17a2132794ad07904316f72f56c34f75c1b18195e6ab6e1980a2b6f01235a2b198bcea6fb03cc6b89a7f34580610aad49fa3feb0571bf519cd975216ec79e64e43700c2f30676dd2fc41bddc04cacb765579a6b84379d40f91201657df8dc70afada1987ce6461282fa603fd5a96564a7ddd15e2e4bdd300062ec2c800cd4ce4c235317b27369b99f41d7604a4fdc9c962543c5bfbcfb8df00160e596a053109c9e6f53b8f53fa881b0b9fbdf9f7882d2fa467055ab558ce854643e0e0e7aca5ef28b49a88e6707c5def11a1dd042987c543f335b4a0e0d4d1c8748488693ee1337fd753982b7c738d98ff7f8b50ab18b84e7a50255429cd749691e03b6e138215bcdbfa24d94d88e922ce3327d3a1777181a668b4fce5297124e44632661fdbf74544294b94d5651bf4aceac209f6730514c96246a313c9c705e2529dbfdc4be7c5dd64a342176331a8d6ab51e997174d28f393d39ec9b9d4ceab18553ade0e83785631c8d4850208acd7131c2bfbf2a963ab0a295d4221f29aa3c6b68f229d1c43bb6db647deff4b751c80c4308c4f12567c03b3e73833d230ff8f82048bd5438c1712bd81cd1ab4525273c6b21bd4de8fd94953b93ef255dc9ab7234bc0a3307810683ce5591baeeafc58d0ea57b95bc8237afefccd028ac27f17ab3618889172023b9d7ffe835e18a5f73b2320a85bd596c7f7019a3d711f8448f9e0db7120136a2e698e4d5573ec9c51b897f52c24414b20b69e81cd2eb1f4d39a7984d5d142a3c8ca07a9d0547d0eee824b89f32229642f94bf16fd8d462b89ea6f760ff9e5d7947b2d049bb4e96ced005b4889b066265094a7a96233d3fea56eda66d31551f0cb2e176d5adce7870406559007d5cdea752018c356d4c28151ac7e82965383a51a378dcf91b7b0e040950fa37b964bb9889f083e9f26f6b402313f1dfd773d569225651f298c94a103a1378b44cc2d3767ca7103fd954f94e983bca9636b1e96eda50fdaf91fb26db8b7798baecaf9066828118a8a1bbd311ffc386c3574c80e50c5e53252fcf4a16a3654b9ca4b0f22e8e4dcf5107d7537891dc4e2",
        "mldsa87_sig_c_tilde": "unmasked:64:0x568cce1c192c26b2c7d6de7bbc97854bde83c51a0c5690328d88887ac37976e28cf479c48d68896c7039689621f8127f409eac80074054a8e5d22535e020419a",
        "mldsa87_sig_z": "unmasked:4480:0x6471bda438d7ff0ebe8b6d3c5822cb583fd8b6d3cd8b3ffdf2c740a311882de0c0c232569dff90e29ce6db5ff7c0d3cedc5cafe9f61344efe2d291b26768fc0a1729a378c3c9419499e47a45d1482bb3cc72af3e8a4e252549e6753e4567ffe56b6bcfd1b15ba1ce7cd3ba06dbaccf9c35a262398dfe08d7da2d06ad5eaf0a133ad8212ce6db8fa05d3a2b78701f66307f7f023ac7db883a175bc5de758ef21b73326ea2a870e4e5991022f38011895a44f4397414453971fa014398e1a08d3d53c10262969212674ab3eeada35c8276027e8cbab4514cc66e0c2ed7e3049aa0c22c6f955eae4d5f5528129f0a209bcc808503378a8314bdda26df433e367e4a1df81f8bba540bfd1c21f2244372e7b3983604495f3b3301045feadf311da31aa2c84e3426ff271df6b6c0e1f7a4934f6c09445a73a82f3b376a0940013b8f77528e06d8c4db37d03c017dd3a0008b90fab5953d6e65359169d8dbc51c7449aaf59db0e978f9a2664ce1ab29019fdf456ae186f142cbaf7ba25deed9fe864eff9ed21fae723f63f0a612b32ebd3eb01c6cb3d17c1bc73a1bca8b7e9e09be854241e5b9e7185d4ddb0513bfa5ad15be32a34bf2e58906815b69e055a4ba6d9d5ceaea19fe70f0f522ad4ac0b503b90725275130ea12313bf6ea6d16f4070c85599cfac4cb7464624a1dfee920e111e1533134c2b2cd651f5a3e1e7d4bfe4cc07b0b1f99190b9255345657641b19eae2289711d22ded15e7a04f38a042efbc9bb9ea09a88d06f9dde7cba39275a946f267d70e36a60731d20099fa355dc9ae2340a780e47086c6c534c8f7919235ce9472b3895321063aa99f49a335bb0f70444fe4605392547ee7f8267192b56b7b77d990e6f94c63cf34d4b7996d28de2642c719c0e362e6c4e0a775112a326e4e7c75b8a264bd72bf0753f8e7f828e550d04248d73ac088f7dbf49e9b40e79d3044522f2f8f878ac358ba862192ac1f116dc6fcbb7c79285e6196e71732aee5fc7e39aa122cacd47eee7089d615e4d26fe3d0967609ff9bd2ab60bc7412e6cf361d27591f3a9cac6a663f26f6c6f09c4bbfe8b11ed53fb1d2a18b8d9aa00ca6a290fb8d230b1653015fbe0f085944e61cde7befc5968888cb0100c1af9ab7142397ac3752636f6475c00109c7ad656fc9c2438eae823589845938228b2f1c4b72a3aa162de94b1968c6e8be7221c49a2df6ea94aed1bb3ee32293cba98e1a64d0c531be8c73d1abf377bd179d980b0b044f4393f01d79ad60abd79f67c5c74c5c58ad53db0cebd007a1f022dbd12627fc16e55c8f10943e5edd21a50dd72d53b494bc0af5f1d5536cfce96847207b0cbbc3803b3b375a6392db410e348658e79b4a52d34b450a2c0fd7dd428c046eff5f73748d704d4ded7f352e6c6cac00044ded53e3a57aecb2fd1bdb8b38451ff72ec531016285cb9ad950a4a9afa4f17f54e92722fd72a4fe8eb54d01334a7a165d944f1ae741c6d8de1565f0d72f39dad98eb0a86a9545569521aff20a00eb35f258454e63e242a109a5c2dfe46a9677e8baa77d4e839566fcb791be765e0e58f1b78f1a8898b321b1890499c9fa19fb7a1d19abfd1e5bb69fe20538957a8d91167f9405c45b6834b15a373cfd124d93891b03fb9c0b493414c6322936a4066f06d49407446840092cacebb4118a70b924605dad636506a5c90bbbdd5f3fc997699e2ab517098cb1d5e7cb8e933cb462511f10992e48ef9e3c130cdc3d49850443eb1681ff319fa768e21af05012d1c58f08f4678445e56c32655952fe1c69990fb8e1b77e6e7009ca74ab23230052f49603d4c10a33c4a18322b28f2de3c2fde91275117796f0b594f524688de8dda04894638c196abac4e66f3f912e54214ff69fdd87861f4a024b1c22d0cc8d93d52ae93c5ef7f8290aa7e00a956356508a44238269eb7c21c15455d898329e4a64a678342dcb669ae0d2ec74ea255f3c913801650b4aaddd0552e77a672beb80afce8350cbae28d3fad8d1d625acc28a100631353468cee54ff533653f6320bb46e02e20d9eef0a3219671de2117632cb3c329c88427c56a22489d79cc82e2ef25bf5c5b84ac21eeca92c5c31d14e4f8c52c45b19670ef63fd456f29df2b0fa4fa81345bec7e214a0ca613fd21f6469c7b7d6eea57c09e3978d1bbb0f40e9f81c266cc176777e387e5421135e6e7fe24d26ec1494999f1de1b2599de21160b44eea39e79e01b6922990ddaa3d61a49c53f30ca334012e1f8ebbd44c5e8f5f6a70b6a30c307efd0c8cf86d79ec64545672985bbfe2c8b423a7fe3a5d30dac7bffdf6fcb85ee93655d35ca16407ebf2efaf7dca3e0e6d2773cca8d0c2be72c3973cc8d1409d7750acddfed1a9518f08678ae1b7d09f768a3c558bf5991e99fef7785434e1101d63ec8d4563616d51afeb529de0caef7f668e1ed0eb7ac16d7c83f5afa3d9ad5ea09082aea319adfea34c60b59a70bb06ab7b3e2cb37fc47b35b9e423cab2c231303869aad84ba4a2a3a83f91ed54c0c505324d7873aa11d090d87d0c51e09acd98c6a0880ceec62103d77478ce1b39df386c7fd0eab30a42d6c3d00b24f6de27ade1837d0efee873deee9246e35e018fde8fcb07ebebd8fcc5e5142b3c8e05650f34903f92b73e0d14f41c8c5fe640b4ed9db1954b7f50e0cdc0562a7123f4094d4693339be70324b3e883de94b118140fd82757d9df2344ec7a0078d5088aaf0762a0d03b1580f672dfe84c7eed03d6f9e44bfea467f56a5cbf48828ebdd67f13b819019c57f48c04221dede93a0beb6f0a3a0508f8771cd9ad551c6c73951b3082e7c553c23cf6a8ab06312819d0f5907c37aa7c951ca4f6372303d700217b0874b9eff07cda62eafe95115271b3f4ee155e5bdddcee92d04ee0f6ed702f179622b3c77404238120a8cc51a1db18c337ceb793870c8590dd7e7d9c6c02cd7919c97131b5f7b72b9bbe848bcf90670312f086e79c5ff4520f8fbce916eca28664244672f7511cbc0fae092ab2563acb40cd42f9f6ad5306c786fa78ad60a687d4147cd16e475b961681fdc4dbd7e788cf68964b50db3902d1f34e4d98ce9eb89cb1dc1a9c8a2f5faf23162e8629d1941be17a2ec72f317f9105de5b4a848526f617a888e5b11e65af9e62dbacbf55c2e20d0a4e8c439eb2035749ecd109ac3c65bff0ed21564156ce29d76f8f0f5e7a7c827426aef160e26eacd3cff4474ae1f533472c4d95be0dfe3f59666072ff9d4d44e8faa338fa42f812c41053c667faf6fb793e6beb556db16e4e7a7dfabaae687d74e2edd2ffcd68da6374fc1c0af692dafb176b2e0a7c3bfd8cd8d73d13728ee6f88aae0d68a86c4da087e208069b28168b68af87d523d30aac54481f3faa71b30e9ebe43a38184e2a1d52d2fde7eab9d1560989e7d33b12cabf15dec1860463fa46527311cc5d39c8a6889fe6f7c3e361ae0f48125eb484a41accf7436a877dae6bb94d567bb2d1d6a5d4bd4f33aaeb9dc577e5ec2e30c2b62a4639d6ec7f0ad068a9bd47ea0149409e30867ed9f490396b81d5cbfab8ed5439cc62cb8672ce7d4c3338b726a9000769726efaf78073003dc9673801e0a7afe1fcfc79b53383e2c191e81a7ad956bfc5073e11b940a76e3c01f47aea6cfa5cbe793f6162b6c0cb752272a48fd2cfb4b054f9b9b0e52cdc9e6fca0a4dc3034076a587e76af237e573e4e3d4defc82a9bd8445bb8477e41aba600b204707b7763b962e2ec565534cf8c1c1f60055e30d6a2cb94409d3738d9e55ca174a5a872d96735b305c9ac8ce426fdcdb8b33b8b658a44b84b41ea1706e7241bbfe32ae02d6772acbb9792ea0d1243f9afb214eacb94dc77a3cf49f47f49bf8bc99f05dc68a3e3f5634d8e6452cd3e841c4e58c685751684d2662448632dfe7c94d1b2855198ef7500e0e409f487b354986c0ade5e547f7003d995a4127071e2ddc7e94b5fd5bfb65d15d12afb12da5fd46bccb093722517c476d5976f86de3ed733e875d8b6fb309bc5381e2abd7d977bef09b288e5902cfcf2d49ed7b83b876069c1d4ab7803bedd338a94816ff7a663f19ac2840ad8b5d09a3b21b73ad74e447ff932ad099de114a6ed4e0a1e1b1f323608737b8b6ff8fd2347d43d5f70dc5ab8adf74a4b6561cad912c134929f28de93dd53299c4bd7eb8e067a968d98e9cac33485864d44d420b12d767f67ca715216f88bb3a466c8ed893b786979aadea24fd50867134bb064f231491bba35ceb6f37a53f26ab6d1ac1b3dfd55f6877579fba0205783541fa943c18f9403eda7fb255ea6fcf5bd6f0413ad5eaadce9283fa0bab346f571b6711c2a4c922873eb29f3886db6be082e4b8e8b7941512b5c9b5752549c4533a19d94619eddd0cece999cab55a6a92e1ea604ce7d9b3ef552631690da37a080230f1a73958142c171ae1b2eade9fdb6702068aa72c84615889b1f6775bd519f55e67c9101fb16aec3088a5359b99d761843f705e5937db34aa5308729c0c14ca5739b858a747ab6387eacfc7f8a030dfe1bb466759c3a31994ea1b32bd4f0f356c9a38e9b04951703cedef1131980629ffc0448b227c4e01ff79c13d03fa5bf2909d7a8970d6bd61767f5a61b7e5a2a0afed361f964527fe876cb10f44398663e44809948722951f1c38cbe3fadee10084b5f13985bf0605c8250d8cc0e6200937aaebb271f70693c5222ea5226ef77e1ae7deceb4a82067626b68f6c7ee85cf5e1073ed1cb1e94d3fd0769d258beb31ae1c2b6103b7709b1d548b12ad7e557b1b248747565a331500db0f095ebb08c1a6014f16a814dcfecd4564ac50ef0d764346f3dc1c457c230f29614cca4d80ffe64f33af931d8532850c473cfae0f8661bd75351ef745bdd12ac6cc0538715d00899508c232346f6933cd003b2cf78f7df74424a54f4576599ca3723f1a395336e01809af575f3aaf3f9a3bdfc9f0cf14b3e35fb93ff802422d0779765552603bf0caf6a8b7d840cdb74e7a143bcc1363a659ece36eed17f181f7f5dd4e88826b4632bd813cca8f14a449f6ce973e786db1f77d1018fdb14a3f007f7afdfb115ad18a2b2f5ce87df736b5e891d8322d3a2c0c24606bba0e1a860ea87fa687ab15a56eb559f0030f4ea9dc236bc975e70cde5ee759ac6e9f8a7e64875b416ff4961c3f0a5f8a5096d4aeb184bef9c476aee3b08c84fd7ac88a3fb0fd3e30b00e11fd175151e65c7f27261d083b0c0e62673479bec2266221ea6640bdf9cdf7df9f14450d9b7a8a53b12627d6a0ef14c02796b0a7889f06f8ac90fae08c27efd1062942018cc158e69862c7e75a0c26d36887c61b08c5e185e8e8f98d3f9252b9054efcc6073646926cb5c68886a419a020425034afdfecb76adf76f71c93620bee78d73b6203175864296712bac19b730c9d043a8b0ae7afe1ad61265a309976fcdfe3251423bafc2e6bf30038c661a3b8bcb84ac0c8675d30598017cc97ad7d156a43fe7287b2ebd639c97b5194f25226632edc657ddab8ed29f34b4eec5fd837d467c901c13aaa1a3159950a1a90d56df0a48a78be643b4023bfe51509b54a1127834b34f9f5ceda6e3cbe66aa11aeec7ff6671b52b7ac4e7ab8099b7646fc11ac4a16188a86ef0e3345c8a0cb220a5bbba8521ee5ca61b55966f618ed45dc3a18425a1b9e86a06b5bb84e29badfde55eba89b68636cb96e91c3bc654b16c5fae17163e44eed2f9e9b6ff2bc99fdc95335d030b3b9911cd5150022b09c9bf5abb0e0ed4eb4227af5eecb2bc3acce0a3aa79b5abd0609cbffdb7b9b26cb110ed4623671727787589008847a79e8b277170eb21f11befb410aa5d903b21e7eac84440e2cd4acb150984e4066ea7c8ab008cf14572b76784b35fbe57e8359bfb762b05121e0841e37ec1ae8e93e7ab15c28ac01cc4b0e8a6958bea8cb2628c632dd202d30a4d1676aed098d5e2b2082393d8bfcb3c024f0594fad7317ef4a08f11e81b6faa2d35267a2bb569089acf7ecfe7d969346415c2fdbbecf25e7272cb1f04fe99b71276317fbe8c426a326510fa898e7c45fdddd16e96dc79427148ba203d0677be7decb02edb28f2985ff15083e97062db05a9e50f19fc05a33c1b11cb07d5fb4096a81bf39a0b9c52dd79e60287136454423861fbdc79f663076a4b9abd38d2c065f1419833d007d2e7543f4755fc3c477df46bf3e0e6743a95dd46a0cef1518e5995be8405cc6170ebf04c0b34aa010236c15edb4f0cddc0d2c0e4acf43717346e0356428907407d89d6c6d44d1f8fa64c586b921a25b03661b3eedd64303272c2a6d67c655a51b25383f8ce94",
        "mldsa87_sig_h": "unmasked:83:0x342c28231c1a0f070000000000000000000000000000000000000000000000b69e9d9c3c3b2905ede0ae3ee2ab989594f2e0c5b9b56b238e25f2e7e4d5b2978b7c62612aa3876968644b1511efe7caae786000",
        "mldsa87_mu": "unmasked:64:0x3a8119e4805ee48dbf8614312c78bcf08d561b85242e20a7c49d599759aec80acbfc2606f1a7c9d960a8cc88199d64c9d7f1b4a621e198874c7cefa29416fff8",
    },
    target_b_secrets = {
        "mldsa87_mode": "unmasked:4:0x1f9b0e52",
        "mldsa87_pk_rho": "unmasked:32:0x2c5196092f075794742e9e0eb2e6d461ae5a4a391c137008c483e3412427f485",
        "mldsa87_pk_t1": "unmasked:2560:0x1e57ffd9eeec962f4ddb70969f5b71799a1c3f01ebdb6729047ac66b1cf83884d5915c72278ba36c58058a880bf1c2c9e554fd703fc3a1ca5462b132fbb441b5630cbb258ad6d025716768c928097765e3b6b4f1a76b02128f06cae567b478566f7ad5ec2862c70b455db6a8cb400a6cccc5b48694f051a13bfdfb080af7a3997ef7620fea3bec390cfb92a7b06d600455250b7cde988007be49cfce31b0a70356cf24199973c761fb4a6df16cb201957ab529f788bc4e4b7d2a93c218655a3a58834860d42f44d00e0394e5f5f388de3b17f45bd0354ef1485a819a60a1ca90e11300b4f032eea2f3f48ea0fa7a1c2c6741f8e632ab8e6504a23eee02945ab659727a5676cc39e29159cfad12751ad6ab67978311c7d856f753941774fa16e4fd9cbe7339052726404f062679eaed4837ca3061e811dcf20fa9f95d755cc9163e03023a57cc5dcb7a5fa27f54365fd04d5803f393569af10e64dc0860ece3cdf44a4cd45f4201c03c8e671faa01a343be77f593ee67ca490f9594a8f8ab3b6055ba2ff9d69d75b0014cf74323215714dd5a9b18d64a7332115960442aefdfc19705a5ffb74fa1ba1b03b3b1d786ee85774d6d1f48d548ed2d92c72461ac71308ac63727a424f93c9899b456583b284886121da51a2cfecd756a66c64ad22af846b117a422ea18f1321d0aeca48bce64317227df1d7b4653370cd9aaccf8212a97441dcec5084e93387a1907a55aa7bac9c0c49eb39149bdb3286825f360ad6ef97f51f0ee9652cc0af916362546672ee7ff36a8958c0e80c630deb12f8698e8d96dc376b8db42b9e131d4dc95f061521223d5e5b50263aa10447f97eefde6c876c0b3c83323c7beec0800a5f5516924cb56786b79073f12cfc914879e68258b55f0252527b3838a9496e165aa69ac2ce60097fefb2ef3a66cc7ff7a10f2c64978674ffe535249feb74d90ccae15bb106b736638ede7056c67c3fdfca8fa93b989d6d796eb63375b3ef550d342e5d8625f33650e9340a991f50691b70db27064f20500c85ca297b1e97591ef7b7c831e7cd6041dd1979e5a6048ea596f07197d0daccae9ab4cb3deaeca53442455f8d7d74524b3923dd6646533e72cc1d2675c53de8cf5d33042b5f146347fc9306aafb847c333a9e968672462baa1a0ab08825ab4a891f1143664629d7232757aa4dd82660ed403e1d479b6cb183d664085f4b21237505f56af986078ca0074d446c9592605916379aa4154e2fb95d40fd049b0ed059aff7a873f28404e42f1f552e499d12283af9048004f35d58512a6fd3790951bf1f3e3c1695e9ea86e000517bdcc80a75f5455c2631e707221396576db292863a2e5f5d66ea7d1968ed1e3223a993bf596c58502735982294c747cce3fc84cbd8eacee7af6d1f68236690187559276bada10a9af2e86a5995be0d7814bfdad2ec6a1e787b7f33c875dcf8d274d7b40f33c1290917d6d28be6971886e8bbe40013b6629dea15953cced067fbdaf1cbf1f3199e8bd2325f665d8f9b272bad8bdc413a73fab9f1437988da960534092e9b960ace950aab4bf36665b1ca17a5e19f416e28c1657d69ecd5a3bc48fb82c68363dcdb4071ad80dc7d29064a5a1b6c38e78074f74f6062d5c34169fe5336164b855be0d25713b48b57a2f0dd902bc67741b6a3e014c434b7dfb056b8831f218c9e77d11decac71c82d2204db5208935974d71c8f1ae2e1d3165ae892969ba286a59566661c2360b5190c3c21cdcdfc06d34d9634abcd4fed6de6f8c6f58e235f109289f5adda55294f70a606df8a793d03f7d26b351ad77bb9e501e94c0ff0ad970050e1f80b5334de354d58368ac7da42a35465e0582e23cf0e078599ad1df1aeb880cb21d1e78ef056a7196c87560deb1fedc47186bbf8a6869ae867bd612d5dca7eb60cd8c638228a6d767871e6f270decfcb13ace7b5cb33970c22481f2e3b4cd7b9018d7f070666bd1f723697484bf428e0ddb1d77b32528c99a686b973b7b0fe98eb83aa3605ff878bb881eb63addc1c9f6ec018bf78de29483aa9fe6ec700aa742b33545adc542d21f11d3c3e41ef20df396b0aea57756cea61f3df613cca03b7c2536abc4131460fa283325b614b3587394a0125c717431356d85632478159b6c4683031781ddfcd197c8302002d294c4a29751d81b6c2de05d9a10e4048293288d315da744c6f2d6c6dceab056c45034083d5586a625cb32675e33af7635db41ed8db317acf1f42f983458cc61253aa44f0f74b651ab1fc02de346d5388a7fa838dc5710ce99900185fb04c9d7322d4b4a5fe23243f68636ed5ca4c7c6c0c1b756f12572f9005591db1628cb6744c7e20347433fd8eefddc10376e58f5cf20b678a6162d1852c16cc5206e354c345bcdbbcb99cadf9839e43f078190dc2d5f5933a0791feb625856a424367181da039e16a237965e58a15d632044daf5670be2b1d8009046ae77c362596f46d8f7d1afb399677672d7d63261cf80d482b2e8ec33bc97b7ecae22cf33cc17a2132794ad07904316f72f56c34f75c1b18195e6ab6e1980a2b6f01235a2b198bcea6fb03cc6b89a7f34580610aad49fa3feb0571bf519cd975216ec79e64e43700c2f30676dd2fc41bddc04cacb765579a6b84379d40f91201657df8dc70afada1987ce6461282fa603fd5a96564a7ddd15e2e4bdd300062ec2c800cd4ce4c235317b27369b99f41d7604a4fdc9c962543c5bfbcfb8df00160e596a053109c9e6f53b8f53fa881b0b9fbdf9f7882d2fa467055ab558ce854643e0e0e7aca5ef28b49a88e6707c5def11a1dd042987c543f335b4a0e0d4d1c8748488693ee1337fd753982b7c738d98ff7f8b50ab18b84e7a50255429cd749691e03b6e138215bcdbfa24d94d88e922ce3327d3a1777181a668b4fce5297124e44632661fdbf74544294b94d5651bf4aceac209f6730514c96246a313c9c705e2529dbfdc4be7c5dd64a342176331a8d6ab51e997174d28f393d39ec9b9d4ceab18553ade0e83785631c8d4850208acd7131c2bfbf2a963ab0a295d4221f29aa3c6b68f229d1c43bb6db647deff4b751c80c4308c4f12567c03b3e73833d230ff8f82048bd5438c1712bd81cd1ab4525273c6b21bd4de8fd94953b93ef255dc9ab7234bc0a3307810683ce5591baeeafc58d0ea57b95bc8237afefccd028ac27f17ab3618889172023b9d7ffe835e18a5f73b2320a85bd596c7f7019a3d711f8448f9e0db7120136a2e698e4d5573ec9c51b897f52c24414b20b69e81cd2eb1f4d39a7984d5d142a3c8ca07a9d0547d0eee824b89f32229642f94bf16fd8d462b89ea6f760ff9e5d7947b2d049bb4e96ced005b4889b066265094a7a96233d3fea56eda66d31551f0cb2e176d5adce7870406559007d5cdea752018c356d4c28151ac7e82965383a51a378dcf91b7b0e040950fa37b964bb9889f083e9f26f6b402313f1dfd773d569225651f298c94a103a1378b44cc2d3767ca7103fd954f94e983bca9636b1e96eda50fdaf91fb26db8b7798baecaf9066828118a8a1bbd311ffc386c3574c80e50c5e53252fcf4a16a3654b9ca4b0f22e8e4dcf5107d7537891dc4e2",
        "mldsa87_sig_c_tilde": "unmasked:64:0x568cce1c192c26b2c7d6de7bbc97854bde83c51a0c5690328d88887ac37976e28cf479c48d68896c7039689621f8127f409eac80074054a8e5d22535e020419a",
        "mldsa87_sig_z": "unmasked:4480:0x6471bda438d7ff0ebe8b6d3c5822cb583fd8b6d3cd8b3ffdf2c740a311882de0c0c232569dff90e29ce6db5ff7c0d3cedc5cafe9f61344efe2d291b26768fc0a1729a378c3c9419499e47a45d1482bb3cc72af3e8a4e252549e6753e4567ffe56b6bcfd1b15ba1ce7cd3ba06dbaccf9c35a262398dfe08d7da2d06ad5eaf0a133ad8212ce6db8fa05d3a2b78701f66307f7f023ac7db883a175bc5de758ef21b73326ea2a870e4e5991022f38011895a44f4397414453971fa014398e1a08d3d53c10262969212674ab3eeada35c8276027e8cbab4514cc66e0c2ed7e3049aa0c22c6f955eae4d5f5528129f0a209bcc808503378a8314bdda26df433e367e4a1df81f8bba540bfd1c21f2244372e7b3983604495f3b3301045feadf311da31aa2c84e3426ff271df6b6c0e1f7a4934f6c09445a73a82f3b376a0940013b8f77528e06d8c4db37d03c017dd3a0008b90fab5953d6e65359169d8dbc51c7449aaf59db0e978f9a2664ce1ab29019fdf456ae186f142cbaf7ba25deed9fe864eff9ed21fae723f63f0a612b32ebd3eb01c6cb3d17c1bc73a1bca8b7e9e09be854241e5b9e7185d4ddb0513bfa5ad15be32a34bf2e58906815b69e055a4ba6d9d5ceaea19fe70f0f522ad4ac0b503b90725275130ea12313bf6ea6d16f4070c85599cfac4cb7464624a1dfee920e111e1533134c2b2cd651f5a3e1e7d4bfe4cc07b0b1f99190b9255345657641b19eae2289711d22ded15e7a04f38a042efbc9bb9ea09a88d06f9dde7cba39275a946f267d70e36a60731d20099fa355dc9ae2340a780e47086c6c534c8f7919235ce9472b3895321063aa99f49a335bb0f70444fe4605392547ee7f8267192b56b7b77d990e6f94c63cf34d4b7996d28de2642c719c0e362e6c4e0a775112a326e4e7c75b8a264bd72bf0753f8e7f828e550d04248d73ac088f7dbf49e9b40e79d3044522f2f8f878ac358ba862192ac1f116dc6fcbb7c79285e6196e71732aee5fc7e39aa122cacd47eee7089d615e4d26fe3d0967609ff9bd2ab60bc7412e6cf361d27591f3a9cac6a663f26f6c6f09c4bbfe8b11ed53fb1d2a18b8d9aa00ca6a290fb8d230b1653015fbe0f085944e61cde7befc5968888cb0100c1af9ab7142397ac3752636f6475c00109c7ad656fc9c2438eae823589845938228b2f1c4b72a3aa162de94b1968c6e8be7221c49a2df6ea94aed1bb3ee32293cba98e1a64d0c531be8c73d1abf377bd179d980b0b044f4393f01d79ad60abd79f67c5c74c5c58ad53db0cebd007a1f022dbd12627fc16e55c8f10943e5edd21a50dd72d53b494bc0af5f1d5536cfce96847207b0cbbc3803b3b375a6392db410e348658e79b4a52d34b450a2c0fd7dd428c046eff5f73748d704d4ded7f352e6c6cac00044ded53e3a57aecb2fd1bdb8b38451ff72ec531016285cb9ad950a4a9afa4f17f54e92722fd72a4fe8eb54d01334a7a165d944f1ae741c6d8de1565f0d72f39dad98eb0a86a9545569521aff20a00eb35f258454e63e242a109a5c2dfe46a9677e8baa77d4e839566fcb791be765e0e58f1b78f1a8898b321b1890499c9fa19fb7a1d19abfd1e5bb69fe20538957a8d91167f9405c45b6834b15a373cfd124d93891b03fb9c0b493414c6322936a4066f06d49407446840092cacebb4118a70b924605dad636506a5c90bbbdd5f3fc997699e2ab517098cb1d5e7cb8e933cb462511f10992e48ef9e3c130cdc3d49850443eb1681ff319fa768e21af05012d1c58f08f4678445e56c32655952fe1c69990fb8e1b77e6e7009ca74ab23230052f49603d4c10a33c4a18322b28f2de3c2fde91275117796f0b594f524688de8dda04894638c196abac4e66f3f912e54214ff69fdd87861f4a024b1c22d0cc8d93d52ae93c5ef7f8290aa7e00a956356508a44238269eb7c21c15455d898329e4a64a678342dcb669ae0d2ec74ea255f3c913801650b4aaddd0552e77a672beb80afce8350cbae28d3fad8d1d625acc28a100631353468cee54ff533653f6320bb46e02e20d9eef0a3219671de2117632cb3c329c88427c56a22489d79cc82e2ef25bf5c5b84ac21eeca92c5c31d14e4f8c52c45b19670ef63fd456f29df2b0fa4fa81345bec7e214a0ca613fd21f6469c7b7d6eea57c09e3978d1bbb0f40e9f81c266cc176777e387e5421135e6e7fe24d26ec1494999f1de1b2599de21160b44eea39e79e01b6922990ddaa3d61a49c53f30ca334012e1f8ebbd44c5e8f5f6a70b6a30c307efd0c8cf86d79ec64545672985bbfe2c8b423a7fe3a5d30dac7bffdf6fcb85ee93655d35ca16407ebf2efaf7dca3e0e6d2773cca8d0c2be72c3973cc8d1409d7750acddfed1a9518f08678ae1b7d09f768a3c558bf5991e99fef7785434e1101d63ec8d4563616d51afeb529de0caef7f668e1ed0eb7ac16d7c83f5afa3d9ad5ea09082aea319adfea34c60b59a70bb06ab7b3e2cb37fc47b35b9e423cab2c231303869aad84ba4a2a3a83f91ed54c0c505324d7873aa11d090d87d0c51e09acd98c6a0880ceec62103d77478ce1b39df386c7fd0eab30a42d6c3d00b24f6de27ade1837d0efee873deee9246e35e018fde8fcb07ebebd8fcc5e5142b3c8e05650f34903f92b73e0d14f41c8c5fe640b4ed9db1954b7f50e0cdc0562a7123f4094d4693339be70324b3e883de94b118140fd82757d9df2344ec7a0078d5088aaf0762a0d03b1580f672dfe84c7eed03d6f9e44bfea467f56a5cbf48828ebdd67f13b819019c57f48c04221dede93a0beb6f0a3a0508f8771cd9ad551c6c73951b3082e7c553c23cf6a8ab06312819d0f5907c37aa7c951ca4f6372303d700217b0874b9eff07cda62eafe95115271b3f4ee155e5bdddcee92d04ee0f6ed702f179622b3c77404238120a8cc51a1db18c337ceb793870c8590dd7e7d9c6c02cd7919c97131b5f7b72b9bbe848bcf90670312f086e79c5ff4520f8fbce916eca28664244672f7511cbc0fae092ab2563acb40cd42f9f6ad5306c786fa78ad60a687d4147cd16e475b961681fdc4dbd7e788cf68964b50db3902d1f34e4d98ce9eb89cb1dc1a9c8a2f5faf23162e8629d1941be17a2ec72f317f9105de5b4a848526f617a888e5b11e65af9e62dbacbf55c2e20d0a4e8c439eb2035749ecd109ac3c65bff0ed21564156ce29d76f8f0f5e7a7c827426aef160e26eacd3cff4474ae1f533472c4d95be0dfe3f59666072ff9d4d44e8faa338fa42f812c41053c667faf6fb793e6beb556db16e4e7a7dfabaae687d74e2edd2ffcd68da6374fc1c0af692dafb176b2e0a7c3bfd8cd8d73d13728ee6f88aae0d68a86c4da087e208069b28168b68af87d523d30aac54481f3faa71b30e9ebe43a38184e2a1d52d2fde7eab9d1560989e7d33b12cabf15dec1860463fa46527311cc5d39c8a6889fe6f7c3e361ae0f48125eb484a41accf7436a877dae6bb94d567bb2d1d6a5d4bd4f33aaeb9dc577e5ec2e30c2b62a4639d6ec7f0ad068a9bd47ea0149409e30867ed9f490396b81d5cbfab8ed5439cc62cb8672ce7d4c3338b726a9000769726efaf78073003dc9673801e0a7afe1fcfc79b53383e2c191e81a7ad956bfc5073e11b940a76e3c01f47aea6cfa5cbe793f6162b6c0cb752272a48fd2cfb4b054f9b9b0e52cdc9e6fca0a4dc3034076a587e76af237e573e4e3d4defc82a9bd8445bb8477e41aba600b204707b7763b962e2ec565534cf8c1c1f60055e30d6a2cb94409d3738d9e55ca174a5a872d96735b305c9ac8ce426fdcdb8b33b8b658a44b84b41ea1706e7241bbfe32ae02d6772acbb9792ea0d1243f9afb214eacb94dc77a3cf49f47f49bf8bc99f05dc68a3e3f5634d8e6452cd3e841c4e58c685751684d2662448632dfe7c94d1b2855198ef7500e0e409f487b354986c0ade5e547f7003d995a4127071e2ddc7e94b5fd5bfb65d15d12afb12da5fd46bccb093722517c476d5976f86de3ed733e875d8b6fb309bc5381e2abd7d977bef09b288e5902cfcf2d49ed7b83b876069c1d4ab7803bedd338a94816ff7a663f19ac2840ad8b5d09a3b21b73ad74e447ff932ad099de114a6ed4e0a1e1b1f323608737b8b6ff8fd2347d43d5f70dc5ab8adf74a4b6561cad912c134929f28de93dd53299c4bd7eb8e067a968d98e9cac33485864d44d420b12d767f67ca715216f88bb3a466c8ed893b786979aadea24fd50867134bb064f231491bba35ceb6f37a53f26ab6d1ac1b3dfd55f6877579fba0205783541fa943c18f9403eda7fb255ea6fcf5bd6f0413ad5eaadce9283fa0bab346f571b6711c2a4c922873eb29f3886db6be082e4b8e8b7941512b5c9b5752549c4533a19d94619eddd0cece999cab55a6a92e1ea604ce7d9b3ef552631690da37a080230f1a73958142c171ae1b2eade9fdb6702068aa72c84615889b1f6775bd519f55e67c9101fb16aec3088a5359b99d761843f705e5937db34aa5308729c0c14ca5739b858a747ab6387eacfc7f8a030dfe1bb466759c3a31994ea1b32bd4f0f356c9a38e9b04951703cedef1131980629ffc0448b227c4e01ff79c13d03fa5bf2909d7a8970d6bd61767f5a61b7e5a2a0afed361f964527fe876cb10f44398663e44809948722951f1c38cbe3fadee10084b5f13985bf0605c8250d8cc0e6200937aaebb271f70693c5222ea5226ef77e1ae7deceb4a82067626b68f6c7ee85cf5e1073ed1cb1e94d3fd0769d258beb31ae1c2b6103b7709b1d548b12ad7e557b1b248747565a331500db0f095ebb08c1a6014f16a814dcfecd4564ac50ef0d764346f3dc1c457c230f29614cca4d80ffe64f33af931d8532850c473cfae0f8661bd75351ef745bdd12ac6cc0538715d00899508c232346f6933cd003b2cf78f7df74424a54f4576599ca3723f1a395336e01809af575f3aaf3f9a3bdfc9f0cf14b3e35fb93ff802422d0779765552603bf0caf6a8b7d840cdb74e7a143bcc1363a659ece36eed17f181f7f5dd4e88826b4632bd813cca8f14a449f6ce973e786db1f77d1018fdb14a3f007f7afdfb115ad18a2b2f5ce87df736b5e891d8322d3a2c0c24606bba0e1a860ea87fa687ab15a56eb559f0030f4ea9dc236bc975e70cde5ee759ac6e9f8a7e64875b416ff4961c3f0a5f8a5096d4aeb184bef9c476aee3b08c84fd7ac88a3fb0fd3e30b00e11fd175151e65c7f27261d083b0c0e62673479bec2266221ea6640bdf9cdf7df9f14450d9b7a8a53b12627d6a0ef14c02796b0a7889f06f8ac90fae08c27efd1062942018cc158e69862c7e75a0c26d36887c61b08c5e185e8e8f98d3f9252b9054efcc6073646926cb5c68886a419a020425034afdfecb76adf76f71c93620bee78d73b6203175864296712bac19b730c9d043a8b0ae7afe1ad61265a309976fcdfe3251423bafc2e6bf30038c661a3b8bcb84ac0c8675d30598017cc97ad7d156a43fe7287b2ebd639c97b5194f25226632edc657ddab8ed29f34b4eec5fd837d467c901c13aaa1a3159950a1a90d56df0a48a78be643b4023bfe51509b54a1127834b34f9f5ceda6e3cbe66aa11aeec7ff6671b52b7ac4e7ab8099b7646fc11ac4a16188a86ef0e3345c8a0cb220a5bbba8521ee5ca61b55966f618ed45dc3a18425a1b9e86a06b5bb84e29badfde55eba89b68636cb96e91c3bc654b16c5fae17163e44eed2f9e9b6ff2bc99fdc95335d030b3b9911cd5150022b09c9bf5abb0e0ed4eb4227af5eecb2bc3acce0a3aa79b5abd0609cbffdb7b9b26cb110ed4623671727787589008847a79e8b277170eb21f11befb410aa5d903b21e7eac84440e2cd4acb150984e4066ea7c8ab008cf14572b76784b35fbe57e8359bfb762b05121e0841e37ec1ae8e93e7ab15c28ac01cc4b0e8a6958bea8cb2628c632dd202d30a4d1676aed098d5e2b2082393d8bfcb3c024f0594fad7317ef4a08f11e81b6faa2d35267a2bb569089acf7ecfe7d969346415c2fdbbecf25e7272cb1f04fe99b71276317fbe8c426a326510fa898e7c45fdddd16e96dc79427148ba203d0677be7decb02edb28f2985ff15083e97062db05a9e50f19fc05a33c1b11cb07d5fb4096a81bf39a0b9c52dd79e60287136454423861fbdc79f663076a4b9abd38d2c065f1419833d007d2e7543f4755fc3c477df46bf3e0e6743a95dd46a0cef1518e5995be8405cc6170ebf04c0b34aa010236c15edb4f0cddc0d2c0e4acf43717346e0356428907407d89d6c6d44d1f8fa64c586b921a25b03661b3eedd64303272c2a6d67c655a51b25383f8ce94",
        "mldsa87_sig_h": "unmasked:83:0x342c28231c1a0f070000000000000000000000000000000000000000000000b69e9d9c3c3b2905ede0ae3ee2ab989594f2e0c5b9b56b238e25f2e7e4d5b2978b7c62612aa3876968644b1511efe7caae786000",
        "mldsa87_mu": "unmasked:64:0x4a8119e4805ee48dbf8614312c78bcf08d561b85242e20a7c49d599759aec80acbfc2606f1a7c9d960a8cc88199d64c9d7f1b4a621e198874c7cefa29416fff8",
    },
)

# Look for collisions of output c_tilde between two separate seeds (nonces) in ML-DSA-87 sign
otbn_fi_sim_test(
    name = "mldsa87_sign_fi_nonce_test",
    timeout = "eternal",
    attack_mode = "collision",
    col_threshold = "0.75",
    collision_size = 64,
    collision_symbol = "mldsa87_sig_c_tilde",
    fixed_instruction_count = False,
    ok_size = 4,
    ok_symbol = "mldsa87_mode",
    ok_value = "0x29d8e5c9",
    tags = ["manual"],
    target = "//sw/otbn/crypto/mldsa87:run_mldsa87",
    target_a_secrets = {
        "mldsa87_mode": "unmasked:4:0x29d8e5c9",
        "mldsa87_mu": "unmasked:64:0x112233445566778899aabbccddeeff00112233445566778899aabbccddeeff00112233445566778899aabbccddeeff00112233445566778899aabbccddeeff00",
        "mldsa87_sk_rho": "unmasked:32:0x112233445566778899aabbccddeeff00112233445566778899aabbccddeeff00",
        "mldsa87_sk_s1_share0,mldsa87_sk_s1_share1": "boolean:672:0x112233445566778899aabbccddeeff00112233445566778899aabbccddeeff00",
        "mldsa87_sk_s2_share0,mldsa87_sk_s2_share1": "boolean:768:0x112233445566778899aabbccddeeff00112233445566778899aabbccddeeff00",
        "mldsa87_sk_t0": "unmasked:3328:0x0",
        "mldsa87_sign_kappa": "unmasked:32:0x0",
        "mldsa87_sign_var_rho_prime_share0,mldsa87_sign_var_rho_prime_share1": "boolean:66:0x112233445566778899aabbccddeeff00112233445566778899aabbccddeeff00",
    },
    target_b_secrets = {
        "mldsa87_mode": "unmasked:4:0x29d8e5c9",
        "mldsa87_mu": "unmasked:64:0x112233445566778899aabbccddeeff00112233445566778899aabbccddeeff00112233445566778899aabbccddeeff00112233445566778899aabbccddeeff00",
        "mldsa87_sk_rho": "unmasked:32:0x112233445566778899aabbccddeeff00112233445566778899aabbccddeeff00",
        "mldsa87_sk_s1_share0,mldsa87_sk_s1_share1": "boolean:672:0x112233445566778899aabbccddeeff00112233445566778899aabbccddeeff00",
        "mldsa87_sk_s2_share0,mldsa87_sk_s2_share1": "boolean:768:0x112233445566778899aabbccddeeff00112233445566778899aabbccddeeff00",
        "mldsa87_sk_t0": "unmasked:3328:0x0",
        "mldsa87_sign_kappa": "unmasked:32:0x0",
        "mldsa87_sign_var_rho_prime_share0,mldsa87_sign_var_rho_prime_share1": "boolean:66:0x998877665544332211aabbccddeeff00112233445566778899aabbccddeeff00",
    },
)

# Look for collisions of output c_tilde_prime between two separate public keys in ML-DSA-87 verify
otbn_fi_sim_test(
    name = "mldsa87_verify_pubkey_fi_test",
    timeout = "eternal",
    attack_mode = "collision",
    col_threshold = "0.75",
    collision_size = 64,
    collision_symbol = "mldsa87_verify_res_c_tilde_prime",
    fixed_instruction_count = False,
    ok_size = 4,
    ok_symbol = "mldsa87_verify_res_ok",
    ok_value = "0x7baf73d2",
    tags = ["manual"],
    target = "//sw/otbn/crypto/mldsa87:run_mldsa87",
    target_a_secrets = {
        "mldsa87_mode": "unmasked:4:0x1f9b0e52",
        "mldsa87_pk_rho": "unmasked:32:0x2c5196092f075794742e9e0eb2e6d461ae5a4a391c137008c483e3412427f485",
        "mldsa87_pk_t1": "unmasked:2560:0x1e57ffd9eeec962f4ddb70969f5b71799a1c3f01ebdb6729047ac66b1cf83884d5915c72278ba36c58058a880bf1c2c9e554fd703fc3a1ca5462b132fbb441b5630cbb258ad6d025716768c928097765e3b6b4f1a76b02128f06cae567b478566f7ad5ec2862c70b455db6a8cb400a6cccc5b48694f051a13bfdfb080af7a3997ef7620fea3bec390cfb92a7b06d600455250b7cde988007be49cfce31b0a70356cf24199973c761fb4a6df16cb201957ab529f788bc4e4b7d2a93c218655a3a58834860d42f44d00e0394e5f5f388de3b17f45bd0354ef1485a819a60a1ca90e11300b4f032eea2f3f48ea0fa7a1c2c6741f8e632ab8e6504a23eee02945ab659727a5676cc39e29159cfad12751ad6ab67978311c7d856f753941774fa16e4fd9cbe7339052726404f062679eaed4837ca3061e811dcf20fa9f95d755cc9163e03023a57cc5dcb7a5fa27f54365fd04d5803f393569af10e64dc0860ece3cdf44a4cd45f4201c03c8e671faa01a343be77f593ee67ca490f9594a8f8ab3b6055ba2ff9d69d75b0014cf74323215714dd5a9b18d64a7332115960442aefdfc19705a5ffb74fa1ba1b03b3b1d786ee85774d6d1f48d548ed2d92c72461ac71308ac63727a424f93c9899b456583b284886121da51a2cfecd756a66c64ad22af846b117a422ea18f1321d0aeca48bce64317227df1d7b4653370cd9aaccf8212a97441dcec5084e93387a1907a55aa7bac9c0c49eb39149bdb3286825f360ad6ef97f51f0ee9652cc0af916362546672ee7ff36a8958c0e80c630deb12f8698e8d96dc376b8db42b9e131d4dc95f061521223d5e5b50263aa10447f97eefde6c876c0b3c83323c7beec0800a5f5516924cb56786b79073f12cfc914879e68258b55f0252527b3838a9496e165aa69ac2ce60097fefb2ef3a66cc7ff7a10f2c64978674ffe535249feb74d90ccae15bb106b736638ede7056c67c3fdfca8fa93b989d6d796eb63375b3ef550d342e5d8625f33650e9340a991f50691b70db27064f20500c85ca297b1e97591ef7b7c831e7cd6041dd1979e5a6048ea596f07197d0daccae9ab4cb3deaeca53442455f8d7d74524b3923dd6646533e72cc1d2675c53de8cf5d33042b5f146347fc9306aafb847c333a9e968672462baa1a0ab08825ab4a891f1143664629d7232757aa4dd82660ed403e1d479b6cb183d664085f4b21237505f56af986078ca0074d446c9592605916379aa4154e2fb95d40fd049b0ed059aff7a873f28404e42f1f552e499d12283af9048004f35d58512a6fd3790951bf1f3e3c1695e9ea86e000517bdcc80a75f5455c2631e707221396576db292863a2e5f5d66ea7d1968ed1e3223a993bf596c58502735982294c747cce3fc84cbd8eacee7af6d1f68236690187559276bada10a9af2e86a5995be0d7814bfdad2ec6a1e787b7f33c875dcf8d274d7b40f33c1290917d6d28be6971886e8bbe40013b6629dea15953cced067fbdaf1cbf1f3199e8bd2325f665d8f9b272bad8bdc413a73fab9f1437988da960534092e9b960ace950aab4bf36665b1ca17a5e19f416e28c1657d69ecd5a3bc48fb82c68363dcdb4071ad80dc7d29064a5a1b6c38e78074f74f6062d5c34169fe5336164b855be0d25713b48b57a2f0dd902bc67741b6a3e014c434b7dfb056b8831f218c9e77d11decac71c82d2204db5208935974d71c8f1ae2e1d3165ae892969ba286a59566661c2360b5190c3c21cdcdfc06d34d9634abcd4fed6de6f8c6f58e235f109289f5adda55294f70a606df8a793d03f7d26b351ad77bb9e501e94c0ff0ad970050e1f80b5334de354d58368ac7da42a35465e0582e23cf0e078599ad1df1aeb880cb21d1e78ef056a7196c87560deb1fedc47186bbf8a6869ae867bd612d5dca7eb60cd8c638228a6d767871e6f270decfcb13ace7b5cb33970c22481f2e3b4cd7b9018d7f070666bd1f723697484bf428e0ddb1d77b32528c99a686b973b7b0fe98eb83aa3605ff878bb881eb63addc1c9f6ec018bf78de29483aa9fe6ec700aa742b33545adc542d21f11d3c3e41ef20df396b0aea57756cea61f3df613cca03b7c2536abc4131460fa283325b614b3587394a0125c717431356d85632478159b6c4683031781ddfcd197c8302002d294c4a29751d81b6c2de05d9a10e4048293288d315da744c6f2d6c6dceab056c45034083d5586a625cb32675e33af7635db41ed8db317acf1f42f983458cc61253aa44f0f74b651ab1fc02de346d5388a7fa838dc5710ce99900185fb04c9d7322d4b4a5fe23243f68636ed5ca4c7c6c0c1b756f12572f9005591db1628cb6744c7e20347433fd8eefddc10376e58f5cf20b678a6162d1852c16cc5206e354c345bcdbbcb99cadf9839e43f078190dc2d5f5933a0791feb625856a424367181da039e16a237965e58a15d632044daf5670be2b1d8009046ae77c362596f46d8f7d1afb399677672d7d63261cf80d482b2e8ec33bc97b7ecae22cf33cc17a2132794ad07904316f72f56c34f75c1b18195e6ab6e1980a2b6f01235a2b198bcea6fb03cc6b89a7f34580610aad49fa3feb0571bf519cd975216ec79e64e43700c2f30676dd2fc41bddc04cacb765579a6b84379d40f91201657df8dc70afada1987ce6461282fa603fd5a96564a7ddd15e2e4bdd300062ec2c800cd4ce4c235317b27369b99f41d7604a4fdc9c962543c5bfbcfb8df00160e596a053109c9e6f53b8f53fa881b0b9fbdf9f7882d2fa467055ab558ce854643e0e0e7aca5ef28b49a88e6707c5def11a1dd042987c543f335b4a0e0d4d1c8748488693ee1337fd753982b7c738d98ff7f8b50ab18b84e7a50255429cd749691e03b6e138215bcdbfa24d94d88e922ce3327d3a1777181a668b4fce5297124e44632661fdbf74544294b94d5651bf4aceac209f6730514c96246a313c9c705e2529dbfdc4be7c5dd64a342176331a8d6ab51e997174d28f393d39ec9b9d4ceab18553ade0e83785631c8d4850208acd7131c2bfbf2a963ab0a295d4221f29aa3c6b68f229d1c43bb6db647deff4b751c80c4308c4f12567c03b3e73833d230ff8f82048bd5438c1712bd81cd1ab4525273c6b21bd4de8fd94953b93ef255dc9ab7234bc0a3307810683ce5591baeeafc58d0ea57b95bc8237afefccd028ac27f17ab3618889172023b9d7ffe835e18a5f73b2320a85bd596c7f7019a3d711f8448f9e0db7120136a2e698e4d5573ec9c51b897f52c24414b20b69e81cd2eb1f4d39a7984d5d142a3c8ca07a9d0547d0eee824b89f32229642f94bf16fd8d462b89ea6f760ff9e5d7947b2d049bb4e96ced005b4889b066265094a7a96233d3fea56eda66d31551f0cb2e176d5adce7870406559007d5cdea752018c356d4c28151ac7e82965383a51a378dcf91b7b0e040950fa37b964bb9889f083e9f26f6b402313f1dfd773d569225651f298c94a103a1378b44cc2d3767ca7103fd954f94e983bca9636b1e96eda50fdaf91fb26db8b7798baecaf9066828118a8a1bbd311ffc386c3574c80e50c5e53252fcf4a16a3654b9ca4b0f22e8e4dcf5107d7537891dc4e2",
        "mldsa87_sig_c_tilde": "unmasked:64:0x568cce1c192c26b2c7d6de7bbc97854bde83c51a0c5690328d88887ac37976e28cf479c48d68896c7039689621f8127f409eac80074054a8e5d22535e020419a",
        "mldsa87_sig_z": "unmasked:4480:0x6471bda438d7ff0ebe8b6d3c5822cb583fd8b6d3cd8b3ffdf2c740a311882de0c0c232569dff90e29ce6db5ff7c0d3cedc5cafe9f61344efe2d291b26768fc0a1729a378c3c9419499e47a45d1482bb3cc72af3e8a4e252549e6753e4567ffe56b6bcfd1b15ba1ce7cd3ba06dbaccf9c35a262398dfe08d7da2d06ad5eaf0a133ad8212ce6db8fa05d3a2b78701f66307f7f023ac7db883a175bc5de758ef21b73326ea2a870e4e5991022f38011895a44f4397414453971fa014398e1a08d3d53c10262969212674ab3eeada35c8276027e8cbab4514cc66e0c2ed7e3049aa0c22c6f955eae4d5f5528129f0a209bcc808503378a8314bdda26df433e367e4a1df81f8bba540bfd1c21f2244372e7b3983604495f3b3301045feadf311da31aa2c84e3426ff271df6b6c0e1f7a4934f6c09445a73a82f3b376a0940013b8f77528e06d8c4db37d03c017dd3a0008b90fab5953d6e65359169d8dbc51c7449aaf59db0e978f9a2664ce1ab29019fdf456ae186f142cbaf7ba25deed9fe864eff9ed21fae723f63f0a612b32ebd3eb01c6cb3d17c1bc73a1bca8b7e9e09be854241e5b9e7185d4ddb0513bfa5ad15be32a34bf2e58906815b69e055a4ba6d9d5ceaea19fe70f0f522ad4ac0b503b90725275130ea12313bf6ea6d16f4070c85599cfac4cb7464624a1dfee920e111e1533134c2b2cd651f5a3e1e7d4bfe4cc07b0b1f99190b9255345657641b19eae2289711d22ded15e7a04f38a042efbc9bb9ea09a88d06f9dde7cba39275a946f267d70e36a60731d20099fa355dc9ae2340a780e47086c6c534c8f7919235ce9472b3895321063aa99f49a335bb0f70444fe4605392547ee7f8267192b56b7b77d990e6f94c63cf34d4b7996d28de2642c719c0e362e6c4e0a775112a326e4e7c75b8a264bd72bf0753f8e7f828e550d04248d73ac088f7dbf49e9b40e79d3044522f2f8f878ac358ba862192ac1f116dc6fcbb7c79285e6196e71732aee5fc7e39aa122cacd47eee7089d615e4d26fe3d0967609ff9bd2ab60bc7412e6cf361d27591f3a9cac6a663f26f6c6f09c4bbfe8b11ed53fb1d2a18b8d9aa00ca6a290fb8d230b1653015fbe0f085944e61cde7befc5968888cb0100c1af9ab7142397ac3752636f6475c00109c7ad656fc9c2438eae823589845938228b2f1c4b72a3aa162de94b1968c6e8be7221c49a2df6ea94aed1bb3ee32293cba98e1a64d0c531be8c73d1abf377bd179d980b0b044f4393f01d79ad60abd79f67c5c74c5c58ad53db0cebd007a1f022dbd12627fc16e55c8f10943e5edd21a50dd72d53b494bc0af5f1d5536cfce96847207b0cbbc3803b3b375a6392db410e348658e79b4a52d34b450a2c0fd7dd428c046eff5f73748d704d4ded7f352e6c6cac00044ded53e3a57aecb2fd1bdb8b38451ff72ec531016285cb9ad950a4a9afa4f17f54e92722fd72a4fe8eb54d01334a7a165d944f1ae741c6d8de1565f0d72f39dad98eb0a86a9545569521aff20a00eb35f258454e63e242a109a5c2dfe46a9677e8baa77d4e839566fcb791be765e0e58f1b78f1a8898b321b1890499c9fa19fb7a1d19abfd1e5bb69fe20538957a8d91167f9405c45b6834b15a373cfd124d93891b03fb9c0b493414c6322936a4066f06d49407446840092cacebb4118a70b924605dad636506a5c90bbbdd5f3fc997699e2ab517098cb1d5e7cb8e933cb462511f10992e48ef9e3c130cdc3d49850443eb1681ff319fa768e21af05012d1c58f08f4678445e56c32655952fe1c69990fb8e1b77e6e7009ca74ab23230052f49603d4c10a33c4a18322b28f2de3c2fde91275117796f0b594f524688de8dda04894638c196abac4e66f3f912e54214ff69fdd87861f4a024b1c22d0cc8d93d52ae93c5ef7f8290aa7e00a956356508a44238269eb7c21c15455d898329e4a64a678342dcb669ae0d2ec74ea255f3c913801650b4aaddd0552e77a672beb80afce8350cbae28d3fad8d1d625acc28a100631353468cee54ff533653f6320bb46e02e20d9eef0a3219671de2117632cb3c329c88427c56a22489d79cc82e2ef25bf5c5b84ac21eeca92c5c31d14e4f8c52c45b19670ef63fd456f29df2b0fa4fa81345bec7e214a0ca613fd21f6469c7b7d6eea57c09e3978d1bbb0f40e9f81c266cc176777e387e5421135e6e7fe24d26ec1494999f1de1b2599de21160b44eea39e79e01b6922990ddaa3d61a49c53f30ca334012e1f8ebbd44c5e8f5f6a70b6a30c307efd0c8cf86d79ec64545672985bbfe2c8b423a7fe3a5d30dac7bffdf6fcb85ee93655d35ca16407ebf2efaf7dca3e0e6d2773cca8d0c2be72c3973cc8d1409d7750acddfed1a9518f08678ae1b7d09f768a3c558bf5991e99fef7785434e1101d63ec8d4563616d51afeb529de0caef7f668e1ed0eb7ac16d7c83f5afa3d9ad5ea09082aea319adfea34c60b59a70bb06ab7b3e2cb37fc47b35b9e423cab2c231303869aad84ba4a2a3a83f91ed54c0c505324d7873aa11d090d87d0c51e09acd98c6a0880ceec62103d77478ce1b39df386c7fd0eab30a42d6c3d00b24f6de27ade1837d0efee873deee9246e35e018fde8fcb07ebebd8fcc5e5142b3c8e05650f34903f92b73e0d14f41c8c5fe640b4ed9db1954b7f50e0cdc0562a7123f4094d4693339be70324b3e883de94b118140fd82757d9df2344ec7a0078d5088aaf0762a0d03b1580f672dfe84c7eed03d6f9e44bfea467f56a5cbf48828ebdd67f13b819019c57f48c04221dede93a0beb6f0a3a0508f8771cd9ad551c6c73951b3082e7c553c23cf6a8ab06312819d0f5907c37aa7c951ca4f6372303d700217b0874b9eff07cda62eafe95115271b3f4ee155e5bdddcee92d04ee0f6ed702f179622b3c77404238120a8cc51a1db18c337ceb793870c8590dd7e7d9c6c02cd7919c97131b5f7b72b9bbe848bcf90670312f086e79c5ff4520f8fbce916eca28664244672f7511cbc0fae092ab2563acb40cd42f9f6ad5306c786fa78ad60a687d4147cd16e475b961681fdc4dbd7e788cf68964b50db3902d1f34e4d98ce9eb89cb1dc1a9c8a2f5faf23162e8629d1941be17a2ec72f317f9105de5b4a848526f617a888e5b11e65af9e62dbacbf55c2e20d0a4e8c439eb2035749ecd109ac3c65bff0ed21564156ce29d76f8f0f5e7a7c827426aef160e26eacd3cff4474ae1f533472c4d95be0dfe3f59666072ff9d4d44e8faa338fa42f812c41053c667faf6fb793e6beb556db16e4e7a7dfabaae687d74e2edd2ffcd68da6374fc1c0af692dafb176b2e0a7c3bfd8cd8d73d13728ee6f88aae0d68a86c4da087e208069b28168b68af87d523d30aac54481f3faa71b30e9ebe43a38184e2a1d52d2fde7eab9d1560989e7d33b12cabf15dec1860463fa46527311cc5d39c8a6889fe6f7c3e361ae0f48125eb484a41accf7436a877dae6bb94d567bb2d1d6a5d4bd4f33aaeb9dc577e5ec2e30c2b62a4639d6ec7f0ad068a9bd47ea0149409e30867ed9f490396b81d5cbfab8ed5439cc62cb8672ce7d4c3338b726a9000769726efaf78073003dc9673801e0a7afe1fcfc79b53383e2c191e81a7ad956bfc5073e11b940a76e3c01f47aea6cfa5cbe793f6162b6c0cb752272a48fd2cfb4b054f9b9b0e52cdc9e6fca0a4dc3034076a587e76af237e573e4e3d4defc82a9bd8445bb8477e41aba600b204707b7763b962e2ec565534cf8c1c1f60055e30d6a2cb94409d3738d9e55ca174a5a872d96735b305c9ac8ce426fdcdb8b33b8b658a44b84b41ea1706e7241bbfe32ae02d6772acbb9792ea0d1243f9afb214eacb94dc77a3cf49f47f49bf8bc99f05dc68a3e3f5634d8e6452cd3e841c4e58c685751684d2662448632dfe7c94d1b2855198ef7500e0e409f487b354986c0ade5e547f7003d995a4127071e2ddc7e94b5fd5bfb65d15d12afb12da5fd46bccb093722517c476d5976f86de3ed733e875d8b6fb309bc5381e2abd7d977bef09b288e5902cfcf2d49ed7b83b876069c1d4ab7803bedd338a94816ff7a663f19ac2840ad8b5d09a3b21b73ad74e447ff932ad099de114a6ed4e0a1e1b1f323608737b8b6ff8fd2347d43d5f70dc5ab8adf74a4b6561cad912c134929f28de93dd53299c4bd7eb8e067a968d98e9cac33485864d44d420b12d767f67ca715216f88bb3a466c8ed893b786979aadea24fd50867134bb064f231491bba35ceb6f37a53f26ab6d1ac1b3dfd55f6877579fba0205783541fa943c18f9403eda7fb255ea6fcf5bd6f0413ad5eaadce9283fa0bab346f571b6711c2a4c922873eb29f3886db6be082e4b8e8b7941512b5c9b5752549c4533a19d94619eddd0cece999cab55a6a92e1ea604ce7d9b3ef552631690da37a080230f1a73958142c171ae1b2eade9fdb6702068aa72c84615889b1f6775bd519f55e67c9101fb16aec3088a5359b99d761843f705e5937db34aa5308729c0c14ca5739b858a747ab6387eacfc7f8a030dfe1bb466759c3a31994ea1b32bd4f0f356c9a38e9b04951703cedef1131980629ffc0448b227c4e01ff79c13d03fa5bf2909d7a8970d6bd61767f5a61b7e5a2a0afed361f964527fe876cb10f44398663e44809948722951f1c38cbe3fadee10084b5f13985bf0605c8250d8cc0e6200937aaebb271f70693c5222ea5226ef77e1ae7deceb4a82067626b68f6c7ee85cf5e1073ed1cb1e94d3fd0769d258beb31ae1c2b6103b7709b1d548b12ad7e557b1b248747565a331500db0f095ebb08c1a6014f16a814dcfecd4564ac50ef0d764346f3dc1c457c230f29614cca4d80ffe64f33af931d8532850c473cfae0f8661bd75351ef745bdd12ac6cc0538715d00899508c232346f6933cd003b2cf78f7df74424a54f4576599ca3723f1a395336e01809af575f3aaf3f9a3bdfc9f0cf14b3e35fb93ff802422d0779765552603bf0caf6a8b7d840cdb74e7a143bcc1363a659ece36eed17f181f7f5dd4e88826b4632bd813cca8f14a449f6ce973e786db1f77d1018fdb14a3f007f7afdfb115ad18a2b2f5ce87df736b5e891d8322d3a2c0c24606bba0e1a860ea87fa687ab15a56eb559f0030f4ea9dc236bc975e70cde5ee759ac6e9f8a7e64875b416ff4961c3f0a5f8a5096d4aeb184bef9c476aee3b08c84fd7ac88a3fb0fd3e30b00e11fd175151e65c7f27261d083b0c0e62673479bec2266221ea6640bdf9cdf7df9f14450d9b7a8a53b12627d6a0ef14c02796b0a7889f06f8ac90fae08c27efd1062942018cc158e69862c7e75a0c26d36887c61b08c5e185e8e8f98d3f9252b9054efcc6073646926cb5c68886a419a020425034afdfecb76adf76f71c93620bee78d73b6203175864296712bac19b730c9d043a8b0ae7afe1ad61265a309976fcdfe3251423bafc2e6bf30038c661a3b8bcb84ac0c8675d30598017cc97ad7d156a43fe7287b2ebd639c97b5194f25226632edc657ddab8ed29f34b4eec5fd837d467c901c13aaa1a3159950a1a90d56df0a48a78be643b4023bfe51509b54a1127834b34f9f5ceda6e3cbe66aa11aeec7ff6671b52b7ac4e7ab8099b7646fc11ac4a16188a86ef0e3345c8a0cb220a5bbba8521ee5ca61b55966f618ed45dc3a18425a1b9e86a06b5bb84e29badfde55eba89b68636cb96e91c3bc654b16c5fae17163e44eed2f9e9b6ff2bc99fdc95335d030b3b9911cd5150022b09c9bf5abb0e0ed4eb4227af5eecb2bc3acce0a3aa79b5abd0609cbffdb7b9b26cb110ed4623671727787589008847a79e8b277170eb21f11befb410aa5d903b21e7eac84440e2cd4acb150984e4066ea7c8ab008cf14572b76784b35fbe57e8359bfb762b05121e0841e37ec1ae8e93e7ab15c28ac01cc4b0e8a6958bea8cb2628c632dd202d30a4d1676aed098d5e2b2082393d8bfcb3c024f0594fad7317ef4a08f11e81b6faa2d35267a2bb569089acf7ecfe7d969346415c2fdbbecf25e7272cb1f04fe99b71276317fbe8c426a326510fa898e7c45fdddd16e96dc79427148ba203d0677be7decb02edb28f2985ff15083e97062db05a9e50f19fc05a33c1b11cb07d5fb4096a81bf39a0b9c52dd79e60287136454423861fbdc79f663076a4b9abd38d2c065f1419833d007d2e7543f4755fc3c477df46bf3e0e6743a95dd46a0cef1518e5995be8405cc6170ebf04c0b34aa010236c15edb4f0cddc0d2c0e4acf43717346e0356428907407d89d6c6d44d1f8fa64c586b921a25b03661b3eedd64303272c2a6d67c655a51b25383f8ce94",
        "mldsa87_sig_h": "unmasked:83:0x342c28231c1a0f070000000000000000000000000000000000000000000000b69e9d9c3c3b2905ede0ae3ee2ab989594f2e0c5b9b56b238e25f2e7e4d5b2978b7c62612aa3876968644b1511efe7caae786000",
        "mldsa87_mu": "unmasked:64:0x3a8119e4805ee48dbf8614312c78bcf08d561b85242e20a7c49d599759aec80acbfc2606f1a7c9d960a8cc88199d64c9d7f1b4a621e198874c7cefa29416fff8",
    },
    target_b_secrets = {
        "mldsa87_mode": "unmasked:4:0x1f9b0e52",
        "mldsa87_pk_rho": "unmasked:32:0x0f966b01a015cd504f22486d6886faed1a2db6e993d17feba48157585c3fd48c",
        "mldsa87_pk_t1": "unmasked:2560:0xd5ddae306f0b42c386c3cf15efd0ac8241c68fada56dd2c547963ae3ee5e5fe765b78763c735c5201a6a281ebe4e3812878fecc89e6bcb1959a5bc596b2b868bb3052150618892d9fd2deca1eb546633ce22d21c3c619df4b31fdffbfbc52e6e2aaaebd320eb2a14b63a4b3c08a009b3c604f9ad9dc81704df8ae80e79c29548bb9757e0e4350f54f211452b0f256de498d477327b68f68956d5b1ba3f8c791d098d45ebdb631e63477a810227575cfa26db9e11e777a30db4c6381118d9cf8fcf0c149054fbe1288c53e688a7059014947907cb152d6c4be57cb7318c9dc8141bfeee1c74184cc4dd917553dd5bc0270481fc2c461f97c20564066dbfea07d8eb78d3227933a9181392c1ccda7f35bbb564e92958acd3ac5da0a8cae23893bd2079b385bff0f0e206ad566fb12fb1f6f876403a3e6baac6be3a89ceb5fc749c724feea08c0318b0393edd3f8def0a5a0f662cbb2705760a1d0cd7a76d79ca49acca45644604449cc32150a10c4281f27c7f1374c47a6bfdcea93c03660909d666fd592758c93020b76c91c4061ef51fb2ae62aba93e5e58cf62fa1ee7562baeadb0e043e458fb520e041ae0af59a6f6562343f8ed9c16c30acc4a7c178f6e17b09a18115c23eddd7ea447ab682666f061c727898eceb73c4ae87fa7e90535497b83c3fda6be43f0326469afc3a9d182319d6b5d1a902787834837ad7b798daea2542f34cd95383f2e426e2bf027029792df57e37fe47ff9a0b222f2b1928b1aef69c1691cbefc598fd7d8707fcecb7428794ec79fefa0d0f4061959d2547f3e2dd6e804b2a5469b9586d8f74663512c5b4664ba72252fdb299d725a8e4966bbb40553d9e05d91b64d686f16c4799aee034140dde93ca44dc3c4c46403afa26cacffa3a05f016dbd8550a2451b0cb5b7634675d036f006072980648946b6da9653aabc5c7ae2b3fcbfca6b9095e35d075d015dcf450c2529d70e25bdf679da023676904e8e432074b0d7fcdb4a86d87cf1fe643168860a59a5f076cdbf261b1d2b645cdedf84fb7f04ee0e9227c361a37fed3ac38b959f733bb89a90953ef656a6b0a75a4a4aabe4f0d7b3e352c300295464c22b07b68a5196d36925cd1026733b167c72a7b18259e04575b32d2240a58ded8a93cc040b21b0b5dc6ce7ac5348c68acc283e708da77d5db428f5a0aab0ccfa93321acde0d88b9108edcdcd3c059b99da208b1d60a82c53877bd75227a9ffab66982cae5b6ad262c0a07d19cbdd0ff3bda00d0c0ae9ae1c9c2b37acf2139a9e987543fe3ce2775f209224f9247ebe069f56c095d37e566e86a70794ec2e61ab1ef55fa0aa7b49440bb4bd5ef0086084afb22b1e3f83d83293ba148d86c114c15512b3c88034e9db6b4c37f9aed2ed97d67a9948487c0abe88f7571adf21a0684b08e33ab13200455cccb13777a73c61e73b4235874312d81be5f7d43e5cebccc2373fd47a0aac13cd165cc4c1399adf6dd4054dba37023eacc8f61dda47e4b638a303d03043b68677ab8fff2edf3f71e30fbdbc61d721d82ea59d1a15ac2d3076ff7a1d94436ccde1a4a0de412d9b87f6e3ccacea7c3c9c2f16162847d803b9eb1288f69e75ca7d086848841ae143da778db81af4ab461f718d93a0fecfc923ccfd98cc131e2fb28ca937c6551682d771b74ef065f73e70284c1eab34f3ce99a8a644f915359ff34e45734115ceb55e209bae5c5cffc80f4be0ec08a2a0b87553e974350a07619f91a7a27738939b6911306ed4948ecda904933cd2a733eacfb880790debb0a799338c856dd11e20fb9b64509046cf536e399dcedcedc8387c13e2755e8db174adf6d3f8a398ed3750b0ff85fe31ab6cde9ac1e0a2a33bacf1d67c61408bcfbf0c1c32472f3311a986ab369d29ff9cafd17cd8ece018d569ddd2ff42aee4c1603ff8df4d80afc1e18d568957566ee83420b41fc6b8b24272ab37970347e6bef2e9656e10b9d6abb601eeb30660dac6ed4b9a708ce7ffad90e4fe31e9d13b0cb2a4a5e8097f1cb3ed25910ffaccc919f30339cfa29ccdd01cbab6d47e1a0ff5f59a17e6014d46b07459dee2ad4ad669f03491a7872875a1aeeeab6e13132456769cc95d0716234406d5a31273a6ea4d236882cbde1f9b2a555f73611141f882c056f0e23a3c74296f13fef9a8eec600c75bc3a12893459fbef3ab1ae457e2cf02adb9999fc45b2b17553f839d819a3cf178b11cef77d7ac638fa90431472793cafec62790b5ea29e86fbe2387be346c901066f090d98ea28e7e52d73d0cd2f948da1a9b734ef18c724764ebb710840c776e2316d132f505d24f7eab8be01756411c6aa599b29862e3c5d736066b52324116aa2fdb1a676cdc33a9b964fab7404181147fe768920c14be70708bceaad04028528d2fc11095375607b8ee65ecdc4ab96f1af44f11b25b83aeda7ce11ab6e2d237e054036bfc54dbb745f0a07d1f9fc88e0d2fa245df6d2ee96e7750200479e6e08a4520fa20ae1b004699a1cb6a77f10105ae99f805268d13a1062cab9f69f571769c7c8e3ff57ab8aaeeae898c8d06c2e8a786469a621a4109a80978918c8ba3163a89eda4564dbc5f107a19d576324a04ce490711da0a20ee69a2de718079d1e0deaa8993f11bf00c98f0cc95326d23297e4490701f50df4d7d3dfcf520bf6fe114cf707bb7f5184aff92b17d09b68e7a2b9172f854dad8d42ff043b825daf1eda3b87d9afed8a7734cd1497319e235b1b58100b41788a51b084a3a6bb218fbfe32c39111d18de18183429e558de54122734a4f62231fd6e17e887f7b301a8e10a569f7c78504c9319d6b3243d28fac6ebf711066444b58ef3c408348a3cd6f7b42e8b23e39a49269f7264af6cc65168ff4db84f7f45c7573445adaf489dc91d6b4ca3cc0557a26bd1c6a8b9617cc5dc31b3b7c4df847e1a958cab45975af6b81db06430744b6399a57ade59b087f8d72868f0707c1a3f152074f423df6411568e425b5b8460a3ddacbb735236acbbf241557c90481d38b21d3ba5dc11adfedbf69bf773bdea911cce180e8469547dabf93d38119b2a50c56376fa964759093a70e457fafe46fc185633f1819ce5003e5da870e720ad95a1a737c9beafcc46df019e2a96a07cac58bedfc58203d92e511baa43018a47c256ef406d80d1af43b3373f0d9480ab1fd3e3145a3005a8a00995d4f12583766001287499a533d24af49086e27e992ba29a6cf03e7c545c2102c7e1a61009e73ea0bfd9d668c791887aa914aa0399c2a4334acf64a8ecebb98ec1e0e677d71d14f3593e53eb9ca1e5a0ebc8768a8c2a1b214fa7c18bbc57a40bce913613e168a06098dc28bfad5acaad2a2dd40232ebe22f1ecd8f61f280216a8d67f71dc6adeeccffdf94feb67c778ad78e17ce808b00e6f5f233009b3aaec40dff57eb2a632d3194dfcd1ebdc06b2bdc84d5805fdb5b7cd2848c9962700bfbd90074f7319cd7a909d6cd7e9f4f10c344ddfeffc7a35f27ff2415f86c13b5cf60230ab0fa43e23cc1f7110ba51e06a664441da7b9ea4f410b79dd7c66d56fa4960cc1bc55e1b6cfc7148bd7c567f1cabb77d1c0f2baab741a350a4301274acbe02c8926e",
        "mldsa87_sig_c_tilde": "unmasked:64:0x568cce1c192c26b2c7d6de7bbc97854bde83c51a0c5690328d88887ac37976e28cf479c48d68896c7039689621f8127f409eac80074054a8e5d22535e020419a",
        "mldsa87_sig_z": "unmasked:4480:0x6471bda438d7ff0ebe8b6d3c5822cb583fd8b6d3cd8b3ffdf2c740a311882de0c0c232569dff90e29ce6db5ff7c0d3cedc5cafe9f61344efe2d291b26768fc0a1729a378c3c9419499e47a45d1482bb3cc72af3e8a4e252549e6753e4567ffe56b6bcfd1b15ba1ce7cd3ba06dbaccf9c35a262398dfe08d7da2d06ad5eaf0a133ad8212ce6db8fa05d3a2b78701f66307f7f023ac7db883a175bc5de758ef21b73326ea2a870e4e5991022f38011895a44f4397414453971fa014398e1a08d3d53c10262969212674ab3eeada35c8276027e8cbab4514cc66e0c2ed7e3049aa0c22c6f955eae4d5f5528129f0a209bcc808503378a8314bdda26df433e367e4a1df81f8bba540bfd1c21f2244372e7b3983604495f3b3301045feadf311da31aa2c84e3426ff271df6b6c0e1f7a4934f6c09445a73a82f3b376a0940013b8f77528e06d8c4db37d03c017dd3a0008b90fab5953d6e65359169d8dbc51c7449aaf59db0e978f9a2664ce1ab29019fdf456ae186f142cbaf7ba25deed9fe864eff9ed21fae723f63f0a612b32ebd3eb01c6cb3d17c1bc73a1bca8b7e9e09be854241e5b9e7185d4ddb0513bfa5ad15be32a34bf2e58906815b69e055a4ba6d9d5ceaea19fe70f0f522ad4ac0b503b90725275130ea12313bf6ea6d16f4070c85599cfac4cb7464624a1dfee920e111e1533134c2b2cd651f5a3e1e7d4bfe4cc07b0b1f99190b9255345657641b19eae2289711d22ded15e7a04f38a042efbc9bb9ea09a88d06f9dde7cba39275a946f267d70e36a60731d20099fa355dc9ae2340a780e47086c6c534c8f7919235ce9472b3895321063aa99f49a335bb0f70444fe4605392547ee7f8267192b56b7b77d990e6f94c63cf34d4b7996d28de2642c719c0e362e6c4e0a775112a326e4e7c75b8a264bd72bf0753f8e7f828e550d04248d73ac088f7dbf49e9b40e79d3044522f2f8f878ac358ba862192ac1f116dc6fcbb7c79285e6196e71732aee5fc7e39aa122cacd47eee7089d615e4d26fe3d0967609ff9bd2ab60bc7412e6cf361d27591f3a9cac6a663f26f6c6f09c4bbfe8b11ed53fb1d2a18b8d9aa00ca6a290fb8d230b1653015fbe0f085944e61cde7befc5968888cb0100c1af9ab7142397ac3752636f6475c00109c7ad656fc9c2438eae823589845938228b2f1c4b72a3aa162de94b1968c6e8be7221c49a2df6ea94aed1bb3ee32293cba98e1a64d0c531be8c73d1abf377bd179d980b0b044f4393f01d79ad60abd79f67c5c74c5c58ad53db0cebd007a1f022dbd12627fc16e55c8f10943e5edd21a50dd72d53b494bc0af5f1d5536cfce96847207b0cbbc3803b3b375a6392db410e348658e79b4a52d34b450a2c0fd7dd428c046eff5f73748d704d4ded7f352e6c6cac00044ded53e3a57aecb2fd1bdb8b38451ff72ec531016285cb9ad950a4a9afa4f17f54e92722fd72a4fe8eb54d01334a7a165d944f1ae741c6d8de1565f0d72f39dad98eb0a86a9545569521aff20a00eb35f258454e63e242a109a5c2dfe46a9677e8baa77d4e839566fcb791be765e0e58f1b78f1a8898b321b1890499c9fa19fb7a1d19abfd1e5bb69fe20538957a8d91167f9405c45b6834b15a373cfd124d93891b03fb9c0b493414c6322936a4066f06d49407446840092cacebb4118a70b924605dad636506a5c90bbbdd5f3fc997699e2ab517098cb1d5e7cb8e933cb462511f10992e48ef9e3c130cdc3d49850443eb1681ff319fa768e21af05012d1c58f08f4678445e56c32655952fe1c69990fb8e1b77e6e7009ca74ab23230052f49603d4c10a33c4a18322b28f2de3c2fde91275117796f0b594f524688de8dda04894638c196abac4e66f3f912e54214ff69fdd87861f4a024b1c22d0cc8d93d52ae93c5ef7f8290aa7e00a956356508a44238269eb7c21c15455d898329e4a64a678342dcb669ae0d2ec74ea255f3c913801650b4aaddd0552e77a672beb80afce8350cbae28d3fad8d1d625acc28a100631353468cee54ff533653f6320bb46e02e20d9eef0a3219671de2117632cb3c329c88427c56a22489d79cc82e2ef25bf5c5b84ac21eeca92c5c31d14e4f8c52c45b19670ef63fd456f29df2b0fa4fa81345bec7e214a0ca613fd21f6469c7b7d6eea57c09e3978d1bbb0f40e9f81c266cc176777e387e5421135e6e7fe24d26ec1494999f1de1b2599de21160b44eea39e79e01b6922990ddaa3d61a49c53f30ca334012e1f8ebbd44c5e8f5f6a70b6a30c307efd0c8cf86d79ec64545672985bbfe2c8b423a7fe3a5d30dac7bffdf6fcb85ee93655d35ca16407ebf2efaf7dca3e0e6d2773cca8d0c2be72c3973cc8d1409d7750acddfed1a9518f08678ae1b7d09f768a3c558bf5991e99fef7785434e1101d63ec8d4563616d51afeb529de0caef7f668e1ed0eb7ac16d7c83f5afa3d9ad5ea09082aea319adfea34c60b59a70bb06ab7b3e2cb37fc47b35b9e423cab2c231303869aad84ba4a2a3a83f91ed54c0c505324d7873aa11d090d87d0c51e09acd98c6a0880ceec62103d77478ce1b39df386c7fd0eab30a42d6c3d00b24f6de27ade1837d0efee873deee9246e35e018fde8fcb07ebebd8fcc5e5142b3c8e05650f34903f92b73e0d14f41c8c5fe640b4ed9db1954b7f50e0cdc0562a7123f4094d4693339be70324b3e883de94b118140fd82757d9df2344ec7a0078d5088aaf0762a0d03b1580f672dfe84c7eed03d6f9e44bfea467f56a5cbf48828ebdd67f13b819019c57f48c04221dede93a0beb6f0a3a0508f8771cd9ad551c6c73951b3082e7c553c23cf6a8ab06312819d0f5907c37aa7c951ca4f6372303d700217b0874b9eff07cda62eafe95115271b3f4ee155e5bdddcee92d04ee0f6ed702f179622b3c77404238120a8cc51a1db18c337ceb793870c8590dd7e7d9c6c02cd7919c97131b5f7b72b9bbe848bcf90670312f086e79c5ff4520f8fbce916eca28664244672f7511cbc0fae092ab2563acb40cd42f9f6ad5306c786fa78ad60a687d4147cd16e475b961681fdc4dbd7e788cf68964b50db3902d1f34e4d98ce9eb89cb1dc1a9c8a2f5faf23162e8629d1941be17a2ec72f317f9105de5b4a848526f617a888e5b11e65af9e62dbacbf55c2e20d0a4e8c439eb2035749ecd109ac3c65bff0ed21564156ce29d76f8f0f5e7a7c827426aef160e26eacd3cff4474ae1f533472c4d95be0dfe3f59666072ff9d4d44e8faa338fa42f812c41053c667faf6fb793e6beb556db16e4e7a7dfabaae687d74e2edd2ffcd68da6374fc1c0af692dafb176b2e0a7c3bfd8cd8d73d13728ee6f88aae0d68a86c4da087e208069b28168b68af87d523d30aac54481f3faa71b30e9ebe43a38184e2a1d52d2fde7eab9d1560989e7d33b12cabf15dec1860463fa46527311cc5d39c8a6889fe6f7c3e361ae0f48125eb484a41accf7436a877dae6bb94d567bb2d1d6a5d4bd4f33aaeb9dc577e5ec2e30c2b62a4639d6ec7f0ad068a9bd47ea0149409e30867ed9f490396b81d5cbfab8ed5439cc62cb8672ce7d4c3338b726a9000769726efaf78073003dc9673801e0a7afe1fcfc79b53383e2c191e81a7ad956bfc5073e11b940a76e3c01f47aea6cfa5cbe793f6162b6c0cb752272a48fd2cfb4b054f9b9b0e52cdc9e6fca0a4dc3034076a587e76af237e573e4e3d4defc82a9bd8445bb8477e41aba600b204707b7763b962e2ec565534cf8c1c1f60055e30d6a2cb94409d3738d9e55ca174a5a872d96735b305c9ac8ce426fdcdb8b33b8b658a44b84b41ea1706e7241bbfe32ae02d6772acbb9792ea0d1243f9afb214eacb94dc77a3cf49f47f49bf8bc99f05dc68a3e3f5634d8e6452cd3e841c4e58c685751684d2662448632dfe7c94d1b2855198ef7500e0e409f487b354986c0ade5e547f7003d995a4127071e2ddc7e94b5fd5bfb65d15d12afb12da5fd46bccb093722517c476d5976f86de3ed733e875d8b6fb309bc5381e2abd7d977bef09b288e5902cfcf2d49ed7b83b876069c1d4ab7803bedd338a94816ff7a663f19ac2840ad8b5d09a3b21b73ad74e447ff932ad099de114a6ed4e0a1e1b1f323608737b8b6ff8fd2347d43d5f70dc5ab8adf74a4b6561cad912c134929f28de93dd53299c4bd7eb8e067a968d98e9cac33485864d44d420b12d767f67ca715216f88bb3a466c8ed893b786979aadea24fd50867134bb064f231491bba35ceb6f37a53f26ab6d1ac1b3dfd55f6877579fba0205783541fa943c18f9403eda7fb255ea6fcf5bd6f0413ad5eaadce9283fa0bab346f571b6711c2a4c922873eb29f3886db6be082e4b8e8b7941512b5c9b5752549c4533a19d94619eddd0cece999cab55a6a92e1ea604ce7d9b3ef552631690da37a080230f1a73958142c171ae1b2eade9fdb6702068aa72c84615889b1f6775bd519f55e67c9101fb16aec3088a5359b99d761843f705e5937db34aa5308729c0c14ca5739b858a747ab6387eacfc7f8a030dfe1bb466759c3a31994ea1b32bd4f0f356c9a38e9b04951703cedef1131980629ffc0448b227c4e01ff79c13d03fa5bf2909d7a8970d6bd61767f5a61b7e5a2a0afed361f964527fe876cb10f44398663e44809948722951f1c38cbe3fadee10084b5f13985bf0605c8250d8cc0e6200937aaebb271f70693c5222ea5226ef77e1ae7deceb4a82067626b68f6c7ee85cf5e1073ed1cb1e94d3fd0769d258beb31ae1c2b6103b7709b1d548b12ad7e557b1b248747565a331500db0f095ebb08c1a6014f16a814dcfecd4564ac50ef0d764346f3dc1c457c230f29614cca4d80ffe64f33af931d8532850c473cfae0f8661bd75351ef745bdd12ac6cc0538715d00899508c232346f6933cd003b2cf78f7df74424a54f4576599ca3723f1a395336e01809af575f3aaf3f9a3bdfc9f0cf14b3e35fb93ff802422d0779765552603bf0caf6a8b7d840cdb74e7a143bcc1363a659ece36eed17f181f7f5dd4e88826b4632bd813cca8f14a449f6ce973e786db1f77d1018fdb14a3f007f7afdfb115ad18a2b2f5ce87df736b5e891d8322d3a2c0c24606bba0e1a860ea87fa687ab15a56eb559f0030f4ea9dc236bc975e70cde5ee759ac6e9f8a7e64875b416ff4961c3f0a5f8a5096d4aeb184bef9c476aee3b08c84fd7ac88a3fb0fd3e30b00e11fd175151e65c7f27261d083b0c0e62673479bec2266221ea6640bdf9cdf7df9f14450d9b7a8a53b12627d6a0ef14c02796b0a7889f06f8ac90fae08c27efd1062942018cc158e69862c7e75a0c26d36887c61b08c5e185e8e8f98d3f9252b9054efcc6073646926cb5c68886a419a020425034afdfecb76adf76f71c93620bee78d73b6203175864296712bac19b730c9d043a8b0ae7afe1ad61265a309976fcdfe3251423bafc2e6bf30038c661a3b8bcb84ac0c8675d30598017cc97ad7d156a43fe7287b2ebd639c97b5194f25226632edc657ddab8ed29f34b4eec5fd837d467c901c13aaa1a3159950a1a90d56df0a48a78be643b4023bfe51509b54a1127834b34f9f5ceda6e3cbe66aa11aeec7ff6671b52b7ac4e7ab8099b7646fc11ac4a16188a86ef0e3345c8a0cb220a5bbba8521ee5ca61b55966f618ed45dc3a18425a1b9e86a06b5bb84e29badfde55eba89b68636cb96e91c3bc654b16c5fae17163e44eed2f9e9b6ff2bc99fdc95335d030b3b9911cd5150022b09c9bf5abb0e0ed4eb4227af5eecb2bc3acce0a3aa79b5abd0609cbffdb7b9b26cb110ed4623671727787589008847a79e8b277170eb21f11befb410aa5d903b21e7eac84440e2cd4acb150984e4066ea7c8ab008cf14572b76784b35fbe57e8359bfb762b05121e0841e37ec1ae8e93e7ab15c28ac01cc4b0e8a6958bea8cb2628c632dd202d30a4d1676aed098d5e2b2082393d8bfcb3c024f0594fad7317ef4a08f11e81b6faa2d35267a2bb569089acf7ecfe7d969346415c2fdbbecf25e7272cb1f04fe99b71276317fbe8c426a326510fa898e7c45fdddd16e96dc79427148ba203d0677be7decb02edb28f2985ff15083e97062db05a9e50f19fc05a33c1b11cb07d5fb4096a81bf39a0b9c52dd79e60287136454423861fbdc79f663076a4b9abd38d2c065f1419833d007d2e7543f4755fc3c477df46bf3e0e6743a95dd46a0cef1518e5995be8405cc6170ebf04c0b34aa010236c15edb4f0cddc0d2c0e4acf43717346e0356428907407d89d6c6d44d1f8fa64c586b921a25b03661b3eedd64303272c2a6d67c655a51b25383f8ce94",
        "mldsa87_sig_h": "unmasked:83:0x342c28231c1a0f070000000000000000000000000000000000000000000000b69e9d9c3c3b2905ede0ae3ee2ab989594f2e0c5b9b56b238e25f2e7e4d5b2978b7c62612aa3876968644b1511efe7caae786000",
        "mldsa87_mu": "unmasked:64:0x3a8119e4805ee48dbf8614312c78bcf08d561b85242e20a7c49d599759aec80acbfc2606f1a7c9d960a8cc88199d64c9d7f1b4a621e198874c7cefa29416fff8",
    },
)

# Look for collisions of output z between two separate private keys in ML-DSA-87 sign
otbn_fi_sim_test(
    name = "mldsa87_sign_fi_z_test",
    timeout = "eternal",
    attack_mode = "collision",
    col_threshold = "0.75",
    collision_size = 640,
    collision_symbol = "mldsa87_sig_z",
    fixed_instruction_count = False,
    ok_size = 4,
    ok_symbol = "mldsa87_mode",
    ok_value = "0x29d8e5c9",
    tags = ["manual"],
    target = "//sw/otbn/crypto/mldsa87:run_mldsa87",
    target_a_secrets = {
        "mldsa87_mode": "unmasked:4:0x29d8e5c9",
        "mldsa87_mu": "unmasked:64:0x112233445566778899aabbccddeeff00112233445566778899aabbccddeeff00112233445566778899aabbccddeeff00112233445566778899aabbccddeeff00",
        "mldsa87_sk_rho": "unmasked:32:0x112233445566778899aabbccddeeff00112233445566778899aabbccddeeff00",
        "mldsa87_sk_s1_share0,mldsa87_sk_s1_share1": "boolean:672:0x112233445566778899aabbccddeeff00112233445566778899aabbccddeeff00",
        "mldsa87_sk_s2_share0,mldsa87_sk_s2_share1": "boolean:768:0x112233445566778899aabbccddeeff00112233445566778899aabbccddeeff00",
        "mldsa87_sk_t0": "unmasked:3328:0x0",
        "mldsa87_sign_kappa": "unmasked:32:0x0",
        "mldsa87_sign_var_rho_prime_share0,mldsa87_sign_var_rho_prime_share1": "boolean:66:0x112233445566778899aabbccddeeff00112233445566778899aabbccddeeff00",
    },
    target_b_secrets = {
        "mldsa87_mode": "unmasked:4:0x29d8e5c9",
        "mldsa87_mu": "unmasked:64:0x112233445566778899aabbccddeeff00112233445566778899aabbccddeeff00112233445566778899aabbccddeeff00112233445566778899aabbccddeeff00",
        "mldsa87_sk_rho": "unmasked:32:0x112233445566778899aabbccddeeff00112233445566778899aabbccddeeff00",
        "mldsa87_sk_s1_share0,mldsa87_sk_s1_share1": "boolean:672:0x998877665544332211aabbccddeeff00112233445566778899aabbccddeeff00",
        "mldsa87_sk_s2_share0,mldsa87_sk_s2_share1": "boolean:768:0x112233445566778899aabbccddeeff00112233445566778899aabbccddeeff00",
        "mldsa87_sk_t0": "unmasked:3328:0x0",
        "mldsa87_sign_kappa": "unmasked:32:0x0",
        "mldsa87_sign_var_rho_prime_share0,mldsa87_sign_var_rho_prime_share1": "boolean:66:0x112233445566778899aabbccddeeff00112233445566778899aabbccddeeff00",
    },
)

# Look for bypass of the norm check with an invalid signature in ML-DSA-87 verify
otbn_fi_sim_test(
    name = "mldsa87_verify_norm_bypass_fi_test",
    timeout = "eternal",
    attack_mode = "bypass",
    collision_size = 64,
    collision_symbol = "mldsa87_verify_res_c_tilde_prime",
    fixed_instruction_count = False,
    ok_size = 4,
    ok_symbol = "mldsa87_verify_res_ok",
    ok_value = "0x7baf73d2",
    tags = ["manual"],
    target = "//sw/otbn/crypto/mldsa87:run_mldsa87",
    target_a_secrets = {
        "mldsa87_mode": "unmasked:4:0x1f9b0e52",
        "mldsa87_pk_rho": "unmasked:32:0x2c5196092f075794742e9e0eb2e6d461ae5a4a391c137008c483e3412427f485",
        "mldsa87_pk_t1": "unmasked:2560:0x1e57ffd9eeec962f4ddb70969f5b71799a1c3f01ebdb6729047ac66b1cf83884d5915c72278ba36c58058a880bf1c2c9e554fd703fc3a1ca5462b132fbb441b5630cbb258ad6d025716768c928097765e3b6b4f1a76b02128f06cae567b478566f7ad5ec2862c70b455db6a8cb400a6cccc5b48694f051a13bfdfb080af7a3997ef7620fea3bec390cfb92a7b06d600455250b7cde988007be49cfce31b0a70356cf24199973c761fb4a6df16cb201957ab529f788bc4e4b7d2a93c218655a3a58834860d42f44d00e0394e5f5f388de3b17f45bd0354ef1485a819a60a1ca90e11300b4f032eea2f3f48ea0fa7a1c2c6741f8e632ab8e6504a23eee02945ab659727a5676cc39e29159cfad12751ad6ab67978311c7d856f753941774fa16e4fd9cbe7339052726404f062679eaed4837ca3061e811dcf20fa9f95d755cc9163e03023a57cc5dcb7a5fa27f54365fd04d5803f393569af10e64dc0860ece3cdf44a4cd45f4201c03c8e671faa01a343be77f593ee67ca490f9594a8f8ab3b6055ba2ff9d69d75b0014cf74323215714dd5a9b18d64a7332115960442aefdfc19705a5ffb74fa1ba1b03b3b1d786ee85774d6d1f48d548ed2d92c72461ac71308ac63727a424f93c9899b456583b284886121da51a2cfecd756a66c64ad22af846b117a422ea18f1321d0aeca48bce64317227df1d7b4653370cd9aaccf8212a97441dcec5084e93387a1907a55aa7bac9c0c49eb39149bdb3286825f360ad6ef97f51f0ee9652cc0af916362546672ee7ff36a8958c0e80c630deb12f8698e8d96dc376b8db42b9e131d4dc95f061521223d5e5b50263aa10447f97eefde6c876c0b3c83323c7beec0800a5f5516924cb56786b79073f12cfc914879e68258b55f0252527b3838a9496e165aa69ac2ce60097fefb2ef3a66cc7ff7a10f2c64978674ffe535249feb74d90ccae15bb106b736638ede7056c67c3fdfca8fa93b989d6d796eb63375b3ef550d342e5d8625f33650e9340a991f50691b70db27064f20500c85ca297b1e97591ef7b7c831e7cd6041dd1979e5a6048ea596f07197d0daccae9ab4cb3deaeca53442455f8d7d74524b3923dd6646533e72cc1d2675c53de8cf5d33042b5f146347fc9306aafb847c333a9e968672462baa1a0ab08825ab4a891f1143664629d7232757aa4dd82660ed403e1d479b6cb183d664085f4b21237505f56af986078ca0074d446c9592605916379aa4154e2fb95d40fd049b0ed059aff7a873f28404e42f1f552e499d12283af9048004f35d58512a6fd3790951bf1f3e3c1695e9ea86e000517bdcc80a75f5455c2631e707221396576db292863a2e5f5d66ea7d1968ed1e3223a993bf596c58502735982294c747cce3fc84cbd8eacee7af6d1f68236690187559276bada10a9af2e86a5995be0d7814bfdad2ec6a1e787b7f33c875dcf8d274d7b40f33c1290917d6d28be6971886e8bbe40013b6629dea15953cced067fbdaf1cbf1f3199e8bd2325f665d8f9b272bad8bdc413a73fab9f1437988da960534092e9b960ace950aab4bf36665b1ca17a5e19f416e28c1657d69ecd5a3bc48fb82c68363dcdb4071ad80dc7d29064a5a1b6c38e78074f74f6062d5c34169fe5336164b855be0d25713b48b57a2f0dd902bc67741b6a3e014c434b7dfb056b8831f218c9e77d11decac71c82d2204db5208935974d71c8f1ae2e1d3165ae892969ba286a59566661c2360b5190c3c21cdcdfc06d34d9634abcd4fed6de6f8c6f58e235f109289f5adda55294f70a606df8a793d03f7d26b351ad77bb9e501e94c0ff0ad970050e1f80b5334de354d58368ac7da42a35465e0582e23cf0e078599ad1df1aeb880cb21d1e78ef056a7196c87560deb1fedc47186bbf8a6869ae867bd612d5dca7eb60cd8c638228a6d767871e6f270decfcb13ace7b5cb33970c22481f2e3b4cd7b9018d7f070666bd1f723697484bf428e0ddb1d77b32528c99a686b973b7b0fe98eb83aa3605ff878bb881eb63addc1c9f6ec018bf78de29483aa9fe6ec700aa742b33545adc542d21f11d3c3e41ef20df396b0aea57756cea61f3df613cca03b7c2536abc4131460fa283325b614b3587394a0125c717431356d85632478159b6c4683031781ddfcd197c8302002d294c4a29751d81b6c2de05d9a10e4048293288d315da744c6f2d6c6dceab056c45034083d5586a625cb32675e33af7635db41ed8db317acf1f42f983458cc61253aa44f0f74b651ab1fc02de346d5388a7fa838dc5710ce99900185fb04c9d7322d4b4a5fe23243f68636ed5ca4c7c6c0c1b756f12572f9005591db1628cb6744c7e20347433fd8eefddc10376e58f5cf20b678a6162d1852c16cc5206e354c345bcdbbcb99cadf9839e43f078190dc2d5f5933a0791feb625856a424367181da039e16a237965e58a15d632044daf5670be2b1d8009046ae77c362596f46d8f7d1afb399677672d7d63261cf80d482b2e8ec33bc97b7ecae22cf33cc17a2132794ad07904316f72f56c34f75c1b18195e6ab6e1980a2b6f01235a2b198bcea6fb03cc6b89a7f34580610aad49fa3feb0571bf519cd975216ec79e64e43700c2f30676dd2fc41bddc04cacb765579a6b84379d40f91201657df8dc70afada1987ce6461282fa603fd5a96564a7ddd15e2e4bdd300062ec2c800cd4ce4c235317b27369b99f41d7604a4fdc9c962543c5bfbcfb8df00160e596a053109c9e6f53b8f53fa881b0b9fbdf9f7882d2fa467055ab558ce854643e0e0e7aca5ef28b49a88e6707c5def11a1dd042987c543f335b4a0e0d4d1c8748488693ee1337fd753982b7c738d98ff7f8b50ab18b84e7a50255429cd749691e03b6e138215bcdbfa24d94d88e922ce3327d3a1777181a668b4fce5297124e44632661fdbf74544294b94d5651bf4aceac209f6730514c96246a313c9c705e2529dbfdc4be7c5dd64a342176331a8d6ab51e997174d28f393d39ec9b9d4ceab18553ade0e83785631c8d4850208acd7131c2bfbf2a963ab0a295d4221f29aa3c6b68f229d1c43bb6db647deff4b751c80c4308c4f12567c03b3e73833d230ff8f82048bd5438c1712bd81cd1ab4525273c6b21bd4de8fd94953b93ef255dc9ab7234bc0a3307810683ce5591baeeafc58d0ea57b95bc8237afefccd028ac27f17ab3618889172023b9d7ffe835e18a5f73b2320a85bd596c7f7019a3d711f8448f9e0db7120136a2e698e4d5573ec9c51b897f52c24414b20b69e81cd2eb1f4d39a7984d5d142a3c8ca07a9d0547d0eee824b89f32229642f94bf16fd8d462b89ea6f760ff9e5d7947b2d049bb4e96ced005b4889b066265094a7a96233d3fea56eda66d31551f0cb2e176d5adce7870406559007d5cdea752018c356d4c28151ac7e82965383a51a378dcf91b7b0e040950fa37b964bb9889f083e9f26f6b402313f1dfd773d569225651f298c94a103a1378b44cc2d3767ca7103fd954f94e983bca9636b1e96eda50fdaf91fb26db8b7798baecaf9066828118a8a1bbd311ffc386c3574c80e50c5e53252fcf4a16a3654b9ca4b0f22e8e4dcf5107d7537891dc4e2",
        "mldsa87_sig_c_tilde": "unmasked:64:0x568cce1c192c26b2c7d6de7bbc97854bde83c51a0c5690328d88887ac37976e28cf479c48d68896c7039689621f8127f409eac80074054a8e5d22535e020419a",
        "mldsa87_sig_z": "unmasked:4480:0x6471bda438d7ff0ebe8b6d3c5822cb583fd8b6d3cd8b3ffdf2c740a311882de0c0c232569dff90e29ce6db5ff7c0d3cedc5cafe9f61344efe2d291b26768fc0a1729a378c3c9419499e47a45d1482bb3cc72af3e8a4e252549e6753e4567ffe56b6bcfd1b15ba1ce7cd3ba06dbaccf9c35a262398dfe08d7da2d06ad5eaf0a133ad8212ce6db8fa05d3a2b78701f66307f7f023ac7db883a175bc5de758ef21b73326ea2a870e4e5991022f38011895a44f4397414453971fa014398e1a08d3d53c10262969212674ab3eeada35c8276027e8cbab4514cc66e0c2ed7e3049aa0c22c6f955eae4d5f5528129f0a209bcc808503378a8314bdda26df433e367e4a1df81f8bba540bfd1c21f2244372e7b3983604495f3b3301045feadf311da31aa2c84e3426ff271df6b6c0e1f7a4934f6c09445a73a82f3b376a0940013b8f77528e06d8c4db37d03c017dd3a0008b90fab5953d6e65359169d8dbc51c7449aaf59db0e978f9a2664ce1ab29019fdf456ae186f142cbaf7ba25deed9fe864eff9ed21fae723f63f0a612b32ebd3eb01c6cb3d17c1bc73a1bca8b7e9e09be854241e5b9e7185d4ddb0513bfa5ad15be32a34bf2e58906815b69e055a4ba6d9d5ceaea19fe70f0f522ad4ac0b503b90725275130ea12313bf6ea6d16f4070c85599cfac4cb7464624a1dfee920e111e1533134c2b2cd651f5a3e1e7d4bfe4cc07b0b1f99190b9255345657641b19eae2289711d22ded15e7a04f38a042efbc9bb9ea09a88d06f9dde7cba39275a946f267d70e36a60731d20099fa355dc9ae2340a780e47086c6c534c8f7919235ce9472b3895321063aa99f49a335bb0f70444fe4605392547ee7f8267192b56b7b77d990e6f94c63cf34d4b7996d28de2642c719c0e362e6c4e0a775112a326e4e7c75b8a264bd72bf0753f8e7f828e550d04248d73ac088f7dbf49e9b40e79d3044522f2f8f878ac358ba862192ac1f116dc6fcbb7c79285e6196e71732aee5fc7e39aa122cacd47eee7089d615e4d26fe3d0967609ff9bd2ab60bc7412e6cf361d27591f3a9cac6a663f26f6c6f09c4bbfe8b11ed53fb1d2a18b8d9aa00ca6a290fb8d230b1653015fbe0f085944e61cde7befc5968888cb0100c1af9ab7142397ac3752636f6475c00109c7ad656fc9c2438eae823589845938228b2f1c4b72a3aa162de94b1968c6e8be7221c49a2df6ea94aed1bb3ee32293cba98e1a64d0c531be8c73d1abf377bd179d980b0b044f4393f01d79ad60abd79f67c5c74c5c58ad53db0cebd007a1f022dbd12627fc16e55c8f10943e5edd21a50dd72d53b494bc0af5f1d5536cfce96847207b0cbbc3803b3b375a6392db410e348658e79b4a52d34b450a2c0fd7dd428c046eff5f73748d704d4ded7f352e6c6cac00044ded53e3a57aecb2fd1bdb8b38451ff72ec531016285cb9ad950a4a9afa4f17f54e92722fd72a4fe8eb54d01334a7a165d944f1ae741c6d8de1565f0d72f39dad98eb0a86a9545569521aff20a00eb35f258454e63e242a109a5c2dfe46a9677e8baa77d4e839566fcb791be765e0e58f1b78f1a8898b321b1890499c9fa19fb7a1d19abfd1e5bb69fe20538957a8d91167f9405c45b6834b15a373cfd124d93891b03fb9c0b493414c6322936a4066f06d49407446840092cacebb4118a70b924605dad636506a5c90bbbdd5f3fc997699e2ab517098cb1d5e7cb8e933cb462511f10992e48ef9e3c130cdc3d49850443eb1681ff319fa768e21af05012d1c58f08f4678445e56c32655952fe1c69990fb8e1b77e6e7009ca74ab23230052f49603d4c10a33c4a18322b28f2de3c2fde91275117796f0b594f524688de8dda04894638c196abac4e66f3f912e54214ff69fdd87861f4a024b1c22d0cc8d93d52ae93c5ef7f8290aa7e00a956356508a44238269eb7c21c15455d898329e4a64a678342dcb669ae0d2ec74ea255f3c913801650b4aaddd0552e77a672beb80afce8350cbae28d3fad8d1d625acc28a100631353468cee54ff533653f6320bb46e02e20d9eef0a3219671de2117632cb3c329c88427c56a22489d79cc82e2ef25bf5c5b84ac21eeca92c5c31d14e4f8c52c45b19670ef63fd456f29df2b0fa4fa81345bec7e214a0ca613fd21f6469c7b7d6eea57c09e3978d1bbb0f40e9f81c266cc176777e387e5421135e6e7fe24d26ec1494999f1de1b2599de21160b44eea39e79e01b6922990ddaa3d61a49c53f30ca334012e1f8ebbd44c5e8f5f6a70b6a30c307efd0c8cf86d79ec64545672985bbfe2c8b423a7fe3a5d30dac7bffdf6fcb85ee93655d35ca16407ebf2efaf7dca3e0e6d2773cca8d0c2be72c3973cc8d1409d7750acddfed1a9518f08678ae1b7d09f768a3c558bf5991e99fef7785434e1101d63ec8d4563616d51afeb529de0caef7f668e1ed0eb7ac16d7c83f5afa3d9ad5ea09082aea319adfea34c60b59a70bb06ab7b3e2cb37fc47b35b9e423cab2c231303869aad84ba4a2a3a83f91ed54c0c505324d7873aa11d090d87d0c51e09acd98c6a0880ceec62103d77478ce1b39df386c7fd0eab30a42d6c3d00b24f6de27ade1837d0efee873deee9246e35e018fde8fcb07ebebd8fcc5e5142b3c8e05650f34903f92b73e0d14f41c8c5fe640b4ed9db1954b7f50e0cdc0562a7123f4094d4693339be70324b3e883de94b118140fd82757d9df2344ec7a0078d5088aaf0762a0d03b1580f672dfe84c7eed03d6f9e44bfea467f56a5cbf48828ebdd67f13b819019c57f48c04221dede93a0beb6f0a3a0508f8771cd9ad551c6c73951b3082e7c553c23cf6a8ab06312819d0f5907c37aa7c951ca4f6372303d700217b0874b9eff07cda62eafe95115271b3f4ee155e5bdddcee92d04ee0f6ed702f179622b3c77404238120a8cc51a1db18c337ceb793870c8590dd7e7d9c6c02cd7919c97131b5f7b72b9bbe848bcf90670312f086e79c5ff4520f8fbce916eca28664244672f7511cbc0fae092ab2563acb40cd42f9f6ad5306c786fa78ad60a687d4147cd16e475b961681fdc4dbd7e788cf68964b50db3902d1f34e4d98ce9eb89cb1dc1a9c8a2f5faf23162e8629d1941be17a2ec72f317f9105de5b4a848526f617a888e5b11e65af9e62dbacbf55c2e20d0a4e8c439eb2035749ecd109ac3c65bff0ed21564156ce29d76f8f0f5e7a7c827426aef160e26eacd3cff4474ae1f533472c4d95be0dfe3f59666072ff9d4d44e8faa338fa42f812c41053c667faf6fb793e6beb556db16e4e7a7dfabaae687d74e2edd2ffcd68da6374fc1c0af692dafb176b2e0a7c3bfd8cd8d73d13728ee6f88aae0d68a86c4da087e208069b28168b68af87d523d30aac54481f3faa71b30e9ebe43a38184e2a1d52d2fde7eab9d1560989e7d33b12cabf15dec1860463fa46527311cc5d39c8a6889fe6f7c3e361ae0f48125eb484a41accf7436a877dae6bb94d567bb2d1d6a5d4bd4f33aaeb9dc577e5ec2e30c2b62a4639d6ec7f0ad068a9bd47ea0149409e30867ed9f490396b81d5cbfab8ed5439cc62cb8672ce7d4c3338b726a9000769726efaf78073003dc9673801e0a7afe1fcfc79b53383e2c191e81a7ad956bfc5073e11b940a76e3c01f47aea6cfa5cbe793f6162b6c0cb752272a48fd2cfb4b054f9b9b0e52cdc9e6fca0a4dc3034076a587e76af237e573e4e3d4defc82a9bd8445bb8477e41aba600b204707b7763b962e2ec565534cf8c1c1f60055e30d6a2cb94409d3738d9e55ca174a5a872d96735b305c9ac8ce426fdcdb8b33b8b658a44b84b41ea1706e7241bbfe32ae02d6772acbb9792ea0d1243f9afb214eacb94dc77a3cf49f47f49bf8bc99f05dc68a3e3f5634d8e6452cd3e841c4e58c685751684d2662448632dfe7c94d1b2855198ef7500e0e409f487b354986c0ade5e547f7003d995a4127071e2ddc7e94b5fd5bfb65d15d12afb12da5fd46bccb093722517c476d5976f86de3ed733e875d8b6fb309bc5381e2abd7d977bef09b288e5902cfcf2d49ed7b83b876069c1d4ab7803bedd338a94816ff7a663f19ac2840ad8b5d09a3b21b73ad74e447ff932ad099de114a6ed4e0a1e1b1f323608737b8b6ff8fd2347d43d5f70dc5ab8adf74a4b6561cad912c134929f28de93dd53299c4bd7eb8e067a968d98e9cac33485864d44d420b12d767f67ca715216f88bb3a466c8ed893b786979aadea24fd50867134bb064f231491bba35ceb6f37a53f26ab6d1ac1b3dfd55f6877579fba0205783541fa943c18f9403eda7fb255ea6fcf5bd6f0413ad5eaadce9283fa0bab346f571b6711c2a4c922873eb29f3886db6be082e4b8e8b7941512b5c9b5752549c4533a19d94619eddd0cece999cab55a6a92e1ea604ce7d9b3ef552631690da37a080230f1a73958142c171ae1b2eade9fdb6702068aa72c84615889b1f6775bd519f55e67c9101fb16aec3088a5359b99d761843f705e5937db34aa5308729c0c14ca5739b858a747ab6387eacfc7f8a030dfe1bb466759c3a31994ea1b32bd4f0f356c9a38e9b04951703cedef1131980629ffc0448b227c4e01ff79c13d03fa5bf2909d7a8970d6bd61767f5a61b7e5a2a0afed361f964527fe876cb10f44398663e44809948722951f1c38cbe3fadee10084b5f13985bf0605c8250d8cc0e6200937aaebb271f70693c5222ea5226ef77e1ae7deceb4a82067626b68f6c7ee85cf5e1073ed1cb1e94d3fd0769d258beb31ae1c2b6103b7709b1d548b12ad7e557b1b248747565a331500db0f095ebb08c1a6014f16a814dcfecd4564ac50ef0d764346f3dc1c457c230f29614cca4d80ffe64f33af931d8532850c473cfae0f8661bd75351ef745bdd12ac6cc0538715d00899508c232346f6933cd003b2cf78f7df74424a54f4576599ca3723f1a395336e01809af575f3aaf3f9a3bdfc9f0cf14b3e35fb93ff802422d0779765552603bf0caf6a8b7d840cdb74e7a143bcc1363a659ece36eed17f181f7f5dd4e88826b4632bd813cca8f14a449f6ce973e786db1f77d1018fdb14a3f007f7afdfb115ad18a2b2f5ce87df736b5e891d8322d3a2c0c24606bba0e1a860ea87fa687ab15a56eb559f0030f4ea9dc236bc975e70cde5ee759ac6e9f8a7e64875b416ff4961c3f0a5f8a5096d4aeb184bef9c476aee3b08c84fd7ac88a3fb0fd3e30b00e11fd175151e65c7f27261d083b0c0e62673479bec2266221ea6640bdf9cdf7df9f14450d9b7a8a53b12627d6a0ef14c02796b0a7889f06f8ac90fae08c27efd1062942018cc158e69862c7e75a0c26d36887c61b08c5e185e8e8f98d3f9252b9054efcc6073646926cb5c68886a419a020425034afdfecb76adf76f71c93620bee78d73b6203175864296712bac19b730c9d043a8b0ae7afe1ad61265a309976fcdfe3251423bafc2e6bf30038c661a3b8bcb84ac0c8675d30598017cc97ad7d156a43fe7287b2ebd639c97b5194f25226632edc657ddab8ed29f34b4eec5fd837d467c901c13aaa1a3159950a1a90d56df0a48a78be643b4023bfe51509b54a1127834b34f9f5ceda6e3cbe66aa11aeec7ff6671b52b7ac4e7ab8099b7646fc11ac4a16188a86ef0e3345c8a0cb220a5bbba8521ee5ca61b55966f618ed45dc3a18425a1b9e86a06b5bb84e29badfde55eba89b68636cb96e91c3bc654b16c5fae17163e44eed2f9e9b6ff2bc99fdc95335d030b3b9911cd5150022b09c9bf5abb0e0ed4eb4227af5eecb2bc3acce0a3aa79b5abd0609cbffdb7b9b26cb110ed4623671727787589008847a79e8b277170eb21f11befb410aa5d903b21e7eac84440e2cd4acb150984e4066ea7c8ab008cf14572b76784b35fbe57e8359bfb762b05121e0841e37ec1ae8e93e7ab15c28ac01cc4b0e8a6958bea8cb2628c632dd202d30a4d1676aed098d5e2b2082393d8bfcb3c024f0594fad7317ef4a08f11e81b6faa2d35267a2bb569089acf7ecfe7d969346415c2fdbbecf25e7272cb1f04fe99b71276317fbe8c426a326510fa898e7c45fdddd16e96dc79427148ba203d0677be7decb02edb28f2985ff15083e97062db05a9e50f19fc05a33c1b11cb07d5fb4096a81bf39a0b9c52dd79e60287136454423861fbdc79f663076a4b9abd38d2c065f1419833d007d2e7543f4755fc3c477df46bf3e0e6743a95dd46a0cef1518e5995be8405cc6170ebf04c0b34aa010236c15edb4f0cddc0d2c0e4acf43717346e0356428907407d89d6c6d44d1f8fa64c586b921a25b03661b3eedd64303272c2a6d67c655a51b25383f8ce94",
        "mldsa87_sig_h": "unmasked:83:0x342c28231c1a0f070000000000000000000000000000000000000000000000b69e9d9c3c3b2905ede0ae3ee2ab989594f2e0c5b9b56b238e25f2e7e4d5b2978b7c62612aa3876968644b1511efe7caae786000",
        "mldsa87_mu": "unmasked:64:0x3a8119e4805ee48dbf8614312c78bcf08d561b85242e20a7c49d599759aec80acbfc2606f1a7c9d960a8cc88199d64c9d7f1b4a621e198874c7cefa29416fff8",
    },
    target_b_secrets = {
        "mldsa87_mode": "unmasked:4:0x1f9b0e52",
        "mldsa87_pk_rho": "unmasked:32:0x2c5196092f075794742e9e0eb2e6d461ae5a4a391c137008c483e3412427f485",
        "mldsa87_pk_t1": "unmasked:2560:0x1e57ffd9eeec962f4ddb70969f5b71799a1c3f01ebdb6729047ac66b1cf83884d5915c72278ba36c58058a880bf1c2c9e554fd703fc3a1ca5462b132fbb441b5630cbb258ad6d025716768c928097765e3b6b4f1a76b02128f06cae567b478566f7ad5ec2862c70b455db6a8cb400a6cccc5b48694f051a13bfdfb080af7a3997ef7620fea3bec390cfb92a7b06d600455250b7cde988007be49cfce31b0a70356cf24199973c761fb4a6df16cb201957ab529f788bc4e4b7d2a93c218655a3a58834860d42f44d00e0394e5f5f388de3b17f45bd0354ef1485a819a60a1ca90e11300b4f032eea2f3f48ea0fa7a1c2c6741f8e632ab8e6504a23eee02945ab659727a5676cc39e29159cfad12751ad6ab67978311c7d856f753941774fa16e4fd9cbe7339052726404f062679eaed4837ca3061e811dcf20fa9f95d755cc9163e03023a57cc5dcb7a5fa27f54365fd04d5803f393569af10e64dc0860ece3cdf44a4cd45f4201c03c8e671faa01a343be77f593ee67ca490f9594a8f8ab3b6055ba2ff9d69d75b0014cf74323215714dd5a9b18d64a7332115960442aefdfc19705a5ffb74fa1ba1b03b3b1d786ee85774d6d1f48d548ed2d92c72461ac71308ac63727a424f93c9899b456583b284886121da51a2cfecd756a66c64ad22af846b117a422ea18f1321d0aeca48bce64317227df1d7b4653370cd9aaccf8212a97441dcec5084e93387a1907a55aa7bac9c0c49eb39149bdb3286825f360ad6ef97f51f0ee9652cc0af916362546672ee7ff36a8958c0e80c630deb12f8698e8d96dc376b8db42b9e131d4dc95f061521223d5e5b50263aa10447f97eefde6c876c0b3c83323c7beec0800a5f5516924cb56786b79073f12cfc914879e68258b55f0252527b3838a9496e165aa69ac2ce60097fefb2ef3a66cc7ff7a10f2c64978674ffe535249feb74d90ccae15bb106b736638ede7056c67c3fdfca8fa93b989d6d796eb63375b3ef550d342e5d8625f33650e9340a991f50691b70db27064f20500c85ca297b1e97591ef7b7c831e7cd6041dd1979e5a6048ea596f07197d0daccae9ab4cb3deaeca53442455f8d7d74524b3923dd6646533e72cc1d2675c53de8cf5d33042b5f146347fc9306aafb847c333a9e968672462baa1a0ab08825ab4a891f1143664629d7232757aa4dd82660ed403e1d479b6cb183d664085f4b21237505f56af986078ca0074d446c9592605916379aa4154e2fb95d40fd049b0ed059aff7a873f28404e42f1f552e499d12283af9048004f35d58512a6fd3790951bf1f3e3c1695e9ea86e000517bdcc80a75f5455c2631e707221396576db292863a2e5f5d66ea7d1968ed1e3223a993bf596c58502735982294c747cce3fc84cbd8eacee7af6d1f68236690187559276bada10a9af2e86a5995be0d7814bfdad2ec6a1e787b7f33c875dcf8d274d7b40f33c1290917d6d28be6971886e8bbe40013b6629dea15953cced067fbdaf1cbf1f3199e8bd2325f665d8f9b272bad8bdc413a73fab9f1437988da960534092e9b960ace950aab4bf36665b1ca17a5e19f416e28c1657d69ecd5a3bc48fb82c68363dcdb4071ad80dc7d29064a5a1b6c38e78074f74f6062d5c34169fe5336164b855be0d25713b48b57a2f0dd902bc67741b6a3e014c434b7dfb056b8831f218c9e77d11decac71c82d2204db5208935974d71c8f1ae2e1d3165ae892969ba286a59566661c2360b5190c3c21cdcdfc06d34d9634abcd4fed6de6f8c6f58e235f109289f5adda55294f70a606df8a793d03f7d26b351ad77bb9e501e94c0ff0ad970050e1f80b5334de354d58368ac7da42a35465e0582e23cf0e078599ad1df1aeb880cb21d1e78ef056a7196c87560deb1fedc47186bbf8a6869ae867bd612d5dca7eb60cd8c638228a6d767871e6f270decfcb13ace7b5cb33970c22481f2e3b4cd7b9018d7f070666bd1f723697484bf428e0ddb1d77b32528c99a686b973b7b0fe98eb83aa3605ff878bb881eb63addc1c9f6ec018bf78de29483aa9fe6ec700aa742b33545adc542d21f11d3c3e41ef20df396b0aea57756cea61f3df613cca03b7c2536abc4131460fa283325b614b3587394a0125c717431356d85632478159b6c4683031781ddfcd197c8302002d294c4a29751d81b6c2de05d9a10e4048293288d315da744c6f2d6c6dceab056c45034083d5586a625cb32675e33af7635db41ed8db317acf1f42f983458cc61253aa44f0f74b651ab1fc02de346d5388a7fa838dc5710ce99900185fb04c9d7322d4b4a5fe23243f68636ed5ca4c7c6c0c1b756f12572f9005591db1628cb6744c7e20347433fd8eefddc10376e58f5cf20b678a6162d1852c16cc5206e354c345bcdbbcb99cadf9839e43f078190dc2d5f5933a0791feb625856a424367181da039e16a237965e58a15d632044daf5670be2b1d8009046ae77c362596f46d8f7d1afb399677672d7d63261cf80d482b2e8ec33bc97b7ecae22cf33cc17a2132794ad07904316f72f56c34f75c1b18195e6ab6e1980a2b6f01235a2b198bcea6fb03cc6b89a7f34580610aad49fa3feb0571bf519cd975216ec79e64e43700c2f30676dd2fc41bddc04cacb765579a6b84379d40f91201657df8dc70afada1987ce6461282fa603fd5a96564a7ddd15e2e4bdd300062ec2c800cd4ce4c235317b27369b99f41d7604a4fdc9c962543c5bfbcfb8df00160e596a053109c9e6f53b8f53fa881b0b9fbdf9f7882d2fa467055ab558ce854643e0e0e7aca5ef28b49a88e6707c5def11a1dd042987c543f335b4a0e0d4d1c8748488693ee1337fd753982b7c738d98ff7f8b50ab18b84e7a50255429cd749691e03b6e138215bcdbfa24d94d88e922ce3327d3a1777181a668b4fce5297124e44632661fdbf74544294b94d5651bf4aceac209f6730514c96246a313c9c705e2529dbfdc4be7c5dd64a342176331a8d6ab51e997174d28f393d39ec9b9d4ceab18553ade0e83785631c8d4850208acd7131c2bfbf2a963ab0a295d4221f29aa3c6b68f229d1c43bb6db647deff4b751c80c4308c4f12567c03b3e73833d230ff8f82048bd5438c1712bd81cd1ab4525273c6b21bd4de8fd94953b93ef255dc9ab7234bc0a3307810683ce5591baeeafc58d0ea57b95bc8237afefccd028ac27f17ab3618889172023b9d7ffe835e18a5f73b2320a85bd596c7f7019a3d711f8448f9e0db7120136a2e698e4d5573ec9c51b897f52c24414b20b69e81cd2eb1f4d39a7984d5d142a3c8ca07a9d0547d0eee824b89f32229642f94bf16fd8d462b89ea6f760ff9e5d7947b2d049bb4e96ced005b4889b066265094a7a96233d3fea56eda66d31551f0cb2e176d5adce7870406559007d5cdea752018c356d4c28151ac7e82965383a51a378dcf91b7b0e040950fa37b964bb9889f083e9f26f6b402313f1dfd773d569225651f298c94a103a1378b44cc2d3767ca7103fd954f94e983bca9636b1e96eda50fdaf91fb26db8b7798baecaf9066828118a8a1bbd311ffc386c3574c80e50c5e53252fcf4a16a3654b9ca4b0f22e8e4dcf5107d7537891dc4e2",
        "mldsa87_sig_c_tilde": "unmasked:64:0x568cce1c192c26b2c7d6de7bbc97854bde83c51a0c5690328d88887ac37976e28cf479c48d68896c7039689621f8127f409eac80074054a8e5d22535e020419a",
        "mldsa87_sig_z": "unmasked:4480:0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
        "mldsa87_sig_h": "unmasked:83:0x342c28231c1a0f070000000000000000000000000000000000000000000000b69e9d9c3c3b2905ede0ae3ee2ab989594f2e0c5b9b56b238e25f2e7e4d5b2978b7c62612aa3876968644b1511efe7caae786000",
        "mldsa87_mu": "unmasked:64:0x3a8119e4805ee48dbf8614312c78bcf08d561b85242e20a7c49d599759aec80acbfc2606f1a7c9d960a8cc88199d64c9d7f1b4a621e198874c7cefa29416fff8",
    },
)

# Look for bypass of the hint check with a malformed hint in ML-DSA-87 verify
otbn_fi_sim_test(
    name = "mldsa87_verify_hint_bypass_fi_test",
    timeout = "eternal",
    attack_mode = "bypass",
    collision_size = 64,
    collision_symbol = "mldsa87_verify_res_c_tilde_prime",
    fixed_instruction_count = False,
    ok_size = 4,
    ok_symbol = "mldsa87_verify_res_ok",
    ok_value = "0x7baf73d2",
    tags = ["manual"],
    target = "//sw/otbn/crypto/mldsa87:run_mldsa87",
    target_a_secrets = {
        "mldsa87_mode": "unmasked:4:0x1f9b0e52",
        "mldsa87_pk_rho": "unmasked:32:0x2c5196092f075794742e9e0eb2e6d461ae5a4a391c137008c483e3412427f485",
        "mldsa87_pk_t1": "unmasked:2560:0x1e57ffd9eeec962f4ddb70969f5b71799a1c3f01ebdb6729047ac66b1cf83884d5915c72278ba36c58058a880bf1c2c9e554fd703fc3a1ca5462b132fbb441b5630cbb258ad6d025716768c928097765e3b6b4f1a76b02128f06cae567b478566f7ad5ec2862c70b455db6a8cb400a6cccc5b48694f051a13bfdfb080af7a3997ef7620fea3bec390cfb92a7b06d600455250b7cde988007be49cfce31b0a70356cf24199973c761fb4a6df16cb201957ab529f788bc4e4b7d2a93c218655a3a58834860d42f44d00e0394e5f5f388de3b17f45bd0354ef1485a819a60a1ca90e11300b4f032eea2f3f48ea0fa7a1c2c6741f8e632ab8e6504a23eee02945ab659727a5676cc39e29159cfad12751ad6ab67978311c7d856f753941774fa16e4fd9cbe7339052726404f062679eaed4837ca3061e811dcf20fa9f95d755cc9163e03023a57cc5dcb7a5fa27f54365fd04d5803f393569af10e64dc0860ece3cdf44a4cd45f4201c03c8e671faa01a343be77f593ee67ca490f9594a8f8ab3b6055ba2ff9d69d75b0014cf74323215714dd5a9b18d64a7332115960442aefdfc19705a5ffb74fa1ba1b03b3b1d786ee85774d6d1f48d548ed2d92c72461ac71308ac63727a424f93c9899b456583b284886121da51a2cfecd756a66c64ad22af846b117a422ea18f1321d0aeca48bce64317227df1d7b4653370cd9aaccf8212a97441dcec5084e93387a1907a55aa7bac9c0c49eb39149bdb3286825f360ad6ef97f51f0ee9652cc0af916362546672ee7ff36a8958c0e80c630deb12f8698e8d96dc376b8db42b9e131d4dc95f061521223d5e5b50263aa10447f97eefde6c876c0b3c83323c7beec0800a5f5516924cb56786b79073f12cfc914879e68258b55f0252527b3838a9496e165aa69ac2ce60097fefb2ef3a66cc7ff7a10f2c64978674ffe535249feb74d90ccae15bb106b736638ede7056c67c3fdfca8fa93b989d6d796eb63375b3ef550d342e5d8625f33650e9340a991f50691b70db27064f20500c85ca297b1e97591ef7b7c831e7cd6041dd1979e5a6048ea596f07197d0daccae9ab4cb3deaeca53442455f8d7d74524b3923dd6646533e72cc1d2675c53de8cf5d33042b5f146347fc9306aafb847c333a9e968672462baa1a0ab08825ab4a891f1143664629d7232757aa4dd82660ed403e1d479b6cb183d664085f4b21237505f56af986078ca0074d446c9592605916379aa4154e2fb95d40fd049b0ed059aff7a873f28404e42f1f552e499d12283af9048004f35d58512a6fd3790951bf1f3e3c1695e9ea86e000517bdcc80a75f5455c2631e707221396576db292863a2e5f5d66ea7d1968ed1e3223a993bf596c58502735982294c747cce3fc84cbd8eacee7af6d1f68236690187559276bada10a9af2e86a5995be0d7814bfdad2ec6a1e787b7f33c875dcf8d274d7b40f33c1290917d6d28be6971886e8bbe40013b6629dea15953cced067fbdaf1cbf1f3199e8bd2325f665d8f9b272bad8bdc413a73fab9f1437988da960534092e9b960ace950aab4bf36665b1ca17a5e19f416e28c1657d69ecd5a3bc48fb82c68363dcdb4071ad80dc7d29064a5a1b6c38e78074f74f6062d5c34169fe5336164b855be0d25713b48b57a2f0dd902bc67741b6a3e014c434b7dfb056b8831f218c9e77d11decac71c82d2204db5208935974d71c8f1ae2e1d3165ae892969ba286a59566661c2360b5190c3c21cdcdfc06d34d9634abcd4fed6de6f8c6f58e235f109289f5adda55294f70a606df8a793d03f7d26b351ad77bb9e501e94c0ff0ad970050e1f80b5334de354d58368ac7da42a35465e0582e23cf0e078599ad1df1aeb880cb21d1e78ef056a7196c87560deb1fedc47186bbf8a6869ae867bd612d5dca7eb60cd8c638228a6d767871e6f270decfcb13ace7b5cb33970c22481f2e3b4cd7b9018d7f070666bd1f723697484bf428e0ddb1d77b32528c99a686b973b7b0fe98eb83aa3605ff878bb881eb63addc1c9f6ec018bf78de29483aa9fe6ec700aa742b33545adc542d21f11d3c3e41ef20df396b0aea57756cea61f3df613cca03b7c2536abc4131460fa283325b614b3587394a0125c717431356d85632478159b6c4683031781ddfcd197c8302002d294c4a29751d81b6c2de05d9a10e4048293288d315da744c6f2d6c6dceab056c45034083d5586a625cb32675e33af7635db41ed8db317acf1f42f983458cc61253aa44f0f74b651ab1fc02de346d5388a7fa838dc5710ce99900185fb04c9d7322d4b4a5fe23243f68636ed5ca4c7c6c0c1b756f12572f9005591db1628cb6744c7e20347433fd8eefddc10376e58f5cf20b678a6162d1852c16cc5206e354c345bcdbbcb99cadf9839e43f078190dc2d5f5933a0791feb625856a424367181da039e16a237965e58a15d632044daf5670be2b1d8009046ae77c362596f46d8f7d1afb399677672d7d63261cf80d482b2e8ec33bc97b7ecae22cf33cc17a2132794ad07904316f72f56c34f75c1b18195e6ab6e1980a2b6f01235a2b198bcea6fb03cc6b89a7f34580610aad49fa3feb0571bf519cd975216ec79e64e43700c2f30676dd2fc41bddc04cacb765579a6b84379d40f91201657df8dc70afada1987ce6461282fa603fd5a96564a7ddd15e2e4bdd300062ec2c800cd4ce4c235317b27369b99f41d7604a4fdc9c962543c5bfbcfb8df00160e596a053109c9e6f53b8f53fa881b0b9fbdf9f7882d2fa467055ab558ce854643e0e0e7aca5ef28b49a88e6707c5def11a1dd042987c543f335b4a0e0d4d1c8748488693ee1337fd753982b7c738d98ff7f8b50ab18b84e7a50255429cd749691e03b6e138215bcdbfa24d94d88e922ce3327d3a1777181a668b4fce5297124e44632661fdbf74544294b94d5651bf4aceac209f6730514c96246a313c9c705e2529dbfdc4be7c5dd64a342176331a8d6ab51e997174d28f393d39ec9b9d4ceab18553ade0e83785631c8d4850208acd7131c2bfbf2a963ab0a295d4221f29aa3c6b68f229d1c43bb6db647deff4b751c80c4308c4f12567c03b3e73833d230ff8f82048bd5438c1712bd81cd1ab4525273c6b21bd4de8fd94953b93ef255dc9ab7234bc0a3307810683ce5591baeeafc58d0ea57b95bc8237afefccd028ac27f17ab3618889172023b9d7ffe835e18a5f73b2320a85bd596c7f7019a3d711f8448f9e0db7120136a2e698e4d5573ec9c51b897f52c24414b20b69e81cd2eb1f4d39a7984d5d142a3c8ca07a9d0547d0eee824b89f32229642f94bf16fd8d462b89ea6f760ff9e5d7947b2d049bb4e96ced005b4889b066265094a7a96233d3fea56eda66d31551f0cb2e176d5adce7870406559007d5cdea752018c356d4c28151ac7e82965383a51a378dcf91b7b0e040950fa37b964bb9889f083e9f26f6b402313f1dfd773d569225651f298c94a103a1378b44cc2d3767ca7103fd954f94e983bca9636b1e96eda50fdaf91fb26db8b7798baecaf9066828118a8a1bbd311ffc386c3574c80e50c5e53252fcf4a16a3654b9ca4b0f22e8e4dcf5107d7537891dc4e2",
        "mldsa87_sig_c_tilde": "unmasked:64:0x568cce1c192c26b2c7d6de7bbc97854bde83c51a0c5690328d88887ac37976e28cf479c48d68896c7039689621f8127f409eac80074054a8e5d22535e020419a",
        "mldsa87_sig_z": "unmasked:4480:0x6471bda438d7ff0ebe8b6d3c5822cb583fd8b6d3cd8b3ffdf2c740a311882de0c0c232569dff90e29ce6db5ff7c0d3cedc5cafe9f61344efe2d291b26768fc0a1729a378c3c9419499e47a45d1482bb3cc72af3e8a4e252549e6753e4567ffe56b6bcfd1b15ba1ce7cd3ba06dbaccf9c35a262398dfe08d7da2d06ad5eaf0a133ad8212ce6db8fa05d3a2b78701f66307f7f023ac7db883a175bc5de758ef21b73326ea2a870e4e5991022f38011895a44f4397414453971fa014398e1a08d3d53c10262969212674ab3eeada35c8276027e8cbab4514cc66e0c2ed7e3049aa0c22c6f955eae4d5f5528129f0a209bcc808503378a8314bdda26df433e367e4a1df81f8bba540bfd1c21f2244372e7b3983604495f3b3301045feadf311da31aa2c84e3426ff271df6b6c0e1f7a4934f6c09445a73a82f3b376a0940013b8f77528e06d8c4db37d03c017dd3a0008b90fab5953d6e65359169d8dbc51c7449aaf59db0e978f9a2664ce1ab29019fdf456ae186f142cbaf7ba25deed9fe864eff9ed21fae723f63f0a612b32ebd3eb01c6cb3d17c1bc73a1bca8b7e9e09be854241e5b9e7185d4ddb0513bfa5ad15be32a34bf2e58906815b69e055a4ba6d9d5ceaea19fe70f0f522ad4ac0b503b90725275130ea12313bf6ea6d16f4070c85599cfac4cb7464624a1dfee920e111e1533134c2b2cd651f5a3e1e7d4bfe4cc07b0b1f99190b9255345657641b19eae2289711d22ded15e7a04f38a042efbc9bb9ea09a88d06f9dde7cba39275a946f267d70e36a60731d20099fa355dc9ae2340a780e47086c6c534c8f7919235ce9472b3895321063aa99f49a335bb0f70444fe4605392547ee7f8267192b56b7b77d990e6f94c63cf34d4b7996d28de2642c719c0e362e6c4e0a775112a326e4e7c75b8a264bd72bf0753f8e7f828e550d04248d73ac088f7dbf49e9b40e79d3044522f2f8f878ac358ba862192ac1f116dc6fcbb7c79285e6196e71732aee5fc7e39aa122cacd47eee7089d615e4d26fe3d0967609ff9bd2ab60bc7412e6cf361d27591f3a9cac6a663f26f6c6f09c4bbfe8b11ed53fb1d2a18b8d9aa00ca6a290fb8d230b1653015fbe0f085944e61cde7befc5968888cb0100c1af9ab7142397ac3752636f6475c00109c7ad656fc9c2438eae823589845938228b2f1c4b72a3aa162de94b1968c6e8be7221c49a2df6ea94aed1bb3ee32293cba98e1a64d0c531be8c73d1abf377bd179d980b0b044f4393f01d79ad60abd79f67c5c74c5c58ad53db0cebd007a1f022dbd12627fc16e55c8f10943e5edd21a50dd72d53b494bc0af5f1d5536cfce96847207b0cbbc3803b3b375a6392db410e348658e79b4a52d34b450a2c0fd7dd428c046eff5f73748d704d4ded7f352e6c6cac00044ded53e3a57aecb2fd1bdb8b38451ff72ec531016285cb9ad950a4a9afa4f17f54e92722fd72a4fe8eb54d01334a7a165d944f1ae741c6d8de1565f0d72f39dad98eb0a86a9545569521aff20a00eb35f258454e63e242a109a5c2dfe46a9677e8baa77d4e839566fcb791be765e0e58f1b78f1a8898b321b1890499c9fa19fb7a1d19abfd1e5bb69fe20538957a8d91167f9405c45b6834b15a373cfd124d93891b03fb9c0b493414c6322936a4066f06d49407446840092cacebb4118a70b924605dad636506a5c90bbbdd5f3fc997699e2ab517098cb1d5e7cb8e933cb462511f10992e48ef9e3c130cdc3d49850443eb1681ff319fa768e21af05012d1c58f08f4678445e56c32655952fe1c69990fb8e1b77e6e7009ca74ab23230052f49603d4c10a33c4a18322b28f2de3c2fde91275117796f0b594f524688de8dda04894638c196abac4e66f3f912e54214ff69fdd87861f4a024b1c22d0cc8d93d52ae93c5ef7f8290aa7e00a956356508a44238269eb7c21c15455d898329e4a64a678342dcb669ae0d2ec74ea255f3c913801650b4aaddd0552e77a672beb80afce8350cbae28d3fad8d1d625acc28a100631353468cee54ff533653f6320bb46e02e20d9eef0a3219671de2117632cb3c329c88427c56a22489d79cc82e2ef25bf5c5b84ac21eeca92c5c31d14e4f8c52c45b19670ef63fd456f29df2b0fa4fa81345bec7e214a0ca613fd21f6469c7b7d6eea57c09e3978d1bbb0f40e9f81c266cc176777e387e5421135e6e7fe24d26ec1494999f1de1b2599de21160b44eea39e79e01b6922990ddaa3d61a49c53f30ca334012e1f8ebbd44c5e8f5f6a70b6a30c307efd0c8cf86d79ec64545672985bbfe2c8b423a7fe3a5d30dac7bffdf6fcb85ee93655d35ca16407ebf2efaf7dca3e0e6d2773cca8d0c2be72c3973cc8d1409d7750acddfed1a9518f08678ae1b7d09f768a3c558bf5991e99fef7785434e1101d63ec8d4563616d51afeb529de0caef7f668e1ed0eb7ac16d7c83f5afa3d9ad5ea09082aea319adfea34c60b59a70bb06ab7b3e2cb37fc47b35b9e423cab2c231303869aad84ba4a2a3a83f91ed54c0c505324d7873aa11d090d87d0c51e09acd98c6a0880ceec62103d77478ce1b39df386c7fd0eab30a42d6c3d00b24f6de27ade1837d0efee873deee9246e35e018fde8fcb07ebebd8fcc5e5142b3c8e05650f34903f92b73e0d14f41c8c5fe640b4ed9db1954b7f50e0cdc0562a7123f4094d4693339be70324b3e883de94b118140fd82757d9df2344ec7a0078d5088aaf0762a0d03b1580f672dfe84c7eed03d6f9e44bfea467f56a5cbf48828ebdd67f13b819019c57f48c04221dede93a0beb6f0a3a0508f8771cd9ad551c6c73951b3082e7c553c23cf6a8ab06312819d0f5907c37aa7c951ca4f6372303d700217b0874b9eff07cda62eafe95115271b3f4ee155e5bdddcee92d04ee0f6ed702f179622b3c77404238120a8cc51a1db18c337ceb793870c8590dd7e7d9c6c02cd7919c97131b5f7b72b9bbe848bcf90670312f086e79c5ff4520f8fbce916eca28664244672f7511cbc0fae092ab2563acb40cd42f9f6ad5306c786fa78ad60a687d4147cd16e475b961681fdc4dbd7e788cf68964b50db3902d1f34e4d98ce9eb89cb1dc1a9c8a2f5faf23162e8629d1941be17a2ec72f317f9105de5b4a848526f617a888e5b11e65af9e62dbacbf55c2e20d0a4e8c439eb2035749ecd109ac3c65bff0ed21564156ce29d76f8f0f5e7a7c827426aef160e26eacd3cff4474ae1f533472c4d95be0dfe3f59666072ff9d4d44e8faa338fa42f812c41053c667faf6fb793e6beb556db16e4e7a7dfabaae687d74e2edd2ffcd68da6374fc1c0af692dafb176b2e0a7c3bfd8cd8d73d13728ee6f88aae0d68a86c4da087e208069b28168b68af87d523d30aac54481f3faa71b30e9ebe43a38184e2a1d52d2fde7eab9d1560989e7d33b12cabf15dec1860463fa46527311cc5d39c8a6889fe6f7c3e361ae0f48125eb484a41accf7436a877dae6bb94d567bb2d1d6a5d4bd4f33aaeb9dc577e5ec2e30c2b62a4639d6ec7f0ad068a9bd47ea0149409e30867ed9f490396b81d5cbfab8ed5439cc62cb8672ce7d4c3338b726a9000769726efaf78073003dc9673801e0a7afe1fcfc79b53383e2c191e81a7ad956bfc5073e11b940a76e3c01f47aea6cfa5cbe793f6162b6c0cb752272a48fd2cfb4b054f9b9b0e52cdc9e6fca0a4dc3034076a587e76af237e573e4e3d4defc82a9bd8445bb8477e41aba600b204707b7763b962e2ec565534cf8c1c1f60055e30d6a2cb94409d3738d9e55ca174a5a872d96735b305c9ac8ce426fdcdb8b33b8b658a44b84b41ea1706e7241bbfe32ae02d6772acbb9792ea0d1243f9afb214eacb94dc77a3cf49f47f49bf8bc99f05dc68a3e3f5634d8e6452cd3e841c4e58c685751684d2662448632dfe7c94d1b2855198ef7500e0e409f487b354986c0ade5e547f7003d995a4127071e2ddc7e94b5fd5bfb65d15d12afb12da5fd46bccb093722517c476d5976f86de3ed733e875d8b6fb309bc5381e2abd7d977bef09b288e5902cfcf2d49ed7b83b876069c1d4ab7803bedd338a94816ff7a663f19ac2840ad8b5d09a3b21b73ad74e447ff932ad099de114a6ed4e0a1e1b1f323608737b8b6ff8fd2347d43d5f70dc5ab8adf74a4b6561cad912c134929f28de93dd53299c4bd7eb8e067a968d98e9cac33485864d44d420b12d767f67ca715216f88bb3a466c8ed893b786979aadea24fd50867134bb064f231491bba35ceb6f37a53f26ab6d1ac1b3dfd55f6877579fba0205783541fa943c18f9403eda7fb255ea6fcf5bd6f0413ad5eaadce9283fa0bab346f571b6711c2a4c922873eb29f3886db6be082e4b8e8b7941512b5c9b5752549c4533a19d94619eddd0cece999cab55a6a92e1ea604ce7d9b3ef552631690da37a080230f1a73958142c171ae1b2eade9fdb6702068aa72c84615889b1f6775bd519f55e67c9101fb16aec3088a5359b99d761843f705e5937db34aa5308729c0c14ca5739b858a747ab6387eacfc7f8a030dfe1bb466759c3a31994ea1b32bd4f0f356c9a38e9b04951703cedef1131980629ffc0448b227c4e01ff79c13d03fa5bf2909d7a8970d6bd61767f5a61b7e5a2a0afed361f964527fe876cb10f44398663e44809948722951f1c38cbe3fadee10084b5f13985bf0605c8250d8cc0e6200937aaebb271f70693c5222ea5226ef77e1ae7deceb4a82067626b68f6c7ee85cf5e1073ed1cb1e94d3fd0769d258beb31ae1c2b6103b7709b1d548b12ad7e557b1b248747565a331500db0f095ebb08c1a6014f16a814dcfecd4564ac50ef0d764346f3dc1c457c230f29614cca4d80ffe64f33af931d8532850c473cfae0f8661bd75351ef745bdd12ac6cc0538715d00899508c232346f6933cd003b2cf78f7df74424a54f4576599ca3723f1a395336e01809af575f3aaf3f9a3bdfc9f0cf14b3e35fb93ff802422d0779765552603bf0caf6a8b7d840cdb74e7a143bcc1363a659ece36eed17f181f7f5dd4e88826b4632bd813cca8f14a449f6ce973e786db1f77d1018fdb14a3f007f7afdfb115ad18a2b2f5ce87df736b5e891d8322d3a2c0c24606bba0e1a860ea87fa687ab15a56eb559f0030f4ea9dc236bc975e70cde5ee759ac6e9f8a7e64875b416ff4961c3f0a5f8a5096d4aeb184bef9c476aee3b08c84fd7ac88a3fb0fd3e30b00e11fd175151e65c7f27261d083b0c0e62673479bec2266221ea6640bdf9cdf7df9f14450d9b7a8a53b12627d6a0ef14c02796b0a7889f06f8ac90fae08c27efd1062942018cc158e69862c7e75a0c26d36887c61b08c5e185e8e8f98d3f9252b9054efcc6073646926cb5c68886a419a020425034afdfecb76adf76f71c93620bee78d73b6203175864296712bac19b730c9d043a8b0ae7afe1ad61265a309976fcdfe3251423bafc2e6bf30038c661a3b8bcb84ac0c8675d30598017cc97ad7d156a43fe7287b2ebd639c97b5194f25226632edc657ddab8ed29f34b4eec5fd837d467c901c13aaa1a3159950a1a90d56df0a48a78be643b4023bfe51509b54a1127834b34f9f5ceda6e3cbe66aa11aeec7ff6671b52b7ac4e7ab8099b7646fc11ac4a16188a86ef0e3345c8a0cb220a5bbba8521ee5ca61b55966f618ed45dc3a18425a1b9e86a06b5bb84e29badfde55eba89b68636cb96e91c3bc654b16c5fae17163e44eed2f9e9b6ff2bc99fdc95335d030b3b9911cd5150022b09c9bf5abb0e0ed4eb4227af5eecb2bc3acce0a3aa79b5abd0609cbffdb7b9b26cb110ed4623671727787589008847a79e8b277170eb21f11befb410aa5d903b21e7eac84440e2cd4acb150984e4066ea7c8ab008cf14572b76784b35fbe57e8359bfb762b05121e0841e37ec1ae8e93e7ab15c28ac01cc4b0e8a6958bea8cb2628c632dd202d30a4d1676aed098d5e2b2082393d8bfcb3c024f0594fad7317ef4a08f11e81b6faa2d35267a2bb569089acf7ecfe7d969346415c2fdbbecf25e7272cb1f04fe99b71276317fbe8c426a326510fa898e7c45fdddd16e96dc79427148ba203d0677be7decb02edb28f2985ff15083e97062db05a9e50f19fc05a33c1b11cb07d5fb4096a81bf39a0b9c52dd79e60287136454423861fbdc79f663076a4b9abd38d2c065f1419833d007d2e7543f4755fc3c477df46bf3e0e6743a95dd46a0cef1518e5995be8405cc6170ebf04c0b34aa010236c15edb4f0cddc0d2c0e4acf43717346e0356428907407d89d6c6d44d1f8fa64c586b921a25b03661b3eedd64303272c2a6d67c655a51b25383f8ce94",
        "mldsa87_sig_h": "unmasked:83:0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
        "mldsa87_mu": "unmasked:64:0x3a8119e4805ee48dbf8614312c78bcf08d561b85242e20a7c49d599759aec80acbfc2606f1a7c9d960a8cc88199d64c9d7f1b4a621e198874c7cefa29416fff8",
    },
)

# Look for collisions in masked SHA-256 output state between two different messages
otbn_fi_sim_test(
    name = "sha256_fi_test",
    timeout = "eternal",
    attack_mode = "collision",
    col_threshold = "0.75",
    collision_mode = "boolean",
    collision_size = 32,
    collision_symbol = "state_s0,state_s1",
    fixed_instruction_count = True,
    ok_size = 4,
    ok_symbol = "num_msg_chunks",
    ok_value = "0x1",
    tags = ["manual"],
    target = "//sw/otbn/crypto/sha2:run_sha256",
    target_a_secrets = {
        "num_msg_chunks": "unmasked:4:0x1",
        "state_s0,state_s1": "boolean:32:0x6a09e667bb67ae853c6ef372a54ff53a510e527f9b05688c1f83d9ab5be0cd19",
        "msg_s0,msg_s1": "boolean:64:0x112233445566778899aabbccddeeff00112233445566778899aabbccddeeff00112233445566778899aabbccddeeff00112233445566778899aabbccddeeff00",
    },
    target_b_secrets = {
        "num_msg_chunks": "unmasked:4:0x1",
        "state_s0,state_s1": "boolean:32:0x6a09e667bb67ae853c6ef372a54ff53a510e527f9b05688c1f83d9ab5be0cd19",
        "msg_s0,msg_s1": "boolean:64:0x998877665544332211aabbccddeeff00112233445566778899aabbccddeeff00112233445566778899aabbccddeeff00112233445566778899aabbccddeeff00",
    },
)

# Look for collisions in masked SHA-384 output state between two different messages
otbn_fi_sim_test(
    name = "sha384_fi_test",
    timeout = "eternal",
    attack_mode = "collision",
    col_threshold = "0.75",
    collision_mode = "boolean",
    collision_size = 64,
    collision_symbol = "state_s0,state_s1",
    fixed_instruction_count = True,
    ok_size = 4,
    ok_symbol = "n_chunks",
    ok_value = "0x1",
    tags = ["manual"],
    target = "//sw/otbn/crypto/sha2:run_sha384",
    target_a_secrets = {
        "n_chunks": "unmasked:4:0x1",
        "state_s0,state_s1": "boolean:64:0xcbbb9d5dc1059ed8629a292a367cd5079159015a3070dd17152fecd8f70e593967332667ffc00b318eb44a8768581511db0c2e0d64f98fa747b5481dbefa4fa4",
        "msg_s0,msg_s1": "boolean:128:0x112233445566778899aabbccddeeff00112233445566778899aabbccddeeff00112233445566778899aabbccddeeff00112233445566778899aabbccddeeff00112233445566778899aabbccddeeff00112233445566778899aabbccddeeff00112233445566778899aabbccddeeff00112233445566778899aabbccddeeff00",
    },
    target_b_secrets = {
        "n_chunks": "unmasked:4:0x1",
        "state_s0,state_s1": "boolean:64:0xcbbb9d5dc1059ed8629a292a367cd5079159015a3070dd17152fecd8f70e593967332667ffc00b318eb44a8768581511db0c2e0d64f98fa747b5481dbefa4fa4",
        "msg_s0,msg_s1": "boolean:128:0x998877665544332211aabbccddeeff00112233445566778899aabbccddeeff00112233445566778899aabbccddeeff00112233445566778899aabbccddeeff00112233445566778899aabbccddeeff00112233445566778899aabbccddeeff00112233445566778899aabbccddeeff00112233445566778899aabbccddeeff00",
    },
)

# Look for collisions in masked SHA-512 output state between two different messages
otbn_fi_sim_test(
    name = "sha512_fi_test",
    timeout = "eternal",
    attack_mode = "collision",
    col_threshold = "0.75",
    collision_mode = "boolean",
    collision_size = 64,
    collision_symbol = "state_s0,state_s1",
    fixed_instruction_count = True,
    ok_size = 4,
    ok_symbol = "n_chunks",
    ok_value = "0x1",
    tags = ["manual"],
    target = "//sw/otbn/crypto/sha2:run_sha512",
    target_a_secrets = {
        "n_chunks": "unmasked:4:0x1",
        "state_s0,state_s1": "boolean:64:0x6a09e667f3bcc908bb67ae8584caa73b3c6ef372fe94f82ba54ff53a5f1d36f1510e527fade682d19b05688c2b3e6c1f1f83d9abfb41bd6b5be0cd19137e2179",
        "msg_s0,msg_s1": "boolean:128:0x112233445566778899aabbccddeeff00112233445566778899aabbccddeeff00112233445566778899aabbccddeeff00112233445566778899aabbccddeeff00112233445566778899aabbccddeeff00112233445566778899aabbccddeeff00112233445566778899aabbccddeeff00112233445566778899aabbccddeeff00",
    },
    target_b_secrets = {
        "n_chunks": "unmasked:4:0x1",
        "state_s0,state_s1": "boolean:64:0x6a09e667f3bcc908bb67ae8584caa73b3c6ef372fe94f82ba54ff53a5f1d36f1510e527fade682d19b05688c2b3e6c1f1f83d9abfb41bd6b5be0cd19137e2179",
        "msg_s0,msg_s1": "boolean:128:0x998877665544332211aabbccddeeff00112233445566778899aabbccddeeff00112233445566778899aabbccddeeff00112233445566778899aabbccddeeff00112233445566778899aabbccddeeff00112233445566778899aabbccddeeff00112233445566778899aabbccddeeff00112233445566778899aabbccddeeff00",
    },
)

# Look for collisions in masked HKDF-SHA256 OKM between two different secret IKMs
otbn_fi_sim_test(
    name = "hkdf_sha256_fi_test",
    timeout = "eternal",
    attack_mode = "collision",
    col_threshold = "0.75",
    collision_mode = "boolean",
    collision_size = 32,
    collision_symbol = "okm_s0,okm_s1",
    fixed_instruction_count = False,
    ok_size = 4,
    ok_symbol = "num_okm_blocks",
    ok_value = "0x1",
    tags = ["manual"],
    target = "//sw/otbn/crypto/sha2:run_hkdf_sha256",
    target_a_secrets = {
        "ikm_len": "unmasked:4:0x00000016",
        "info": "unmasked:96:0xf0f1f2f3f4f5f6f7f8f9",
        "info_len": "unmasked:4:0x0000000a",
        "num_okm_blocks": "unmasked:4:0x00000001",
        "salt": "unmasked:64:0x000102030405060708090a0b0c",
        "ikm_s0,ikm_s1": "boolean:96:0x0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b",
    },
    target_b_secrets = {
        "ikm_len": "unmasked:4:0x00000016",
        "info": "unmasked:96:0xf0f1f2f3f4f5f6f7f8f9",
        "info_len": "unmasked:4:0x0000000a",
        "num_okm_blocks": "unmasked:4:0x00000001",
        "salt": "unmasked:64:0x000102030405060708090a0b0c",
        "ikm_s0,ikm_s1": "boolean:96:0x99999999999999999999999999999999999999999999",
    },
)

# Look for collisions in masked HKDF-SHA384 OKM between two different secret IKMs
otbn_fi_sim_test(
    name = "hkdf_sha384_fi_test",
    timeout = "eternal",
    attack_mode = "collision",
    col_threshold = "0.75",
    collision_mode = "boolean",
    collision_size = 48,
    collision_symbol = "okm_s0,okm_s1",
    fixed_instruction_count = False,
    ok_size = 4,
    ok_symbol = "num_okm_blocks",
    ok_value = "0x1",
    tags = ["manual"],
    target = "//sw/otbn/crypto/sha2:run_hkdf_sha384",
    target_a_secrets = {
        "ikm_len": "unmasked:4:0x00000016",
        "info": "unmasked:96:0xf0f1f2f3f4f5f6f7f8f9",
        "info_len": "unmasked:4:0x0000000a",
        "num_okm_blocks": "unmasked:4:0x00000001",
        "salt": "unmasked:128:0x000102030405060708090a0b0c",
        "ikm_s0,ikm_s1": "boolean:128:0x0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b",
    },
    target_b_secrets = {
        "ikm_len": "unmasked:4:0x00000016",
        "info": "unmasked:96:0xf0f1f2f3f4f5f6f7f8f9",
        "info_len": "unmasked:4:0x0000000a",
        "num_okm_blocks": "unmasked:4:0x00000001",
        "salt": "unmasked:128:0x000102030405060708090a0b0c",
        "ikm_s0,ikm_s1": "boolean:128:0x99999999999999999999999999999999999999999999",
    },
)

# Look for collisions in masked HKDF-SHA512 OKM between two different secret IKMs
otbn_fi_sim_test(
    name = "hkdf_sha512_fi_test",
    timeout = "eternal",
    attack_mode = "collision",
    col_threshold = "0.75",
    collision_mode = "boolean",
    collision_size = 64,
    collision_symbol = "okm_s0,okm_s1",
    fixed_instruction_count = False,
    ok_size = 4,
    ok_symbol = "num_okm_blocks",
    ok_value = "0x1",
    tags = ["manual"],
    target = "//sw/otbn/crypto/sha2:run_hkdf_sha512",
    target_a_secrets = {
        "ikm_len": "unmasked:4:0x00000016",
        "info": "unmasked:96:0xf0f1f2f3f4f5f6f7f8f9",
        "info_len": "unmasked:4:0x0000000a",
        "num_okm_blocks": "unmasked:4:0x00000001",
        "salt": "unmasked:128:0x000102030405060708090a0b0c",
        "ikm_s0,ikm_s1": "boolean:128:0x0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b",
    },
    target_b_secrets = {
        "ikm_len": "unmasked:4:0x00000016",
        "info": "unmasked:96:0xf0f1f2f3f4f5f6f7f8f9",
        "info_len": "unmasked:4:0x0000000a",
        "num_okm_blocks": "unmasked:4:0x00000001",
        "salt": "unmasked:128:0x000102030405060708090a0b0c",
        "ikm_s0,ikm_s1": "boolean:128:0x99999999999999999999999999999999999999999999",
    },
)

# Look for collisions in masked HKDF-SHA384 OKM between two different salts
# (models keymgr_dpe sw_binding / measurement bypass).
otbn_fi_sim_test(
    name = "hkdf_sha384_salt_fi_test",
    timeout = "eternal",
    attack_mode = "collision",
    col_threshold = "0.75",
    collision_mode = "boolean",
    collision_size = 48,
    collision_symbol = "okm_s0,okm_s1",
    fixed_instruction_count = False,
    ok_size = 4,
    ok_symbol = "num_okm_blocks",
    ok_value = "0x1",
    tags = ["manual"],
    target = "//sw/otbn/crypto/sha2:run_hkdf_sha384",
    target_a_secrets = {
        "ikm_len": "unmasked:4:0x00000030",
        "info": "unmasked:96:0x00",
        "info_len": "unmasked:4:0x00000000",
        "num_okm_blocks": "unmasked:4:0x00000001",
        "salt": "unmasked:128:0x000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f",
        "ikm_s0,ikm_s1": "boolean:128:0x0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b",
    },
    target_b_secrets = {
        "ikm_len": "unmasked:4:0x00000030",
        "info": "unmasked:96:0x00",
        "info_len": "unmasked:4:0x00000000",
        "num_okm_blocks": "unmasked:4:0x00000001",
        "salt": "unmasked:128:0xf0e1d2c3b4a5968778695a4b3c2d1e0f99887766554433221100ffeeddccbbaa",
        "ikm_s0,ikm_s1": "boolean:128:0x0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b",
    },
)
