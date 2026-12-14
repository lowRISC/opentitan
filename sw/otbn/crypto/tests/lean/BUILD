# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

package(default_visibility = ["//visibility:public"])

filegroup(
    name = "hkdf_sha256_lean_srcs",
    srcs = [
        "OtbnHkdf.lean",
        "OtbnHkdf/HkdfProof.lean",
        "OtbnHkdf/HkdfSubroutines.lean",
        "OtbnHkdf/HmacProof.lean",
        "OtbnHkdf/Lemmas.lean",
        "OtbnHkdf/OtbnISA.lean",
        "OtbnHkdf/Program.lean",
        "OtbnHkdf/Sha256BlockProof.lean",
        "OtbnHkdf/Sha256RoundProof.lean",
        "OtbnHkdf/Sha256Subroutines.lean",
        "OtbnHkdf/Spec.lean",
        "OtbnHkdf/SymExec.lean",
        "OtbnHkdf/SymExecExtra.lean",
        "lake-manifest.json",
        "lakefile.toml",
        "lean-toolchain",
    ],
)

filegroup(
    name = "hkdf_sha384_lean_srcs",
    srcs = [
        "OtbnHkdf384.lean",
        "OtbnHkdf384/HkdfProof.lean",
        "OtbnHkdf384/HkdfSubroutines.lean",
        "OtbnHkdf384/HmacProof.lean",
        "OtbnHkdf384/Lemmas.lean",
        "OtbnHkdf384/Program.lean",
        "OtbnHkdf384/Sha384BlockProof.lean",
        "OtbnHkdf384/Sha384RoundProof.lean",
        "OtbnHkdf384/Sha384Subroutines.lean",
        "OtbnHkdf384/Spec.lean",
        ":hkdf_sha256_lean_srcs",
    ],
)

sh_test(
    name = "hkdf_sha256_program_check_test",
    size = "small",
    srcs = ["scripts/run_program_check_test.sh"],
    args = [
        "$(rootpath scripts/gen_program.py)",
        "hkdf_sha256",
        "$(rootpath OtbnHkdf/Program.lean)",
        "$(rootpath //sw/otbn/crypto/sha2:run_hkdf_sha256.s)",
    ],
    data = [
        "OtbnHkdf/Program.lean",
        "scripts/gen_program.py",
        "//sw/otbn/crypto/sha2:hkdf_sha256_masked.s",
        "//sw/otbn/crypto/sha2:run_hkdf_sha256.s",
        "//sw/otbn/crypto/sha2:sha256_masked.s",
    ],
)

sh_test(
    name = "hkdf_sha256_proof_test",
    size = "large",
    srcs = ["scripts/run_lean_proof_test.sh"],
    args = [
        "$(rootpath //third_party/lean:lake)",
        "$(rootpath lakefile.toml)",
        "OtbnHkdf",
        "OtbnHkdf.HkdfProof.main_hkdf_sha256_correct",
    ],
    data = [
        "lakefile.toml",
        ":hkdf_sha256_lean_srcs",
        "//third_party/lean:lake",
        "//third_party/lean:toolchain_files",
    ],
)

sh_test(
    name = "hkdf_sha384_program_check_test",
    size = "small",
    srcs = ["scripts/run_program_check_test.sh"],
    args = [
        "$(rootpath scripts/gen_program.py)",
        "hkdf_sha384",
        "$(rootpath OtbnHkdf384/Program.lean)",
        "$(rootpath //sw/otbn/crypto/sha2:run_hkdf_sha384.s)",
    ],
    data = [
        "OtbnHkdf384/Program.lean",
        "scripts/gen_program.py",
        "//sw/otbn/crypto/sha2:hkdf_sha384_masked.s",
        "//sw/otbn/crypto/sha2:run_hkdf_sha384.s",
        "//sw/otbn/crypto/sha2:sha384_masked.s",
    ],
)

sh_test(
    name = "hkdf_sha384_proof_test",
    size = "large",
    srcs = ["scripts/run_lean_proof_test.sh"],
    args = [
        "$(rootpath //third_party/lean:lake)",
        "$(rootpath lakefile.toml)",
        "OtbnHkdf384",
        "OtbnHkdf384.HkdfProof.main_hkdf_sha384_correct",
    ],
    data = [
        "lakefile.toml",
        ":hkdf_sha384_lean_srcs",
        "//third_party/lean:lake",
        "//third_party/lean:toolchain_files",
    ],
)
