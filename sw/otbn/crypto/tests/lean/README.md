# Lean 4 Formal Verification of OTBN Masked HKDF (SHA-256 & SHA-384)

This directory contains standalone, zero-dependency Lean 4 formal proofs of
functional correctness for OpenTitan's masked HKDF-SHA256 and HKDF-SHA384 OTBN
applications:

- **HKDF-SHA256** (`OtbnHkdf`):
  - `sw/otbn/crypto/sha2/run_hkdf_sha256.s`
  - `sw/otbn/crypto/sha2/hkdf_sha256_masked.s`
  - `sw/otbn/crypto/sha2/sha256_masked.s`
- **HKDF-SHA384** (`OtbnHkdf384`):
  - `sw/otbn/crypto/sha2/run_hkdf_sha384.s`
  - `sw/otbn/crypto/sha2/hkdf_sha384_masked.s`
  - `sw/otbn/crypto/sha2/sha384_masked.s`

## Top-Level Theorems

### HKDF-SHA256: `OtbnHkdf.HkdfProof.main_hkdf_sha256_correct`

Proves that executing the 650-instruction `hkdfProg` from `pc_main = 0`
terminates cleanly at `ecall` (`halted = true`, `faulted = false`) and produces
unmasked DMEM output shares matching FIPS 180-4 SHA-256, RFC 2104 HMAC-SHA256,
and RFC 5869 HKDF-Extract & HKDF-Expand:

- **Inputs**: all 64-byte `salt`, all boolean-shared `ikm` (`0 <= ikmLen <= 96`),
  all `info` (`0 <= infoLen <= 86`), and all `1 <= numBlocks <= 8` (32-256B OKM).
- **Randomness**: all arbitrary `URND` and `MAI` randomness streams (`o : Oracles`).
- **FI checks**: both fault-injection checks inside `sha256_masked` (`w9 == w10`
  redundancy checksum and exact `INSN_CNT == c0 + 34 + numBlocks * 18417`) are
  proved never to fault on valid executions.

### HKDF-SHA384: `OtbnHkdf384.HkdfProof.main_hkdf_sha384_correct`

Proves that executing the 852-instruction `hkdf384Prog` from `pc_main = 0`
terminates cleanly at `ecall` (`halted = true`, `faulted = false`) and produces
unmasked DMEM output shares matching FIPS 180-4 SHA-384, RFC 2104 HMAC-SHA384,
and RFC 5869 HKDF-Extract & HKDF-Expand:

- **Inputs**: all 128-byte `salt`, all boolean-shared `ikm` (`0 <= ikmLen <= 128`,
  covering the application's documented `<= 111`), all `info`
  (`0 <= infoLen <= 86`), and all `1 <= numBlocks <= 6` (48-288B contiguous OKM).
- **Randomness**: all arbitrary `URND` and `MAI` randomness streams (`o : Oracles`).
- **FI checks**: both fault-injection checks inside `sha384_masked` (`w8 == w9`
  redundancy checksum and exact `INSN_CNT == c0 + 24 + numBlocks * 49271`) are
  proved never to fault on valid executions.

Both theorems have **zero `sorry` and zero custom axioms**, depending only on
Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and Lean's
built-in `bv_decide` LRAT SAT-certificate checker.

## Building & Checking Locally

### Via Bazel (Hermetic, Recommended)

No local Lean installation is required — Bazel fetches the pinned Lean 4
toolchain (`//third_party/lean`) automatically:

```bash
./bazelisk.sh test //sw/otbn/crypto/tests/lean/...
```

This runs all four targets:
- `hkdf_sha256_program_check_test` (`gen_program.py --check --app hkdf_sha256`)
- `hkdf_sha256_proof_test` (hermetic `lake build OtbnHkdf` + `#print axioms` audit)
- `hkdf_sha384_program_check_test` (`gen_program.py --check --app hkdf_sha384`)
- `hkdf_sha384_proof_test` (hermetic `lake build OtbnHkdf384` + `#print axioms` audit)

These targets are also executed automatically in CI under `//sw/otbn/crypto/...`.

### Standalone (via `elan` / `lake`)

Alternatively, install [`elan`](https://github.com/leanprover/elan) (which
automatically picks up the toolchain pinned in `lean-toolchain`), then run from
this directory:

```bash
# 1. Verify Program.lean files match the OTBN assembly sources
python3 scripts/gen_program.py --check --app hkdf_sha256
python3 scripts/gen_program.py --check --app hkdf_sha384

# 2. Build and kernel-verify both proof libraries
lake build

# 3. Inspect theorem signatures and axioms
lake env lean --stdin <<'EOF'
import OtbnHkdf
import OtbnHkdf384
#check @OtbnHkdf.HkdfProof.main_hkdf_sha256_correct
#print axioms OtbnHkdf.HkdfProof.main_hkdf_sha256_correct
#check @OtbnHkdf384.HkdfProof.main_hkdf_sha384_correct
#print axioms OtbnHkdf384.HkdfProof.main_hkdf_sha384_correct
EOF
```

If any of the HKDF/SHA-256 or HKDF/SHA-384 `.s` files are modified, regenerate
the corresponding `Program.lean` with `python3 scripts/gen_program.py --app <app>`
and re-run `lake build`.

## Module Structure

| File | Description |
| :--- | :--- |
| `scripts/gen_program.py` | Extracts `OtbnHkdf/Program.lean` and `OtbnHkdf384/Program.lean` from the OTBN `.s` files |
| `OtbnHkdf/OtbnISA.lean` | Shared 38-op OTBN operational semantics + cycle-accurate MAI (`SECADD`) |
| `OtbnHkdf/SymExec.lean`, `SymExecExtra.lean` | Shared single-step symbolic execution rules (`StepRules`) and `DataIntact` |
| `OtbnHkdf/Spec.lean`, `Program.lean`, `Lemmas.lean` | FIPS 180-4 SHA-256 / RFC 2104 / RFC 5869 specs, 650-insn `hkdfProg`, SHA-256 lemmas |
| `OtbnHkdf/Sha256{Subroutines,RoundProof,BlockProof}.lean` | Masked SHA-256 subroutines, round proof, and full `sha256_masked_spec` (with both FI checks) |
| `OtbnHkdf/{HkdfSubroutines,HmacProof,HkdfProof}.lean` | HKDF-SHA256 DMEM bridge, HMAC inner/outer, Extract/Expand, and `main_hkdf_sha256_correct` |
| `OtbnHkdf384/Spec.lean`, `Program.lean`, `Lemmas.lean` | FIPS 180-4 SHA-384 / RFC 2104 / RFC 5869 specs, 852-insn `hkdf384Prog`, 64-bit lane lemmas |
| `OtbnHkdf384/Sha384{Subroutines,RoundProof,BlockProof}.lean` | Masked SHA-384 subroutines, round proof, and full `sha384_masked_spec` (with both FI checks) |
| `OtbnHkdf384/{HkdfSubroutines,HmacProof,HkdfProof}.lean` | HKDF-SHA384 DMEM bridge, HMAC inner/outer, Extract/Expand, and `main_hkdf_sha384_correct` |

## Scope & Trusted Computing Base (TCB)

- **Functional correctness only**: proves share-recombination correctness for
  all inputs and randomness streams (not physical side-channel non-interference
  or probing security).
- **TCB**: Lean 4 kernel + `bv_decide` LRAT checker, the OTBN+MAI operational
  model (`OtbnISA.lean`), the assembly extractor (`scripts/gen_program.py`),
  and the reference cryptographic specs (`OtbnHkdf/Spec.lean`, `OtbnHkdf384/Spec.lean`).
