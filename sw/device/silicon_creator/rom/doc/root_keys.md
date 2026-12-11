## Root Keys in OTP (Earl Grey)

GitHub Tracking Issue:
[#21204](https://github.com/lowRISC/opentitan/issues/21204)

Earl Grey's secure boot root keys are provisioned in OTP memory at manufacturing
time, similar to the Darjeeling architecture. This allows the Silicon Creator to
assign keys based on SKU configuration, enabling key rotation and provisioning
of keys for Silicon Owners that act as effective Silicon Creators.

## Supported Keys

Earl Grey Gen 2 replaces ECDSA P-256 and standalone SPHINCS+ with eight unified
root key slots. Each slot is provisioned at manufacturing time as either:

*   **ML-DSA-only:** pins one ML-DSA-87 public key (FIPS 204 pure mode with
    External μ). Images signed for the slot carry `ML8K` and `ML8S`.
*   **Hybrid:** pins one ML-DSA-87 public key together with one
    SLH-DSA-SHA2-128s public key (FIPS 205 SHA-384 prehash). Images signed for
    the slot carry `ML8K`, `ML8S`, `EXT0`, and `EXT1`.

No slot holds an SLH-DSA key alone.

### Unified Slot Entry & Key Commitment

Because an ML-DSA-87 public key is 2,592 bytes, each OTP slot stores a 4-byte
`key_type` followed by a 48-byte big-endian SHA-384 `"OT-ROOT-v1"` key
commitment (`52 B` per slot):

```
H_root = SHA-384("OT-ROOT-v1\0\0" || LE32(alg_id) || pk_mldsa [2592 B] || pk_slhdsa)
```

where `alg_id` is `kSigverifyMldsa87AlgOnly` (`0x90c76d6c`, `pk_slhdsa` empty)
or `kSigverifyMldsa87AlgHybrid` (`0x030accaf`, `pk_slhdsa` 32 B). The full raw
public keys travel in the image manifest extensions. Word 0 of the commitment
acts as a `key_id` lookup hint; ROM always compares all 48 bytes with
`hardened_memeq()`.

Each slot's `key_type` is one of six sparse `(life cycle, slot mode)` values
(Hamming distance >= 15):

*   `kSigverifyKeyTypeTestMldsaOnly` (`0x3368b341`) /
    `kSigverifyKeyTypeTestHybrid` (`0xe08f1e6a`): valid in `TEST_UNLOCKED*` and
    `RMA`.
*   `kSigverifyKeyTypeDevMldsaOnly` (`0x47b4df30`) /
    `kSigverifyKeyTypeDevHybrid` (`0xbf9fc275`): valid in `TEST_UNLOCKED*`,
    `DEV`, and `RMA`.
*   `kSigverifyKeyTypeProdMldsaOnly` (`0x4f4e554e`) /
    `kSigverifyKeyTypeProdHybrid` (`0x1854fe8c`): valid in all operational life
    cycle states (`TEST_UNLOCKED*`, `DEV`, `PROD`, `PROD_END`, `RMA`).

### ML-DSA-Only Allow Gate

`CREATOR_SW_CFG_SIGVERIFY_SPX_EN` (keeping its legacy OTP item name for
compatibility) gates ML-DSA-only slots:

*   `0x8d6c8c17`: allows ML-DSA-only slots.
*   Any other value (including blank / `0x0`): allows Hybrid slots only, except
    that `kSigverifyKeyTypeTestMldsaOnly` remains accepted in `TEST_UNLOCKED*`
    states so test bring-up works before `CREATOR_SW_CFG` is provisioned.
    `DevMldsaOnly` and `ProdMldsaOnly` still require `0x8d6c8c17`, even in
    `TEST_UNLOCKED*`.

## OTP

### Code Sign Partitions

The `ROT_CREATOR_AUTH_CODESIGN` OTP partition stores eight unified root key
slots (`8 × 52 B = 416 B`) followed by a 48-byte big-endian SHA2-384 partition
integrity hash (`ROT_CREATOR_AUTH_CODESIGN_BLOCK_SHA2_384_HASH`), for 464 bytes
of software-visible storage total (472 bytes including the 8-byte partition
digest, matching Gen 1 partition geometry with zero RTL changes).

The default fake-key slot map is:

*   `KEY0`: Test ML-DSA-only (`test_key_0`)
*   `KEY1`: Test Hybrid (`test_key_1` + SLH-DSA `test_key_0`, for RMA on
    Hybrid-only products)
*   `KEY2`: Dev ML-DSA-only (`dev_key_0`)
*   `KEY3`: Dev Hybrid (`dev_key_1` + SLH-DSA `dev_key_0`)
*   `KEY4`: Prod ML-DSA-only (`prod_key_0`)
*   `KEY5`: Prod ML-DSA-only (`prod_key_1`)
*   `KEY6`: Prod Hybrid (`prod_key_2` + SLH-DSA `prod_key_0`)
*   `KEY7`: Prod Hybrid (`prod_key_3` + SLH-DSA `prod_key_1`)

The `ROT_CREATOR_AUTH_STATE` OTP partition holds one 4-byte state word per slot
(`ROT_CREATOR_AUTH_STATE_KEY0..7`, 32 bytes + 8-byte digest = 40 bytes total).
Each slot transitions one-directionally `BLANK` → `PROVISIONED` → `REVOKED`
without triggering OTP ECC errors. Unprovisioned (`BLANK`) slots fail closed,
and ROM checks revocation via a separate hardened check.

### Integrity Protection

`ROT_CREATOR_AUTH_CODESIGN_BLOCK_SHA2_384_HASH` stores the big-endian SHA2-384
digest of all 416 bytes preceding it (`KEY_TYPE0`/`KEY0` through
`KEY_TYPE7`/`KEY7`). ROM verifies this digest after loading the partition into
SRAM and before using any key slot. `util/design/gen-otp-rot-auth-json.py`
computes the digest, rejects duplicate non-zero key commitments across slots,
and checks that `CREATOR_SW_CFG_SIGVERIFY_SPX_EN == 0x8d6c8c17` when a
`ProdMldsaOnly` slot is provisioned alongside `CREATOR_SW_CFG` (or with
`--check-prod-gate`).

> **There must be at least one valid key provisioned in the device before
> enabling ROM execution.**
