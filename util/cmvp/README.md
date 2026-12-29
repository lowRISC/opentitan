# OpenTitan Cryptolib CMVP Test Runner

CLI and interactive test runner for `otcrypto` against
`OpenTitan-Cryptolib_TestPlan.xlsx` (rows `2`–`47`).

## Usage

```sh
# List all testplan IDs
python3 util/cmvp/otcrypto_cmvp_test.py --list

# Run a single test on silicon (default: silicon_owner_gb_rom_ext + Cloud KMS)
# Uses $PROV_EXTS_DIR automatically (or pass --provisioning-exts <path>).
python3 util/cmvp/otcrypto_cmvp_test.py --board a2 --id 6

# Run a test group (e.g. all 28 KAT failure demos)
python3 util/cmvp/otcrypto_cmvp_test.py --board a2 --id 39

# Run on CW340 FPGA (no Cloud KMS signing flags)
python3 util/cmvp/otcrypto_cmvp_test.py --target fpga_cw340_sival_rom_ext --board cw340 --id 12

# Interactive session (all, next, <id>, list, reset, device-id, exit)
python3 util/cmvp/otcrypto_cmvp_test.py --board a2 --interactive

# Preview Bazel commands without running them
python3 util/cmvp/otcrypto_cmvp_test.py --dry-run --all
```

## Notes

- All tests execute with `--config=crypto_fips_all` (binary blob + SHA-384
  self-integrity + `FIPS_MODE`).
- Tampered binary / hash integrity tests (rows `9`–`11`) post-process the built
  `libotcrypto.a` archive in `sw/device/tests/crypto/cmvp/cmvp_test_blob.bzl`
  without modifying `sw/device/lib/crypto/` or `rules/opentitan/cc.bzl`.
- Induced KAT, PCT, and entropy health-test failures (rows `39`–`41`) use the
  single opt-in Bazel flag `--fips_fault_inject=<name>` (default `"none"`,
  compiled out completely in normal builds).
- For `silicon_owner_gb*` targets, `--interface` defaults to `teacup` and the
  runner reads `--provisioning-exts` (defaulting to `$PROV_EXTS_DIR`). If that
  directory is a legacy `WORKSPACE` layout (no `MODULE.bazel`), it creates a
  Bzlmod symlink shim under `/tmp` (adapting `shared/tokens/BUILD` from
  `ENV["HOME"]` to `HOME`) and passes `--override_module=ot_provisioning_exts=...`
  along with `--spawn_strategy=local --test_strategy=standalone`.
