#!/usr/bin/env bash
# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

set -euo pipefail

LAKE_BIN="$(realpath "$1")"
LAKEFILE="$2"
TARGET_LIB="$3"
THEOREM_NAME="$4"

LEAN_SYSROOT="$(dirname "$(dirname "${LAKE_BIN}")")"
export LEAN_SYSROOT
export PATH="${LEAN_SYSROOT}/bin:${PATH}"

SRC_DIR="$(dirname "${LAKEFILE}")"
WORK_DIR="${TEST_TMPDIR}/lean_${TARGET_LIB}"
rm -rf "${WORK_DIR}"
mkdir -p "${WORK_DIR}/OtbnHkdf"

cp "${SRC_DIR}/lakefile.toml" "${WORK_DIR}/"
cp "${SRC_DIR}/lake-manifest.json" "${WORK_DIR}/"
cp "${SRC_DIR}/lean-toolchain" "${WORK_DIR}/"
cp "${SRC_DIR}/OtbnHkdf.lean" "${WORK_DIR}/"
cp "${SRC_DIR}"/OtbnHkdf/*.lean "${WORK_DIR}/OtbnHkdf/"

if [ -d "${SRC_DIR}/OtbnHkdf384" ]; then
  mkdir -p "${WORK_DIR}/OtbnHkdf384"
  cp "${SRC_DIR}/OtbnHkdf384.lean" "${WORK_DIR}/"
  cp "${SRC_DIR}"/OtbnHkdf384/*.lean "${WORK_DIR}/OtbnHkdf384/"
fi

cd "${WORK_DIR}"

# Build and kernel-verify the proof library hermetically (no elan / no network).
lake build "${TARGET_LIB}"

# Audit theorem signature and axioms (no sorryAx, no custom axioms).
AXIOM_OUT="$(lake env lean --stdin <<EOF
import ${TARGET_LIB}
#check @${THEOREM_NAME}
#print axioms ${THEOREM_NAME}
EOF
)"
echo "${AXIOM_OUT}"

if echo "${AXIOM_OUT}" | grep -q "sorryAx"; then
  echo "ERROR: ${THEOREM_NAME} depends on sorryAx!" >&2
  exit 1
fi
if ! echo "${AXIOM_OUT}" | grep -q "'${THEOREM_NAME}' depends on axioms:"; then
  echo "ERROR: failed to inspect axioms of ${THEOREM_NAME}!" >&2
  exit 1
fi
