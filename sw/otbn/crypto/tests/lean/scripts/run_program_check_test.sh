#!/usr/bin/env bash
# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

set -euo pipefail

GEN_PROGRAM="$1"
APP="$2"
PROGRAM_LEAN="$3"
RUN_HKDF_ASM="$4"

SHA2_DIR="$(dirname "${RUN_HKDF_ASM}")"
exec python3 "${GEN_PROGRAM}" --check --app "${APP}" --sha2-dir "${SHA2_DIR}" --program-lean "${PROGRAM_LEAN}"
