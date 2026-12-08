#!/bin/bash
# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

echo "Running OpenTitan-only regression tests."
./regress.sh
echo "Running OpenTitan <-> Caliptra regression tests."
./caliptra/regress_cal.sh
