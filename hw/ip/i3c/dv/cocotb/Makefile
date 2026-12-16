# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# A Python with cocotb (the `cocotb` extra in pyproject.toml), e.g. in `nix run .#eda-i3c-cocotb`.
PYTHON ?= python3

.PHONY: check test extended controller target regression fault faults waves clean
check:
	$(PYTHON) -m unittest discover -s unit -t . -v

test:
	$(PYTHON) run.py $(ARGS)

extended:
	$(PYTHON) run.py --suite extended $(ARGS)

controller:
	$(PYTHON) run.py --suite controller $(ARGS)

target:
	$(PYTHON) run.py --suite target $(ARGS)

regression:
	$(PYTHON) run.py --suite regression $(ARGS)

fault:
	$(PYTHON) run.py --fault $(FAULT) $(ARGS)

faults:
	$(PYTHON) run.py --faults $(ARGS)

waves:
	$(PYTHON) run.py --waves $(ARGS)

# Removes build products and the bench's bytecode, e.g. if Python ran stale bytecode
# after an edit that kept a file's size and modification time.
clean:
	$(PYTHON) run.py --clean
