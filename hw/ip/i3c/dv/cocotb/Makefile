# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# A Python with cocotb (the `cocotb` extra in pyproject.toml), e.g. in `nix run .#eda-i3c-cocotb`.
PYTHON ?= python3

.PHONY: check test extended regression waves clean
check:
	$(PYTHON) -m unittest discover -s unit -t . -v

test:
	$(PYTHON) run.py $(ARGS)

extended:
	$(PYTHON) run.py --suite extended $(ARGS)

regression:
	$(PYTHON) run.py --suite all $(ARGS)

waves:
	$(PYTHON) run.py --waves $(ARGS)

# Removes build products and the bench's bytecode, e.g. if Python ran stale bytecode
# after an edit that kept a file's size and modification time.
clean:
	rm -rf ../../../../../build/i3c-cocotb
	find . -name __pycache__ -type d -prune -exec rm -rf {} +
