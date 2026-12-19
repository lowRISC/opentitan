# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

REPO := $(abspath ../../../../..)
BUILD := $(REPO)/build/i3c-cocotb
# A Python with cocotb (the `cocotb` extra in pyproject.toml), e.g. in `nix run .#eda-i3c-cocotb`.
PYTHON ?= python3
# Each command gets a new bytecode cache, removed on exit. Python reuses bytecode while the
# source size and mtime match, so an edit that keeps both would run stale code here or in
# the simulator's embedded interpreter, which inherits the setting.
PY = mkdir -p $(BUILD) && cache=$$(mktemp -d $(BUILD)/pycache.XXXXXX) && \
	trap 'rm -rf "$$cache"' EXIT INT TERM && PYTHONPYCACHEPREFIX="$$cache" $(PYTHON)

.PHONY: check test extended regression waves
check:
	$(PY) -m unittest discover -s unit -t . -v

test:
	$(PY) run.py $(ARGS)

extended:
	$(PY) run.py --suite extended $(ARGS)

regression:
	$(PY) run.py --suite all $(ARGS)

waves:
	$(PY) run.py --waves $(ARGS)
