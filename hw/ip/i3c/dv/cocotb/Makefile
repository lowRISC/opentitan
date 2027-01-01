# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

REPO := $(abspath ../../../../..)
BUILD := $(REPO)/build/i3c-cocotb
VENV := $(BUILD)/.venv
PYTHON ?= python3.12
UV ?= uv
MODEL_REV := fcb59cf73580ee170b19e0bc34dff16883567a89
MODEL_SHA256 := deecf376a052f813c5596189d3ae404c1da8f1e15b30cdd41191e0e4d960a19a
ARCHIVE := $(BUILD)/$(MODEL_REV).tar.gz
MODEL := $(BUILD)/cocotbext-i3c/$(MODEL_REV)
export PYTHONPATH := $(CURDIR)/tests:$(MODEL)/src:$(REPO)/util
# Each command gets a new bytecode cache, removed on exit. Python reuses bytecode while the
# source size and mtime match, so an edit that keeps both would run stale code here or in
# the simulator's embedded interpreter, which inherits the setting.
PY = cache=$$(mktemp -d $(BUILD)/pycache.XXXXXX) && trap 'rm -rf "$$cache"' EXIT INT TERM && \
	PYTHONPYCACHEPREFIX="$$cache" $(VENV)/bin/python

.PHONY: setup check test extended controller target regression fault faults waves
setup: $(ARCHIVE)
	echo "$(MODEL_SHA256)  $<" | sha256sum --check
	mkdir -p $(MODEL)
	tar -xzf $< --strip-components=1 -C $(MODEL)
	$(UV) venv --allow-existing --python $(PYTHON) $(VENV)
	$(UV) pip sync --python $(VENV)/bin/python requirements.txt

$(ARCHIVE):
	mkdir -p $(BUILD)
	touch $(BUILD)/FUSESOC_IGNORE
	curl -fLsS --retry 2 https://codeload.github.com/antmicro/cocotbext-i3c/tar.gz/$(MODEL_REV) -o $@.tmp
	mv $@.tmp $@

check:
	$(PY) -m unittest discover -s unit -v

test:
	$(PY) run.py $(ARGS)

extended:
	$(PY) run.py --suite extended $(ARGS)

controller:
	$(PY) run.py --suite controller $(ARGS)

target:
	$(PY) run.py --suite target $(ARGS)

regression:
	$(PY) run.py --suite regression $(ARGS)

fault:
	$(PY) run.py --fault $(FAULT) $(ARGS)

faults:
	$(PY) run.py --faults $(ARGS)

waves:
	$(PY) run.py --waves $(ARGS)
