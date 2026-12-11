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

.PHONY: setup check test waves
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
	$(VENV)/bin/python -m unittest discover -s unit -v

test:
	$(VENV)/bin/python run.py $(ARGS)

waves:
	$(VENV)/bin/python run.py --waves $(ARGS)
