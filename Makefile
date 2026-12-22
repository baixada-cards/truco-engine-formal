export PATH := $(CURDIR)/.tools/lean/bin:$(CURDIR)/.tools/venv/bin:$(PATH)
LAKE := $(if $(wildcard .tools/lean/bin/lake),.tools/lean/bin/lake,lake)
PY := $(if $(wildcard .tools/venv/bin/python3),.tools/venv/bin/python3,python3)
export PYTHONDONTWRITEBYTECODE := 1

.PHONY: proofs engine check
proofs:
	$(PY) proof_inputs.py
	$(LAKE) build
	$(LAKE) env lean -s 131072 -DwarningAsError=true "$(CURDIR)/Audit.lean"

engine: proofs
	$(LAKE) env lean -s 131072 -DwarningAsError=true "$(CURDIR)/Coverage.lean"
	$(LAKE) env lean -s 131072 -DwarningAsError=true "$(CURDIR)/ReviewAudit.lean"
	$(LAKE) env lean -s 131072 -DwarningAsError=true "$(CURDIR)/ReviewNormalize.lean"
	$(PY) conformance.py

check: engine
	$(PY) conformance.py --check-legacy
	$(LAKE) env lean -DwarningAsError=true Driver.lean
