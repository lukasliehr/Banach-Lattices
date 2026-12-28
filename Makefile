PYTHON ?= python3
LATEX ?= pdflatex
# Keep the user's selected toolchain first, and find elan in non-login shells.
export PATH := $(PATH):$(HOME)/.elan/bin
FLAGS = -halt-on-error -file-line-error -interaction=nonstopmode -output-directory=.build
.PHONY: all check plan pdf web mathlib

all: check pdf

check:
	$(PYTHON) scripts/blueprint.py
	$(PYTHON) scripts/check_estimates.py

plan:
	$(PYTHON) scripts/blueprint.py --write

mathlib:
	$(PYTHON) scripts/blueprint.py --mathlib "$(MATHLIB)"

pdf:
	@mkdir -p .build Results
	@set -e; for src in Results/results.tex Showcase_WithProofs.tex; do \
	  stem=$$(basename "$$src" .tex); \
	  for i in 1 2 3; do \
	    $(LATEX) $(FLAGS) "$$src" > ".build/$$stem.stdout" || \
	      { tail -35 ".build/$$stem.stdout"; exit 1; }; \
	  done; \
	  if grep -E 'undefined references|multiply defined|Overfull|Rerun to get|Missing character' ".build/$$stem.log"; then exit 1; fi; \
	  grep 'Output written' ".build/$$stem.stdout"; \
	done
	cp .build/results.pdf Results/results.pdf
	cp .build/Showcase_WithProofs.pdf Results/blueprint.pdf
	$(PYTHON) scripts/routes.py

web: check
	$(PYTHON) scripts/web.py
	$(PYTHON) scripts/blueprint.py --web

.PHONY: lean verify-complete report replay
lean:
	$(PYTHON) scripts/check_lean.py

verify-complete: check
	$(PYTHON) scripts/check_lean.py --complete

report: check
	$(PYTHON) scripts/check_lean.py --complete --report

replay: verify-complete
	LEAN_NUM_THREADS=$${LEAN_NUM_THREADS:-4} lake env leanchecker -v Lean_Code Showcase Showcase_WithProofs
