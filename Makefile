PYTHON ?= python3
LATEX ?= pdflatex
MATHLIB ?= .lake/packages/mathlib
export PATH := $(PATH):$(HOME)/.elan/bin
FLAGS = -halt-on-error -file-line-error -interaction=nonstopmode -output-directory=.build/article

.PHONY: all check pdf mathlib lean verify-complete report replay four-check four-interfaces four-mathlib

all: check pdf

check: four-check
	$(PYTHON) scripts/blueprint.py
	$(PYTHON) scripts/check_estimates.py

four-check:
	$(PYTHON) scripts/blueprint.py --four
	$(PYTHON) scripts/check_four_estimates.py

mathlib: four-mathlib
	$(PYTHON) scripts/blueprint.py --mathlib "$(MATHLIB)"

four-mathlib:
	$(PYTHON) scripts/blueprint.py --four --mathlib "$(MATHLIB)"

# Keep all LaTeX intermediates outside the published directory.
pdf: Results/results.tex
	@mkdir -p .build/article
	@set -e; for i in 1 2 3; do \
	  $(LATEX) $(FLAGS) "$<" > .build/article/compile.log || \
	    { tail -35 .build/article/compile.log; exit 1; }; \
	done
	@if grep -E 'undefined references|multiply defined|Overfull|Rerun to get|Missing character' .build/article/results.log; then exit 1; fi
	@grep 'Output written' .build/article/compile.log
	@mv .build/article/results.pdf Results/results.pdf

four-interfaces: four-check
	lake build Showcase_WithProofs
	$(PYTHON) scripts/four_interfaces.py

lean:
	$(PYTHON) scripts/check_lean.py

verify-complete: check
	$(PYTHON) scripts/check_lean.py --complete

report: check
	$(PYTHON) scripts/check_lean.py --complete --report

replay: verify-complete
	LEAN_NUM_THREADS=$${LEAN_NUM_THREADS:-4} lake env leanchecker -v Lean_Code Showcase Showcase_WithProofs
