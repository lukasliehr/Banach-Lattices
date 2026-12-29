PYTHON ?= python3
LATEX ?= pdflatex
MATHLIB ?= .lake/packages/mathlib
# Keep the user's selected toolchain first, and find elan in non-login shells.
export PATH := $(PATH):$(HOME)/.elan/bin
FLAGS = -halt-on-error -file-line-error -interaction=nonstopmode -output-directory=.build
.PHONY: all check plan pdf web mathlib four four-check four-plan four-pdf four-web four-mathlib four-interfaces

all: check pdf four-pdf

check: four-check
	$(PYTHON) scripts/blueprint.py
	$(PYTHON) scripts/check_estimates.py

plan: four-plan
	$(PYTHON) scripts/blueprint.py --write

mathlib: four-mathlib
	$(PYTHON) scripts/blueprint.py --mathlib "$(MATHLIB)"

pdf: PDF_SOURCES := Results/results.tex Showcase_WithProofs.tex
four-pdf: PDF_SOURCES := Results/four-statements.tex Results/four-blueprint.tex
pdf four-pdf:
	@mkdir -p .build Results
	@set -e; for src in $(PDF_SOURCES); do \
	  stem=$$(basename "$$src" .tex); \
	  for i in 1 2 3; do \
	    $(LATEX) $(FLAGS) "$$src" > ".build/$$stem.stdout" || \
	      { tail -35 ".build/$$stem.stdout"; exit 1; }; \
	  done; \
	  if grep -E 'undefined references|multiply defined|Overfull|Rerun to get|Missing character' ".build/$$stem.log"; then exit 1; fi; \
	  grep 'Output written' ".build/$$stem.stdout"; \
	done
	@if [ "$@" = "four-pdf" ]; then \
	  cp .build/four-statements.pdf .build/four-blueprint.pdf Results/; \
	else \
	  cp .build/results.pdf Results/results.pdf && cp .build/Showcase_WithProofs.pdf Results/blueprint.pdf; \
	fi
	$(PYTHON) scripts/routes.py $(if $(filter four-pdf,$@),--four)

web: check
	$(PYTHON) scripts/web.py
	$(PYTHON) scripts/blueprint.py --web

# Both mathematical graphs feed the combined Lean audit in verify-complete.
four: four-check four-pdf

four-check:
	$(PYTHON) scripts/blueprint.py --four
	$(PYTHON) scripts/four_packet.py --check
	$(PYTHON) scripts/check_four_estimates.py

four-plan:
	$(PYTHON) scripts/blueprint.py --four --write

four-mathlib:
	$(PYTHON) scripts/blueprint.py --four --mathlib "$(MATHLIB)"

four-interfaces: four-check
	lake build Showcase_WithProofs
	$(PYTHON) scripts/four_interfaces.py

four-web: four-check
	$(PYTHON) scripts/web.py --four
	$(PYTHON) scripts/blueprint.py --four --web

.PHONY: lean verify-complete report replay
lean:
	$(PYTHON) scripts/check_lean.py

verify-complete: check
	$(PYTHON) scripts/check_lean.py --complete

report: check
	$(PYTHON) scripts/check_lean.py --complete --report

replay: verify-complete
	LEAN_NUM_THREADS=$${LEAN_NUM_THREADS:-4} lake env leanchecker -v Lean_Code Showcase Showcase_WithProofs
