PAPERS := OrdinalGenerators PtykesThreeRows
PDFLATEX ?= pdflatex
BIBTEX ?= bibtex

.PHONY: all
all: $(addprefix papers/,$(addsuffix .pdf,$(PAPERS)))

papers/%.pdf: latex/%.tex latex/refsOrdinal_Systems.bib Makefile
	@set -eu; \
	mkdir -p "$(@D)"; \
	build_dir=$$(mktemp -d); \
	trap 'rm -rf "$$build_dir"' EXIT; \
	cp "$<" latex/refsOrdinal_Systems.bib "$$build_dir/"; \
	(cd "$$build_dir"; \
	  $(PDFLATEX) -halt-on-error -interaction=nonstopmode "$*.tex" > first.log || { tail -n 40 first.log; exit 1; }; \
	  $(BIBTEX) "$*" > bibtex.log || { cat bibtex.log; exit 1; }; \
	  for pass in 1 2 3; do \
	    $(PDFLATEX) -halt-on-error -interaction=nonstopmode "$*.tex" > pass.log || { tail -n 40 pass.log; exit 1; }; \
	  done; \
	  if grep -E 'Warning--|undefined|Rerun to get|multiply defined' \
	      bibtex.log "$*.log"; then exit 1; fi); \
	cp "$$build_dir/$*.pdf" "$@"

SOURCE_DATE_EPOCH := $(shell cat SOURCE_DATE_EPOCH)
export SOURCE_DATE_EPOCH
export FORCE_SOURCE_DATE := 1

SEG ?= seg
UNIT_TARGETS := XiTailCheck XiTailUpperCheck XiTailSequentialUpperCheck \
                XiTailParserCheck XiTailBridgeCheck XiTailLPOCheck \
                BM4AllCheck

.PHONY: check-lean check-unit verify-sources
check-lean:
	python3 src/CheckLeanSources.py

check-unit:
	$(MAKE) -C Unit SEG="$(SEG)" SEG_FLAGS="--timeout 10" $(UNIT_TARGETS)

verify-sources:
	sha256sum -c Manifest.sha256

.PHONY: verify-unit-selection
verify-unit-selection:
	@set -eu; list=$$(mktemp); \
	trap 'rm -f "$$list"' EXIT; \
	python3 UnitClosure.py Unit "$$list"; \
	cmp UnitProposedFileList.txt "$$list"
