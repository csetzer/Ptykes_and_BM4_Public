PAPERS = PtyxHexagon PtyxCollapseBM4 PtyxCollapseBM4Research ptykes-survey

.PHONY: all papers check check-lean check-python check-unit
all: papers

papers:
	mkdir -p .build papers
	cp latex/*.tex .build/
	set -e; cd .build; for job in $(PAPERS); do \
	  for pass in 1 2 3; do \
	    pdflatex -interaction=nonstopmode -halt-on-error "$$job.tex" > "$$job.stdout" || { tail -30 "$$job.stdout"; exit 1; }; \
	  done; \
	  if grep -E 'undefined|Rerun to get|multiply defined' "$$job.log"; then exit 1; fi; \
	  cp "$$job.pdf" ../papers/; \
	done

check: check-lean check-python check-unit

check-lean:
	$(MAKE) -C Lean check

check-python:
	python3 -B checks/CheckBM4Cuts.py
	python3 -B checks/BM4SupportChecks.py

check-unit:
	$(MAKE) -C Unit check
