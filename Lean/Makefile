.PHONY: check
check:
	lean -o BM4CutWitness.olean BM4CutWitness.lean
	LEAN_PATH=. lean -o BM4Scan.olean BM4Scan.lean
	LEAN_PATH=. lean -o BM4Names.olean BM4Names.lean
	LEAN_PATH=. lean -o BM4Rise.olean BM4Rise.lean
	LEAN_PATH=. lean -o BM4Transport.olean BM4Transport.lean
	LEAN_PATH=. lean -o BM4Section.olean BM4Section.lean
	LEAN_PATH=. lean -o BM4Last.olean BM4Last.lean
	LEAN_PATH=. lean -o BM4Placement.olean BM4Placement.lean
	LEAN_PATH=. lean -o BM4Branch.olean BM4Branch.lean
	LEAN_PATH=. lean -o BM4Lead.olean BM4Lead.lean
	LEAN_PATH=. lean -o BM4Tie.olean BM4Tie.lean
	LEAN_PATH=. lean -o BM4Support.olean BM4Support.lean
	LEAN_PATH=. lean -DwarningAsError=true -o BM4Wrapper.olean BM4Wrapper.lean
	LEAN_PATH=. lean -DwarningAsError=true -o BM4Supply.olean BM4Supply.lean
	LEAN_PATH=. lean -DwarningAsError=true -o BM4Joint.olean BM4Joint.lean
	LEAN_PATH=. lean -DwarningAsError=true -o BM4Bind.olean BM4Bind.lean
	LEAN_PATH=. lean -DwarningAsError=true -o BM4Open.olean BM4Open.lean
	LEAN_PATH=. lean -DwarningAsError=true -o BM4Record.olean BM4Record.lean
	LEAN_PATH=. lean -DwarningAsError=true -o BM4Balance.olean BM4Balance.lean
	LEAN_PATH=. lean -DwarningAsError=true -o BM4Expand.olean BM4Expand.lean
	LEAN_PATH=. lean -DwarningAsError=true -o BM4Floor.olean BM4Floor.lean
	LEAN_PATH=. lean -DwarningAsError=true -o BM4Exits.olean BM4Exits.lean
	LEAN_PATH=. lean -DwarningAsError=true -o "BM4Stored.olean" BM4Stored.lean
	LEAN_PATH=. lean -DwarningAsError=true -o "BM4Merge.olean" BM4Merge.lean
	LEAN_PATH=. lean -DwarningAsError=true -o "BM4Fresh.olean" BM4Fresh.lean
	LEAN_PATH=. lean -DwarningAsError=true -o "BM4Inner.olean" BM4Inner.lean
	LEAN_PATH=. lean -DwarningAsError=true BM4Pass.lean
	lean BM4Segment.lean
