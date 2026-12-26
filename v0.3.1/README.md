# v0.3.1 reproducibility

This release contains the editable
LaTeX and proof checks for Paper I, *Ordinal
Generators and Their Collapse*, and Paper II,
*Dilators, Ptykes and the Proof-Theoretic Ordinal of
Π¹₂-CA₀*. The manuscript bibliographies identify
the published literature. The ordinary-iteration
companion and Paper III are outside this selection.

The appendix to Paper II also presents the
finite-type syntax, higher preservation under
strong dependent choice, fixed-output
conservation, padding and the classical
accessibility argument from v0.2. The higher
results in the appendix are paper proofs.
The bundled proof sources are carried forward
from v0.3.

## Included in the release

- `latex/` contains the two papers and their
  shared bibliography. Run `make` to build the
  PDFs in `papers/`. Use GNU Make, TeX Live 2023,
  pdfTeX 1.40.25, BibTeX 0.99d and `plainurl.bst`.
- `src/` contains the 171 Lean modules supporting
  Paper II and their check driver. Run
  `make check-lean` with Python 3 and Lean 4.36.0.
  The included `lean-toolchain` pins the version.
  Once Lean is installed, this check needs only
  Lean's bundled libraries. It checks the source
  and return comparisons, and the strict-list
  encoding, iteration syntax and closed successor
  order used in the two cofinal sequences.
- `Unit/` contains the 300 Unit sources at
  `71ff848a6ba707f37baf9597218bb2c8add9213e`.
  The top-level `make check-unit SEG=/path/to/seg`
  checks the seven selected entry points with a
  ten-second budget per declaration. Run this
  target from the `v0.3.1/` directory containing this
  README. The full Unit suite expects sources
  outside this selection.
  `UnitUpstreamSources.tsv` identifies the bundled
  files copied from the public Unit checkout.
  `UnitUpstreamMIT.txt` carries their MIT notice.
- Run `make verify-sources verify-unit-selection`
  to check the source digests and regenerate the
  Unit import closure. `make check-lean` also
  verifies the Lean import closure against the
  included file list.

The local checks cover the selected formal results
and finite calculations named in the papers.
Paper I's finite-stage ordinal calibration and
Paper II's general coded-model, pointwise
agreement, and final cofinality arguments are
given as paper proofs. The papers remain under
human review.

The papers and their LaTeX sources are available
under [CC BY 4.0](LICENSE-CC-BY-4.0). The code,
build files and supporting documentation are
available under the [MIT License](LICENSE-MIT).
The additional upstream Unit notice is listed
above.

## Obtain the Unit checker separately

Use [Thierry Coquand's Unit repository](https://github.com/coquand/unit/tree/400bb64469fd4f6d3336e751963d2f29d6ead4b8).
The checker source and binary are separate from
the bundled Unit proof files.

```sh
git clone https://github.com/coquand/unit.git unit-checker
cd unit-checker
git checkout --detach 400bb64469fd4f6d3336e751963d2f29d6ead4b8
ghc --version  # 9.6.7
ghc --make -O2 -isrc -rtsopts app/Main.hs -o seg
```

Then run `make check-unit SEG=/absolute/path/to/unit-checker/seg`
from this directory.

## External mathematical results

The upstream repositories below are separate
checkouts. The local make targets do not fetch or
compile them. Use the pinned commits, since module
names and intermediate results can change.

| Result used in Paper II | Exact public source |
| --- | --- |
| Three-row upper bound, `BMSBounds.pi12_le_three_rows` | [FiniteRowUpper.lean at c26411c](https://github.com/hzyhhzy/proof-theoretic-ordinal-results/blob/c26411c1c5b13ba91a9a5973e30746e720b6bc06/bms-bounds/FiniteRowUpper.lean#L37) |
| Strict diagonal cofinality, `BMSBounds.pto_eq_iSup_diagonal` | [Cofinality.lean at dc3aa06](https://github.com/hzyhhzy/proof-theoretic-ordinal-results/blob/dc3aa06557e77eb90bf8f961693a00182fc169a3/bms-bounds/Cofinality.lean#L45) |
| Previously established three-row equality, `BMSBounds.pi12_eq_three_rows` | [Forest.lean at dc3aa06](https://github.com/hzyhhzy/proof-theoretic-ordinal-results/blob/dc3aa06557e77eb90bf8f961693a00182fc169a3/bms-bounds/Forest.lean#L40) |
| Arithmetic cut comparison, including `guard_iff` and `raw_read` | [MatrixCut.lean](https://github.com/hzyhhzy/proof-theoretic-ordinal-results/blob/dc3aa06557e77eb90bf8f961693a00182fc169a3/bms-bounds/MatrixCut.lean#L112) and [SeedSegment.lean](https://github.com/hzyhhzy/proof-theoretic-ordinal-results/blob/dc3aa06557e77eb90bf8f961693a00182fc169a3/bms-bounds/SeedSegment.lean#L64), with `SeedPadding.lean` and `Forest/Image.lean` at the same pin |
| Goucher's equality used by both finite-row revisions | [Z2BM4/Equality.lean at fd800ec](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Equality.lean#L46), `Z2BM4.z2_eq_bm4` |

To check the finite-row results, prepare separate
worktrees. In each use the checked-in
`lean-toolchain` and `lake-manifest.json`.
Both use Lean 4.33.0-rc1 and pin Goucher at
`fd800eccc0d345f9d23dddbe86781d92c0de86b0`
and Mathlib at
`eba3d887fc52c98627f4b81507c0efc3096e91b9`.

```sh
git clone https://github.com/hzyhhzy/proof-theoretic-ordinal-results.git
git -C proof-theoretic-ordinal-results worktree add --detach ../bm4-upper \
  c26411c1c5b13ba91a9a5973e30746e720b6bc06
git -C proof-theoretic-ordinal-results worktree add --detach ../bm4-forests \
  dc3aa06557e77eb90bf8f961693a00182fc169a3
```

In each worktree's `bms-bounds/` directory, follow
the dependency preparation in its pinned README.

```sh
lake exe cache get Mathlib.Computability.RE Mathlib.Computability.Primrec.List \
  Mathlib.Logic.Godel.GodelBetaFunction Mathlib.SetTheory.Ordinal.Family
python3 Upper/prepare.py .lake/packages/z2_eq_bm4
```

In `bm4-upper/bms-bounds/`, run

```sh
lake --wfail build +FiniteRowUpper
lake env leanchecker --fresh FiniteRowUpper
```

In `bm4-forests/bms-bounds/`, run

```sh
lake --wfail build
lake env leanchecker --fresh Forest
lake env leanchecker --fresh Cofinality
lake env leanchecker --fresh MatrixCut
lake env leanchecker --fresh SeedSegment
```

The Goucher result is compiled as an upstream Lean
dependency in these builds. To build it separately,
check out the same Goucher commit and follow its
pinned README. Paper II's introductory citation to
Goucher uses [revision 9bd7bb0](https://github.com/apgoucher/z2_eq_bm4/tree/9bd7bb00bf9f6f191be45704c38b9f019278765c).
The finite-row builds use the manifest pin above.

The proofs also use the following public sources.
The papers give the individual citations.

- [Hunter, *Well-Orderedness of the Bashicu Matrix System*, arXiv v3](https://arxiv.org/abs/2307.04606v3).
  Definition 1.1, Lemmas 2.3 and 2.5, and
  Corollary 2.4.
- Simpson, *Subsystems of Second Order Arithmetic*,
  second edition, 2009. Theorems VII.6.9(3) and
  VII.7.4 and Lemma VII.7.3 for the forward proof.
  Theorem VII.6.20(3) for the discussion of
  conservativity for higher fixed outputs.
- [Coquand, *Dilators, ptykes and a type-three collapse*, v0.1](https://github.com/csetzer/Ptykes_and_BM4_Public/blob/3cddd3a32a3805b74c45bed7d6bbd9d120a72141/papers/ptykes-survey.pdf).
  For the constructive comparisons see
  Theorems 2.6–2.7 and 3.3–3.4, Lemma 9.4, and
  Sections 6–7 and 11.
- [Freund, *Bachmann–Howard Derivatives*](https://doi.org/10.1007/s00153-022-00851-5),
  Definitions 2.3, 2.5 and 2.8,
  Theorem 2.9 and Proposition 2.11.
- [Setzer, *Ordinal Systems, Part I*](https://doi.org/10.1017/CBO9781107325944.013),
  Section 2.4, Lemma 2.9 and Theorems 2.3
  and 2.11(a) for the Bachmann–Howard bound.
- [Buchholz, *A new system of proof-theoretic ordinal functions*](https://doi.org/10.1016/0168-0072(86)90052-7),
  Lemma 2.3(b) and the proof of Theorem 3.7, and
  [*An independence result for (Π¹₁-CA)+BI*](https://doi.org/10.1016/0168-0072(87)90078-9),
  Section 4 and the Appendix, for the finite-stage
  calibration in Paper I.

We thank OpenAI for providing access to Codex
through its ChatGPT for Academic Researchers
program. We used Codex to assemble and verify
the reproducibility material.
