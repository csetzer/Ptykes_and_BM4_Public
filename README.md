# Ordinal Generators, Dilators and Ptykes

**v0.3.1 · Research preprints under human review**

- [Paper I. Ordinal Generators and Their Collapse](v0.3.1/papers/OrdinalGenerators.pdf),
  by Codex, Anton Setzer and Thierry Coquand.
- [Paper II. Dilators, Ptykes and the Proof-Theoretic Ordinal of Π¹₂-CA₀](v0.3.1/papers/PtykesThreeRows.pdf),
  by Codex, Thierry Coquand and Anton Setzer.

Paper I proves the finite-stage calibration of
iterated Bachmann–Howard derivatives against
the theories of finite iterated inductive
definitions. Paper II gives three explicit
sequences with common supremum
$|\Pi^1_2\text{-}\mathsf{CA}_0|_{\mathrm{WO}}$.
They are the three-row BM4 cuts, their extended
elementary targets, and closed collapses of
explicitly defined elementary 2-ptykes.

Paper II now includes an appendix with the
finite-type ptykes and retained collapses
from v0.2, together with their higher
preservation, conservation and accessibility
arguments. The appendix states the choice
assumptions for the higher proofs. Paper I
is carried forward unchanged.

The [v0.3.1 reproducibility guide](v0.3.1/README.md)
gives the exact source pins for external results
and commands for the bundled Lean and Unit checks.
Run v0.3.1 build commands in `v0.3.1/`.

## Earlier releases

The [v0.3 release](https://github.com/csetzer/Ptykes_and_BM4_Public/tree/v0.3) remains available.

The [v0.2 release](https://github.com/csetzer/Ptykes_and_BM4_Public/tree/v0.2)
and the [v0.1 release](https://github.com/csetzer/Ptykes_and_BM4_Public/tree/v0.1)
remain available. The following information applies
to the v0.2 files at the repository root.

### Dilators, Ptykes and the Proof-Theoretic Ordinal of Π¹₂-CA₀

**A Type-Three Collapse and Three-Row BM4**

Codex, Thierry Coquand and Anton Setzer

**v0.2 · Research preprint under human review**
Formal verification is in progress.

[Read the joint paper](papers/PtyxHexagon.pdf) ·
[Extended proofs](papers/PtyxCollapseBM4Research.pdf) ·
[Summary](papers/PtyxCollapseBM4.pdf) ·
[Constructive survey](papers/ptykes-survey.pdf)

## Citing the papers

For the main result, cite the joint preprint.
Each BibTeX entry links to the corresponding PDF
at [v0.2](https://github.com/csetzer/Ptykes_and_BM4_Public/tree/v0.2)
of 14 December 2026 for the three joint papers.
The unchanged survey retains its v0.1 citation.
The [original release](https://github.com/csetzer/Ptykes_and_BM4_Public/tree/v0.1)
remains available.

| Paper | BibTeX |
| --- | --- |
| [Joint preprint](papers/PtyxHexagon.pdf) | [`Codex:2026:ptyxHexagonV02`](papers/PtyxHexagon.bib) |
| [Extended research edition](papers/PtyxCollapseBM4Research.pdf) | [`Codex:2026:ptyxResearchV02`](papers/PtyxCollapseBM4Research.bib) |
| [Summary edition](papers/PtyxCollapseBM4.pdf) | [`Codex:2026:ptyxSummaryV02`](papers/PtyxCollapseBM4.bib) |
| [Constructive survey](papers/ptykes-survey.pdf) | [`Coquand:2026:ptykesSurveyV01`](papers/ptykes-survey.bib) |

## The result

How can a recursive call introduce new ordinal
parameters and still be compared with its caller?
The collapse Ξ⁺ keeps the old parameters and opens
the new ones above them. It takes a 2-ptyx to a
dilator. The paper describes the operation directly
by finite checking and comparison tables.

For each fixed colour bound $r$, let $W_r$ be the
forest order and $C_r$ the full closed order obtained
by the corresponding finite iteration of Ξ⁺.
The paper proves

$$
\mathrm{otp}\left(\sum_{r\geq 1} W_r\right)
= \mathrm{otp}\left(\sum_{r\geq 1} C_r\right)
= |\Pi^1_2\text{-}\mathsf{CA}_0|.
$$

The second notation system is defined entirely by
the collapse. Three-row BM4 supplies the lower bound.
The proof embeds successively larger BM4 segments
into the forests and each forest order into its
closed order. It uses the finite-row calibration
cited in the paper.

The well-ordering argument in Π¹₂-CA₀ is separate
for each fixed bound. The equality for the sums
is an external conclusion.

## Higher collapses in v0.2

In the joint paper, Definition 3.6 appends fresh
fragments at every lower type. Theorem 3.8 proves
preservation under strong dependent choice at the
corresponding projective level. Corollary 3.10
transfers fixed well-ordering conclusions to
comprehension. Proposition 3.11 recovers the lower
collapses by leaving higher places empty.

Theorem 10.6 gives a classical accessibility proof.
These higher results are paper proofs. The uniform
argument from comprehension alone above type two,
a constructive proof without the classical choices,
and matching higher-row BM4 lower bounds remain open.

## Where to start

- [Joint paper](papers/PtyxHexagon.pdf).
  Sections 2–8 give the proof-theoretic argument.
  Theorem 5.3 is the forest embedding.
  Sections 9–10 cover the reversal and constructive
  interpretation.
- [Research edition](papers/PtyxCollapseBM4Research.pdf).
  Section 11 follows the formal verification.
  Section 11.21 explains why one finite placement
  test at cut zero covers every pair of cuts for
  records with exact free support.
- [Survey](papers/ptykes-survey.pdf).
  Section 11 identifies the Unit declarations and
  the assumptions used in the constructive arguments.

## Verification status

**The full forest embedding in Theorem 5.3 and
the ordinal equality remain paper proofs.**

[Lean](Lean) checks the three-row expansion
invariants, the abstract well-foundedness argument
and parts of the forest interpretation.
[Simultaneous substitution](Lean/BM4Joint.lean)
and the [change of cut](Lean/BM4Bind.lean) handle
the comparison of open components. The [last colour](Lean/BM4Fresh.lean)
and the [first inner section](Lean/BM4Inner.lean)
are checked. Section 11.30 of the research edition
and [BM4Pass](Lean/BM4Pass.lean) cover comparisons
at common cuts and the source opening tests.
Substitution under independent placements for the
enclosing record remains to be verified.

[Unit](Unit/README.md) checks the collapse and
reversal results under the assumptions listed there.
The [BM4 development](Unit/BM4.md) verifies a finite
translation to expanded records for every colour
bound. At bound zero it also treats the input ptyx
and the embedding of star forests. The general
bound-zero embedding remains open in Unit.

The [Python checks](checks) reproduce finite
examples and searches. They are independent of
the proofs in Lean and Unit.

## Reproducing the results

Run these commands from the repository root.
Each target can be run separately.

| Command | Requirements and output |
| --- | --- |
| `make` | Rebuild all four PDFs with pdfLaTeX |
| `make check-lean` | Lean 4.36.0, standard library |
| `make check-python` | Python 3, standard library |
| `make check-unit` | [Pinned Unit checker](Unit/README.md) on the path as `seg` |
| `make check` | Run all three verification targets |

Keep the [LaTeX files](latex) together. The three
joint editions share sources. The bibliographies
are embedded. The build uses GNU Make and was
tested with TeX Live 2023 and Python 3.12.3.
The Lean toolchain is pinned in [lean-toolchain](lean-toolchain).

## Contributions

Section 1 of the joint paper describes the roles
of Coquand, Setzer and OpenAI Codex in developing
the collapse, finite tables and BM4 interpretation.
Codex also worked on the exposition and verification.
A grant from OpenAI provided access to Codex.

## Licences

- The Lean and Unit formal proofs, Python checks,
  build files and supporting documentation are
  available under the [MIT License](LICENSE-MIT).
- The four papers in [papers/](papers/) and their
  [LaTeX sources](latex/) are available under
  [CC BY 4.0](LICENSE-CC-BY-4.0). Please credit the
  authors of the relevant work, link to the
  [licence](https://creativecommons.org/licenses/by/4.0/)
  and indicate any changes.

These terms cover the contributors’ own material.
Third-party material and external tools remain
subject to their respective terms.
