# The Unit development

These are the entry points for the [survey](../papers/ptykes-survey.pdf)
and their transitive imports. Section 11 identifies the main declarations.
The files are Unit segments. Run the checker on an entry point so that
each imported segment is checked in its intended context.

For the additional BM4 results, see the
[proof guide](BM4.md). The complete suite runs the
two BM4 entries and the thirteen survey entries.

## Reproduce the checks

The checks used GHC 9.6.7 and the public
[Unit checker at b5b626f](https://github.com/coquand/unit/tree/b5b626fc8259c66ea9d573fd9c7fbd6ce933bed2).
From the root of this repository, build the checker in a fresh sibling
directory and run the complete suite.

```sh
git clone https://github.com/coquand/unit.git ../unit-checker
(
  cd ../unit-checker &&
  git checkout --detach b5b626fc8259c66ea9d573fd9c7fbd6ce933bed2 &&
  ghc --make -O -isrc -rtsopts app/Main.hs -o seg
)
make -C Unit check SEG="$PWD/../unit-checker/seg"
```

With `seg` on the path, omit `SEG`. To run just the standalone ordinal
comparisons, use `make -C Unit XiTailOrdinalsCheck`. Each target runs in
a fresh checker process and reports its own declaration and failure counts.
Several targets share imports. The full suite can also run with `make -j4`
in this directory if enough memory is available.

## Entry points

| Target | Scope |
| --- | --- |
| `XiGapDev` | Categories of embeddings, stable functors, dilators, Girard constructions and the original Ξ |
| `ThetaOmegaCheck` | The ω-iteration of the Bachmann–Howard derivative |
| `XiRankCheck` | The ranked collapse Ψ, stability and the ordinal embedding |
| `XiRankClassicalCheck` | The classical ptyx theorem for Ψ |
| `XiTailCheck` | Stability of Ξ⁺, the root embedding and the guard |
| `XiTailUpperCheck` | The accessibility upper bound with excluded middle and dependent choice one universe up |
| `XiTailSequentialUpperCheck` | The sequential upper bound with the same assumptions |
| `XiTailClassicalCheck` | The classical Girard interface to the reduction |
| `XiTailParserCheck` | Search, parsing, filling and the reversal relative to the bar principle |
| `XiTailBridgeCheck` | Truth sets with small excluded middle and dependent choice |
| `XiTailLPOCheck` | Sequential reversal with LPO and small dependent choice, including the truncated LPO interface |
| `XiTailBoundaryCheck` | The continuity obstruction to uniform Boolean answers |
| `XiTailOrdinalsCheck` | Finite comparisons with a Buchholz cut and between widths one and ω, with accessibility transfer |

The category development takes univalence, images and surjectivity onto
images as module parameters. The classical segments name their extra
assumptions explicitly. The library imports in `XiCurryDev.seg` and
`XiGapDev.seg` have been trimmed to omit unrelated parts of the larger
development. This affects the declaration counts.

The ordinal comparison entry is independent of the category development.
It transfers accessibility in both directions. The connection to the
colimit construction, the proof-theoretic calibration and the uniform
upper bound in Section 10 are paper arguments. The reversal in Unit
concerns tree-form comprehension. The reduction over a specified
subsystem of second-order arithmetic and the BM4 analysis are outside
the scope of the survey entries.
