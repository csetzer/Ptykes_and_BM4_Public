# BM4 forests and the retained-parameter collapse in Unit

This development starts at the three-row forest order in the section on
the two scans of [PtyxCollapseBM4.tex](../latex/PtyxCollapseBM4.tex).
The input is a forest, with depth given by nesting. The translation from
matrices and the behaviour of BM4 expansion are separate questions.

Start with [BM4Check.seg](BM4Check.seg) for the finite
theorem or [BM4ToXiCheck.seg](BM4ToXiCheck.seg) for the
collapse. The [star forest comparison](BM4StarForest.seg)
is a concrete instance of the desired embedding. The
[full forest theorem](#what-remains-for-the-full-forest-theorem)
still requires a construction for arbitrary trees.

## The finite theorem for every colour bound

In `BM4Check.Result[r]` the following maps and equalities are constructive.

- `image` takes a forest in `BM4Forest.W r` to an admitted expanded record
  in `BM4Forest.Target[r].Closed`.
- `signs` identifies comparison of the two records with the original
  lexicographic forest comparison, including equality.
- `leftInverse` recovers the underlying forest by decoding its record.
  It makes no claim about equality of validity witnesses.

The source tests level and colour bounds, the middle parent, sibling
order, the nearest retained tie and the colour scan. The target checks
the scope of each return and the local guard on the calls exposed by
the record. A drop uses the scope of the older block. The target does
not repeat the ancestor scan. These records are an intermediate syntax.
Their well-foundedness would still have to be proved.

The ingredients are split as follows.

| Segment | Main step |
| --- | --- |
| [BM4View](BM4View.seg) | Opening a rise preserves the comparison when exits name the returning subtrees. |
| [BM4Open](BM4Open.seg) | At a common base ordinary opening preserves comparison. The strict test suffices for the ordinary guard. |
| [BM4Scan](BM4Scan.seg) | `allGuards` proves the projected guard from the source scan. A lower colour can hide its body while still exposing its arguments. |
| [BM4Placement](BM4Placement.seg), [BM4Names](BM4Names.seg) | Comparison at a rise uses a single finite table for both sides. Equal returns can occur in different positions. |
| [BM4Sections](BM4Sections.seg) | Relative levels and explicit returns preserve comparison and decode back to the original forest. |
| [BM4Forest](BM4Forest.seg) | `Build[r].admit` combines scoping, sorting and the guard. |

`BM4Check.StrictExample` uses the eight columns in
[BM4CutWitness.lean](../Lean/BM4CutWitness.lean).
At positions 4 and 0 the ordinary comparison succeeds and the strict
comparison fails. `Tests` and `Shared` also exercise a rise with a return,
a colour change, and repeated names.

## The actual input at bound zero

[`BM4Input.Words`](BM4Input.seg) restricts the existing epsilon normal forms to the empty
word and the atom constructor. The normality predicate then asks for a
nonincreasing list, allowing repeated letters. The comparison is
lexicographic. Renaming preserves and reflects the restriction, so the
restriction gives a stable functor. Accessibility pulls back from the
epsilon order. Thus `Words.dil` proves constructively that this presentation
of the word power is a dilator.

The identity `BM4Input.formula` is by conversion. It reads

$$
P(E)(X)=\omega^{X+E(0)+E(E(0))}+\omega^{E(0)}.
$$

Here `P` is jointly stable and `BM4Input.ptyx` proves its ptyx law.
The final summand wraps the roots. `BM4Input.U0` is the actual
$\Xi^+(P)$. The theorems `dil` and `closed` use the existing classical
upper bound with its explicit hypotheses `LEM2` and `DC2`.
The categorical checks share the ambient univalence, images and
surjectivity parameters of `XiTailUpperCheck`.

## Constructive embeddings into the actual collapse

[`BM4Roots.Into[n,Z].lists`](BM4Roots.seg) is the general root-list step at colour bound
zero. Let $V$ be any linear order. Suppose its elements are represented
in order by body payloads at the context $Z+0$ over stage $n$, with
proofs that these payloads are admitted at stage $n+1$. Then there is a
comparison-preserving map

$$
             \omega^V \longrightarrow U_0(Z)
$$

through stage $n+2$. Continuity of the word power supplies a finite
presentation for each word. A tuple of nullary generators names those
points. Every generator passes the guard since its body lies in the
left summand and the list wrapper is in the right summand. The proof
does not require a choice of one presentation for each word.

[`BM4Flat.comparison`](BM4Flat.seg) instantiates this with a single leaf. For every $m,n$
the comparison of the two forests with $m,n$ leaves equals the comparison
of their actual images in the collapse. In particular the empty forest is
included. No classical hypothesis is used in this embedding.

`BM4Stars` uses stage one for a leaf and stage two for a root with
$n+1$ copies of this leaf. All levels and colours are zero. The
presentation uses just one generator in the $E(0)$ summand. Its guard
reduces to the strict comparison between the empty word and a nonempty
word, transported along the context maps. The resulting body family
is indexed in increasing order by $n$.

Applying the root-list theorem gives [`BM4Stars.embedding`](BM4Stars.seg) at stage three,

$$
        \omega^\omega \longrightarrow U_0(0).
$$

`BM4StarForest.source` takes the same nonincreasing word of natural
numbers to an element of $W_0$. An entry $n$ means a star with $n+1$
leaf children. `exact` compares the forest with the word, and
`comparison` compares the forest with its actual image in $U_0(0)$.
The exponent here describes one explicit suborder and supplies no
upper bound on the full forest order.

## What remains for the full forest theorem

Expanded records store actual arguments. A finite presentation must
also specify their support and how it maps into a stage of the collapse.
[BM4ToXi](BM4ToXi.seg) proves two conditional results.

* `Realize.At.fromScan` proves admission of an actual payload if a finite
  presentation is given together with `Match`. This associates every
  generator with a projected occurrence and proves the correct sign at
  the identity placement. The existing `XiTailSupport` proof then treats
  every placement.
* `AtBound.Shared.Law.comparison` takes a realization of expanded records
  as finite-stage payloads, and equality of comparison at a common stage
  for each pair. It proves exact comparison in the colimit.
  `transfer` pulls accessibility back along this map. The specialization
  `classical` still requires those data and the input ptyx law.

One missing case at bound zero is the rising subtree in $E(E(0))$.
One must abstract the equal-level returns into an increasing tuple of
distinct arguments, prove the guard for the resulting section symbol
and its arguments, and compare two such abstractions using their joint
support. The finite tables currently allow different positions with equal
keys. Those positions cannot simply be treated as distinct points of a
finite ordinal. A complete recursion must also commute with raising the
stage of an already represented subtree.

The [Lean proof of simultaneous substitution](../Lean/BM4Joint.lean)
works with a common ordered diagram at a joint cut. Its treatment of
placements may help in constructing these supports. The Unit checker
does not import any Lean result.

For positive colour bounds, the input also requires the higher tables
$J_i$ with the earlier pairs as parameters. These are still open. In
particular, there is no theorem here of well-foundedness of all of
$W_0$ or $W_r$, or of termination of BM4 expansion.

## Checking

The [Unit directory](.) contains both entry points and all
their imports. The 15 BM4 segments use 184 segments
from the [survey development](README.md).
The full survey library is included alongside them.
No separate checkout of that repository is needed.

From the root of this repository, run `make -C Unit BM4Check BM4ToXiCheck` with
`seg` on the path. To reproduce the check with the
[public Unit checker at b5b626f](https://github.com/coquand/unit/tree/b5b626fc8259c66ea9d573fd9c7fbd6ce933bed2)
and GHC 9.6.7, use a fresh sibling directory.

```sh
git clone https://github.com/coquand/unit.git ../unit-checker
(
  cd ../unit-checker &&
  git checkout --detach b5b626fc8259c66ea9d573fd9c7fbd6ce933bed2 &&
  ghc --make -O -isrc -rtsopts app/Main.hs -o seg
)
make -C Unit BM4Check BM4ToXiCheck SEG="$PWD/../unit-checker/seg"
```

| Entry point | Declarations including imports | Failures |
| --- | ---: | ---: |
| `BM4Check.seg` | 458 | 0 |
| `BM4ToXiCheck.seg` | 18,738 | 0 |

The two checks run independently and share imports. To run only one,
replace `check` with `BM4Check` or `BM4ToXiCheck`.

OpenAI Codex developed the BM4 segments in Unit in discussion with
Thierry Coquand, ran the checks and prepared this guide.
Access to Codex was provided by a grant from OpenAI.
