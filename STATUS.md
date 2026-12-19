# Formalization boundary

The Lean library contains no proof of the unqualified declaration
`Wilf.wilf_six_plain`. The [independent statement](Wilf/Six/Statement.lean)
defines `Plain k` with the actual cardinality of a generating set. The
[reduction](Wilf/Six/Reduction.lean) proves both implications of

```lean
Wilf.StatementCheck.Plain 6 ↔ Wilf.Six.Remaining
```

The two remaining cases concern semigroups of embedding dimension six
with conductor strictly greater than twice the multiplicity. For the
maximum support size 3 the interval is 22–163. For maximum support size 4
the interval is 57–304. The support size refers to the canonical
factorizations of Apéry elements, with the multiplicity excluded.

## A sufficient route through the finite certificates

[Coverage.lean](Wilf/Six/Coverage.lean) proves the following implication.

```lean
Wilf.Six.Covered 3 22 163 →
Wilf.Six.Covered 4 57 304 →
Wilf.StatementCheck.Plain 6
```

The two premises require witnesses. Each witness includes proofs of the
weighted row bounds, the local comparison for every nonzero word and
positivity of the combined lower bound. No theorem assumes the output
of a program.

* [Box](Wilf/Six/Box.lean) pairs complementary subwords, bounds their
  number using the Apéry columns and bounds the length plus maximum
  remaining height in a counterexample.
* [Weights](Wilf/Six/Weights.lean) proves both weight restrictions for
  actual canonical words. It counts large letters with repetitions.
* [Rank](Wilf/Six/Rank.lean) proves the rank row for any subset of the
  directions and any positive rank.
* [Plane](Wilf/Six/Plane.lean) bounds the number of corners of
  two-dimensional slices.
* [Labels](Wilf/Six/Labels.lean) and [Lines](Wilf/Six/Lines.lean)
  prove counting identities for fixed supports and letter directions,
  including bounds on heights and missing letters.
* [Cuts](Wilf/Six/Cuts.lean) transports nonnegative edge weights across
  simultaneous restrictions on height and missing directions.
* [Local](Wilf/Six/Local.lean) proves the integer estimate with arbitrary
  scale and number of tangent levels. The proof uses the distinct residues
  and the exact sum of the line multiplicities.

For a nonempty word with support size $s$, the following are proved
upper bounds for its length plus remaining height.

| Multiplicity | $s=1$ | $s=2$ | $s=3$ | $s=4$ |
| --- | ---: | ---: | ---: | ---: |
| At most 163 | 54 | 28 | 15 | 15 |
| From 164 through 304 | 101 | 51 | 27 | 15 |

## What remains outside the kernel

The [computer-assisted argument](research/r46/PROOF.md) partitions
multiplicities differently. It uses a large certificate from 299, a
separate set of bounded comparisons and then 566 certificates for the
two hardest intervals. Its checks pass independently of the Lean build.

For these data to discharge the two coverage premises in Lean, the
individual counting bounds must be assembled with the signed coefficients
used by the checker. The short sumset calculation, soundness of the
permutation reductions, integer comparisons and interval coverage still
require formal proofs.
The Lean and Python partitions have to be joined explicitly. In particular
the extra multiplicities 161–163 for support size 3 and 267–304 for
support size 4 use the earlier comparisons.

## Comparison target

The [palomar-range branch](https://github.com/LckyLke/wilf-six/tree/bdcb45edfe4587fe55723253d4ef05fb314948a4)
compares only `Wilf.wilf_six_range_plain`. Its statement uses Mathlib
definitions. The final hypothesis states that the set has at most five
generators, the multiplicity is at most 21 or at least 305, or the
conductor is at most twice the multiplicity. The solution passed the
default Lean kernel comparison on local exports. The pinned con-ron
checker accepted all 19,411 exported declarations. These local checks
carry no registry status.
