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

## Labeled profiles and short words

[Domain](Wilf/Six/Domain.lean) proves that a counterexample gives a
downward closed family of nonempty supports containing the five
singletons. Each word satisfies the predicate `InDomain` with the
chosen endpoint, height cap and set of light letters.
[Permute](Wilf/Six/Permute.lean) transports that predicate under any
permutation of the five letters.

[Sumset](Wilf/Six/Triple.lean) proves `ShortCheck` and both consequences
used by the computer-assisted argument. This includes the bound of 47
on the number of short nonzero words for $m\le56$. When $m\ge41$ the
staircase contains a word of length at least four. In particular
$c\ge3m+5$ and the set of light letters for $p=3$ is nonempty.

* [Normalize](Wilf/Six/Sumset/Normalize.lean) selects a pair giving the
  least positive divisor after translation and multiplication by a unit.
* [Cube](Wilf/Six/Sumset/Cube.lean) cubes a polynomial evaluated at
  512. Reduction modulo $512^m-1$ wraps exponents modulo $m$. Each digit
  counts ordered triples, of which there are only 216 in total.
* [Digits](Wilf/Six/Sumset/Digits.lean) proves that adding 255 to each
  nine-bit digit sets its high bit exactly when that digit is nonzero.
  Masking, dividing by 256 and taking the remainder modulo 511 counts
  these bits without overflow.
* [Sound](Wilf/Six/Sumset/Sound.lean) proves that the four loops of
  [Scan](Wilf/Six/Sumset/Scan.lean) cover the normalized sets. Four
  separate modules starting at 41, 47, 51 and 54 check all 16 moduli
  using `decide +kernel`.

## What remains outside the kernel

A sufficient condition in [Sumset](Wilf/Six/Triple.lean)
is

```lean
Wilf.Six.Table 3 22 163 →
Wilf.Six.Table 4 57 304 →
Wilf.StatementCheck.Plain 6
```

[Intervals](Wilf/Six/Intervals.lean) proves this method sound for
profiles of a hypothetical counterexample. An interval needs an aggregate
row bound (`Interval.Rows`), together with local inequalities and strictly
positive endpoint comparisons (`Interval.Tests`). The proof handles either
sign of the affine slope. The definitions contain no oracle or reference
to Python.

The [integer verifier](research/r46/verify.py) separately checks the
566 certificates in the [written proof](research/r46/PROOF.md). It
also reruns the support-size certificates for the extra ranges in this
Lean reduction, recomputing the allowed lengths at the new endpoints.

| Support size | Extra multiplicities | Profiles | Minimum local gap |
| --- | --- | ---: | ---: |
| 3 | 161–163 | 9,859 | 59,999,997 |
| 4 | 267–304 | 37,728 | 57,357,679 |

[Entries](Wilf/Six/Entries.lean) now checks the two scalar inequalities
for each of the 566 labeled intervals and the two additional intervals
above. The [translation script](scripts/entries.py) extracts the mass
multiplier, tangents and nonzero right-hand sides with their multipliers.
It cross-checks the slope and intercept against the stored values.
The kernel recomputes the sum of squares, constant term and endpoint
gains from these literals. The theorem `Entry.tests` connects them with
the actual cost of an interval, given a local comparison.

The remaining sufficient condition, `Wilf.Six.six_of_assembly`, is

```lean
Wilf.Six.AssemblyFor Wilf.Six.Listed 3 22 163 →
Wilf.Six.AssemblyFor Wilf.Six.Listed 4 57 304 →
Wilf.StatementCheck.Plain 6
```

We still need to construct those two proofs in Lean. In particular, the
individual counting inequalities must be assembled with the signed
multipliers, the prices must be checked on the bounded domains, and
the orbits and intervals must cover every required family and choice
of light letters. Invariance of a concrete weighted price under its
stabilizer is a separate premise of `local_orbits`.

## Comparison target

The [palomar-range branch](https://github.com/LckyLke/wilf-six/tree/bdcb45edfe4587fe55723253d4ef05fb314948a4)
compares only `Wilf.wilf_six_range_plain`. Its statement uses Mathlib
definitions. The final hypothesis states that the set has at most five
generators, the multiplicity is at most 21 or at least 305, or the
conductor is at most twice the multiplicity. The solution passed the
default Lean kernel comparison on local exports. The pinned con-ron
checker accepted all 19,411 exported declarations. These local checks
carry no registry status.
