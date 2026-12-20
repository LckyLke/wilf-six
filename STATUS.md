# What the Lean kernel checks

[Wilf.wilf_six_plain](Wilf/WilfSixAll.lean) proves Wilf’s inequality
for all cofinite additive submonoids of the natural numbers with a
generating set of size at most six. There is no computational premise.
The independent [statement](Wilf/Six/Statement.lean) defines `Plain k`
with the actual cardinality of a generating set. The [reduction](Wilf/Six/Reduction.lean)
proves both implications of

```lean
Wilf.StatementCheck.Plain 6 ↔ Wilf.Six.Remaining
```

The two cases in `Remaining` concern semigroups of embedding dimension six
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
positivity of the combined lower bound. The modules below construct these witnesses.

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

## Interval checks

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

## Support and interval coverage

* [Walk](Wilf/Six/Orbits/Walk.lean) processes each support after its
  proper subsets. Its soundness proof includes every actual family.
* [Data](Wilf/Six/Orbits/Data.lean) contains untrusted hints for finding
  a representative. [Transport](Wilf/Six/Orbits/Transport.lean) proves
  that an accepted hint induces a permutation of letters with exactly
  the required action on all 32 subsets. [Check](Wilf/Six/Orbits/Check.lean)
  checks the traversal and proves that the list of representative keys
  has cardinality 145. The proof does not require the keys to be a
  minimal list of orbit representatives.
* Each record carries a 32-bit mask denoting the light-letter subsets
  for which it requests a price proof. [Windows](Wilf/Six/Orbits/Windows.lean)
  takes the union of these masks at every required multiplicity. For
  $p=3$ and $m\ge41$, the empty subset is excluded by the short sumset
  theorem. [All](Wilf/Six/Orbits/All.lean) checks that the union contains
  all required bits. The two support-size records apply to any family
  of the stated support size.

## From the global counting argument to a closed test

The [edge bound](Wilf/Six/Charge/Edges.lean) moves signed prices along
all legal one-letter extensions. A rate is increasing in height and
decreasing in the number of missing letters. This gives a lower bound
on the total outgoing charges minus the incoming charges. Its boundary
term is the negative of the charge at the empty word. The separately
priced first occurrence has a nonnegative coefficient because the
number of singleton exponents is bounded below by $2s-\ell$.

[Terms](Wilf/Six/Charge/Terms.lean) combines the face, rank, plane,
height and short-word contributions. [Bound](Wilf/Six/Charge/Bound.lean)
allows a signed correction at one singleton, which occurs exactly once.
[Normalization](Wilf/Six/Charge/Normalization.lean) proves this correction
is zero for **all 568 decoded plans**. Its theorem `Scan.packet_rows`
establishes the global inequality directly for their raw terms.

[Frames](Wilf/Six/Charge/Frames.lean) checks each requested light set
against a permutation preserving the family. For unsplit records the
test uses the weaker depth bound and ignores restrictions involving
heavy letters. The two generic records enlarge the possible family
and omit its face restrictions. [Window](Wilf/Six/Charge/Window.lean)
proves that every required profile is retained.

[Mass](Wilf/Six/Charge/Mass.lean) uses decreasing successive increments
of the tangent credit. For fixed support, missing set, length and height
the charge is affine in the missing mass. The difference between the
available cost and the charge is concave, so its minimum occurs at
an endpoint. The input generator sorts the tangents in descending
order. This changes 18 lists, preserves their sum of squares and can
only increase prefix credits. The kernel checks the resulting lists.

[Packet](Wilf/Six/Charge/Packet.lean) decodes integer literals emitted
by [packets.py](scripts/packets.py). [Records](Wilf/Six/Charge/Records.lean)
proves that the data retain every header and frame in order.

## Closing the finite comparison

[Complete](Wilf/Six/Charge/Complete.lean) proves the following statements.
Both examples typecheck with `import Wilf`.

```lean
open Wilf.Six.Charge
example : records.all Scan.check = true := Grid.scan_verified
example : Wilf.StatementCheck.Plain 6 := Grid.certified
```

There are two ways to finish after `Grid.all_done`. The proof of
`Grid.certified` uses [Sound](Wilf/Six/Charge/Sound.lean) to obtain the
pointwise estimates directly. [Matches](Wilf/Six/Charge/Matches.lean)
also derives the Boolean equality for the full [reference checker](Wilf/Six/Charge/Scan.lean).
This lets one use the original implication `Scan.six_of_scan`.

### Why checking finitely many lengths suffices

For a fixed support $X$, set of missing letters $M$ and height $h$,
write $\ell$ for word length. The price tables have constant entries
from index 16 onward. At length 17 both $\ell$ and its predecessor
are in this region. [Stationary](Wilf/Six/Charge/Stationary.lean)
shows that the relevant terms stabilize and the first-occurrence
term vanishes. [StableData](Wilf/Six/Charge/StableData.lean) verifies
the hypotheses for all 568 records, including nonnegativity of the
old-letter rate on active supports.

[Tail](Wilf/Six/Charge/Tail.lean) shows that the comparison at
the minimum feasible mass for length 17 implies every required
comparison with the same $X,M,h$ at greater lengths. It proves that
shortening to 17 preserves admissibility when that step is needed.
The remaining local comparisons suffice by `Scan.six_of_short`.

### How the integer computation is checked

For nonempty $X$, put $y=\ell-|X|$. All required lengths through 17
fit into $0\le y\le16$. For each of six heights $0\le h\le5$ the
coefficient at position $6y+h$ stores a signed margin. With $B=2^{96}$,
[Grid](Wilf/Six/Charge/Grid.lean) evaluates the resulting polynomial at
$B$. Its linearity allows [Rates](Wilf/Six/Charge/Rates.lean),
[Fees](Wilf/Six/Charge/Fees.lean) and [Cost](Wilf/Six/Charge/Cost.lean)
to compute many comparisons by integer arithmetic.

[Margin](Wilf/Six/Charge/Margin.lean) identifies each coefficient
with its scalar expression and bounds its absolute value by $2^{80}$.
Adding $2^{95}$ to each coefficient puts it in $[0,B)$ and sets the
high bit exactly for nonnegative margins. [Lanes](Wilf/Six/Charge/Lanes.lean)
proves the digit argument. [Masks](Wilf/Six/Charge/Masks.lean) proves
that every required position is selected. Extra positions can only
make the test more restrictive.

[Done](Wilf/Six/Charge/Done.lean) splits the 32 support masks into eight
blocks of four. Each retained support is checked against every relevant
missing set and mass endpoint. The [29 pages](Wilf/Six/Charge/Verified)
contain $568\cdot8=4544$ reductions by `decide +kernel`. They prove
completion on the ordered lists of entries, frames and packets.
The final assembly uses the actual lists imported by the reduction.

### Reproducibility

`./scripts/check.sh` builds the proof and audits the declared axioms.
[grid.py](scripts/grid.py) regenerates the proof declarations and
checks the 34 precomputed cost tables and masks. The [regression test](scripts/TestGrid.lean)
checks an accepted record and two corrupted variants in the kernel.
The [executable run](research/r46/lean-evaluation.log) and the separate
[integer verifier](scripts/charges.py) provide additional checks. Their
outputs are never imported as hypotheses.

## Earlier comparison with restricted multiplicity

The [palomar-range branch](https://github.com/LckyLke/wilf-six/tree/bdcb45edfe4587fe55723253d4ef05fb314948a4)
compares only `Wilf.wilf_six_range_plain`. Its statement uses Mathlib
definitions. The final hypothesis states that the set has at most five
generators, the multiplicity is at most 21 or at least 305, or the
conductor is at most twice the multiplicity. The solution passed the
default Lean kernel comparison on local exports. The pinned con-ron
checker accepted all 19,411 exported declarations. These local checks
carry no registry status.
