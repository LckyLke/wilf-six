# Wilf’s inequality in embedding dimension six

**Luke Friedrichs** · Lean 4.36.0 · Apache-2.0

The [main theorem](Wilf/WilfSixAll.lean) proves Wilf’s inequality
for every numerical semigroup of embedding dimension $e\le 6$.
Writing $c$ for its conductor and $L=S\cap[0,c)$, the conclusion is
$c\le e|L|$. There is no restriction on the multiplicity $m$ or the genus.

```lean
import Wilf

#check Wilf.NumSgp.wilf_le_six
#check Wilf.NumSgp.wilf_six
#print axioms Wilf.wilf_six_plain
```

## Statement in Mathlib vocabulary

The public statement below also accepts generating sets with redundant
elements. The multiplicative factor is the actual cardinality of the set.
Choosing the set of primitive elements recovers the conjectured coefficient.
[Statement.lean](Wilf/Six/Statement.lean) formalizes this equivalence.

```lean
import Wilf

open Classical in
example (A : Finset ℕ) (hA : A.card ≤ 6)
    (hfin : ((AddSubmonoid.closure (A : Set ℕ) : Set ℕ)ᶜ).Finite) (c : ℕ)
    (hc : IsLeast {c : ℕ | ∀ n, c ≤ n → n ∈ AddSubmonoid.closure (A : Set ℕ)} c) :
    c ≤ A.card * ((Finset.range c).filter fun x => x ∈ AddSubmonoid.closure (A : Set ℕ)).card :=
  Wilf.wilf_six_plain A hA hfin c hc
```

[Complete.lean](Wilf/Six/Charge/Complete.lean) combines all 568 records.
It proves both the closed equality `Grid.scan_verified` for the original
checker and the unconditional result `Grid.certified`. The proof uses
ordinary Lean kernel reduction for the finite arithmetic. No external
solver or evaluator output is assumed. The [verification notes](STATUS.md)
explain how the local checks imply the result for all word lengths.

## Additional results

The [quantitative results](Wilf/Six/Reduction.lean) include

$$
e=6,\quad m\ge305\quad\Longrightarrow\quad
c\le6|L|,\qquad m+103c\le618|L|+308 .
$$

In particular, $c<6|L|$ when $m\ge309$ and $e=6$.
No upper bound on the conductor, genus or word length is assumed.

| Theorem | Scope |
| --- | --- |
| [Wilf.NumSgp.wilf_le_six](Wilf/WilfSixAll.lean) | Every $e\le6$ |
| [Wilf.NumSgp.wilf_six](Wilf/WilfSixAll.lean) | Every $e=6$ |
| `Wilf.NumSgp.wilf_le_five` | Every $e\le5$ |
| `Wilf.NumSgp.wilf_six_small` | $e=6$ and $m\le21$ |
| `Wilf.NumSgp.wilf_six_bound` | $e=6$ and $m\ge305$, including the quantitative estimate |
| [Wilf.Six.short_check](Wilf/Six/Triple.lean) | For any six residues modulo $41 \le m \le 56$, their triple sums miss a residue and have size at most 48 |
| `Wilf.NumSgp.conductor_six` | $e=6$ and $m\ge41$ imply $c\ge3m+5$ |
| `Wilf.NumSgp.wilf_six_strict` | $e=6$ and $m\ge309$ |
| [Wilf.wilf_six_range_plain](Wilf/WilfSixRange.lean) | Generating sets of size at most six with the indicated range hypothesis |
| [Wilf.wilf_six_plain_iff_remaining](Wilf/Six/Reduction.lean) | Exact equivalence between the unrestricted target and the two cases handled by the finite proof |

Let $p$ be the maximum support size of a [canonical factorization](Wilf/Weak.lean)
of an Apéry element in the five minimal generators other than $m$.
[Reduction](Wilf/Six/Reduction.lean) isolates two cases with $c>2m$.
The table shows how the proof covers all multiplicities in dimension six.

| $p$ | Direct argument | Finite comparisons in Lean |
| --- | --- | --- |
| 1 or 2 | [All](Wilf/Six/Pair.lean) | None |
| 3 | [$m\le21$ or $m\ge164$](Wilf/Six/Reduction.lean) | $22\le m\le163$ |
| 4 | [$m\le56$ or $m\ge305$](Wilf/Six/Reduction.lean) | $57\le m\le304$ |
| 5 | [All](Wilf/Six/Cube.lean) | None |

## Build and verification

With Elan installed, run the following commands at the repository root.

```sh
lake exe cache get
./scripts/check.sh
```

The script builds the library, scans the proof sources and audits
the axiom dependencies of 150 declarations, including every page
of the finite comparison and the three public results. The only
permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.
A clean build checks 4,544 blocks with `decide +kernel` in addition
to the structural lemmas and the short sumset calculation. This
can take substantial CPU time. Use `LEAN_NUM_THREADS=2 ./scripts/check.sh`
to limit concurrent work.

The following optional tests cover the generated proof declarations,
the numeric masks and the behavior of both checkers on valid and
deliberately corrupted data.

```sh
python3 -B scripts/grid.py --check
lake env lean scripts/TestGrid.lean
lake env lean --run scripts/TestScan.lean
```

The separate [research checks](research/r46/CHECKS.md) can be run with

```sh
python3 -B scripts/entries.py --check
python3 -B scripts/orbits.py --check
python3 -B scripts/frames.py --check
python3 -B scripts/packets.py --check
python3 -B scripts/charges.py
python3 -B research/r46/verify.py
./research/r46/check_lean.sh
```

The integer verifier uses only the Python standard library. The recorded
run checks 566 certificates on 11,322,755 local profiles, as well as the
earlier certificates and the short sumset calculation. The Lean theorems
do not import any result of that program.

The second Python calculation (`scripts/charges.py`) tests the new
edge prices on all labeled supports and missing sets. It uses no
permutation pruning inside a record. In 25,407,453 combinations of
support, missing set, length and height it tests 116,460,333 feasible
masses. Its minimum margin is positive on every record. It also checks
that no singleton correction is needed.

After building, run the [Lean evaluator](scripts/Scan.lean) with

```sh
LEAN_NUM_THREADS=7 lake env lean --run scripts/Scan.lean
```

Two optional arguments give the zero-based start and record count.
For instance, appending `0 1` runs the first record. The full evaluation
on the development machine took about 16 minutes. The command exits
unsuccessfully on a failed comparison. It adds no theorem to Lean.
The [local log](research/r46/lean-evaluation.log) records the result.
The [regression test](scripts/TestScan.lean) checks the first record,
then verifies rejection after increasing the mass coefficient by $10^{18}$
and after clearing the price table.

## Proof map

1. [Build](Wilf/Five/Build.lean) identifies the canonical words with a
   downward closed tile of cardinality $m$ in $\mathbb N^5$.
2. [Bridge](Wilf/Six/Bridge.lean) combines the coordinate line identity
   with a bound on the sum of distinct residues. The layer counts have
   total at most $5m$.
3. [Rank](Wilf/Six/Rank.lean) orders marked directions in each residue
   class. Its counting inequality holds for every positive rank.
   [Flow](Wilf/Six/Flow.lean), [Capacity](Wilf/Six/Capacity.lean) and
   [Assembly](Wilf/Six/Assembly.lean) combine the counting inequalities.
4. [Graph](Wilf/Six/Graph.lean) separates three possibilities for the
   graph of missing pairs. [Support](Wilf/Six/Support.lean) handles
   bounded supports and squarefree words.
5. [Segments](Wilf/Six/Segments.lean) groups the local checks by support
   size and length. [Reduction](Wilf/Six/Reduction.lean) applies them and
   identifies the exact remaining proposition.
6. [Domain](Wilf/Six/Domain.lean) and [Permute](Wilf/Six/Permute.lean)
   prove the restrictions on labeled profiles and their behavior under
   relabeling. [Intervals](Wilf/Six/Intervals.lean) reduces the use of
   any such certificate to its row inequality, two endpoint tests and
   bounded pointwise comparisons.
7. [Sumset](Wilf/Six/Triple.lean) proves both applications of the short
   sumset bound. Its theorem `six_of_tables` states the two table
   obligations as explicit hypotheses.
8. [Endpoint](Wilf/Six/Endpoint.lean) and [Entries](Wilf/Six/Entries.lean)
   prove both endpoint comparisons for all 568 records.
9. [Representatives](Wilf/Six/Representatives.lean) reduces support
   families to 145 representatives. [Windows](Wilf/Six/Orbits/Windows.lean)
   and [All](Wilf/Six/Orbits/All.lean) verify interval coverage for each
   required choice of light letters.
10. [Charge](Wilf/Six/Charge/Bound.lean) combines the signed edge and
    vertex terms. [Normalization](Wilf/Six/Charge/Normalization.lean)
    checks the aggregate row inequality for all 568 proposed plans.
11. [Frames](Wilf/Six/Charge/Frames.lean) checks the light-set transports
    and ceilings. [Mass](Wilf/Six/Charge/Mass.lean) reduces the local
    price test to the two extreme feasible masses.
12. [Scan](Wilf/Six/Charge/Scan.lean) proves that a successful finite scan
    implies Wilf through dimension six. [Evaluate](Wilf/Six/Charge/Evaluate.lean)
    proves correctness of the cached evaluation. [Packed](Wilf/Six/Charge/Packed.lean)
    gives an alternative sufficient test using sign bits.
13. [Tail](Wilf/Six/Charge/Tail.lean) and [Stationary](Wilf/Six/Charge/Stationary.lean)
    extend the comparisons at length 17 to any greater admissible length.
    [StableData](Wilf/Six/Charge/StableData.lean) checks the required
    conditions for every record.
14. [Grid](Wilf/Six/Charge/Grid.lean) combines 102 integer margins in
    one integer. [Margin](Wilf/Six/Charge/Margin.lean) proves the sign
    test. [Masks](Wilf/Six/Charge/Masks.lean) proves that the test
    includes all required positions.
15. [Sound](Wilf/Six/Charge/Sound.lean) derives the local inequalities.
    [Matches](Wilf/Six/Charge/Matches.lean) recovers the original scan.
    [Complete](Wilf/Six/Charge/Complete.lean) combines the kernel proofs
    on all [29 pages](Wilf/Six/Charge/Verified) and discharges the
    hypotheses of the general reduction.

## Attribution

The library builds on [wilf-five](https://github.com/LckyLke/wilf-five/tree/72ae995d9d0440f4e5d678898fa46ff0d7c57e5d)
and [wilf-four](https://github.com/LckyLke/wilf-four).
The small-multiplicity argument is based on
[Eliahou’s graph-theoretic approach](https://arxiv.org/abs/1909.03699).
AI assistance was used for the mathematics, coefficient search, Lean code
and verification tooling. Independent mathematical review is welcome.

## Palomar comparison

The single target is `Wilf.wilf_six_plain`. [Challenge](Challenge.lean)
states it using only Mathlib. The intentional `sorry` in that file
marks the comparison problem. [Solution](Solution.lean) imports the
proof library. Neither the solution nor its dependencies import the
challenge. The [configuration](comparator.json) permits only the
three standard axioms used by the theorem.

After `./scripts/check.sh`, the following diagnostic imports the two
modules in separate Lean environments and compares the declared
types, including binder names and annotations.

```sh
lake env lean --run scripts/TestStatement.lean
```

For a full export comparison with the Lean kernel, run
`lake comparator --config comparator.json` with Bubblewrap available.
This step can take substantially longer than the parallel library build.
The [metadata](formalization.yaml) describes the proposed original
contribution and the reused results. Independent review is pending.
