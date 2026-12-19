# Wilf’s inequality in embedding dimension six

**Luke Friedrichs** · Lean 4.36.0 · Apache-2.0

This is a work in progress. The Lean library proves the ranges below
and reduces the general statement for $e\le 6$ to two remaining cases.
The [computer-assisted argument](research/r46/PROOF.md) covers the remaining
cases separately. Lean checks support and interval coverage. The weighted
row sums and pointwise price comparisons for these tables still require
a Lean proof. See the [formalization boundary](STATUS.md) for the exact statements and checks.

Let $S$ be a numerical semigroup of embedding dimension $e$,
multiplicity $m$ and conductor $c$. Write $L=S\cap[0,c)$.
Wilf’s inequality asks whether $c\le e|L|$.

## What Lean proves

The [main results](Wilf/Six/Reduction.lean) include

$$
e=6,\quad m\ge305\quad\Longrightarrow\quad
c\le6|L|,\qquad m+103c\le618|L|+308 .
$$

In particular, $c<6|L|$ when $m\ge309$ and $e=6$.
No upper bound on the conductor, genus or word length is assumed.

| Theorem | Scope |
| --- | --- |
| `Wilf.NumSgp.wilf_le_five` | Every $e\le5$ |
| `Wilf.NumSgp.wilf_six_small` | $e=6$ and $m\le21$ |
| `Wilf.NumSgp.wilf_six_bound` | $e=6$ and $m\ge305$, including the quantitative estimate |
| [Wilf.Six.short_check](Wilf/Six/Triple.lean) | For any six residues modulo $41 \le m \le 56$, their triple sums miss a residue and have size at most 48 |
| `Wilf.NumSgp.conductor_six` | $e=6$ and $m\ge41$ imply $c\ge3m+5$ |
| `Wilf.NumSgp.wilf_six_strict` | $e=6$ and $m\ge309$ |
| [Wilf.wilf_six_range_plain](Wilf/WilfSixRange.lean) | Generating sets of size at most six with the indicated range hypothesis |
| [Wilf.wilf_six_plain_iff_remaining](Wilf/Six/Reduction.lean) | Exact equivalence between the unrestricted target and the two remaining cases |

Use the [canonical factorization](Wilf/Weak.lean) of each Apéry element
in the five minimal generators other than $m$. Let $p$ be the maximum
number of distinct generators in one such factorization. For $e=6$, the
Lean proofs also give the following refinement.

| $p$ | Multiplicities covered, in addition to $c\le2m$ | Module |
| --- | --- | --- |
| 1 or 2 | All | [Pair](Wilf/Six/Pair.lean) |
| 3 | $m\le21$ or $m\ge164$ | [Low](Wilf/Six/Low.lean) and [Reduction](Wilf/Six/Reduction.lean) |
| 4 | $m\le56$ or $m\ge305$ | [Low](Wilf/Six/Low.lean) and [Quantitative](Wilf/Six/Quantitative.lean) |
| 5 | All | [Cube](Wilf/Six/Cube.lean) and [Quantitative](Wilf/Six/Quantitative.lean) |

The two outstanding Lean obligations have $c>2m$. They are
$p=3,\ 22\le m\le163$ and $p=4,\ 57\le m\le304$.
The [statement equivalence](Wilf/Six/Statement.lean) allows redundant
generators and recovers the conjectured coefficient by taking the set
of primitive elements.

## Build and verification

With Elan installed, run the following commands at the repository root.

```sh
lake exe cache get
./scripts/check.sh
```

The script builds the library, scans the proof sources and runs
`#print axioms` on 68 results. The only permitted axioms are
`propext`, `Classical.choice` and `Quot.sound`.
The coefficients are integer literals. The finite comparisons use
`decide +kernel`, and the [tail proof](Wilf/Six/Numeric.lean)
extends the comparisons to every word length by induction.
The eight coefficient modules and four sumset scans check many
separate finite comparisons. Use
`LEAN_NUM_THREADS=2 ./scripts/check.sh` to reduce concurrent work.

The separate [research checks](research/r46/CHECKS.md) can be run with

```sh
python3 -B scripts/entries.py --check
python3 -B scripts/orbits.py --check
python3 -B research/r46/verify.py
./research/r46/check_lean.sh
```

The integer verifier uses only the Python standard library. The recorded
run checks 566 certificates on 11,322,755 local profiles, as well as the
earlier certificates and the short sumset calculation. The Lean theorems
do not import any result of that program.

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
10. [Prices](Wilf/Six/Prices.lean) reduces the remaining goal to the
    aggregate row bounds and the pointwise price comparisons. Both
    premises of `six_of_prices` are open.

The library builds on [wilf-five](https://github.com/LckyLke/wilf-five/tree/72ae995d9d0440f4e5d678898fa46ff0d7c57e5d)
and [wilf-four](https://github.com/LckyLke/wilf-four).
The small-multiplicity argument is based on
[Eliahou’s graph-theoretic approach](https://arxiv.org/abs/1909.03699).
AI assistance was used for the mathematics, coefficient search, Lean code
and verification tooling. Independent mathematical review is welcome.
