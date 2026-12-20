# Checking the dimension-six draft

This directory archives the [computer-assisted argument](PROOF.md)
and its independent integer checks. The [Lean library](../../STATUS.md)
now proves the theorem through embedding dimension six. The draft
has not undergone independent mathematical review.

## Exact checks

From the workspace or extracted archive root, run

```sh
python3 -B research/r46/verify.py
```

The checker needs only the Python standard library. The recorded run
used Python 3.12.2. The default is two worker processes. Set
`CHECK_WORKERS=1` to use one. The final line of [check.log](check.log) is

```text
All checks passed. 566 certificates, 11322755 profiles.
```

* [verify.py](verify.py) reconstructs all 5,869 labeled support
  families and checks their partition into 145 orbits. For every
  representative it checks the union of intervals separately for all
  32 choices of the small letters. It invokes the [round 39](../r39/check.py)
  and [round 45](../r45/check.py) checkers with explicit range checks.
* [short.py](short.py) checks 2,981,086 normalized six-element sets
  for the two bounds in (1). The empty set of small letters is
  handled this way for 17 of the 117 classes with $p=3$. The
  bound of 48 is also used in [class 167](cert/167.json), for
  $44\le m\le56$ and small-letter mask 1.
* [check.py](check.py) and [basic.py](basic.py) check every supplied
  [certificate](cert/). The logged count of profiles is after
  permutation reduction and minimization over the exponent sum $d$.
  The smallest checked local difference is 53,346,847. The smallest
  value of $Gm-B_0$ at any of the new endpoints is 18,377,942,023.
  Both numbers are in the scaled integer units of the proof.
* The 566 new certificates comprise 388 for $p=3$ and 178 for $p=4$.
  A total of 180 have no weight split. The other 386 use a split.
  The number of certificates is distinct from the number of support
  families and the number of semigroups.

Two checks on altered copies of the input were also performed. Removing
the short-row certificate from class 167 exposed the missing interval
44–56 for mask 1. Changing a ph multiplier to a negative number and
increasing a p multiplier to $10^{20}$ in that family led to rejection
by the sign test and local comparison, respectively.

### Data format

The filename is an index for finding a family. The proof uses the
actual masks in the file. The field `T` lists the nonempty supports
$\mathcal F$. Bit $i-1$ represents generator $g_i$.
The optional `sm` field holds the small-letter set $A$. An absent
field or null permits any $A$, while zero means $A$ is empty.
`jump` is $p$. The fields `K` and `J` give the edge-row cutoff and
height cap. `X` holds the tangent integers. The keys in
`weights` name rows in the proof. Keys without a colon, except
`short`, use the conventions of [round 39](../r39/RANK.md).
The other keys name the row, support or subset mask, and applicable
parameters. For p, ph and pk these are the source length, direction
bit, and optional threshold. The checker recomputes both affine
coefficients `G` and `B` from the row data, checks both inclusive
endpoints `lo` and `hi`, and derives the length bounds from the latter.

## Lean

From this directory run

```sh
./check_lean.sh
```

The script uses the project's pinned toolchain and the local Wilf library.
These four standalone files document steps of the computer-assisted
argument. The main Lean build is independent of them.

* [Small.lean](Small.lean) specializes the existing result to
  $e=6$, $m\le18$.
* [Ranked.lean](../r39/Ranked.lean) checks the abstract ranking lemma.
* [Box.lean](../r45/Box.lean) checks five lemmas on subwords, the
  product estimate, the cap and the final implication.
* [Split.lean](Split.lean) checks six lemmas on the weight bounds,
  the filtered injection and the endpoint implication.

The [main library](../../STATUS.md) additionally checks the profile
restrictions, relabeling and short sumset estimate. The Python verifier
also applies the round 45 prices to the extra intervals 161–163 and
267–304 in the formal reduction. It recomputes all length bounds
and local comparisons for those intervals. The [packet decoder](../../Wilf/Six/Charge/Packet.lean) now supplies
concrete Lean plans. Their [global inequalities](../../Wilf/Six/Charge/Normalization.lean)
are kernel-checked. All records passed the [Lean evaluator](lean-evaluation.log).
[Complete.lean](../../Wilf/Six/Charge/Complete.lean) proves the full
comparison in Lean using 4,544 kernel reductions and a uniform bound
for the start of the constant price schedule.

## Optional search

[find.py](find.py) uses [the earlier LP model](../r38/search.py),
NumPy and SciPy to propose certificates. Its output goes into a separate
trial directory. The proof only depends on the checked integers.
For example, from this directory run

```sh
OPENBLAS_NUM_THREADS=1 python3 -B find.py 6 146 167 178
```

With NumPy 1.26.4 and SciPy 1.13.0 these four files reproduced the
stored certificates byte for byte. Solver versions may select
different valid multipliers.
