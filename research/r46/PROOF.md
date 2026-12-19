# Wilf's inequality in embedding dimension six

19 December 2026. Computer-assisted proof draft, pending independent
review. The finite comparisons use integer arithmetic. See the
[verification notes](../r46/CHECKS.md) for the scope of the Lean proofs.

**Claim.** Let $S$ be a numerical semigroup of embedding dimension six,
with conductor $c$ and multiplicity $m$. Put $L=|S\cap[0,c)|$. Then
$$
                         c\le 6L .
$$

The previous [reduction](../r45/PROOF.md) left two ranges. Here we
keep track of **which** letters can be added to each word, including
the direction of each incoming edge. We also distinguish generators
whose $p$-fold multiple is below the conductor, where $p$ is the
maximum support size. This gives a stronger bound for the contribution
of some words even when they have no legal extension. A separate
sumset calculation controls very short words.

## 1. Canonical words and the ranges to check

Write the minimal generators as $m,g_1,\ldots,g_5$. A word $y$ is a
vector in $\mathbb N^5$ with weight $w(y)=\sum_i g_i y_i$, length
$\ell=\sum_i y_i$, support $X=\{i:y_i>0\}$ and $s=|X|$. Write $y+i$
for adding the $i$-th unit vector. For each residue modulo $m$ choose
its least representative in $S$. This representative uses no $m$.
Choose its least factorization in order of length and then lexicographic
order. Equivalently minimize $(w(y),\ell(y),y)$ lexicographically in
each residue. This order respects translation, so the resulting set $T$
is closed under deletion. It contains zero and the five single letters,
has size $m$ and has distinct residues.

The maximum weight in $T$ is $M=c+m-1$, by the last gap $c-1$. Put
$$
 M-w(y)=m\lambda_y+\rho_y,\qquad 0\le \rho_y<m .
$$
The $\rho_y$ form a permutation of the residue grid. Also $w(y)+m\lambda_y$
is the first element in the residue at or above $c$, so $\sum_T\lambda_y=L$.
Put $W=6L-c$ and $p=\max_{y\in T}s_y$.

We use the following earlier results. The [combined checker](verify.py)
reruns all the earlier integer comparisons used in this table.

| Range | Result used |
|---|---|
| $m\le18$ | $m\le3e$ in [ThreeE](../../Wilf/ThreeE.lean), specialized in [Small.lean](Small.lean) |
| $m\ge299$ | [Round 39, §3](../r39/RANK.md), the $n=5$ certificate, including the check for unbounded lengths |
| $19\le m\le298,\ p=1,2,5$ | [Round 45, §§2–3](../r45/PROOF.md), including the three graph cases for $p=2$ |
| $161\le m\le298,\ p=3$ or $267\le m\le298,\ p=4$ | [Round 45, §3](../r45/PROOF.md) |

It remains to exclude $W<0$ for
$$
         (p=3,\ 19\le m\le160)\qquad\text{and}\qquad
         (p=4,\ 19\le m\le266).
$$

For each $y\in T$ let $D_y=\{i:y+i\notin T\}$, $k=|D_y|$,
$t=|X\cap D_y|$, $r=k-t$, $d=\sum_{i\in D_y}y_i$ and $b=k+d$.
Let $H_y$ be the maximum number of further legal steps from $y$.
Then $\lambda_y\ge H_y$ since each step costs at least $m$. In a
certificate let $h=\min(J,H_y)$. Along a legal edge $y\to z$,
$D_y\subseteq D_z$ and $H_y\ge 1+H_z$.

## 2. Two bounds from the actual generator weights

For fixed $p$ let
$$
             A=\{i:p g_i\le c-1\}, \qquad B=\{1,\ldots,5\}\setminus A .
$$
A certificate may leave this split unused. When it uses the split,
we have the following facts.

* For a nonempty word supported in $A$ with $\ell\le p$,
  $p\,w(y)\le\ell(c-1)$ and $pm\le c-1$. Hence
  $w(y)+(p-\ell)m\le c-1$. This gives
  $\lambda_y\ge p+1-\ell$.
* Any $p$ occurrences from $B$, including repetitions, have total
  weight strictly above $c-1$. An additional occurrence would give
  weight greater than $M$. A canonical word containing at least
  $p$ occurrences from $B$ therefore has length $p$ and is terminal.
  A word of length at least $p$ with at least $p-1$ such occurrences
  cannot have a legal addition from $B$.

Write $\widehat h=\max(h,p+1-\ell)$ on nonempty words supported
in $A$ when the split is used, and $\widehat h=h$ otherwise.
We have $\widehat h\le\lambda_y$. All edge and height rows continue
to use $h$. The change to $\widehat h$ affects only the cost.
See [Split.lean](Split.lean) for the arithmetic of both bounds.

### A short sumset calculation

Let $E=\{0,g_1,\ldots,g_5\}\bmod m$, of size six. Every word of
length at most three has its residue in $3E=E+E+E$, using zero
for padding. The following two bounds suffice.
$$
 m\ge41\ \Longrightarrow\ |3E|<m,\qquad
 41\le m\le56\ \Longrightarrow\ |3E|\le48 . \tag{1}
$$
For $m>56$ use $\binom{8}{3}=56$ multisets of three letters from
six. For $41\le m\le56$, [short.py](short.py) verifies both
bounds by enumeration, with the following normalization.

Choose distinct elements with minimum $d=\gcd(x-y,m)$ over all
pairs. Translate one to zero and multiply by a unit to send the
other to $d$. Such a unit exists because $(x-y)/d$ is invertible
modulo $m/d$. Lift its inverse, imposing residue one at each prime
dividing $m$ that does not divide $m/d$, by the Chinese remainder
theorem. Both transformations preserve the size of $3E$ and all
pairwise gcds. Every circular gap in the ordered set has length
at least $d$, so $6d\le m$. The other four entries lie in
$\{d+1,\ldots,m-1\}$, each with gcd at least $d$ for its differences
from zero and $d$. The program enumerates all such choices, allowing
extra choices by ignoring the last six pair restrictions. Starting
with the bit set for $E$, two rounds of taking the union of its
translates by $E$ give exactly $3E$.

In particular, when $p=3$ and $A$ is empty, every canonical word
has length at most three, which excludes $m\ge41$. In one more
comparison at $44\le m\le56$ we use
$$
             \sum_{y\ne0}-[\ell_y\le3]\ \ge -47
                   \qquad\text{(row short).}
$$
Zero has already used one of the at most 48 residues.

## 3. From Wilf's inequality to local costs

Here is the calculation of [round 39](../r39/RANK.md) with the
improvement from Section 2. On each coordinate line, the top is
counted once per position of that line in the sum with multiplier
$b$. Reversing the line shows that the sum of the weight differences
from the top equals the sum of $g_i y_i$ along the line. Summing
over the five directions gives
$$
 \sum_T b=5m,\qquad
 \sum_T b(M-w(y))=6\sum_T(M-w(y))-mM=mW+2m(m-1).
$$
For $N_j=\#\{y:b_y\ge j\}$, the sum of $\rho_y$ on that set is at
least $N_j(N_j-1)/2$. Since $\sum_j N_j=5m$, it follows that
$$
 W+1\ge \tfrac12-2m+\sum_{y\ne0} b\widehat h
                        +\frac{1}{2m}\sum_{j\ge1} N_j^2 .
$$
The empty word has $b=0$. Choose $U=10^6$, $D=2U^2$, and a finite
list of nonnegative integers $X_j$ (unrelated to the support $X$).
Use $(UN_j-mX_j)^2\ge0$ for these indices and drop the other
nonnegative squares. Then
$$
 \begin{split}
 D(W+1)&\ge U^2-4mU^2-m\sum_j X_j^2+\sum_{y\ne0} C(y),\\
 C(y)&=D b\widehat h+2U\sum_{j=1}^{\min(b,\,\#\text{indices})}X_j .
 \end{split} \tag{2}
$$

Each comparison specifies rows $F$ with sums over nonempty words
equal to or bounded below by constants $c_F$. Its integer multipliers
$z_F$ are nonnegative for lower bounds. The row mass is the constant
one and sums to $m-1$. Let $z$ be its multiplier and let
$R=\sum_{F\ne\mathrm{mass}}z_Fc_F$. It suffices to check
$$
 C(y)\ge\sum_F z_F F(y),\qquad
 Gm-B_0>0,\quad G=z-4U^2-\sum_jX_j^2,\quad B_0=z-U^2-R . \tag{3}
$$
Indeed, (2) then gives $D(W+1)\ge Gm-B_0>0$. Integrality gives
$W\ge0$. For an interval it suffices to check the second inequality
at both endpoints, regardless of the sign of $G$. This final
implication is also proved in [Split.lean](Split.lean).


## 4. Rows with labeled letters

The support family $\mathcal F$ consists of the nonempty $X$ that
occur in $T$. Such an $X$ occurs precisely when its squarefree
word occurs. Let $F_y$ be the set of legal letters absent from $X$,
and $O_y$ the missing letters in $X$. Together $X,F_y,O_y$
determine all legal directions. The original size-based rows of
[round 39, §§1–3](../r39/RANK.md) are used unchanged in
[basic.py](basic.py). We give all additional rows below.
Rows indexed by a support vanish off that support unless a source
or target is specified.

### Lines and heights

Fix a nonempty support $Z\in\mathcal F$.

* **face** counts $X=Z,\ \ell=|Z|$. Its sum is one.
* **line** for $|Z|\ge2$ counts additions of fresh letters giving
  support $Z$, minus $t[X=Z]$. Its sum is zero. Each such addition
  starts the positive portion of a coordinate line. The top has
  support $Z$ and that direction missing. Conversely each such top
  gives a unique start, with nonempty predecessor.
* **pos** is $[X=Z](s-d)$ and sums to zero. On each positive portion
  the number of positions equals the exponent at the top. All
  positive positions of the line have the same support.
* **height** for $1\le j<J$ is
  $[X=Z](s[h\ge j]-\ell[h=j])$ and sums to at least zero. The words
  of exact height $j$ are pairwise incomparable. For each such word
  count the positive positions up to it along each occupied direction.
  They have support $Z$ and height at least $j$. For any one direction
  no position is counted twice.

### Incoming edges with a fixed label

For $q\ge1$ and $i\in Z$ put
$$
 U_{Zqi}(y)=[\ell=q,\ i\notin D_y,\ X\cup\{i\}=Z],\qquad
 V_{Zq}(y)=[\ell=q+1,\ X=Z].
$$
Addition of $i$ bijects the sources $U=1$ with the targets $V=1$.
For the reverse map, deletion of $i$ is always possible and the
predecessor is nonempty. This works whether $i$ is new or repeated.
For the selected values of $j<J$ and $a$ the rows are

| Row | Function | Sum |
|---|---|---|
| p | $U-V$ | $0$ |
| ph | $U[h\ge j+1]-V[h\ge j]$ | $\ge0$ |
| pk | $U[k\le a]-V[k\le a]$ | $\ge0$ |

The inequalities follow by sending a counted target back to its
unique predecessor and using the monotonicity of $H$ and $D_y$.
In particular ph uses a lower threshold at the target, which remains
valid after capping the height. The filtered injection is formalized
in [Split.lean](Split.lean).

The **in** row sums the first row over $i\in Z$. The **order**
row sums it with both indicators restricted to $k<a$, giving a
nonnegative lower bound. The **old** row assigns each source edge
the exponent of $i$ before addition. This gives
$$
 [X=Z,\ell=q](\ell-d)-V_{Zq}(q+1-|Z|).
$$
Indeed, a new letter contributes zero and the total entering a
target $z$ is $\sum_{i\in Z}(z_i-1)=q+1-|Z|$. Its sum is zero.

### Restrictions to a subset of directions

For a pair $I=\{i,j\}$ the **plane** row is
$2[X\cap I=\varnothing]-[I\subseteq D_y]$ with lower bound $-2$.
To see this include zero and fix the other coordinates. Each nonempty
two-dimensional slice is a downset. Its number of maximal elements
is one plus the number of outside points with both predecessors
inside, by counting strict drops in the nonempty row lengths.
Every such outside point has a canonical residue representative
avoiding $i,j$. Otherwise deleting an occupied one of these letters
on both sides would identify two canonical predecessors and force
the outside point to equal its representative. These representatives
are distinct over all slices, by comparing the predecessors in
direction $i$. There is one word avoiding $i,j$ per nonempty slice.
Removing zero gives the stated bound.

For $I\subseteq\{1,\ldots,5\}$, put $k_I=|I\cap D_y|$.
For $1\le a<|I|$ the **rank** row is
$$
 \min(a,k_I)-|I\setminus X|[k_I<a]
              -|(I\cap D_y)\setminus X|[k_I=a].
$$
Its sum is at least $|I|$. For completeness, include zero and mark
$(y,i)$ for $i\in I\setminus X$. Group the marks by the residue
of $w(y)-g_i$, whose representative we denote by $x$. Then
$i\in D_x$, since $x+i$ could not equal $y$. Each direction appears
at most once in a group. Order the marks by the lexicographic cost
of the signed vector $y-e_i$. Its negative coordinate recovers
$i$, so ties are impossible. If $(z,j)$ precedes $(y,i)$, then
$z+e_i$ is cheaper than $y+e_j$ in the same residue. Thus $j\in D_y$.
At most the first $a$ marks qualify for
$|(I\cap D_y)\setminus\{i\}|<a$. The two subtracted terms count
exactly the qualifying marks at $y$. Each group has at most
$\min(a,|D_x\cap I|)$ qualifying marks. Removing zero gives the
bound. This is the restricted form of [the ranked shift lemma](../r39/RANK.md).

## 5. Finiteness and exhaustive comparison

Suppose $W<0$ and fix an upper endpoint $u$ for $m$.
A word of length $\ell$ and support size $s$ extends to a word
$z$ of length $v=\ell+h$. All prefixes are distinct, so $v<m$.
There are at least $2^{s-1}(v-s+2)$ subwords of $z$, by concentrating
all excess occurrences on one of the $s$ original letters. Pair
each subword with its complement in $z$. Their $\lambda$ values
sum to at least $(c-m+1)/m$ because both lifted weights are at
least $c$ and $w(z)\le M$. Thus for $q=\max(1,v-1)$, using $qm\le c$
and $6L<c$ gives the necessary restriction of [round 45, §1](../r45/PROOF.md)
$$
             6\cdot 2^{s-1}(v-s+2)(q-1)<2u q .
$$
For each $s$ the checker takes the largest allowed $v$ with $s\le v<u$.
It includes every $\ell+h$ up to that length. The parameter $K$ only
specifies the edge rows. It never truncates the length in this check.

The [integer checker](check.py) uses a five-bit mask for each set.
For each nonempty support $X$ it considers all subsets $O_y\subseteq X$
and all $F_y\subseteq\{i\notin X:X\cup\{i\}\in\mathcal F\}$. At $\ell=s$
the fresh set is exactly this last set, and $H_y$ is at least the largest
$|Z|-s$ for $Z\supseteq X$ in $\mathcal F$. It uses $0\le h\le J$,
with $h=0$ exactly when $k=5$. The number of large occurrences is
at least $|X\cap B|$ and equals $\ell$ when $X\subseteq B$.
These lower bounds suffice for the exclusions of Section 2.
For each profile it minimizes the local difference in (3) over every
integer $t\le d\le\ell-s+t$, imposing $d=0$ if $t=0$ and $d=\ell$
if $t=s$. This includes every possible sum of missing exponents.

Each labeled multiplier is applied to the sum of its row over
the distinct images under permutations preserving $\mathcal F$
and, when specified, $A$. For a labeled edge we permute $(Z,i)$
jointly. The resulting local price is invariant under the group.
Thus one can minimize first $X$, then $F_y$ under the stabilizer
of $X$, then $O_y$ under the stabilizer of both. This reduction
does not require equal generator weights. The program checks
multiplier signs, the local differences and both endpoint comparisons
in (3) in integer arithmetic.

The [coverage check](verify.py) independently starts with all five
singletons, selects every subset of the ten pairs, then every subset
of eligible triples and finally every subset of eligible quadruples.
A face is eligible precisely when all its immediate subfaces have
been chosen. Keeping at least one triple and omitting the five-face
enumerates exactly the two support sizes in question. The checker
compares this set with the disjoint union of the permutation orbits
of the supplied families. For each representative it starts with
the whole required interval for **each of the 32 choices** of $A$.
An unsplit certificate covers every choice. A split certificate covers
its stated choice and its images under the family automorphisms.
The first consequence of (1) covers the indicated empty-$A$ cases.

| $p$ | Labeled families | Permutation classes | Certificates | Multiplicities covered |
|---:|---:|---:|---:|---:|
| 3 | 5,188 | 117 | 388 | 19–160 |
| 4 | 681 | 28 | 178 | 19–266 |

The [log](check.log) records all 566 checks on 11,322,755 profiles
after symmetry reduction and minimization over $d$. Every local
difference is nonnegative, every endpoint test is strict and the
coverage check leaves no missing case. This contradicts $W<0$ in
both remaining ranges. With the earlier results in Section 1 this
gives the claimed inequality in embedding dimension six.
