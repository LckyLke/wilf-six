# A subword bound and two remaining support sizes in dimension six

19 December 2026. Computer-assisted proof draft, pending independent
review. This uses the rank argument from [round 39](../r39/RANK.md).
It does not depend on the analytic draft of round 44.

Use a numerical semigroup of embedding dimension $e=n+1$, multiplicity
$m$, conductor $c$, $L=|S\cap[0,c)|$ and $W=eL-c$. Take the least
semigroup element in each class modulo $m$ and choose its canonical
factorization by minimum length and a fixed additive lexicographic
tie break. These words $T$ are closed under taking subwords, contain
the empty word and all $n$ generators other than $m$, and have
distinct residues. Write $p$ for the **largest number of distinct
letters in any one canonical word**. A repeated occurrence does
not increase $p$.

**Claim.** For $e=6$, a counterexample must satisfy one of
$$
       \boxed{\quad p=3,\quad 19\le m\le160
               \qquad\text{or}\qquad
               p=4,\quad 19\le m\le266.\quad}
$$
Neither interval is asserted to be filled by possible examples.
The case $m\le18$ is covered by
[Wilf for $m\le3e$](../../Wilf/ThreeE.lean),
theorem wilf_of_mult_le_three_mul. The case $m\ge299$ uses
[the earlier integer certificate](../r39/RANK.md#3-integer-certificates).
Only the intervening range $19\le m\le298$ needs the new comparisons.

## 1. Complementary subwords in every dimension

For a word $z$ of weight $w(z)$ put
$$
 B_z=\prod_i(1+z_i),\qquad \lambda_z=\left\lfloor
             (c+m-1-w(z))/m\right\rfloor.
$$
The $\lambda_z$ sum to $L$ by counting in each residue. For every
subword $x\le z$ the complement $z-x$ is canonical and
$$
 m(\lambda_x+\lambda_{z-x})\ge2c-w(z)\ge c-m+1.
$$
The first bound uses $w(x)+m\lambda_x\ge c$ for each word.
The second uses $\max_T w=c+m-1$. The complement is an involution,
so summing over **all** subwords gives
$$
                  B_z(c-m+1)\le 2mL.                                \tag{1}
$$
A self-complement is counted twice on the left of the paired
inequality, as required for the factor two. No freeness or
assumption on the number of repeated letters is used.

Let $y$ have length $\ell$, support size $s\ge1$ and at least $h$
further legal steps. There is a word $z$ extending $y$ with length
$a=\ell+h$. Since $s$ coordinates of $z$ must stay positive,
$$
 B_z\ge D_s(a):=2^{s-1}(a-s+2).
$$
Indeed, transfer occurrences from coordinates outside these $s$
to the first of them using $(u+1)(v+1)\ge u+v+1$. Then concentrate
all excess occurrences on one of the $s$ coordinates, using
$(u+1)(v+1)\ge2(u+v)$ for $u,v\ge1$.

Assume $W<0$ and $m\le M$. Set $q=\max(1,a-1)$. Since
$am\le w(z)\le c+m-1$ and $c\ge m$ for $m>1$, we have $qm\le c$.
Consequently $q(c-m)\ge(q-1)c$. Multiplying (1) by $e$ and using
$eL<c$ gives the necessary restriction
$$
                 eD_s(a)(q-1)<2Mq.                                 \tag{2}
$$
Also $a<m$ since every prefix of $z$ is a distinct member of $T$.
At $e=6,M=298$ the largest possible $a$ allowed by (2), for
$s=1,2,3,4,5$, is respectively $99,50,26,15,9$.
The checker computes these limits by integer comparisons for
$s\le a\le297$. This argument limits only putative counterexamples.

## 2. Conditions from the largest support

Use the notation of [round 39, §§1–3](../r39/RANK.md).
For every nonempty $y$ record its support size $s$, length $\ell$,
the number $t$ of missing occupied directions and $r$ of missing
absent directions, the sum $d$ of exponents on missing directions,
and $h=\min(5,H_y)$ for the maximum remaining length $H_y$.
Put $k=t+r$ and $b=k+d$. Thus $h=0$ exactly when $k=n$.
We may impose $s\le p$ and $r=n-s$ at $s=p$, as no new letter
can extend a word already using $p$ distinct letters.

Choose a word of support $p$ and keep one occurrence of each
letter. Each $i$-subset of these letters gives a distinct word
of length $i$ with at least $p-i$ legal absent directions and
a continuation of length $p-i$. Thus for $1\le i\le p$ the row
called cube with index $i$ has lower bound
$$
 \sum_{y\ne0}[s=\ell=i,\ r\le n-p,\ h\ge\min(5,p-i)]
                          \ge\binom pi.                            \tag{3}
$$

For $p=2$ use also the graph on the five letters in which distinct
letters are adjacent if their pair belongs to $T$. Let $u$ count
vertices adjacent to all four others, and $a_2$ count edges. These
are sums of $[\ell=1,r=0]$ and $[\ell=s=2]$, respectively. At
a word of length one, $r$ counts its nonneighbors other than itself.
The cases used in the certificates have the following bounds.

| Case | Condition | Other bounds |
|---|---|---|
| 1 | $u\le1$ | $a_2\le8$ |
| 2 | $u=2$ | $7\le a_2\le8$, every singleton has $r\le2$ |
| 3 | $u\ge3$ | $a_2\ge9$, every singleton has $r\le1$ |

With at most one absent edge there are at least three universal
vertices. With two universal vertices all seven pairs touching
them are present. With three, all nine pairs touching them are
present. Nonuniversal vertices are adjacent to every universal
vertex. These observations prove the table. The rows umin and
pmin are lower bounds on the counts, umax and pmax use their
negatives, and deg is minus the indicator of a violating singleton
with lower bound zero.

## 3. Integer comparison

Use the proof of (C) and the original rows in
[round 39, §3](../r39/RANK.md#3-integer-certificates). Put
$U=10^6$, $D=2U^2$, and write $X_j$ for integer tangent data.
The rearrangement estimate for $W$ and the tangent bound on the
squared counts of $b\ge j$ give
$$
 D(W+1)\ge U^2-(n-1)mU^2-m\sum_j X_j^2
       +\sum_{y\ne0}\left(Dhb+2U\sum_{j=1}^{\min(b,|X|)}X_j\right).
$$
For each certificate the [integer checker](check.py) verifies
that the parenthesized expression dominates $\sum_F z_F F(y)$.
It checks multipliers, including the signs on all inequalities.
The input profiles range over $s\le\ell$, $0\le h\le5$,
$\ell+h$ within the limit of Section 1, $0\le t\le s$,
$0\le r\le n-s$, with the restrictions of Section 2, and
$t\le d\le\ell-s+t$, imposing $d=0$ if $t=0$ and $d=\ell$
if $t=s$. The height is capped, and (2) uses only $h$ steps.
Every possible length is checked explicitly. The index $K=15$
only specifies which edge rows are used.

Let $z$ be the mass multiplier. The mass row sums to $m-1$.
Let $R$ be the sum of all other multipliers times their right hand
sides, including (3) and the applicable graph rows. We get
$$
 D(W+1)\ge Gm-B,\qquad
 G=z-(n-1)U^2-\sum_j X_j^2,\qquad B=z-U^2-R.
$$
The checker verifies $Gm-B>0$ at both endpoints of each interval
in the following table. By linearity this proves positivity on
the entire interval. Since $W$ is integral this contradicts $W<0$.

| Maximum support | Multiplicities in this calculation | Integer data |
|---|---|---|
| 1 | 19–298 | [one](s1.json) |
| 2 | 19–298 | [case 1](s2-1.json), [case 2](s2-2.json), [case 3](s2-3.json) |
| 3 | 161–298 | [three](s3.json) |
| 4 | 267–298 | [four](s4.json) |
| 5 | 19–298 | [five](s5.json) |

This proves the claim given the earlier results. The
[verification notes](../r46/CHECKS.md) describe the checks and limitations.
The method leaves a specific next case. For $p=4$, one can record
how many distinct squarefree quadruples are present. If there are
$a_4$ of them, exactly $\binom{a_4}{2}$ squarefree triples have
$r=0$. Each pair of quadruples intersects in such a triple and
each such triple has exactly two quadruple extensions. This is
additional information beyond (3). No sufficiency claim for this
extra condition is made.
