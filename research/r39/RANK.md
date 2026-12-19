# Ordered shifts and a single certificate per alphabet

19 December 2026. Computer-assisted proof draft. The order lemma is
[checked in Lean](Ranked.lean). The finite comparisons use an
[independent integer checker](check.py). The passage from semigroups
to the rows and combination of the bounds are given in writing.

Use the [Apéry notation](PROOF.md). For each $y\in T$ write $s_y$ for
its support size and $\ell_y$ for its length. Put $D(y)=\{i:y+i\notin T\}$
and $k_y=|D(y)|$. For this document use the following local statistics
in place of the family counts of PROOF.md.
$$
 t_y=\#\{i\in D(y):y_i>0\},\quad r_y=k_y-t_y,\quad
 d_y=\sum_{i\in D(y)}y_i,\quad b_y=k_y+d_y,\quad h_y=\min(H_y,J).
$$

## 1. The ranked shift inequality

For every positive integer $a$,
$$
 \boxed{\quad\sum_{y\in T}
   \big((n-s_y)[k_y<a]+r_y[k_y=a]\big)
       \le\sum_{x\in T}\min(a,k_x).\quad} \tag{R}
$$
This extends the first-shift count of round 27
to every rank. There is also a version with general words for steps.

In detail, let $V$ be **any finite set of nonzero words**. Define
$D_V(y)=\{v\in V:y+v\notin T\}$. Mark $(y,v)$ when $v\in V$ and
$y$ and $v$ have disjoint support. Then
$$
 \#\{(y,v)\text{ marked}: |D_V(y)\setminus\{v\}|<a\}
          \le\sum_{x\in T}\min(a,|D_V(x)|). \tag{R*}
$$
Group marks by the residue of $y-v$. For a group of residue $x$ write
$y_v$ for the representative of $x+w(v)$ modulo $m$, identifying
residues and their representatives when convenient. At most one mark
uses each direction. Every marked $v$ belongs to $D_V(x)$ because
$x+v$, if canonical, would have to be $y_v$.

Order the marks by the cost of the signed vector $y_v-v$.
Use the lexicographic cost $(w(z),\ell(z),z)$ on integer vectors,
taking $\ell$ to be the sum of coordinates even for signed vectors.
This order respects translation. The negative part of $y_v-v$
recovers $v$, so there are no ties. If $u$ comes before $v$, then
$y_u+v$ is cheaper than $y_v+u$ in the same residue. Therefore
$u\in D_V(y_v)\setminus\{v\}$. At most the first $a$ marks qualify.
This proves (R*). With unit directions the qualifying count per
word is $(n-s)[k<a]+r[k=a]$, giving (R).

More generally each coordinate may have one positive stride $q_i$.
Use $V=\{q_i e_i\}$ and eligibility $y_i<q_i$. The negative part
still determines the direction and the same proof works. The
[Lean lemma](Ranked.lean) is stated for an arbitrary finite abelian
group with costs in a linearly ordered additive group. Its hypotheses
are minimality under addition, strict improvement for marked steps,
and separation of marked signed costs, as justified above.

## 2. Two lower bounds on W

For a list $b$ indexed by $T$ let
$\mathcal G(b)=\sum_{\{y,z\}\subseteq T}|b_y-b_z|$, counting each
unordered pair once, and let $C_H=\sum_y b_y H_y$. One has
$$
 2m W\ge 2m C_H+m(m-1)-\mathcal G(b). \tag{A}
$$
Indeed, collecting the position terms of (2) in
[the main draft](PROOF.md) gives
$W=\sum b_y\lambda_y+\sum_y(n+1-b_y)\tau_y/m$.
On each coordinate line the top contributes the number of words on
the line in that direction, hence $\sum b_y=nm$. For arbitrary
coefficients $c_y$ the smallest scalar product with the permutation
$\tau$ is $((m-1)\sum c_y-\mathcal G(c))/2$, by ordering the
coefficients in decreasing order. Apply this to $c_y=n+1-b_y$.

There is a second bound which retains the addition law at pairs.
Set $N=\#\{y:\ell_y\ge3\}$ and $b'_y=n+2$ at length zero or one,
$b'_y=b_y$ otherwise. Then
$$
 2m W\ge 2m C_H+N(N-1)-\mathcal G(b'). \tag{B}
$$
To see this put $T_y=\tau_y/m$, $\alpha=T_0$, and
$P_y=\{T_y+\alpha\}$, with braces denoting fractional part.
For each pair $z=i+j$, $T_i+T_j\ge P_z$.
Use the position identity before collecting predecessor coefficients.
The terms involving lengths zero through two, excluding outgoing
edges from pairs, give at least
$$
 (n+1)\alpha+\sum_{\ell=2}(P_y-T_y)
      \ge \sum_{\ell\ge3}(T_y-P_y).
$$
Here $P$ is a permutation of the same grid, and $P_y-T_y\le\alpha$
at the $n+1$ words of length zero or one. Recombining all remaining
coefficients gives
$$
 W\ge C_H+\sum_y(n+2-b'_y)T_y-\sum_{\ell\ge3}P_y .
$$
The sum of the coefficients $n+2-b'_y$ is $2N$, since each word
of length $\ell\ge3$ contributes incoming weight $\ell$ and a
subtraction of $\ell-2$. Apply the preceding rearrangement and
$\sum_{\ell\ge3}P_y\le N-N(N+1)/(2m)$ to get (B).
For $S=\langle19,39,41,50,52,53\rangle$ the right sides of (A)
and (B) are $-8$ and $152$ respectively. The actual $W$ is $32$.

A sufficient target for a general proof is therefore
$$
 \min\big(\mathcal G(b)-m(m-1),\ \mathcal G(b')-N(N-1)\big)
          <2m(1+C_H). \tag{T}
$$
The strict inequality would give $W>-1$, and $W$ is an integer.
The test log records 78,736 evaluations with repetitions.
The right hand side of (A) was negative 19 times, that of (B) five
times. They were never both negative. This is evidence for further
investigation. We have no proof of (T), and a failure of (T) would
only rule out this sufficient condition. In particular, testing a
single lift of a residue set does not explore all Apéry sets on it.

## 3. Integer certificates

Only (A) is needed here. Count all nonempty words, and suppress
the subscript $y$. For $N_j=\#\{y:b_y\ge j\}$ one has
$\mathcal G(b)=\sum_{j\ge1} N_j(m-N_j)$. Use $\sum N_j=nm$
and $H\ge h$. Applying $N_j^2\ge 2m x_j N_j-m^2x_j^2$ for the first
$P$ levels, and discarding the remaining squares, gives
$$
 W+1\ge \frac12 -\frac{(n-1)m}2-\frac m2\sum_{j=1}^P x_j^2
       +\sum_{y\ne0}\left(hb+\sum_{j=1}^{\min(b,P)}x_j\right). \tag{C}
$$
The exact first moment removes the rounding term of
[the earlier certificate](../r29/HIGHER.md).

Use the equality rows **mass**, **one**, **axes**, $L_i,P_i,E_{iq},U_{iq}$
and the lower-bound rows $Z_{ij},E_{iqj},U_{iqj}$, **step** and **hall**
from [round 29](../r29/HIGHER.md), including the explanations in
[sections 2.1–2.3](../r29/PROOF.md). All lengths $q$ of sources in
an edge row satisfy $1\le q\le K-2$. Add **shift** for $a=1$ and
**order** for $2\le a<n$ with row
$$
 \min(a,k)-(n-s)[k<a]-r[k=a].
$$
By (R) the sum of each such row is at least $n$ after removing zero.

These further rows have sum at least zero. Every edge increases $k$
weakly. Its uncapped height drops by at least one.

* **rise** at $q,j$, $2\le j\le J$, is
  $s[\ell=q+1,h\ge j-1]-[\ell=q,h\ge j]$.
  Each such source has a successor of the indicated height and a
  target has $s$ incoming edges.
* **ord** at $q,a$ is
  $(n-k)[\ell=q,k<a]-s[\ell=q+1,k<a]$.
  Every predecessor of a counted target has $k<a$.

For a target support size $i$ and length $q+1$ put
$A=[\ell=q+1,s=i,k\le a,h\ge j]$ for $0\le j<J$,
$S=[\ell=q,s=i,k\le a,h\ge j+1]$ and
$F=[\ell=q,s=i-1,k\le a,h\ge j+1]$.
Every incoming edge of a counted target starts at one of these sources.
This gives three more rows with nonnegative sums.

| Row | Expression | Count |
|---|---|---|
| Do | $(s-t)S+(n-s-r)F-iA$ | All incoming edges |
| D | $(\ell-d)S-(q+1-i)A$ | Exponent before addition, zero for new letters |
| Eo | $(n-s-r)F-(2i-q-1)A$ | New letters, at least $2i-q-1$ singleton coordinates |

The last row uses $i\ge2$. The new-letter coefficient in D vanishes
because that exponent was zero. In Eo the lower bound follows by
assigning at least two occurrences to every nonsingleton coordinate.

Write $U_0=10^6$, $D_0=2U_0^2$, $x_j=X_j/U_0$. Each JSON file gives
integer multipliers $z_F$, nonnegative on lower-bound rows.
The [checker](check.py) verifies
$$
 \sum_F z_F F(y)\le D_0 h b+2U_0\sum_{j=1}^{\min(b,P)}X_j . \tag{D}
$$
It iterates over every possible profile with $1\le s\le n$,
$s\le\ell\le K$, $0\le t\le s$, $0\le r\le n-s$, $0\le h\le J$,
$h=0$ exactly when $k=n$, and all feasible $d$ between $t$ and
$\ell-s+t$, with $d=0$ if $t=0$ and $d=\ell$ if $t=s$.
At length $K$ all edge rows have disappeared. For each profile it
also checks the change under $\ell\mapsto\ell+1$ and
$d\mapsto d+\delta$ for $\delta\in\{0,1\}$ compatible with $t$.
The change on the left is constant for fixed $s,h,t,r,\delta$
and at most $D_0 h\delta$. The $X_j$ are nonnegative. Every longer
profile can be reached by these steps since extra occurrences lie in
either a missing or a legal occupied coordinate. This proves (D)
at unlimited lengths.

With **shift** also denoted by $\mathrm{order}_1$, put
$$
 \begin{aligned}
 R&=n\left(z_{\rm one}+z_{\rm axes}+\sum_{a=1}^{n-1}z_{{\rm order}_a}\right)
              -2n(n-1)z_{\rm hall},\\
 G&=z_{\rm mass}-(n-1)U_0^2-\sum_j X_j^2,\qquad
 B=z_{\rm mass}-U_0^2-R .
 \end{aligned}
$$
Summing (D) in (C) yields $D_0(W+1)\ge Gm-B$.
Each $G$ is positive. As $W$ is integral, $Gm>B$ proves $W\ge0$
and $Gm>B+D_0$ proves $W>0$.

| $e$ | $K$ | Profiles | Increments | $W\ge0$ from $m=$ | $W>0$ from $m=$ | Data |
|---:|---:|---:|---:|---:|---:|---|
| 5 | 22 | 12,287 | 2,084 | 53 | 56 | n4.json |
| 6 | 30 | 42,980 | 5,630 | 299 | 303 | [n5.json](n5.json) |
| 7 | 32 | 81,927 | 10,336 | 2,924 | 2,927 | n6.json |
| 8 | 34 | 142,912 | 17,332 | 52,474 | 52,478 | n7.json |

The $e=5$ row tests the same method. The existing [full Lean proof
for $e\le5$](../../Wilf/WilfFiveAll.lean) already
handles all multiplicities. Each row here uses one set of prices,
without separating the possible families of squarefree words.
Run **python3 -B check.py** in this directory to reproduce the
exact log. The optional search uses SciPy
and [the previous model](../r38/search.py). The proof does not use
floating point output.
