# The same count for six, seven and eight generators

19 December 2026. Supplement to the [five-generator argument](PROOF.md).
Computer-assisted proof draft, pending independent review.

For embedding dimension $e=n+1$ put $W=e|S\cap[0,c)|-c$.
The following sufficient multiplicities follow by using a single
linear combination for each $n$. There is no case split according
to squarefree words in this supplement.

| $e$ | $W\ge0$ for $m$ at least | $W>0$ for $m$ at least | data |
|---:|---:|---:|---|
| 6 | 1,194 | 1,198 | n5.json |
| 7 | 16,360 | 16,363 | n6.json |
| 8 | 286,214 | 286,218 | n7.json |

## 1. Relations in $n$ coordinates

Use the construction of the main proof with $n$ coordinates instead
of four. The empty word still contributes nothing. Let $J=5$ be the
height cap and $h=\min(H,J)$. Write $P$ for the number of slopes,
$D=200\,000\,000$, and $x_j=X_j/10\,000$. Reversing the coordinate
lines gives $\sum b_y(M-w(y))=(n+1)\sum(M-w(y))-mM$. Applying the
same square inequality to $P$ sets of residues gives
$$
 W\ge\sum_{y\ne0}\left(h_y b_y+\sum_{j=1}^{\min(b_y,P)}x_j\right)
     -\frac{n-1}{2}(m-1)-\frac m2\sum x_j^2
     -\frac12\sum x_j-\frac P{8m}. \tag{8}
$$

In the data, **mass** is the constant function $1$, with sum
$m-1$. The row **one** is $[l=1]$ and **axes** is $t[s=1]$.
Each sums to $n$. In the lines, heights and edges of sections
2.1 and 2.2 of the main proof replace $4$ by $n$ for numbers
of coordinates, allow $i=1,\ldots,n$ and $1\le j<J$, and
let $\max(1,i-1)\le q\le K-2$. In particular $L_n=0$.
The row indices are separated by dots after the first index.
The proofs count each line, position or edge exactly as before.

The two inequalities of section 2.3 become
$$
\begin{aligned}
 \text{shift}\quad&
 \sum\left(1-(n+1-s)[k=0]-[k=1,t=0]\right)\ge n,\\
 \text{step}\quad&
 \sum\left(d[s\ge n-1,h>0]-(n-1)[s=n]\right)\ge0 .
\end{aligned}
$$
In the first, the empty word provides $n+1$ of the distinct marks.
In the second, a minimal nonmember with all coordinates positive
must map to zero, so it is still unique if it exists. For a word
of support size $n$ at most one direction has no free choice.
The first-free-direction injection therefore gives at least $n-1$
positive starting positions, with their line directions recorded.
Each has a top of support size at least $n-1$ and height at least one.

One additional inequality uses *all* words maximal in a coordinate
plane, including those with legal directions outside the plane.
It strengthens the terminal count in round 28.
$$
 \text{hall}\qquad
 \sum_{y\ne0} \left(2(n-s)(n-s-1)-k(k-1)\right)\ge-2n(n-1). \tag{9}
$$
To prove it include zero temporarily. For fixed $i\ne j$ hold
the other coordinates constant, forming two-dimensional slices.
In a nonempty slice the number of points missing both $i$ and $j$
is one plus the number of points $z$ outside with both $z-e_i$
and $z-e_j$ inside. Indeed the consecutive nonempty rows have
nonincreasing lengths. Each block of equal lengths gives one
maximal point, and each strict drop between two nonempty rows
gives one such outside point.

The representative of every such $z$ has both coordinates zero,
by subtracting $e_i$ or $e_j$ if possible and using uniqueness
of the residue representatives. These representatives are distinct
across all slices for fixed $i,j$, since two equal residues would
identify the two predecessors in direction $i$. There are as many
words with both coordinates zero as nonempty slices. Thus the
number of points missing both directions is at most twice the
number of slices. Sum over ordered pairs $i,j$, then subtract
the empty word's contribution $2n(n-1)$. This proves (9).

## 2. Finite comparison and constants

The integer checker uses the coefficients $z_F$ of
the data files. Unlisted multipliers are zero. It checks signs,
row names and the pointwise inequality
$$
 \sum_F z_F F(y)\le D h b + 20\,000\sum_{j=1}^{\min(b,P)}X_j . \tag{10}
$$
The sum includes **mass**. The integers $s,h,l,t,r,d$ range just
as in the main proof with $s\le n$, $r\le n-s$, $h\le J$,
and $h=0$ exactly when $t+r=n$. Use $1\le l\le K$ with no
further restrictions. The two increments of section 4 of the
main proof suffice from $K$ on. All edge rows vanish at these
lengths, and only the affinely varying terms in $P_s,Z_{sh}$
and **step** can change on the left. The checker evaluates the
left side at length $K+1$ for each allowed increment at length
$K$ and checks that its increase is at most $D h\delta$.

Set
$$
\begin{aligned}
 G&=z_{\rm mass}-(n-1)D/2-\sum_j X_j^2,\\
 R&=n(z_{\rm one}+z_{\rm axes}+z_{\rm shift})-2n(n-1)z_{\rm hall},\\
 C&=\sum_j(X_j^2+10\,000 X_j)-R.
\end{aligned}
$$
Summing (10) in (8) gives the bound
$$
                 \boxed{D W\ge G(m-1)-C-\frac{DP}{8m}.} \tag{11}
$$

| $n$ | $K$ | $P$ | profiles | minimum gap in (10) | $G$ | $C$ |
|---:|---:|---:|---:|---:|---:|---:|
| 5 | 21 | 20 | 20,660 | 1984 | 42521434 | 50895593205 |
| 6 | 25 | 24 | 48,775 | 1971 | 64195021 | 1050349587103 |
| 7 | 29 | 28 | 101,752 | 1961 | 55122863 | 15777061446569 |

Each right side of (11) is increasing in $m$. Check when it exceeds
$-D$ and zero respectively. Integrality of $W$ gives the table
at the beginning. To reproduce the calculation
run the following from the repository root.

~~~sh
python3 -B research/r29/higher.py
~~~

The larger coefficients were found by the same linear programming
procedure as in the main proof with $n$ variable, a free price for
**mass**, and a larger set of lengths and slopes. Only the displayed
integer checks and the written counting arguments are used for these
bounds. They do not settle the smaller multiplicities for these three
embedding dimensions. No claim for general $e$ follows from the
three sets of numbers.
