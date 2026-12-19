# Wilf's inequality in embedding dimension five

**Formalization update.** The [full Lean proof](../../Wilf/WilfFiveAll.lean)
now includes the [certificate construction](../../Wilf/Five/Assembly.lean)
and all finite checks. The account below records the earlier mathematical draft.

19 December 2026. Computer-assisted proof draft, pending independent review.
The finite data are in certificate.json.
See verification scope and instructions.

**Theorem.** Let $S$ be a numerical semigroup of embedding dimension five.
Write $m$ for its multiplicity, $c$ for its conductor, and
$W=5|S\cap[0,c)|-c$. Then
$$
                 \boxed{250W\ge m-237.} \tag{1}
$$
In particular $W\ge0$ by integrality, and $W>0$ for $m\ge238$.

For $m\le15$ use the theorem for $m\le3e$, proved in the project in
[ThreeE.lean](../../Wilf/ThreeE.lean), theorem
**wilf_of_mult_le_three_mul**. It gives $W\ge0$, hence (1).
In the rest of the proof $m\ge16$.

The proof below uses no enumeration of semigroups or of Apéry sets up
to a multiplicity threshold. The main device is a pair of edge counts.
One counts incoming edges equally and the other weights each by the
new exponent. Both can be restricted by length and by the number of
further steps possible. How many different letters can occur together
determines which of nine weighted sums of these counts to use. Beyond
length nine the required comparisons reduce to two possible increments.

## 1. Words and a lower bound for W

Write the minimal generators as $m,p_1,p_2,p_3,p_4$ with $p_i>m$.
A word is an exponent vector $y\in\mathbb N^4$, of weight
$w(y)=\sum_i p_i y_i$. For each residue modulo $m$ take the least
element of $S$ in that residue, and choose its lexicographically
least factorization. Such elements are the Apéry set and cannot
use $m$. Let $T$ be the resulting $m$ words. They include $0$ and
all unit vectors $e_i$ by minimality. The set is downward closed.
Indeed, a subword of a chosen word must itself have least weight
in its residue, and improving its factorization lexicographically
would improve the chosen word. In particular every residue has a
unique representative in $T$.

The maximum weight is $M=c+m-1$. The residue of the last gap $c-1$
attains this value, and from a larger weight we could subtract $m$.
Set $M-w(y)=m\lambda_y+\rho_y$ with $0\le \rho_y<m$. The $\rho_y$
are distinct. Counting elements $w(y)+am<c$ with $a\ge0$ gives
$\sum_y\lambda_y=|S\cap[0,c)|$.

Direction $i$ is **legal** at $y$ when $y+e_i\in T$. The other
directions are **missing**. Define $H(y)$ to be the maximum number
of further legal unit steps in any combination from $y$. Then
$H(y)\le\lambda_y$ since each step costs at least $m$.
Use the following six statistics of a word.

| Symbol | Definition |
|---|---|
| $s$ | Number of positive coordinates |
| $h$ | $\min(H(y),4)$ |
| $l$ | Length $\sum_i y_i$ |
| $t$ | Number of missing directions with $y_i>0$ |
| $r$ | Number of missing directions with $y_i=0$ |
| $d$ | Sum of $y_i$ over missing directions |

Put $k=t+r$ and $b=k+d$. The empty word has $b=0$.
An $i$-line fixes all coordinates except $i$. Its top is the
word with largest $i$-coordinate. Count $M-w$ at this top once
for each starting position on the line. In all four directions a
word occurs $b$ times, with $y_i+1$ copies for each missing $i$.
The sum of the differences between the starting and top values
of $M-w$ on each line equals the sum of $p_i y_i$ there, by
reversing the line. Hence
$$
 \sum_{y\in T} b_y(M-w(y))=5\sum_{y\in T}(M-w(y))-mM
         =mW+3m(m-1)/2.
$$
This gives
$$
 W\ge\sum_{y\ne0} h_y b_y
       +\frac1m\sum_{y\ne0} b_y\rho_y-3(m-1)/2. \tag{2}
$$

For $1\le j\le9$ put $n_j=\#\{y:b_y\ge j\}$. In each such set
the residue sum is at least $\binom{n_j}2$. For any real $x$,
$$
 \frac{n(n-1)}{2m}\ge xn-\frac{mx^2}2-\frac x2-\frac1{8m}
$$
by the square $(2n-2mx-1)^2$. Choose nine nonnegative numbers
$x_j$, set $B=\sum_j x_j^2$, and define
$$
 V(y)=h_y b_y+\sum_{j=1}^{\min(9,b_y)}x_j
                    -\frac32-\frac B2-\frac1{250}.
$$
By (2), keeping at most nine copies of each nonnegative residue,
$$
 W\ \ge\ \frac{m-1}{250}+\sum_{y\ne0}V(y)
               -\frac{B+\sum_j x_j}2-\frac9{128}. \tag{3}
$$
Here $m\ge16$ accounts for the last denominator. It suffices to show
$$
 \sum_{y\ne0} V(y) >
       \frac{B+\sum_j x_j}2+\frac9{128}-\frac{237}{250}. \tag{4}
$$
Indeed (3) then gives $250W>m-238$ and both sides are integers.

## 2. Linear relations on nonempty words

All sums in the following rows are over $T\setminus\{0\}$. A bracket
denotes an indicator. Each row gives a function $F$ of a word and a
constant $c_F$ with either $\sum F=c_F$ or $\sum F\ge c_F$.
The row names match the checker. Superscripts and
subscripts on names are written as successive digits in the data.

### 2.1. Lines and heights

| Name | Function $F$ | Relation on its sum |
|---|---|---|
| size | $1$ | $\ge15$ |
| letters | $[l=1]$ | $=4$ |
| axes | $t[s=1]$ | $=4$ |
| $L_i$, $1\le i\le3$ | $(4-i-r)[s=i]-t[s=i+1]$ | $=0$ |
| $P_i$, $1\le i\le4$ | $(i-d)[s=i]$ | $=0$ |
| $Z_{ij}$, $1\le i\le4,\ 1\le j\le3$ | $[s=i]\,(i[h\ge j]-l[h=j])$ | $\ge0$ |

Each axis has one top. In $L_i$, each legal addition of an absent
letter from support size $i$ starts a nontrivial line with top
of support size $i+1$. The negative term counts precisely these
lines at their tops. For $P_i$ count each word of support size $i$
once per positive coordinate. On a given line the number of positive
positions is the top coordinate. All positive positions have the
same support, giving the other count $d$ at the top.

For $Z_{ij}$, height $h=j$ means $H=j$ since $j\le3$. These words
are pairwise incomparable under coordinatewise order. From each
such word and each positive coordinate count the positions from
one up to that coordinate on its line. They have unchanged support
and height at least $j$. For a fixed direction, no position can be
counted from two incomparable words. Each position is counted at
most $i$ times, proving the bound.

### 2.2. Edges between consecutive lengths

For a target support size $1\le i\le4$ set
$$
 a_i=(s-t)[s=i]+(4-s-r)[s=i-1],\qquad
 u_i=a_i+(l-d)[s=i].
$$
The first counts outgoing edges to support size $i$. The second
gives the edge $y\to y+e_p$ weight $y_p+1$. In particular the
weight of an addition outside the support is one.
For $\max(1,i-1)\le q\le7$ use the rows below, with
$A=[l=q+1,\ s=i]$ and $C=[l=q]$.

| Name | Function | Relation |
|---|---|---|
| $E_{iq}$ | $iA-a_i C$ | $=0$ |
| $U_{iq}$ | $(q+1)A-u_i C$ | $=0$ |
| $E_{iqj}$ | $iA[h<j]-a_i C[h\le j]$ | $\ge0$ |
| $U_{iqj}$ | $(q+1)A[h<j]-u_i C[h\le j]$ | $\ge0$ |

For the last two rows $1\le j\le3$. At a target there is one
incoming edge for each positive coordinate, with weight equal
to that coordinate. All predecessors are present. No predecessor
is empty since $q\ge1$. This proves both equalities. From a source
with $h\le j$ every edge goes to a target with $h<j$. Counting all
incoming edges at those targets gives the inequalities.

### 2.3. Two counts using the residue labels

The first is the joint marking argument of
round 27, also in Marks.lean.
It gives
$$
 \text{shift}\qquad
 \sum\big(1-(5-s)[k=0]-[k=1,\ t=0]\big)\ \ge\ 4. \tag{5}
$$
For this paragraph include the empty word as well. If every
direction is legal at $y$, mark its residue $w(y)$ and also
$w(y)-p_i$ for each absent letter $i$. If the only missing
direction is an absent letter $i$, mark just $w(y)-p_i$.
All marks are distinct modulo $m$. Unshifted marks are distinct,
as are shifts by one fixed letter. A collision of an unshifted
mark with a shift by $i$ would identify a legal extension by $i$
with a word having $i$-coordinate zero. For different $i,j$,
a collision $w(y)-p_i=w(z)-p_j$ modulo $m$ would identify
$y+e_j$ and $z+e_i$, both in $T$. Their $i$-coordinates differ.
There are at most $m$ marks. Removing the five of the empty word
gives (5).

The second count is used only when there are words with all four
letters. It is the unweighted form of the step injection from
LargeMult.lean and
round 28. We need
$$
 \text{step}\qquad
 \sum\big(d[s\ge3,\ h>0]-3[s=4]\big)\ \ge\ 0. \tag{6}
$$
Here is the proof. A coordinatewise minimal nonmember $g$ of $T$
having all four coordinates positive has representative $0$.
Indeed, if its representative had positive $i$-coordinate,
subtracting $e_i$ from both would give two words in $T$ of the
same residue, forcing equality. There can be at most one such
$g$, since we could subtract the same $e_i$ from two of them.

For $u\in T$ write $q_i(u)$ for the top coordinate of its $i$-line.
This is nonincreasing in every other coordinate. For $u$ of
support size four, call $j\ne i$ free for $i$ if setting $u_j$
to zero preserves $q_i(u)$. If no $j$ is free, take a minimal
nonmember below or equal to the $i$-top plus $e_i$. It must have
$i$-coordinate $q_i(u)+1$. Each other coordinate is positive,
since a zero there would prevent the top coordinate increasing
when that coordinate of $u$ is set to zero. There is at most one
such exceptional $i$. Two of them would require the unique
minimal nonmember of full support to exceed $u$ in two coordinates
and in only one.

For each of at least three remaining $i$ take the first free $j$
in a fixed order. Map $(u,i)$ to $(u-e_j,i)$. The new $i$-top has
the same $i$-coordinate and can be extended by $j$. Its support
size is at least three, and $(u-e_j)_i>0$.
For injectivity, suppose $x+e_j$ and $x+e_p$ map to the same $x$
for fixed $i$, with $j\ne p$. Both have top coordinate $q_i(x)$.
Setting $j$ to zero in $x+e_p$ gives a word dominating $x$ with
$j$ set to zero. The latter still has top coordinate $q_i(x)$
by freeness at $x+e_j$. Monotonicity forces $j$ to be free at
$x+e_p$ too. Interchanging $j,p$ contradicts the first choices.
Finally each eligible top $y$ can receive at most $y_i$ positive
positions for direction $i$. This gives exactly the capacity
$d$ in (6).

## 3. Nine cases from the squarefree words

A squarefree word has all coordinates in $\{0,1\}$, equivalently
$l=s$. Identify it with its set of letters. Downward closure implies
that a support occurs if and only if its squarefree word occurs.
Call squarefree words of lengths two and three pairs and triples.

* In case **quad** the four-letter squarefree word occurs. Every
  squarefree word has $r=0$ and $h\ge4-s$.
* Otherwise $s\le3$ and all words of support size three have $r=1$.
  Classify by the number $n$ of triples, from zero to four.
  If $n=0$, then $s\le2$ and $s=2$ implies $r=2$. If $n=1$, then
  $s=2$ implies $r\ge1$, since adding both possible new letters
  would give two different triples after projection. Split $n=1$
  further into **1.3**, **1.4**, **1.5**, **1.6** according to the
  number $p$ of pairs, which is at least three. Keep **0**, **2**,
  **3**, **4** as single cases.
* When $2\le n\le4$ all four letters belong to triples, hence
  $l=1$ implies $h\ge2$. When $n\ge3$ every pair occurs, so
  $l=1$ also implies $r=0$.

For cases with no quad and $n>0$ let $T_3=[l=s=3]$,
$T_2=[l=s=2]$. Use the following equalities.
$$
 \begin{array}{c|c|c}
 \text{name}&F&\sum F\\\hline
 \text{triples}& T_3&n\\
 \text{both}& T_2[r=0]&\binom n2\\
 \text{single}& T_2[r=1]&n(4-n)
 \end{array}
$$
A pair has exactly two possible containing triples. Each two
distinct triples have exactly one common pair. Consequently a pair
belonging to both corresponds to two present triples. A pair
belonging to exactly one corresponds to choosing one present and
one absent triple.

For $n=1$ include the equality **pairs** with $\sum T_2=p$ and the
inequality **high** with $\sum[l=1,h\ge2]\ge3$. The triple uses
three letters. The fourth letter belongs to $p-3$ pairs and misses
$6-p$ others among the three possible other letters. Of the three
letters on the triple, $p-3$ miss no other letter and $6-p$ miss
just the fourth. This gives the equalities
$$
 \text{miss}_j\qquad \sum[l=1,r=j]
    =[6-p=j]+(p-3)[j=0]+(6-p)[j=1]\qquad (0\le j\le3).
$$

For $n=2$ and $1\le j\le3$ use
$$
 \begin{aligned}
 \text{side}_j\quad &\sum\big(T_2[h>j,r=1]-2T_3[h\ge j]\big)\ge0,\\
 \text{base}_j\quad &\sum\big(2T_2[h>j,r=0]-T_3[h\ge j]\big)\ge0.
 \end{aligned}
$$
Each triple of height at least $j$ forces its three pairs to have
height greater than $j$. Two pairs belong only to that triple.
The third is the common pair, used at most twice. The height cap
at four preserves these implications.

## 4. Checking the finite data

The following table and the integer multipliers in
certificate.json specify the linear combinations.
Each row has nine integers $X_j=1000x_j$. Write $D=2\,000\,000$
and $z_F$ for the multiplier of row $F$ in the JSON field
**weights**, zero if absent. For an inequality always $z_F\ge0$.
Put $R=\sum_F z_F c_F$, $A=\sum_j X_j^2$. The final column is
$R+1\,896\,000-A-1000\sum X_j-140\,625$.

| case | $X_1,\ldots,X_9$ | $R$ | final column |
|---|---|---:|---:|
| 0 | 771, 624, 569, 569, 569, 546, 133, 0, 0 | 5496604 | 1200074 |
| 1.3 | 825, 525, 525, 525, 525, 475, 425, 0, 0 | 10646076 | 6387076 |
| 1.4 | 802, 551, 509, 509, 509, 509, 384, 75, 0 | 8941389 | 4712554 |
| 1.5 | 815, 516, 516, 516, 516, 516, 375, 90, 0 | 5060327 | 811472 |
| 1.6 | 803, 552, 524, 524, 524, 524, 389, 19, 0 | 4403024 | 99900 |
| 2 | 819, 463, 447, 447, 447, 447, 445, 199, 62 | 3947464 | 1003 |
| 3 | 808, 531, 466, 466, 466, 466, 466, 181, 33 | 5744645 | 1562565 |
| 4 | 794, 518, 442, 442, 442, 442, 442, 257, 65 | 4214290 | 179811 |
| quad | 691, 517, 339, 339, 339, 339, 339, 319, 96 | 10695124 | 7702147 |

**Pointwise comparison.** For every nonempty word in its case
we have
$$
 \sum_F z_F F(y)\ \le\
 D h b + 2000\sum_{j=1}^{\min(9,b)}X_j - 3\,008\,000 - A
 = D V(y). \tag{7}
$$
Here are the finite calculation and the proof that it suffices.

1. For $1\le l\le9$ use $1\le s\le\min(4,l)$, $0\le t\le s$,
   $0\le r\le4-s$, $0\le h\le4$, with $h=0$ exactly when $t+r=4$.
   Use $d=0$ if $t=0$, $d=l$ if $t=s$, and otherwise every integer
   from $t$ through $l-s+t$. These limits follow by allocating at
   least one copy to each positive coordinate. Apply only the
   pointwise restrictions in the bullets of section 3.
   verify.py substitutes these six integers in (7).
   There are 9,019 checks across the nine cases. The smallest
   right side minus left side is 189 in these integer units.
2. Keeping $s,h,t,r$ fixed at $l\ge9$, increase $l$ by one
   and $d$ by $\delta$. Allow $\delta=0$ when $t<s$ and
   $\delta=1$ when $t>0$. Every longer admissible tuple can be
   obtained in this way from a tuple at length nine. Indeed, the
   $l-s$ extra copies are split into $d-t$ on missing coordinates
   and $l-s-(d-t)$ on legal coordinates. Remove extra copies until
   length nine, never removing the last copy of any letter.
   The pointwise restrictions are unchanged. This argument concerns
   numerical tuples and need not preserve actual heights or legal
   directions of subwords.
3. For such an increment all short edge rows vanish both before
   and after it. Only $P_s,Z_{sh}$ and **step** can change on
   the left of (7). With absent rows valued at zero the increment is
   $$
       -\delta z_{P_s}-[1\le h\le3]z_{Z_{sh}}
           +\delta[s\ge3,h>0]z_{\rm step}.
   $$
   The checker verifies this is at most $D h\delta$ in each
   allowed direction at length nine. The expression is independent
   of $l,d$. The right side increases by at least $D h\delta$
   because the $X_j$ are nonnegative. This proves (7) for all lengths.

The second checker constructs all 114 labelled
downward closed families of squarefree words containing all four
singletons. It recomputes (7) by adding terms per coordinate, for
partitions of each length through nine and choices of legal
directions, with a separate check of increments.

**Conclusion.** Sum (7) and use the relations in sections 2 and 3.
This gives $D\sum V(y)\ge R$. The last column of the table is
strictly positive in every case. Since $D B/2=A$,
$D\sum_j x_j/2=1000\sum_jX_j$, $9D/128=140\,625$ and
$237D/250=1\,896\,000$, this is precisely the strict bound needed
in (4). This finishes the proof of (1).

The Lean bridge proves the implication from the
certificate conditions, including the integer conclusion. The
combinatorial construction of those conditions and the finite
arithmetic checks are given above. The coefficients and the nine
cases in this argument concern four letters only.
