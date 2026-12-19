# A uniform bound from truncated lengths of maximal words

19 December 2026. Research draft. The counting argument below is written
mathematics. The Lean file checks a sum of squares lemma and
the final scalar implication. The full theorem has not been formalized.

Let $S$ be a numerical semigroup of multiplicity $m$ and embedding
dimension $e=n+1$, with conductor $c$ and
$W=e|S\cap[0,c)|-c$. Write the minimal generators as $m,p_1,\ldots,p_n$.
For every Apéry element at $m$ choose one factorization in the $p_i$.
Minimize length and break ties with a fixed lexicographic order on
exponent vectors. Let $T$ be the resulting set of words. Define
$$
 r=\#\{i:\text{some word of length at least three in }T
                        \text{ contains }i\}.
$$
The criterion below can use any such choice. Only downward closure and
the Apéry labels are needed.

**Claim.** With no upper bound on the length or on $e$,
$$
 \boxed{\quad e\ge \min(2r+2,\,19r/10+4)\quad\Longrightarrow\quad W\ge0.\quad} \tag{1}
$$
The first bound is from round 22. The second
improves it for $r>20$ up to integer rounding. The argument combines the
position calculation from rounds 21 and 22 with a
removal order at a length chosen from the size of the family. For
example $e=80,r=40$ meets the new threshold. The case $r=e-1$ is
outside this range. The weighted version also handles
some families with $r=e-1$. See the separate [rank bound and integer
certificates](RANK.md) for improvements at fixed $e$.

## 1. A lower bound using all lengths

If $m=1$ the result holds directly. Write $\ell(y)=\sum_i y_i$,
$w(y)=\sum_i p_i y_i$ and $y+i=y+e_i$ for addition of a letter.
The Apéry set consists of the least semigroup element in each
residue. None uses the generator $m$. Replacing a subword by a
better representative would improve the whole word, so $T$ is
closed under deletion. Its cardinality is $m$, it contains all $n$
letters and its maximum weight is $M=c+m-1$, by the last gap $c-1$.
Set
$$
 \lambda_y=\left\lfloor\frac{M-w(y)}m\right\rfloor,\quad
 \tau_y=w(y)-c+m\lambda_y,\quad \rho=\tau_0,\quad q=\lambda_0 .
$$
The positions $\tau_y$ run once over $0,\ldots,m-1$ and
$\sum\lambda_y=|S\cap[0,c)|$ by counting in each residue.
Write $a_y$ for the number of legal additions $y+i\in T$,
$b_y=\sum_{i:y+i\notin T}(1+y_i)$, and $H_y$ for the maximum number
of further legal steps from $y$. Then $\lambda_y\ge H_y$ since each
step costs more than $m$. Define
$$
 \begin{aligned}
 U&=\{y:\ell(y)\ge2,\ H_y\ge1\},& t&=|U|,& E&=\sum_{y\in U}(H_y-1),\\
 J&=\{y\in U:\ell(y)\ge3\},& j&=|J|,& t_{\ge k}&=\#\{y\in U:\ell(y)\ge k\},\\
 X&=\{z:\ell(z)\ge3,\ H_z=0\},&&& B&=\sum_{z\in X}(\ell(z)-1).
 \end{aligned}
$$
Every letter used in $U$ is among the $r$ letters, as is every legal
extension there. Conversely, from a long word one may delete a letter
while retaining a chosen occurrence. Thus $r$ also counts the letters
of $U$. In particular $a_y\le r$ on $U$.

For $z\ne0$, put
$$
 D_z=\sum_{i:z_i>0}z_i\lambda_{z-i}-(\ell(z)-1)\lambda_z-q
    =\frac{\sum_i z_i\tau_{z-i}-(\ell(z)-1)\tau_z-\rho}{m}.
$$
In each deletion sum the indices have $z_i>0$. The second identity
follows by substitution. The total coefficient from successors of $y$
is $n+\ell(y)-b_y$. Summing gives
$$
 W=\rho+\sum_{z\ne0}D_z+\sum_y b_y\lambda_y. \tag{2}
$$
Letters contribute zero to the first sum. Put $h_z=[\tau_z+\rho\ge m]$.
For pairs $D_z\ge-h_z$ by integrality. Since $\sum_T h_z=\rho$,
we can keep $D_z+h_z$ on lengths at least three and discard the rest.

The positive predecessor terms at these lengths all come from $U$.
At $y\in U$ use
$$
 b_y\lambda_y+(n+\ell(y)-b_y)\tau_y/m
 \ \ge\ (n-a_y)\lambda_y+(a_y+\ell(y))\tau_y/m.
$$
This follows from $b_y\ge n-a_y$ and $\lambda_y\ge1>\tau_y/m$.
The right hand side dominates $(n-r)H_y+(r+\ell(y))\tau_y/m$
since $a_y\le r$. Even after subtracting $(\ell(y)-1)\tau_y/m+\rho/m$
at $y\in J$, we retain at least
$(n-r)H_y+r\tau_y/m-[y\in J]$. At a maximum $z\in X$
the corresponding signed contribution is
$-(\ell(z)-1)+G_z/m$ with
$$
 G_z=(\ell(z)-1)(m-\tau_z)-\rho+mh_z .
$$
Distinctness gives $\sum_{y\in U}\tau_y\ge t(t-1)/2$. Hence
$$
 W\ge (n-r)(t+E)-j-B+\frac{rt(t-1)}{2m}+\frac1m\sum_{z\in X}G_z. \tag{3}
$$

For any integer $R\ge1$ put $B_R=\sum_{z\in X}\min(\ell(z)-1,R)$.
The first unit of $G_z$ has value $m-\tau_z-\rho+mh_z$, the
representative of $-\tau_z-\rho$ in $\{1,\ldots,m\}$. Every later
unit has value $m-\tau_z$. At each level separately these are distinct
positive integers. A level containing $L$ units therefore contributes
at least $L^2/2$. Apply Cauchy to the first $R$ levels, including
any empty ones, to get
$$
                  2R\sum_{z\in X}G_z\ge B_R^2 . \tag{4}
$$
The summation step is Wilf.R39.layers.

## 2. A bound for the discarded part of every long word

For every integer $d\ge3$ we have
$$
  B-B_{d-1}=\sum_{z\in X}(\ell(z)-d)_+
       \ \le\ (d!\,t)^{1/d}\,t_{\ge d}. \tag{5}
$$
The following argument also handles the version with $d=2$,
$$
            B\le \min(r,\sqrt{2t})t+t-j. \tag{6}
$$

Order all words of length $d-1$ over the $r$ letters by repeatedly
removing a word with the fewest available extensions. An extension
by $i$ is available if the resulting length-$d$ word belongs to $U$
and all its length-$(d-1)$ divisors are still present. At every
removal the minimum $b$ is at most $(d!\,t)^{1/d}$. Indeed freeze
the remaining family. Order the letters of any remaining word in a
list, append an available letter and drop the oldest. Each next
list is still present. Making $d$ such choices gives at least $b^d$
different lists of the appended letters. Every appended list orders
a length-$d$ word of $U$, by the last step. There are at most $d!t$
such lists. Also $b\le r$.

For each $z\in X$ with $\ell(z)>d$, retain its earliest removed
length-$(d-1)$ divisor $v$. For every letter $i$ and every
$1\le k\le z_i-v_i$, mark $(y,i)$ with $y=z-k e_i$. A base $y$
determines $v$, since it still contains $v$ and has no earlier
divisor. The extension $v+e_i$ was available at removal. Indeed it
is a **proper** divisor of $z$, of length $d$, so it belongs to
$U$, and its length-$(d-1)$ divisors are no earlier than $v$.
Consequently any one base receives at most $\min(r,(d!\,t)^{1/d})$
different directions. No two maxima give the same mark, since they
would be comparable on one line. This also covers repeated letters.

There are $\ell(z)-d+1$ marks at $z$. At most one has base of length
$d-1$, since reaching that length by a pure deletion is possible
only if the whole suffix $z-v$ is pure. Thus at least $\ell(z)-d$
marks have bases of length at least $d$ and those bases belong to
$U$. This proves (5). For $d=2$ keep **all** marks. Those of base
length one inject into the pairs in $U$ by $(v,i)\mapsto v+e_i$.
The earlier of the two letters recovers $v$, also when both agree.
There are at most $t-j$ such pairs, proving (6).

In particular, for **every** $d\ge3$, (3)–(5) give the single bound
$$
 \boxed{\displaystyle
 W\ge (n-r)(t+E)-j-B+\frac{rt(t-1)}{2m}
   +\frac{\big(B-(d!t)^{1/d}t_{\ge d}\big)_+^2}{2m(d-1)} .} \tag{7}
$$
Neither the length nor the size of the alphabet is fixed in (7).

## 3. Choosing the cutoff by the volume of a ball

Another count we need is
$$
                     \sum_{y\in U}(\ell(y)-2)\le rE . \tag{8}
$$
For each such $y$, in each direction $i$ mark the bases
$y-k e_i$ for $1\le k\le\min(y_i,\ell(y)-2)$. There are at least
$\ell(y)-2$ marks, because the sum of the $y_i$ is $\ell(y)$.
Any base $x$ belongs to $U$, and $k\le H_x-1$ since $y$ still
has an extension. At most $r$ directions and $H_x-1$ distances per
direction are possible. Given the base, direction and distance we
recover $y$. This proves (8).

Assume $W<0$. If $t=0$ we have $X=\varnothing$ and (3) suffices.
Also (3) and (6) imply $n<2r+1$. Suppose
$n\ge19r/10+3$, so $r>20$. Define
$$
 x=1/r,\quad z=E/t,\quad \theta=2x+9z/10,\quad b=1/10-\theta .
$$
The bound (6) gives $j+B\le rt+t$. Using this in (3) bounds
the two nonnegative costs. Using $j\le t$ in (3) bounds $B$ from
below. Since $(n-r)/r\ge 9/10+3x$, the two bounds are
$$
 0\le \frac{t-1}{2m}+\frac{\sum_X G}{mrt}<b,\qquad
                   B>(1-b)rt . \tag{9}
$$
In particular $\theta<1/10$. By (6), $\sqrt{2t}>(1-b)r-1\ge 9r/10$.
Hence $t>81r^2/200>r+1$, $t\ge20$, and
$(n+1)(n+2)/2\le6t$ since $r>20$ and $n<2r+1$.

Let $u\ge1$ be largest with $\binom{r+u}u<t$, and let $a=u+1$.
Among all families of $t$ words on $r$ letters, the minimum mean
length is attained by taking the shortest words first. The full
ball through length $u$ has mean $ru/(r+1)$, by treating the unused
length as the last of $r+1$ symmetric coordinates. By (8) this gives
$$
 y:=u/r\le (1+x)(2x+z)\le 10\theta/9. \tag{10}
$$
Indeed $2x+z\le10\theta/9<1/9$ and
$10\theta/9-(2x+z)=2x/9$.

The set $X$ contains fewer than $t$ words of length at most $u$.
Every remaining word costs at least $u$ in $B$. Counting the empty
word, letters and pairs in the full alphabet separately gives
$$
 m\le (n+1)(n+2)/2+2t+(r+1)t/\max(2,u).
$$
Here when $u=1$ all maxima in $X$ still cost at least two.
Consequently
$$
 f:=\frac{(u+1/2)m}{rt}\le 5/4+11y. \tag{11}
$$
For $u\ge2$ the bound is at most
$10y+(5/4)(1+x)$ with $x\le y/2$. For $u=1$ use
$12y+(3/4)(1+x)$ with $x=y<1/20$.

Choose $d=2a$ in (5), and put $v=(d!\,t)^{1/d}/r$.
Since $t\le\binom{r+a}a$,
$$
 v^2\le\frac{3a+1}{2r}\left(1+\frac{a+1}{2r}\right)
      =\frac{3y+4x}2\left(1+\frac{y+2x}2\right)\le3\theta. \tag{12}
$$
The first inequality applies arithmetic mean versus geometric mean
to the $a$ factors from $a+1$ to $2a$ and the $a$ factors from
$r+1$ to $r+a$. For the last, $x\le\theta/2$ and (10) bound the
two factors by $8\theta/3$ and $9/8$.

## 4. Scalar contradiction

Set $w=B_{2u+1}/(rt)$. By (5) and (9),
$1-b<v+w$. On the other hand (4) and (9) give
$$
 \begin{aligned}
 w^2 &\le 4f\frac{\sum_X G}{mrt}
     \le 4bf-2(u+1/2)x(1-1/t)\\
     &\le 4bf-19y/10
      \le 5b+(5/2-198y/5)y .
 \end{aligned} \tag{13}
$$
Here $t\ge20$, and the last bound uses (11) and $\theta\ge9y/10$.
Finally the squares of $v-3/10$ and $w-5/8$ give
$$
 v\le 3/20+5\theta,\qquad w\le 5/16+4w^2/5 .
$$
Thus
$$
 1 < b+v+w\le 77/80+\frac45(5/2-198y/5)y
          \le 77/80+\frac45\cdot\frac{125}{3168}<1 .
$$
The maximum of the quadratic occurs at $y=25/792$.
This contradiction proves (1). Wilf.R39.close
checks the implication from the scalar assumptions in (9)–(13)
to false.

## Scope and reproducibility

The result applies to arbitrarily many generators, with a restriction
on how many of them participate in long words. In the case $r=n$
the first term of (7) vanishes. The argument still needs additional
information to treat that range. The rank inequality in
[RANK.md](RANK.md) is a separate approach to that problem.

Run the following in this directory.

~~~sh
./check_lean.sh
python3 -B test.py
python3 -B check.py
~~~

Lean output, examples and
integer comparisons record the different checks.
The example tests evaluate the inequalities separately. They include
all residue subsets of size at least two generating the cyclic group
for $3\le m\le16$ with the single lift $2m$, all five-element
residue choices with this lift at $m=19$, three examples on the new
boundary, and 5,000 seeded random inputs. The 78,736 evaluations
include repeated inputs.
They are regression tests. No sampling assumption is used in the proof.
