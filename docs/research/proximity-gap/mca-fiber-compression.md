# Why the same powers of two keep appearing

The [two-derivative construction](mca-derivative-pole.md) has a striking
asymmetry. The orientation of an inverse pair can change with the
challenge. The partition of the grid into fibers is the same throughout.
That partition comes from the power map $X\mapsto X^{2^{22}}$. A rational
function of slightly different degree could in principle move continuously
between two available quotient sizes. Does it give a new construction?

Here is an obstruction. It comes from counting grid points **twice**,
first as pairs on a curve and then as common agreements of three messages.
The first count makes a non-group map expensive. The second makes it
possible to forget many of the decisions in each witness. The estimate
still works when millions of sites can be changed individually.

## A theorem about the choice of a partition

Let $n=2^{30}=256m$, $k=128m$ and $G=\mu_n$ in a prime field
of order at least $2^{254}$. Work over the algebraic closure as needed.
Fix any received pair and any nonconstant rational map
$\phi:\mathbf P^1\to\mathbf P^1$ of degree $d$. Write
$$
 b_y=|G\cap\phi^{-1}(y)|,\qquad C_I=\{x\in G:\phi(x)\in I\}.
$$
Include infinity among the possible target values. Count a bad label if
it has a witnessing set $S$ of size at least $132m$ and some
$I\subseteq\phi(G)$ such that
$$
 |S\setminus C_I|+2|C_I\setminus S|\le3m,\qquad
 d|I|-|C_I|\le8m.                                                   \tag{1}
$$
Here a witness has a degree-below-$k$ message for the folded word and
no joint explanation of the two rows on $S$.

**Theorem.** There are at most $2^{114}$ such labels unless, up to a
projectivity on the target, $\phi$ is one of
$$
 X^d,\qquad X^{d/2}+cX^{-d/2}
$$
with $d$ a power of two at most $2m$. In the second case $d$ is even
and $c$ is the $(d/2)$-th power of an element of $G$.

The bound is small enough to allow a different choice from a menu of
4,096 nonexceptional maps at every challenge, since $2^{126}$ is still
below the BLS budget. In particular, varying a small factor in an
otherwise split discrepancy does not by itself defeat the theorem.
For instance, suppose on the grid that the discrepancy, after scaling
by a nowhere-zero function, equals
$$
 H_z(X)\prod_{y\in I_z}(P(X)-yQ(X)),\qquad \phi=P/Q
$$
with $P,Q$ coprime, finite distinct occupied $y$, $H_z\ne0$,
$\deg H_z\le3m$ and $\deg H_z+d|I_z|\le140m$. Take the full agreement
set. Badness persists on passing to a superset of the original
witness for this message. All selected grid fibers are included. The
extra hits number at most $\deg H_z$, so (1) follows.

## Why three messages are enough

Assume a witness exists. Then $I\ne\varnothing$ and $d\le n+8m<p$.
Discard from $I$ the fibers with $9b_y<d$ to get $J$. Each discarded
site costs at least eight units of the second budget in (1), so the lost
population is at most $m$. With $e_S=|C_I\setminus S|$ we obtain
$$
 |C_J|\ge |S|-(3m-2e_S)+e_S-m\ge k+3e_S,
 \qquad |C_J\setminus S|\le e_S.                                    \tag{2}
$$
Any three witnesses with the same $J$ share at least $k$ sites. Use (2)
for the largest deletion count and subtract all three losses.

Two different labels determine an affine line $f+zg$ of messages.
For any third label the message coincides with this line on those $k$
sites, hence everywhere. Since the labels are bad, each has a hit $x$
at which the original second row $v(x)$ differs from $g(x)$. At that
site the equation $u(x)+zv(x)=f(x)+zg(x)$ determines $z$. Thus at most
$n$ labels have the same $J$, including the cases of zero or one label.

If $d>n/4$ then fewer than 36 fibers survive the size cutoff, which
already proves the theorem. Henceforth $d\le n/4$.

## How much of the grid can lie in nearly full fibers?

Consider the curve of pairs with $\phi(x)=\phi(y)$. On every irreducible
component both coordinate functions have the same degree $a$, since
composing either with $\phi$ has the same degree. Suppose one component
has multiplicatively independent coordinates modulo constants. We claim
$$
              \sum_y(2b_y-d)_+\le \tfrac25 n+14d.                    \tag{3}
$$

Over a generic target value this component picks out a simple
$a$-regular bipartite graph between two copies of the $d$ sheets.
Indeed $\phi$ is separable and each coordinate projection has degree
$a\le d<p$. For a given target value, specialize all the sheets at
one point of the normal closure above it. Every preimage occurs among
the specializations, by factoring the binary fiber form after passing
to this local ring. Retain the same one sheet on each side for each
distinct grid preimage. Deleting the other vertices removes at most
$2a(d-b_y)$ edges. All remaining edges give distinct grid pairs on
the component, even at a ramified value. Different target values give
disjoint pairs. This proves a lower bound of $a\sum_y(2b_y-d)_+$.

For the upper bound take the normalization $X$ of this component and
let $X'$ have function field generated by $u=x^n,v=y^n$. Write
$c'=[K(X):K(X')]$. This is a tame Kummer cover with deck group a
subgroup of $\mu_n^2$ stabilizing the component. A stabilizing scaling
multiplies the irreducible defining polynomial by a constant. Thus the
group annihilates all exponent differences. The support contains three
noncollinear points, since a collinear support over an algebraically
closed field would give a binomial relation. Twice the area of their
triangle is at most $a^2$ by maximizing successively at the corners of
$[0,a]^2$. This determinant bounds the lattice index and hence
$c'\le a^2$.

Both descended coordinates have degree $na/c'\ge n/a\ge4$.
Use the [rectangular Wronskian bound](quarter-split-wronskian-suborbits.md#self-contained-wronskian-gcd-bound-in-large-characteristic)
with both side lengths 3 and dimension 15. Its degree condition follows
from $6na<p$. Let $S'$ be the zeros and poles of the two coordinates,
and $S_X$ their preimage. The cover is unramified away from $S'$.
Logarithmic Riemann–Hurwitz and the genus bound for bidegree $(a,a)$ give
$$
 c'(2g'-2+|S'|)=2g_X-2+|S_X|\le2(a-1)^2-2+4a=2a^2.
$$
Each grid pair lifts to at least one point on $X$ over $u=v=1$.
Multiplying the Wronskian estimate by $c'$ bounds their number by
$6na/15+14a^2$. Divide by $a$ and use $a\le d$ to obtain (3).

## Counting without choosing the fibers one at a time

Write $s=n/d$, $r_y=b_y/d$ and $w_y=\max(2r_y-1,0)$. Sum over
$Y=\{y:9b_y\ge d\}$ unless specified otherwise. By (3) and (1),
$$
 W=\sum_Y w_y\le 2s/5+14,\qquad
 \sum_J(1-r_y)\le s/32,\qquad
 \sum_J w_y\ge \sum_J r_y-\sum_J(1-r_y)\ge 15s/32 .
$$
Here $\sum_J r_y\ge s/2$ follows from (2). If even one $J$ exists
then $s\le2240/11$.

Give each included fiber weight $2^{4w_y-10(1-r_y)}$ and each omitted
one weight 1. This rewards grid population and penalizes missing roots.
For $1/9\le r\le1$,
$$
 2^{-4(2r-1)_+}+2^{-10(1-r)}
 \le 1+r/15\le 2^{r/10}.
$$
For the first inequality use convexity on each interval cut at $1/2$.
At the three endpoints the left side is at most $1+1/256$, $1+1/32$
and $1+1/16$ respectively. The second follows from $\log 2>2/3$.
Expanding the product over all subsets and keeping just the possible
$J$ gives
$$
 \#\{J\}\,2^{4(15s/32)-10s/32}
 \le \prod_{y\in Y}(1+2^{4w_y-10(1-r_y)})
 \le 2^{4W+s/10}.
$$
Consequently $\log_2\#\{J\}\le56+11s/80\le84$. The interpolation charge
of $n$ gives $2^{114}$.

## When the curve has only group components

If all components have dependent coordinates, each is a graph $y=ax$
or $y=a/x$. Indeed a primitive monomial equation with equal nonzero
projection degrees has both exponents of absolute value one.
Separability gives $d$ distinct graphs. They form the deck group.
The subgroup carrying $G$ into itself has order $g$ dividing $d$,
and a graph carrying even one grid point to another belongs to this
subgroup. Consequently every grid fiber has at most $g$ sites.
If $g<d$ then all $b_y\le d/2$, impossible since the total deficit
in (1) would be at least $|C_I|\ge129m$.

Thus the whole group preserves $G$. Its rotations form a cyclic
subgroup of $G$. If a reflection $x\mapsto a/x$ occurs, the rotations
have index two. This proves that $d$ is dyadic. The displayed maps
are invariant with the correct degree, with $c=a^{d/2}$ in the reflection
case. They therefore generate the fixed field. Two such generators
differ by a target projectivity. For $d\ge4m$ the number of grid orbits
is at most $n/d+1\le65$, since each reflection fixes at most two points
and nonidentity rotations fix none. Even all subsets give at most
$2^{65}n$ labels. This finishes the proof.

## Scope of the argument

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaFiberCompression.lean)
checks the small-fiber loss, triple-intersection estimate, interpolation
argument, exponential inequality and counting bound. The curve argument
and assembly of the hypotheses are written proofs. This use of an existing Wronskian estimate
combines near-complete fibers with overlap of three witnesses. I have
no basis for a general priority claim.

[Moving maps](mca-moving-fibers.md) allow various kinds of dependence on
the challenge. The exceptional maps matter. For example, $\phi=X$
works for every agreement set. The theorem does not turn an arbitrary
high population of bad labels into a single partition of small quotient size.

## Recovering a hidden partition from the witnesses

There is an intrinsic version of the obstruction. It allows an arbitrary
fixed common set of agreements, however large. It also answers a
uniqueness question. Can two different large quotients explain the
same family after we make a few favorable changes to each witness?

Mark $132m$ or more hits for each of more than the BLS budget of
distinct bad labels. Write $S_i$ for the marked sets. Allow **any**
correction $T_i\subseteq G$ with $|S_i\mathbin\triangle T_i|\le m/16$,
provided all the $T_i$ have the same size. They need not be witnesses.
Work over the algebraic closure $K$. Form the field
$$
 \mathcal L=K\left(L_{T_i}/L_{T_j}:i,j\right)\subseteq K(X)
 \qquad\text{where }L_T=\prod_{x\in T}(X-x).
$$

**Inverse theorem.** The field is nonconstant. If its index
$d=[K(X):\mathcal L]$ is at least $6m/7$, then $d=m$ or $2m$, and
$\mathcal L$ is one of the cyclic or dihedral fields above.
Moreover, **all corrections with index at least $6m/7$ give exactly
the same ratios**, even if the common size differs between corrections.

The theorem concerns the field generated by *all* the ratios. A
smaller deck subgroup may give a less economical description of the
same family. No claim of uniqueness is made for such descriptions.

### From ratios to complete fibers

If all $T_i$ were equal, any three $S_i$ would share at least
$132m-4(m/16)>k$ sites, giving at most $n$ labels as before.
By Lüroth's theorem $\mathcal L=K(\phi)$, with $d=\deg\phi$. Some
nonconstant ratio has degree at most $n$, so $d\le n<p$.

The divisor of a ratio is the signed difference of the two sets, with
no term at infinity. It is the pullback by $\phi$ of a divisor on the
target. Every nonzero coefficient is $\pm1$. Thus **every fiber on
which membership changes is complete, unramified and entirely in $G$**.
In particular each $T_i$ is a fixed set $P$ together with exactly $j$
full fibers from a common collection $Y$ of variable fibers, disjoint
from $P$. Here $P=\bigcap_i T_i$, and $j$ is fixed by equicardinality.
This observation avoids charging any deficiency to $P$.

In the group case a single such fiber forces the entire deck group to
preserve $G$. If $d\ge4m$ there are at most 64 complete fibers and
hence at most $2^{64}n$ labels by triple intersection. This leaves
only the stated degrees $m,2m$. In the independent-component case,
$d>n/6$ gives fewer than six complete fibers. Otherwise repeat (3)
with rectangle parameters 5 and 5, dimension 35. The descended degrees
are at least 6 and $10na<p$. Every full fiber contributes $d$ to
the left side. Hence
$$
                  |Y|\le \frac{2n}{7d}+34 .                         \tag{4}
$$

### Why the number of fibers alone is insufficient

There can be as many as 119 candidate fibers in (4). A charge of $n$
per subset would cost 149 bits. We get the required saving by forgetting
several **included** fibers in every possible way. In the table take
$t$ as an upper bound on $|Y|$ and $q$ the number to forget.

| Degree range | $t$ from (4) | $q$ |
|---|---:|---:|
| $6m/7\le d\le15m/16$ | 119 | 4 |
| $15m/16< d\le5m/4$ | 112 | 3 |
| $5m/4<d$ | 92 | 0 |

In each case $qd\le15m/4$. If $j<q$, the common set $P$ alone
gives at least $132m-4(m/16)-qd\ge k$ common hits for every triple.
Otherwise fix a $(j-q)$-subset contained in three selected $j$-sets.
Its fibers together with $P$ give the very same lower bound on
common hits. Thus each such subset supports at most $n$ labels.
Counting incidences on both sides gives, for the population $M$,
$$
 M\binom jq\le n\binom t{j-q},\qquad
 M\binom{t+q}q\le n\binom{t+q}j
 \le n\binom{t+q}{\lfloor(t+q)/2\rfloor}.
$$
In all three rows the resulting bound lies below the BLS budget.
This contradicts the population hypothesis and excludes the independent
case. The [Lean counting file](../../../ArkLib/Research/ProximityGap/Frontier/McaFiberCompression.lean)
includes this double count and the three integer comparisons.

### Uniqueness by a majority vote

Every surviving group contains the rotations by $\mu_{m/2}$. On each
of the 512 cosets of this subgroup the signed difference
$1_{T_i}-1_{T_j}$ is constant. Its value has to be the strict majority
of $1_{S_i}-1_{S_j}$ there, since at most $m/8$ sites in the whole grid
can be wrong. This recovers all signed differences directly from the
marks, with no search over corrections. They determine the monic
ratios. Only sites whose status is the same in every corrected set can
remain ambiguous.

The [eighth-root example](mca-phase-collisions.md) has exactly this
form after discarding the small groups of supplementary hits. For
general witnesses the alternative $d<6m/7$ is still substantial.
In particular, an index of one means that the ratios recover the whole
rational function field. The inverse theorem alone gives no reason
to exclude that case. In fact [a single extra label](mca-recovering-quotients.md)
can force index one even at the known crossing. For a subfamily near
complete fibers, [simultaneous correction](mca-simultaneous-correction.md)
controls missing sites without a common error set as input.
