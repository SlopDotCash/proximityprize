# Four-site products and a sparse configuration

A four-cycle removes all vertex signs. Its average controls signed
Paley bias by two applications of Cauchy–Schwarz. Can an excess of
positive four-cycles come from rational squares, even after choosing
the lifts, one common twist and a small correction for each cycle?

The [odd-boundary argument](paley-odd-boundary.md) treats $2t$ rows
and $2t$ columns for $t\ge2$. Its count gives no saving for $t=1$.
Here we get the sharp exponent for $t=1$ under the same external
input, the rational-point case of
[truncated Vojta, Theorem A](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex).
This is a conditional written proof. We have not checked the
external proof. The conclusion concerns squares over the rationals.

## Statement

Fix $\epsilon,C>0$. For sufficiently large primes $p$ and arbitrary
sets $A,B\subseteq\mathbb F_p$ of sizes at least $p^\epsilon$,
take the disjoint restriction $U,V$ of size $m=\lceil p^\beta\rceil$
per side from the [selection theorem](paley-generic-restriction.md),
with the strengthened goodness specified below. For sufficiently
small fixed $\beta>0$ this costs $O_{\epsilon,C}(p^{-\epsilon/2})$
in absolute relative bias for a prescribed bounded kernel in $[-1,1]$.

Represent the selected sites by arbitrary rational projective lifts
with the prescribed reductions. Write $[x,y]$ for their determinant,
$\operatorname{sf}(u)$ for the product of primes at which the
nonzero rational $u$ has odd valuation, and
$F(R,J)=\prod_{x\in R,y\in J}[x,y]$, with repetitions counted.
For $R,J$ independent ordered uniform pairs from $U,V$ respectively,
sampled with replacement,
$$
 \sup_{c\in\mathbb Q^\times}
  \Pr\{\operatorname{sf}(cF(R,J))\le m^C\}\le 46/m.                 \tag{1}
$$
The restriction is independent of the lifts and twist. For $c=1$
a repeated row or column alone contributes $2/m-1/m^2$.

## Why force a sparse graph?

View the successful **unordered** pairs as edges of a bipartite
graph with $n=\binom m2$ vertices on each side. At the threshold
$m^3$ edges we can force many pairs of row vertices with a common
neighborhood of constant size. A requirement of three row vertices
with many common neighbors would lose a power. We use pairs and
allow the resulting auxiliary column labels to have degree four.
Their heights will need a separate argument.

Suppose there are more than $11m^3$ edges. Repeatedly delete either

* all edges at a column vertex of degree at most $15m$ and positive
  degree, or
* an edge $(R,J)$ for which at least $3m$ other neighbors $S$ of $J$
  have fewer than $79$ current common neighbors with $R$.

The first operation costs at most $15mn$ edges. For the second,
sum $\min(78,\operatorname{codeg}(R,S))$ over unordered pairs of
different row vertices. The sum never increases and drops by at
least $3m$ in each such deletion. Thus the cost of both operations is
$$
                 \le15mn+\frac{78}{3m}\binom n2
                      \le\frac{43}{4}m^3.
$$
Some edge remains. For a row pair $(x,x')$ and a column pair
$(y,y')$ put
$$
 R_{x,x'}(y,y')=\frac{[y,x][y',x']}{[y,x'][y',x]}.
$$
Its absolute logarithmic height is unchanged on reversing either
pair. Choose a surviving edge $(R_1,J)$ with maximum such height $H$.

Greedily choose three further neighbors $R_2,R_3,R_4$ of $J$.
Each previously chosen pair rules out fewer than $3m$ neighbors by
codegree and at most $2m$ by shared labels. Since $\deg J>15m$, we
obtain four disjoint row pairs with all six codegrees at least $79$.
For each $i<j$ choose a fresh column pair $Y_{ij}$ disjoint from
$J$ and all earlier choices. It can be a common neighbor of
$R_i,R_j$ or the symmetric difference of two such neighbors.
Indeed at most $z=12$ column labels are already used. If no common
neighbor is disjoint from them, and no two with the same used label
have distinct fresh endpoints, then there are at most
$\binom z2+z\le78$ common neighbors.

Take a graph $G$ on the resulting 22 labels with edge set
$$
  \bigcup_i R_i\times J\quad\cup\quad
  \bigcup_{i<j}(R_i\cup R_j)\times Y_{ij}.
$$
There are 64 edges. Its binary incidence matrix is the sum modulo
two of four successful rectangles over $J$ and two or four over
each auxiliary pair. The total number of rectangles is even and
at most 28. The twist cancels, repeated determinants contribute
squares, and submultiplicativity gives
$$
               \operatorname{sf}(F_G)\le m^{28C},                   \tag{2}
$$
where $F_G$ is the product over edges of $G$. Every degree is even
and the edge count is even. Thus its square class is projectively
invariant.

## The boundary coefficients

Call the eight rows and the two columns of $J$ the core. Normalize
three sites of $(R_1,J)$ so the fourth is a cross-ratio of height
$H$. Use the [diagonal compactification](paley-odd-boundary.md#a-divisor-calculation-on-configurations)
on the 19 moving labels. Let $A_c,A_a$ be the pullbacks of the sums
of coordinate hyperplanes on the moving core labels and all moving
labels respectively. Write $D$ for the reduced union of clusters
$I$ for which the induced edge count $e(I)$ is odd. By the same
first-order determinant calculation this is the odd boundary of
$F_G$.

We prove that $K_X+D/2-A_c/28$ is rationally equivalent to an
effective rational boundary divisor. Start with the following
weights on core pairs, and zero on all other pairs.

| Pair | Weight |
|---|---:|
| Two rows | $4/21$ |
| One row and a central column | $1/3$ |
| Two central columns | $-2/3$ |

For each auxiliary column $z$, add $1/2$ on its four edges and
subtract $1/6$ on every pair of its four row neighbors. This leaves
each row degree unchanged. Every vertex now has weighted degree two,
so the weighted diagonal sum represents the anticanonical class
before blowups. Write $w$ for these weights. The resulting boundary
coefficient for $K_X+D/2$ is
$$
 b_I=|I|-2-\sum_{\{u,v\}\subseteq I}w_{uv}
                           +\tfrac12(e(I)\bmod2).
$$
It is invariant under complement by the degree and parity equations.

Orient $I$ to have $i\le4$ rows and write $j$ for its number of
central columns. Before the parity term, the coefficient is
$$
 i+j-2-\frac4{21}\binom i2-\frac{ij}3+\frac23\binom j2
 +\sum_z\left(\frac16\binom{t_z}2+
              \mathbf1_{z\in I}(1-t_z/2)\right),                    \tag{3}
$$
where $t_z$ counts its neighbors in the cluster. Each summand is
nonnegative for $0\le t_z\le4$.

* If $i+j\ge3$ the initial term is at least $1/7$ by substitution
  for $0\le i\le4$, $0\le j\le2$. The case $(0,2)$ gives $2/3$.
* For $(2,0)$ the initial term is $-4/21$. The two rows share at
  least two auxiliary neighbors, each contributing $1/6$ regardless
  of membership.
* For $(1,1)$ the initial term is $-1/3$. An included auxiliary
  supplies at least $1/2$, and if none is present the parity
  contribution is $1/2$.
* With no core labels at least two auxiliaries each supply one.
  With just a central column at least one auxiliary supplies one.
  With just a row each included auxiliary supplies at least $1/2$.
  If only one is present it either supplies one or the parity term
  accounts for the other half.

Thus $b_I\ge0$, and $b_I\ge1/7$ if the original side has $2\le h\le8$
core labels, since its complement then does too. The representative
for $A_c$ assigning weight $1/9$ to every core pair has coefficient
$\binom h2/9$. An actual cluster contains at most one of the three
fixed core labels, so $h\le8$. Dividing by 28 costs at most $1/9$.
This proves the claimed effectivity.

## Paying for the twelve auxiliary coordinates

The preceding calculation only buys height on the core. The big
line bundle in the Vojta error sees **all** coordinates. This is
where selecting a maximum after the deletions matters.

Let $h_c,h_a$ be the sums of absolute logarithmic heights on the
moving core and on all moving coordinates. Thus $H\le h_c$. Each
$Y_{ij}$ has cross-ratio height at most $2H$ against each of
$R_i,R_j$. For a direct neighbor this is maximality. In the
symmetric-difference case, divide the cross-ratios with the common
endpoint in the same position. Its factor cancels exactly.

Temporarily normalize the two row pairs as $(0,\infty),(1,\lambda)$
and write the auxiliary coordinates as $\alpha t,t$. The two
cross-ratio tests bound $h(\alpha),h(\gamma)\le2H$ where
$$
 \gamma=\frac{(\alpha t-1)(t-\lambda)}{(\alpha t-\lambda)(t-1)}.
$$
By distinctness $\alpha\ne0$ and $\gamma\ne1$. Clearing gives
$$
 \alpha(1-\gamma)t^2+
 (-\alpha\lambda-1+\gamma(\alpha+\lambda))t+\lambda(1-\gamma)=0.
$$
The leading and constant terms are nonzero. Clearing the three
denominators, the rational-root theorem yields
$h(t)\le h(\alpha)+h(\gamma)+h(\lambda)+O(1)$.
Here $h(\lambda)\le h_c+O(1)$ by the four determinants in its
cross-ratio. Changing back costs at most $2h_c+O(1)$ in height.
Indeed the matrix normalizing three sites $A,B,C$ has entries from
the two linear forms $[x,A][C,B]$ and $[x,B][C,A]$, of height at
most $h_c+O(1)$, and its adjugate has the same height. Counting
$h(\alpha)$ once more for the other coordinate gives at most
$6H+3h_c+O(1)\le9h_c+O(1)$ for either. Hence
$$
                         h_a\le109h_c+O(1).                         \tag{4}
$$

Apply truncated Vojta with the big bundle $A_a$, rational points
and tolerance $1/(56\cdot109)$. As in the
[even-rectangle argument](paley-odd-boundary.md#a-divisor-calculation-on-configurations),
truncation once for the union gives
$2N^{(1)}(D,P)\le h_D(P)+\log\operatorname{sf}(F_G)+O(1)$.
Outside a fixed proper exceptional locus, effectivity and (4) imply
$$
 \log\operatorname{sf}(F_G)\ge h_c/14-h_a/(28\cdot109)-O(1)
                           \ge h_c/28-O(1).                          \tag{5}
$$

Use [goodness with coefficient height](paley-odd-boundary.md#excluding-all-exceptional-configurations-at-once)
$M=\lceil m^a\rceil$ for any fixed $a>\max(1,112C)$. Include the
degrees and arities of the cleared exceptional polynomials for all
orderings, along with the four-site height tests. Choose $\beta$
sufficiently small for that fixed list. This excludes the exceptional
locus for every lift and ensures $h_c\ge7\log(M/4)$.
The right side of (5) exceeds $28C\log m$ for large $m$, contradicting
(2). Thus at most $11m^3$ unordered rectangles succeed. Ordering
both pairs costs four, and the repeated-label cases cost at most
$2m^3$, proving (1).

## What this leaves to prove

On a stronger generic restriction the [packing argument](paley-packed-fields.md)
removes the degree factor below for every fixed polynomial degree
bound. The [marked path estimate](paley-marked-paths.md) gives a
further saving for distinct labels.

A field of degree $D$ makes at most $D$ rational square classes
into squares. By (1) even allowing an integer multiplier between
one and $m^C$ chosen separately for every product, at most $46D/m$
of the samples can become squares in one such field. This follows
by taking one twist for each class in the kernel, as in the
[degree obstruction](paley-odd-boundary.md#the-obstruction-at-the-original-prime).

At the specified prime, by contrast,
$$
 \mathbb E\chi_p(F(R,J))
 =\mathbb E_{y,y'}\left(\mathbb E_x
                  \chi_p(x-y)\chi_p(x-y')\right)^2\ge0 .
$$
In particular at least half the four-site products are squares there.
Proving the expectation is power-small would suffice for Paley.
The estimate on rational classes places no such upper bound on it.

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyFourOdd.lean)
checks the charge decrement and pruning arithmetic, fresh-pair
threshold, auxiliary table and cluster calculation given the special
case bounds, cross-ratio elimination, height comparison and conversion
to ordered samples. The [probe](../../../scripts/probes/probe_paley_four_odd.py)
checks all 4,194,258 oriented subsets of sizes 2 through 20, all
64 choices of direct or two-pair representations, and 3,360 quadratic
identities. These checks do not formalize the geometric argument or
the extraction of the graph.
