# A sharp correction threshold on arbitrary rational grids

The [four-site](paley-four-odd.md) and
[larger even sample](paley-odd-boundary.md) results keep a power
of the original sets by imposing a genericity condition. For a
different question we can keep **all the labels**. How large a
rational correction is needed to explain a positive fraction of
the products by squares in one number field?

The answer has a sharp threshold in the number of edges. We assume
the rational-point case of
[the truncated inequality in Theorem A of the Vojta manuscript](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex).
The deduction is written and conditional. We have not verified that
external proof.

## The result

Fix even $h,k\ge2$, $B>0$ and $0\le C<hk$. Take arbitrary disjoint
finite $U,V\subset\mathbb P^1(\mathbb Q)$, with
$m=\min(|U|,|V|)$. Let $K$ be any number field of degree at most
$m^B$, and fix $c\in\mathbb Q^\times$. Take independent uniform
samples of $h$ rows and $k$ columns with replacement. Put
$$
   F=\prod_{i\le h,j\le k}[x_i,y_j],\qquad
   \operatorname{sf}(q)=\prod_{\ell:\ v_\ell(q)\ {\rm odd}}\ell.
$$
The bracket is the determinant of any homogeneous lifts. For some
$\delta=\delta(h,k,C)>0$ we claim
$$
 \Pr\{\exists q\in\mathbb Q^\times:\quad
       \operatorname{sf}(q)\le m^C,\ cqF\in K^{\times2}\}
                     \ll_{h,k,C,B}m^{-\delta}.                       \tag{1}
$$
There is no height restriction. All choices except $q$ are fixed
before sampling. Even degrees ensure invariance modulo rational
squares under any common rational projectivity or change of
representatives.

For sharpness take $m$ even and $U=[1,m]$, $V=[m+1,2m]$ in the
integers. With probability $2^{-h-k}$ all rows are in the upper
half of $U$ and all columns in the lower half of $V$. Then
$0<F\le m^{hk}$ and $q=\operatorname{sf}(F)$ suffices with
$K=\mathbb Q$, $c=1$. So at $C=hk$ a positive proportion is
possible. For a prime $p>2m$, at least half the samples on those
halves are already squares modulo $p$ by the even-moment identity
below.

## Two counting observations

Let $G$ be the kernel on rational square classes upon extending to
$K$. It has dimension at most $B\log_2m$ over $\mathbb F_2$, since
$j$ independent classes would give a multiquadratic subfield of
degree $2^j$. We use only this dimension bound. Write
$w(g)=\log\operatorname{sf}(g)$ for a rational class. This is
subadditive and ignores its sign.

Every coset of $G$ contains at most $m^{o(1)}$ classes of weight
at most $D\log m$, for each fixed $D$. Choose pivot coordinates
among the sign and prime valuations modulo two to give an injective
projection on that coset. There are $O_B(\log m)$ coordinates.
For any set $S$ of that many primes the number of integers up to
$m^D$ supported on $S$ is, for fixed $0<a<1$, at most
$$
 m^{aD}\prod_{\ell\in S}(1-\ell^{-a})^{-1}=m^{aD+o(1)}.
$$
Indeed the logarithm of the product is
$O_a(1+\sum_{j\le |S|}j^{-a})=o(\log m)$. Let $a$ decrease to
zero. Apply this to the product on the prime pivots and include
at most two signs. The integer version allowing prime powers will
also be useful.

Second, an event of probability $\rho$ on a row tuple and a column
tuple holds for **every** pair among $a$ independent row tuples
and $b$ independent column tuples with probability at least
$\rho^{ab}$. Apply Jensen to the $a$-th power of the common row
probability conditional on the columns, then to the $b$-th power
of the column probability conditional on a row. Sampling here is
with replacement. All label collisions within either side together
cost $O_{a,b,h,k}(1/m)$, charged after applying Jensen.

We also use that any fixed proper algebraic exception on a fixed
number of labels has probability $O(1/m)$. Take a nonzero defining
polynomial in affine coordinates and apply the grid zero bound
by induction on its variables, charging a possible infinity in
each slot separately. This is uniform in coefficients at bounded
degree.

## When one chart has bounded height

In a fixed rational chart require every sampled point to have
primitive sup norm at most $m^A$ for a fixed $A>0$. Write $\rho_A$
for the probability of this event together with success in (1),
using the original denominators. We bound it uniformly in the chart.

Choose $L$ a sufficiently large fixed multiple of $h,k$ and test
all $(L/h)(L/k)$ blocks of one $L$ by $L$ grid sampled as above.
The all-success probability is at least $\rho_A^{L^2/(hk)}$.
Discard collisions.

### Only a linear budget for repeated prime factors

Use the [diagonal compactification of Li](https://arxiv.org/pdf/math/0611412#page=2)
for all $2L$ coordinates, without normalizing any of them. Blow up
clusters of three or more labels in decreasing order of size.
Let $D$ be the reduced union of **strict transforms of the mixed
pair diagonals**, a normal crossings divisor. Let $H$ be the big
pullback of the sum of the coordinate hyperplanes. Then
$K_X\sim -2H+E$ with $E$ effective and supported on the boundary.
Outside a fixed proper closed subset, the assumed inequality with
tolerance one gives
$$
                  h_D-N^{(1)}(D)\le 3h_H+O_L(1).
$$
A prime is private to a mixed pair if it is outside the finite set
of excluded primes and divides only this determinant among **all**
pairs of labels, including same-side pairs. Here and below we use
primitive representatives. Such a configuration meets just one pair
diagonal at that prime, away from the blowup centers. Its local order
is exactly the determinant valuation. The contribution to the
untruncated height minus the truncated count is nonnegative at the
other good primes. At the omitted places the local heights are bounded
below since the divisor is effective. As $h_H\le2AL\log m+O(1)$,
$$
 \sum_{i,j}\ \sum_{\ell\ {\rm private\ to}\ (i,j)}
          (v_\ell([x_i,y_j])-1)\log\ell
                        \le6AL\log m+O_L(1).                         \tag{2}
$$
The exceptional probability is $O_L(1/m)$ by the grid zero bound.

### A private part on almost every edge

For a successful block choose a correction and put $g=[qF]$ in
the coset $[c]^{-1}G$, using brackets with one argument for square
classes. All these possible $g$ have weight at most
$(C+2Ahk)\log m+hk\log 2$. Hence there are only $m^{o(1)}$ of them.

Consider one edge and one such $g$. Call the endpoint of larger
or equal norm $x$ and fix all labels except the other endpoint $y$.
Take $S$ to include all primes of determinants among the fixed
labels, all primes of $\operatorname{sf}(g)$ and the excluded primes.
Its size is $O(\log m)$. Every prime outside $S$ dividing $[x,y]$
is private. Otherwise some third label would coincide with $x$
modulo that prime, since primitive vectors give points at every
prime.

Put $\eta=(1-C/(hk))/2$. If the part of $|[x,y]|$ outside $S$ is
smaller than $m^{1-\eta}$ there are at most $m^{1-\eta+o(1)}$
possible determinant values, using the integer count for the
$S$-part. For each signed determinant value there are at most three
possible vectors $y$ of norm at most that of $x$. Indeed two solutions
differ by an integral multiple of primitive $x$, and one coordinate
of $x$ attains its norm. Count both orientations and sum over the
$m^{o(1)}$ possible classes **before** imposing any further success
requirements. Thus except for probability $m^{-\eta+o(1)}$, every
edge in an all-success grid has private valuation mass outside its
block's $\operatorname{sf}(g)$ of at least $(1-\eta)\log m$.

At a positive order $v$, $\mathbf1_{v\ {\rm odd}}\ge v-2(v-1)$.
By (2) the total logarithmic weight of these odd private primes is
at least
$$
             ((1-\eta)L^2-12AL)\log m-O_L(1).
$$
Every such prime must occur in the squarefree part of the correction
for its own block. The corrections together cost at most
$CL^2\log m/(hk)$ since no prime was counted on two edges. Choose
$L>12A/\eta$. This is impossible for large $m$, proving
$$
             \rho_A^{L^2/(hk)}\ll m^{-1}+m^{-\eta+o(1)}.             \tag{3}
$$

## Removing the height assumption

The following step uses the logarithm of the kernel size for widely
separated heights and its cardinality inside a single range. A
single exceptional-tuple estimate of order $1/m$ would be too weak
to compare with $m^{-B}$.

Let $r=4\operatorname{lcm}(h,k)$ and $b=r^2/(hk)$, an even integer.
Take $r/h$ row tuples and $r/k$ column tuples. Call this larger
$r$ by $r$ sample a block $P$. Write $\rho$ for the probability
in (1). All $b$ tests succeed with probability at least $\rho^b$.
Discard repeated sites at cost $O_r(1/m)$. Normalize the first
three rows to $0,1,\infty$ and let $H(P)$ be the sum of the
logarithmic heights of the moving labels. Write $f(P)$ for the
product of all mixed determinants. For each successful block fix
a class
$$
                g(P)=[q(P) f(P)]\in G,\qquad
                w(q(P))\le bC\log m,                                \tag{4}
$$
by multiplying the corrections. The common twist disappears by
evenness of $b$.

### One truncated count on a product

For every fixed $j\ge1$, outside a proper closed subset of the
space of $j$ blocks, the [odd-boundary estimate](paley-odd-boundary.md#a-divisor-calculation-on-configurations)
gives
$$
       w\left(\prod_{\nu=1}^j f(P_\nu)\right)
            \ge \alpha\sum_\nu H(P_\nu)-O_{r,j}(1),
       \qquad \alpha=\frac1{3(2r)^3}.                               \tag{5}
$$
Indeed take the product of the smooth compactifications, the sum
of the pulled-back odd boundaries and the sum of the height
divisors. The latter is big, being pulled back by a birational map
from the product of the coordinate spaces. The canonical class
and the effective inequalities add. The boundary is still reduced
normal crossings. At each prime the total contact has the parity
of the valuation of the product, so the same truncation step holds
at crossings between factors. Apply Theorem A with tolerance
$\alpha/2$. The exceptional set pulls back to a proper set on the
original labels by dominance. In the other direction primitive
normalized determinants give $w(f(P))\le rH(P)+O_r(1)$.

### Very different heights

Choose $A>1$ so large that $bC/A<\alpha/4$. For blocks with
$H(P)>A\log m$ discard the single-block exception in (5), at cost
$O_r(1/m)$. Equations (4) and (5) now give
$$
                \alpha H(P)/2\le w(g(P))\le 2rH(P)                  \tag{6}
$$
for large $m$. At most $O_{r,B}(\log m)$ of the dyadic intervals
$(T,2T]$, starting at $T=A\log m$, can occur. Partition the
indices of the intervals modulo a fixed integer large enough that
weights from successively occupied intervals in one part increase
by a factor greater than three. Choosing one class from each gives
independent classes. In any dependence the largest weight would
exceed the sum of all the others, impossible by subadditivity.
Apply the dimension bound on $G$.

### Comparable heights

Suppose a single such range of successful blocks has probability
$s\ge m^{-1/2}$. Draw $2l$ independent blocks from this conditional
distribution, for a fixed $l$ to be chosen. We retain a subsequence
on which (5) applies at its actual length.

For each $1\le j\le2l$ choose a nonzero polynomial covering the
exceptional locus of (5) in the original affine labels. We may
discard occurrences of infinity in the original chart at the start
of the large-block argument for $O_r(1/m)$. Include denominators
and collision factors. Starting at the longest length and working
backwards, multiply the polynomial at length $j-1$ by one nonzero
coefficient of the length-$j$ polynomial viewed in its last block.
The length-zero condition is just a nonzero constant. Append a
block precisely when the polynomial at the new length is nonzero.
Thus the next test is always a nonzero polynomial in a fresh block.
Its conditional failure probability given the past is
$O_{r,l}(1/(ms))=O_{r,l}(m^{-1/2})$ by the original Cartesian grid
bound and conditioning.

If $R\ge1$ blocks are retained, the weight of their product of
$g$-classes is at least $\alpha RT/2$ by (4) and (5) for large
$m$. For the $S=2l-R$ rejected blocks the weight is at most
$4rST$ by (6). Thus a product equal to the identity requires
$S\ge 2l\gamma$ with $\gamma=\alpha/(\alpha+8r)$, also when $R=0$.
A union bound on the rejected positions and successive conditioning
give
$$
      \Pr\left\{\prod_{\nu=1}^{2l}g(P_\nu)=1\right\}
                          \ll_{r,l}m^{-\gamma l}.
$$
On the other hand this is the collision probability of the two
independent products of length $l$, since each class is its own
inverse. It is at least $1/|G|\ge m^{-B}$ by Cauchy–Schwarz.
Choose $l>B/\gamma$. This contradiction shows that every range
has mass below $m^{-1/2}$. Only the constants and the point from
which the estimates hold depend on this choice of $l$.

### The bounded chart that remains

For a successful block with $H(P)\le A\log m$, fix the first three
row labels. These determine a common chart in which all moving
labels have primitive norm at most $m^A$. In particular the **last**
row tuple and the first column tuple form a successful small
rectangle in this chart. They are independent of the fixed anchors
under the original sampling, since $r-h\ge3$. Apply (3) with its
original denominators. Averaging over anchors and summing the
previous exceptions gives
$$
       \rho^b\ll_{h,k,C,B}
              m^{-1}+m^{-1/2}\log m+m^{-\eta hk/(2L^2)}.
$$
This proves (1), including $h=k=2$.

## How much freedom to change lifts?

A single lift per label can be relaxed to a menu of at most
$m^\tau$ lifts per label, with $\tau<\delta/(h+k)$. Even if allowed
to choose from each menu after seeing the sample, success still has
probability $O(m^{(h+k)\tau-\delta})$. In fact a uniformly random
independent choice at each label realizes a successful assignment
with conditional probability at least $m^{-(h+k)\tau}$ whenever
there is one. Apply (1) to each such global choice and average.
Here repeated occurrences of a label must use the same lift.

The qualification matters. At $h=k=2$ every modular-square sample
of four distinct labels admits some rational-square lift if we
can choose anew without a menu bound. Send the rows and first
column to $0,\infty,1$ over the field. The determinant product
then has the class of the other column $z$. Choose an integer
$a$ with $a^2\equiv z\bmod p$ and use the rational labels
$0,\infty,1,a^2$. Lifting the inverse transformation to an integer
matrix invertible modulo $p$ restores the original reductions and
preserves this rational square. Repeated rows or columns already
give squares. Thus existence for individual four-cycles says
nothing about a consistent assignment.

## Interpretation at the specified prime

For arbitrary disjoint field sets and any fixed lifts, put
$M_{xy}=\chi_p(x-y)$. The even powers remove the projective
scalings and give
$$
 \mathbb E\chi_p(F)=
 \mathbb E_{y_1,\ldots,y_k}
       \left(\mathbb E_x\prod_j M_{xy_j}\right)^h
       \ge|\mathbb E_{x,y} M_{xy}|^{hk}.
$$
Every determinant is a unit at $p$ in primitive coordinates.
At least half the samples are squares modulo $p$. Explaining a
fixed positive fraction of those samples by (1) therefore needs a
field whose degree exceeds every fixed power of $m$ as $m$ grows.
This also shows why the result does not bound the displayed
expectation from above. The kernel of reduction to the two local
signs has no such size constraint.

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/PaleyCorrectionBudget.lean)
proves grid amplification for arbitrary finite types, the valuation
and budget inequalities, collision lower bound and rejection
arithmetic. The [exact probe](../../../scripts/probes/probe_paley_correction_budget.py)
checks 186,200 distinct grids, 15,444 private-part tests and 4,368
cutoff examples. In one case of positive amplified mass, none of
the 4,900 distinct grids succeed. This illustrates the necessity
of charging the repetitions after Jensen. The geometric and
asymptotic arguments remain written.
