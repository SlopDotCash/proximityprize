# One more agreement at rate one quarter with four reserved fibres

**Written argument and exact integer probe.** Suppose a finite field has size
$q\le2^{255}$ and contains a smooth domain of length $2^{30}$. At rate $1/4$
the first MCA failure at tolerance $2^{-128}$ is at most **792,723,456 errors**.
This saves one physical site over [the padded lift](padded-deep-mca.md) in this field
range. The savings matter most near the top of the range. Smaller fields can have
much stronger independent bounds. This is an upper bound only. No Lean verification
of the extra site is claimed.

## Where to put an extra agreement

Write $m=2^{22}$ and $Y=X^m$. By scaling the physical domain we may take its power
values to be $V=\mu_{256}$, with each value occurring $m$ times. The characteristic
is odd. Let $A=\mu_4$ and choose $T\subset V\setminus A$ of size 66. Its monic
locator is $L_T(Y)$. At a fixed constant term $c=L_T(0)$ use the polynomial
$$
 f_T(Y)=(Y^{66}+c-L_T(Y))/Y
$$
of degree at most 64. On $T$ it agrees with $u(Y)=(Y^{66}+c)/Y$. The locators
are all distinct. On each reserved fibre we can assign a different target value of
$f_T$ at every physical site. The aim is to cover a large family by one such agreement
per member while leaving $m-1$ sites for common roots. This applies the
[distributed anchor idea](quarter-locator-reweighting.md) to a list of dimension
**65 before taking the divided difference**.

Choose $s=3m/8=1,572,864$ signatures at each anchor as described below. Each needs at
most two slots for a fixed $c$. Thus $4(m-2s)=m$ sites remain on the reserved fibres.
Pick any $m-1$ of these, and let $H$ be their monic locator in $X$. For each selected
signature at an anchor $a$, give the corresponding one or two slots the targets
$(a^{66}+c-v)/a$ for the possible values $v=L_T(a)$. Let $u_x$ be that assigned
target or $u(x^m)$ elsewhere.

If $z$ is outside $V$, receive the two rows $H(x)u_x/(x^m-z)$ and $H(x)/(x^m-z)$.
For scalar $-f_T(z)$ the message
$$
 H(X)\left.\frac{f_T(Y)-f_T(z)}{Y-z}\right|_{Y=X^m}
$$
has degree at most $64m-1$ and agrees on the $66m$ ordinary sites above $T$,
the $m-1$ common roots and at least one additional assigned slot. These sites are
disjoint. The direction has no degree-$<64m$ representative on that support, since
clearing its denominator would force a polynomial multiple of $X^m-z$ equal to
the nonzero $H$ of degree $m-1$. The root count for this identity uses
$67m>65m-1$. Thus each distinct scalar is MCA-bad at $189m=792,723,456$ errors.
The usual width-one padding preserves these witnesses at every positive width.

## Encoding a signature

Fix a primitive 256th root $\zeta$. For an anchor $a=\zeta^k$, use relative exponents
$j$ with $a\zeta^j\in T$. The ordinary sites have $64\nmid j$. Pair $j$ and
$-j$ in the standard reciprocal tree. The node $\{j,-j\}$ has children represented
by $j/2$ and $128-j/2$ when $j$ is even. The top node $\{64,192\}$ has zero
occupancy. Leaves are the 64 odd pairs. Write $e$ for the vector of root-to-leaf
occupancy sums. For $U_j=(1-\zeta^j)(1-\zeta^{-j})$, the identity
$U_{2j}=U_jU_{128-j}$ gives
$$
 L_T(a)^2=(-1)^{66}a^{66}c\prod_{\ell\text{ leaf}} U_\ell^{e_\ell}.
$$
In particular $e$ fixes at most two values at fixed $c$. Use only vectors that
are constant on each sibling pair of leaves, with each common value in $\{3,4\}$.
There are $2^{32}$ such vectors. The sum of the 64 entries is even. All internal
nodes have even leaf count, so an even number of sites of $T$ have odd exponents.
Consequently $c$ has only 128 possibilities. Translating by an anchor preserves
this parity and permutes the ordinary sites.

## Correcting for overlaps

For each candidate vector $e$ at one anchor, let $U(e)$ count its 66-subsets before
fixing $c$. We upper-bound how many of those could have any allowed vector at a
second anchor. We do not need exact pairwise intersections.

* For the opposite anchor, translating by 128 swaps every occupied node with its
  sibling. In a subtree with four leaves, let $x,y$ be the two child occupancies and
  $l,l,r,r$ the prescribed leaf sums. Leaf occupancies within each sibling pair
  coincide. The difference of the two new pair sums is $l-r-2(x-y)$ because
  ancestors common to all four leaves contribute equally. It must lie in
  $\{-1,0,1\}$. Let $O(e)$ count the original masks satisfying all sixteen such tests.
* For either quarter-turn anchor, the two required equalities of sibling leaf
  occupancies around the respective anchors force opposite *sites* to have equal
  membership on every odd quadruple. Indeed, in the order
  $j,-j,128+j,128-j$ their four indicators satisfy
  $a+b=c+d$ and $a+d=b+c$, whence $a=c$ and $b=d$ in integers.
  Thus the number of orientations for a sibling leaf pair with occupancy $x$ on
  each node drops from $\binom2x^2$ to $\binom2x$. Write $Q(e)$ for the count
  with just this restriction.

Select the $s$ highest scores $4U(e)-2O(e)-4Q(e)$ and use the same vector family in
relative coordinates at every anchor. Ties are immaterial. Within one anchor
different vectors are disjoint. For each of the two opposite pairs and four adjacent
pairs count overlaps from just one endpoint, forgetting the other vector. The first
two terms of inclusion-exclusion then give the sum of these scores as a lower bound
on the number of **distinct** subsets in the union.

## Exact count and collision budget

[The verifier](../../../scripts/probes/probe_quarter_padded_anchor.py) counts by
subset size in the reciprocal tree. All counts use integer arithmetic.
For a given inherited occupancy $h$, a node of occupancy $x$ contributes
$\binom2x Z^x$ times the product of its child polynomials at $h+x$.
For a four-leaf block the loop over the three internal occupancies fixes all four
leaf occupancies. This is also where the two overlap cuts are applied. The top
node has occupancy zero. Swapping children leaves these three counts unchanged.
There are 26,796 orbits of the binary labels on 32 sibling pairs. Joining two
different child types multiplies the product of their orbit sizes by two.
This gives every score with its multiplicity, including partial use of a tied orbit.
The probe exhaustively checks each block formula on 14 sites and unpacks the
polynomials before the last convolution to avoid carries.

| Sum over selected signatures | Value |
|---|---:|
| $\sum U$ | 5,888,254,139,253,195,150,710,231,567,869,808,935,050 |
| $\sum O$ | 2,577,469,154,278,345,318,793,672,152,006,332,266 |
| $\sum Q$ | 572,965,946,053,376,818,464,905,335,781,495,434 |
| $4\sum U-2\sum O-4\sum Q$ | 23,545,569,754,920,010,404,929,479,305,832,097,093,932 |

One product class therefore has at least
183,949,763,710,312,581,288,511,557,076,813,258,547 members.
With $B=\lfloor q/2^{128}\rfloor\le2^{127}$ retain
$K=B+\lfloor B/32\rfloor+1$ of them. If $B=0$ one label suffices.
Otherwise $K\le3B$, $K-B>B/32$ and $q-256\ge2^{127}B$.
Hence $64\binom K2<(q-256)(K-B)$. Averaging pair collisions over $z\notin V$
gives more than $B$ distinct values $f_T(z)$ at a common $z$, as required.

The same signature family does not reach the full $2^{128}$ label budget.
Even its four raw counts before removing overlaps, divided by 128, are
below that target. This limits the averaging certificate. It does not rule out a
more concentrated product class or a different choice of vectors.

Run `python3 scripts/probes/probe_quarter_padded_anchor.py`.
