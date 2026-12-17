# All grades at weight eleven for degrees 22 through 25

For a single primitive fourth-order equation $H$ of derivative weight
11 and last degree $q\in\{1,2\}$ the table bounds its regular
trajectories at **722,349,000 agreements**. Thus the bounds also
apply at 722,350,000. There is no extra grade or excess condition.

| Total jet degree $d$ | Upper bound for either $q$ |
|---:|---:|
| 22 | 1115933921564352786027242097853071404 |
| 23 | 1168514507403916009043320090468024366 |
| 24 | 1221095093243479232059398083082977328 |
| 25 | 1273675679083042455075476075697930290 |

Use the [packed scalar setting](coupled-incidence.md#1-fields-degrees-and-the-primary-input)
with one centre, any positive interleaving width and any injective
grid of $n=2^{30}$ sites over a prime field of order at least the BLS
scalar prime. Require $H$ irreducible over the function field and
polynomial trajectories $f$ of degree at most $D=2^{29}-1$ with
nonzero evaluated last partial. Each bound is below the
[residual population](residual-synthesis.md)
$R=146759943553630590310599705471681762236$ from the 722-million
census. This written comparison eliminates eight triples from that
census. The other triples need separate estimates to give a global
agreement bound.

## One coefficient for all marked trajectories

Choose any $A=722349000$ hits $I_f$ per trajectory once. Write
$\Delta=dD-11+e$ for the degree with weights $1,D,D-1,\ldots,D-4$
on $X,Y_0,\ldots,Y_4$. Put $\gamma=A-D+4=185478093$. At a marked
hit the evaluated last partial has order at least $g_a-1$ for
free forward order $g_a$. Its degree is at most $\Delta-D+4$, so
$$
 u_f=\Delta+\gamma-\sum_{a\in I_f}g_a\ge0.
$$

As in the [higher-weight argument](higher-weights.md#reducing-five-weights-to-one-calculation),
choose a shortest monomial of weight 11 in the positive slots with
nonzero coefficient $B(X,Y_0)$. Write $r$ for its length. Then
$3\le r\le11$ and $11\le3r+q$. We include $r=3$ also for $q=1$.
Exclude the at most $d-r$ polynomial roots of $B(X,f)=0$.
Factor $B$ into content and primitive squarefree groups of exact
multiplicity $\lambda_i$ and ordinate degree $t_i$. The partition
$\pi'$ lists each $\lambda_i$ exactly $t_i$ times. Delete the
groups with $t_i=1$ to obtain $\pi$, and put $d_0=r+\sum\pi$.
For grade $\mu$ the maximum of $3t+2x$ on monomials of total jet
degree $t$ and positive length $x$, the leading ordinate term gives
$$
 d_0\le r+\sum\pi'\le d,\qquad
 \max(3d,3(r+\sum\pi')+2r)\le\mu\le3d+22.
$$

Use the [Newton faces and prices](nine-ranges.md#one-coefficient-and-its-newton-polygons)
with the length losses verified at weight 11 on 121 columns, 63
bands and 170 targets. For any distribution on the remaining
trajectories put $p_a=\Pr(a\in I_f)$, $\alpha=A/n$ and
$V=\sum_a(p_a-\alpha)^2/n$. Each removed group costs at most
$D+E_i$ before multiplicity by evaluation, with $E_i$ its
$(1,D)$-height minus $t_iD$. Thus the
[adjusted contact estimate](higher-weights.md#accounting-for-contact-and-width)
has constant part $(d_0-1)D+A+4-11$. Cancelling the paid heights
and content gives
$$
 \mathbb E u_f\ge B_\pi-2-QnV .
$$
Here $B_\pi,Q$ are the outputs of the [weight-nine price test](nine-ranges.md#price-verification)
at the new hit fraction, with the denominator $10^9$ already divided
out of $Q$. The subtraction of two accounts for weight 11. Each
local quadratic is checked at the endpoints and any interior minimum.

## Two deficit intervals

The [eight-interval estimate](nine-ranges.md#occupied-orders-in-eight-intervals)
uses $(m,W,v,c,h)=(320000,235968,429120,43904,1510720)$ for
order, weight, degree, last exponent and grade. Its curvature
bounds at 722 million still apply since the maximum positive
displacement decreases. The jet count $Z$, updated surplus $S$,
curvature parameters and order scale are
$$
 \begin{aligned}
 Z&=1744965331320349848948844,\\
 S&=1037172594646889134419393990017078892,\\
 J&=48212266267941704879/8,\quad K=12202524895087203112,\quad
 \ell=289547.
 \end{aligned}
$$

Let $L$ sum the support counts for positive shifts $j$, subtracting
$j(a,11,1,b)$ in degree, weight, last exponent and grade. The true
shifts dominate these choices. In particular $d\ge22$ applies even
when $d_0=3$, while $\mu\ge72+2r$ for $d_0\ge24$. This gives two
sections even for short retained coefficients.

| Condition | $a$ | $b$ | $U$ | $10^7 V_0$ | $L$ | Floors |
|---|---:|---:|---:|---:|---:|---|
| $d_0\le23$ | 22 | 66 | 16470000 | 3816 | 6136021812863055978573354252 | 242, 1806 |
| $d_0\ge24,\ r\le7$ | 24 | 78 | 11240000 | 2526 | 5951720053780426912656573535 | 279, 359 |
| $d_0\ge24,\ r\ge8$ | 24 | 88 | 8300000 | 1856 | 5853126869754642275292581891 | 226, 562 |

For $u_f\ge U$ use uniform order $m$. For $u_f<U$ every moment
row used below satisfies $B_\pi-2-QnV_0>U$, forcing $V>V_0$ for
every distribution in that interval. For its minimum-norm point
$p$ in the convex hull of hit indicators, first variation gives
$\sum_{a\in I_f}(p_a-\alpha)\ge nV$ for every member. Set
$z_a=\ell\sqrt{V_0/V}(p_a-\alpha)$ and $m_a=\lfloor m+z_a\rfloor$.
These orders are nonnegative since $\ell\le m$. Their sum on
each hit set is at least $(m-1)A+\lfloor n\ell V_0\rfloor$.
Displacements sum to zero with squared sum $n\ell^2V_0$ and
absolute sum at most $n\ell/12$ since $144V_0<1$.

For lower deficit endpoint $u$ the orders $(m_a-jg_a)_+$ at
shift $j$ lose at most $j(\Delta+\gamma-u)$ on each hit set.
The [telescoping signed quotient](seventeen-ranges.md#interpolation-in-each-range)
cancels the $\Delta$ term against degrees restored by multiples.
The two displayed floors divide the following respective margins
by $mZ$ and round down.
$$
 \begin{aligned}
 &S-(\gamma-U)L,\\
 &S+(\lfloor n\ell V_0\rfloor-A)Z
       -n(J\ell^2 V_0/2+K\ell/12)-\gamma L .
 \end{aligned}
$$
Strict positivity gives one proper section per nonempty interval.

## Coverage and signed comparisons

Reserve the 19 retained exceptions through $d_0=25$ from
[the earlier comparison](extended-higher.md#signed-comparisons).
Through $d_0=21$ use the [weight-nine prices](../../../scripts/probes/fourth_order_lists/nine_ranges.json)
with [higher-weight additions](../../../scripts/probes/fourth_order_lists/higher_weights.json).
For larger $d_0$ use the [later moment prices](../../../scripts/probes/fourth_order_lists/signed_7225.json)
with [their updates](../../../scripts/probes/fourth_order_lists/higher_7224.json).
An absent price uses the default diagonal rule in the weight-nine
test. Route a further 22 patterns failing the moment comparison to
the signed test, ten at $r=10$ and twelve at $r=11$, all at
$d_0=25$. These are the successful moment counts.

| $d_0$ | Rows | Compressed states | Minimum floor of $B_\pi-2-QnV_0-U$ |
|---|---:|---:|---:|
| 3–21 | 918 | 184986 | 27480823 |
| 22 | 230 | 84480 | 6038452 |
| 23 | 292 | 120107 | 4858615 |
| 24 | 334 | 162604 | 4929818 |
| 25 | 404 | 221459 | 655323 |

Enumerate all ordinary partitions of each possible ordinate degree
through $d-r$. Removing multiplicities occurring once gives exactly
the retained enumeration, checked separately for each $d$. Use
the full partition $\pi'$ in the 41 signed cases. The only nonempty
restoration is at $d=25$, $r=8$, $\pi=1^6 3^3$, adjoining one 2.
Its grades run from 91 through 97. Here exponents count repetitions.

Use the [signed quotient and group charges](signed-7225.md#groupwise-charges)
at actual $d,q$ and, for graded supports, actual $\mu$. In the
[notation of the signed test](signed-7225.md#signed-rows-and-population)
let $Y$ be the multiplier count, $z$ the last rank difference,
$M=10^9$ and $H_*$ the content price. For each integer grade
between the bounds above and both alternatives when a group is
centred, recompute the least nonnegative intercept
$$
 b=\max\left(0,\max_{\rm states}
 \left(\left\lceil Mzg/Y\right\rceil-H_*h_a-\sum_j u_jc_j\right)\right).
$$
Here $g$ is the Newton ceiling, $h_a$ the content order and $c_j$
the local charges priced at $u_j$. For a fixed loss the first
content order suffices since $Mz\le YH_*$. The group height prices
fit within $H_*\lambda_i$ and $H_*\le M$, absorbing excess against
$Me$. With constant budgets $B_j$ and signed surplus $F_0$, require
$$
 MF_0>Y\left(nb+H_*(d-r-\sum\pi')D+\sum_j u_jB_j\right).
$$
The slack term covers every partition with ordinate degree below
$d-r$. This comparison gives one proper section.

Use the [earlier signed rows](../../../scripts/probes/fourth_order_lists/extended_higher.py)
with the following changes.

* The 22 new patterns have no singleton groups. Use
  $(100000,80000,134800,16000,474000)$, $H_*=M$ and only diagonal
  prices $\lfloor M\lambda_i/(k_i(t_i-1))\rfloor$, where $k_i=2$
  for $t_i\ge11$ and 3 otherwise.
* For the four $r=11,\ d_0=24$ exceptions at $d=25$ use their
  degree-24 prices and supports, recomputing the multiplier for
  degree 25 and grades 94 through 97.
* For $d=25$ at $(r,\pi')=(8,1^{11}2^3),(8,1^8 2^4),(9,1^{15})$
  use $(100000,84026,135988,16964,480000)$ with the inherited prices.
* For $(d,r,\pi')=(24,6,1^{12}2^3)$ and $(25,8,1^9 2^3)$ retain
  their respective ungraded supports $(100000,79000,136000,16000)$
  and $(100000,84026,135988,16964)$. Centre on the multiplicity-two
  group. The [verifier](../../../scripts/probes/fourth_order_lists/early_eleven.py)
  gives both integer price vectors in each case in `change`,
  with the nonzero centred polynomial first.

| $d$ | Full patterns | Comparisons including centred branches | Minimum floor after division by $MY$ |
|---:|---:|---:|---:|
| 22 | 0 | 0 | — |
| 23 | 2 | 28 | 29389234 |
| 24 | 12 | 164 | 9086638 |
| 25 | 42 | 468 | 856665 |

## Population and replay

For a fixed $H$ the coefficient and its partition are fixed.
Thus at most two sections suffice in total, each of degree and
weight at most $(429120,235968)$. Apply the
[regular differential cut](primary-w-half.md#regular-proper-sections)
at actual degree $d$, with first filtration $(d,12)$. The conditions
$6A\ge n$, $10(A-D-1)\ge n$ and $2v<D+1-2600$ hold. Allowing $2d$
exceptions for coefficient roots and group means, the charge
$$
 \left\lceil \frac83(2^{29}+80)^3\phi(d,11;858240,471936)\right\rceil+2d
$$
gives the opening table and lies below the characteristic.

The default call checks the triple set and computes the charges.
Use the full replay for the length bands, masses, moment inequalities,
restored partitions and signed comparisons. Both take the residual
census and the cited geometric arguments as inputs.

    python3 -B scripts/probes/fourth_order_lists/early_eleven.py --full
