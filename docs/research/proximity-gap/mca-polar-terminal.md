# Bounding one regular factor after compression

Use $n=2^{30}$, $k=2^{29}$, $D=k-1$, $A=727690000$, $\gamma=A-D$
and the budget B in [the polar calculation](mca-polar-compression.md).
For each assigned irreducible third-order factor f with index w,
jet degree d and height h in the table, **fewer than $wB/31$**
distinct labels are strictly assigned to f and regular on the full
assigned squarefree third-order product.

| w |3|4|5|6|7|8|9|10|11|12|
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Maximum d |37|36|34|32|30|27|24|19|13|5|
| Maximum h |1393|1357|1327|1295|1254|1218|1180|1131|1088|1042|

The smaller primary degree table allows us to spend more of the
exceptional label budget on each remaining factor. A single test
based on coefficient multiplicity still fails on some partitions.
Two remedies are useful. The costs of the discriminant and of
evaluation at the mean differ when the roots approach a site at
different rates. Also a coefficient of a longer monomial can carry
information about a shorter one, even after the latter has been
split into factors. The [resultant estimates](mca-polar-resultants.md)
exploit this dependence.

## 1. Spaces and local ranks

Use [the two marked orders](mca-two-mark-bounds.md#1-what-can-vary-over-the-grid)
with the height in the table replacing 1640. Choose the shortest
coefficient of length j at index w before determining its partition.
At $w=4,j=2$ give priority to the divided-jet monomial $Y_1Y_3$.
Write $H_0=C_0Q\prod P_m^m$ as there, with
$\lambda=\deg_{Y_0}Q$. Keep A marked hits per label and the original
nonjoint support for the locator estimate. For each factor use
$\delta=\Delta(f)$, free chart order g and ordinary centered order i
of Q. At a regular witness the last partial of f is nonzero. After
the locator discard we have

    δ ≥ D max(d,4),       0 ≤ g ≤ d+w,        0 ≤ i ≤ λ,
    Σ_marks g ≤ δ+γ,      Σ_marks i ≤ Δ(Q),   Δ(Q) ≥ λD.

Use seven caps $(H,V,W,L,F,U,Z)$ in this section. For a scalar
exponent a and jets with exponents $(s,i',j',l)$ write
$x=i'+j'+l$, $t=s+x$, $I=i'+2j'+3l$. The respective grades are

    a+t,    t,    I,    l,    t+x,    j′+2l,    j′+l.

A zero among the last three caps omits that restriction. Subtract
the **actual maxima** $(h,d,w,\ell,t_0,u,z)$ of f in active
coordinates to get the inner space. These linear grades add under
products by taking top forms. To enumerate u and z, retain all
positive monomials of index below w and those at w of length at
least j with $l\le\ell$. Impose the candidate upper bounds and check
that the retained set attains each of $\ell,u,z$ as applicable and
has a term of length j at w when j is specified. The tests do not
require simultaneous attainment. This covers the actual pair since

    2ℓ ≤ u ≤ floor((w+ℓ)/2),   ℓ ≤ z ≤ floor(w/2).

For each jet tuple in a space take the slacks
$e=W-I$, $f_0=L-l$, $a_0=U-j'-2l$, $b_0=Z-j'-l$. Set

    p = min(s,e,F−t−x),       B′ = min(2a₀,a₀+f₀,j′+a₀,2b₀,b₀+f₀),
    G = min(3p,2p+f₀, floor((6e+3i′)/4), floor((4e+2i′+f₀)/3),
            e+i′+f₀,e+i′+j′,p+B′,floor((2e+i′+B′)/2)).

Omit terms involving inactive caps. This is
[the interval formula (2)](taylor-intervals.md) after removing
the common power of the centered value jet at fixed t. In fact
$x\le\min(t,F-t)$ there, giving the extra slack $F-t-x$ in p.
Use [pooled degree lifts](mca-pooled-degrees.md) for the free
chart. Sum $H+1-t$ times

    1,     t,     max(0,q−s−G)

to obtain the population N, jet moment J and rank $R(q)$.
Write $K,J',R'$ for the corresponding inner values and $M=N-K$.
The [replay](../../../scripts/probes/probe_mca_polar_terminal.py)
introduces one extra integer coordinate for the summand. For the rank,
count marks from 1 through $q-s$ and subtract those also at most G.
It distributes the minima into linear inequalities and sums the
lattice points by vertex cones as in the
[previous rank calculation](mca-nested-discriminants.md). All
denominators are cleared exactly.

## 2. Signed comparison

Use [the complementary minor](mca-nested-discriminants.md#2-a-determinant-on-the-quotient)
or the [degree cutoff argument](mca-signed-dimension.md).
If there is no proper section on the retained witnesses, the minor
has degree at most $D(J-J')-K\delta$ and order at least
$m_y q-R(q)+R'(q-g)$ at a site with $m_y$ of the M selected rows
marked there. Put $\mathcal L=D(J-J')$ and choose
$0\le\eta\le\theta$ with $0<M\theta\le K$. For the direct comparison
set $q=b-\theta g$ and check

    M(bA−θγ) + (K−Mθ)D max(d,4) − ℒ + n[R′(q−g)−R(q)] > 0.

Otherwise take a site credit C of average at most $\delta-\Delta(Q)$
as in §3 and set $q=b-(\theta-\eta)i-\eta g$. Check

    M(bA−ηγ) + (K−Mθ)Dλ − ℒ + (K−Mη)C + n[R′(q−g)−R(q)] > 0.    (1)

These suffice by [summing the marked bounds](mca-two-mark-bounds.md#2-a-single-signed-comparison).
The coefficients, caps and intercept are fixed for the factor
before testing sites. At fixed local data the expressions with
the actual ranks are affine in h because $H-h\ge V-d$. Thus it
suffices to bound each from below at both endpoints, even if the
lower bounds used there differ.

The [whole Newton cuts](mca-nested-discriminants.md#4-contact-using-whole-newton-edges)
give $g\le i+x_0$. Here $x_0$ is the minimum over cuts at each
distinct positive clipped order and at one of

    c + s₀ + r₀ + t_j(c+s₀),

with $c=\operatorname{ord}_y C_0$, $s_0$ the sum strictly below
the cut, $r_0$ the count at or above it, including multiplicities,
and $t_j$ the recovery offset. The replay checks recovery in both
bases for the needed indices through nine. It enumerates each
reduced slope $a/b$ in $(0,1)$ in packets of b roots by integrality
of the edge endpoints.

For $\eta>0$ check every g and i using the minimum of
$C+n\max(0,g-i-x_0)$ over options with $0\le c\le j$.
After j each additional unit of c adds one to $x_0$ and n to C,
so this bounds the true credit from below. For $\eta=0$ test
$g=i+x_0$ with the supporting line of $R'$ at
$q-i-\lfloor(735(d-\lambda)+500)/1000\rfloor$ or the exact rank.
The checked supporting slope is between zero and K and all exact
slopes lie in that closed interval. Thus the extension beyond j
is also paid in this case. The direct test enumerates g independently.

## 3. Allocating degree between scores

The ordinary and nested discriminant credits in
[the earlier proof](mca-nested-discriminants.md#3-a-degree-credit-averaged-over-the-grid)
apply without changing their degree estimates. The following option
combines three scores without nesting. For a group of degree v,
write $E_v=\Delta(P)-vD$. Use clipped root orders $z_i$ and, for
a distinct group of degree s, $z'_j$. Define

    T_v   = Σ_{i≠j} min(z_i,z_j) − v(v−1)/2,
    F_v   = 2(Σ_i z_i) 1_{all positive} − v,
    X_v,s = 2 Σ_{i,j} min(z_i,z′_j) − vs.

The subscripts refer to particular groups even when their degrees
agree. The averages of the three scores multiplied by D cost at most
$(v-1)E_v$, $vE_v$, $sE_v+vE_s$ respectively. For the first use the
binary discriminant of degree at most $(v-1)(vD+2E_v)$ as in the
earlier proof. For the third, take the resultant of the two coprime
groups. Its degree is at most $vsD+sE_v+vE_s$. Integral primitive
binary root pairs make every local determinant integral, with order
at least the minimum clipped order since positive orders have unit
denominators. This proves the cross estimate even at poles.

For the middle bound write $P=\sum a_iY_0^i$ and evaluate at the
mean $\mu=-a_{v-1}/(va_v)$. The expression

    (v a_v)^v P(μ) / a_v

is polynomial. In the last summand the leading coefficient cancels
the denominator, and every other summand already contains a factor
$a_v$ before division. Since $\deg_X a_i\le(v-i)D+E_v$, expansion
gives degree at most $vD+vE_v$. The polynomial is nonzero since
there is no rational root. If all clipped orders are positive, the
centered mean has integral order at least one as an element of the
base function field. Each difference from it has order at least
the root's clipped order. Otherwise use the bound zero. All three
estimates now follow by summing orders and using $2D\le n$.
[Lean checks the mean bound](../../../ArkLib/Research/ProximityGap/Frontier/McaClearedMean.lean)
for a squarefree group without rational roots, including the local
orders and the sum on the same grid charts as the discriminant.

For group i with degree $v_i$ and multiplicity $m_i$, choose nonnegative
weights $\alpha_i,\beta_i,\chi_{ij}=\chi_{ji}$ in millionths with

    (v_i−1)α_i + v_i β_i + Σ_{j≠i} v_j χ_ij ≤ m_i.

The credit is $jD+nc+D\sum m_i v_i$ plus the floor of

    D [Σ_i (α_i T_{v_i} + β_i F_{v_i}) + Σ_{i<j} χ_ij X_{v_i,v_j}].

Its mean is at most $\delta-\Delta(Q)$ by the factorization of
$H_0$. The replay uses the mean in degrees 2, 3, 4, 9, 10 and 14.
There are 497 partition instances with a nonzero cross weight.

## 4. The ten remaining comparisons

Cases below are keyed by $(w,d,\ell,t_0,j,\lambda)$. A comparison
can be used for just one pair of maxima when it covers all pairs.

* At $(4,12,1,15,2,0)$ with a doubled quintic use
  [the last partial and a resultant](mca-polar-resultants.md).
  At $(5,14,1,17,3,0)$, $(5,14,1,18,3,0)$, $(5,15,1,18,3,0)$
  and $(5,15,1,19,3,0)$ with a squarefree group of degree $d-3$,
  use the two fractional slopes in the same note.
* At $(7,19,2,24,3,1)$ with a tripled quintic split h into
  19–100, 101–400, 401–800, 801–1050, 1051–1254. Use (1) on each
  interval, with its upper height for graph pricing and the full
  1254 for the locator. The least normalized floor is 121.
* At $(7,20,2,25,3,2)$ with a tripled quintic, the two pairs
  $(u,z)=(4,2),(4,3)$ exhaust the maxima. Separate choices for
  (1) give minimum floor 44,915.
* For $(7,20,\ell,t_0,3,0)$ with a simple quadratic P and a tripled
  quintic take $(\ell,t_0)=(1,25),(2,24),(2,25)$. A further shift
  is available from the ordinary centered order e of P.

For this last shift apply the [locator estimate](mca-mixed-graph.md)
to QP in one discard. Its ordinate degree is at most d and total
scalar and ordinate degree at most h by the coefficient factorization.
On each remaining witness $\sum_{\rm marks}e\le\Delta(P)$ and
$0\le e\le2$. Retain P in the packets for contact. Replace q by
$q-se$ for $s>0$ and subtract $2MsD$ on the left of (1). Use

    C = 20D + nc + floor(D(α T₂ + β T₅)),
    (θ−η)α ≤ θ−η−s,    θ>η,    4β ≤ 3.

Indeed $K-M\eta\ge M(\theta-\eta)$ gives
$(K-M\eta)(1-\alpha)\ge Ms$. Thus the unspent quadratic excess
pays for $MsE_2$ and the subtracted term pays for the rest of
$Ms\Delta(P)$. Enumerate e separately before minimizing credit
at fixed e. This proves the shifted comparison with least floor
1,462 over the three choices.

## 5. Graph price and exhaustion

With a section outside the multiples of f, apply the
[regular graph and persistence estimates](mca-two-mark-bounds.md#4-a-smaller-regular-graph-for-last-exponent-one-or-two).
Write $h_*$ for the height bound used in the graph. For $w<5$
use [the free linear graph](mca-nested-discriminants.md#5-bounding-the-labels)
with $h_*-1$ in place of 1498. Otherwise put $c=w$ for
$\ell\le2$ and $c=\max(10,w)$ for higher powers. Set
$b=\max(d,c+2)$ and

    Y = (h*,b,c),       E = (h*−1,b−1,c−2),     O = (h*−1,b−1,c−3),
    G = (h*,b,c+1),     I = (h*−2,b−2,c−6),     R = (h*−3,b−3,c−9).

Write $[a,b',c']$ for the polarization with first two slots
$(H,V,W),Y$ fixed. Use $[E,E,E]$ plus $[O,E,E]$ when $\ell\ge2$,
and for $\ell\ge3$ also add the three terms of the
[projected cubic](mca-derivative-products.md#3-projecting-the-mixed-volume),

    [O,I,E]/2 + [O,I,G]/4 + [O,I,R]/6.

Multiply the volume by $(k+4)^3$, round up and include
$2(2k-1)\max(d,16)$ times the table height for the locator.
Each resulting price is strictly below $wB/31$. The stronger
supplementary estimates use their own height and locator reserves.

Run the [combined replay](../../../scripts/probes/probe_mca_polar_terminal.py)
with Python 3.12 and assertions enabled. The stream supplies choices.
The loops generate the [admissible triples and partitions](mca-two-mark-bounds.md#5-exhaustion-and-reproducibility)
with the displayed bounds, including $2j\le t_0$, and descend from
direct tests to finer cases as needed. The ordinary tests below
exclude the ten separately verified cases from the record, partition
and comparison counts. The minimum includes the separate cases.
Normalize the direct test by $M(b-\theta)$ and (1) by $M(b-\eta)$.

| w | Triples | Records | Partition instances | Comparisons | Separate cases | Minimum floor |
|---:|---:|---:|---:|---:|---:|---:|
|3|37|809|2663|9600|0|899|
|4|35|1811|13211|18948|1|258|
|5|33|3915|32759|40682|4|8|
|6|61|6329|65971|71972|0|209|
|7|56|13565|169723|158288|5|31|
|8|49|14207|183392|163018|0|55|
|9|64|16907|248062|205854|0|63|
|10|47|47|0|2130|0|200|
|11|28|28|0|1166|0|147235|
|12|4|4|0|142|0|305468|

This covers 414 triples in 57,622 ordinary records, 715,781 partition
instances and 671,800 main comparisons. It includes 947 records with
the U cap, 30 of those also using Z. These are finite arithmetic
checks for the written estimate. The geometric implications, the
specialization of the rank formulas and the complete case enumeration
have no end-to-end Lean verification.
