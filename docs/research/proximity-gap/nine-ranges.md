# Weight nine through degree 23 at 722 million agreements

Take the [packed scalar setting](coupled-incidence.md#1-fields-degrees-and-the-primary-input)
with any injective grid over a prime field of size at least the BLS
scalar prime, one centre and any positive interleaving width. Write
$$
 n=2^{30},\quad k=2^{29},\quad D=k-1,\quad A=722000000,\quad
 \alpha=A/n,\quad \gamma=A-D+4=185129093 .
$$
Let $H$ be primitive and irreducible over $F(X)$, with total jet
degree $3\le d\le23$, derivative weight nine and last degree
$q\in\{1,2\}$. The number of distinct polynomial trajectories of
degree at most $D$ solving $H$ regularly with at least $A$ hits is
at most **7425031315785049567959793482204774420** for $q=1$ and
**14850062631570099135919586964409548820** for $q=2$.

These written bounds require no upper bound on discounted excess,
lower bound on contact, or Taylor independence. They exclude these
irreducible cases from [residual deletions](residual-deletions.md).
Higher degrees and other factors need separate treatment.

## One coefficient and its Newton polygons

Write $\Delta=dD-9+e$ for the degree with weights
$1,D,D-1,\ldots,D-4$ on $X,Y_0,\ldots,Y_4$, so $e\ge0$.
Choose any $A$ hits $I_f$ per trajectory. For the free forward
orders $g_a$, the deficit
$$
 u_f=\Delta+\gamma-\sum_{a\in I_f}g_a
$$
is nonnegative. Indeed the last partial has evaluated degree at most
$\Delta-D+4$, order at least $g_a-1$ at each hit and nonzero
evaluation by regularity.

Choose a shortest positive-slot monomial of weight nine having
nonzero coefficient $B(X,Y_0)$, of length $3\le r\le9$.
Its ordinate degree is at most $d-r$, its height for weights
$(1,D)$ at most $(d-r)D+e$. Discard the at most $d-r$ polynomial
roots of $B(X,f)=0$ once. Factor over the algebraic closure of
the constants as content times $\prod_i F_i^{\lambda_i}$ with
primitive squarefree groups by exact multiplicity. Put
$d_i=\deg_{Y_0}F_i$, $E_i=\deg_{(1,D)}F_i-d_iD$. For the moment
calculation discard degree-one groups, keeping the partition $\pi$
with $d_i$ copies of each remaining $\lambda_i$ and writing
$m_0=\sum_{\rm kept}\lambda_i d_i$, $d_0=r+m_0$.

As in [the Newton bound](newton-half.md#primitive-groups), subtract
from $g_a$ the multiplicities of discarded groups through the mark
and take positive part to obtain $g'_a$. Let $h_a$ be content order.
For any distribution on the remaining trajectories set
$p_a=\Pr(a\in I_f)$, $V=\sum_a(p_a-\alpha)^2/n$ and
$$
 E=(d-r-\deg_{Y_0}B)D+e-\sum_{d_i=1}\lambda_i E_i .
$$
The height bound gives $\sum_a h_a+\sum_{\rm kept}\lambda_i E_i\le E$.
Each removed group costs at most $D+E_i$ per trajectory before
multiplicity by evaluation. Thus
$$
 \sum_a p_a g'_a\ge(d_0-1)D+A-5+E-\mathbb E u_f.           \tag{1}
$$

At a site use the [clipped valuations](newton-half.md#local-parameters-and-faces)
of the roots in each group. Represent the strictly fractional ones by
a multiset $P_i$ of coprime positive pairs $(u,v)$, each denoting
$u+v$ copies of $u/(u+v)$. The multiplicity divisibility follows from
the integral horizontal displacement of the Newton edge. The ordinary
order $a_i$ sums clipped valuations including ones. It ranges from
$\sum_{P_i}u$ to $d_i-\sum_{P_i}v$, choosing how many remaining
entries are ones instead of zeros. The pair charges are
$$
 C_{ij}=a_i(a_j-\mathbf1_{i=j})+
 \sum_{(u,v)\in P_i,(x,y)\in P_j}\min(uy,vx).
$$
Indeed the minimum of two valuations summed over a pair of packets
exceeds the product of their sums by $\min(uy,vx)$, with zero
excess when either valuation is zero or one. The diagonal subtracts
the individual valuations. Hence the
[evaluation and pair budgets](newton-half.md#charges-and-dual-check)
apply, with $\epsilon=\mathbf1_{i=j}$,
$$
 \sum_a p_a a_i\le d_iD+E_i,\qquad
 \sum_a C_{ij}\le d_i(d_j-\epsilon)D+
 (d_j-\epsilon)E_i+(d_i-\epsilon)E_j .
$$

Use the [weight-nine length losses](short-tuples-half.md#one-weight-nine-coefficient-argument)
$L_r$, extended by zero from index $r$ onward. They are retested
with all last exponents through two. Put $x=\sum_i\lambda_i a_i$.
For a term with parameter exponent $b$ after stripping content
and ordinate exponent $j$, record $(b,z)$ with $z=b+j-x$ on
the retained product. Start at $(0,\sum_i\lambda_i\sum_{P_i}v)$.
In order of increasing slope $u/(u+v)$ advance by $(u,-v)$ times
the total packet count including multiplicities. These vertices are
actual terms. If only one packet of the slope occurs before applying
multiplicity, use all intermediate steps as well. The primitive
edge vector $(u,-u-v)$ has no interior lattice points, so the initial
form is a monomial times a binomial. Its power has every term since
$\lambda_i<p$. This extends the
[primitive edge check](newton-quarter.md#factoring-one-coefficient)
to coprime numerators. The discarded linear groups contribute a
single monomial at each interior slope. The local bound becomes
$$
 g'\le x+h+r-\max_{(b,z)}(L_r(h+b)-z).                  \tag{2}
$$

## Price verification

For each partition check integer prices $(c,s,Q,(z_{ij}),(b_i))$
with denominator $M=10^9$ and all entries except $s$ nonnegative.
At the ceiling (2) require for $0\le p\le1$
$$
 c+sp+Qp^2+\sum_{i\le j}z_{ij}C_{ij}
       +p\sum_i b_i a_i+Mh-Mpg'\ge0.
$$
Check both endpoints and the interior vertex when present. The
coefficient of each $E_i$ from the pair and evaluation budgets must
be at most $M\lambda_i$. On summing, (1) cancels the heights and gives
$$
 \begin{aligned}
 \mathbb E u_f &\ge B_\pi-QnV/M,\\
 B_\pi&=(d_0-1)D+A-5-
 \frac{cn+sA+Qn\alpha^2+
 D(\sum_{i\le j} z_{ij}d_i(d_j-\mathbf1_{i=j})+\sum_i b_i d_i)}{M}.
 \end{aligned}                                             \tag{3}
$$
The verifier generates 545 rows by assigning $Q=29M$, using only
diagonal prices $\lfloor M\lambda_i/(2(d_i-1))\rfloor$ and zero
evaluation prices. It searches for $s$ in steps of $M/100$ and
takes the least sufficient intercept for that choice. Optimality
is unnecessary. The [price file](../../../scripts/probes/fourth_order_lists/nine_ranges.json)
supplies 776 further rows. They use increasing multiplicity order
and lexicographic upper-triangular pair order.

For fixed ceiling, content order and ordinary orders, it suffices
to retain coordinatewise minimal pair charges. For consecutive
content orders with unchanged loss in (2), the local expression
increases by $M(1-p)$ per step. At $h\ge r$ loss is always zero.
These reductions give 364764 local checks across 1321 partitions.
Eight partitions require the separate comparison below.

## Occupied orders in eight intervals

Use [triangular orders](triangular-contact.md#formula) with reference
order, weight, degree, last exponent and grade caps
$$
 (m,W,v,c_*,C)=(320000,235968,429120,43904,1510720).
$$
Grade is $3t+2x$ for degree $t$ and positive length $x$.
The count $Z$, rank and signed surplus are
$$
 \begin{aligned}
 Z&=1744965331320349848948844,\\
 R(m)&=148001712599995742769323629084,\\
 S=mAZ-\sum(Dt-w_{\rm mon})-nR(m)&=842294866445032463288787092097078892.
 \end{aligned}
$$

Refine the [short-tuple estimate](short-tuples-half.md#the-range-of-a-perturbation).
Let $P$ count positive tuples under the weight and last caps.
Put $H_0=\lfloor(C-3v)/2\rfloor$ and let $S_i$ count these tuples
of length at most
$$
 X_i=\min\left(H_0,\left\lfloor
 \frac{v+3H_0-m-\lfloor mi(1-\alpha)/8\rfloor-1}{4}\right\rfloor\right)
 \quad(1\le i\le8).
$$
For length $x\le X_i$ the decreasing branch of the triangular
order is at least $v+3H_0-4x>m+mi(1-\alpha)/8$.
Thus for positive displacement $z\le m(1-\alpha)$ it misses at least
the first $i/8$ of the interval. For negative displacement it is
absent for those tuples. In a segment of length $u$ the increasing
branch has at most $1+u$ orders and the decreasing branch at most
$2+2u/7$ by parity. Integrating the slope jumps of the rank from
$m$ in either direction gives
$$
 R(m+z)\le R(m)+zR'_-(m)+Jz^2/2+K|z|.
$$
Indeed for a tuple counted through $S_i$, the decreasing branch
contributes at most $2|z|+(1-i/8)^2z^2/7$, and zero for $i=8$.
Taking successive differences of the squares gives
$$
 J=9P/7-(2/7)\sum_{i=1}^8(17-2i)S_i/64=48212266267941704879/8,
 \qquad K=3P-2S_8=12202524895087203112.
$$

## Successive deficit ranges

Let $\mathcal L$ sum the counts after subtracting
$j(9,d_0,1,3d_0+2r)$ from the four caps for $j\ge1$.
These reductions are lower bounds by the leading ordinate term
of $B$. At lower deficit endpoint $L$ the contact allowance above
$\Delta$ is $\gamma-L$. Use the
[telescoping comparison](seventeen-ranges.md#interpolation-in-each-range)
with cutoff $B_*$ and rank debit $T$. It suffices to check
$$
 S'=S+(B_*-mA)Z-T>(\gamma-L)\mathcal L.                 \tag{4}
$$
First use uniform orders, $B_*=mA$, $T=0$. In each step take
$L=\max(0,\gamma-\lfloor S'/\mathcal L\rfloor+10000)$.
This covers deficits at least $L$ below the preceding endpoint $U$
with no upper limit in the first step.

If $L>0$ set $U=L$ for the next step and take
$$
 V_0=10^{-7}\min\left(60000,
 \left\lfloor\frac{10^7 M(B_\pi-U-10000)}{nQ}\right\rfloor\right).
$$
Require $0<V_0\le1/144$ and $B_\pi-QnV_0/M>U$. By (3) all
distributions in the next interval have $V>V_0$.
For each nonempty interval take the minimum-norm point in the
convex hull of the hit indicators, and set
$l=\operatorname{round}(Z/J)=289547$,
$z_a=l\sqrt{V_0/V}(p_a-\alpha)$, $m_a=\lfloor m+z_a\rfloor$.
Since $l\le m$ these orders are nonnegative and the displacements
obey the preceding bound. First variation gives
$\sum_{a\in I_f}(p_a-\alpha)\ge nV$. The displacements sum to zero,
their squares sum to $nl^2V_0$, and their absolute values sum to at
most $nl/12$. Thus take
$$
 B_*=(m-1)A+\lfloor nlV_0\rfloor,\qquad
 T=n(Jl^2 V_0/2+Kl/12).
$$
Successful schedules descend strictly to zero in at most 59 steps.
The minimum floor of the surplus in (4) divided by $mZ$ is 118.
The minimum moment margin rounds down to 10002.

## A signed test for the eight remaining partitions

Two partitions have $d_0=22$, six have $d_0=23$. Each already
contains multiplicity one. A removed degree-one group would require
a new multiplicity of at least two, impossible since $d-d_0\le1$.
Thus $g'=g$ and $m_0=\deg_{Y_0} B$. For each possible actual
degree $d_0\le d\le23$ and both last degrees use a plain support
with no grade cap, as indexed by the signed price rows.

| Index | $(m,W,v,c_*)$ |
|---:|---|
| 2 | (50000,40466,66434,8022) |
| 3 | (50000,42013,67994,8482) |
| 5 | (100000,89574,137610,20121) |

Write $Z,T,U,R$ for count, degree and weight sums and exact rank.
Primes denote the support reduced by $(9,d,q)$. Put
$$
 \begin{aligned}
 F_0&=mA(Z-Z')-D(T-T')+U-U'+(dD-9)Z'-n(R(m)-R'(m)),\\
 z&=R'(m)-R'(m-1).
 \end{aligned}
$$
Convexity gives $R'(m)-R'(m-g_a)\le zg_a$, with $g_a\le d+9<m$
by primitivity. Thus the [signed quotient](tilted-sixteenth.md#signed-quotient)
gives a proper section if $F_0+eZ'>z\sum_a g_a$.

Use integer prices $(b,(u_{ij}),H_*)$ with
$Mz/Z'\le H_*\le M$, nonnegative, requiring locally
$$
 b+\sum_{i\le j}u_{ij} C_{ij}+H_* h\ge Mzg/Z'.
$$
The same local compression applies since $H_*\ge Mz/Z'$.
The price on each $E_i$ must be at most $H_*\lambda_i$.
Summing over all sites and using $H_*e\le Me$ leaves the test
$$
 F_0/Z'>\big(nb+D\sum_{i\le j}u_{ij}d_i(d_j-\mathbf1_{i=j})
                     +H_*(d-d_0)D\big)/M .
$$

| Actual degree | Signed rows | Local checks | Minimum margin floor |
|---:|---:|---:|---:|
| 22 | 4 | 3144 | 21893075 |
| 23 | 16 | 10868 | 1368047 |

## Regular population

The cumulative maximum section count $s_d$ includes every retained
degree $d_0\le d$ and the signed alternative.

| $d$ | 3–8 | 9–10 | 11 | 12–14 | 15–19 | 20–23 |
|---|---:|---:|---:|---:|---:|---:|
| $s_d$ | 2 | 3 | 4 | 6 | 14 | 59 |

On the regular open $H_{Y_4}\ne0$ the original equation itself
defines the chart. Take filtration caps $(a,10)$ with $a=\max(d,10)$.
By the [mixed degree estimate](primary-cylinder.md#the-primary-count-away-from-the-exceptional-product),
each proper section has cycle degree at most
$\Phi(a,10;a,9;429120,235968)$, using the actual equation pairs
first and enlarging by nonnegativity. Here the
[graph bound over arbitrary bases](separant-ladder.md#arbitrary-base-varieties)
costs a factor $\sum_{j=0}^{q-1}1/j!=q$ since $q\le2$.
Indeed $\mathcal PH$ and the positive last partials fit level one.
The graph is an isomorphism on this open and preserves generic
lengths. Apply the graph bound to each reduced component and then
restore its length. No leading-coefficient exclusion is needed.

As in the [regular graph argument](eliminant-population.md), apply
the [dimension-three differential cut](differential-cuts.md#the-count)
to the complete intersection on this graph. The fraction recurrence
increases levels by at most two and supplies the cleared prefix and
Taylor bounds. Both equations have levels below $k-2600$,
$6A\ge n$, $10(A-k)\ge n$ and the full charge is below the
characteristic. Restoring the excluded coefficient roots gives
$$
 \left\lceil s_d q(k+80)^3\Phi(a,10;a,9;429120,235968)\right\rceil+d-3 .
$$

Run the [exact verifier](../../../scripts/probes/fourth_order_lists/nine_ranges.py)
with assertions enabled. It recomputes all prices or checks them
against the local inequalities and requires no optimization package.

    python3 -B scripts/probes/fourth_order_lists/nine_ranges.py
