# Both weight-nine branches at 723,050,000 agreements

Use any injective grid of length $n=2^{30}$ over a prime field
$p\ge P_{\rm BLS}$, $k=2^{29}$, $D=k-1$, any positive interleaving
width, any centre and the [packed scalar setup](coupled-incidence.md#1-fields-degrees-and-the-primary-input).
Put $A=723050000$ and $\gamma=A-D+4=186179093$.

Take one primitive equation $G$ irreducible over the function field,
of derivative weight nine, last degree $q=1$ or $2$, total jet degree
$d$ and grade $\mu$ as in the [primary reduction](primary-w-half.md).
Write $\Delta=dD-9+e$ for discounted degree, $e\ge0$.
Assume $\Delta+4<p$ and count regular trajectories only, with
separant nonzero on the trajectory. Thus for any choice $I$ of $A$
hits, the sum of forward orders satisfies
$\sum_{a\in I}g_a\le\Delta+\gamma$.

For **every grade and excess through degree 17**, two proper
sections and at most 14 exceptions cover this population. The
aggregate degree and weight are at most $(6897440,3748800)$ for
$q=1$ and $(690176,368640)$ for $q=2$. No lower contact estimate
from the cofactor is needed. This is a written branch argument with
[exact checks](../../../scripts/probes/fourth_order_lists/nine_both_half.py).
It requires the single irreducible factor hypothesis for separate
cuts on two populations. The overall reduction and the remaining
weights are separate.

## One coefficient test for both last degrees

Consider $d\le17$. We have $d\ge3$ since two letters have weight at most eight.
Set $E=600000000$, $E_d=(17-d)D+E$. At $e\ge E_d$ use the ordinary
comparison below. Otherwise a tight trajectory admits a choice of
$A$ hits with contact sum at least $\Delta+\gamma-U$. Fix such a
choice on each tight trajectory.

| $d$ | Gap $U$ | Moment $Q$ | Dual rows | Minimum margin divided by $10^{10}$, floored |
|---|---:|---:|---:|---:|
| 3–13 | 45000000 | $45550/100000$ | 106 | 14215211 |
| 14–17 | 13000000 | $45400/100000$ | 321 | 2209358 |

Choose a shortest positive-slot monomial of weight nine with
nonzero coefficient $B(X,Y_0)$, of length $3\le r\le9$. The
[seven length bands](nine-moment-half.md#weight-nine-coefficient)
give
$$
 g_a\le j+r+u-L_r(u)
$$
for each translated term $T^u(Y_0-y_a)^j$ of $B$ at site $a$.
To check this also for $q=2$, take the same homogeneous block of
degree $j+r$ and weight minus parameter exponent $9-u$. For
$L=L_r(u)>0$ a violation would force transformed weights at least
$10-L$. In the cited coordinate change set $V_0=H_0=1$ and admit
**all** columns of weights $10-L$ through nine with last exponent
at most two, including the extra monomials of weights eight and
nine when in range. Expanding in $H$, the rows of weight below
$9-u$ vanish, as do rows of weight nine and length below $r$ by
minimality. The verifier checks that those rows span every weight-nine
row of length $r$ in each of the 42 tests, with pivots valid in
sponsor characteristic. This contradicts the chosen term. For
$L=0$ the transformed weight cap nine suffices.

Exclude at most $\deg_{Y_0}B=m_0\le d-r\le14$ polynomial roots
of $B(X,f)$. For any distribution on the remaining tight words put
$p_a=\Pr(a\in I)$. Use [the two local minima and height accounting](nine-moment-half.md#from-height-to-hit-moments).
Over the algebraic closure of the constants group the primitive
factors of $B$ by equal multiplicity, so
$B=c(X)\prod F_i^{\lambda_i}$. Write $h=\operatorname{ord}_a c$,
$d_i=\deg_{Y_0}F_i$, $E_i=\deg_{(1,D)}F_i-d_iD$, and let $a_i,a_i+b_i$
minimize $u+j,2u+j$ on translated terms of $F_i$. Keep groups
$d_i\ge2$. Put
$$
 m_*=\sum_{\rm kept}\lambda_i d_i,\quad
 g'=(g_a-\sum_{d_i=1}\lambda_i a_i)_+,\quad
 T=(d-r-m_0)D+e-\sum_{d_i=1}\lambda_i E_i.
$$
Height additivity, $\deg_{(1,D)}B\le(d-r)D+e$ and
$\sum_a p_a a_i\le d_iD+E_i$ by nonzero evaluation give
$$
 \sum_a h+\sum_{\rm kept}\lambda_i E_i\le T\le(17-r-m_*)D+E,
 \qquad \sum_a p_a g'\ge(r+m_*-1)D+A-5-U+T .
$$
The constant $-5$ comes from $-9+4$.

Use the three ceilings for $g'$ in equation (3) of the cited
height argument and its pair charges $C_{ij}$ including the strict
diagonal term. Also use the [extra cubic discriminant order](repeated-cubic-half.md#a-local-constraint-on-the-cubic)
for $r=6$, partition $(3,3,3)$ and $(a_i,b_i,h,g')=(2,1,1,13)$.
That proof only needs $L_6(4)=1$ from the length bound, unchanged
here. Thus with $\delta=[i=j]$,
$$
 \sum_a C_{ij}\le d_i(d_j-\delta)D+(d_j-\delta)E_i+(d_i-\delta)E_j .
$$

## Rechecking the dual inequalities

Use the [303 degree-seventeen rows](../../../scripts/probes/fourth_order_lists/seventeen_linear.json)
with scale $M=10^{10}$. For length nine take each length-eight row
with $m_*\le8$, adding $M$ to its signed linear coefficient $s$.
This supplies 18 more rows. The verifier recomputes the local tests
with the weight-nine bands for **all** rows, including empty
partitions. The partition lists $d_i$ copies of each retained
$\lambda_i$ in increasing order. As in the [degree-seventeen test](seventeen-linear.md#checking-the-moment-and-interpolation),
for coefficients $(c_0,s,q_0,z,(u_{ij}),(v_i))$ it checks
$$
 c_0+sp_a+q_0p_a^2+\sum_{i\le j}u_{ij}C_{ij}
 +p_a\sum_i v_i a_i+(M+z)h-Mp_a g'\ge0.
$$
All coefficients except $s$ are nonnegative. Test the endpoints
and any interior minimum on $[0,1]$ for each of 702537 states,
including every integral contact up to the ceiling for $0\le h\le r$.
For $h\ge r$ the ceiling increases by one per step and no bonuses
remain, so the minimum increases by $M(1-p_a)+z\ge0$.

Suppose $\sum_a p_a^2\le nQ$. Sum the inequalities using the pair
and evaluation bounds. Each coefficient of $E_i$ is checked to
be at most $(M+z)\lambda_i$. Absorbing these terms and content
into $(M+z)T$ leaves the following lower bound on the shortfall
against the required contact.
$$
 M((r+m_*-1)D+A-5-U)-nc_0-As-nQq_0-z((17-r-m_*)D+E)
 -D\left(\sum_{i\le j}u_{ij}d_i(d_j-[i=j])+\sum_i v_i d_i\right).
$$
The table gives positive minima using $r+m_*\le13$ or $17$
respectively. Therefore every distribution has $\sum_a p_a^2>nQ$.

## Ordinary and weighted cuts

Use the [full width comparison](stopped-half.md#shared-parameters-and-width-count)
with supports $(m,W,v,c,C)$ as follows.

| $q$ | Support | Order scale $\ell$ |
|---|---|---:|
| 1 | $(2560000,1874400,3448720,347600,12077600)$ | 2038844 |
| 2 | $(256000,184320,345088,26112,1208320)$ | 204843 |

In each range with left endpoint $d_0$ subtract shifts
$(d_0,9,q,\max(3d_0,15))$. A weight-nine term uses at least three
positive slots, proving the grade bound. At large excess use
uniform order, allowance $\gamma$ and excess lower bound $E_{d_0}$
relative to $d_0$, since $\Delta+9\ge17D+E$. Otherwise use excess
lower bound zero. On non-tight words use uniform order and allowance
$\gamma-U$. On tight words take allowance $\gamma$ and
[minimum-norm orders](weighted-curvature.md#weighted-interpolation)
with $V_0=Q-(A/n)^2$, $\ell=\operatorname{round}(7Z/(9J))$, where
$Z$ counts jets and $J$ counts positive-slot tuples under weight
and last caps. Here $0<V_0<1/400$ and $\ell A<mn$. The spacing
estimate applies unchanged, with $\sum_a|z_a|\le n\ell/20$ by
Cauchy–Schwarz. At cutoff $L=(m-1)A+\lfloor n\ell V_0\rfloor$
the surplus before the width loss is therefore
$$
 S+(L-mA)Z-Jn(9\ell^2V_0/14+3\ell/20)
$$
for ordinary surplus $S$. These floors subtract the respective
width losses and divide by $mZ$.

| $q$ | $d$ | Non-tight | Tight | Large excess |
|---|---|---:|---:|---:|
| 1 | 3–13 | 209581 | 337908 | 49696 |
| 1 | 14–17 | 82206 | 132923 | 55990 |
| 2 | 3–13 | 271307 | 455608 | 67555 |
| 2 | 14–17 | 115573 | 174499 | 73182 |

Each strict comparison yields a proper section on its population.
Through degree 17 the [conservative charge](half-cuts.md#charges)
$2\lceil4(k+80)^3\Phi(17,10;17,9;v,W)\rceil+14$ is
$5869552957060973243078321189847040014$ for $q=1$ and
$579950408862373493170736379985920014$ for $q=2$.
For $d\ge18$ the ordinary comparison alone with shift $(18,9,q,54)$,
allowance $\gamma$ and zero excess lower bound already has floors
64530 and 80814 respectively. This needs only one section and no
root exclusions. The displayed degree-17 population charges apply
only through degree 17.

~~~sh
python3 -B scripts/probes/fourth_order_lists/nine_both_half.py
~~~
