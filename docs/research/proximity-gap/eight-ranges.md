# Weight-eight linear factors through degree twenty at 722 million hits

Take any injective grid of length $n=2^{30}$ over a prime field
of size at least the BLS scalar prime, any positive interleaving
width, one centre and the [packed scalar setting](coupled-incidence.md#1-fields-degrees-and-the-primary-input).
Let $D=2^{29}-1$, $A=722000000$, $\gamma=A-D+4=185129093$ and
$\alpha=A/n$. Let $H$ be primitive and irreducible over the packed
function field, of total jet degree $d$, derivative weight eight,
last degree one and discounted degree $\Delta$. Count regular
trajectories of degree at most $D$ with at least $A$ hits, so
the last partial evaluates nontrivially.

The following ceilings hold **at every grade and discounted degree**.
They include the excluded roots. They bound one factor at a time
and leave singular trajectories to the enclosing argument.

| $d$ | Retained partitions | Signed | Weighted | Maximum sections | Regular population at most |
|---:|---:|---:|---:|---:|---:|
| 18 | 388 | 1 | 387 | 9 | 165961410707206169800635770880000009 |
| 19 | 497 | 1 | 496 | 61 | 1191659135893973402112824238272426642 |
| 20 | 627 | 7 | 620 | 19 | 391982057315276780917393499160746671 |

This written test combines a direct unweighted contact estimate on nine
partitions with hit variance on the others. The first row improves
the [degree-eighteen bound](eight-linear.md#degree-eighteen-at-722000000-agreements).
For degree 17 use the [eight-range proof](seventeen-ranges.md).

## Common Newton data

Choose one set $I_f$ of $A$ hits per regular trajectory and define
$u_f=\Delta+\gamma-\sum_{a\in I_f}g_a$ for forward orders $g_a$.
The separant bound gives $u_f\ge0$. Choose a shortest weight-eight
positive-slot monomial with nonzero coefficient $B(X,Y_0)$, of
length $3\le r\le8$. Exclude at most $d-r$ polynomial roots of $B$.
Factor $B$ over the algebraic closure of the constants as content
times primitive squarefree groups $F_i$ of distinct multiplicities
$\lambda_i$. Write $d_i=\deg_{Y_0}F_i$ and
$E_i=\deg_{(1,D)}F_i-d_iD$. Keep groups with $d_i\ge2$ and list
$d_i$ copies of each kept $\lambda_i$ as the partition $\pi$.
Put $d_0=r+\sum_{\rm kept}\lambda_i d_i\le d$.

Use the [Newton faces and charges](newton-half.md#local-parameters-and-faces).
At each site let $h$ be the content order. For each kept group use
its root valuations clipped to $[0,1]$. A valuation of multiplicity
$t$ has denominator dividing $t$, so the verifier uses denominator
$\operatorname{lcm}(1,\ldots,17)$. If $N_i(s)$ counts valuations
at least $s$, put
$$
 C_{ij}=\int_0^1 N_i(s)(N_j(s)-[i=j])\,ds,\qquad
 a_i=\int_0^1 N_i(s)\,ds .
$$
Then $\sum_{\rm sites}C_{ij}\le d_i(d_j-[i=j])D+
(d_j-[i=j])E_i+(d_i-[i=j])E_j$. For the contact after removing
the marked contributions of the discarded linear groups and taking
positive part, the local ceiling is
$$
 G=\min_{(u,j)}(r+h+u+j-L_r(h+u)).
$$
Here $(u,j)$ ranges over exposed parameter and ordinate exponents
of the kept product, taking one slope in each open interval between
successive distinct valuations and the endpoints zero and one.
Use the [weight-eight length bands](linear-hit-moment.md#a-local-estimate-sensitive-to-length).
The verifier checks the bands and enumerates these states including
$0\le h\le r$. Above $r$ the ceiling increases by one per step.

## Charging contact to the multiplier rank

For each signed row in the [certificate](../../../scripts/probes/fourth_order_lists/eight_ranges.json)
either $d_0=d$ or $d_0=d-1$ with multiplicity one already in $\pi$.
In the latter case a discarded linear group would need multiplicity
at least two, exceeding the remaining degree. Thus there are no
discarded groups in either case and $g_a\le G$ directly. By
$\deg_{(1,D)}B\le\Delta-rD+8$ we have
$$
 \sum_a h_a+\sum_i\lambda_i E_i\le E=\Delta+8-d_0D .
$$

Use an ungraded support with local order $m$, derivative weight cap
$W$, total degree cap $v$ and last exponent cap $c$.

| Index | $m$ | $W$ | $v$ | $c$ |
|---:|---:|---:|---:|---:|
| 0 | 50000 | 39154 | 67225 | 7706 |
| 1 | 50000 | 40466 | 66434 | 8022 |
| 2 | 50000 | 42013 | 67994 | 8482 |
| 3 | 100000 | 87614 | 139318 | 18260 |
| 4 | 100000 | 94000 | 140000 | 20000 |

Let $Z,T,U$ be the jet count and sums of degree and weight,
$R$ the [triangular rank](triangular-contact.md#formula), with
primes denoting multiplier caps $(W-8,v-d,c-1)$.
The [signed quotient](tilted-sixteenth.md#signed-quotient)
gives a proper section if
$$
 mA(Z-Z')-D(T-T')+U-U'+\Delta Z'
 >\sum_a (R(m)-R'(m-g_a)).
$$
Indeed $g_a\le d+8<m$ by primitivity. Put
$s=R'(m)-R'(m-1)$, so $0\le s\le Z'$. Convexity bounds each
summand by $R(m)-R'(m)+sg_a$. This slope lets the unweighted
Newton pair bounds pay directly for the contact sum.

The signed rows give $(d,r,\pi,\text{index},(x_{ij}))$, with
nonnegative integer pair multipliers in upper triangular order
of increasing multiplicities. Put $z_{ij}=x_{ij}/M$, $M=10^8$.
For each retained index the coefficient of $E_i$ in the weighted
sum of pair bounds is checked to be at most $\lambda_i$, counting
both terms on the diagonal. Compute
$$
 K=\max_{\rm states}\left(sG-Z'(h+\sum_{i\le j}z_{ij}C_{ij})\right).
$$
Keeping only the least $h$ at a fixed $(G,(C_{ij}))$ preserves
the maximum. Above $h=r$ each further step costs $s-Z'\le0$.
Summing and paying the heights gives
$$
 s\sum_a g_a\le nK+Z'E+Z'D\sum_{i\le j}z_{ij}d_i(d_j-[i=j]).
$$
Consequently it suffices that
$$
 mA(Z-Z')-D(T-T')+U-U'+(d_0D-8)Z'
 -n(R(m)-R'(m)+K)-Z'D\sum_{i\le j}z_{ij}d_i(d_j-[i=j])>0 .
$$
The minimum floors after division by $Z'$ are 9895288, 41614868
and 9910416 in degree order.

## Weighted ranges

For the other partitions use [the deficit argument](seventeen-ranges.md#deficit-and-variance).
The only changes are the permitted partition masses through $d-r$,
the valuation denominator above and the root count. For
$r+\sum\pi\le17$ use the [original](../../../scripts/probes/fourth_order_lists/newton_half.py)
and [additional](../../../scripts/probes/fourth_order_lists/newton_prices_half.py)
rows. Above 17 the weighted data give $(r,\pi,\text{row})$ in
the same coefficient convention. The verifier checks each local
quadratic on $[0,1]$ and its height constraints. For the resulting
floored intercept $b_\pi$ and quadratic coefficient $q_\pi$ this gives
$$
 \mathbb E u_f\ge b_\pi-q_\pi nV/M,\qquad
 V=n^{-1}\sum_a(p_a-\alpha)^2
$$
for every distribution on the trajectories, with $p_a$ the
probability of marking site $a$.

Use $(m,W,v,c,C)=(320000,234300,431090,43450,1509700)$ with grade
$3t+2x$ on jet degree $t$ and positive-slot degree $x$. Write
$S=mAZ-DT+U-nR(m)$ and $\mathcal L_d$ for the sum of jet counts
after all positive multiples of shifts $(d,8,1,3d)$.
Use the [short-tuple bound](short-tuples-half.md#the-range-of-a-perturbation)
with $X=82726$. The two required inequalities are
$C\ge3v+2X$ and $v+3\lfloor(C-3v)/2\rfloor-4X>m(2-\alpha)$.
There are $P=5209216725962606562$ positive-slot tuples under weight
and last caps, of which $P_0=1778858162341403409$ have $x\le X$.
Put $J=(9P-2P_0)/7$, $K=3P-2P_0$ and
$\ell=\operatorname{round}(Z/J)=275784\le m$.

Start with the uniform comparison on deficits at least
$a=\gamma-\lfloor(S-1)/\mathcal L_d\rfloor$. For a subsequent
range whose upper endpoint $b$ is the previous lower endpoint,
choose $V_0=j/10^7$ with
$$
 j=\min\left(\lfloor10^7/144\rfloor,\
 \min_{q_\pi>0}\left\lfloor\frac{(b_\pi-b)10^7 M}{q_\pi n}\right\rfloor-1\right).
$$
The verifier checks $j>0$ and $b_\pi-q_\pi nV_0/M>b$ on every
weighted row. Thus every distribution on this range has $V>V_0$.
The minimum-norm orders give cutoff $L=(m-1)A+\lfloor n\ell V_0\rfloor$.
The perturbations have absolute sum at most $n\ell/12$ since
$V_0\le1/144$. Put
$$
 S_*=S+(L-mA)Z-n(J\ell^2 V_0/2+K\ell/12).
$$
Use the least nonnegative integer $a$ with
$S_*-(\gamma-a)\mathcal L_d\ge1$. The
[range comparison](seventeen-ranges.md#interpolation-in-each-range)
gives a proper section for $a\le u_f<b$. Each schedule reaches
zero in the stated number of sections, including its uniform range.

## Population and replay

The choice of signed or weighted comparison depends only on the
factor and its fixed coefficient. Each signed section fits the
weighted caps. For $t$ the maximum section count, the
[regular linear charge](linear-last-half.md#population-charge-and-replay)
therefore gives
$$
 t\left\lfloor (D+81)^3\Phi(d-1,5;d,8;431090,234300)\right\rfloor+d-3.
$$
The root exclusions are paid once. The [verifier](../../../scripts/probes/fourth_order_lists/eight_ranges.py)
prints every deficit range and checks the three population ceilings.

~~~sh
python3 -B scripts/probes/fourth_order_lists/eight_ranges.py
~~~
