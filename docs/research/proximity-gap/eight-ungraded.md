# Linear weight-eight cuts at 722,500,000 agreements

Take $A=722500000$, $n=2^{30}$, $D=2^{29}-1$ and
$\gamma=A-D+4=185629093$. Use the
[regular linear setup](eight-ranges.md) on any injective grid
over a prime field of size at least the BLS scalar prime, with any
positive interleaving width and one centre. Write $H$ for the
primitive irreducible factor, linear in $Y_4$, of derivative
weight eight, total degree $d$ and discounted degree
$\Delta=dD-8+e$, $e\ge0$. Write $g_a$ for forward order.
Count regular trajectories only, so the last partial evaluates
nontrivially and $\sum_{a\in I_f} g_a\le\Delta+\gamma$ for
any choice of $A$ hits $I_f$ per trajectory.

The following written comparisons apply at **every grade and
discounted degree**. The signed tests use no grade cap. The
weighted ranges for degrees 21 and 22 use only the automatic
grade lower bound $3d$. The primary reduction and singular
trajectories are separate.

## The affine orders

Use caps $(W,v,c)$ on weight, total degree and last exponent.
Let $Z,T,U$ count jets and sum degree and weight, $R$ denote
[triangular rank](triangular-contact.md#formula), and primes denote
the multiplier caps $(W-8,v-d,c-1)$. Put $z=Z-Z'$ and
$P=-D(T-T')+U-U'$. The
[signed comparison](repriced-half.md#signed-tests) with orders
$m+\rho(j-g_a)$ and $b=m+\rho j$ gives a proper section when
$$
 (Ab-\rho(\Delta+\gamma))z+P+\Delta Z'
 >n\max_{0\le g\le d+8}
 [R(b-\rho g)-R'(b-(\rho+1)g)] .
$$
Here $g_a\le d+8$ by primitivity and $b>(\rho+1)(d+8)$.
Each row has positive excess slope $Z'-\rho z$. Use the common
support $(m,W,v,c)=(140000,120492,188109,24727)$ for degrees
at least 23 in the table below. Floors divide the difference at
$e=0$ by $(b-\rho)z$ and round down.

| $d$ | $j$ | $\rho$ | Floor |
|---:|---:|---:|---:|
| 23 | 18 | 2352 | 74367 |
| 24 | 18 | 2273 | 242731 |
| 25 | 19 | 2286 | 447224 |
| 26 | 20 | 2228 | 638030 |
| 27 | 20 | 2156 | 836773 |
| 28 | 21 | 2103 | 985885 |
| 29 | 21 | 2100 | 1181224 |
| 30 | 22 | 2050 | 1366111 |
| 31 | 23 | 2003 | 1509169 |
| 32 | 24 | 1957 | 1612615 |
| 33 | 24 | 1955 | 1842965 |

For $d=22$ take $(m,W,v,c,j,\rho)=(50000,43030,67183,8831,17,835)$.
The same comparison is strictly positive for $e\ge285294329$.
Below this threshold and for all $e$ at $d=21$ use the following
partition by the top coefficient.

## Contact after removing linear groups

Use the [Newton data](eight-ranges.md#common-newton-data) with
valuation denominator $\operatorname{lcm}(1,\ldots,19)$. Choose a
shortest positive-slot monomial of weight eight, length $r$, with
nonzero coefficient $B(X,Y_0)$. Exclude at most $d-r$ roots.
Retain groups of ordinate degree $d_i\ge2$ and exact multiplicity
$\lambda_i$, recording $d_i$ copies of $\lambda_i$ in $\pi$.
Put $d_0=r+\sum\pi$. Write $h$ for content order, $G$ for the
Newton contact ceiling and $C_{ij}$ for the pair integrals.

The six direct rows in the
[verifier](../../../scripts/probes/fourth_order_lists/eight_ungraded.py)
have $r=8$. The last column gives a necessary lower bound on $e$
if the comparison fails.

| $d$ | $\pi$ | Failure |
|---:|---|---:|
| 21 | $1^{12}$ | impossible |
| 21 | $1^{13}$ | impossible |
| 22 | $1^{12}$ | impossible |
| 22 | $1^{13}$ | $e\ge524892855$ |
| 22 | $1^{14}$ | $e\ge1064312606$ |
| 22 | $1^8 2^3$ | impossible |

Here $d-d_0\le2$ and multiplicity one is already present. Thus any
discarded linear group must have multiplicity two, possible only at
$d-d_0=2$. Let $L$ be twice its $(1,D)$-degree, and $\ell_a$ twice
the indicator of its passing through the mark, both zero in its
absence. By [removing linear groups](newton-half.md#primitive-groups),
$$
 \sum_{a\in I_f}\ell_a\le L,\qquad g_a-\ell_a\le G_a,\qquad
 \sum_a h_a+\sum_i\lambda_i E_i\le E-L,\quad E=(d-d_0)D+e,
$$
where $E_i=\deg_{(1,D)} F_i-d_iD$ for each retained group.

For each row use the indicated support and put $y=Z'$,
$\beta=\lfloor y/z\rfloor$. Use order $o=m-\beta\ell_a$,
so the signed global cutoff is $mA-\beta L$. With $j=d-5$,
$t=o-\ell_a-j$ and $s=R'(t)-R'(t-1)$, convexity gives
$$
 R(o)-R'(o-g_a)\le B_\ell+sG_a,\qquad
 B_\ell=R(o)-R'(t)-js.
$$
Set $M=10^8$. The verifier gives a height multiplier $w\ge M$
and nonnegative upper triangular pair prices $x_{ij}$. The pair
bounds give
$$
 \sum_a (w h_a+\sum_{i\le j} x_{ij} C_{ij,a})\le
 w(E-L)+Q,\qquad Q=D\sum_{i\le j}x_{ij}d_i(d_j-[i=j]),
$$
since each $E_i$ costs at most $w\lambda_i$. Compute
$$
 K=\max_{\ell,\text{states}}\left(
 M(B_\ell+sG)-y(w h+\sum_{i\le j}x_{ij}C_{ij})\right).
$$
Enumerate $\ell=0$ and also $\ell=2$ if $d-d_0=2$.
Above $h=r$ the ceiling grows by one per step and $Ms\le wy$,
so the finite maximum suffices. The signed surplus times $M$ is at least
$$
 M(mAz+P+(d_0D-8)y)-yQ-nK-(w-M)yE+(wy-M\beta z)L .
$$
The coefficient of $L$ is nonnegative. Dropping that term gives
the table, whose two finite lower bounds contradict the cutoff
already imposed in degree 22.

## Weighted ranges and cost

For the other 790 and 984 partitions respectively, apply the
[weighted comparison](eight-ranges.md#weighted-ranges) with the same
support, tuple counts and $X=82726$, recomputing the surplus and
Newton lines at the present $A$. Supplement the previous rows with
[these coefficients](../../../scripts/probes/fourth_order_lists/eight_ungraded.json).
For each degree the entries $(a,j)$ give the lower endpoint of a
deficit range and the variance threshold $j/10^7$. The first range
uses the uniform order. Each later range stops just below the
preceding lower endpoint.

| $d$ | $(a,j)$ in descending order |
|---:|---|
| 21 | $(40160748,0),(21501942,5585),(1263866,11577),(0,18077)$ |
| 22 | $(37291764,0),(25263431,3553),(11958762,7416),(0,11689)$ |

The verifier checks the strict variance implication for every
nonuniform range and positive section surplus at every lower
endpoint. As the partition and excess are fixed per factor,
at most four sections and $d-3$ excluded roots suffice in degrees
21 and 22. Use the [regular population charge](linear-last-half.md#population-charge-and-replay)
with $(v,W)=(431090,234300)$ for each of those sections. For
degrees 23 through 33 use one section with $(v,W)=(188109,120492)$
and no excluded roots. The largest per-factor charge is
**91284449783346545738035165805226683** at degree 22.
Replay with

~~~sh
python3 -B scripts/probes/fourth_order_lists/eight_ungraded.py
~~~
