# Clipping the third derivative in the list certificate

For subsequent improvements, see the
[weighted Taylor profiles](weighted-list-profiles.md) and the
[current operational bounds](full-prize-review.md).

Let $n=2^{30}$ and $B=\lfloor p/2^{128}\rfloor$. The table bounds the
**first failing error count**, the first integer $e$ for which a ball
at radius $e/n$ contains more than $B$ codewords. The bounds apply to
every smooth domain and every positive width. The lower bounds hold on
every injective domain of the same size. Write $P$ for the BLS12-381
scalar prime.

| Rate | $P\le p<2^{255}$ | $2^{255}\le p<2^{256}$ |
|---|---:|---:|
| $1/2$ | 344,871,287 – 524,287,991 | 344,938,524 – 524,288,000 |
| $1/4$ | 591,291,302 – 794,820,609 | 591,366,766 – 794,820,609 |
| $1/8$ | 753,992,956 – 931,135,489 | 754,062,227 – 931,135,489 |
| $1/16$ | 860,761,349 – 1,002,438,657 | 860,825,113 – 1,002,438,657 |

The [operational theorem](../../../ArkLib/Research/ProximityGap/Frontier/StaircaseListBracket.lean)
reuses the failure bounds of [the triangular bracket](../../../ArkLib/Research/ProximityGap/Frontier/TriangularListBracket.lean).
The first-failure floors increase by 18,506 / 37,436 / 29,389 / 35,171
in the first range and 19,430 / 20,809 / 30,533 / 40,248 in the second.
These intervals leave the exact thresholds open.

## Why a staircase helps

Use $b,i,j,a$ for the exponents of $Y_0,Y_1,Y_2,Y_3$ in the order-three
certificate and $t=b+i+j+a$ for their sum. Keep $i+2j+3a\le W$.
In the triangular proof, $t\le v$ and $a\le c=\lfloor W/3\rfloor$.
For fixed $a$, there are only $\lfloor(W-3a+2)^2/4\rfloor$ pairs
$(i,j)$. Near $c$, lowering the allowed total degree costs relatively
few source columns.

We impose $t\le H(a)$ for a decreasing sequence of ceilings with
$H(0)=v$. After $z$ differentiations in $Y_3$, each surviving monomial
comes from one with $a\ge z$ and has lost at least $z$ in total degree.
Its new total degree is at most $H(z)-z$. Lower-order derivatives can
only decrease this bound. This saves on the expensive order-three
charges throughout the separant chain. The
[chain proof](../../../ArkLib/Research/ProximityGap/Frontier/StaircaseCharge.lean)
works for arbitrary order and does not require exact knowledge of the
monomials that survive.

For example, at half rate in the first range take $m=105$, $W=59$ and
$v=141$. Set $H(18)=H(19)=140$ and $H(a)=141$ for $a<18$. Only
the total-degree-141 terms with $a=18,19$ are discarded. The last
order-three charge uses degree 122 instead of 123.

## Arithmetic

Write $A$ for the required agreement, $k$ for the dimension and
$D=k-1$. For every allowed triple $i,j,a$, sum $mA-Dt$ over
$i+j+a\le t\le H(a)$ to obtain the total number $S$ of source columns.
All eight profiles have $Dv<mA$. The [source proof](../../../ArkLib/Research/ProximityGap/Frontier/StaircaseSource.lean)
checks the equivalent cut $a\le C(t)$ and the implication
$i'\le C(t)\Rightarrow t\le H(i')$. Restricting columns cannot raise
the local rank, so the existing rectangular triangular bound $R$
still suffices. The certificate exists when $S-nR>0$.

For $P_r=\prod_{j=1}^r(n-k+j)/(A-k+j)$ and
$G_r(x)=x(1+2k\max(0,x-1))^r$, the list charge is

$$
 P_3\sum_{z=0}^{c-1}G_3(H(z)-z)+P_2\sum_{x=0}^v G_2(x).
$$

The [all-width reduction](../../../ArkLib/Research/ProximityGap/Frontier/StaircaseList.lean)
uses this charge. The [first profiles](../../../ArkLib/Research/ProximityGap/Frontier/StaircaseBls.lean)
compare it to $\lfloor P/2^{128}\rfloor$ and the
[second profiles](../../../ArkLib/Research/ProximityGap/Frontier/StaircaseUpper.lean)
compare it to $2^{127}$. The [integer replay](../../../scripts/probes/replay_staircase.py)
recomputes all eight source counts, rank bounds and rational charges.
The smallest dimension surplus is 67,976,527.
