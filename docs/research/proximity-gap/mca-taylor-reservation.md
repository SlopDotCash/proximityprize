# Reserve the derivative index of the last factors at half rate

At length $n=2^{30}$ and dimension $k=2^{29}$, the written proof below gives
MCA safety through **344,784,895 errors** at tolerance $2^{-128}$. It works
for every injective grid over any prime field of size at least the BLS12-381
scalar prime, at every positive finite width. The first failure is at least
**344,784,896**, an increase of 3,071 over the
[full Taylor argument](mca-full-variations.md). The concurrent
[partial restoration proof](mca-partial-restoration.md) gives a higher
production bound using a different multiplicity argument.

Three changes matter. The Taylor order already imposes a smaller degree
ceiling when interpolation begins. That same ceiling saves dimensions at
each division. Separately, an equation that receives a final charge has
used some of the derivative index of the original equation. We can subtract
this index from the allowance for all other factors. The final change
is a four-unit shift of one signed test.

## Primary equation

Write $D=k-1$, $A=728956929$, $\gamma=A-D=192086018$, and $H=6516$.
Use the projection, full nonjoint supports and A marked sites of
[the Taylor proof](mca-full-variations.md) `1. Use its order 108 and
the same mixed support with scalar-plus-jet height raised to H. In its
notation the linear bounds are
$(c+t,t,I,t+x,j+2\ell,2j+3\ell)\le(H,146,62,184,34,57)$, with the
same additional constraints $\ell\le17$, $j+\ell\le28$ and
$x\le2\lfloor(184-t)/2\rfloor$. The
[mixed primary calculation](mca-derivative-products.md) gives

    (N,J,R) = (5686061985,489115654650,172347379476),
    108 A N − D J − n R = 25833951068646.

Take a nonzero interpolant, assigning each witness to a strict factor
before dropping multiplicities as in `1 there. The six grades are
additive by the nonvanishing of the product of the corresponding top
forms. This includes the derivative index $I=i+2j+3\ell$.

## Impose the smaller weight cutoff first

Use all twelve auxiliary rows in ``3–5 of the
[full Taylor argument](mca-full-variations.md). The individual corners
$(h,d,e)$ are unchanged. In the geometric bounds b only, replace 6469
by 6516. Retain each row's height $a$ and recovered order $\mu$. At
order $m=4000$ put

$$
T=mA-(\mu-1)\gamma,\qquad V=\left\lfloor\frac{T-1}{D}\right\rfloor.
$$

Start with weight strictly below $T$. Thus for each monomial of jet
degree $t\le V$ exactly $T-Dt$ powers of X are available. Use the
ordinary support $(a,V,2280,600,6840)$ on $(c+t,t,I,\ell,t+x)$.
Let $N,J,R$ be its population, jet moment and
[local rank at order m](mca-pooled-degrees.md). Imposing contact on all
sites leaves dimension at least $TN-DJ-nR$. Translating the value jet
by the received line preserves this smaller support in both directions.
The Taylor lemma gives multiplicity at least $\mu$ at every witness.

As long as every member is a multiple of the current squarefree product
F, divide and tighten by another $\gamma$. Just before the ith tightening
the original member has weight below $T-(i-1)\gamma$. Thus the quotient
after dividing by $F^i$ has weight below $T-(i-1)\gamma-idD$. With
$g=\max(d,2\lceil e/3\rceil)$, its population is bounded by $N_i$ for

$$
\left(a-ih,\ \left\lfloor\frac{T-1-idD-(i-1)\gamma}{D}\right\rfloor,\
2280-ie,\ 600-i,\ 6840-ig\right).
$$

A negative cap gives zero. Division is injective on this subspace by
primitivity and Gauss's lemma. Each remaining monomial loses at most
$\gamma$ powers of X. Hence the sufficient test is

$$
TN-DJ-nR-\gamma\sum_{i\ge1}N_i>0.
$$

The resulting jet ceilings in row order are

    5426 5429 5429 5430 5426 5418 5412 5411 5411 5415 5412 5412.

The smallest surplus is 6536715094839583480181448 in row 11. The third
exponent decreases at each division, forcing a stop. If $Q=F^iG$ at
that stop, Q has order at least $\mu+i$ at the witnesses. Restoring by
$(\partial_3 F)^iG$ gives order at least $\mu$ and a proper cut on a
missed constituent as in `3. The derivative preserves the caps, so every
resulting section fits the common larger body $(a,5431,2280,6840,1440,2280)$
for the geometric estimates in `4. The separability bound there becomes
$6516\cdot1200000<p$. The inequalities $7H<k$ and $k(H-1)\ge n-A+1$
still hold.

## One signed comparison

Retain all ten terminal profiles and the endpoint tests of `5. In the
signed row $w=6,d=16$ only, increase $B_0$ by four for both values of
$\ell$ and both heights. Recompute both ranks at the new orders
$q=B_0-\theta r$ and $q-r$, keeping $\theta$ fixed at the height-999
choice. The expression is still affine in height for each fixed order.
All tested $q$ exceed $r$, and $B_0>\theta$. The section support stays
fixed. In the other signed tests and the Newton tests, all dependence
on A is affine with the same positive slopes as before.

For the 41,820 rows the ten minimum floors of surplus divided by slope
are, in the original order,

    94074 168557 1211 23335 214706 5593 171724 0 14502 426565.

The zero floor is strict. At $w=6,d=h=16,\ell=1,r=12$ we have
$\theta=46,B_0=2566$. The numerator is 13958060102835786206 and
its slope is 15384739686949246320. One fewer mark yields
$-1426679584113460114$. This limits this particular choice of parameters.
It leaves the first actual failure open.

## Use the remaining index once

Keep the geometric charges from ``4–6 with the new height. For transparent
integer bounds, compute the auxiliary prices at the old agreement
$A_0=728960000$ and the new b. Multiply them by $(A_0/A)^2$, rounding
the first three components up separately and the remaining contribution
up as a sum. This dominates the new prices since the dependence on
$\tau=kn/A$ is through nonnegative combinations of $1,\tau,\tau^2$.
Use the same multiplier on the frozen and terminal charges, including
all locator allowances. For the three lower orders also multiply their old
prices by $(H-146)/(6469-146)$. Each coordinate there is affine in H and
nonnegative at 146, as seen in the lower-order gradient formulas.

Let r be the pooled maximum of the lower orders and the first six rows.
If the individual large index e is present, let p be its applicable row
7–12 with its last three contributions aggregated into $p_4$. Otherwise
set e and p to zero. Include the entire frozen price in

$$
C=1000H+H\max(r_1,p_1)+146\max(r_2,p_2)+ep_3+p_4+\text{frozen}.
$$

The elimination rules in `5 remove a factor from the pending product
each time a proper cut is obtained. Let $z$ be the sum of the actual
indices of the at most two final factors. Then
$z\le\min(8,62-e)$. The distinct factors charged by the pool exclude
both the individual factor and those final factors. Consequently the
sum of their index maxima is at most $62-e-z$, even when two factors
have shared zeros. The entire singular locus of the terminal product
has already been paid for in C. With final fees $f_1,f_2$ (zero for
an empty slot) it suffices to pay

$$
 C+(62-e-z)r_3+f_1+f_2.
$$

The two-slot check gives $f_1+f_2\le zr_3+61\cdot10^{35}[z\ge6]$.
The [Lean calculation](../../../ArkLib/Research/ProximityGap/Frontier/McaTaylorReservation.lean)
uses the resulting envelope with $[62-e\ge6]$. Direct enumeration gives
the following maxima with the actual slots.

| e | Allocations | Largest rounded charge |
|---|---:|---:|
| 0 | 25 | 110053850496688001329512673596580522324 |
| 32–53 | 1100 | 136019042735692652286135859500802337280 |
| 54–58 | 132 | 146822436628167810124981170392003204100 |
| 59–62 | 12 | 153848962542399330386999820202074443237 |

The maximum occurs at $e=59$ with no final factor. Even the envelope
is at most $154\cdot10^{36}$, strictly below the smallest field budget.
Monotonicity gives the stated guarantee.

## Reproduction and proof boundary

    python3 -B scripts/probes/probe_mca_taylor_reservation.py --check-lean ArkLib/Research/ProximityGap/Frontier/McaTaylorReservation.lean
    scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.McaReservedDegree
    scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/McaTaylorReservation.lean

The [verifier](../../../scripts/probes/probe_mca_taylor_reservation.py)
requires Python assertions, checks 146 numerical table entries against
Lean and recomputes the ranks and charges. Lean proves the dimension
inequalities on those inputs, the limiting signed comparison, the index
reservation and the tolerance implication from the price bound.
The rank derivations, geometry and reduction of MCA to those cases
remain written.
