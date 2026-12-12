# More contact from mixed third-derivative slices

This is a written refinement of the local rank in
[third-order MCA interpolation](mca-third-quotient.md), with a
[Python verifier](../../../scripts/probes/probe_mca_multiplicity_transfer.py).
It adjusts the two scalar heights at each rate. For $n=2^{30}$, any prime at
least the BLS12-381 scalar prime, an injective grid and any positive width,
the resulting sufficient bounds at tolerance $2^{-128}$ are

| Rate | Agreements | First failure at least | Gain over the third-order note |
|---|---:|---:|---:|
| 1/8 | 325,074,348 | 748,667,477 | 125,652 |
| 1/16 | 216,513,264 | 857,228,561 | 486,736 |

These use the written geometric and quotient arguments of that note and
its two auxiliary rank algorithms. They are independent checks on the
method. The [exact rank calculation](mca-third-flags.md) gives stronger
bounds. Applying the same height search to those ranks gives the best
of these estimates in the next section.

## Adjusted heights with the exact rank formula

Keep the proof for the last two rates in [the two-stage note](mca-two-stage.md).
For each layer of jet degree $t$, let $c_t,r_t$ be its column count and
local rank before including the scalar. Neither depends on the scalar
height $H$. For any $H\ge V$ the number of available scalar powers
is $H+1-t$. Thus the rank sum becomes
$(H+1)\sum r_t-\sum t r_t$, and the same linear reweighting works
for the counts and degree moments. We can search heights without
repeating the local linear algebra. Recompute the exceptional budget,
dilation, degree boundary and quotient losses for every chosen profile.

| Rate | Agreement $A$ | Primary $(m,w,v,h)$ | Auxiliary $(M,W,V,H)$ | Floor | Dilation | First failure at least |
|---|---:|---|---|---:|---:|---:|
| 1/8 | 324497023 | (49,46,118,2148) | (600,570,1450,27924) | 6 | 13 | **749,244,802** |
| 1/16 | 215946738 | (56,64,179,3302) | (1200,1308,3861,99060) | 13 | 30 | **857,795,087** |

In both rows $(k-1)v<mA$ and $(k-1)V<MA$. At sixteenth rate
the reduced auxiliary cap $3861$ keeps the second inequality strict.
All jet and scalar caps still satisfy the embedding conditions.
The proof at the indicated inputs gives the same grid, field and width
scope as above. The increases over 749,191,825 and 857,591,825
are 52,977 and 203,262 errors. No optimality is claimed.

| Rate | Primary surplus | Degree pairs | Worst $(h,d,w)$ | Maximum loss | Auxiliary surplus after loss |
|---|---:|---:|---|---:|---:|
| 1/8 | 26502887854 | 4862 | (190,8,5) | 668441330000586879200640 | 81208543618221450656 |
| 1/16 | 29764400450360 | 10447 | (271,9,7) | 111993754121462226531889500 | 13756582426286691388 |

Run `python3 -B scripts/probes/probe_mca_height_transfer.py` with a C++17 compiler.
The [verifier](../../../scripts/probes/probe_mca_height_transfer.py) recomputes
the flag ranks, checks the primary layers by a second sum and tests
every degree pair. [Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaHeightTransfer.lean)
checks the arithmetic given the moments, loss maxima and worst triples.
The rank calculation, exhaustive search, geometry and implication for
bad labels remain external.

## A filtration inside each slice

In a block of jet degree $t$, index cap $W$ and shift $y$, use
$u,v,w,z$ for the four scaled jet variables. Here $z$ denotes the last
jet, with the MCA scalar exponent fixed separately. Inputs have index in
$[y,W]$ for weights $(0,1,2,3)$. The kernel condition is output order
at least $b=m+y-t$ after
$$
        (u,v,w,z)=(V-B+C-E,V,B,C)
$$
with weights $(0,1,2,3)$ on the right. We work on the enlarged block
with all permitted site powers as in section 1 of the third-order note.

Let $H(d,r,a,c)$ be the dimension of ternary forms of degree $d$ in
$u,v,w$ with input index in $[a,r]$ and output order at least $c$.
The output order is unchanged on replacing the ternary error variable
by $C-E$, since its initial term $C$ is independent of $V,B$.
Thus $H$ is exactly the [line and conic recurrence](mca-line-conic-rank.md)
with arguments $(d,a,2d-r,c)$ and negative order requirements clipped
to zero. Invalid degrees or upper caps give zero. Put
$$
        D_c(d,r,a)=H(d,r,a,c)-H(d,r,a,c+1).
$$
This is the rank of the weight-$c$ output on that space. Exact dimensions
matter when taking the difference.

The following table gives the leading coefficient in $z$, the minimum
and maximum input indices and a lower bound on output order.

| Form | Coefficient of $z$ | Min | Max | Order |
|---|---|---:|---:|---:|
| $z$ | $1$ | 3 | 3 | 2 |
| $R=z-u+v-w$ | $1$ | 0 | 3 | 3 |
| $F=uz-uv+v^2-vw$ | $u$ | 1 | 3 | 3 |
| $G=(u-v)(w+z)+w^2$ | $u-v$ | 2 | 4 | 4 |
| $K=v^3-uv^2+u^2z+u^2w-2uvw$ | $u^2$ | 2 | 3 | 3 |

Indeed $R=E$, $F=(u-v)C+VE$, $G=C^2-E(B+C)$ and
$K=V^2E+(u^2-V^2)C+(u-v)^2B$ on output. The two conics occur
up to sign in [adapted Taylor columns](adapted-taylor-lists.md).
The cubic identity follows by grouping the terms containing $w$.

For each $0\le j\le\min(t,\lfloor W/3\rfloor)$ set $d=t-j$,
$r=W-3j$. Start with the raw slice $z^j$ times the entire space
counted by $H(d,r,y-3j,b-2j)$. For each $1\le i\le j$ put
$$
          a=y-3j+3i,\qquad c=b-2j-i.
$$
Skip $c<0$ or $a-2i>r$. Choose integers
$0\le q\le\min(i,d,r,c)$ and $0\le l\le\min(2(i-q),d-q)$.
Write $l=2s+e$ with $e=0$ or $1$. Lift ternary forms $P$ by
$$
      z^{j-i}R^{i-q-s-e}G^qK^sF^e P,\qquad
      P\in H(d-q-l,r-q,a-2q-l,c-q),
$$
where membership refers to the space counted by $H$. The table gives
degree $t$, minimum index at least $3(j-i)+2q+l+a-2q-l=y$,
maximum at most $3j+q+r-q=W$ and order at least
$2(j-i)+3i+q+c-q=b$. The coefficient of $z^j$ is
$(u-v)^qu^lP$. Its weight-$c$ output has rank exactly
$$
                  D_{c-q}(d-q-l,r-q,a-2q-l).
$$
Indeed the initial factor on output is $(-B)^qV^l$, and multiplication
by it is injective. Take a subspace on which this rank is attained
injectively, for instance a complement to the next order.

**Independence.** First take the largest $j$ in a proposed relation.
Among its terms take the largest positive $i$ present. Its leading
coefficient has strictly smaller output order than all earlier groups,
including the raw slice, so no nonzero combination from this group can
cancel. The raw slice alone is injective on its leading coefficient.
This proves independence over all $j,i$. Only the **maximum** over
competing $(q,l)$ at one $j,i$ is used. The verifier tries $l=0,q=0$
and, for each $q$, the upper endpoint for $l$ and its minimum with
$(d-r)_+$. The linear-only comparison uses just $q=l=0$.

Sum these gains and the raw dimensions, subtract from the column count,
then take the minimum with the original row bound. No independence of
the images of different slices is assumed. For example in block
$(t,W,y,b)=(4,5,4,4)$ the lift $wK$ supplements the raw kernel.
It uses $j=i=1$, $q=0$, $l=2$. The two linear lifts alone miss it.

## Fixed profiles and checks

Run from the repository root with the third-order note's sibling scripts.

~~~sh
python3 -B scripts/probes/probe_mca_multiplicity_transfer.py
~~~

This separate script uses a C++17 compiler to regenerate the earlier
auxiliary rank bounds layer by layer. It uses primary and auxiliary
heights $(1525,24400)$ and $(3049,106715)$, respectively, with all
other caps as in section 6 of the third-order note.
At the reduced agreement take the
stage-zero global column count for auxiliary parameters $(M,W,V,H)$
to be
$$
        \sum_{t=0}^V(H+1-t)C_3(t,W+1)(MA-(k-1)t)_+ .
$$
The positive part matters at rate $1/16$. Keeping all original local
layers is safe because the local spaces already allow arbitrary site
powers. All subsequent global stages already truncate at their strict
cutoffs. The strip test in section 3 still counts at most $\gamma$ powers
per eligible monomial, including a strip crossing zero. The unused
global layers need no change in the geometric caps. This gives the
following integer checks.

| Rate | Raw primary $R_*$ | Mixed linear | With conics and cubic | Primary surplus |
|---|---:|---:|---:|---:|
| 1/8 | 3007184921 | 3006705880 | 2994684925 | 6982042059558 |
| 1/16 | 13310899608 | 13300095782 | 13211471071 | 17149840871 |

| Rate | Auxiliary surplus | Maximum loss | Positive difference | Degree pairs |
|---|---:|---:|---:|---:|
| 1/8 | 564108255791338306352352 | 564108219358430998632075 | 36432907307720277 | 4862 |
| 1/16 | 118245657500927962393156610 | 118242606296611267918574571 | 3051204316694474582039 | 9156 |

The worst triples $(h,d,w)$ are $(182,9,5)$ and $(338,10,7)$.
The positive-part correction in the second row is 17284971841793237799000.
The original primary ranks give negative surplus at both tests. The proof
from strict factor assignment onward applies using the recalculated
exceptional allowances and losses.

Independent sparse elimination modulo 65537 covers $1\le t\le6$,
$1\le W\le3t$, $0\le y\le W$, $\max(1,y-t+1)\le b\le W$. Of 4,046
blocks, 911 improve on raw slices and 16 still have slack against the
computed rank. Three controls repeat at primes 97, 65537, $2^{31}-1$
and the BLS scalar prime. The identities and filtration argument, independent
of these samples, justify the bounds at large characteristic.

## A separate limit on scalar transversality

The equation $U_3=0$ alone has contact order zero because the local
substitution sends $U_3$ to a free variable times six. Vanishing on a
quadratic witness is insufficient. Here is a strict example adapting
[the second-order boundary example](mca-fixed-scalar-tangents.md#6-examples-at-the-degree-boundary)
and attaining the full $n-A+1$ affine-family charge.

Let $4\le k<A\le n$, $D=k-1$, $c=A-1$ and let $C(X)$ vanish simply on
$c$ grid sites and nowhere else, with degree $c$. Write $Z$ for the
scalar again. On the core sites set $L_x(Z)=Z$. On each other site use
a distinct constant $\lambda_x$. Consider the linear jet factor
$$
                f=C^4\big((U_0-Z)/C\big)''' ,
$$
expanded by the product rule with $Z'=0$, $U_i'=U_{i+1}$. Its separant
is $C^3$. At a root $x$ write $T=X-x$, $C=TH$ and $Q=(U_0-Z)/H$.
Then
$$
           f=H^4(T^3Q'''-3T^2Q''+6TQ'-6Q).
$$
The bracket is $-6$ times the backward Taylor sum through order three.
Modulo $T^4$ this sum respects multiplication by the product rule, and
the sum for $U_0-Z$ vanishes by the contact substitution. The free
fourth-order error has nonzero coefficient at order four since
$f_{U_0}(x)=-6H(x)^3$. Thus contact is exactly four on the core and
zero off it by the separant. The same nonvanishing gives primitivity
against the coefficient $C^3$, hence irreducibility by linearity.
The weighted degree is $3c+D<4c$ by the separant term and the product
rule. All core sites are simple.

The messages $P_Z=Z$ solve the equation for every scalar. Each
$\lambda_x$ has the core and its own extra agreement. A joint
explanation there would have to be $(0,1)$ on the core, hence globally
by interpolation, contradicting the extra site. This gives $n-A+1$
distinct bad labels in that single family. The fixed-scalar rank lemma
applies, yet every Taylor equation of order at least $k$ vanishes
identically along the family. Thus strictness and regularity alone cannot
force a further scalar cut. This example concerns the factor argument,
without requiring that this factor occur in a particular computed kernel.
