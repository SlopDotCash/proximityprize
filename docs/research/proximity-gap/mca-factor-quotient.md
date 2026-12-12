# Interpolating modulo one active factor at half rate

On the second prime \(p=2^{30}(2^{129}+13)+1\), for any injective
grid of length \(n=2^{30}\), dimension \(n/2\), every positive width
and tolerance \(2^{-128}\), the first MCA failure is at least
**314,020,001**. This improves the [mixed-slope floor](mca-mixed-slopes.md)
by 20,000 errors. The proof uses the same written surface estimates.
The exact threshold remains open.

The new constraint concerns each irreducible surface carrying assigned
sections. At every site we can allow local multiples of that surface
in the interpolation conditions. Globally the multiples have a smaller
dimension. This gives an alternative between a cheap resultant and
simultaneous bounds on the plane degree, coordinate weight and total
site order. A separate finite allocation uses the sum of the value
degrees, allowing at most one factor with more than half the available
degree.

## Setup

Use [the two ordinary equations](mca-tangent-rank.md#1-heads-and-the-two-ordinary-equations)
and their strict assignment and reassignment with
\[
 e=314020000,\quad t=n-e,\quad d=n/2-1,\quad K=150000,\qquad
 C=t-1-\lfloor e/K\rfloor=759719730 .
\]
The primary and companion orders are 276 and 458 with drops 1 and 2,
using \(\min(j,40)\) cropped cores for \(j\) rich heads.
Their plane and value caps are \((s,v),(S,B)\).
The unconditioned companion caps are 105,255 and 648, so \(j\le648\).
In particular \(v\le390\). Use the head price and union estimate
of [the uncovered-site proof](mca-uncovered.md). Write \(J\) for
the head price at the upper endpoint of the current interval of
uncovered counts.

Consider one active irreducible factor \(G(X,Z,Y)\) with
\(m=\deg_{Z,Y}G\le S,\ 2\le b=\deg_Y G\le v\) and weight \(W\)
for weights \(1,0,d\). Let \(i_x\) be its order in the ideal
\((X-x,Y-L_x(Z))\) at the received line and \(I=\sum i_x\).
The strict witness retained from the assignment gives
\(bd\le W<bt,\ I>W\), and \(i_x\le b\) since \(G\) has no coordinate
factor. Every assigned section \(P_z\) satisfies
\(G(X,z,P_z(X))=0\) and has at least \(t\) hits. Write \(N_G\)
for the number of assigned scalars.

## A local quotient with a finite scalar cap

For an order \(r\) put \(Z_*=rt,\ V=\lfloor(Z_*-1)/d\rfloor\).
Use \(r=462,1050\), each with \(u=V,135000\) in turn. In particular
\(u\ge V\ge r>b\). Write
\[
 D(w,c)=\sum_{a=0}^{c}(c+1-a)(w-da)_+,\qquad
 J_c(q)=\sum_{a=0}^{q-1}(c+1-a)(q-a)
\]
with \(0\le q\le c\). If
\[
 D(Z_*,m+u)-D(Z_*-W,u)>
 nJ_{m+u}(r)-\sum_x J_u(r-i_x),                       \tag{1}
\]
then
\[
       N_G\le (m+u)b+Vm\le1900m+135000b.             \tag{2}
\]

Indeed take ordinary polynomials of weight strictly below \(Z_*\)
and plane degree at most \(m+u\). Translate at \(x\) to
\(T=X-x,\ U=Y-L_x(Z)\) and reduce modulo \((T,U)^r\).
The scalar degree of each coefficient of \(T^iU^a\) is at most
\(m+u-a\), because \(L_x\) is affine in the scalar.
The ambient local dimension is therefore \(J_{m+u}(r)\).
Require the image to be a multiple of the translated \(G\) by a
polynomial of order-truncated form
\[
         \sum_{i+a<r-i_x} H_{i,a}(Z)T^iU^a,
         \qquad \deg H_{i,a}\le u-a .
\]
These products obey the local scalar cap. Multiplication is injective
on this space since the lowest homogeneous parts multiply nontrivially
over the domain \(\kappa[Z]\), in degree below \(r\).
Thus the row saving is \(J_u(r-i_x)\). This is a condition on
polynomials, so it specializes at every scalar even if \(G\) drops
degree. At a selected hit substitute \(Z=z,Y=P_z(X)\). The multiple
vanishes and the remainder has order at least \(r\). Degree below
\(rt\) gives the global identity on each assigned section.

The space of global multiples has dimension \(D(Z_*-W,u)\) by
additivity of weight and plane degree. Consequently (1) gives
a polynomial outside the multiples. Primitivity makes its value
resultant with \(G\) nonzero. All assigned scalars kill that resultant,
including specializations with a drop of leading degree.
The scalar degree gives (2), using \(V+b\le1900\).

## Excluding large plane degrees and weights

Suppose the four tests (1) all fail. The weighted resultant of
\(G,G_Y\) supplies
\[
               \sum_x i_x(i_x-1)\le (b-1)(2W-bd).           \tag{3}
\]
Take the resultant of \(G_Y\) and \(bG-YG_Y\), padding both to
value degree \(b-1\). The first has that exact degree since \(0<b<p\).
They have no common root by irreducibility and separability of \(G\),
including at infinity. The weights are at most \(W-d,W\), so its
coordinate degree is at most
\((b-1)(2W-d)-d(b-1)^2=(b-1)(2W-bd)\).
At a site add \(L_x(Z)G_Y\) to the second polynomial and translate
to the centered coordinate. Both operations preserve the determinant.
The orders are at least \((i_x-1)_+\) and \(i_x\), respectively.
Apply [the Sylvester valuation argument](mca-mixed-slopes.md#the-common-factor)
at the padded degrees. When \(i_x=b\), first extract one \(X-x\)
from the second polynomial, contributing \(b-1\) to the order.
The two remaining orders are at least \(b-1\). The total contribution
is then at least \(b(b-1)\), as required.

For each positive integer \(k<r\), summing
\((i_x-k)(i_x-k-1)\ge0\) gives
\[
              2kI\le M(W)=(b-1)(2W-bd)+k(k+1)n.           \tag{4}
\]

The successive increments of \(J_u(q)\) are nondecreasing through
\(q=r\), since the increment at \(q\) is
\(\sum_{a<q}(u+1-a)\). Set
\[
 \begin{aligned}
 \delta &= J_u(r-k)-J_u(r-k-1)>0,\\
 A &= (V+1)Z_*-\binom{V+1}2d-n\binom{r+1}2>0,\\
 F(W)&=D(Z_*,u)-nJ_u(r)-D(Z_*-W,u)
           +nJ_u(r-k)+n k\delta .
 \end{aligned}
\]
The tangent inequality is \(J_u(r-i_x)\ge J_u(r-k)+\delta(k-i_x)\).
Since \(u\ge V\), increasing the plane cap from \(u\) to \(u+m\)
adds exactly \(mA\) to the ordinary surplus.
Thus failure of (1) forces
\[
                   Am+F(W)\le\delta I\le\delta M(W)/(2k). \tag{5}
\]

For each \(b=2,\ldots,390\) partition the integers \(bd\le W<bt\)
into successive intervals of length \(n/2\), shortening the last.
On an interval \([x,z]\) take
\[
 k=\max(1,\lfloor\sqrt{(x+z-bd)(b-1)/n}\rfloor).
\]
The tested \(k\) always satisfies \(1\le k\le b<r\).
The positive-part formula makes \(F\) concave. Hence a valid plane
cap on this interval is
\[
   \left\lfloor\frac{\max_{W=x,z}(\delta M(W)-2kF(W))}{2kA}\right\rfloor .
\]
Use the minimum of the four caps, removing the interval if below \(b\).
For every surviving interval at \(b\ge50\) at least one of the four
tests has \(1000F(W)\ge1400\delta W\) at both endpoints.
By concavity and (5) this implies \(I\ge1.4W\) throughout.
Take the largest surviving upper endpoint and the largest surviving
plane cap separately, both zero if none survive. Call them \(w_b,m_b\).

## Pricing the survivors

Put \(\alpha=1900\). For each \(b\) obtain an integer fee \(f_b\)
with \(N_G\le\alpha m+f_b\). At \(b=1\) take \(f_1=K\) by the
[linear-factor bound](mca-tangent-rank.md#strict-assignment-and-cancellation).
For \(b\ge2\) include \(135000b\) in the maximum for \(f_b\) to
cover (2). In the remaining case set \(m_*=\min(m_b,S)\).
If the weight cap exceeds \(240t-\min(j,40)d-1\), apply the
drop-one board of order 240, as in [the half-rate allocation](mca-half-layers.md).
Its proper resultant needs only its plane cap times \(b\) in the fee,
since its value cap is below \(\alpha\). Otherwise divisibility gives
the smaller weight cap. Thus use
\(w=\min(w_b,240t-\min(j,40)d-1)\). Skip the remaining tests
if \(m_*<b\) or \(w<bd\).

Use [the mixed slope estimates](mca-mixed-slopes.md) with the following
verified boards.

| Order | Slope degree cap | Value cap | Plane cap | Rows per site | Surplus |
|---:|---:|---:|---:|---:|---:|
| 11 | 2 | 15 | 400 | 67,476 | 58,262,113,925 |
| 10 | 2 | 14 | 1,100 | 153,614 | 13,707,746,141 |
| 17 | 5 | 24 | 97 | 65,163 | 17,014,114,243 |

Include \(1100b+(10b+24-\alpha)_+m_*\) for the proper slope resultants.
For \(b\le15\) take the [small-degree price](mca-center-layers.md#the-small-value-degrees)
\([3b(2w-bd)+n]m\) before paying for excluded scalars.
For larger \(b\) use the [integer majorant](mca-uncovered.md#integer-majorant)
with \((l,a,y)=(11,15,400)\) through 118 and \((10,14,98)\)
thereafter, including the same mixed slope correction
\((m+b^2)(10t+1)+28b(w-bd)\) above 118.
In the linear term of the majorant use
\(I-W\ge0.4W\) for \(b\ge50\), and zero otherwise.
This term is affine before rounding. Check the two endpoints \(bd,w\).

As before, use the determinant tests at \(j<3\) and the transverse
charge otherwise. The additional uncovered breakpoints, only at
\(j=4,5,8\), are 90,80,70,66,61,55,45,35 percent of \(n-U\).
Take the same miss percentages as the mixed slope computation.
Split each interval of plane degrees at the first degree above
each relevant auxiliary plane cap before using its resultant.
In each affine comparison include in \(f_b\) the ceiling of the charge
minus \(\alpha m\) at each plane endpoint.

## The finite allocation

Let \(D_0=0,\ D_i=\max_{1\le b\le i}(D_{i-b}+f_b)\).
Induction bounds the sum of fees for every family of total value
degree \(i\). With total active plane degree \(M\le S\), the original
residual and the active allowance give a bill at most
\[
 J+(s-M)(B-i)+(v-i)(S-M)+\alpha M+D_i
 \le J+(s-S)(B-i)+\alpha S+D_i ,
\]
since \(\alpha\ge B+v\). Take the maximum over \(0\le i\le v\).

The [integer verifier](../../../scripts/probes/probe_mca_factor_quotient.py)
checks 31,839 weight intervals of which 3,838 survive, 336 feasible
head counts, 360 uncovered bands, 239 auxiliary miss boards, 45,100
determinant and 488,888 transverse comparisons.
The largest bill is **2,142,286,021**, at four heads, uncovered range
55,615,697 through 60,174,360 and total active value degree 386.
This leaves 5,197,627 labels below the budget \(2n\).
The original width reduction and monotonicity give the stated floor.

## Formal scope

[McaFactorQuotient](../../../ArkLib/Research/ProximityGap/Frontier/McaFactorQuotient.lean)
proves the finite-dimensional alternative given the local injection
and resultant implication, the integer moment inequality from (3),
the endpoint and plane comparisons, and the partition induction.
Realizing these maps by polynomials, proving the intersection estimates,
and validating the numerical schedule inside Lean remain open.
