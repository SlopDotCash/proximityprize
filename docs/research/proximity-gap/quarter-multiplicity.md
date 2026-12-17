# A squared quartic in the quarter-rate contact calculation

**Result.** For $n=2^{30}$ and $k=2^{28}$, MCA is safe through
**588,218,622 errors** at tolerance $2^{-128}$ on every injective
grid over every prime field with $p\ge P_{\rm BLS}$, at every
positive width. Thus the first failure is at least **588,218,623**.
This adds **12,993** safe errors to the
[mixed resultant bound](quarter-sylvester.md).

This is a written proof. The [verifier](../../../scripts/probes/probe_quarter_multiplicity.py)
checks the local implications, finite shapes, rank arithmetic, fees
and coverage. Lean checks the [Taylor identities and determinant orders](../../../ArkLib/Research/ProximityGap/Frontier/QuarterSylvesterOrders.lean),
[finite comparisons](../../../ArkLib/Research/ProximityGap/Frontier/QuarterMultiplicityGroups.lean),
[local product identities and contradictions](../../../ArkLib/Research/ProximityGap/Frontier/QuarterQuarticProducts.lean)
and [numerical implications](../../../ArkLib/Research/ProximityGap/Frontier/QuarterMultiplicityContact.lean).
The argument from the original grids to these inputs, the geometry of
the common factors and the operational conclusion remain written.

## 1. Where the previous test stops

Keep $D=k-1$, $A_0=485643202$. Put $G=120000$ and
$A=A_0-G=485523202$. Use the projection, original nonjoint supports,
$A$ marked sites per witness, removal scheme and cost conventions of
[the reserved argument](quarter-mca-reserved.md), with the updates
in [the mixed resultant proof](quarter-sylvester.md) and Section 7
below. Work over $K_0=\mathbb F_p(Z)$ after projection.

The last regular factor $f$ of index four and jet degree 11 has
height $170\le h\le214$ and weighted degree $11D+E$, $0\le E\le3D$.
Write $g_x$ for its free contact order and set
\[
 a=\#\{g_x\le3\},\quad u=\#\{g_x\le5\},\quad
 b=\#\{g_x\ge7\},\quad c=\#\{g_x\ge8\}.
\]
In particular $a\le u$. Let $\mathcal G$ consist of the $n-u$ sites of
order at least six. Call the $b$ sites of order at least seven high.

For joint degree one the previous geometric proof applies with the
following bounds. Failure of both section tests gives
\[
\begin{aligned}
 1840000u+1700000c+9000000a+2200000E &\le nG,\\
 894000n-1718000b-32000c+3490000u+12500000a+6050000E &\le nG .
\end{aligned}
\]
Here the first row uses the separate floors at orders four and five
from the [rank table](quarter-sylvester.md#1-two-comparisons-on-one-factor).
These imply
\[
 u+c<76000000,\quad u+E+a<70100000,\quad
 b>1.79D+2u+7a+3.5E.
\]
[QuarterCoupledContact.lean](../../../ArkLib/Research/ProximityGap/Frontier/QuarterCoupledContact.lean)
checks the implications used in Sections 4 and 5 of that proof at
these constants, including the slope bound with $2E$ and the strict
graph discount. No local determinant order changes.

At joint degree two the previous uniform-in-contact comparison has
floor 107007 at height 214 and contact six. To go beyond it, we use a
second slope to force many high sites. The new square term of the
second jet then determines a quartic, which constrains a different
coefficient through two intersections.

## 2. Two tests at joint degree two

Use the [joint-degree-two comparison](quarter-joint-two-extension.md)
with the same caps as in the mixed resultant proof,
\[
 (m,H,V,W,L,U,K,M)=
 (1000000,125000000000,1766400,843800,244950,490300,314300,843800).
\]
Subtract $(h,11,4,1,2,2,4)$ from the last seven caps. In the
normalization relative to $A_0$, a positive value of
$\sum_x T_{g_x}+n\beta E-nG$ gives a proper section. The table
shows floors of the minima over the indicated orders.

| Slope | $h$ | $\le3$ | 4, 5 | 6 | 7 | $\ge8$ | $n\beta$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| 44356 | 170 | 10277479 | 1764427 | 107068 | 107091 | 1674251 | 1928351 |
| 44356 | 214 | 10276305 | 1764043 | 107007 | 107305 | 1674695 | 1927681 |
| 42000 | 170 | 13456992 | 3192019 | 606840 | −349257 | 241816 | 4037815 |
| 42000 | 214 | 13455820 | 3191633 | 606778 | −349040 | 242270 | 4037138 |

There are 30 and 31 orders respectively, including the final zero
ranks. The comparisons after clearing the positive common denominator
are affine in height. If neither test works,
\[
\begin{aligned}
 107000n+1560000(u+c)+1920000E &\le nG,\\
 606000n-956000b+2500000u+10000000a+4030000E &\le nG .
\end{aligned}
\]
Thus
\[
 u+c<0.04D,\qquad E<0.03D,\qquad b>2D+2(E+a)+2u. \tag{1}
\]
All decimal constants in this proof are exact rationals.

A linear factor of any nonzero coefficient polynomial used below
finishes this case if it passes through more than $5\Delta/2$ centers
in $\mathcal G$, where $\Delta=rD$ is its weighted degree and $r\ge1$.
Take it primitive and lift it over $\mathbb F_p[Z]$ by Gauss's lemma.
Its scalar degree is at most $h$. As in the
[graph argument](quarter-contact-discriminant.md#5-lower-order-at-the-sites-on-a-rational-graph),
identity labels cost at most $kh+n$. For other labels lower the first
test's cutoff by 10000 on the $j$ graph sites of order six or seven.
Each label loses at most $10000rD$ in marked order. The **whole**
new normalized value at each of the changed sites exceeds 4000000
by the rank replay. All unchanged values are positive. Since
$j+u+c>5rD/2$, (1) gives
\[
 4000000j>nG+\frac{10000rDn}{1221780},
 \qquad 1221780=m+5\cdot44356 .
\]
Hence a proper section exists. For the rest of the proof we can
assume there is no such line.

## 3. Four coefficient polynomials

Write $v,B_2,B_3$ for the positive jets and set
\[
 Q=[v^4]f,\quad R=[v^2 B_2]f,\quad
 S=[vB_3]f,\quad V_2=[B_2^2]f,\quad N=6S+4V_2.
\]
Extract exactly the indicated positive jets. The weighted degrees
in $X,Y$ are at most $7D+E,8D+E,9D+E,9D+E,9D+E$ respectively.
Index four and joint degree two imply **$V_2\ne0$**. No other
positive-jet monomial of joint degree two in $B_2,B_3$ is possible.

At a site put $T=X-x$, $y=Y-l_x$ where $l_x=L_x(Z)$.
Denote by $o$ and $s$ the least $i+j$ and $2i+j$ respectively
among nonzero coefficients of $T^i y^j$. Give zero infinite order.
Use $g=6$ or $7$ on $\mathcal G$, truncating larger orders to seven.

The local assertions are as follows.

1. For $Q$, all coefficients with $4i+j<g$ vanish. This also holds
   at every site of order at least four with $g=4$.
2. Both $V_2$ and $S$ have $o\ge g-2$ and $s\ge g$. The same
   bounds hold for $N$.
3. If $Q=0$, then at high sites
   \[
   [T^2y^3]N=0,\qquad [Ty^4]R+2[Ty^5]V_2=0.                \tag{2}
   \]
4. If $Q=N=0$, then on $\mathcal G$
   \[
    o(R)\ge4,\quad s(R)\ge g-1,\quad y^g\mid R(x,l_x+y).
                                                                    \tag{3}
   \]

Here is one way to check all the implications. In the
[normalized Taylor block](quarter-sylvester.md#2-local-cancellation)
write $P=1-z+w-s'$ for the unit there. Add the single column
$4z^2P^2(V_2)_i$ of the same grade. At fixed horizontal index $i$
and grade $t$, set $r=g+4-i-t$. The vanishing rows have weights
strictly below $r$. The four extra combinations in the Lean file
give the following zero expressions. Missing slots are zero.

| $i$ | Minimum $r$ | Expression |
|---:|---:|---|
| 1 | 3 | $2(Q_i+R_i+2(V_2)_i)$ |
| 2 | 4 | $2(Q_i+R_i)$ |
| 2 | 4 | $Q_i-N_i$ |
| 3 | 4 | $Q_i+2R_i+N_i$ |

The value exponents of $Q_i,R_i,N_i,(V_2)_i$ are $t-4,t-3,t-2,t-2$.
Thus the first and third rows give (2), at grades seven and five.
The last row is needed for $[T^3y^0]R$ at order six. The
[verifier](../../../scripts/probes/probe_quarter_multiplicity.py)
also checks the implications in the original coordinates, including
the individual coefficient vanishings in assertions 1 and 2. It
forms the substitution matrix once by multinomial expansion and
again by sparse multiplication. For each target it checks an integer
linear combination of the second matrix with a nonzero multiplier
at most 12. The inputs are 4, 34 and 46 unconditional targets for
orders four, six and seven, plus 12 and 16 with the $Q$ columns
removed. To deduce (3) the last row above is used before setting
$N=0$. No stronger separate vanishing of $R$ is assumed.

If $Q\ne0$, use assertion 1 and (1) in the
[fourth-power argument](quarter-contact-discriminant.md#3-the-fourth-power).
In detail, degree six in $Y$ is precluded by the high sites, and
degrees five and four by $\mathcal G$. In the branch of degree at
most three divide by the vanisher of the $n-a$ sites of order at
least four. The resulting polynomial has weight at most $3D+E+a$,
multiplicity at least two on $\mathcal G$ and at least three at
high sites. Lower degrees are impossible since $b>D+E+a$ and
$n-u>3D+E+a$. Thus in either branch there is a polynomial of
degree $d=7$ or $3$ with top coefficients $c_0,c_1,c_2$ in
descending order. Its reduction has multiplicity at least $d-1$
on $\mathcal G$ and at least $d$ at high sites. The polynomial
$2d c_0c_2-(d-1)c_1^2$ vanishes identically since its degree is at
most $2D+2(E+a)<b$. On $\mathcal G$ the square identity gives
$dc_0(x)l_x+c_1(x)=0$. Since $A-u>D+E+a$, every marked witness
forces an identity. This costs at most $kh+n$ labels. Hence assume
$Q=0$ from now on.

## 4. The quartic and its exceptional sites

Apply [grouping by exact multiplicity](quarter-multiplicity-groups.md)
with cap nine to $V_2$ and to $N$ if the latter is nonzero, using
assertion 2 and (1). Since the graph case has been treated, either
nonzero polynomial $P_0$ has the form
\[
  P_0=H L C^2,\qquad \deg_Y L=1,\qquad \deg_Y C=4,
\]
where $H$ is horizontal, $L,C$ are primitive over $K_0[X]$, and
$C$ is squarefree. Write $h_0=\deg H$ and
$\deg_{(1,D)}C=4D+e$. Then $h_0+2e\le E$. In particular
$h_0\le0.03D$ and $e\le0.015D$. Discard the zeros of $H$ from
$\mathcal G$. The remaining set $\mathcal U$ has size $g_0\ge3.93D$
and contains $b_0\ge1.97D$ high sites.

On $\mathcal U$, $o(C)\ge2$ and $s(C)\ge3$.
Call a site regular for $C$ in this paragraph if
$[y^3]C\ne0$ and $[Ty]C\ne0$. The
[quartic determinant calculation](quarter-multiplicity-groups.md#the-squared-quartic)
charges every site at least three, and every other site at least
four. The total is at most $12D+6e\le12.09D$. Thus at most
$12.09D-3g_0\le0.30D$ sites fail these two conditions. At least
**$1.67D$ high sites** in $\mathcal U$ are regular for $C$.

At each such high site, $C_0=C(x,l_x+y)$ starts at $y^3$ and
$C_1=[T]C$ starts at $y$. The specialization of $L$ must be
$\ell y$ with $\ell\ne0$, because $s(P_0)\ge7$. Consequently
\[
\begin{aligned}
 [Ty^5]P_0 &= 2H(x)\ell [y^3]C\,[Ty]C\ne0,\\
 [T^2 y^3]P_0 &= H(x)\ell ([Ty]C)^2\ne0 .
\end{aligned}                                                       \tag{4}
\]
In the second equality the term $2C_0[T^2]C$ already starts at
$y^3$ before multiplication by $\ell y$, so only $C_1^2$ contributes.

For $P_0=N$ the second line contradicts (2), proving **$N=0$**.
Use the quartic of $P_0=V_2$ for the rest of the proof. The first
line and (2) give **$[Ty^4]R\ne0$** at every regular high site of
this quartic. In particular $R\ne0$ and (3) now applies.

## 5. Two intersection estimates

At a site put $v(P)=s(P)-o(P)$, so $0\le v(P)\le o(P)$.
For polynomials $F_1,F_2$ with no common factor of positive
vertical degree, with $F_1$ primitive and of positive vertical degree,
write $d_i=\deg_Y F_i$ and $\Delta_i=\deg_{(1,D)} F_i$.
We will use
\[
 \sum_{x\in\mathcal U}
 \big(o(F_1)o(F_2)+v(F_1)v(F_2)\big)
 \le d_1\Delta_2+d_2\Delta_1-d_1d_2D .                    \tag{5}
\]
Indeed the right side bounds the degree of the nonzero resultant
by the sum of vertical indices in each determinant term. For
primitive factors choose one local projective chart fixing the
center and avoiding all roots at infinity in both reductions.
The root valuations in this chart are nonnegative, and the
resultant order is at least the sum over cross pairs of the smaller
valuation. Let $c_i(t)$ count the roots of $F_i$ of valuation at
least $t$. Thus the order is at least $\int_0^1 c_1(t)c_2(t)\,dt$.
On each half of $[0,1]$ the mean product is at least the product
of the means, since both functions are nonincreasing. Their two
means are $o(F_i)+v(F_i)$ and $o(F_i)-v(F_i)$ by the
[local splitting computation](quarter-contact-discriminant.md#4-discriminant-estimates-and-rational-factors).
This gives (5) for primitive inputs. A horizontal order $z$ in
$F_2$ adds $d_1 z$ to the resultant order, at least
$(o(F_1)+v(F_1))z$. This handles all content and includes the case
$d_2=0$.

For $C$ put $q_C=o(C)(o(C)-1)+v(C)^2$, with the analogous notation
for any primitive factor. These are lower bounds on the respective
local discriminant orders.

**The quartic has no linear factor.** If $C=L'B'$ with $L'$ linear,
let $j$ count the retained sites it passes through. Then
$j\le5(D+e)/2$. The squarefree cubic $B'$ has $q_{B'}\ge3$ off
those sites, and $q_{B'}\ge1$ on them because there $o(B')\ge1$
and $s(B')\ge2$. Hence
\[
  6D+4e\ \ge\ \sum_{\mathcal U}q_{B'}
      \ \ge\ 3g_0-2j\ \ge\ 3g_0-5(D+e)>6D+4e ,
\]
a contradiction. There are just two possibilities, an irreducible
quartic or two distinct irreducible quadratics.

**First intersection.** We claim $C\mid R$. If $C$ is irreducible
and does not divide $R$, the left side of (5) is at least
\[
 \sum_{\mathcal U} (o(R)+s(R))\ \ge\ 9g_0+b_0.
\]
For the first inequality use $o(C)\ge2$, $s(C)\ge3$ and
$o(R)\ge v(R)$. The second follows from (3). This exceeds
$32D+4E+8e$, an upper bound in (5).

Now let $C=F_1F_2$ be the product of two quadratics. At all sites
in $\mathcal U$ each has $s(F_i)$ equal to one or two because
$s(C)\ge3$ and each reduction is nonzero. In particular
$o(F_i)\ge1$. At least $g_0-(2D+2e)$ sites have $s(F_1)=2$.
Indeed every site with $s(F_1)=1$ has $s(F_2)=2$, so costs
$q_{F_2}\ge1$. At a site with $s(F_1)=2$ the pair in (5) against
$R$ costs at least $s(R)\ge5$ and elsewhere at least $o(R)\ge4$.
If $F_1$ does not divide $R$, (5) implies
\[
 4g_0+g_0-(2D+2e)\le16D+2E+8e ,
\]
which the bounds on $g_0,E,e$ exclude. Both quadratics therefore
divide $R$. Primitivity gives the divisibility in $K_0[X,Y]$.

**Second intersection.** Put $R'=R/C$, of weight at most $4D+E$
and vertical degree at most four. For any nonnegative integers
$x,y$ one has $2x+y\le x(x-1)+y^2+2$, by
$(x-1)(x-2)+y(y-1)\ge0$. Hence $o(C)+s(C)\le q_C+2$.
If $C,R'$ have no common vertical factor, the left side of (5)
is at least
\[
\begin{aligned}
 \sum_{\mathcal U}(o(R')+s(R'))
 &\ge 9g_0+b_0-(12D+6e+2g_0) \\
 &= 7g_0+b_0-(12D+6e)>16D+4E+4e ,
\end{aligned}
\]
again impossible. Thus $C,R'$ share a factor of vertical degree
at least two.

## 6. The last local contradiction

We now have $\deg_Y R\ge6$. Equality would force the leading
coefficient of $R$ to vanish at every high site by (3), although
its degree is at most $2D+E<b$. So $\deg_Y R\ge7$ and the
leading coefficient has degree at most $D+E$. Among the $1.67D$
or more regular high sites in Section 4, choose one where this
coefficient is nonzero. The specialization $R_0$ is nonzero and
divisible by $y^7$. Since $C_0$ has order exactly three in $y$ and
$\deg_Y R'\le4$, the specialization $R'_0$ is a nonzero multiple
of $y^4$. In particular $R'$ has vertical degree four.

If the shared factor has degree four, $R'$ is a horizontal multiple
of $C$, contrary to the different orders of the nonzero reductions.
Otherwise write $R'=F A'$ with $\deg_Y F=\deg_Y A'=2$ and $F\mid C$.
Both reductions are nonzero multiples of $y^2$. Therefore
$y^2\mid [T]R'$ by the product rule. But then
\[
  [T]R=([T]C)R'_0+C_0[T]R'
\]
is divisible by $y^5$, contradicting the nonzero coefficient
$[T y^4]R$ from Section 4. This finishes the joint-degree-two case.
The Lean theorems `exclude_combination` and `exclude_mixed` prove
both contradictions given the local equations, factorizations and
conditions at the retained sites.


## 7. The other intervals and the bill

Begin with [the preceding schedule](quarter-sylvester.md#6-remaining-cases-and-total-cost).
The initial jet degree $\lfloor(67A-1)/D\rfloor$ is 121. Set the
entry triples to $(2290,121,52)$, $(1536,80,23)$ and $(625,36,11)$.
Increase the Primary and Bridge heights to 2290 and 2410. As before
the Primary section fits inside the Bridge caps. Use all three exit
tests at each of the last two triples.

Move the Middle cut to $1579D/250$. Below this cut only a single
factor is possible. Its integer excess is at most
$\lfloor(1579/250-4)D/3\rfloor=\lfloor193D/250\rfloor$ as in the
[adaptive estimate](mca-adaptive-contact.md#3-allocation-of-the-interpolation-steps).
Replace the last three Short corners by
\[
  (222,9,4,9),\quad(218,9,4,10),\quad(215,9,4,107/10).
\]
In Tall and rows 10, 11 and 15 use $9D+200000000$ for the common
endpoint. The uniform floors in the order Primary, Bridge, Early,
Middle, Short and Tall are 3212, 12929, 432, 123, 2822 and 50018.
Increase the scalar height of signed row 1 to
600000000. In row 12 increase the last covered height to 221. In
row 14 increase it to 217 and end the weighted-degree interval at
$107D/10$. The 987 orders of rows 0, 1, 3, 4 and 8 through 15
give respective minimum floors 81114, 6696, 83477, 30517, 164510,
914472, 84643, 118776, 96944, 499420, 1031556 and 195549.

The two tests of Section 2 have the same clearing caps and cost as
the old joint-degree-two test. The graph discount only decreases
local orders. Regularity and index four still imply degree one in
the third jet, as required in the [cleared fee](quarter-joint-two-extension.md).
The coverage replay checks 64,360 triples for both joint degrees.
Of these 17,720 close directly and 46,640 by sections. At degree 11
and index four direct coverage ends at height 169. The largest
charge is at $(168,33,3)$. Adding the identity allowance even there
gives
\[
\begin{aligned}
 &154087741972353690189243326502508084000+214k+n\\
 &\qquad=154087741972353690189243326561027013408\\
 &\qquad<154095187621958656428822154526901524485
     =\lfloor P_{\rm BLS}/2^{128}\rfloor .
\end{aligned}
\]
This proves the stated safety bound by the original marked-support
reduction. It does not determine the first failing error count.

## Reproduction

Use Python with assertions enabled and install SymPy for the
independent audit.

~~~sh
python3 -B scripts/probes/probe_quarter_multiplicity.py
python3 -B scripts/probes/probe_quarter_multiplicity.py --only audit
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/QuarterMultiplicityGroups.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/QuarterQuarticProducts.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/QuarterMultiplicityContact.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/QuarterCoupledContact.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/QuarterSylvesterOrders.lean
~~~

The `--only local` option checks the order implications, quartic
determinant bounds and both complete lists of multiplicity shapes.
The audit includes the independent rank, prefix and cleared-degree
checks of the preceding schedule.
