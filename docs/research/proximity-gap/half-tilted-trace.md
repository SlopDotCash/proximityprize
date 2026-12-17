# Tilted trace for half-rate quadratics at 722,375,000 agreements

Take one centre on any injective grid of length $n=2^{30}$ over a prime field of size
$p\ge P_{\rm BLS}$, with any positive finite interleaving width.
Use the [packed residual reduction](residual-synthesis.md) by first
choosing 722000000 of the available hits. Keep its regular trajectories
and the [active degree bound](active-products.md) $\Delta\le31275506287$.
Return to the full agreement count and put
$n=2^{30}, k=2^{29}, D=k-1, A=722375000,\gamma=A-D+4$.
Use exactly $A$ marked hits per trajectory. Write $F$ for the packed field.
The factor $H$ is primitive over $F[X]$,
irreducible in jets over $K=F(X)$, and has last degree two. The following **six cases cannot
carry the residual population** $R=146759943553630590310599705471681762236$.
Write $w,d$ for the exact derivative weight and total jet degree. Grade means the maximum of $3t+2x$ for total jet degree $t$
and positive-slot length $x$.

| Weight | Degree | Minimum grade | Deficit split U | Low-contact margin | Weighted margin |
|---:|---:|---:|---:|---:|---:|
|11|24|94|1400000|392096|2968215|
|11|25|93|1400000|325917|2897848|
|11|26|90|1650000|74589|2379451|
|11|27|81|1400000|194833|2749815|
|12|22|74|1800000|120428|2291104|
|12|23|69|1800000|1531939|3729924|

This is a written exclusion without any extra condition on the discriminant or any
Hankel nonvanishing assumption. The last section also excludes larger
degrees within the census. Lower grades in the stated degrees and the
unrestricted list bound remain separate questions.

## 1. Forcing one distribution of tight words

Let $g_x$ denote [free contact](critical-product.md#the-source) at site $x$, and $\Delta$ the degree using
weights $1,D,D-1,\ldots,D-4$ including the independent variable.
On a regular trajectory $f$ with marked hits $I_f$, let
$$
 u_f=\Delta+\gamma-\sum_{x\in I_f}g_x\ge0.
$$
This follows by evaluating the last partial. A word is tight here when $u_f<U$.
The supports below list the contact order, weight, degree, last
exponent and grade caps, respectively for weights 11 and 12.
$$
 (480000,355147,645868,66492,2256774),\qquad
 (480000,353737,645868,66269,2261364).
$$
Write their entries as $(m,W,v,c,h)$. Let $Z$ count jet monomials and $C$
be the sum of their discounted degrees plus $n$ times the triangular rank at $m$.

For cutoff $L$, spacing $\eta$, and grade lower bound $\mu$,
let $M$ count monomials and indices $l\ge1$ with the four caps diminished
by $l(w,d,2,\mu)$, additionally satisfying
$$
 3t+(3d+1)l\le\lfloor 3(L+W+\eta)/D\rfloor.
$$
Here $3\eta\ge D$ in every use. By [the maximizing cofactor argument](critical-product.md) and [the shifted height count](primary-7224.md),
a surplus strictly larger than $\eta M$ supplies a proper cofactor section whenever
every word receives total imposed order at least $L$ on its marks
and has $\sum_{x\in I_f}g_x-\Delta\le\eta$.
Indeed if one word escapes a maximizing cofactor, factoring a source polynomial as
$H^b B$ and evaluating its cofactor gives $L-\Delta(H^bB)\le b\eta$
for that maximizer, hence for every source polynomial below cutoff. The deficit filtration
then forces divisibility by $H^l$ in the block $((l-1)\eta,l\eta]$.
There are at most $\eta$ deficit levels in that block. For a monomial
of degree $t$ in a quotient by $H^l$ its derivative weight is at
most $W-lw$, so its discounted degree is at least $tD-W+lw$.
Thus $tD+l(\Delta+w+\eta)\le L+W+\eta$, giving the stated cut
since $\Delta+w\ge dD$ and $3\eta\ge D$. This works equally
with site-dependent orders.

For non-tight words take $(L,\eta)=(mA,\gamma-U)$ with surplus $LZ-C$.
For the tight population after removing the coefficient roots below,
put $\alpha=A/n$ and let $p_x=\Pr(x\in I_f)$ for a distribution
of its words. Empty populations cost nothing. If every such distribution has
$V=n^{-1}\sum(p_x-\alpha)^2\ge V_0=1/10000$, use [the weighted interpolation estimate](weighted-curvature.md).
Let $P$ count positive-slot tuples under the weight and last caps and
$\ell=\operatorname{round}(7Z/(9P))$, respectively 379624 and 380655.
For the minimum-norm distribution take orders
$\lfloor m+\ell\sqrt{V_0/V}(p_x-\alpha)\rfloor$. First variation gives
$\sum_{x\in I_f}(p_x-\alpha)\ge nV$, so use
$$
 L=(m-1)A+\lfloor n\ell V_0\rfloor,\quad
 \eta=\gamma,\quad
 S=LZ-C-Pn(9\ell^2V_0/14+\ell/10).
$$
The debit follows from the two-sided triangular slope bound and
$\sqrt{V_0}\le1/30$. Both margins in the table are conservative integer
floors of $(S-1)/M-\eta$, with the corresponding surplus in each case.

The regular section price is
$B=\lceil (8/3)(k+80)^3\phi(d,w;v,W)\rceil$ from [the regular section bound](primary-w-half.md).
We have $2B+27<R$. Thus after ignoring up to 27 coefficient roots as needed,
if the factor carries $R$ words there must be a distribution of tight words
with $V<V_0$. Otherwise the two proper sections cover them. A single such
distribution suffices below.

Three extra grade tests use uniform orders with $\eta=\gamma$, on the entire
population. The margins for $(w,d,\mu)=(11,27,91),(12,22,82),(12,23,82)$
are 415048, 495412, 1661830 respectively.

## 2. Short coefficients and all weight-twelve cases

Let $r$ be the shortest length of any positive-slot monomial of maximum weight
with nonzero coefficient $B_0(X,Y_0)$. Ignore its at most $d-r$ polynomial roots.
Use the retained partition $\pi$ of [the Newton comparison](nine-ranges.md) and [the retained-degree argument](higher-7224.md).
Group primitive factors by exact multiplicity and delete groups of ordinate degree one.
Each other group of degree $s$ and multiplicity $j$ contributes $s$ copies of $j$.
Write $d_0=r+\sum\pi$. Always $d_0\le d$ and $\mu(H)\ge3d_0+2r$.
If $d_0\le21$, the existing four-section result of [the higher-weight estimates](higher-weights.md) on 722000000
hits applies exactly as in [the retained-degree reduction](higher-7224.md).
The price using actual degree and caps $(4\cdot429120,4\cdot235968)$ plus
27 exceptions is below $R$ in each row.

At weight twelve, $r\ge8$ and $d_0\ge22$ force grade at least 82.
At weight eleven, $d_0=27,r\ge5$ forces grade at least 91. These are excluded
by the extra tests. For the other short cases the verifier checks every retained
partition in these ranges.

| Retained degree | Length tested |
|---:|---:|
|22,23|3–7|
|24–26|3–5|
|27|3–4|

Specifically, use the translated losses of [the higher-weight estimates](higher-weights.md) and the Newton
inequality (3) in [the Newton comparison](nine-ranges.md), recomputing $A,\alpha$. Its right side for
weight nine, $B_\pi-QnV$ with curvature normalized, loses at most 3 at
weights eleven and twelve. The program verifies
$B_\pi-3-QnV_0>1800000$ by exact local quadratic tests. This contradicts
the tight distribution. Only **weight eleven with $r\ge6$** remains.

## 3. A small degree bound from the separant

Write $H=az^2+bz+c$, $z=Y_4$, $S=2az+b$, $T=b^2-4ac$.
The discriminant satisfies
$$
 T=S^2-4aH,\qquad g_x(T)\ge2(g_x-1),\qquad \Delta(T)\le 2(\Delta-D+4).
$$
Indeed the free last variable costs one parameter power per differentiation,
so $S$ and $2a$ have orders at least $g_x-1,g_x-2$.
Also $T(f)=S(f)^2\ne0$. For every polynomial divisor $Q$ of $T$,
$$
 0\le \Delta(Q)-\sum_{x\in I_f}g_x(Q)\le2u_f.                 \tag{1}
$$
Both factors evaluate to nonzero polynomials, so their marked
orders sum to at most their respective discounted degrees. The two nonnegative deficits for $Q,T/Q$ add to the deficit for $T$,
which is bounded as displayed. This argument uses no assumption on branch multiplicities.

In particular take any squarefree product of ordinate factors in $K[Y_0]$ of $T$,
cleared primitively. By Gauss's lemma it divides $T$ over $F[X]$.
Let $q_0=\deg_{Y_0}Q$, $\Delta(Q)=q_0D+E$, $E\ge0$.
Write $b_x=g_x(Q)$, the ordinary multiplicity, in $[0,q_0]$ by primitivity.
The [all-fibre discriminant estimate](tight-quadratics.md#discriminants-on-all-fibres) gives
$$
 \sum b_x(b_x-1)\le(q_0-1)(q_0D+2E).
$$
Indeed the binary discriminant has this degree bound by homogeneity. A
generic projective ordinate change fixing the mark makes the leading
coefficient a unit locally. The clipped root valuations sum to $b_x$
and each pairwise minimum dominates the product of the clipped valuations.
This gives the displayed local cost after removing the diagonal.
The discriminant is nonzero by squarefreeness and the degree bound.

Taking expectations in (1) and using Cauchy–Schwarz with $b_x-q_0/2$ gives
$$
 \alpha\sum b_x\ge q_0D+E-3600000-nq_0/200 .
$$
For $6\le q_0\le52$, set $s=73q_0/100$. Then
$$
 (2s-1)(q_0D+E-3600000-nq_0/200)/\alpha-ns^2
   >(q_0-1)(q_0D+2E).
$$
The verifier checks the inequality at zero and the slope in $E$ for every
integer shown. This contradicts $b_x(b_x-1)\ge(2s-1)b_x-s^2$.
Since $\deg T\le 2d-2\le52$, **$q_0\le5$**.

## 4. All transverse odd divisors involving a derivative slot

Use the three functions $I_2,I_3,J_4$ of [the quarter-rate proof](twenty-nine-quarter.md).
On the regular chart write $B_i=H_{Y_{4-i}}/S$ and use primes for
the trajectory derivation $\mathcal D$ extending $\partial_X$ with
$\mathcal D Y_i=(i+1)Y_{i+1}$ for $i<4$ and $\mathcal D H=0$. Set
$$
 I_j=[u^j] (1+\textstyle\sum_{i=1}^4 B_i u^i)
          \exp(-\textstyle\sum_{i=1}^4 B_1^{(i-1)}u^i/i!),\qquad
 J_4=I_4+I_2^2/2-I_3'/2+I_2''/12 .
$$
In particular $2I_2=2B_2-B_1^2-B_1'$ is the expression of
[the contact-deficit identity](contact-deficit.md#a-common-polynomial-identity).
[ContactDeficit.height](../../../ArkLib/Research/ProximityGap/Frontier/ContactDeficit.lean)
proves the corresponding low-height estimate in Lean given the contact
chain and degree inputs. Take partials indexed $2,3,4$ with separant
degree allowance $\Delta-D+4$ and deficit $u_f$. Dividing the
contact-deficit numerator by $S^2$ gives $2I_2$. This expression
has a representation with square denominator of degree at most
$2u_f$ and numerator zero or of degree at most $2u_f-2$.
The higher invariants and the geometric counts below
are written arguments. Use $F_2=I_2,F_3=I_3,F_4=J_4$. For $h_j=\min(j,3)U$ and
$m_j=2h_j$ take the determinants of the matrices
$$
 \left(\frac{\mathcal D^{32+i+l}F_j}{(32+i+l)!}\right)_{0\le i,l<m_j}.
$$
The [locator cancellation](amplified-hankel.md#locator-cancellation) gives the same invariants on a tight
trajectory after replacing the $B_i$ by polynomials of degree at most $u_f-i$
over one denominator of degree at most $u_f$. This follows by multiplying the
variation argument by the marked locator and dividing its output by the product
of the contact powers. The logarithmic term cancels the locator. In $J_4$
the apparent fourth denominator power cancels, as proved in
[the cubic denominator identity](twenty-nine-quarter.md#a-fourth-invariant-with-a-cubic-denominator).
Thus the denominator has degree at most $h_j$ and the numerator
degree is strictly below $h_j$. The translated denominator has nonzero
constant term in $K$. Its recurrence bounds each matrix rank by $h_j$.

If any determinant is generically nonzero, clear by
$S^{\Lambda_j}$ with $\Lambda_j=m_j(m_j-1+j+32)$.
The cleared section has this level in the separant ladder and vanishes to
order at least $m_j-h_j$ at each tight target by the rank deficiency. The largest derivative index is at most
$12U+30<k$, and $\max(32U+200,\Delta+4)<p$.
By the [counting lemma](amplified-hankel.md#level-and-multiplicity) the tight population costs at most
$$
 \mathcal E(d,11,2)(k+4)^3(12U+70)
$$
where $\mathcal E$ is [the ladder degree](separant-ladder.md) equation (1). Indeed
$\Lambda_j/(m_j-h_j)\le12U+70$. The four Taylor tails are parameters
by [the saturated-contact theorem](saturated-contact.md), since $U<A-D$. The largest sum of this price and
the non-tight section price is **141080134684024091860129832592006243328**,
leaving 5679808869606498450469872879675518908 below $R$.
Here and in the trace count we include all tight targets, even
roots of the coefficient omitted for the moment argument.

If all three determinants vanish identically, write $T=V^2R_0$ over
$K[Y_0,\ldots,Y_3]$ with $R_0$ squarefree, including its scalar.
From here $V$ denotes the square factor's root. Let
$$
 D_0=\partial_X+Y_1\partial_0+2Y_2\partial_1+3Y_3\partial_2,
 \qquad A_0=aD_0-2b\partial_3 .
$$
For each irreducible $P\mid R_0$ involving a positive slot with $P\nmid a$,
we have $P\mid A_0P$. This is the [ramification test](amplified-hankel.md#a-sufficient-ramification-test)
with the cubic-denominator extension through degree 27 of
[the three-determinant argument](twenty-nine-quarter.md#when-all-three-determinants-vanish).
In detail, write $z=-b/(2a)+vP^\rho$, where $v$ is an unramified unit
and $2\rho$ is the odd multiplicity, at most 51. If $A_0P$ is a unit,
the integral part of the derivation drops half-integral order by one.
For largest slot three the half term in $-B_1'/2$ detects the branch.
For largest slot two or one, $B_1$ with half order $\rho$ is detected
by $-B_1''/6$ in $I_3$. Otherwise slot two is detected by $B_2$ in $I_2$.
For slot one with later $B_1$, either $B_1'$ has half order $\rho$, giving
the third derivative term in $I_4$, or $B_3$ detects the branch in $I_3$.
In the former case, after failure of the first two tests their half orders
exceed $\rho,\rho-1$ respectively, so the correction to $I_4$ cannot cancel
order $\rho-2$. The indicated orders $\beta$ lie in
$\{\rho,\rho-1,\rho-2\}$. Shift 32 exposes the leading moment matrix
$((32-\beta)_{i+j}/(33)_{i+j})$ in rising factorials. Its determinant
product has no zero factor in sponsor characteristic. This reasoning covers
repeated odd factors, even when the original hypersurface is singular there.

Take $Q$ in §3 to be precisely the product of the remaining ordinate factors
of $R_0$ not dividing $a$. Factors shared with $a$ divide $b$ as well,
so the product rule gives
$$
 R_0\mid Q A_0 R_0 .                                               \tag{2}
$$
Even discriminant multiplicities require no test.

## 5. Tilted two-coordinate count for the entire exceptional case

In the function field put $r_0^2=R_0$, $2az=-b+Vr_0$, $M=aQ$,
$\mathcal A=M\mathcal D$. For base functions $f$,
$$
 \mathcal A f=Q(A_0 f+2Vr_0\partial_3 f),\qquad
 \mathcal A r_0=\frac{Q A_0 R_0}{2R_0}r_0+ QV\partial_3 R_0.
$$
By (2) these preserve the polynomial two-coordinate ring.
The absence of weight-eleven terms of length below six forces
$\partial_3 a=0$, so $\mathcal D M=D_0M$ is polynomial too.
This removes the split and ramified leading-coefficient penalties of
[the quadratic trace argument](quadratic-trace.md).

Assign the four base slots weights **$(0,2,5,8)$** in addition to ordinary
total degree. For a positive monomial of original weight $j$ and length $l$
in the base, the new weight is $3j-l$. The caps of $(a,b,c)$ are **$(5,16,27)$**.
Indeed $a$ has ordinary derivative weight at most two, since any term attaining
three would give a length at most five in $H$. For $b$, weight seven
requires at least five base factors and weight six requires at least two.
For $c$, weight eleven requires at least six and weight ten at least four.
The verifier checks all positive-slot monomials within the original weight cap. Assign $r_0$ half the degrees of $R_0$
in both filtrations, taking coordinatewise maxima for sums. Then $Vr_0$ has
caps $(d-1,16)$ by the discriminant identity. Since $D_0$ adds at most
$(0,3)$ and $\partial_3$ saves $(1,8)$, the displayed formulas raise caps
by at most $(d-2+q_0,8)\le(30,8)$, also relative to the assigned caps of
$r_0$. The same bound holds for $\mathcal D M$.

For $c_i=\mathcal D^iY_0/i!$, put $N_i=M^i c_i$.
The recurrence
$(i+1)N_{i+1}=\mathcal A N_i-i(\mathcal D M)N_i$
gives polynomial coordinates and caps $(1+30i,8i)$.
Consider products of at most $m$ Taylor functions through $c_{k+3}$.
Writing $L=k+4,l=mL$, multiply this entire space by $M^l$ in the
function field. This is injective even if $M$ vanishes at targets.
Both coordinates have caps $((30+1/L)l,8l)$ by padding with $M$.
The dimension is at least the tight population times $m^4/24+O(m^3)$
before multiplication, by products of the four independent tails times
fixed point separators as in [the quadratic trace argument](quadratic-trace.md).

For caps $(El,Gl)$ the normalized leading dimension of the base is
$$
 \frac{G^3}{2\cdot5\cdot8}\left(4E-G(1/2+1/5+1/8)\right).
$$
This integrates the remaining $Y_0$ width over the positive simplex,
whose mean exponent in a slot of weight $i$ is $G/(4i)$. Here
$E=30+1/L$, $G=8$, so total degree never clips the positive simplex.
Doubling for the two coordinates and multiplying by $L^4$ bounds the
tight population by **120587567379319876229106044239889152082**.
Adding the non-tight section still leaves slack. This finishes the six cases.

## Checks at larger degree and a limitation of the raw moment method

In the same residual census the ordinary uniform cofactor comparison also
excludes all quadratics with $w\ge11,d\ge28$ or $w\ge12,d\ge24$.
Use the respective supports above, $L=mA,\eta=\gamma$, and grade shifts
84 and 72 respectively. The margins are 1452085 and 2012068. The mass only
decreases as actual degrees and weight rise. Maximizing the section price over
the applicable census triples gives ceilings 2570628849206238767726845744543665721
and 2563131748929924988708571216148838628, both below $R$.

The complete short-coefficient replay passed 1312 partitions and 689901 local
states with minimum margin 14385057. The separate grade-91 step matters.
For example, retained degree 27, length 5 and multiplicities
$(1,1,5,5,5,5)$ force grade at least $3\cdot27+10=91$, so it is
covered independently before applying the short-coefficient test.

## Replay

Run the [exact verifier](../../../scripts/probes/fourth_order_lists/half_tilted_trace.py)
from the repository root with assertions enabled.

    python3 -B scripts/probes/fourth_order_lists/half_tilted_trace.py

It checks the two cone specializations, source and grade margins,
ordinate inequalities, tilted caps, ladder degree, section prices,
translated bands and local moment inequalities. The determinant
nonvanishing implication is proved symbolically above. The verifier
does not construct the production-size matrices.
