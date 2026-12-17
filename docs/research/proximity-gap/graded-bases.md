# Graded Taylor base points at half rate

For $n=2^{30}$, $k=2^{29}$, every injective evaluation grid over a
prime field of order $p\ge P_{\rm BLS}$ and every positive interleaving
width, **350,393,140 errors are safe**. The first failing error count is
at least **350,393,141**, a gain of 97,194 over
[Taylor base points](taylor-base-points.md). This is a computer-assisted
written bound. The exact first failure remains open.

The largest charge comes from a final equation of degree fifteen and
weight eight. A third degree bound reduces the space used to interpolate
the four Taylor equations. We keep the subtraction for their common base
points by lowering the degrees of four univariate multipliers. A second
deformation handles weight nine.

## Supports and deletion tests

Use the [primary interpolation and scalar packing](isolated-half.md#inputs-and-primary-interpolation)
with $A=723348684$ agreements, $D=k-1$, $\ell=33$, power parameter 47,
$\gamma=A-D+4=186477777$ and $\mathcal B=kn/A$.
Write $t$ for total jet degree, $a$ for derivative weight with weights
$0,1,2,3,4$, and $x$ for degree in the positive-order jets. The supports
impose $(a,t,\deg_{Y_4},3t+2x)\le(W,v,c,C)$ at local order $m$.

| Support | $m$ | $W$ | $v$ | $c$ | $C$ |
|---|---:|---:|---:|---:|---:|
| Primary | 2330 | 1714 | 3100 | 428 | 10985 |
| Light | 1000 | 724 | 1348 | 100 | 4721 |
| Middle | 8000 | 5792 | 10784 | 760 | 37768 |
| Linear | 32000 | 23168 | 43136 | 4272 | 151072 |
| Graded linear | 120000 | 86880 | 161760 | 16020 | 566520 |
| Quadratic | 600000 | 431400 | 808800 | 56700 | 2826000 |

Let $Z,P,U$ be the count and the sums of $t,a$ on a support, and
$\rho$ its [unrestricted local rank](clipped-rank.md). The primary
cutoff $L=mA-(\ell-1)(A-D)=1679435144984$ exceeds $Dv$ by
$15135320884$. The primary margin $L(Z-1)-DP-n\rho$ is
$5248644427826960270316$. The initial squarefree exceptional product has
degree and weight at most $(d_0,w_0)=(93,51)$. The verifier checks the
other primary hypotheses including the characteristic inequalities.

For every auxiliary use the [positive-part correction](graded-isolation.md#parameters-and-interpolation)
with $z_t$ the number of monomials at total degree $t$. The source
surplus is at least
$$
 mAZ-DP+U-n\rho+\sum_t z_t(Dt-mA-W)_+.
$$
Indeed $(mA-Dt+a)_+$ exceeds the signed width by at least
$(Dt-mA-W)_+$. The unrestricted rank still bounds the local cost.

For the current product $G$ let $(d,w,q)$ denote total degree,
derivative weight and last degree. Then $4q\le w\le3d+q\le4d$.
Write $\Delta=\Delta_*(G)$ for degree with weights $1$ on $X$ and
$D-i$ on $Y_i$, and $\mu$ for degree with weight $3t+2x$.
Use the [graded quotient comparison](graded-tilt.md#the-quotient-test)
under contact sum $\sigma\le\Delta+\eta$, $\Delta+w\ge Dd+e$ and
$\mu\ge\mu_0$. At step $i\ge1$ the loss sums
$(u+\eta)_+-u_+$ with $u=mA+W-i(Dd+e+\eta)-Dt$ under the caps reduced
by $i(w,d,q,\mu_0)$. First cancel ranks using the actual additive
degrees, then enlarge the supports in this nonnegative sum.
The ordinary test takes $(\eta,e,\mu_0)=(\gamma,0,3d)$.
For fixed allowance, increasing the reductions and $Dd+e$ can only
decrease the loss. A strict positive margin permits
[regular deletion](isolated-half.md#deletions-and-source-widths).

For $q\ge2$ use the following cases.

* At $w\ge12$ use Light at $(3,12,2)$. At $10\le w\le11$ use Middle
  at $(3,10,2)$.
* At $w=9$ necessarily $q=2$. Use Middle and the
  [two-derivative alternative](shared-contact.md#2-a-second-derivative-forces-a-larger-actual-degree)
  with $u_0=15000000$. Either $\eta=\gamma-u_0=171477777$ suffices
  or the witness gives
  $\Delta\ge D-4+4(A-u_0)+5(D-4-u_0)_+$. Use the ordinary allowance
  in the latter case and the maximum of $Dd$ and this lower bound plus
  $w$ for $Dd+e$. Both tests reduce to $(3,9,2)$, with $e=4369007454$
  in the witness case.
* At $w=8$ also $q=2$. Through degree eleven use Middle at $(2,8,2)$
  with the [frequency allowance](filtered-incidence.md#high-contact-on-the-quadratic-product)
  $\Gamma+8=132734927$. At degree twelve the same test works if
  $\mu\le39$. Indeed $[Y_4^2]G$ only involves $X,Y_0$, and
  $Y_0^jY_4^2$ costs $3j+10$, so $j\le9$. This is the degree condition
  needed both for the ten-contact divisibility argument and the
  exceptional-root count.
* At $(12,8,2)$ with $\mu\ge40$ use Quadratic with $\mu_0=40$.
  From degree thirteen use its ordinary test at $(13,8,2)$.

For $q=1$ one factor remains. Use Light at $(4,12,1)$ for $w\ge12$
and Middle at $(40,4,1)$ for $d\ge40$. Thus a larger auxiliary is
only needed within $(39,11)$. Use Linear at $(3,10,1)$ for weights
ten and eleven and one degree above each cap in the following table.

| Weight | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---:|---:|---:|---:|---:|---:|
| Largest degree retained | 27 | 25 | 22 | 19 | 15 | 9 |

At $(15,8,1)$ delete with Graded linear if $\mu\ge49$, taking
$\mu_0=49$. This leaves $\mu\le48$ in that cell. At each retained
factor use Light at $(1,4,1)$ with allowance four for the words with
$\sigma\le\Delta+4$. For the remaining regular words the
[saturated contact argument](saturated-contact.md) gives four
independent Taylor differentials. The isolated cost $I(d,w)$ is
the [usual bound](isolated-half.md#counting-isolated-trajectories)
$T(d,w)(k+4)^4$ except in the six cells treated next.

| Auxiliary | Number of tests | Minimum surplus minus loss |
|---|---:|---:|
| Light | 3 | 16147832838485792382 |
| Middle | 5 | 3616401307808317620732590 |
| Linear | 7 | 9533462267582320596756405891 |
| Graded linear | 1 | 825158978096329927822346664354 |
| Quadratic | 2 | 14473970567620667025937035017546 |

## Taylor numerator presentations

The six cells are $w=8$, $12\le d\le15$, and $w=9$, $8\le d\le9$.
Put $E=d-1$, $G_*=w-3$. At a transcendental centre write the final
factor as $H=SY_4-P_0$. Form the following polynomials over the
packed function field before any algebraic closure.
$$
 \mathcal L=\partial_X+\sum_{i=0}^3(i+1)Y_{i+1}\partial_{Y_i},
 \qquad R=\mathcal L S,\quad B=\mathcal L H,\quad C=B_{Y_4},
 \qquad \mathcal V=S\mathcal L-B\partial_{Y_4}.
$$
Here $C$ denotes a generator, independent of the support cutoff notation.
At $(15,8)$ only, impose the third grading $\lambda=4t+a$.
Total degree fifteen forces $45+2x\le48$, hence $x\le1$ and $a\le4$.
All lower degrees have $a\le8$, so $\lambda(H)\le64$. In particular
$\lambda(S)\le56$.

| Polynomial | Total degree | Derivative weight | Extra cap at $(15,8)$ | Local vanishing weight |
|---|---:|---:|---:|---:|
| $H$ | $d$ | $w$ | 64 | — |
| $S$ | $E$ | $w-4$ | 56 | 3 |
| $R$ | $E$ | $G_*$ | 57 | 1 |
| $B$ | $d$ | $w+1$ | 65 | 2 |
| $C$ | $E$ | $G_*$ | 57 | 1 |

Let $I_b$ be generated by products of $S,R,B,C$ of local weight at
least $b$. The Taylor recurrence on $S\ne0$ is
$$
 c_{4+j}=N_j/S^j,\qquad N_0=Y_4,\qquad
 (j+5)N_{j+1}=(\mathcal V-jR)N_j .
$$
The [weighted vanishing proof](taylor-base-points.md#weighted-vanishing-of-the-taylor-numerators)
works term by term with increment $(E,G_*)$ and extra increment 57
in the graded cell. Indeed $\mathcal V S=SR$,
$\mathcal V B=S\mathcal L B-BC$, and
$\mathcal V U=S\mathcal L U-BU_{Y_4}$ for $U=R,C$.
Every replacement increases local weight by at least one. On coefficient
polynomials the operator introduces $S$ or $B$. The increases in
$(t,a)$ are bounded by $(E,G_*)$ because $\mathcal L$ adds at most
$(0,1)$ and a surviving last partial saves $(1,4)$.
For the third cap $\mathcal L$ adds at most one and a last partial
saves eight. Thus acting on a coefficient adds at most
$\max(56+1,65-8)=57$. Replacing $R$ or $C$ costs at most
$\max(56+58,65+57-8)=114$, replacing $B$ at most $122$,
and replacing $S$ at most $113$.

Since $N_1=-B/5$, induction gives $N_j\in I_{j+1}$ for $j\ge1$
with presentation caps $(1+jE,4+jG_*)$ and, where used, $8+57j$.
For $j=k-4,\ldots,k-1$ fix these four presentations. They all lie in
$I_{k-3}$ and fit $(kE,kG_*)$ and, where used, $57k$.

## Two deformations

Work now over the algebraic closure of the function field. In the endpoint
formulas only, write $(x,u,v,z,t)=(Y_0,Y_1,Y_2,Y_3,Y_4)$.
Choose monic $p_S,p_H,p_R,p_B$ in $x$ with simple, nonzero, mutually
disjoint roots. Let $\xi$ avoid finitely many values.

For weight eight set $\epsilon=1$ at degree fifteen and zero otherwise.
Use degrees $(d-2,d-4,d-6,d-3)$ each decreased by $\epsilon$. Take
$$
\begin{aligned}
 S_*&=p_S(x)(t-1), & H_*&=p_H(x)(v^4-t^2),\\
 R_*&=p_R(x)(u^5-1), & B_*&=p_B(x)(z^3-t^2),\\
 C_*&=x^{d-1}+u^5+v^2+vz+\xi .
\end{aligned}
$$
All terms satisfy the two ordinary caps. At degree
fifteen the extra degrees of the five polynomials in the order
$S_*,H_*,R_*,B_*,C_*$ are $56,64,57,65,56$.
For weight nine take degrees $(d-2,d-3,d-7,d-5)$ and
$$
\begin{aligned}
 S_*&=p_S(x)(t-1), & H_*&=p_H(x)(z^3-t^2),\\
 R_*&=p_R(x)(u^6-1), & B_*&=p_B(x)(v^5-t^2),\\
 C_*&=x^{d-1}+u^6+v^3+z^2+\xi .
\end{aligned}
$$
For example the weight-ten term $p_B(x)v^5$ has total degree at most $d$,
and $C_*$ has total degree at most $d-1$ and weight at most six.

The following are lower counts of simple common zeros.

| Vanishing multiplier | Weight eight | Weight nine |
|---|---:|---:|
| None | $60(d-1)$ | $90(d-1)$ |
| $p_S$ | $70(d-2-\epsilon)$ | $120(d-2)$ |
| $p_H$ | $30(d-4-\epsilon)$ | $60(d-3)$ |
| $p_R$ | $60(d-6-\epsilon)$ | $90(d-7)$ |
| $p_B$ | $20(d-3-\epsilon)$ | $54(d-5)$ |
| Total $M$ | $240d-740-180\epsilon$ | $414d-1410$ |

With no vanishing multiplier, $t=1$ and the three power equations
give respectively 60 and 90 choices. The last equation fixes $x$.
With one multiplier zero require its other factor nonzero, so $x$
is fixed transversely. For weight eight the
[original simple-point proof](taylor-base-points.md#a-deformation-with-many-base-points)
is unchanged, since the univariate degrees only enter as root counts.
In particular at $p_S=0$ use the two torus branches
$(v,z,t)=(y^3,y^4,\pm y^6)$, with inverse $y=z/v$, then solve
$y^7+y^6+\text{constant}=0$ for each sign and each of five $u$.

At weight nine, for $p_H,p_R,p_B$ zero the free variable is respectively
$z,u,v$. Its degree in $C_*$ is $2,6,3$ and the other power equations
give $30,15,18$ choices. At $p_S=0$ there are six $u$ and the torus
equations $v^5=z^3=t^2$. Their common curve is parametrized by
$(v,z,t)=(y^6,y^{10},y^{15})$ with inverse $y=vz/t$, as follows
by raising the inverse to each of the three powers. This is a smooth
curve and the last polynomial becomes
$y^{20}+y^{18}+\text{constant}$. It has twenty distinct nonzero roots
for generic $\xi$. In all branches a repeated root requires a critical
value of a fixed nonconstant separable polynomial. A forbidden root,
a vanishing complementary factor or another vanishing multiplier also
excludes only finitely many $\xi$. The characteristic exceeds all
these degrees. This gives the stated simple points, including
$M(15,8)=2680$ and $M(9,9)=2316$.

Interpolate the five polynomials linearly to these endpoints, substituting
the moving generators into the fixed presentations of the four numerators
$Q_1,\ldots,Q_4$. Only the caps and local weights are needed after this
substitution. The original targets are simple for $(H,Q_1,\ldots,Q_4)$
because $S\ne0$ and the four differentials on the graph are independent.
Clearing denominators at their zeros preserves independence. Distinct
regular trajectories have distinct initial jets by the Taylor recurrence.
At the other endpoint the base points are simple for $(H,S,R,B,C)$.
As in [the original deformation](taylor-base-points.md#a-deformation-with-many-base-points),
each invertible Jacobian lifts its point over the completed parameter
ring. These lifts lie on the zero-dimensional smooth locus of their
respective generic systems and are algebraic over the parameter field.
Over a common algebraic closure the two sets of lifts remain disjoint
because $S$ vanishes on the base points and is nonzero at the targets.

## Filtered degree and the subtraction

At level $s$ use caps $(sE,sG_*)$ and, in the graded cell, $57s$.
One may add fixed bounded shifts for separators. On the moving
hypersurface subtract multiples of $H$ with multiplier caps reduced
by the displayed caps of $H$. Multiplication is injective in the
ambient polynomial ring. This gives dimension at most
$Vs^4/24+O(s^3)$, with $V=T(d,w)$ for the two-cap cases by
[filtered incidence](coupled-incidence.md#4-filtered-incidence-and-actual-equation-degrees).

For $(15,8)$, at weight $a$ let $p(a)$ and $u(a)$ count partitions
into parts $1,2,3,4$ and their aggregate number of parts.
The [partition estimates](graded-isolation.md#filtered-degree-of-the-graph)
are $p(a)=a^3/144+O(a^2)$ and $u(a)=25a^4/6912+O(a^3)$.
The layer with total cap $T\ge a$ has $(T+1)p(a)-u(a)$ monomials.
Ignoring bounded shifts, set $b=\lfloor(57s-a)/4\rfloor$.
The two caps on common layers are
$\min(14s,b)$ and $\min(14s-15,b-16)$, since $64/4=16$.
The width loss is fifteen below $a=s$ and sixteen above it except
on boundedly many transition layers. The eight extra top layers
have $a=5s+O(1)$ and total cap $13s+O(1)$. Fixed shifts move the
transition and endpoints only by $O(1)$ while retaining these width
differences and eight extra layers. Consequently
$$
 V=\frac{15+16(5^4-1)}{24}
   +\frac{8\cdot5^3}{6}\left(13-\frac{125}{48}\right)
   =\frac{154747}{72}=T(15,8)-\frac{422}{3}.
$$

At level $s=kr$ interpolate simultaneously at both sets of lifted
points. Put $b_0=k-3$. At a base point the four local coordinates
$S,R,B,C$ have weights $3,1,2,1$. Every monomial of weight below
$rb_0$ fits the caps, since each generator costs at most its local
weight times the level-one caps, including the third cap when used.
The weighted quotient length there is $(rb_0)^4/(24\cdot6)+O(r^3)$.
Fixed polynomial separators among base points preserve each leading
monomial at the chosen point and raise weight elsewhere, yielding a
triangular interpolation matrix.

At each target use ordinary monomials $Q^\alpha$ of degree below $r$
times $S^{b_0(r-|\alpha|)}$ and separators among targets. These vanish
to weight at least $rb_0$ at every base point and the extra factor is
a unit at the targets. They fit at level $kr$ up to the bounded shifts,
since $S$ fits at level one. The same triangular interpolation supplies
$\binom{r+3}{4}$ further conditions per target. Comparing leading
coefficients as in [simultaneous interpolation](taylor-base-points.md#simultaneous-interpolation-of-local-jets)
gives the isolated cost
$$
 I(d,w)=Vk^4-\frac{M}{6}(k-3)^4 .
$$
At $(15,8)$ this rounds up to $141446244162132911479903238081801814245$.
Losing 180 points in the graded deformation costs $30(k-3)^4$,
less than the saving $(422/3)k^4$ in the ambient count.

## Coupled incidence charges

Follow [conditional incidence accounting](isolated-half.md#incidence-accounting).
For initial exceptional weight $r$ let $O(r)$ be the single-copy outside
bound at $W'(r)=\max(4\ell,1714-\ell r)$. Here
$\ell^3\le54(\ell-3)^2$ and the pinned comparison passes at every
weight used. Reserve the singular and exceptional charges
$$
 C_0=\Phi_4(92,47;(93,51),(92,47))\sum_{j=0}^3(2\mathcal B)^j+52n^2 .
$$
This covers initial intersections, singular points and the frequency
or second-derivative exceptions. Each deletion uses at least four
weight units and at most one exceptional test, costing at most $n^2$.

Write $J_s(d,w)$ for [the deletion multiplier (27)](coupled-incidence.md#6-couple-deletion-to-the-product-that-remains)
using support $s$. Use subscripts $L,M,Q,G$ for Light, Middle,
Quadratic and Graded linear. All calls enlarge the degree budget to
at least the weight when necessary, so the coefficients in the
deletion bound are nonnegative.

Without a terminal split charge
$$
 O(0)+C_0+\mathcal B^3[J_M(93,51)+J_Q(93,8)+J_G(39,11)] .
$$
Middle dominates Light. Quadratic only occurs at remaining weight
eight and leaves at most weight four after a deletion. A larger
last-linear auxiliary occurs at most once, inside $(39,11)$, and
Graded linear dominates Linear. This gives ceiling
$62036584556521370420983088690988950383$.

For a split at $(d,w)$ all earlier products have weight at least
$w+4$ and last degree at least two. Thus at $w\ge8$ only Light
was used earlier. At smaller weights charge Middle for those earlier
ordinary tests and conservatively include the whole Quadratic charge.
Additivity leaves earlier degree and weight at most $(93-d,r-w)$.
Set $s=L$ for $w\ge8$ and $s=M$ otherwise. The joint bound is
$$
\begin{aligned}
 O(r)+C_0+I(d,w)+\mathcal B^3\big[&
 J_s(\max(93-d,r-w),r-w)+J_L(\max(d,w),w)\\
 &+\mathbf1_{w\le7}J_Q(93,8)\big].
\end{aligned}
$$
Enumerate $\lceil w/4\rceil\le d$ through the terminal caps and
$w\le r\le51$, skipping $0<r-w<4$. Some included cells may be
impossible. The 4,784 cases give the following maxima, rounding
only after summing rational charges.

| Terminal weight | Maximizing $(d,w,r)$ | Complete ceiling |
|---|---|---:|
| 4 | $(1,4,51)$ | 34573146715084566373799421562748753747 |
| 5 | $(25,5,51)$ | 39011327599939109621928769154278744395 |
| 6 | $(22,6,51)$ | 74190139667656073090596672529983627702 |
| 7 | $(19,7,51)$ | 139440533924418595898361436742083586292 |
| 8 | $(15,8,8)$ | 151255994014620944053308125330683671977 |
| 9 | $(9,9,9)$ | 148625426522559479553685529235365183698 |

The maximum is below $\lfloor P_{\rm BLS}/2^{128}\rfloor
=154095187621958656428822154526901524485$ by
$2839193607337712375514029196217852508$.

## Reproduction

Run the [verifier](../../../scripts/probes/fourth_order_lists/graded_bases.py)
with assertions enabled from the repository root.

~~~sh
python3 -B scripts/probes/fourth_order_lists/graded_bases.py
~~~

It compares all six counts, moments and ranks by the band and triangular
formulas. Both use the same rational-cone arithmetic. It also checks
the endpoint caps, the fourth differences on all period residues for
the six filtered counts and the weighted lengths, the quotient margins
and the incidence charges. The differences provide finite controls for
the asymptotic argument. The geometric lifting and interpolation are
written proofs.

At one fewer agreement the $(12,8,2)$ test with $\mu_0=40$ falls
from margin $14473970567620667025937035017546$ to
$-6241095807996635631914559936760$. This limits this certificate.
It gives no failing list at that radius.
