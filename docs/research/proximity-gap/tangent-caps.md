# Forcing multiplicity on a deleted factor

A local interpolation equation agrees with a multiple of the current
product $G$ up to a high power of the site parameter. Restrict it to
$G=0$ and its value vanishes at each listed trajectory. The key
question is how many of its derivatives vanish there as well. Ordinary
partial derivatives can destroy the multiple of $G$. Tangent
derivations preserve it, and their coefficients even contribute some
of the contact of $G$.

Compared with the [original quotient proof](telescoping-quotient.md),
this gives a way to use one equation several times in the incidence
count. A first attempt to force $h$ derivatives spends nearly $h$
times the degree of $G$ at the initial step. That is too costly.
The initial cutoffs can instead be held constant for $h+1$ consecutive
steps. The spaces of multiples are then smaller than the next sources.
Their signed dimension differences refund much of the expense. The
argument below also records a sharp example for the loss of two
orders in the local derivative estimate.

## 1. Setup and ordered tangents

Use the field, scalar packing, primary interpolation and degree
conventions of [coupled incidence](coupled-incidence.md#1-fields-degrees-and-the-primary-input).
Write $D=k-1$, $A$ for required agreements, $B=kn/A$,
$\gamma=A-D+4$ and $\theta=2\gamma-1$. For the current squarefree
product $G$, let $\Delta=\Delta_*(G)$, the degree with $X$ of
weight one and $Y_j$ of weight $D-j$. Let $(d,w,q)$ denote its
total jet degree, derivative weight and degree in $Y_4$.
Then $\Delta\ge Dd-w$.

We charge a trajectory only when it solves exactly one factor still
present, regularly. Trajectories on other remaining factors can be
deferred. Thus $G_{Y_4}$ is nonzero on each trajectory considered.
Write $g_a$ for the order of $\widetilde G$ under
$$
 X=a+T,\qquad Y_0=y_a+TU_0,\qquad
 Y_j=U_{j-1}+TU_j\quad(1\le j\le4).
$$
On any chosen set $E$ of $A$ hits the sum $\sigma=\sum_{a\in E}g_a$
satisfies $0\le\sigma\le\Delta+\gamma$. Indeed differentiation in
$U_4$ costs at most one order on passing to $G_{Y_4}$, and its
specialized degree is at most $\Delta-D+4$.

For $0\le j\le3$ define
$$
 \mathcal T_j=G_{Y_4}\partial_{Y_j}-G_{Y_j}\partial_{Y_4},
 \qquad
 \mathcal B_j=\widetilde G_{U_4}\partial_{U_j}
                    -\widetilde G_{U_j}\partial_{U_4}.
$$
In the second formula the subscripts denote derivatives **after**
substitution. Put $\mathcal T_4=0$. The chain rule gives
$$
 \mathcal B_j\widetilde Q
 =T^2\widetilde{\mathcal T_j Q}+T\widetilde{\mathcal T_{j+1}Q}.
 \tag{1}
$$
Each $\mathcal B_j$ annihilates $\widetilde G$. Its two coefficients
are divisible by $T^{g_a}$, so it sends an error in $(T^b)$ to one
in $(T^{b+g_a})$.

At quotient step $i$ assume that $\widetilde Q$ agrees with a multiple
of $\widetilde G$ modulo $T^{(m-ig_a)_+}$ at every site. Fix an
order $r\le h$ and consider ordered compositions of $r$ of the
$\mathcal T_j$. Apply (1) repeatedly in the given order. The
unshifted term has coefficient $T^{2r}$. Every other nonzero term has
strictly larger sum of indices. Descend on that sum, starting with
all indices three. Once higher sums have vanished identically on
the trajectory, only the unshifted term remains there. At each hit
the substituted jet of the trajectory admits the forward coordinates
over the power series ring by Taylor expansion. The multiple of
$\widetilde G$ vanishes on it. The order of the unshifted composition
on that trajectory is therefore at least
$$
 m+(r-i)g_a-2r.                                           \tag{2}
$$
A negative lower bound is harmless. The argument does not commute
the derivations.

To complete the descent, impose the strict specialization cutoff
$$
 L_i=mA-h(\Delta+\theta)-(i-h)_+(\Delta+\gamma).
 \tag{3}
$$
Each operator increases the degree by at most $\Delta-2D+7$. By
summing (2), it suffices for identically zero specialization that
$$
 L_i\le mA-r(\Delta+\theta)+(r-i)\sigma.
$$
The right side is nonincreasing in $r$ because
$\sigma\le\Delta+\gamma\le\Delta+\theta$. At $r=h$ use $\sigma\ge0$
for $i\le h$ and $\sigma\le\Delta+\gamma$ for $i>h$. This proves
the inequality and completes the descent for every $0\le r\le h$.

At a transcendental Taylor centre the equation $G=0$ is smooth at
the point in question. Locally it equals the one factor solved there.
In the four free coordinates given by the formal implicit function
theorem, the tangent operators restrict to the four ordinary partial
derivatives times the common unit $G_{Y_4}$. In a composition of length
$r$ the highest derivative has coefficient $G_{Y_4}^r$, while all
other terms involve fewer derivatives. Induction from $r=0$ proves
that all partials of the restriction through order $h$ vanish.
Since $p>h$, the order of $Q|_{G=0}$ at that point is at least $h+1$.

### A failed stronger local estimate

One cannot replace $2r$ by $r$ in (2) under only the local hypotheses.
At $a=y_a=0$ write $H_i=\sum_{j=0}^i(-X)^jY_j$ and take
$G=H_4$, $Q=H_3^r$. Then $\widetilde G=T^5U_4$ and
$\widetilde Q=(-T^4U_3)^r$. The zero trajectory solves $G$ regularly
over the rational function field. But $\mathcal T_3H_3=-X^7$ and
$\mathcal T_3^r Q=(-1)^r r!X^{7r}$. For $p>r$ its order at zero is
$7r=4r+5r-2r$. This tests the local estimate at $i=0,m=4r$ without
assuming the global cutoff.

## 2. The cost of forcing the derivatives

Take the [clipped support](clipped-rank.md) with bounds
$(v,W,c,C)$ on total degree, derivative weight, last degree and
number of positive-order factors. Write $x_G$ for the fourth of
these degrees of $G$. At step $i$ subtract $i(d,w,q,x_G)$ from
the four bounds. Use cutoff (3) and thresholds $(m-ig_a)_+$.

Let $S_i$ be the global dimension and $R_i$ the sum of the **exact**
local image dimensions allowing all coefficient powers in the reduced
support. Write $B_{i+1}$ for the dimension of global multiples of
$G$ at step $i$. Gauss's lemma and additivity give it the next
support and cutoff $L_i-\Delta$. Locally, multiplication by $G$
injects the next image into the present one because the orders add
and all four bounds use the actual degrees. Thus the local congruences
cost at most $R_i-R_{i+1}$ as in the
[quotient proof](telescoping-quotient.md). If no step produces an
equation outside the multiples, then
$$
 S_i+R_{i+1}\le R_i+B_{i+1}.                              \tag{4}
$$
This comparison works even when the multiplier cutoff is lower than
the next source cutoff. An argument requiring that the multiplier
source contain the next source would fail at those steps.

Let $Z,P,U,R$ denote the initial jet count, total-degree moment,
weight moment and enlarged rank at one site. Put
$\Sigma=mAZ-DP+U-nR$. The initial cutoff costs at most
$h(\Delta+\theta)Z$ compared to the unshifted source. Indeed
each coefficient width is the positive part of the cutoff minus
the specialization degree of the monomial. We have
$$
 S_0-R_0\ge\Sigma-h(\Delta+\theta)Z.
$$
For $1\le j\le h$, both source cutoffs equal $L_0$. At each monomial
of the reduced support the difference between the source and
multiplier widths is exactly the minimum of $\Delta$ and the source
width. Thus $B_j-S_j\le-\Delta Z_j^-$ if at least $Z_j^-$ monomials
there have width at least $\Delta$.

### Computing the guaranteed refund

Let $L_4$ be the strict primary cutoff, $\ell$ the minimum common
factor multiplicity, and $d_0,w_0,q_0$ the floors of the three primary
degree caps divided by $\ell$. Put $M=\lfloor(L_4-1)/\ell\rfloor$.
The $\ell$th power of $G$ divides a nonzero primary polynomial, so
$\Delta\le M$. This holds for the primitive representatives over the
coefficient polynomial ring by Gauss's lemma. Denote the ordinary
unclipped jet count by $C_0(v,W,c)$ and set
$$
 \begin{aligned}
 b&=\lfloor(mA-h(M+\theta)-M)/D\rfloor,\\
 Z_j^-&=C_0(\min(v-jd_0,b),W-jw_0,c-jq_0)
               -\big(C_0(v,W,c)-Z\big).
 \end{aligned}
$$
The first term obeys all three reduced degree caps and the width
requirement. Every monomial in it failing the reduced positive-order
cut injects into the discarded part of the initial support. Multiply
by the $j$th power of one fixed jet monomial of $G$ attaining $x_G$.
The product meets all three initial degree bounds and violates the
initial positive-order cut. Multiplication by a single monomial is
injective. This proves the subtraction is safe. The verifier also
checks $0\le Z_j^-\le Z$.

For $j>h$ the new cutoff is
$mA-j(\Delta+\gamma)-h(\theta-\gamma)$. The multiplier cutoff is
larger by $\gamma$. Increasing both cutoffs by $h(\theta-\gamma)$
only increases their width difference. Thus the ordinary
[clipped quotient loss](clipped-rank.md#quotients)
$\mathcal L(d,w,q;\gamma)$ over all steps bounds the sum over
$j>h$, since the extra summands are nonnegative. In this upper
bound one may relax the reduced positive-order cut to the initial
one. Summing (4) through the first empty support and using
$\Delta\le M$ **after** collecting the refunds gives the sufficient
test
$$
 \boxed{\displaystyle
 \Sigma>\mathcal L(d,w,q;\gamma)+h\theta Z+
                M\sum_{j=1}^h(Z-Z_j^-).}                       \tag{5}
$$
If necessary extend empty supports by zero through step $h$. The
strict inequality gives a $Q$ omitting some irreducible factor $H$
of the squarefree product $G$. Charge trajectories solving just
$H$ among the remaining factors, and remove $H$.

## 3. Keeping the multiplicity during incidence

Use the filtration by total degree and derivative weight in the
[filtered intersection estimate](coupled-incidence.md#4-filtered-incidence-and-actual-equation-degrees).
We need its version with multiplicities. Work over the algebraic
closure after fixing a transcendental Taylor centre. For an effective
cycle $Z$ in the Taylor chart write $e_F(Z)$ for the filtered degree
summed with cycle coefficients. At $P$ sum local Hilbert–Samuel
multiplicities with those same coefficients to obtain
$\operatorname{mult}_P Z$. We claim that for a pure $s$-dimensional
cycle on the relevant open set,
$$
 \sum_{P\ {\rm listed}}\operatorname{mult}_P Z
                    \le e_F(Z) B^s.                            \tag{6}
$$
Degrees on the right use the closures. One may drop components outside
the open set.

First check the cost of a proper cut. Let $R$ be the coordinate ring
of an irreducible component of dimension $s>0$ and let $f$ be a
nonzero function at filtration level $b$. Multiplication by $f$ is
injective, giving
$$
 H_{R/(f)}(j)\le H_R(j)-H_R(j-b).
$$
Summing through level $J$ gives an upper bound with leading term
$b e_F(R)J^s/s!$. For a lower bound take a finite prime filtration of
the quotient with its induced filtrations. In a cyclic subquotient
$R/\mathfrak p$ choose its generating element at some fixed level $a$.
At level $j$ the induced filtration contains the image of level
$j-a$ times this generator. Thus each top-dimensional subquotient
contributes at least its filtered degree times $J^s/s!$ to leading
order in the sum. Localization at a top-dimensional minimal prime
identifies its repetition count with the generic length of the cut
there. This proves the degree inequality for the effective section
cycle. The same lower bound works with the two-equation filtered
upper bound used for $(H,Q)$, retaining the generic lengths in that
cycle as well. Coprimality gives injectivity modulo $H$ before field
extension, and flatness preserves it.

At a closed point on the section let $(R_P,\mathfrak m)$ be the
local ring of the component. Because $f\in\mathfrak m$,
$$
 \operatorname{length} R_P/(\mathfrak m^j,f)\ \ge\
 \operatorname{length} R_P/\mathfrak m^j-
 \operatorname{length} R_P/\mathfrak m^{j-1}.
$$
Comparison of the leading coefficients gives $e(R_P/(f))\ge e(R_P)$.
The [associativity formula for multiplicities](https://stacks.math.columbia.edu/tag/0AZU)
expresses the left side as the sum of local multiplicities on the
effective section cycle. Hence each proper cut passing through the
point retains at least its former multiplicity, even at singular
points.

Now use induction on $s$ in (6). In dimension zero the right side
counts lengths. On a positive-dimensional component let $a$ be the
number of evaluations identically equal to the received value. The
chart has finite fibres over its polynomial image, so $a<k$. As in
[pinned incidence](pinned-incidence.md), the first $k-a$ Taylor
coefficients together with those $a$ evaluations determine a
polynomial of degree below $k$. In particular each remaining
agreement gives a proper cut of level at most $k-a$ after clearing
the chart denominator. Every listed point lies on at least $A-a$
such cuts. Apply induction to the effective sections and use
$$
 (k-a)(n-a)/(A-a)\le kn/A=B
$$
to prove (6).

At our point the local ring of $H$ is regular. Its associated graded
ring is a polynomial ring. If $Q|_H$ has order $u$, the initial ideal
of the principal ideal it generates is generated by its order-$u$
form, since initial forms multiply in this domain. The graded
hypersurface has multiplicity $u$, by subtracting the dimension of
the degree-$u$ shift in its Hilbert function. Thus every charged point
has multiplicity at least $h+1$ on the effective intersection.
The bound (6) divides the ordinary deletion charge by $h+1$.

## 4. A later phase and the second derivative

Use (5) until the remaining product has $d\le s$ and $w\le t$,
for fixed caps $s,t$. It suffices to check
$(s+1,4,1)$ and $(\lceil(t+1)/4\rceil,t+1,1)$ since $w\le4d$
and ordinary loss is nonincreasing in the three degrees. Thereafter
use a larger auxiliary support with $h=0$. The product degrees can
only decrease.

For certain late products we use two branches in the quotient test.
Let $0<u<\gamma$. When $q=2$ set $C_2=G_{Y_4Y_4}$. It is nonzero,
omits $Y_4$ and is coprime to every factor of $G$. Temporarily
consider only trajectories where $C_2$ is nonzero. The first and
second derivative bounds (3) of
[shared contact](shared-contact.md#2-a-second-derivative-forces-a-larger-actual-degree)
hold at **all** weights. Their proofs only use that $U_4$ can first
occur in a leading term at order five, and $U_4^2$ at order ten.
If $\sigma>\Delta+\gamma-u$, summing the two inequalities and using
the derivative degree bounds gives
$$
 |\{a\in E:g_a\ge5\}|>A-u,\qquad
 |\{a\in E:g_a\ge10\}|>D-4-u.
$$
The first derivative spends at least four zeros per hit of the first
type and five further zeros per hit of the second type. One such
witness therefore gives a lower bound on the degree of the common
product. Use either
$$
 \begin{array}{c|c}
 \text{contact allowance}&\text{degree lower bound}\\ \hline
 \gamma-u&Dd-w\\
 \gamma&\max(Dd-w,\ D-4+4(A-u)+5(D-4-u)_+).
 \end{array}
$$
In the absence of a witness the first line applies to every trajectory
under consideration. In its presence the second line applies. In
either case multiply the resulting $Q$ by $C_2$ before charging the
omitted factor $H$. The new equation is still coprime to $H$, and
also vanishes on every trajectory set aside earlier. Its additional
degrees are at most $(s,t)$, which we reserve in the late charge.
This avoids a separate bound on the number of zeros of $C_2$.
For $q\ge3$ the first derivative alone gives the same alternatives
without the term $5(D-4-u)_+$ and without multiplying $Q$ by anything.

## 5. Two production profiles

Take $n=2^{30}$, an arbitrary injective grid over a prime field with
$p\ge P_{\rm BLS}$, and any positive interleaving width. Use the
following parameters. Primary supports list $(m_4,W_4,v_4,c_4,\ell,b)$
where $b$ here denotes the primary power-map parameter. Auxiliary
supports list $(m,W,v,c,C)$.

| Input | Rate $1/8$ | Rate $1/16$ |
|---|---:|---:|
| $A$ | 312,505,147 | 206,116,160 |
| Primary | $(2352,2799,5399,442,47,51)$ | $(1962,2813,5921,414,40,58)$ |
| $L_4$ | 726476290689 | 398865369798 |
| $(d_0,w_0,q_0)$ | $(114,59,9)$ | $(148,70,10)$ |
| $M$ | 15456942355 | 9971634244 |
| Early | $(11035,13030,25693,1827,11596)$ | $(10805,15441,33185,2135,13742)$ |
| $(h,s,t)$ | $(6,65,18)$ | $(8,90,24)$ |
| Late | $(66000,78200,153670,10700,69598)$ | $(64800,92700,199022,12900,82503)$ |

The primary checks are (3) of coupled incidence using the restricted
last degrees. Here $\ell^3\le54(\ell-3)^2$, so we use the
[single-copy primary cost](terminal-caps.md) and check the pinned
primary estimate against it. The extra cost in (5) is
$10772977170448128510328978844$ and $30168949733960745623398479348$
respectively. Both early tests have positive margin at each rate.

At the late phase use the following maximum surviving degrees by
weight, starting at weight $4q$. The empty product is also allowed.

| Rate | $q$ | Successive degree caps |
|---|---:|---|
| $1/8$ | 1 | 42, 40, 38, 34, 30, 25, 17, 12, 9, 6 |
| $1/8$ | 2 | 30, 16, 10, 7, 5 |
| $1/16$ | 1 | 55, 52, 50, 46, 42, 39, 34, 30, 23, 17, 12, 6 |
| $1/16$ | 2 | 42, 36, 30, 21, 14, 10, 7 |

Test the degree one above each cap, the first uncovered weight
at its smallest possible degree $\lceil w/4\rceil$, and $(3,12,3)$.
The last test covers every $q\ge3$. Apply Section 4 at $q=2$ with
$u=2500000$ at weights ten and twelve respectively. At sixteenth
rate also use the first derivative at $(3,12,3)$ with $u=5000000$.
All other tests use ordinary contact. For each refined branch the
loss bound is monotone above its tested degrees. Indeed the effective
degree in the width formula is the maximum of $Dd$ and the constant
branch lower bound plus $w$. The support also shrinks. This covers
every product outside the table.

For a terminal triple $(d,w,q)$ write $J(a,b;v,W)$ for the deletion
multiplier (27) of [coupled incidence](coupled-incidence.md#6-couple-deletion-to-the-product-that-remains).
The early deletions have degree sums at most $d_0-d,w_0-w$, and
the late ones at most $s-d,t-w$. The latter total-degree cap may be
enlarged to $\max(s-d,t-w)$ to stay in the chamber of nonnegative
coefficients. With subscripts $e,l$ for early and late supports, the
charge is at most
$$
 \frac{C_{\rm off}}2+
 \frac{J(d_0-d,w_0-w;v_e,W_e)}{h+1}B^3+
 J(\max(s-d,t-w),t-w;v_l+s,W_l+t)B^3+
 M_A(d,w,q)B^4.                                           \tag{7}
$$
Here $C_{\rm off}$ is the doubled expression (2) of coupled incidence.
Use the [discriminant bound](discriminant-caps.md) in $M_A$ for the
irreducible quadratic case, maximizing also over each allowable split
into two linear factors. For $q=1$ use the ordinary linear bound and
for the empty product use zero.

| Result | Rate $1/8$ | Rate $1/16$ |
|---|---:|---:|
| Late tests | 19 | 24 |
| Least margin at | $(17,9,2)$ | $(22,11,2)$ |
| Least margin | 231416492521439017821960194 | 405593271796866840811947129 |
| Terminal cases | 298 | 531 |
| Maximum at | $(16,9,2)$ | $(21,11,2)$ |
| Ceiling of (7) | 151695931890711028436763258897218885325 | 153705165569418744118753781516858837283 |
| Same cell without the division by $h+1$ | 166575826677137569170444576320194659013 | 171507768040817853094581856202958499496 |

The budget is at least $154095187621958656428822154526901524485$.
Thus the list at $A$ agreements has at most $\lfloor p/2^{128}\rfloor$
members. The **first failing error counts are at least 761,236,678
and 867,625,665**. These are computer-assisted written lower bounds.
At $A-1$ with the same supports the respective critical margins are
$-245345670013944864793549615$ and $-818675807777782817183719751$.
This refutes an extension by unchanged parameters. Whether there is
an over-budget list at that next radius is open.

## Reproduction

Run the [verifier](../../../scripts/probes/fourth_order_lists/tangent_caps.py)
from the repository root. Both invocations recompute the local ranks.

```sh
python3 -B scripts/probes/fourth_order_lists/tangent_caps.py
python3 -B scripts/probes/fourth_order_lists/tangent_caps.py --baseline
```

The second invocation omits the positive-order clipping, uses
$v=\lfloor mA/D\rfloor$ in both auxiliary phases and takes
$A=312506879,206117048$ respectively. It gives first-failure lower
bounds 1,732 and 888 errors smaller.

## What Lean checks

* [TangentContact](../../../ArkLib/Research/ProximityGap/Frontier/TangentContact.lean)
  proves the ordered descent from one-step chart identities and
  root-count hypotheses, the cutoff and the reduced sharpness example.
* [TangentPenalty](../../../ArkLib/Research/ProximityGap/Frontier/TangentPenalty.lean)
  proves the width refund and existence of a successful step from
  bounds on the source, ranks and multiplier spaces.
* [TangentInterpolation](../../../ArkLib/Research/ProximityGap/Frontier/TangentInterpolation.lean)
  checks both primary profiles, four early tests and all 43 late
  inequalities, including the two adjacent-radius controls separately.
* [TangentIncidence](../../../ArkLib/Research/ProximityGap/Frontier/TangentIncidence.lean)
  checks the 829 terminal cases and both ceilings. It checks a bound
  of 1,000 for each linear summand in any quadratic split. Bounding
  both summands by 2,000 in total suffices for the same maxima.

The chart identities for the actual polynomials, the support counts,
rank and loss inputs, and the passage from geometric multiplicity to
a bound on the number of messages still require written arguments.
