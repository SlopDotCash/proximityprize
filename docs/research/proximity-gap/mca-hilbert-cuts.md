# Counting an auxiliary intersection by two Hilbert differences

Let $n=2^{30}$, let $p$ be a prime at least the BLS12-381 scalar prime
and let the grid be injective in $\mathbb F_p$. At tolerance $2^{-128}$
the following agreement counts suffice for MCA safety at every positive
width. The last column compares written lower bounds on first failure.

| Rate | Agreements $A$ | First failure at least | Gain over [adaptive contact](mca-adaptive-contact.md) |
|---|---:|---:|---:|
| $1/4$ | 486,431,063 | **587,310,762** | 205 |
| $1/8$ | 322,930,100 | **750,811,725** | 233,679 |
| $1/16$ | 214,809,511 | **858,932,314** | 1,704 |

These are computer-assisted written bounds. The smaller designated
primes lie outside their hypotheses.

## 1. Which degrees should we pay for?

A single dilation of a monomial embedding charges an auxiliary equation
at its most expensive coordinate. For instance, the auxiliary at
sixteenth rate has scalar cap $10^{11}$, while the surviving factor
has scalar cap at most $1300$. The total label budget is only about
$1.54\cdot10^{38}$. Paying the largest dilation everywhere can spend
the budget even if the other degrees are small.

Instead, count which functions survive restriction to the common zero
set. Multiples of either equation disappear. The overlap of these two
spaces can be estimated using the actual degrees of just one factor.
This matters because interpolation gives only upper bounds on the
degrees of the auxiliary. At quarter rate different discarded factors
may have different auxiliaries. The resulting bound is linear in the
factor degrees and can be summed over all discards in one round.
At eighth rate a related simplification avoids the last auxiliary
altogether. Keeping the third jet makes differentiation cheaper when
the equation is linear in that jet.

Use the [scalar reduction and strict assignment](mca-third-quotient.md)
with one polynomial witness per bad label, its full support for
badness and $A$ selected agreements for contact. Write $K=\mathbb F_p(X)$,
$D=k-1$ and $\gamma=A-D$. Keep the
[exceptional charge](mca-higher-variation.md#2-one-degree-bound-on-the-singular-and-order-two-pieces)
for singular witnesses and lower orders. The remaining factors $f$
are irreducible over $K$ and $S=f_{U_3}$ is nonzero at each assigned
witness. In particular every remaining factor uses at least three
units of derivative index.

## 2. Hilbert differences

Use $s=4,5,6$ coordinates $Z,U_0,\ldots,U_{s-2}$ over $K$.
For $L=(a,b,c)$ let $C_s(L)$ count monomials of total degree at most
$a$, jet degree at most $b$ and index at most $c$. The jet $U_j$ has
index $j$ and $Z$ has index zero. Embed by all these monomials, with
$a>b>c\ge s-2$ so that the constant and all coordinates occur.
Write $P_s$ for normalized volume, indexed here by ambient dimension.
Then
$$
\begin{aligned}
 P_4 &= 3c^2(a(2b-c)-b^2)+7c^4/8,\\
 216P_5 &= 360(2ab-b^2)c^3-330ac^4+85c^5,\\
 576\cdot864 P_6 &= 6!c^4(864ab-432b^2-360ac+83c^2).
\end{aligned}
$$

For a nonzero equation with upper caps $u$ the degree of its reduced
affine zero set after closure is at most $D_uP_s(L)/s$, with $D_u$
denoting directional differentiation. For $s=5,6$ let $f$ have **actual**
caps $g=(h,d,w)$ and let $Q$ have upper caps $u=(H,V,W)$ with
$f\nmid Q$. The sum of the degrees of the closures of the reduced
components of their affine intersection is at most
$$
 J_s(L;g,u)=\frac{D_g D_u P_s(L)}{s(s-1)}.                 \tag{1}
$$

Indeed, degree-$m$ sections restrict to a subspace of the restrictions
of the full cap space $mL$. In its kernel are the multiples of $f$
and $Q$ from cap spaces $mL-g$ and $mL-u$. Multiplication is injective.
In their overlap write $fB=QC$. Coprimality gives $C=fT$ and additivity
of each weighted degree gives $T$ caps at most $mL-u-g$. This bounds
the Hilbert function by
$$
 C_s(mL)-C_s(mL-g)-C_s(mL-u)+C_s(mL-g-u).
$$
For one cut use only the first difference with shift $u$. Reduction can
only decrease the restriction rank. For two cuts each nonempty affine
component has dimension $s-2$ by the principal ideal theorem on the
irreducible hypersurface. We take closures of the affine components.

To see which terms survive, put $r=s-2$. Sum over positive-index
exponents $e_1,\ldots,e_r$ with $\sum i e_i\le c$. At $v=\sum e_i$
the remaining count is $(b-v+1)(2a+2-b-v)/2$. Its leading part
$ab-b^2/2-av+v^2/2$ integrates over a simplex of volume $c^r/(r!)^2$.
There the means of $v,v^2$ are $c\mu/(r+1)$ and
$c^2(\mu^2+\nu)/((r+1)(r+2))$, where $\mu=\sum_{i=1}^r1/i$ and
$\nu=\sum_{i=1}^r1/i^2$. Multiplication by $s!$ gives the displayed
volumes.

For a moment $\prod e_i^{b_i}$ of order $j=\sum b_i\le2$ the generating
function in the index cap is
$$
 (1-z)^{-1}\prod_{i=1}^r\sum_{\ell\ge0}\ell^{b_i}z^{i\ell},
 \qquad 0^0=1.
$$
Away from one at most $\lfloor r/2\rfloor$ weights contribute poles at
the same root of unity. Their total pole order is at most
$\lfloor r/2\rfloor+j$. Including the prefactor of degree at most
$2-j$ gives $O(m^{1+\lfloor r/2\rfloor})$ on each fixed shift, below
the required leading degree in every application. At one the common
polynomial has leading part $P_s/s!$, since all shifts eventually
lie in the strict chamber. Each difference lowers degree by one.
Taking the Hilbert leading coefficient times the factorial of the
remaining dimension proves both estimates.

In (1) take the difference with actual $g$ first. The verifier checks
positivity at all three unit directions before enlarging $g$ or a sum
of such vectors. This permits a separate proper $Q$ of the same upper
caps on each discarded irreducible factor.

## 3. The final cuts

Use the [fixed-scalar rank and persistence argument](mca-third-quotient.md#rank-three-and-the-last-curve)
on the regular graph of $f$. The terminal equations are the successive
derivatives $Y_k,\ldots,Y_{k+3}$ of $U_0$ along this graph. Clear
denominators by units on the selected open. At a selected point the
first three equations have rank three in the ambient graph with scalar
fixed. Their joint zero set there is a smooth curve. Thus through a
selected point no component of dimension at least two can lie in all
four equations, including after restriction to a singular auxiliary
section. Take proper cuts by generic linear combinations over the
infinite field $K$, discarding components away from the selected points.
On curves take one more proper cut if possible. A curve on which all
four vanish agrees locally with the smooth curve, so persistence gives
an affine family with at most $n-A+1$ bad labels. A varying scalar
forces degree at least $a$ by the powers through $Z^a$ in the embedding.
A constant scalar costs one label. Thus a terminal section degree $t$
with $ta\ge n-A+1$ pays for the last step in either case.

### Eighth rate at index five

If $w=5$, write $f=S U_3+F$. The term $U_3^2$ would cost six units.
Keep the hypersurface in five coordinates and eliminate $U_4$.
On $S\ne0$ this projection is an isomorphism with inverse given by
$U_4=-J/S$, where
$$
 D_0=\partial_X+\sum_{j=0}^2U_{j+1}\partial_{U_j},\qquad J=D_0 f.
$$
The derivative on this chart is $D_0-(J/S)\partial_{U_3}$.
Since $S$ is independent of $U_3$, the numerators of
$Y_{3+i}=N_i/S^i$ satisfy
$$
 N_0=U_3,\qquad N_{i+1}=S D_0N_i-J\partial_{U_3}N_i-i(D_0 S)N_i .
$$
For an upper box $(h_*,d_*,5)$ each step adds at most
$\ell=(h_*-1,d_*-1,3)$. Indeed $S$ has index at most two, $D_0$
raises index by at most one, and $\partial_{U_3}$ saves $(1,1,3)$.
Through $i=k$ the numerators fit $(k+2)\ell$. For a quadratic in
$U_3$ there would be an extra denominator in the derivative of $S$.
We do not apply this calculation at index six.

Embed by $2\ell$. To pack monomials into slots of index six, place
pairs of threes first, leaving at most one odd residual capacity.
All twos then fit by the total index bound. Fill ones, then zeroth jets
and scalar powers, using the two larger caps in succession. Thus the
terminal degree is $(k+2)/2$ and the persistence condition holds.
The one-cut bound with $u=(h_*,d_*,5)$ and homogeneity give
$$
 \left\lceil (k+2)^4 D_u P_5(\ell)/5\right\rceil .
$$
For $(h_*,d_*)=(289,14),(535,5)$ the charges are respectively
$133626242073109829252240302787656976250$ and
$57293145591044592866069005562525981250$.

### Sixteenth rate at index seven

In six coordinates with $R=U_4$, impose $f,Q$ first, both independent
of $R$. Put $\mathcal D=D_0+R\partial_{U_3}$. Each retained component
is the closure of a cylinder with free $R$ on the selected open.
The equation $E=\mathcal D f$ is linear in $R$ with invertible
leading coefficient there. Its caps are at most $(h,d,w+1)$.
Use
$$
 g_*=(1300,18,7),\quad u=(100000000000,5058379,1831680),\quad
 L=(6236,82,24),\quad t=13981014.
$$
Since $3(h,d,w+1)\le L$, the single hyperplane $E^3$ cuts properly
with multiplicity three on the graph, by translating $R$ over the base
function field. Contributions away from the selected open are
nonnegative. Hence the retained graph has degree at most
$\lfloor J_6(L;g_*,u)/3\rfloor$.

By the [graph recurrence](mca-higher-variation.md) the four terminal
numerators fit $(1+k(h-1),1+k(d-1),4+k(w-2))\le tL$. To decompose
monomials into $t$ slots, pack fours greedily, leaving at most one
partial slot. Fill threes into empty slots first and only then into
the partial slot if needed. Since the slot size is 24, at most one
remaining capacity is odd. Place twos, ones, zeroth jets and scalar
powers as above. Thus the total charge is
$t^3\lfloor J_6/3\rfloor=127447279412000455096031255264140308480$.

### Quarter rate with a surviving factor

Split after Early and Middle. At most one factor remains. For the case
$$
                       w=4,\quad d\ge10,\quad h\ge146                 \tag{2}
$$
the sum of the actual caps of all distinct factors removed at Early
is at most $(1936,108,46)-(146,10,4)$. This uses additivity and the
fact that the survivor was present throughout. At Middle the entry
product already fits $(640,34,10)$. Use (1) on each discarded $f$
and its own proper auxiliary, then sum before rounding.

| Round | Sum bound on $g$ | Auxiliary $u$ | $L$ | $\lceil4k^3J_5\rceil$ |
|---|---|---|---|---:|
| Early | $(1790,98,42)$ | $(3500,215,92)$ | $(1790,98,44)$ | 6027880929704078168574605854695052630 |
| Middle | $(640,34,10)$ | $(54000,1630,702)$ | $(640,34,12)$ | 438027449683212229316419443536953344 |

For the factor $4k^3$, take the product of the three-dimensional
base intersection with the projective line for $R$. The Segre degree
increases by a factor four. The graph equation $E$ is a proper Segre
hyperplane on the separant open. For clarity, the numerators for
$Y_{4+i}$ on this graph satisfy
$$
 M_0=R,\qquad M_{i+1}=S\mathcal D M_i-(\mathcal D^2f)\partial_R M_i
                            -i M_i\mathcal D S.
$$
They have bidegrees at most $(i,i+1)$. Indeed $\mathcal D^2 f$
fits $(1,2)$ because $c\ge w+2$, while the coefficients
$S,SU_1,SU_2,SU_3,SR,\mathcal D S$ fit $(1,1)$. Differentiation
in a base variable preserves section degree by downward closure
on each monomial factor. Differentiating in $R$ saves one on the
line. This induction works with actual products of sections, including
at index cap 44. Each terminal section thus has degree at most $k$
and $ka\ge n-A+1$. The three remaining cuts give the asserted charge.

For the final degree-ten auxiliaries, use the
[eliminated chart](mca-adaptive-contact.md#4-clearing-the-highest-jet-in-the-last-quarter-rate-auxiliary)
with $\ell=(174,9,2)$. Substitution of $U_3=-F/S$ followed by
multiplication by $S^j$, $j=\lfloor W/3\rfloor$, gives a nonzero
equation with upper caps $u'=(H+174j,V+9j,W+j)$. Here $S$ is
independent of $U_2$, so the cited low-index recurrence applies.
The one-cut estimate in four coordinates gives the charge
$(k+4)^3\lceil D_{u'}P_4(\ell)/4\rceil$.

Outside (2), including an empty remainder, keep the ordinary Early and
Middle charges and omit the two degree-ten auxiliaries. The two cases
use the same interpolation and deletion rules up to this split. The
first pass through the verifier checks a superset of (2) for its final
charge. Only the complementary pass skips (2), and only the first pass
gets the reduced Early charge.

## 4. Interpolation and case coverage

Retain the definitions, exceptions, transitions, prices and tests of
[adaptive contact](mca-adaptive-contact.md) except for the changes
specified here. The uniform parameters are $(m,W,H)$ and
$V=\lfloor(mA-1)/D\rfloor$. Change just these entries.

| Rate | Round | Parameters |
|---|---|---|
| $1/4$ | Middle | $(900,702,54000)$ |
| $1/8$ | Primary | $(61,58,3100)$ |
| $1/16$ | Primary | $(71,82,4545)$ |
| $1/16$ | Index reduction | $(9000,10260,4600000)$ |

At quarter and sixteenth rate replace the two degree-ten rows and
the index-seven row beginning at $18D$ as follows. The columns give
bounds on the actual height, jet degree, index and weighted degree
$\delta$ of the factor and then the adaptive parameters. Put
$q=5A+D=2700590770$ at quarter rate.

| $h$ | $d_0$ | $w$ | $\delta$ | $m$ | $W$ | $H$ | $i$ | $b$ | $V$ |
|---|---:|---:|---|---:|---:|---:|---:|---:|---:|
| 150–175 | 10 | 4 | $[10D,q]$ | 3500000 | 2914450 | 152500000000 | 174100 | 6 | 7459060 |
| 150–175 | 10 | 4 | $[q,11D]$ | 3500000 | 2914450 | 152500000000 | 165000 | 6 | 7404460 |
| 366–1300 | 18 | 7 | $[18D,19D-1]$ | 1600000 | 1831680 | 100000000000 | 63367 | 6 | 5058379 |

At $11D$ a larger quarter degree is already covered by Tall. Below
$19D$ the bound $dD\le\delta$ gives the sixteenth cap. For each
adaptive row the verifier uses every positive local truncation
$m+i(b-g)$, both extreme heights by affinity at fixed $g$, and both
ends of every integer interval on which the two source degree floors
are constant. In particular the auxiliary is proper on the selected
factor. The degree computation alone would not give this property.

### Eighth rate without adaptive auxiliaries

Use the primary embedding $(3100,146,60)$. Early and Middle transition
to $(1150,48,18)$ and $(535,28,12)$ using the three usual corners
at each transition. For the following corners $(x,y,z,L)$ test
$h\ge x,d\ge y,w\ge z,\delta\ge L$. The ordinary strip inequality
uses $L$ in place of $rD$, since the same lower bound applies at each
stage of the telescope. Use allowance $\eta=\gamma$ unless specified.

* Index reduction uses $(3,3,8,4D)$ until $w\le7$. Two surviving
  factors have indices $(3,3)$ or $(3,4)$. Count them separately by
  the low-index direct estimate before doing anything further.
* For one factor, indices three and four use the same direct estimate.
  At seven use Tall with $(3,3,7,4D)$.
* At five use Tall with $(2,2,5,15D)$ or Short with $(290,6,5,6D)$
  when applicable. Otherwise $d\le14$ and either $h\le289$ or $d\le5$.
  These are precisely the two boxes in §3.
* At six use Tall with $(2,2,6,9D)$ when possible. Below $9D$ the
  degree satisfies $d\le8$. For $h\le138$ use the
  [direct graph bound](mca-higher-variation.md). For $h\ge139$
  partition the remaining interval as below.

With $Q=4D+3\gamma$ use consecutive half-open intervals $[L,U)$
with endpoints
$$
 4D,\ 7D,\ 8D,\ Q-3000000,\ Q-1000000,\ Q-100000,\ Q-10000,\ Q,\ 9D .
$$
On each test Tall with $(139,2,6,L)$ and allowance
$\min(\gamma,\lfloor(U-1-4D)/3\rfloor)$. This refinement applies to
a single factor only. The triple commutator gives
$3\sum_I\nu_x(f)\le4(\delta-D)$, so the excess over $\delta$ is at
most $(\delta-4D)/3$. All 19 strip margins are positive.

## 5. Integer verification and scope

The fixed sum covers exceptions, Early, Middle and any index reduction.
Add the largest remaining alternative. In order the maxima come from
the lower degree-ten auxiliary, direct $(145,10,4)$, direct $(138,8,6)$
and direct $(365,18,7)$. The two quarter rows must be kept separate.

| Case | Fixed sum | Largest final charge | Spare at the BLS prime |
|---|---:|---:|---:|
| Quarter (2) | 11224208388168045194640835624594117668 | 142627410785525813132452591742653728000 | 243568448264798101728727159653678817 |
| Quarter outside (2) | 14608475357514122389043328029056286414 | 138582411414449646166030413154606400000 | 904300849994887873748413343238838071 |
| Eighth | 8354351821120010572248827850112709798 | 145573977716760412210609954374848234316 | 166858084078233645963372301940580371 |
| Sixteenth | 8107337529934609703812555523426420300 | 145621237589669329224990477616443688233 | 366612502354717500019121387031415952 |

Each total is at most $\lfloor p/2^{128}\rfloor$, giving safety through
$n-A$ errors. To reproduce the calculation run the
[verifier](../../../scripts/probes/probe_mca_hilbert_cuts.py) with assertions.

```sh
python3 -B scripts/probes/probe_mca_hilbert_cuts.py
```

[McaHilbertCuts](../../../ArkLib/Research/ProximityGap/Frontier/McaHilbertCuts.lean)
formalizes the finite-dimensional one- and two-image inequalities,
the multiplicity arithmetic and the final budget comparisons with
supplied charges. The interpolation, Hilbert asymptotics, geometric
cuts and application to MCA remain written. The exact first failures
are still open.
