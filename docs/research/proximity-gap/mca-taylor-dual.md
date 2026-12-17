# Taylor base conditions with mixed fourth and fifth powers at rate one eighth

At tolerance $2^{-128}$, length $n=2^{30}$ and degree below $k=2^{27}$,
**751,864,643 errors are MCA safe** on every injective grid in any prime
field of size at least the BLS12-381 scalar prime, at every positive
finite interleaving width. The first failure is at least **751,864,644**.
This gains **12,819** over the [dual-contact bound](dual-contact-eighth.md).

Put $A=321877181$, $A_0=321974000$, $t=A_0-A=96819$, $D=k-1$ and
$B=154095187621958656428822154526901524485$, the floor of the minimum
prime divided by $2^{128}$. Use [the scalar reduction](pp26-eighth.md#2-interpolation-strictness-and-the-first-three-removals).
If the count exceeded $B$, choose $B+1<p$ distinct labels and a witness
for each. One projection of the columns preserves nonjointness on every
chosen support by avoiding at most $B+1$ proper subspaces. It preserves
all original hits. Mark $A$ hits, retaining the full original nonjoint
supports for persistence. The [retained cascade](retained-cascade.md)
then applies to the scalar data. All sections below use these same
assignments. A complementary grid is used only for interpolation.

## How a primitive residual factor limits contact

Consider E3 at jet degree eleven and E2d at degree ten. Use the original
proper auxiliary whenever it exists. If none exists at the row caps, take
$G=Q=[U_1U_2U_3]f$ when nonzero or $G=R=[U_2^3]f$ if $Q=0$ and $R\ne0$.
The case where both vanish is treated separately below. The
[determinant schedule](weighted-contact-eighth.md) gives

$$
\sum_x c_x+n\beta E\le nt,\qquad \beta=123977/10^8.
$$

Here $E=\delta-\delta_0\ge0$ for the actual weighted factor degree
$\delta$, with $\delta_0=11D$ or $1448000000$, respectively.
At free-chart order $g$ we may take $c_x$ to be
$13780000,9117000,5424000,2686000,886694$ for $g=0,1,2,3,4$
respectively and zero thereafter. These are simultaneous lower bounds
from the same comparison. We can weaken $\beta$ to $1/1000$ throughout
these vertical order estimates. The coefficient $G$ has weighted degree at
most $8D+E$ in $(X,Y)$ of weights $(1,D)$. At site $x$, write $\nu_x$
for order in $(X-x,Y-L_x(Z))$ with weights $(2,1)$, where $L_x$ is
the affine received line. The [chart identities](joint-contact-budget.md)
give $\nu_x(G)\ge4$ at $g\ge4$ and $\nu_x(G)\ge5$ at $g\ge5$.

For each partition below factor first in $\mathbb F_p[X,Z,Y]$, writing
$G=V P H^e$ with $V$ the content in $Y$. Thus there is no denominator
at any selected label. Take orders over $\mathbb F_p(Z)$, where
$P,H$ remain primitive in $Y$ over $\mathbb F_p(Z)[X]$. Here $H$ is linear in
$Y$ of weighted degree $D+u$ and $r=\deg_Y P$. Products of the residual
primitive factors are primitive, even when a factor repeats. Set
$v_x=\operatorname{ord}_{X=x} V$. Additivity of degree and distinctness
of the grid imply

$$
\sum_x v_x+eu\le(8-e-r)D+E.
$$

Let $T$ consist of the sites where $H(x,Z,L_x(Z))\ne0$ over the function
field and set $m=|T|$. At every such site,
$P(x,Z,Y)$ is a nonzero polynomial of degree at most $r$. Translating
$Y$ by $L_x(Z)$ still leaves a nonzero term of degree at most $r$ at
$X=x$. Therefore $\nu_x(G)\le 2v_x+r$ on $T$.

| Multiplicity partition | $e$ | $r$ | $q$ | $F$ |
|---|---:|---:|---:|---:|
| $(5)$ | 5 | 0 | 3 | 886694 |
| $(1,5)$ | 5 | 1 | 2 | 886694 |
| $(1,1,1,4),(1,2,4),(3,4)$ | 4 | 3 | 1 | 1073741 |

In each row $qF\le Fv_x+c_x$ on $T$. At $g\le3$ the charge alone
suffices. For $g\ge4$, a residual cubic forces $v_x\ge1$, and a residual
linear factor forces $v_x\ge2$. For the pure fifth power use the
[previous argument](dual-contact-eighth.md#charge-each-missing-vertical-order).
At $g=4$ there are at least two vertical orders and the charge pays the
third. At $g\ge5$ there are at least three vertical orders.
Since $F\le n\beta$, summing yields

$$
F(qm+eu-(8-e-r)D)\le nt. \tag{1}
$$

For an assigned family off $G$, every witness evaluates nontrivially on
$H$. The [complementary interpolation lemma](off-core-contact.md)
says that if this family has more than $1023(2D+2)+(n-A+1)$ labels then

$$
m\ge A-D-u,\qquad m\ge 2A-3D-(A-2D)/1024-2u.
$$

For $(5)$ take the first bound once and the second twice. For $(1,5)$
take the second twice. For the fourth powers take the second once.
The remaining coefficient of $u$ inside (1) is $0,1,2$ respectively,
so it can be dropped. Writing $s=A-2D$, the resulting lower bounds for
the left side exceed $nt$ by the following amounts.

| Case | Lower bound | Gap |
|---|---:|---:|
| Pure fifth | $F(5-1/512)s$ | $34017569809337235/256$ |
| Mixed fifth | $F(4-1/512)s$ | $21886636387119507/256$ |
| Fourth with residual cubic | $F(2-1/1024)s$ | $11008511441132685/1024$ |

This contradiction bounds the off family. It uses the degree excess
only once. The previous mixed-fifth comparison alone has gap
$-1560390807434193/109952000$ at this $A$. For $(1,1,1,4)$ the
previous comparison passes at $321877580$ and fails at $321877579$
with gap $-95558899299/219904000$.

## All other coefficient branches and prices

Keep the original [off-core mixtures](off-core-contact.md) on all
remaining nonquadratic partitions. In E3 and E2d the smallest ordinary
gap below $n$ is $10076335096801421/329856000$ at $(6)$.
For E6 in degrees four through seven it is $2502466185352841/56960000$
at $(4)$, with ordinary root slack $952291290134/55625$. This uses
the [adaptive excess argument](joint-contact-budget.md) at the fixed
reference bend $D+3A_0$. The [Q2 full-contact test](full-contact-eighth.md)
on 67 partitions has minimum normalized slack $106543797/3400$.

On every failed-comparison branch using the excess budget we have
$E\le1000t=96819000$. Thus $18D+100000000<p$ suffices for
[algebraic section descent](algebraic-section-descent.md).
The scalar/value degree is at most 558, value degree at most nine and
$X$ degree at most $9D+100000000$. Also $(2D+2)(A-D)\ge n$.
The new split on a nonzero coefficient costs at most

    on     558((4D+2)9-2D)+9(n-A+1) = 2553145508484
    off    1023(2D+2)+(n-A+1)       =  275361336132
    total                             2828506844616

This fits inside each original proper-cut fee. If $Q=R=0$ identically
on E3 or E2d, use the nonzero ordinary coefficient $C=[U_2U_3]f$
and the [two-root cut](two-root-budget.md). The 264 comparisons at
$321627000$ remain positive as each increases by $(m+4i)(N-N')$
per agreement in the source notation. The on-$C$ fee must now be
**added** to the proper-cut fee for the off-$C$ family. Even without an
excess bound on this branch, $\delta\le15D$ gives the guard $24D<p$.
Both the last-exponent and combined-cap intersection bounds apply to
the same source. Taking the smaller proper-cut price gives totals

    E3    114503867084492851564241618105442347484
    E2d   124314943149187583617873576742025798484

An actual assigned factor uses only its applicable branch.

## Direct charges and source coverage

Use the [Taylor base-locus price](mca-taylor-base-loci.md#statement-and-scope)
for each eligible exact factor shape. Compare it with the other
complete direct charges and pay the survivor reservation once.
For example at $(h,d,w,a,z)=(346,9,6,1,3)$, in the order
(height, jet degree, index, last exponent, combined maximum), the
previous complete direct price is above $B$. Taylor gives the strictly
smaller price below.

    Previous   184566183687543840258105974815594532679
    Taylor     153984943817194023933907475394946267190

At height 346, substituting contact five and the E1 split weight into
the signed inequality also gives a negative numerator,
$-65430663942488468872559958407616$. Thus the change of direct price
removes a failing case of this particular schedule.

In particular E1 at degree nine only needs the signed comparison from
height 347 onward. Use the following uniform heights and derived jet
caps. All other source parameters are as in
[the dual-contact calculation](dual-contact-eighth.md), except for
the changes listed just below.

| Source | Height | Jet cap |
|---|---:|---:|
| Primary | 3739 | 158 |
| Early degree/index | 5487 | 290 |
| Middle | 42750 | 2877 |
| Peel | 423500 | 5275 |
| Tall linear | 250000000 | 28778 |
| Short | 121500 | 14389 |

Change Q1's slope to 1773. Move the index-seven tall handoff from
$8D$ to $9D$. Extend **both** J7 and K7 to jet degree eight and
weighted degree $9D$. Extending only their weighted interval misses
degree eight, for example at height 259 and last exponent one.
The verifier includes the bend $D+3A$ wherever it lies in the interval,
both height endpoints and each contact through the first zero tail.
The unnormalized comparisons are separately affine in height and
weighted degree on each side of the bend. Each extended row has
1,224 checks. Keep the E1 split at $\lfloor43D/4\rfloor$ and upper
slope 16705. At height 347, degree nine, contact five and the split
weight, the E1 comparison at $A$ has normalized margin

$$
\frac{405499965128337141844061983717473}{513520510803250997747464494200000}.
$$

The slope per agreement is $(400000+4\cdot16705)/400000$.
At $A-1$ the numerator above becomes $-193804147004596935077116454238637$.
This is a limit of this particular signed row.

## Exact replay and scope

    python3 -B scripts/probes/probe_mca_taylor_dual.py

The [verifier](../../../scripts/probes/probe_mca_taylor_dual.py)
checks the unchanged 434 coefficient schedule inequalities at the
reference source, then recomputes the marking-dependent comparisons.
These include 182 nonquadratic partition cases, the quadratic test
with 18 identities, 70 schedule checks and 1,736 local states, and
the two-root tests and charges above. The old reference excess cap
of 84,000,000 is used only at the old marking.

The full cover passes 16 uniform cuts and 15,356 signed or coefficient
comparisons. Of 183,828 singleton shapes, 102,540 pass directly and
81,288 by intervals through $66A-1$. The empty case and pairs also fit.
The largest bill is direct at $(399,27,5,1,2)$.

    Unreserved prefix     9185113172768049583586797097676826319
    Additional pair cost 126874437900016307300944448469058662912
    Largest total        154086643229395229376143076723205515359
    Budget               154095187621958656428822154526901524485
    Spare                     8544392563427052679077803696009126

This contradicts the chosen $B+1$ labels. Monotonicity gives the same
bound for all smaller error counts.
[Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaTaylorBaseLoci.lean)
checks the vertical summation (`vertical_sum`), the mixed-fifth
budget and its isolated threshold (`one_five_budget`,
`one_five_threshold`), and the exclusions (`one_five_exclusion`,
`cubic_four_exclusion`) under explicit chart, charge, degree and
complement hypotheses. The geometric argument and full MCA assembly
are written proofs with exact arithmetic checks.
The exact first failure remains open.
