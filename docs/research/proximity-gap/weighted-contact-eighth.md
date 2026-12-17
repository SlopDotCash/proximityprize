# Turn contact deficits into interpolation weights

At length $2^{30}$ and rate $1/8$, **751,836,871 errors are MCA safe**
at tolerance $2^{-128}$ on every injective grid over any prime field at
least the BLS12-381 scalar prime, at every positive finite width. The
first failure is at least **751,836,872**. This adds **3,253** errors to
[the previous bound](off-core-eighth.md). The exact first failure is open.

The previous argument tried to force the last coefficient to vanish
on every witness. When that fails, the same sites where this coefficient
can lose roots must carry many of each witness's hits. A single interpolant
can exploit this concentration. Its multiplicities depend only on the
assigned factor and the received line. Different witnesses can use
different sets of hits.

## Two inequalities on different sets

Write $n=1073741824$, $D=134217727$, $A=321904953$, $A_0=321974000$.
Use the [joint determinant bound](joint-contact-budget.md) and the
[off-core schedules](off-core-eighth.md). In E3 at jet degree 11 and
E2d at jet degree 10, take the last ordinary coefficient branch
$Q=R=0$ identically, with $C=[U_2 U_3]f$ nonzero. We only need the case
where the signed proper auxiliary at the given caps is absent.

At each physical site let $g$ be the factor's free-chart order and put
$d(g)=\max(0,4-\max(0,g-1))$. The contact is taken over the scalar
function field before specializing any label. Write $E=\delta-\delta_0$
for the nonnegative weighted excess above $11D$ or $1448000000$
respectively. We have the following lower bounds for the normalized
determinant margin at $(A_0,\delta_0)$.

| $g$ | 0 | 1 | 2 | 3 | 4 | $\ge5$ |
|---|---:|---:|---:|---:|---:|---:|
| $d(g)$ | 4 | 4 | 3 | 2 | 1 | 0 |
| $c(g)$ | 13780000 | 9117000 | 5424000 | 2686000 | 886694 | 0 |

The slope in excess is at least $\beta=123977/10^8$. The verifier
checks these floors at both height endpoints, every contact through
the zero tail, and the slope before division. The height intervals
are $220\ldots560$ and $249\ldots560$. The unnormalized differences
are affine in height. Decreasing $A_0$ costs exactly $A_0-A$, so the
absence of the auxiliary implies

$$
\sum_{x=1}^n c(g_x)+n\beta E\le n(A_0-A). \tag{1}
$$

Now choose any witness off $C$, so $C(X,z,P_z(X))$ is nonzero.
Mark exactly $A$ of its original agreements, writing $h_x\in\{0,1\}$
for the marks. Keep its full support for nonjointness. The ordinary
coefficient identities give order at least $4-d(g_x)$ at a marked
site. Its degree is at most $9D+E$. Therefore

$$
\sum_x h_x d(g_x)\ge 4A-9D-E. \tag{2}
$$

In particular, the deficit in (2) is counted **only on this witness's
marked sites**. Replacing it with a sum over all sites would discard
the information needed for interpolation.

## One equation for the entire off-coefficient family

Call a site low if $g<5$, and write $\ell_x$ for its indicator.
Choose $r=10^6$, $b=4r$, $J=10^{13}$. At each site impose multiplicity
$m_x=r(1+3\ell_x)$ in the two variables $X-x,Y-L_x(Z)$, where $L_x$
is the received line. Put

$$
T=\min_z\sum_x h_x(z)m_x,\qquad rA\le T\le 4rA.
$$

For an empty off family there is nothing to count. Otherwise choose
a witness attaining the minimum and use its marks in the calculation
below. Consider polynomials in $X,Z,Y$ with $Y$ degree at most $b$,
total $(Z,Y)$ degree at most $J$ and $(X,Y)$ weighted degree below
$T$ for weights $1,D$. Their dimension is

$$
\sum_{j=0}^b (J+1-j)\max(0,T-jD)\ \ge\ LT-DK,
$$

where $L=\sum_{j=0}^b(J+1-j)$ and $K=\sum_{j=0}^b j(J+1-j)$.
At a site, each coefficient of $(X-x)^a(Y-L_x(Z))^s$ with
$a+s<m_x$ has degree at most $J$ in $Z$, since $L_x$ is affine.
Killing all of them costs at most $(J+1)\binom{m_x+1}{2}$ conditions.
Define

$$
R=(J+1)\binom{r+1}{2},\qquad
B=(J+1)\binom{4r+1}{2}-R.
$$

The dimension minus the number of constraints is at least

$$
LrA-DK-nR+\sum_x \ell_x(3Lr h_x-B). \tag{3}
$$

We need a positive lower bound even if some low sites are missed.
Use the positive multipliers

$$
v=\frac{3Lr-B}{n\beta-886694},\qquad u=n\beta v.
$$

For each column of the table and each $h=0,1$, the exact local inequality is

$$
\ell(3Lr h-B)+v c(g)\ \ge\ u h d(g). \tag{4}
$$

For instance, equality holds for a marked contact of order four.
Summing (4), applying (1) and (2), and cancelling the excess gives
the following lower bound for (3).

$$
LrA-DK-nR+u(4A-9D)-vn(A_0-A)
=\frac{111272256820437146226551517336203000000}{28938730543}>0.
$$

It is essential here that $u=n\beta v$. We use the same excess in
both inequalities, with no separate extremization over contacts and
over degree. This particular expression is nonpositive at $A-1$.
That is a limitation of the displayed parameters.

There is consequently a common nonzero polynomial in the interpolation
space. On every off-coefficient witness its specialization has degree
less than $T$, with at least $T$ roots counted with multiplicity. Indeed
at a marked site both $X-x$ and $P_z(X)-L_x(z)$ vanish. Hence the
specialization vanishes identically, including when its leading
coefficients drop at the selected scalar.

## Pay for both families

Apply [algebraic section descent](algebraic-section-descent.md) to
the interpolant with $X$ degree at most $4rA-1$, scalar/value height
$J$ and value degree $b$. Its positive-characteristic guard follows
from $4rA-1+bD<p$. The same theorem counts the on-$C$ family with
height 558 and value degree nine. In this case $E\le 69047000$
already follows from the weaker slope $1/1000$. Both generic-family
prices dominate $n/(A-D)$.

| Family | Count bound |
|---|---:|
| On $C$ | 2553145258536 |
| Off $C$ | 21474833715648467347488000000 |
| Sum | 21474833715648469900633258536 |

This sum fits either original signed fee. If the signed auxiliary
exists, its original proper-section argument suffices. If $Q$ or $R$
is nonzero as a polynomial, use the earlier core and complementary-grid
bounds. The worst remaining degree-eight partition has gap
$152444489031033/54976000$ below $n$. All six coefficient schedules
are rechecked, including the other ordinary coefficients and the
quadratic full-contact test.

## The remaining interpolation sources

Relative to the [off-core calculation](off-core-eighth.md), change
the primary height to 3619, the early degree/index height to 5353 and
the peel height to 381647. Split the two E1 ranges at
$\lfloor43D/4\rfloor=1442840565$, including the common endpoint in
both comparisons. For the degree-twelve part of E3 alone set the source
jet cap to 2342681. Its factor degree runs from $12D$ through $15D$.
All other caps on this part are those of E3. Separating it preserves
the degree-eleven margins in (1). The direct regions, source fees and
survivor charges are recomputed.

The complete calculation uses 16 uniform cuts and 18,040 signed or
coefficient comparisons. Of 183,828 shapes, 98,877 pass directly and
84,951 pass by interval coverage. The empty and two-factor cases are
checked separately. The maximum comes from the direct shape
$(h,d,w,\mathrm{last},\mathrm{combined})=(272,16,5,1,3)$.

    Prefix      8888670383690710340046732032571880030
    Maximum   154079670539224009268939627684183409292
    Budget    154095187621958656428822154526901524485
    Spare         15517082734647159882526842718115193

The [retained cascade](retained-cascade.md) supplies strict assignment,
the earlier removal prices and scalar projection with full nonjoint
supports. Monotonicity gives every smaller error count.

## Verification

    python3 -B scripts/probes/probe_retained_cascade.py --profile weighted
    python3 -BO scripts/probes/probe_retained_cascade.py --profile weighted
    python3 -BO scripts/probes/probe_retained_cascade.py --profile weighted --only controls
    python3 -BO scripts/probes/probe_retained_cascade.py --profile weighted --only sharpness
    scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/EighthWeightedContact.lean

The [shared verifier](../../../scripts/probes/probe_retained_cascade.py)
calls the [coefficient calculations](../../../scripts/probes/eighth_contact_sections.py).
[Lean](../../../ArkLib/Research/ProximityGap/Frontier/EighthWeightedContact.lean)
checks the local inequality and its sum, the implication from the two
budgets and the source dimension estimate to a strict surplus, the
fixed-schedule cutoff and the final arithmetic. The interpolation,
contact geometry and full MCA theorem are written arguments.
