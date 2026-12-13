# A single fourth-order factor at 722 million agreements

Use one received word, any positive finite interleaving width, an
injective grid of length $n=2^{30}$ over a prime field $p\ge P_{\rm BLS}$,
and $k=2^{29}$. Set $D=k-1$, $A=722000000$ and $\gamma=A-D+4$.

**Necessary condition.** If more than $\lfloor p/2^{128}\rfloor$
distinct messages have at least $A$ agreements, then after
[packing](coupled-incidence.md#1-fields-degrees-and-the-primary-input)
at least
$$
 R=146759943553630590310599705471681762236
$$
of them are regular solutions of **one** primitive fourth-order
equation $H$ irreducible over $F(X)$. They have independent Taylor
tail differentials there. Write $q,w,d$ for last degree, derivative
weight and total jet degree. The following 268 triples suffice.

| $w$ | $d$ for $q=1$ | $d$ for $q=2$ | $d$ for $q=3$ |
|---:|---:|---:|---:|
| 8 | 21–49 | | |
| 9 | 24–47 | | |
| 10 | 22–45 | 22–45 | |
| 11 | 22–42 | 22–42 | |
| 12 | 22–40 | 22–40 | |
| 13 | 22–37 | 22–36 | |
| 14 | 22–33 | 22–33 | 22–32 |
| 15 | 22–28 | 22–28 | 22–28 |

These are necessary conditions. This argument leaves the single-factor
case open. Its main point is that two factors which share a source
of interpolants must pay for their multiplicities **simultaneously**.
A count on each factor separately would allow one to carry very few
messages. The simultaneous count forces a large contact excess even on
that smaller population. This permits deleting it with a single bounded
product of auxiliary equations.

## Starting product and accounting

Use the [active product](active-products.md), [mixed contact
defect](mixed-contact-defect.md#population-and-verification) and
[leading misses](leading-misses.md) with the same sections. Their
combined initial charge is $6480995765648818804262219516799435850$.
Each remaining trajectory lies on exactly one regular factor.
The excess and discounted degree bounds there imply
[the independent Taylor differentials](saturated-contact.md).
The active product has $q\le3,w\le17$. Degree, weight, last degree
and discounted degree are additive on products.

Use the following deletions until none applies, restarting on the
remaining factors after each deletion. A proper section on a factor
means an auxiliary polynomial coprime to that factor and vanishing
on the indicated trajectories. When several sections cover disjoint
parts of a factor, use their product. Prior sections place no conditions
on the trajectories on any other factor.

* Remove $w=4q$ by [squarefree layers](squarefree-layers-half.md).
  For $(q,w)=(2,9),(3,13)$ use [adjacent layers](adjacent-layers.md)
  when a top term has length $q+1$. Otherwise use the
  [two-coefficient identity](adjacent-defect.md) and the
  [quadratic](mixed-quadratic-layers.md) or
  [cubic](mixed-cubic-layers.md) layer bounds.
* Use the [low-degree signed tests](residual-deletions.md#small-total-degree-at-high-weight)
  at weights 11 through 17 on individual factors and on their product.
  A polynomial missing any constituent removes that constituent. The
  signed tests and active degree caps together exclude weights 16 and 17.
* Use the lighter-factor deletion proved below whenever its hypotheses
  hold. It too covers an entire factor.

Only the weight-nine quadratic may exceed the common second pair
$(129200,70700)$. Without that exception, sum the first directions
of all deleted factors, using the preliminary degree caps as in the
[joint calculation](squarefree-layers-half.md#additional-population-charge).
The additional charge is at most $854248302679247313960229538420326400$.
With the exception, there is at most one such quadratic, and the other
factors together have weight at most eight. Their respective charges
are at most $341726320556025446173841759358156800$ and
$157400076630553395243767785005465600$, whose sum is below the same
allowance. Deduct the initial charge and this allowance once from
$1+\lfloor P_{\rm BLS}/2^{128}\rfloor$ to get $R$. This accounts even
for a deletion made only after examining population estimates.

## Census before comparing the spacings

Use $4q+1\le w\le3d+q$ and
$d\ge c_q-(w-4q)$ with $(c_1,c_2,c_3)=(6,12,16)$.
The latter follows from leading misses on each constituent and
$c_{i+j}\le c_i+c_j$. The excluded adjacent pairs are impossible
for a split product too, as each constituent has weight at least
one above four times its last degree.

In addition to the active degree bounds use row W of
[active products](active-products.md#one-definition-and-three-tests).
At a degree threshold $d_*$ shift grade by at least
$\max(3d_*,5\lceil(w-q)/3\rceil)$, since a positive slot contributes
weight at most three plus one for the last slot. Use spacing
$\gamma$ and slope $d_*+1/3$ as $\Delta+w\ge d_*D$ and
$3\gamma>D$. The first excluded degrees and the rounded-up ratios
are as follows.

| $q$ | $w$ | $d_*$ | Ratio rounded up |
|---:|---:|---:|---:|
| 1 | 15 | 29 | 185329572 |
| 2 | 13 | 37 | 185152852 |
| 2 | 15 | 29 | 185494103 |
| 3 | 12 | 40 | 185557329 |
| 3 | 13 | 37 | 185877329 |
| 3 | 14 | 33 | 185185662 |
| 3 | 15 | 29 | 185978138 |

For each factor take the minimum among applicable ceilings below.

* Use [isolated graph counts](isolated-low.md) with multiplier
  $(k+4)^4$, [linear counts through weight seven](seven-linear.md)
  and [paired Taylor counts](sixteen-base.md) for last degree one.
  For weights 7 through 11 the paired tests are used up to degrees
  $30,16,10,7,6$, with respective degree parameters enlarged to at
  least $8,8,9,6,6$.
* At weight eight use [degree 17](seventeen-ranges.md) and
  [degrees 18 to 20](eight-ranges.md). For $3\le d\le16$ the same
  [interval method](eight-ranges.md) works directly. Run every retained
  partition through degree $d$, with $3\le r\le8$ and no signed
  exceptions, using the actual $d$ for the shifted mass. The verifier
  uses the valuation denominator $\operatorname{lcm}(1,\ldots,17)$
  and checks all intervals. There are at most two sections through
  degree 14, seven at 15 and six at 16. For $t$ sections use
  $\lceil Q_3\phi(\max(d,9),8;431090t,234300t)\rceil+d-3$.
* Use [weight nine](nine-ranges.md) through degree 23 and
  [weight ten](ten-ranges.md) and [higher weights](higher-weights.md)
  through degree 21.

Enumerate unordered tuples of allowed individual triples, with
repetitions to allow distinct irreducibles of the same degrees.
Require the summed triple to pass the same degree and weight tests.
If the individual ceilings sum to less than $R$, the tuple is impossible.

| Factors | Tuples tested | Distinct summed triples left |
|---:|---:|---:|
| 1 | 605 | 268 |
| 2 | 4208 | 27 |
| 3 | 119 | 0 |

All **148** remaining pairs have a factor $H$ with $q=1$,
$5\le w\le7$, $3\le d\le15$ and a companion $J$ with
$w(J)\ge8$, $d(J)\ge21$. The following calculation deletes $H$
in each pair, contradicting termination of the deletion process.

## Unequal powers in the same space

Use the original critical spacings $\tau_H,\tau_J\le\gamma$.
Suppose $\tau_H\le a\gamma/b$ for positive integers $a,b$. At
deficit $s\ge1$ put $i=\lfloor(s-1)/(a\gamma)\rfloor$. Every
generator in row W at that deficit is divisible by $H^{bi}J^{ai}$.
Use only this common divisor, even if additional powers are available.
For $d(H)\ge d_*$ take shifts per step
$$
 (t,w,q,\mu)=(bd_*+21a,5b+8a,b+a,3(bd_*+21a)).
$$
Here $\mu$ is the grade. Counting the quotient monomials $Z_i$
and paying for all $a\gamma$ deficits in each block gives
$$
 S_W=148137523717940591390806672984348394
 \ \le\ a\gamma\left(Z_0+\sum_{i\ge1} Z_i\right).
$$
Enlarging the simplex for the four positive exponents by unit
cubes gives $Z_0\le322024(176511+10)^4/576<10^{24}$.

| $d_*$ | $(a,b)$ | $\sum_{i\ge1}Z_i$ | $\lfloor S_W/(a(10^{24}+\sum Z_i))\rfloor$ |
|---:|---:|---:|---:|
| 8 | (2,3) | 375372041572029068181477459 | 196796663 |
| 12 | (4,5) | 191991588753357222516614004 | 191896347 |
| 15 | (6,7) | 126551967470140524838187603 | 193564927 |

Each ratio exceeds $\gamma=185129093$. For every marking the
excess $E_f=\sum_{a\in I_f}g_a(H)-\Delta(H)$ is at least
$\tau_H$. The table and the earlier [two-factor excess](active-products.md#when-multiple-factors-survive)
of at least 62881785 therefore give the lower endpoints used next.

## Cutting the lighter factor

Choose a shortest top-weight coefficient $B(X,Y_0)$ with positive
length $r$. Here $2\le r\le7$. Include $B$ in the section so its
polynomial roots are covered. The [translated block test](linear-hit-moment.md)
gives the following losses $L_r(u)$, continued by zero.

| $r$ | Losses |
|---:|---|
| 2 | 2,1 |
| 3 | 3,1,1 |
| 4 | 4,2,1,1 |
| 5 | 5,2,1,1,1 |
| 6 | 6,3,2,1,1,1 |
| 7 | 7,3,2,1,1,1,1 |

Thus each translated term $T^u Z^j$ satisfies $g\le j+r+u-L_r(u)$.
Use [the Newton polygons and height budgets](nine-ranges.md#one-coefficient-and-its-newton-polygons)
with these losses. For retained degree $d_0=r+\sum\pi$ and hit
frequency variance $V$, the [233 prices](../../../scripts/probes/fourth_order_lists/lighter_factor.json)
give $\mathbb E E_f\le T+QnV$. The term $A+4-w$ in the deficit
lower bound is at least the $A-5$ used in that check. All quadratics
are tested on the full unit interval, including their interior minima.

| $d_0$ | $T$ | $Q$ | Partitions | Local checks | First excess | Successive upper endpoints |
|---:|---:|---:|---:|---:|---:|---|
| 2–7 | −123000000 | 10 | 18 | 230 | 62000000 | $\gamma$ |
| 8–9 | 37100000 | 10 | 20 | 558 | 123400000 | $\gamma$ |
| 10–11 | 63100000 | 12 | 36 | 1608 | 123400000 | 154799615, $\gamma$ |
| 12–14 | 81600000 | 12 | 105 | 8091 | 148100000 | 174669614, $\gamma$ |
| 15 | 107200000 | 12 | 54 | 5810 | 158680000 | 164222386, 174390508, $\gamma$ |

For each interval $[x,y]$ use one fixed marking per trajectory and
$$
 V_0=10^{-7}\min(100000,\lfloor10^7(x-T)/(nQ)\rfloor).
$$
Every distribution in the interval has $V\ge V_0>0$. Use the
[smaller support](ten-ranges.md) $(24615,18023,33160,3342,116130)$
and the [minimum-norm interpolation](squarefree-layers-half.md#interpolation-by-excess-interval)
with scale $\ell=22321$. The absolute displacement sum is at most
$n\ell/10$ since $V_0\le1/100$, and positive displacements stay
within $m(1-A/n)$ since $\ell\le m$. With the support constants
$S,Z,J,K$ the verified comparison is
$$
 S+(\lfloor n\ell V_0\rfloor-A)Z
 -n(J\ell^2V_0/2+K\ell/10)> y\sum_{i\ge1}Z_i .
$$
The shifts use the larger of three and the row's minimum retained
degree, weight five, last degree one and grade at least three times
the degree. The interval bound is on absolute excess, so the cutoff
decreases by $\Delta(H)+y$ per step. Each row needs at most three
sections. Their product with $B$ has caps at most
$(3\cdot33160+15,3\cdot18023)=(99495,54069)$ and is coprime to
$H$. This proves the deletion and the necessary condition.

## Verification boundary

The [synthesis verifier](../../../scripts/probes/fourth_order_lists/residual_synthesis.py)
checks the new thresholds, shared charge, low weight-eight schedules
and all partitions of the product. It calls [the lighter-factor verifier](../../../scripts/probes/fourth_order_lists/lighter_factor.py).
The linked individual estimates have separate verifiers.

    python3 -B scripts/probes/fourth_order_lists/residual_synthesis.py

[NestedLayerOrders.lean](../../../ArkLib/Research/ProximityGap/Frontier/NestedLayerOrders.lean)
proves the truncation of decreasing nonnegative orders, the local
price inequalities and their sum from the site hypotheses. The
geometric arguments, numerical certificates and single-factor
reduction above remain written results.

[UnequalPowers.lean](../../../ArkLib/Research/ProximityGap/Frontier/UnequalPowers.lean)
also proves the simultaneous power inequalities, the blocked sum
and its strict converse given the quotient rank bounds, and the
three numerical surplus comparisons given the shifted counts. The
geometric rank input and the lattice counts are still external.
