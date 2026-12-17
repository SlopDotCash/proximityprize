# Retaining height and strict weight in the quarter-rate allocation

The unrestricted written first-failure floor is **536,035,001**, a gain
of 5,000 over [integer head occupancy](integer-head-occupancy.md).
The statement concerns the named second prime, length $n=2^{30}$,
dimension $k=2^{28}$, tolerance $2^{-128}$, every injective domain,
every receiver and every positive interleaving width. It imposes no
multiplier or direction-extraction assumption.

The new local ingredients are proved in
[StrictWeightHeadMoments.lean](../../../ArkLib/Research/ProximityGap/Frontier/StrictWeightHeadMoments.lean).
The surface geometry and operational assembly remain written mathematics,
as in [the variance argument](mca-quarter-variance.md). The nine Lean
results concern polynomial roots, finite sums and real inequalities; they
do not assert an MCA threshold.

## Height shrinks intersections

With at least three rich heads, the inherited collinearity argument writes
the heads as $P_i=P_0+s_i(a,b)$, with coprime direction components of
maximum degree $h_0$. Distinct heads have $s_i-s_j\ne0$. A component
of degree $h_0$ shows $\deg(s_i-s_j)+h_0\le d=k-1$.
At any site, coprimality makes head equality equivalent to
$s_i=s_j$. Thus two cropped cores intersect at most $d-h_0$ times.
This uses actual polynomial roots on an injective domain, not a
coefficient-height or genericity assumption.

On a height interval with lower endpoint $h_-$, replace the pair bound
by $d-h_-$. For $r$ selected cores and occupancies $w_x$,

$$
 \sum_xw_x=rC,\qquad
 \sum_xw_x(w_x-1)\le r(r-1)(d-h_-).
$$

The integer occupancy certificate becomes

$$
 (v-u)(u+v+1-2rf)d\ge
 f\{r(r-1)(d-h_-)-2vrC+v(v+1)n\}.
$$

The $d$ on the left remains unchanged: it comes from the negative
curve's mass bound, not from intersections of heads. Confusing those two
uses of degree would not justify the conclusion.

The same pair bound strengthens interpolation row counts. With local row
cost $F(w)$, the verifier supplies a quadratic majorant
$a+bw+c\binom w2$, checks it for every integer $0\le w\le h$,
and requires $c\ge0$. Its total cost is bounded by

$$
 (n-o)a+hCb+\binom h2(d-h_-)c.
$$

It checks strict column surplus at both endpoints of the uncovered-site
interval. For ordinary conditioned boards, it checks the analogous local
majorant and strict surplus directly. For moving-center boards, a formula
proposes a candidate and a failed strict test discards it.
The old valid board is retained independently. Replacing a degree in the proposal formula alone need not certify a board.

The same finite inequality also gives a joint height and coverage constraint:
for every positive integer $a$,

$$
 2ajC-j(j-1)(d-h_-)\le a(a+1)(n-o).
$$

The additional theorem `covered_head_height_bound` proves this count directly.
The [coupled quotient allocation](coupled-quotient-moments.md) uses it to
remove height rectangles incompatible with their uncovered-site count.

## Retain the strict weight cutoff

The inherited auxiliary interpolation cases divide the possible integer
weight $W$. If its cutoff is $c$, the proper-resultant case has
$W>c$, hence $W\ge c+1$. The next case has $W\le c$.
Intersect each interval with $W\ge bd$; the final residual interval
starts at $bd$. These intervals are disjoint and cover all weights.

For an interval $[W_-,W_+]$, use the sufficient nef condition

$$
 f(b-1)(n-L)\le(m-1)h_-+(W_--d).
$$

It follows from the full necessary inequality for a negative curve in the
variance proof. Replacing $W_-$ by $bd$ recovers the earlier test.
At zero height choose
$f\le (W_--d)/((b-1)(n-L))$. At positive height partition the plane
degrees at

$$
 1+\left\lceil
 \frac{f(b-1)(n-L)-(W_--d)}{h_-}\right\rceil.
$$

Every resulting interval has its nef inequality checked. All corrections
remain below the separately certified occupancy level.

For the graph price, maximize each affine coefficient over
$[W_-,W_+]$. The ordinary quadratic term is maximized at its vertex
clamped to this same interval. The mixed-slope correction uses $W_+$.
As before, keep the ordinary, clipped and proper-resultant alternatives
for each actual slope degree separately. Their lower envelope in the
integer plane degree is checked at endpoints and adjacent integers to
line crossings. There is no minimum across incompatible slope degrees.

## Parameters and verification

Use $e=536035000$, $t=537706824$, $d=268435455$, primary order
204, companion order 318, and $K=69179$. The slope boards remain
$(7,2,14,205)$ and $(9,3,18,75)$; their strict surpluses are
470,527,279 and 11,125,675. The two core sizes are
$t-1$ and $t-1-\lfloor e/K\rfloor$. Height bands, auxiliary
orders, quotient orders 422 and 800, and allocation coefficient 2050
are inherited unchanged.

The full-core replay has completed with cap **2,145,526,708**, at eleven
heads, uncovered interval $[82380142,82746808]$, and height interval
$[1000000,1099999]$. Its primary caps are $(93958,397)$, companion
caps $(57607,614)$, and used value degree 397. The ordinary-core branch
has cap **2,133,570,554**. Both the original run and the packaged replay
completed with these same maxima. The overall margin is **1,956,940**.

On that complete row the prior integer-occupancy price is 2,147,167,894;
retaining height and weight saves 1,641,186 labels. This is a comparison
of two valid bounds, not an extremal receiver or a necessity statement.

```sh
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/StrictWeightHeadMoments.lean
python3 -B scripts/probes/probe_strict_weight_head_moments.py --local-only
python3 -B scripts/probes/probe_strict_weight_head_moments.py
```

The local checker covers 1,000 plane partitions, 1,000 independent rational
endpoint and interior graph comparisons, 2,528 height-sensitive occupancy
certificates, 1,000 strict weight partitions, and the complete old/new row.
The full checker additionally covers all population, site, height, weight,
value-degree and plane-degree cases. Each core branch checks 83,929 quotient
intervals with 7,961 surviving intervals. Full cores use 319 head counts,
1,217 uncovered bands and 6,074 height cases; ordinary cores use 325 head
counts, 1,223 uncovered bands and 6,083 height cases. The packaged replay
took 558 seconds with peak RSS 32,432 KiB. An independent current-checkout
replay reproduced both maxima in 618 seconds with peak RSS 32,092 KiB.
It uses exact integers and fractions
and a 4 GiB address-space cap on Linux. Optimized Python is deliberately rejected.

The [coupled quotient proof](coupled-quotient-moments.md) improves the
written safe count by a further 8,000. The [operational Lean theorem](received-line-integer-occupancy-reserve.md)
covers **531,935,000** safe errors. The [known failure](mca-two-rank-drops.md)
occurs by **553,648,128** errors.
