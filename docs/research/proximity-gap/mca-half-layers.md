# Testing several ordinary orders at half rate

At the second prime \(p=2^{30}(2^{129}+13)+1\), on any injective
grid of length \(n=2^{30}\), dimension \(n/2\), every positive width
and tolerance \(2^{-128}\), the first MCA failure is at least
**313,987,001**. This raises the [previous written floor](mca-uncovered.md)
by 17,971 errors. The proof is written and uses the same surface
geometry as that floor. The [integer verifier](../../../scripts/probes/probe_mca_half_layers.py)
checks the allocation. The exact threshold remains open.

## Equations and prices

Take \(e=313987000\), \(t=n-e\), \(d=n/2-1\), \(K=146000\) and
\(C=t-1-\lfloor e/K\rfloor=759752673\). Use the [tangent rank
construction](mca-tangent-rank.md#1-heads-and-the-two-ordinary-equations)
with \(j\) rich heads and \(h=\min(j,40)\) cropped cores.
Use the two ordinary equations with order and drop \((260,1)\)
and \((423,2)\), respectively. The unconditioned companion has
plane cap 91,984 and value cap 598, so \(j\le598\).
The slope equation with \((l,a,y)=(11,15,321)\) costs 54,046 rows
per site and has surplus 1,018,339,199.

Use [the uncovered-site proof](mca-uncovered.md) throughout,
including its original small-degree charge, with two changes borrowed
from [the quarter-rate argument](mca-center-layers.md#multiple-orders-on-the-same-factor).
Both work without changing the center or separating deficient heads.

* For an active nonlinear factor of plane and value degrees \(m,b\)
  try the drop-one orders
  \(245,235,230,227,224,223,222,221,220\), retaining each with
  positive surplus slope. Use the least plane cap giving strict
  surplus, checked against the original sums. For caps \(s',v'\)
  the new equation kills every assigned section. As soon as
  \(s'b+v'm\le\alpha m+\beta b\), either the resultant pays for
  all assigned labels or the factor divides this equation. In the
  latter case \(b\le v'\), and the weight and cofactor bounds for
  this order apply to the same factor with its original strict
  witness. The verifier successively shortens each plane range at the
  first affordable integer for the next order. Affordability persists
  because \(\alpha>v'\). A skipped range is empty or covered by the
  resultant when \(b>v'\). On every remaining range recompute both
  terms of the integer majorant with the order reached there.
* For \(j=4,5,8\) subdivide \([0,n-U]\) by the floors of
  \(90,75,70,65,62,60,57,53,45,30\) percent of \(n-U\),
  each breakpoint belonging to the higher interval. For any interval
  with positive lower endpoint \(L\), try auxiliary miss thresholds
  equal to the floors of \(10,15,18,20,22,24,26,27,28\) percent
  of \(L\). Only the verified boards with plane cap below 130,000
  are used. Discard a board when divisibility is possible somewhere
  in the plane range. The [telescoping inequality](mca-center-layers.md#several-thresholds-for-the-same-misses)
  charges the surviving thresholds using each previous **surviving**
  level. Elsewhere take one interval and no thresholds.

As before use the determinant for \(j<3\), with terminal degree 24 at
zero and 1 otherwise. Use the transverse gap for \(j\ge3\).
For primary and companion caps \((s,v),(S,B)\), take
\[
 \beta=\max(K,y,s-S,\beta_j),\qquad
 \alpha=\left\lfloor\frac{2n-J-(s-S)(B-v)-\beta v}{S}\right\rfloor,
\]
where \(\beta_j\) is 590,000 at zero, 340,000 at one and 160,000
otherwise. Here \(J\) is the uncovered-site head charge at the upper
endpoint of the interval. The proper slope resultant fits since
\(\alpha\ge4v+a\) and \(\beta\ge y\). Test both endpoints of
each affine plane estimate and all four corners of the bilinear bill.

## Replay

Run `python3 -B scripts/probes/probe_mca_half_layers.py`. There
are 313 feasible head counts, 343 intervals, 234 auxiliary boards,
917,821 plane ranges, 248,644 determinant comparisons and 3,544,536
transverse comparisons. The largest bill occurs at \(j=150\),
\(O_{\max}=1526152\), with \((s,v)=(138927,327)\),
\((S,B)=(82945,518)\) and \((\alpha,\beta)=(9444,160000)\).
It is **2,147,483,614**, below the budget of \(2n\) by 34 labels.
The width reduction and monotonicity of the original construction
give the stated floor.

The [Lean interval argument](../../../ArkLib/Research/ProximityGap/Frontier/McaHalfLayers.lean)
proves that an affordable switch persists at higher plane degree
and that the endpoint tests suffice by induction on the sequence of
switches. It takes the resultant and degree alternatives and interval
estimates as inputs. The verifier constructs the numerical ranges.
