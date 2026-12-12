# Eight polytope counts for the triangular rank

Use the variables and formula (2) of [the triangular basis](triangular-contact.md). Replace the
sixth coordinate $\delta$ by $u$ in the savings count. The least positive
$u$ satisfying $\delta\le 3u+\min(u,C)$ has just seven disjoint cases.

* If $u\le C$, write $\delta=4u-\eta$ with $0\le\eta\le3$.
* If $u>C$, write $\delta=3u+C-\eta$ with $0\le\eta\le2$.

These are exact differences of the endpoints at $u$ and $u-1$,
including the transition at $u=C+1$. Keep
$1\le u\le b$, $b+\delta\le m$, $t\le V$, $p\le W$, $r\le c$.
For each clip $\alpha t+\beta x\le K$ impose
$\alpha t+\beta(x+u)\le K$ instead. Write $G=\delta-i-j-z$.
Require $G\le a,C$. For **both** $q=z-u$ and $q=z-u-G$ impose
$$
 q\ge0,\qquad \delta-i-u\le3q,\qquad \delta-i-u\le2q+C.
$$
These say precisely that the least acceptable $v$ is at most
$z-u-\max(0,G)$. All inequalities are linear on the six integers
$(b,i,j,a,r,u)$. Thus the savings count is the sum of seven convex
polytope counts. The baseline is another such count, with $1\le u\le m-b$
on the original support. For the jet count and moments replace the
last condition by $1\le u\le1,t,p$ respectively in three separate counts.

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/TriangularPromotion.lean)
proves that for each positive gain the allocation conditions are equivalent
to membership at exactly one value of $u$ in this decomposition.
In the source, $B$ denotes the available zero-order factors after clipping.
The homogeneous basis, the region cardinalities and their use in the
production estimates are written or computational steps.

The implementation in [the point counter](../../../scripts/probes/fourth_order_lists/triangular_count.py) reuses only the generic
vertex and rational cone operations from brion_bands.py. It does not
use its Taylor formula, the signed band decomposition, or the base-layer
implementation. The number of inequalities and dimension do not depend
on the parameters.

## Finite coefficient check

At a translated site any monomial with $t\ge m+W$ already vanishes
modulo $T^m$, since $x\le W$ and it has a factor $Y_0^{t-x}$. In the
remaining degrees the strict cutoff permits every coefficient power
$0,\ldots,m-1$ whenever
$$
 L-D\min(V,m+W-1)\ge m.
$$
This works for either coefficient convention since the weight adjustment
is nonnegative. For the initial supports, translating $Y_0$ and $X$
preserves the space, as lowering the total degree at fixed positive
slots only relaxes the inequalities. Thus the full image is already
attained at each site. There is no single-site saving even in the
early phase, where $L\ge mA-h(M+\theta)$, much lower than the nominal
$mA$. The following margins are lower bounds on coefficient widths.

| Family | Rate | Primary $L-DV$ | Early $mA-h(M+\theta)-D(m+W-1)$ | Late $mA-DV$ |
|---|---|---:|---:|---:|
| Tangent | 1/8 | 1,834,782,616 | 123,797,811,405 | 101,593,910 |
| Tangent | 1/16 | 1,513,791,975 | 383,815,808,605 | 187,036,014 |
| Separant | 1/8 | 1,834,782,616 | 122,198,407,174 | 54,650,527 |
| Separant | 1/16 | 1,513,791,975 | 401,473,005,045 | 51,443,259 |

All exceed the corresponding multiplicities. The conclusion concerns
the initial local image in each phase. It makes no assertion about
simultaneous rank across sites or intermediate quotient ranks.

## Profile checks

The [replay script](../../../scripts/probes/fourth_order_lists/triangular_profiles.py) imports the two local modules for the profiles introduced in commit a4dd4516a. It uses the independent count above for
all three rank inputs and their source counts and moments, then calls
their existing certification routines for the quotient and incidence checks.
The generic cone arithmetic and those latter steps are shared, so
this checks the new count without independently deriving the entire
proof. The profile checks are outside Lean and do not change the thresholds.

| Family | Rate | Agreements | Contact margin | Cells | Ceiling reproduced |
|---|---|---:|---:|---:|---:|
| Tangent | 1/8 | 312505147 | 334593735 | 298 | 151695931890711028436763258897218885325 |
| Tangent | 1/16 | 206116160 | 113251539 | 531 | 153705165569418744118753781516858837283 |
| Separant | 1/8 | 312360050 | 53 | 344 | 153361489027220016611852633941351423581 |
| Separant | 1/16 | 205994970 | 19089276 | 643 | 148561193694505522621617210273659617953 |

Run from the repository root with assertions enabled.

```sh
python3 -B scripts/probes/fourth_order_lists/triangular_count.py
python3 -B scripts/probes/fourth_order_lists/triangular_profiles.py
```
