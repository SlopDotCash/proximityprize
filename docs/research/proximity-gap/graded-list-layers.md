# Trading derivative index for degree in list interpolation

The [joint-degree count](joint-column-count.md) also bounds the combined
exponents of the second and third derivatives.

The [weighted Taylor profiles](weighted-list-profiles.md) give all terms
the same derivative-index ceiling. An equation can have a few very
high-degree terms without giving them that entire ceiling. Lowering it
on the last layers reduces the price of the whole equation. The trade
is useful when those terms supply relatively few interpolation columns.

## What has been checked

[The layered certificate](../../../ArkLib/Research/ProximityGap/Frontier/PinnedLayeredList.lean)
and [the graded bound](../../../ArkLib/Research/ProximityGap/Frontier/GradedLayeredList.lean)
prove the reduction in Lean, from the inequalities in `OutputSound`
through `all_width`. The [integer replay](../../../scripts/probes/replay_graded_layers.py)
checks the following four choices at $n=2^{30}$ and tolerance $2^{-128}$.
Lean now checks the complete operational argument at [1/2](../../../ArkLib/Research/ProximityGap/Frontier/TaperedBlsHalf.lean) and [1/4](../../../ArkLib/Research/ProximityGap/Frontier/TaperedBlsQuarter.lean). Each linked module proves a bound on the list size at the last safe error count for every injective grid and every width. It then proves the operational bracket for smooth grids, positive width and $p<2^{256}$. The [full review](full-prize-review.md) compares these bounds with the best written arguments.

| Rate | Agreements $A$ | First-failure floor $n-A+1$ | Gain over constant cap | Interpolation margin |
|---|---:|---:|---:|---:|
| 1/2 | 725,958,943 | 347,782,882 | +20,918 | 203,424,930,346 |
| 1/4 | 479,078,959 | 594,662,866 | +3,875 | 503,677,827,715 |
| 1/8 | 316,715,794 | 757,026,031 | +4,092 | 1,954,780,567,567 |
| 1/16 | 210,471,382 | 863,270,443 | +3,404 | 851,537,338,012 |

Each gain compares with the corresponding constant-cap parameters,
including the same field-size condition $p\\geq P_{\\rm BLS}$. The
[written results](grand-list-experiments.md) use further arguments
and give larger floors. There is no claim of optimality here.

## The two inequalities

Let $i,j,a$ be the exponents of $Y_1,Y_2,Y_3$. At total jet degree $t$,
the exponent of $Y_0$ is $t-i-j-a$. Use all nonnegative choices with
$i+2j+3a\\leq W(t)$, where $W$ is nonincreasing. There are
$mA-(k-1)t$ choices for the location exponent. Let $Z$ be the number
of jet monomials and $T$ the sum of their degrees. Each profile has
$m(A-1)>(k-1)V$, so even the last layer has positive location height.
With $r$ the sum of the local rank bounds, the first test is

$$mAZ-(k-1)T-nr>0.$$

The margin in the table becomes nonpositive with one fewer agreement.
That is a limitation of this fixed certificate.

The second test uses the [single-grade Taylor count](affine-grade-taylor.md).
The interpolation proof retains each support term's degree and index.
Consequently $ut+bW(t)\\leq J$ on all layers suffices. Use this $J$ for
the regular price and the top exponent cap $c=\\lfloor W(0)/3\\rfloor$
for the recursive singular contribution. The replay adds both prices
as rational numbers, checks the characteristic and multiplicity guards,
and compares their sum with $\\lfloor P_{\\rm BLS}/2^{128}\\rfloor$.

| Rate | $m$ | $V$ | $W(0)$ | First reduced layer | $W(V)$ | $(u,b)$ | $J$ | $r$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 1/2 | 598 | 808 | 353 | 775 | 249 | (3,13) | 6,913 | 132,818,857,531 |
| 1/4 | 541 | 965 | 437 | 943 | 431 | (4,17) | 11,197 | 175,467,978,496 |
| 1/8 | 530 | 1,250 | 525 | 1,220 | 518 | (4,19) | 14,853 | 263,504,631,907 |
| 1/16 | 526 | 1,649 | 631 | 1,600 | 621 | (3,16) | 14,894 | 412,961,758,187 |

## Checking the terminal layers

Before the first decrease the rank is the rectangular triangular sum.
For every later layer write $w=W(t)$, $q=\\max(0,m+w-t)$. When
$w\\leq t$ and $2q\\leq w$, the
[terminal-layer theorem](../../../ArkLib/Research/ProximityGap/Frontier/ThirdTriangularTail.lean)
reduces the contribution at $(a,j,i)$ to

$$\\max(0,q-j-2a-4(w-i-2j-3a)).$$

Reverse the $i$ index and sum a positive arithmetic progression.
This saves one loop. All layers with $m+w\\leq t$ cost zero. In particular,
the eighth- and sixteenth-rate profiles reduce their ceilings only after
the rank cost has vanished. The source count still depends on those
late layers. At half rate the rank and source both change.

[LayerBounds](../../../ArkLib/Research/ProximityGap/Frontier/LayerBounds.lean)
proves the rank split and checks that each ceiling decreases with degree.
[Source saturation](../../../ArkLib/Research/ProximityGap/Frontier/LayeredSourceSaturation.lean)
allows the source sum to use the same number of jet monomials at every
degree above a fixed derivative ceiling. The interpolation height can
still vary with the degree. These shortcuts let the kernel recompute
the entire certificate.

The verifier contains the complete schedules, including each intermediate
decrease. It checks the shortcut against direct enumeration on small
inputs before evaluating the four profiles.

```sh
./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.GradedLayeredList \\
  ArkLib.Research.ProximityGap.Frontier.ThirdTriangularTail
for rate in Half Quarter; do
  ./scripts/lake-locked.sh build "ArkLib.Research.ProximityGap.Frontier.TaperedBls${rate}" || exit 1
done
python3 scripts/probes/replay_graded_layers.py
```
