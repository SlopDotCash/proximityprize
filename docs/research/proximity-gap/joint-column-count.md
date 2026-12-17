# Counting columns when the two highest jets share a cap

The [rank comparison](third-joint-tapered-comparison.md) evaluates the
[analytic prefix and terminal formulas](third-joint-prefix-evaluation.md)
for these exact choices of cap and degree.

The [tapered supports](graded-list-layers.md) let the derivative ceiling
depend on total degree. Imposing a second cap on the sum of the last two
exponents changes both sides of the interpolation inequality. This note
counts the **available columns**. The local rank requires a separate proof
for the smaller support.

## A closed count for each joint degree

Write a jet monomial as $Y_0^sY_1^iY_2^jY_3^a$ of degree $t$.
Impose $i+2j+3a\le W(t)$ and $j+a\le K(t)$. Fix $r=j+a$. For each
$a\in[0,r]$, the exponent $j=r-a$ is fixed, and $s=t-i-r$ is then
determined by $i$. The number of nonnegative choices for $i$ is

$$\min\big((t+1-r)_+, (W(t)+1-2r-a)_+\big).$$

Let $P(n)=n(n+1)/2$ on nonnegative integers and
$S(n,b)=P(n)-P((n-b)_+)$. Summing over $a$ takes just two evaluations of
$S$. With $x=(W(t)+1-2r)_+$ and $h=(t+1-r)_+$, it gives

$$S(x,r+1)-S((x-h)_+,r+1).$$

Summing this expression over $0\le r\le K(t)$ counts the degree-$t$ jets.
The [Lean proof](../../../ArkLib/Research/ProximityGap/Frontier/ThirdJointSourceCount.lean)
constructs the bijection with the original band and proves both summation
identities, including zero heights and redundant caps.

## Production counts

Use length $n=2^{30}$, dimension $k$ given by the rate and the same
multiplicities $m$ and ceilings $W(t)$ as in the tapered profiles. Here
$K$ is constant, $A$ denotes the agreement target and $Z,T$ are the number
and total degree sum of the jets. All scalar heights in this table are
positive. The dimension is $mAZ-(k-1)T$.

| Rate | Cap $K$ | Agreements $A$ | Jets $Z$ | Degree sum $T$ | Columns |
|---|---:|---:|---:|---:|---:|
| [1/2](../../../ArkLib/Research/ProximityGap/Frontier/JointColumnsHalf.lean) | 152 | 725,954,410 | 801,785,833 | 384,758,715,847 | 141,506,094,590,471,344,323 |
| [1/4](../../../ArkLib/Research/ProximityGap/Frontier/JointColumnsQuarter.lean) | 194 | 479,063,281 | 1,808,953,903 | 1,047,589,140,159 | 187,622,367,552,734,299,618 |
| [1/8](../../../ArkLib/Research/ProximityGap/Frontier/JointColumnsEighth.lean) | 231 | 316,711,252 | 4,118,706,006 | 3,053,607,908,795 | 281,505,171,295,806,932,395 |
| [1/16](../../../ArkLib/Research/ProximityGap/Frontier/JointColumnsSixteenth.lean) | 271 | 210,466,114 | 9,566,367,039 | 9,228,102,637,095 | 439,758,870,765,957,577,611 |

The linked rates have a production Lean calculation. The independent
[Python check](../../../scripts/probes/replay_joint_columns.py) verifies
all four totals and compares the formula with direct enumeration for
6,912 small triples of degree, weight and cap. A positive surplus over
a specified row count proves that a matrix of that size has a nonzero
kernel. Proving the local rank bound and paying for regular and singular
solutions are additional steps toward a list threshold.

```sh
for rate in Half Quarter Eighth Sixteenth; do
  ./scripts/lake-locked.sh build "ArkLib.Research.ProximityGap.Frontier.JointColumns${rate}" || exit 1
done
python3 scripts/probes/replay_joint_columns.py
```
