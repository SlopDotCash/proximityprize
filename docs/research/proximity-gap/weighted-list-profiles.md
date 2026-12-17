# Weighted Taylor certificates for list decoding

For further gains from varying the derivative ceiling with degree, see
[the tapered profiles](graded-list-layers.md).

An affine weight on the derivative variables makes it possible to use
more interpolation columns while staying within the allowed list size.
At $n=2^{30}$ and tolerance $2^{-128}$, the table compares the
[pinned Taylor certificates](pinned-list-floors.md) with the weighted ones.
Each rate links to the Lean proof. The first failure is the first error
count with a list larger than $\\lfloor p/2^{128}\\rfloor$.

| Rate | Previous floor | New floor | Gain | Last error proved safe here |
|---|---:|---:|---:|---:|
| [1/2](../../../ArkLib/Research/ProximityGap/Frontier/WeightedBlsHalf.lean) | 347,262,784 | **347,761,964** | +499,180 | 347,761,963 |
| [1/4](../../../ArkLib/Research/ProximityGap/Frontier/WeightedBlsQuarter.lean) | 594,075,857 | **594,658,991** | +583,134 | 594,658,990 |
| [1/8](../../../ArkLib/Research/ProximityGap/Frontier/WeightedBlsEighth.lean) | 756,446,319 | **757,021,939** | +575,620 | 757,021,938 |
| [1/16](../../../ArkLib/Research/ProximityGap/Frontier/WeightedBlsSixteenth.lean) | 862,745,374 | **863,267,039** | +521,665 | 863,267,038 |

These are **lower bounds** on first failure. The safety statements hold
for every injective grid over a prime field with $p\\ge P_{\\rm BLS}$ and
every interleaving width. With a smooth grid, positive width and
$p<2^{256}$, each `bracket` theorem also gives an operational answer
using the earlier upper bound. The two smaller named primes require
separate arguments. For the strongest written bounds, see the
[list experiments](grand-list-experiments.md).

## Where the gain comes from

For a target of $A$ agreements let $m$ be the contact multiplicity.
The total degree of the four jets is at most $V$, the sum of their
derivative indices is at most $W$, and the top exponent is at most
$c=\\lfloor W/3\\rfloor$. Write $r$ for the local rank bound.

| Rate | $A$ | $m$ | $V$ | $W$ | $u$ | $b$ | $r$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| 1/2 | 725,979,861 | 592 | 796 | 348 | 2 | 9 | 125,042,302,824 |
| 1/4 | 479,082,834 | 537 | 958 | 433 | 25 | 107 | 168,372,793,871 |
| 1/8 | 316,719,886 | 525 | 1238 | 521 | 17 | 81 | 252,531,102,164 |
| 1/16 | 210,474,786 | 521 | 1631 | 625 | 11 | 60 | 393,788,836,846 |

The [weighted argument](weighted-pinned-taylor.md) gives jet $i$ the
weight $u+bi$. Put $J=uV+bW$, $M=\\prod_{i=0}^{3}(u+bi)$,
$C=\\max(u,b+2\\max(0,J-u-3b))$ and $q=kn/A$. The regular solutions cost
at most $J(qC)^3/M$. The denominator counts distinct lifts of each
solution. On this same support, the unweighted charge would exceed
the list budget. Singular solutions use the recursive resultant
argument. With $X=2cV$ and $Y=2X^2$, the total charge is

$$
\\frac{J(qC)^3}{M} + X[2q(X-1)]^2 + 2Yq(Y-1) + 2Y^2.
$$

Let $Z$ be the number of retained jet monomials and $T$ their total
degree sum. The interpolation margin is $mAZ-(k-1)T-nr$. It must be
strictly positive. The next error reduces $A$ by one and turns that
margin into a deficit. This tests the boundary of the fixed profile.
A different choice of parameters or proof can go further.

| Rate | Margin | Deficit at next error | Ceiling of total charge |
|---|---:|---:|---:|
| 1/2 | 233,568,726,562 | 221,620,234,462 | 153,916,265,199,270,856,767,560,966,756,581,666,904 |
| 1/4 | 770,355,071,530 | 173,009,976,491 | 153,848,539,561,498,898,475,725,603,123,241,461,091 |
| 1/8 | 467,712,394,935 | 1,636,709,242,215 | 153,994,779,314,379,109,405,525,912,441,331,008,189 |
| 1/16 | 3,668,064,086,576 | 1,165,979,726,659 | 154,000,913,639,666,208,523,186,340,788,989,735,240 |

The largest allowed count at the smallest field in the range is
154,095,187,621,958,656,428,822,154,526,901,524,485.

## Reproduction

The kernel checks the rank in separate chunks. Build each target on a
warm checkout. The Python replay independently computes the two source
moments, evaluates the rank and checks the rational price a second time
after clearing denominators.

```sh
for rate in Half Quarter Eighth Sixteenth; do
  ./scripts/lake-locked.sh build "ArkLib.Research.ProximityGap.Frontier.WeightedBls${rate}" || exit 1
done
python3 scripts/probes/replay_weighted_list_floors.py
```
