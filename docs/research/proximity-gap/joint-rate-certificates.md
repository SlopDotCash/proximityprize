# Joint caps at the four prize rates

The [four-profile replay](../../../scripts/probes/replay_joint_rates.py)
checks arithmetic at length $2^{30}$ and tolerance $2^{-128}$ for the BLS
scalar prime budget. The numbers below are candidates for **first-failure
lower bounds**. Subtract one to obtain the corresponding safe error count.
The gain compares with the end-to-end Lean bounds in the
[operational table](full-prize-review.md#specific-domain-bounds).
The stronger written bounds in that review use a different argument.

| Rate | Joint cap | Agreements | Prefix rank | Tail rank | Candidate floor | Gain if certified |
|---|---:|---:|---:|---:|---:|---:|
| 1/2 | 152 | 725,938,806 | 131,684,739,521 | 94,831,221 | 347,803,019 | 20,137 |
| 1/4 | 194 | 479,063,281 | 174,736,876,947 | 69,289 | 594,678,544 | 15,678 |
| 1/8 | 231 | 316,695,773 | 262,140,585,147 | 0 | 757,046,052 | 24,113 |
| 1/16 | 271 | 210,432,923 | 409,401,473,708 | 0 | 863,308,902 | 41,863 |

## What Lean proves

[The all-width theorem](../../../ArkLib/Research/ProximityGap/Frontier/ThirdJointAllWidth.lean)
takes a sound interpolation profile and an integral upper bound for the
full list charge. It applies the scalar theorem over the rational function
field and transfers it to every interleaving width on an injective grid.

The [half-rate](../../../ArkLib/Research/ProximityGap/Frontier/ThirdJointRateHalf.lean)
and [quarter-rate](../../../ArkLib/Research/ProximityGap/Frontier/ThirdJointRateQuarter.lean)
clients prove the charge, support conditions and operational implications.
Their `Counts` parameters still require the prefix rank, terminal rank and
source dimension. Each `bracket` uses a smooth grid, positive width and
a prime in the BLS-to-256 range. The lower two rates have arithmetic
checks only for these particular profiles.

## Replaying and finishing the calculations

Run `python3 -B scripts/probes/replay_joint_rates.py`. The verifier
computes the column counts, rank sums, strict surplus and rational
charge. It also checks that decreasing the agreement count by one loses
the strict surplus for the fixed support. This checks the limit of the
chosen support. The first failure of the code could occur later.

Use the [prefix and terminal formulas](third-joint-prefix-evaluation.md)
with half-open prefix lengths 775, 943, 1,220 and 1,599. The lower two
schedules start tapering after the rank vanishes, so
[`profile_zero_tail`](../../../ArkLib/Research/ProximityGap/Frontier/ThirdJointRankSupport.lean)
applies. The older [column table](joint-column-count.md) uses different
schedules or agreements at three rates. Only the quarter-rate source
value is shared exactly.
