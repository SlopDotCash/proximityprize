# Integer quadratic P2 quarter-rate safety

The integer union estimate certifies safety through **530,118,620 errors** at length `2^30`, dimension
`2^28`, and tolerance `2^-128`. This improves the [previous floor](quadratic-hasse-quarter-safety.md)
530,085,876 by **32,744**, and `FixedHasseQuarterSafety`'s 530,004,682 by
**113,938**. The [received-line theorem](received-line-quarter-safety.md) builds on this
step and reaches 531,217,287 errors.

## Formal statement and scope

`IntegerQuadraticQuarterSafety.quarter_safety` proves both

* `epsMCA C (530118620 / 2^30) ≤ 2^-128`;
* `530118621 / 2^30 ≤ mcaDeltaStar C (2^-128)`.

It quantifies over every finite field of cardinality at least `2^159` and
characteristic greater than 826,307,270,004, every injective evaluation domain
of size `2^30`, and every positive interleaving width. The MCA definition
retains its supremum over all received stacks. There is no assumed bound on
head populations, tangent heights, or received-word geometry.

`second_prime_quarter` specializes this result to the named P2 smooth subgroup
code over `P = 2^30 * (2 * 2^128 + 13) + 1`, with every positive width. This
benchmark is near `2^159`; it does not establish the sponsor's whole
BLS-to-256-bit regime, other rates, or the exact smooth RS list threshold.

## Structural change

For `j` finite cores of cardinality at least `c`, with pairwise intersections
of size at most `d`, every positive integer `a` gives

```
|union| ≥ ceil(max(0, 2*a*j*c - j*(j-1)*d) / (a*(a+1))).
```

`IntegerQuadraticHeads.core_union` proves this for arbitrary finite sets by
summing `(m-a)(m-a-1) ≥ 0` over points in the union. Its integer occupancy
constraint improves the continuous second-moment estimate.
`head_mass_le` applies it to actual MCA cores and removed heads, with all
geometry discharged using the existing core and collinearity lemmas.

At the new production parameters the four-head union lower bound increases
from 876,327,880 (continuous Cauchy--Schwarz) to 912,790,842. The actual head
charge drops from 1,665,983,656 to 1,556,594,770. The formal control
`old_head_charge_fails` shows that restoring the previous charge at these
parameters exceeds the P2 budget. This improvement therefore uses the new
structural inequality, as well as a freshly checked parameter table.

`IntegerQuadraticPopulation` adapts the `QuadraticHassePopulation`
assembly, replacing its head estimate while retaining its surface, fixed
Hasse, polar, and logarithmic-height proofs. The quarter-rate module supplies
the complete numerical certificate. The received-line height theorems are **not used** in this safety floor.

## Exact checks

The maximum bad-scalar count is **2,147,094,040**, versus budget
2,147,483,648, leaving **389,608**. The independent exact replay checks all
**4,676** nonzero degree allocations in two implementations and opposite
enumeration orders. It also checks 852 cubic defects, 15,625 ownership
vectors, direct versus closed interpolation row counts, and 78,125 integer
union controls, including empty unions.

The Lean boundary theorem `next_error_parameters` checks the fixed-table
obstruction at 530,118,621 errors: the old companion fails its room inequality;
raising its degree from 948 to 949 repairs that inequality but produces count
2,147,684,063, exceeding budget by 200,415. This is an obstruction to those
parameters, not an unsafe received word or an optimality theorem.

Reproduce from the repository root:

```sh
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/IntegerQuadraticHeads.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/IntegerQuadraticPopulation.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/IntegerQuadraticQuarterSafety.lean
./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.IntegerQuadraticHeads ArkLib.Research.ProximityGap.Frontier.IntegerQuadraticPopulation ArkLib.Research.ProximityGap.Frontier.IntegerQuadraticQuarterSafety
python3 scripts/probes/probe_integer_quadratic_quarter.py
```

Each new Lean module prints its principal theorem axioms. They use only
`propext`, `Classical.choice`, and `Quot.sound`; numerical propositions use
kernel reduction. The Python replay is supporting verification, not a proof
oracle.

## First failure on smooth domains

`IntegerQuadraticQuarterAnswer.quarter_answer` combines this safety theorem
with the existing `SecondPrimeQuarterAnswer.quarter_answer` failure bound.
For **every smooth P2 domain of length 2^30**, the actual value returned by
`RankReview.mcaAnswer` at quarter rate and tolerance `2^-128` exists and lies
in **[530118621, 553648129]**. This narrows the previously formal interval by
32,744 error steps. The exact value remains open.

`quarter_lambda` also extends the range in which scalar and arbitrary
positive-width maximum list sizes coincide: `delta*2^30 < 667712495`.
It determines no new list cardinality or list threshold.

```sh
./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.SecondPrimeQuarterAnswer
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/IntegerQuadraticQuarterAnswer.lean
./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.IntegerQuadraticQuarterAnswer
```
