# Half-rate list floors selected by field order

At length `2^30`, tolerance `2^-128`, and half rate, six new staircase
profiles give the following **first-failure floors**. Each row holds for
every prime in the indicated interval, every supplied smooth evaluation
domain and every positive interleaving width.

| Field interval, with upper endpoint `2^256` excluded | First failure at least | Gain over the prior applicable Lean floor |
|---|---:|---:|
| `15*2^251 ≤ p < 2^255` | 344,894,241 | 22,954 |
| `2^255 ≤ p < 2^256` | 344,938,963 | 439 |
| `5*2^253 ≤ p < 2^256` | 345,085,895 | 147,371 |
| `3*2^254 ≤ p < 2^256` | 345,193,459 | 254,935 |
| `7*2^253 ≤ p < 2^256` | 345,293,842 | 355,318 |
| `31*2^251 ≤ p < 2^256` | 345,352,567 | 414,043 |

Where rows overlap, take the largest applicable floor. In particular,
closed-radius list safety holds through one fewer error than each listed
integer. The safety theorems hold on every **injective** domain. Smoothness
is used to obtain the existing failure witness and hence a returned
`RankReview.listAnswer`.

The [operational module](../../../ArkLib/Research/ProximityGap/Frontier/StaircaseHalfAdaptive.lean)
proves `simple_bracket`, with these six literal floors, and `bracket`,
which selects the maximum of the new floors and the previous staircase
floor using the actual field order. Its `safe` theorem bounds the true
all-center, all-width `Code.Lambda` by `floor(p/2^128)`.

## The cap improvement

The earlier upper-band profile has multiplicity 107, derivative-weight
cap 61 and total degree 144. Keep these parameters and the same local
rank bound **25,987,514**. In its decreasing top-exponent height sequence,
replace

- `H(15) = 143` by `142`;
- `H(19) = H(20) = 132` by `134`.

Leave the other heights unchanged. This exchanges a high-degree slice
for two lower-degree slices, whose coefficient ranges in the evaluation
variable are longer. The resulting agreement is **728,802,862**, versus
728,803,301 in `StaircaseUpper`. The source has **27,903,880,754,333,883**
columns, exceeding `2^30` times the local rank by **70,748,347**. The
rational list charge fits `2^127`. Thus the first-failure floor rises by
439 errors with no new geometric hypothesis.

The other five rows choose multiplicity and caps for additional field
budgets. The largest row uses `(m,W,v,c) = (122,70,164,23)`, agreement
728,389,258, local rank 49,738,718 and dimension surplus 124,206,796.
These are feasible profiles, not certified global optima.

## An exact field cutoff for any third-order charge

Put `x = n-k`, `y = A-k`, and let `U,V` be the order-three and order-two
stage sums. The [general arithmetic theorem](../../../ArkLib/Research/ProximityGap/Frontier/StaircaseChargeThreshold.lean)
combines the incidence factors before rounding:

\[
 P_3 U+P_2 V
 =\frac{(x+1)(x+2)((x+3)U+(y+3)V)}{(y+1)(y+2)(y+3)}
 =\frac{M}{D}.
\]

It proves, using natural subtraction in the fully general statement,

\[
 P_3U+P_2V\le\lfloor p/2^{128}\rfloor
 \quad\Longleftrightarrow\quad
 2^{128}\left\lfloor\frac{M+D-1}{D}\right\rfloor\le p.
\]

Each row's `budget_exact` and `charge_field_iff` identify this exact
certificate cutoff. The convenient powers-of-two table is slightly
more restrictive. This is exactness of the **charge test**, not of the
true list threshold. No new analytic list-counting inequality is claimed:
the list theorem uses the established staircase source and separant bounds.

## Scope and verification

At the BLS scalar prime, `bls_floor_unchanged` gives **344,871,287**.
The stronger [written argument](combined-722350.md) gives **351,391,825**
using geometric inputs beyond the scope of the Lean certificates.
Both named benchmark primes are below these field ranges.
The upper bound in `bracket` comes from `StaircaseListBracket`.

```sh
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/StaircaseChargeThreshold.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/StaircaseHalfAdaptive.lean
python3 -B scripts/probes/replay_staircase_half_adaptive.py
```

If these specific imports are missing, build them with
`scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.StaircaseListBracket`
and
`scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.StaircaseChargeThreshold`.

The replay enumerates individual contact lengths, counts source monomials
in two independent summation orders, and compares rational charges to
integer cross products. It also checks that one fewer agreement fails
the source-surplus test **for each fixed selected shape**, and that each
listed budget is the least integer above that shape's charge. It consumes
no optimization-solver result. Lean kernel evaluation separately proves
all six numerical certificates and the operational consequences, with
axioms restricted to `propext`, `Classical.choice`, and `Quot.sound`.

The remaining task is a larger unconditional safety floor at the BLS
prime itself, or a stronger list inequality that improves the whole
range. Searches that only decrease the top cap or add a positive-jet cap
did not supply a better certified BLS profile here; this is not an
impossibility theorem for either family.
