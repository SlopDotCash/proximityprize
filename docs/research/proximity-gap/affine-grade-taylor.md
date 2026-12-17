# Taylor counting from a single affine grade

[The separant estimate](separated-separant-taylor.md) charges the actual
grade of the highest-jet derivative in the second term of the loss.

The weighted regular-solution bound now accepts one cap
`Q.weightedTotalDegree (jetWeight u b) ≤ J`. It no longer needs to add
separate maxima of total jet degree and derivative index. This permits
tapered supports whose two maxima occur in different monomials.
The Taylor bounds and regular count are proved in Lean over arbitrary
fields. The example below measures the cost of the regular part.

## Statement and API

Use the existing `WeightedPinnedTaylor.weight`, `jetWeight`, `rate` and
`multiplicity`. In namespace `ProximityGap.AffineGradeTaylor`, define

    w_i = u + b i,
    δ = loss r u b J = J - (u + b r),
    C = cost r u b J = max(u, b + 2δ),
    R = rate n A k C = knC/A,
    M = multiplicity r u b = ∏_{i=0}^r w_i,
    price r n A k u b J = R^r/M.

The subtraction defining δ is natural-number subtraction, truncated at zero.
The independent variable has weight zero. The source cap places no bound
on its degree.

[AffineGradeCount.lean](../../../ArkLib/Research/ProximityGap/Frontier/AffineGradeCount.lean)
exports `regular` with exactly the argument order of
`WeightedPinnedCount.regular`, replacing `hd hw` by `hJ`. Its hypotheses are:

- `u > 0`, `u ≤ b + δ`, and each `w_i` is nonzero in the field;
- `M ≤ R`, an injective n-site grid, and `0 < k ≤ A ≤ n`;
- `choose(j,r)` is nonzero in the field whenever `r < j < k`;
- every member P of a finite family S has degree below k, solves Q, has
  nonzero specialization of the top separant, and agrees with the received
  word on at least A grid sites.

The conclusion retains the actual weighted degree of Q:

    |S| ≤ weightedTotalDegree(Q, jetWeight u b) · R^r/M.

There is no additional `r < k` hypothesis. `regular_closed` proves the
same bound over an algebraically closed field, taking the degree, solution,
separant and agreement conditions as separate arguments. `regular` descends
by an injective coefficient extension. Neither theorem assumes a geometric
count or a list bound. They retain the multiplicity guard in the published
API slot; the earlier finite-map refinement is not required by this proof.

## Why the single cap survives the recurrence

[AffineGradeTaylor.lean](../../../ArkLib/Research/ProximityGap/Frontier/AffineGradeTaylor.lean)
uses `SupportWeightOffset` with the additive functionals

    left  = Finsupp.weight (fun o => o.elim 0 (weight u b)),
    right = b • Finsupp.applyAddHom none.

In the j-th universal Hasse jet, `c_l t^(l-j)` has left weight `u+bl`,
equal to `b(l-j)+(u+bj)`. The independent variable substitutes as `ξ+t`
and has allowance zero. Substitution therefore preserves the actual affine
grade of each source monomial. Every monomial m in displacement coefficient
h satisfies

    weight(w,m) ≤ b h + weightedTotalDegree(Q, jetWeight u b) ≤ b h + J.

This adapts Quang Dao's `TaylorIndexWeight` proof. It does not combine two
separately optimized bounds. The existing separant-degree theorem gives
weight at most δ for the initial separant. At recurrence step l>r, the
coefficient bound becomes `δ+u+bl`; the existing denominator budget remains
`2(l-r)-2`. Induction proves

    weightedDegree(N_l) ≤ (2(l-r)-1) δ + u + bl,

with natural subtraction in the exponent, including the initial coordinates.
After clearing to the common exponent `2L-1`, every necessary coefficient
has weighted degree at most `L C`, under `u ≤ b+δ`.
The pinned evaluation cut and the original incidence argument then give
the count above. The numerator induction and local-cut proof adapt the
published `WeightedPinnedTaylor` and `WeightedPinnedTests` proofs.

If `J < u+br`, the formal top separant is zero. This is also proved directly
from coefficient support. Truncating δ does not create regular solutions
below the last-jet weight.

## Concrete gain and checks

At order three with u=b=1, `Y_0^8+Y_3^2` has total jet degree 8,
index degree 6, and true affine grade 8. The old summed cap is 14.
The new δ is 4 instead of 10, so C is 9 instead of 21. The exact ratio
of the new regular price to the old one is `27/343`, at every n,A,k.
This compares regular prices for a particular support, not production
thresholds or optimized bounds for all supports.

The [Lean clients](../../../ArkLib/Research/ProximityGap/Frontier/AffineGradeChecks.lean)
prove those exact grades and prices, instantiate the numerator estimate,
check zero loss, zero slope and order zero, and recover the original regular
theorem by supplying `J=uν+bW`. Adding `-X^24-1` realizes the same tapered
jet support on the actual trajectory `P=X^3`; its top separant specializes
to 2. The affine cap and this regular solution are checked in Lean.

The [exact probe](../../../scripts/probes/probe_affine_grade_taylor.py) checks
24 universal residual expansions by independent sparse convolution and
SymPy polynomial expansion; 768 affine offset profiles; 1,344 cleared
numerator bounds and 1,216 common-numerator bounds; and 51 rational and
153 modular recurrence equations with a separate series implementation.
It includes zero equations, independent-variable equations, cancellation,
zero weights, vanishing separants and a failed binomial pivot in
characteristic seven. These test the recurrence in individual fields.
All arithmetic is exact. The largest cleared numerator has 30 monomials.

Replay the results from the repository root.

```sh
./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.AffineGradeCount
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/AffineGradeTaylor.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/AffineGradeCount.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/AffineGradeChecks.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/GradedPinnedList.lean
python3 -B scripts/probes/probe_affine_grade_taylor.py
```

## Adding the singular solutions

[GradedPinnedList](../../../ArkLib/Research/ProximityGap/Frontier/GradedPinnedList.lean)
extends the count to the entire equation. Weighted degree cannot increase
on a nonzero divisor, so the regular part of every factor uses the same
$J$. When a separant vanishes, the resultant has ordinary degree at most
$2cV$ for top exponent bound $c$ and total degree bound $V$. The
[recursive count](recursive-resultants.md) applies below that order.

For order three, take the [weighted list formula](weighted-list-profiles.md)
and set $J$ to a bound on the actual grade of each monomial. Both the
leading factor and the Taylor cost use this sharper value. The
`degree_card` theorem bounds every finite set of solutions, and
`close_list_le` applies it to a supported interpolation certificate.
The interpolation margin still has to be checked on the chosen support.
