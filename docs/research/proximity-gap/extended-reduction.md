# Formal scope of the 58-case half-rate comparison

The [written result](extended-722382.md) gives a first-failure floor of
**351,359,325** at dimension \(2^{29}\), length \(2^{30}\) and
722,382,500 agreements. The Lean comparison is conditional. It does
not yet give that floor for arbitrary prime-field lists.

## What the checks establish

[ExtendedGradeBudget](../../../ArkLib/Research/ProximityGap/Frontier/ExtendedGradeBudget.lean)
checks the eleven strict comparisons on supplied integers. It filters
the 268 triples from [LadderCeiling](../../../ArkLib/Research/ProximityGap/Frontier/LadderCeiling.lean)
to 58, checks the grade implications and bounds every listed terminal
charge by a common number below the residual population threshold.
The axiom reports for `comparisons` and `census` are empty.
The conditional `budget` report lists only `propext`,
`Classical.choice` and `Quot.sound`. The three new triples are \((1,8,36),(1,11,27),(2,11,27)\).

The checked [FocusedCofactors](../../../ArkLib/Research/ProximityGap/Frontier/FocusedCofactors.lean)
route applies to the previous ten tests at 722,394,512 agreements.
It proves the divisibility and per-deficit dimension steps for
polynomials using regular solutions, proper section estimates and
a coefficient-field span. Its inputs still include a source
filtration lower bound and a shifted monomial count.
The separate `FocusedGradeBudget.properJets` check also passed.
It proves that a prime factor of positive last degree cannot become
a divisor of a proper cofactor after passing to the fraction field.
This supplies the algebraic properness condition for a geometric
estimate, leaving the numerical population bound to prove.

The [direct comparison](../../../ArkLib/Research/ProximityGap/Frontier/ExtendedReduction.lean)
and [factor budget](../../../ArkLib/Research/ProximityGap/Frontier/ExtendedFactorBudget.lean)
now prove `directCap` and `factorBudget` in Lean under the hypotheses
below. The full arithmetic replay reproduced the first-failure floor.
The Lean proof still needs bounds on the actual source and shifted counts.

## How the direct comparison works

The extended direct argument uses the same contact and weighted-degree
facts but works over the original coefficient field. It compares the
dimension of the simultaneous contact kernel with the cost of successive
divisions by \(H\). At step \(l\) the discarded columns fit a strip
of width \(\gamma=185511593\) for each allowed shifted jet. A strict
surplus yields a polynomial \(B\) with \(H\nmid B\) and contact
constraints on \(H^l B\). The regular separant bound and cancellation
of the exact local contact force \(B\) to vanish on every marked member
of the family. The geometric section estimate then bounds the whole
family. There is no subtraction of eleven separate exceptional sets.

The last two tests at weight eleven and degree 27 share a support.
Their shifts in last degree and grade are respectively \((1,88)\)
and \((2,87)\). The second shift is available only for \(q\ge2\).
The resulting grades force retained degree at most 26 for both
\(q=1\) and \(q=2\). The termwise statement allows every retained
subdegree up to the total degree of a term of maximal derivative
weight. In particular it allows the shortest positive part selected
in the [higher-weight argument](extended-higher.md).

## What still needs a proof

* The residual reduction must supply the packed scalar family, the
  equation \(H\), its census triple, the population split and the
  regularity and agreement data. The marked predicate records the
  nonvanishing separant and hits. That predicate alone does not state
  that the family solves \(H=0\).
* Each cut needs two integer estimates. The source comparison uses the
  explicit triangular contact cost, source cardinality and total-degree
  and weight sums. The shifted comparison bounds a sum of five-cut
  layer cardinalities. Comparing the stored surplus and mass proves
  neither estimate.
* The geometric input bounds any family contained in the zero set of a
  proper cofactor of the indicated degree and weight. Establishing it
  for the actual factor requires the proper-section graph estimate.
  The [two-cut estimate](section-boundary.md) now controls the initial
  filtered dimension. The [one-fraction argument](section-interpolation.md)
  addresses the next step when common equations admit local coordinates.
  Both estimates still need to be applied to the particular family.
* The terminal input must prove the population charge in the applicable
  row, including its exceptional trajectories. It includes the affine,
  Newton, moment and signed comparisons. Checking the maximum of the
  tabulated charges does not establish those population bounds.

The [arithmetic verifier](../../../scripts/probes/fourth_order_lists/extended_722382.py)
checks coverage and charges by default. Its full mode uses the earlier
support data and calls the [quadratic comparison](../../../scripts/probes/fourth_order_lists/extended_higher.py).
A script replay supplies computational evidence separately from the
outstanding Lean proofs of the finite sums.
