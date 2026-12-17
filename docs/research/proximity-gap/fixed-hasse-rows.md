# Fixed Hasse rows in the second-prime component argument

Two parts of the higher-order fixed-row step in the written P2 proof are now
kernel-checked: independence of the prescribed jets, and the determinant's local
contact charge and global degree saving. These results apply in every field
characteristic. They do not establish a new MCA threshold.

- [FixedHasseRows.lean](../../../ArkLib/Research/ProximityGap/Frontier/FixedHasseRows.lean)
  proves independence for arbitrary finite sets of distinct points, unequal jet
  orders, and any finite number of variables.
- [FixedHasseDeterminant.lean](../../../ArkLib/Research/ProximityGap/Frontier/FixedHasseDeterminant.lean)
  proves the explicit bivariate Hasse-entry bounds and the determinant inequality.
- [Exact controls](../../../scripts/probes/probe_fixed_hasse_rows.py) include a
  sharp collinear counterexample, positive small-characteristic controls, and
  direct computations over the second named prime.

## Which gap is current?

The old height-one regularity gap is already addressed in the current source.
`DiscriminantFactorSplit.branch_tame_and_separable` and
`branch_unramified_of_not_dvd_discr` supply the local data.
`PlaneBranchRegularity.regularOnPlaneBranches_of_log_on_discr` applies the tame
and unramified DVR lifting theorems. Its `exists_regular_logDerivZ` and
`exists_regular_logDerivJac` specialize to the two derivations, retaining the
horizontal discriminant factor in their coefficients. The two denominator
corollaries feed `CoordinateChartAndHeightSum`, then
`LogarithmicComponentCap.logarithmic_component_cap`. Thus the remaining-input
language in [logarithmic-section-heights.md](logarithmic-section-heights.md)
predates these declarations. The [full application](fixed-hasse-quarter-safety.md) now uses these estimates.

The stronger written half- and quarter-rate floors use other ingredients.
The [current kernel-floor account](second-prime-kernel-floors.md) identifies
higher fixed jets as gap g5, alongside geometric height estimates and a new
allocation assembly. The prior `VeroneseCheapRowPolarCap.fixed_rows_linearIndependent`
handles order-zero evaluation rows. The new result supplies the higher Hasse
orders in [core-multiplicity-mca.md](core-multiplicity-mca.md), section
“Tangent determinants with fixed jets”. It does not replace the Gauss-graph
height input with the coarser logarithmic height.

## Independence, with unequal orders

Let K be any field, let p_i be distinct points of K^r, and assign nonnegative
integers q_i. Let s be nonnegative with

    sum_i q_i <= s + 1.

For every i and multiindex alpha with |alpha| < q_i, take the coefficient of
T^alpha in f(p_i+T). Any finite subset of these functionals is linearly
independent on polynomials of total degree at most s. This is
`FixedHasseRows.rows_linearIndependent`; the columns in its statement are the
actual monomials of degree at most s. `uniform_rows_linearIndependent` gives
p q <= s+1 for equal q. No positivity assumption on individual q_i and no
characteristic assumption is needed. Zero orders simply contribute no rows.

Here is the elementary proof implemented in Lean. Fix a head i. For every
j != i, choose a coordinate difference L_j which vanishes at p_j and does
not vanish at p_i. Set

    g_i = product_{j != i} L_j^(q_j).

Then deg g_i <= sum_{j != i} q_j and g_i(p_i) != 0. Test a putative row
relation on g_i times the centered monomial (X-p_i)^alpha. Its degree is at
most sum_j q_j - 1. Every jet at another head vanishes, since after translation
there the polynomial is divisible by a coordinate power of degree q_j.
At p_i, only jet indices beta >= alpha can contribute. Descending induction
on total order has already killed every beta properly above alpha. The diagonal
coefficient is g_i(p_i), so the coefficient of the alpha row is zero as well.

For two variables and equal order q, the full family has
p binom(q+1,2) rows, with total derivative order
p q(q-1)(q+1)/3. Both formulas follow from elementary sums. The
Lean theorem uses the actual finite set of multiindices and does not formalize
those two closed-form identities.

## Determinant accounting

Write w_j for column weights, o_i for row derivative orders, h_i for row
heights, and d for the message degree bound. For every nonzero entry the
hypothesis is

    deg M_ij + d o_i <= h_i + d w_j.

Zero entries impose no such inequality. This distinction is necessary when a
Hasse order exceeds a column exponent. `degree_bound` proves, when det M != 0,

    deg det M + d sum_i o_i <= sum_i h_i + d sum_j w_j.

At a site x let S_x be the selected agreeing rows. Suppose the translated
entry in row i and column j is divisible by (X-x)^(w_j-o_i), with natural
subtraction. `local_charge` proves divisibility of its determinant to order

    a |S_x| - sum_j (a-w_j) - sum_{i in S_x} o_i.

`incidence` sums these local orders over an injective evaluation domain,
using a supplied common column-change identity M = localM_x * basis_x. It gives

    a sum_x |S_x| + d sum_i o_i
      <= n sum_j (a-w_j) + sum_x sum_{i in S_x} o_i
         + sum_i h_i + d sum_j w_j.

The proof is a direct permutation expansion and the polynomial root-multiplicity
bound. It generalizes the evaluation-row proofs in `TangentVeronesePacking`.
`entry_degree` and `entry_divisibility` separately verify the required bounds
for the explicit Hasse expression

    binom(u,alpha) binom(v,beta) A^(u-alpha) B^(v-beta),

zero when alpha>u or beta>v. Thus it remains valid even when binomial
coefficients vanish in the field.

For P fixed jet rows sharing a selected core of size C, put V=sum o_i;
ordinary rows have order zero. The selected-site order load is VC and the
global saving is Vd. Consequently the correction in the written gap is
V(C-d), as claimed there, in addition to the missing-agreement cost aP(t-C).
The common column transformation for a mixture of rational evaluation rows and
fixed Hasse rows is still an explicit hypothesis of the new determinant theorem.
The [translation and polar-cap proof](fixed-hasse-polar-cap.md) discharges
that hypothesis for the concrete entries. The [full population proof](fixed-hasse-quarter-safety.md)
then gives the quarter-rate safety improvement.

## Sharpness and production relevance

For p distinct collinear points (x_i,0), equal jet order q, and degree s,
the exact rank is

    sum_{b=0}^{q-1} min(p(q-b), max(s-b+1,0)).

Indeed transverse order b sees only the coefficient of Y^b, and the remaining
rows are univariate Hermite evaluations of multiplicity q-b at the distinct
x_i. Divisibility by product_i (X-x_i)^(q-b), followed by the Chinese remainder
theorem, gives that block rank in every characteristic. For p>=2, decreasing
s from pq-1 to pq-2 loses exactly one rank. For p=1 it loses q ranks; the
one-rank statement must not be used in that case. This block-rank argument is
written mathematics; the universal positive independence theorem is in Lean.

For three points (0,0),(1,0),(2,0), q=2, s=4, an exact relation is

    3 f(0,0) + H10 f(0,0) + 4 H10 f(1,0)
      - 3 f(2,0) + H10 f(2,0) = 0.

It holds on every degree-four monomial over the integers, and hence over any
field. For characteristic other than two the three points are distinct. The
coefficient of H10 f(0,0) is one, so this is a nontrivial dependence, including
at P2. The exact rank there is eight rather than nine; degree five has all nine.
This is a reusable obstruction to weakening pq<=s+1 uniformly over distinct
heads that may be collinear.

In the written quarter-rate peak (j,b)=(3,105), at 534,425,000 errors, the
level (s,a)=(24,17) uses q=7. It has P=84, V=336 and gap 452,387,951,812.
With the *written geometric height input* 4,762,450,266,467, its unit price is
68,381; q=1 gives 75,448. The probe verifies these conditional numbers and
ranks 84/84 and 108/108 at degree 24 for q=7 and q=8 respectively over
P2 = 2^30 (2*2^128+13)+1. No interpolation-surface geometry or production
cutoff is inferred from those matrix computations.

This is the named P2 regime, with budget 2^31 at tolerance 2^-128. It is not
the BLS-to-256-bit regime. Neither a list threshold nor any of the unsettled
P2 MCA cells is resolved by this contribution.

## Validation

Run from the checkout root:

```sh
./scripts/lake-locked.sh build ArkLib.ToMathlib.Polynomial.RootMultiplicity
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/FixedHasseRows.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/FixedHasseDeterminant.lean
python3 scripts/probes/probe_fixed_hasse_rows.py
```

Both Lean files pass, including their `#print axioms` reports and the wrapper's
source checks. The reported theorem axioms are exactly `propext`,
`Classical.choice`, and `Quot.sound`. The probe passes 99 exact rank controls,
the two production-field matrix checks, the integral null relation, and 210
independent symbolic Hasse, degree and contact checks. It compares modular row
elimination with rational column-basis elimination on selected cases, including
unequal orders. Small-characteristic tests exercise the Hasse implementation;
they are not evidence extrapolated to a production threshold. The largest
matrix has 108 rows and 325 columns. A measured replay took 1.44 seconds
and peaked at 84,416 KiB resident memory.
