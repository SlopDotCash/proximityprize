# Fixed Hasse jets through the polar population bound

The fixed-jet step in [core-multiplicity-mca.md](core-multiplicity-mca.md),
“Tangent determinants with fixed jets”, is now proved through the actual
population inequality. The final theorem does not assume independent rows,
a column transformation, vanishing minors, or an auxiliary dual curve.
It also gives a slightly stronger integer discard bound. This removes the
fixed-jet algebraic ingredient of g5; it does **not** prove the Gauss-graph
height estimates or close a P2 MCA cell.

New source files:

- [FixedHasseTranslation.lean](../../../ArkLib/Research/ProximityGap/Frontier/FixedHasseTranslation.lean):
  one column translation for all Hasse orders; actual polynomial degree and
  site aggregation bounds.
- [FixedHasseBasis.lean](../../../ArkLib/Research/ProximityGap/Frontier/FixedHasseBasis.lean):
  identifies those binomial rows with the translated-coefficient rows in the
  `FixedHasseRows` theorem.
- [FixedHassePolarCap.lean](../../../ArkLib/Research/ProximityGap/Frontier/FixedHassePolarCap.lean):
  nonzero-minor contradiction, dual-curve extraction, sparse polar bound,
  selected and uniform jet families, and per-degree price conversion.
- [Exact controls](../../../scripts/probes/probe_fixed_hasse_polar_cap.py):
  mixed rational rows, a sharp two-site determinant, integer discard,
  and a conditional production-scale calculation.

## Relation to earlier results

`EighthCoreMultiplicityWindow.veronese_hermite_jet_linearIndependent` already
proves independence of the uniform Hasse functionals in every characteristic.
Its `fixedJetLevel` evaluates an arithmetic price; it does not supply the
fixed-jet determinant-to-polar-population theorem. The earlier
`FixedHasseRows` also proves independence, including unequal orders. The
substantial advance here is connecting concrete entries, their common
translation, their derivative savings, and basis completion to the existing
geometric count. The older `veronese_polar_cap` consumer covers ordinary rows.

The earlier height-one regularity issue is already handled by
`DiscriminantFactorSplit`, `PlaneBranchRegularity`, and their consumers in
`CoordinateChartAndHeightSum` and `LogarithmicComponentCap`. These are different
from the sharper Gauss-graph heights needed by the newer written floors.

## Exact statement

Let K be a field, L = Frac(K[X]), and let the evaluation domain have n distinct
points in K. Use a common received pair (u_x,v_x). Fix h distinct polynomial
pairs (A_j,B_j), each of degree at most d. Their chosen agreement sets satisfy

    |S_j| <= C,       t <= |S_j| + ell.

Take every two-variable Hasse row of order at most r at each head, and write

    q = r+1,
    M = binom(s+2,2),
    P = h binom(r+2,2),
    V = h r(r+1)(r+2)/3,
    k = M-P,
    E_s = s(s+1)(s+2)/3.

Assume a <= s, h(r+1) <= s+1, and P < M. Let f in L[Z,Y] be geometrically
irreducible of total degree m >= 2 and Y-degree at most b <= m. Assume
m > s(s-1) and every positive integer through m(m-1) is nonzero in K.
Thus the characteristic is zero or exceeds m(m-1); the jet step itself has
no characteristic restriction.

Let T be a finite family of distinct L-points (z_i,y_i) on f. Supply actual
tangent coordinates H_i,R_i,V_i in K[X], with H_i nonzero, satisfying over L

    H_i f_Z(z_i,y_i) + V_i f_Y(z_i,y_i) = 0,
    R_i = y_i H_i - z_i V_i.

For each i, suppose deg H_i <= c_i, deg R_i,deg V_i <= d+c_i. At every chosen
agreement site, R_i(x)=u_x H_i(x) and V_i(x)=v_x H_i(x). Suppose also

    t <= |S_i| + loss_i,
    sum_{i in T} c_i <= C0,       sum_{i in T} loss_i <= R0.

For any positive integer D with

    binom(a+2,3)n + E_s d + a P ell + C V + D <= a M t + d V,

the kernel-checked `uniform_polynomial_heads_polar_cap` proves

    |T| <= s [m(m-1) - (m-b)(m-b-1)]
           + floor((a R0+s C0) / ceil(D/k)).

Here ceil(D/k) is represented exactly by (D-1)/k+1 in natural arithmetic.
The gap hypothesis avoids truncated subtraction, including when C < d.
When one writes D as the full integer gap, it is exactly

    D = a M t - binom(a+2,3)n - E_s d - a P ell - V(C-d).

The closed forms for P and V are proved in the uniform specialization by
reindexing the full triangular jet set. The more general
`polynomial_heads_polar_cap` permits unequal head multiplicities and any
injectively indexed selection of allowed jets. The fixed heads need not be
in general position, and need not themselves be points on f.

This is a theorem about actual polynomial/rational tangent data. Producing
these data with the sharper proposed numerical height bounds remains a
separate geometric task. The [full application](fixed-hasse-quarter-safety.md)
uses logarithmic bounds to cover the entire MCA population.

## Why the determinant assumptions disappear

For a column w=(i,j) and row order o=(alpha,beta), the actual entry is

    H^(s-i-j) binom(i,alpha) binom(j,beta) A^(i-alpha) B^(j-beta),

with zero when either derivative order exceeds its column exponent. Define
the translation matrix by expanding A=A'+uH and B=B'+vH. Extracting the
coefficient of the two formal increment variables proves the same column
identity for every row order. It works for polynomial fixed rows (H=1) and
ordinary rational tangent rows together. Binomial coefficients may vanish in
small characteristic; no factorial division occurs.

For a nonzero determinant, the local/global bounds now apply to these
actual entries. `row_incidence` gives the exact selected-site order charge
sum_i |S_i| |o_i| and the global saving d sum_i |o_i|. Fixed rows contribute at
most CV locally and save dV globally. Ordinary candidate rows have order zero.
This proves the advertised V(C-d) correction.

Rows of cost a loss_i+s c_i with k times their cost below D form the cheap
family. Every k-row completion of the fixed rows from that family has total
cost below D. A nonzero determinant would contradict the proved incidence
inequality. Conversely, if their joint row span were full, basis completion
from the independent fixed rows would furnish a nonzero maximal minor.
The existing `exists_dual_curve_of_vanishing_minors` therefore constructs a
nonzero degree-s homogeneous polynomial vanishing on every cheap tangent.
`PlanePolarCap.polar_affine_card_le` supplies the displayed geometric count.
All these steps are checked together in the new final theorem.

Integer costs give the unconditional improvement

    expensive_count <= floor(B/ceil(D/k)) <= floor(k B/D),

where B=aR0+sC0. It can be strict: k=3, D=4, B=8 gives 4 instead of 6,
attained by four rows of cost 2. `integer_discard` and `integer_discard_le`
prove both bounds. `priced_population` converts the actual polar cap plus
an independently supplied exceptional count <= (4b-2)m to the unit price

    4b-2 + 2sb + ceil((aR+sH)/ceil(D/k))

when R0=mR and C0=mH. This final arithmetic lemma does not produce H or the
exceptional-count bound.

## Boundary controls and production relevance

A six-row, degree-two example uses the three jets of orders (0,0),(1,0),(0,1)
at (X,X^2), and three ordinary rows displaced by X(X-1) in the directions
(1,0),(0,1),(1,1). With H=1 its determinant is X^6(X-1)^6. Both local orders
are exactly six, and the global derivative-saving and aggregated incidence
bounds are attained. The same determinant survives three nonconstant
candidate denominators H=X+2,X+3,X+4. These are exact symbolic controls,
not assumptions or a substitute for the universal Lean proof.

The probe also checks the sharp distinct-collinear interpolation boundary:
three heads with q=2 have rank nine at s=5, but only eight at s=4. It tests
231 coefficient/translation cases, including orders beyond a column, and
37,500 integer-discard cases including D=1, k=1, and zero budget. D=0 and
k=0 are excluded by the theorem. The uniform theorem admits h=0 and r=0;
the latter is the ordinary evaluation case.

At the named-P2 quarter-rate example with n=2^30, d=2^28-1,
e=534425000, ell=1069, (s,a,h,q)=(24,17,3,7), the exact data are

    P=84, V=336, k=241, D=452387951812, ceil(D/k)=1877128431.

Using the still-external written geometric height per unit m,
H=4762450266467, and R=(2*105-1)n, both the old and rounded unit price are
68381. The rounding improvement does not change this sampled peak. These
numbers concern the named prime P2=2^30(2*2^128+13)+1 and its 2^31 budget at
2^-128 tolerance, not the BLS-to-256-bit regime. No new cutoff at rates
1/2, 1/4, 1/8, or 1/16 is claimed.

## Validation and remaining work

```sh
./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.FixedHasseTranslation ArkLib.Research.ProximityGap.Frontier.FixedHasseBasis ArkLib.Research.ProximityGap.Frontier.VeroneseCheapRowPolarCap
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/FixedHasseTranslation.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/FixedHasseBasis.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/FixedHassePolarCap.lean
python3 scripts/probes/probe_fixed_hasse_polar_cap.py
```

All three modules pass the mandatory iteration checks. Their printed axioms
are subsets of propext, Classical.choice, Quot.sound. The exact probe passes;
a measured run took 1.27 seconds with 86,112 KiB peak resident memory.

The next material inputs for the stronger written P2 floors are the
Gauss-graph/blow-up height bounds, their multiplicity-defect interfaces, and
the per-factor allocation assembly. This contribution removes the full
fixed-jet interpolation-to-polar-count ingredient; it neither assumes those
remaining inputs are proved nor replaces them with conditional arithmetic.
