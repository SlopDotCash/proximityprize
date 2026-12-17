# Swarm lane 13 (lean-closure): running log

Lane goal: move written-only endpoints and named hypotheses to kernel-checked Lean, and audit
Lean claims pushed by the other lanes. Evidence labels: [L] kernel-checked Lean in this tree,
[P] written proof, [C] computation, [H] heuristic. Nothing in this log is a closure of a prize
statement.

## Ranked worklist (2026-12-16)

"Units" counts benchmark endpoints (one end of one cell) that become Lean end to end when the
item and everything above it in the same chain are done. Effort is an honest estimate for one
agent with the current library.

| # | Missing Lean statement | Depends on | Effort | Unlocks |
|---|---|---|---|---|
| 1 | Exact contact orders exist at every point (input (a) of `half-list-kernel-floors.md`) | `normalizedLocalSubstitution_injective` | hours | needed by 3; **done**, see below |
| 2 | Resultant bridge `F[X,Y₀,Y₁] ≃ F[X][Y₀][Y₁]` with degree, weight and specialization transfer (input (c)) | `PrimeHDResultant.card_common_roots_le_of_resultant_scalar` | hours | needed by 3; **done** |
| 3 | Secondary step for one heavy factor: surplus at the exact contact orders gives the group bound | 1, 2, `exists_quotient_contact_interpolant` | hours | reduces `HeavyGroupBound` to a numerical surplus per factor; **done** |
| 4 | Pointwise order row `o_x ≤ deg_{Y₀} g + deg_{Y₁} g` for `g` not divisible by `X - x` (first row of input (b)) | 1 | 1 day | needed by 6; **done** |
| 5 | Occupancy second moment of a group: `∑_x occ_x² ≤ |G|² w + |G| n` and the mean-order combination (third row of input (b)) | `group_contact_budget` | 1 day | needed by 6; **done** |
| 6 | `HeavyGroupBound` for derivative degree `v ≥ 2` and for `v = 1` at weight above about `3.1 n`, from 3-5 with a uniform-in-weight certificate (input (d)) | 3, 4, 5, monotonicity and closed forms of `exactRankD1`, `exactDimD1`; the written `v ≥ 2` argument uses site-dependent multiplicities, which `exists_quotient_contact_interpolant` does not have | 1-2 weeks | narrows `HeavyGroupBound` to `v = 1`, weight in `[1.2026 n, 3.1 n]` |
| 7 | The refined rows for `v = 1` (content, coefficient-derivative, plane-intersection, quartic denominator cases of `half-list-cubic-primary.md`) | 6, `PrimeHDResultant.sum_resOrdExact_le_natDegree_resultant` | 3-6 weeks | P1 list 1/2 lower end 314,491,700 → 319,373,769 (1 unit); the same floor at P2 |
| 8 | Darboux descent of the second-prime chain (`half-list-second-darboux.md`), not of per-factor form | 7 | weeks | P2 list 1/2 lower end → 321,048,806 (1 unit) |
| 9 | Lower ends of list 1/4, 1/8, 1/16 (chains about 20 notes deep, tame-cover specialisation) | 7 and new geometry | months | 6 units |
| 10 | P2 MCA 1/2 and 1/4 lower ends (`mca-uncovered.md`): nef classes on blow-ups, slope graphs | intersection theory on surfaces, absent from Mathlib | months | 2 units |
| 11 | Sponsor-regime written floors (list 351,391,825; MCA 344,548,886 and the three lower-rate values): December chains whose Lean modules check arithmetic from supplied geometric and rank inputs | as 10 | months | 5 units |

The upper ends that the cell table of `grand-challenge-theory.md` marks "both ends" for the two
P2 MCA cells differ from the Lean values by one count only because of the first-failure
convention; the audit `2026-11-28-p2-mca-half-quarter.md` §1.1-1.2 records both as kernel-checked
end to end. The written list upper ends at rates 1/4 and 1/16 rest on census computations and
are not a Lean target of this lane.

Order of work: 1-3 first (one module, reused by every later item), then 4 and 5, then the
certificate design for 6. Items 9-11 are recorded so that nobody assumes they are near.

## Results

### 2026-12-16 · Inputs (a) and (c) and the secondary step [L]

Module `ArkLib/Research/ProximityGap/Frontier/HalfListSecondaryStep.lean`, axioms
`propext`, `Classical.choice`, `Quot.sound` on every printed declaration.

- `unscaledLocalSubstitution_injective`: over an integral domain, for every `d`, the unscaled
  local substitution is injective. Proof: the normalized substitution is `normalizeError` after
  the unscaled one (`normalizedLocalSubstitution_eq_normalize_comp_unscaled`) and is injective
  (`DrdosResultantDescent.normalizedLocalSubstitution_injective`).
- `contactOrderAt`, `hasExactLocalContactOrder_contactOrderAt`,
  `eq_contactOrderAt_of_hasExactLocalContactOrder`,
  `satisfiesLocalConstraints_iff_le_contactOrderAt`: every nonzero differential polynomial has
  a unique exact local contact order at every point, and it is the largest `m` whose local
  constraints the polynomial satisfies. This is input (a).
- `toContact`, `contactEquiv`, `evalContact_toContact`, `coeff_toContact`,
  `natDegree_toContact`, `contactWDeg_toContact_le`, `card_common_solutions_le`: the bridge
  from `DifferentialPolynomial F 1` to the nested ring of `PrimeHDResultant`. An irreducible `g`
  with `deg_{Y₁} g ≥ 1` and a `Q` with `g ∤ Q`, `deg_{Y₁} Q ≤ s`, `wdeg Q ≤ W` have at most
  `(deg_{Y₁} g · W + s (wdeg g - deg_{Y₁} g (w - 1))) / w` common polynomial solutions. This is
  input (c).
- `group_card_le_of_secondary_surplus`: for irreducible `g` with `1 ≤ deg_{Y₁} g ≤ s`, if

  `∑_i [rank(m, s, w, D) - rank(m - o_i, s - v, w, D - W_g)] + dim(D - W_g, s - v) < dim(D, s)`

  with `o_i = contactOrderAt (x_i, y_i) g` and `D ≤ m t`, then at most
  `(v (D - 1) + s (W_g - v (w - 1))) / w` polynomials of degree at most `w` with at least `t`
  agreements solve `g`. No hypothesis on contact orders remains.

What is not proved: `HeavyGroupBound`. The surplus inequality is a hypothesis of the last
theorem. Proving it for all heavy factors is items 4-7.

### 2026-12-17 · Basic rows of input (b) and the mean-order combination [L]

Module `ArkLib/Research/ProximityGap/Frontier/HalfListOrderRows.lean`, axioms `propext`,
`Classical.choice`, `Quot.sound` on all six printed declarations.

- `sum_occupancy_sq_le`, `sum_occupancy_sq_le'`: for `G` of polynomials of degree at most `w` on
  `n` distinct sites, `∑_i occ_i² ≤ |G|(|G| - 1) w + ∑_P agr(P) ≤ |G|² w + |G| n`.
- `contactOrderAt_le_of_not_dvd`: if `X - x ∤ g` then
  `contactOrderAt x y g ≤ deg_{Y₀} g + deg_{Y₁} g`. Proof: contact order `m` makes `T^(m - v)`
  divide `g(x + T, y + T U, Y)` (each `T`-coefficient below is divisible by a power of `U - Y`
  larger than its `Y`-degree); after `Z = T U` this says that the coefficient of `Z^b` in
  `g(x + T, y + Z, Y)` is divisible by `T^(m - v - b)`, so `m > deg_{Y₀} g + v` forces
  `g(x, y + Z, Y) = 0`, which is divisibility by `X - x`.
- `contactOrderAt_le_of_irreducible`: the same bound at every point for an irreducible `g` of
  positive derivative degree. `degreeOf_some_zero_mul_le_weightedDegree`: `deg_{Y₀} g · w ≤ wdeg g`.
- `sum_mul_sum_le_of_bounded`: for real `p` and `0 ≤ c_i ≤ K` on `n` sites,
  `(∑ p)(∑ c) ≤ n ∑ p_i c_i + (K/2) n √(n ∑ p_i² - (∑ p)²)`.
- `mean_contactOrder_le`: for irreducible `g` of positive derivative degree and a family `G` of
  solutions of degree at most `w` with at least `t` agreements and nonzero separant
  specialization, `|G| t ∑_i (o_i - 1) ≤ n |G| (wdeg g - (w - 1)) + (K/2) n √(n(|G|² w + |G| n) -
  (|G| t)²)` with `K = deg_{Y₀} g + deg_{Y₁} g - 1`.

What is not proved: `HeavyGroupBound`, and not even the surplus inequality for one factor. The
last theorem bounds the mean order. The surplus sums `R(m,s,w,D) - R(m - o_i, s - v, w, D - W_g)`
over the sites, which is not a concave function of `o_i`, so the mean does not control it without
a further step (item 6).

Computation [C], `~/scratch13/secondary_pointwise.py` on the box (not in the tree; it only
records a negative): replacing every `o_i` by the pointwise bound `B = ⌊(W - v(w-1))/w⌋ + v`
and searching `(m, s)` gives a surplus only for normalised weight `W/n ≥ 9.70` at `v = 1`. The
pointwise row alone therefore proves nothing in the range `[1.2026 n, 9.7 n]`.

## Audit of other lanes' Lean claims

(entries are added as modules land on `main`)

## Dead ends and cautions

- A direct proof of `HeavyGroupBound` from the ordinary mean-order estimate alone is not
  available: `scripts/probes/half_list_floors/secondary_continuous.py` (variance neglected,
  order to infinity) fails for `v = 1` at normalised weight below about 3.04 at agreement
  0.7025, and for `v = 2` it is marginal (passes at 0.7025, fails up to weight 4.0 at 0.70).
  The slack of a factor 200 in the group size `L` does not help, because the obstruction is the
  existence of the secondary equation, not the resultant count. [C]
