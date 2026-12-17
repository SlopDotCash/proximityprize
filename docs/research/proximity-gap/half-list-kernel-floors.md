# Half-rate list floors: the kernel-checked part of the hidden-derivative chain

The rate-1/2 list floors stand as follows. Lean checks 314,491,700 at the first prime and 314,491,713 at the second. The written proofs give 319,373,769 and 321,048,806. This note adds three things.

- Kernel checks of the first links of the written chain at the production parameters.
- A kernel-checked reduction of the floor 319,373,769, at both primes, to one hypothesis, `HeavyGroupBound`. The hypothesis bounds the list words on the irreducible factors of large weight. The written secondary interpolation proves a stronger form of it.
- A map of what is still missing.

No unconditional kernel-checked floor above 314,491,713 is obtained. [Lean module](../../../ArkLib/Research/ProximityGap/Frontier/HalfListKernelFloors.lean) · [Contact budget](../../../ArkLib/Research/ProximityGap/Frontier/HalfListContactBudget.lean) · [Scripts](../../../scripts/probes/half_list_floors/)

| Endpoint | Kernel-checked before | Kernel-checked now | Written |
|---|---:|---:|---:|
| P1 (budget 2³⁰) | 314,491,700 | 314,491,700 unconditional; 319,373,769 CONDITIONAL on `HeavyGroupBound` with groups ≤ 355,816,774 | 319,373,769 |
| P2 (budget 2³¹) | 314,491,713 | 314,491,713 unconditional; 319,373,769 CONDITIONAL on `HeavyGroupBound` with groups ≤ 713,730,715 | 321,048,806 |

## What Lean now checks

Notation: n = 2³⁰, w = 2²⁹ − 1 is the message degree bound, and V_D(s) is the space of X^a Y₀^b Y₁^c with c ≤ s and a + w b + (w − 1) c < D (`primeFirstOrderSpace`). "Agreements" means sites x with P(x) = y(x).

1. **Primary interpolation** (KERNEL-CHECKED, `exists_primary`, `primary_vanishes`). Suppose n · `exactRankD1` m s w D < `exactDimD1` w D s. Then some nonzero Q ∈ V_D(s) satisfies the order-m local constraints at every received point. Every P with deg P ≤ w and m·#agreements ≥ D satisfies Q(X, P, P′) = 0. This holds in every field: the exact local rank of `PrimeHDQuotientContact` is characteristic-free.
2. **Production primaries** (KERNEL-CHECKED, `first_prime_primary`, `second_prime_primary`). These hold on every field and every injective length-2³⁰ domain. `decide` checks the surpluses in seconds.
   - Order 15, derivative degree 3, agreement 754,368,056, i.e. 319,373,768 errors, which is 4,882,069 beyond Johnson. Surplus 159,773,982 (COMPUTED, `primary_surplus.py`).
   - Order 16, derivative degree 4, agreement 752,693,019, i.e. 321,048,805 errors. Surplus 193,275,615.
   - The exact rank equals the closed form C(r, h) of the notes: 404 and 550.
3. **Factor bookkeeping** (KERNEL-CHECKED, `card_le_of_factor_bounds`, `card_solutions_le_of_derivativeFree`). Every solution of Q solves an irreducible factor of Q. A derivative-free factor g has at most deg_{Y₀} g polynomial solutions. Factors of Q lie in V_D(s) (`mem_primeFirstOrderSpace_of_dvd`).
4. **Light factors** (KERNEL-CHECKED, `light_card_le`). Take a nonzero g with wdeg g − (w − 1) + c ≤ t, derivative degree v, and characteristic 0 or above max(w, v). At most v(v + 1)n/(2c) + deg_{Y₀} g polynomials of degree ≤ w with t agreements solve g. Proof outline:
   - Two solutions through (x, y(x)) with the same slope and a nonzero separant at x are equal. This is fixed-jet uniqueness, `eq_of_polynomialJet_eq_of_isLeftRegular`.
   - So such a site carries at most v solutions. Their slopes are roots of the nonzero restriction of g to the vertical line (`card_le_jetDegree_of_regular_site`).
   - Each solution has at most wdeg g − (w − 1) zeros of its separant, so it has at least c regular agreements (`regular_card_mul_le`).
   - Solutions whose separant vanishes identically solve the separant. The argument recurses down the derivative degree.
5. **Reduction** (KERNEL-CHECKED, `list_card_le_of_heavyGroupBound`). Assume the primary surplus, D ≤ m t and `HeavyGroupBound`(L). Then every list has at most 2⌊(D − 1)/w⌋ + s((s + 1)n/(2c) + 1 + L) words.
6. **The ordinary site-cost row** (KERNEL-CHECKED, `HalfListContactBudget`).
   - The chain rule L(∂g/∂Y₁) = ∂_Y L(g) − ∂_E L(g) holds for the local substitution X ↦ x + T, Y₀ ↦ y + TY + TE, Y₁ ↦ Y (`unscaledLocalSubstitution_separant`).
   - Hence order-k local constraints for g give order-(k − 1) constraints for its separant, over every commutative ring (`satisfiesLocalConstraints_separant`).
   - Summed over the agreement sites of a word with nonzero separant specialization, this gives ∑(k_i − 1) ≤ wdeg g − (w − 1) (`sum_contact_sub_one_le_natDegree`).
   - Over a group G it gives ∑_i occ_i (k_i − 1) ≤ |G|(wdeg g − (w − 1)) (`group_contact_budget`). This is the input of the ordinary estimate E[p(o − 1)] ≤ (wdeg g − w + 1)/n.
7. **Benchmark statements** (KERNEL-CHECKED reduction, CONDITIONAL floor, `first_prime_floor_of_heavyGroupBound`, `second_prime_floor_of_heavyGroupBound`). Take the order-15 chain, c = 1024 and L as in the table. If `HeavyGroupBound` holds for every received word, then `AtErrors` D arity 2²⁹ 319,373,768 ⌊P/2¹²⁸⌋ holds for every injective D and every arity. The step from interleaved to scalar lists is `InterleavedListProjection.prize_list_budget_iff`.

`HeavyGroupBound` w D s t c L concerns every irreducible g ∈ V_D(s) with positive derivative degree that is not light, i.e. wdeg g ≥ t + w − c. The weight threshold is about 1.2026 n. Each such g must carry at most L polynomials of degree ≤ w with t agreements. Two facts make the hypothesis follow from the written proof (WRITTEN PROOF).

- The written proof bounds every group on an irreducible positive-derivative factor by 600,000 over the algebraic closure ([cubic primary](half-list-cubic-primary.md), [joint occupancy](half-list-joint-occupancy.md)).
- An irreducible factor over the base field splits into at most s = 3 conjugate factors, so the bound over the base field is at most 1,800,000.
- The written argument uses only invariants of g (weight at most 15s, total degree at most 21, derivative degree at least 1), so it applies to every heavy irreducible g in V_D(s), not only to factors of the primary. The hypothesis also follows directly from the written list cap of 1,800,021, since every group is a sublist.

This is far below the allowed 355,816,774 and 713,730,715 (COMPUTED, `production_numbers.py`). The written second-prime floor 321,048,806 continues after its primary with a Darboux argument. That argument is not per factor: one linear factor carries about 2n sections. The reduction above does not cover it.

## Corrections to the audit's gap list

The three gaps below are the list in [grand-challenge-theory.md](grand-challenge-theory.md#the-benchmark-cells-n--230). The [list-half audit](audits/2026-11-28-list-half.md) itself records one gap, G1: the interpolation with the quotient count, the site-cost rows and the Darboux descent. Before this work only the interpolation engine of G1 was in Lean. The interleaved-to-scalar point was already noted in [the sixteenth-rate audit](audits/2026-11-28-list-sixteenth.md) (L1).

- **Interleaved to scalar** (gap closed). `ReedSolomon.Lambda_interleaved_le_ratFunc` in `ArkLib/Data/CodingTheory/ReedSolomon/Interleaved/AgreementBounds.lean` proves Λ(t-fold interleaved RS over F) ≤ Λ(RS over F(Z)) at every radius and width. At the benchmark budgets, `InterleavedListProjection.prize_list_budget_iff` gives the same-field equivalence.
- **Secondary interpolation with the quotient count** (already checked). `PrimeHDQuotientContact.exists_quotient_contact_interpolant` proves it with the exact rank C(r, h) − C(r − o, h − v) in every characteristic. Its input is the exact contact order of the factor at every site.
- **Multi-point resultant intersection** (multiplicity form checked). `PrimeHDResultant.sum_resOrdExact_le_natDegree_resultant` bounds the sum over distinct sites of the resultant valuations forced by the multiplicities. `DrdosResultantDescent.drdos_ld_list_bound_of_coprime_resultant` caps the common solutions of two equations with nonzero resultant.

## Why the floor is still conditional

**The combinatorial route** (COMPUTED). The fourth-moment criterion of `SupportDeficitMatrix` is used at its exact limit: t = 759,250,112 passes and 759,250,111 fails (`fourth_moment_limit.py`).

Its matrix relaxation is essentially tight. Take the point–line incidence graph of PG(2, q) and scale it by q^{−1/2}. The resulting matrix is symmetric, nonnegative and has zero diagonal, with entries q^{−1/2}. It satisfies the quadratic-form hypothesis with L = (q + 1)/√q. Its rank of I − D exceeds the allowed value by one. The criterion's two sides differ by the factor 2.03, 1.67, 1.58 and 1.46 at q = 7, 11, 13, 17 (`projective_plane_deficit.py`).

The criterion scales as m ≲ L⁴, and L grows linearly in the error excess. A constant-factor sharpening of this one criterion therefore moves the second-prime floor by at most a few errors (COMPUTED heuristic). The PG(2, q) matrices break the criterion's rank hypothesis by one and are not set systems, so this says nothing about other combinatorial bounds, such as linear-programming or Delsarte-type bounds for constant-weight codes.

**The algebraic route** (open). After items 1–7, only `HeavyGroupBound` remains. The written proof derives it from a secondary interpolation for each heavy factor g, whose two outer steps Lean already checks.

- A secondary equation not divisible by g. This is `exists_quotient_contact_interpolant`.
- A resultant bound on the common solutions.

Four inputs were named. Inputs (a) and (c) are now KERNEL-CHECKED in [`HalfListSecondaryStep`](../../../ArkLib/Research/ProximityGap/Frontier/HalfListSecondaryStep.lean) (2026-12-16), together with the secondary step they feed: `group_card_le_of_secondary_surplus` bounds the group of an irreducible factor by the resultant count as soon as the quotient-contact surplus inequality holds at the exact contact orders `contactOrderAt` of the factor. The basic rows of input (b) and their combination are KERNEL-CHECKED in [`HalfListOrderRows`](../../../ArkLib/Research/ProximityGap/Frontier/HalfListOrderRows.lean) (2026-12-17). The passage from the mean order to the surplus inequality, the refined rows for derivative degree 1 and input (d) remain.

- **(a) Exact contact orders** (KERNEL-CHECKED, `unscaledLocalSubstitution_injective`, `hasExactLocalContactOrder_contactOrderAt`, `satisfiesLocalConstraints_iff_le_contactOrderAt`). Over an integral domain the unscaled local substitution is injective, because the normalized substitution factors through it. Every nonzero equation therefore has a unique exact local contact order at every point, equal to the largest order of local constraints it satisfies there.
- **(b) Mean-order inequalities** (basic rows KERNEL-CHECKED, `contactOrderAt_le_of_irreducible`, `group_contact_budget`, `sum_occupancy_sq_le'`, `mean_contactOrder_le`). These are the site-cost rows. The basic ones are:
  - o_x ≤ deg_{Y₀} g + v ≤ wdeg g/w + v at every site;
  - the separant of g vanishes to order at least o_x − 1 at every hit (now KERNEL-CHECKED, item 6);
  - the occupancy second moment of the group.

  They combine into E o ≤ 1 + (wdeg g − w + 1)/t + (wdeg g/w + v)σ/(2s). Lean proves it in the form |G| t Σ_x (o_x − 1) ≤ n |G| (wdeg g − w + 1) + (K/2) n √(n(|G|² w + |G| n) − (|G| t)²) with K = deg_{Y₀} g + v − 1. This bounds the mean order only. The surplus hypothesis of `group_card_le_of_secondary_surplus` sums a function of the individual orders, so a convexity step is still needed between the two.
- **(c) Resultant bridge** (KERNEL-CHECKED, `contactEquiv`, `evalContact_toContact`, `natDegree_toContact`, `contactWDeg_toContact_le`, `card_common_solutions_le`). The ring isomorphism from `DifferentialPolynomial F 1` to the nested ring F[X][Y₀][Y₁] carries specialization, derivative degree and weighted degree. An irreducible g of derivative degree v ≥ 1 and an equation Q not divisible by g, of derivative degree at most s and weighted degree at most W, have at most (vW + s(wdeg g − v(w − 1)))/w common polynomial solutions.
- **(d) Certificates.** Finite comparisons over intervals of weights need closed forms for `exactRankD1` and `exactDimD1` at secondary orders in the thousands, where `decide` is too slow.

For derivative degree 1 the ordinary estimate in (b) does not suffice. Near Johnson it fails for normalised weight from the light threshold s + 1/2 up to about 3 (COMPUTED heuristic, `secondary_continuous.py`, variance neglected). That range needs the refined content, coefficient-derivative and plane-intersection rows of [the coefficient-derivatives note](half-list-coefficient-derivatives.md). The plane-intersection row needs (c) and the multiplicity sums above.

## What would finish the job

A kernel proof of `HeavyGroupBound` w (15·754,368,056) 3 754,368,056 1024 L for one L ≤ 355,816,774 would give the first-prime floor 319,373,769. It would need (a)–(d) above together with the refined rows for derivative degree 1. Any L ≤ 713,730,715 gives the same floor at the second prime. The needed group bound is about 200 times weaker than the written 1,800,000, so coarse constants suffice in every row. The derivative-degree-1 range of weights between about 1.2n and 3n is where the work lies.

For this method a modest step beyond 314,491,713 does not avoid the obstacle. The light/heavy split is set by the weight of the factor, not by the error count, and the beyond-Johnson primaries of the written chains have order 11 to 16, so they admit factors of maximal weight 7.77n at order 11, 10.54n at order 15 and 11.22n at order 16. Even at errors just beyond 314,491,713, a heavy factor of derivative degree 1 needs the same refined rows.

```sh
python3 scripts/probes/half_list_floors/primary_surplus.py
python3 scripts/probes/half_list_floors/production_numbers.py
python3 scripts/probes/half_list_floors/fourth_moment_limit.py
python3 scripts/probes/half_list_floors/projective_plane_deficit.py
python3 scripts/probes/half_list_floors/secondary_continuous.py
```
