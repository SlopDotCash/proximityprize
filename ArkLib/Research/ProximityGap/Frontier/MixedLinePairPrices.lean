/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-!
# Mixed three/four-line accounting on 32 sites

Only the finite summation and integer endpoint are formalized here.
The plane geometry and exhaustive local certificate are documented in
`docs/research/proximity-gap/mixed-line-pair-prices.md`.
-/

set_option autoImplicit false
namespace ProximityGap.MixedLinePairPrices

/-- Summing a pointwise price over the 32 sites. -/
theorem point_price_sum (cost : Fin 32 → ℚ)
    (h : ∀ i, cost i ≤ 2219196609) :
    ∑ i, cost i ≤ 71014291488 := by
  calc
    ∑ i, cost i ≤ ∑ _i : Fin 32, (2219196609 : ℚ) :=
      Finset.sum_le_sum (fun i _hi => h i)
    _ = 71014291488 := by norm_num

/-- Integer rounding of the exact rational bound 47192083 / 73105. -/
theorem five_hits_of_mixed_charges (M : ℕ)
    (charge : 474890080 * M ≤ 306559771168) : M ≤ 645 := by
  omega

/-- The only possible closed-component sizes cannot pay the point deficits.
The geometric reduction to this statement is written in the companion note. -/
theorem closed_components_impossible (U A B C D : ℕ)
    (uncovered : U ≤ 2)
    (partition : U + 12 * A + 13 * B + 14 * C + 16 * D = 32)
    (deficit : 2946311 * U + 4138768 * D ≤ 5938176) : False := by
  have hA : A ≤ 2 := by omega
  have hB : B ≤ 2 := by omega
  have hC : C ≤ 2 := by omega
  have hD : D ≤ 2 := by omega
  interval_cases A <;> interval_cases B <;> interval_cases C <;>
    interval_cases D <;> omega

#print axioms closed_components_impossible
#print axioms point_price_sum
#print axioms five_hits_of_mixed_charges
end ProximityGap.MixedLinePairPrices
