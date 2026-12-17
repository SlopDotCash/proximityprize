/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Partial summation of degree charges with a surviving factor

The scalar inequality applies separately to each additive degree coordinate.
The geometry, ranks, case enumeration and production MCA bound of
`docs/research/proximity-gap/pp26-eighth.md` are written/computational results;
this module does not assert that production theorem.
-/

set_option autoImplicit false

namespace ProximityGap.PrizeEighth

/-- Price disjoint deletions against nested entry bounds, reserving the same
survivor at each stage. Running maxima allow prices to change in either direction. -/
theorem three_round_partial_summation
    (c₀ c₁ c₂ r₀ r₁ r₂ e₀ e₁ e₂ s : ℚ)
    (hc₀ : 0 ≤ c₀) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (he₀ : r₀ + r₁ + r₂ + s ≤ e₀)
    (he₁ : r₁ + r₂ + s ≤ e₁) (he₂ : r₂ + s ≤ e₂) :
    c₀ * r₀ + c₁ * r₁ + c₂ * r₂ ≤
      c₀ * (e₀ - s) + (max c₀ c₁ - c₀) * (e₁ - s) +
        (max (max c₀ c₁) c₂ - max c₀ c₁) * (e₂ - s) := by
  have h₀ : 0 ≤ max c₀ c₁ - c₀ := sub_nonneg.mpr (le_max_left _ _)
  have h₁ : 0 ≤ max (max c₀ c₁) c₂ - max c₀ c₁ :=
    sub_nonneg.mpr (le_max_left _ _)
  have h₂ : 0 ≤ max c₀ c₁ - c₁ := sub_nonneg.mpr (le_max_right _ _)
  have h₃ : 0 ≤ max (max c₀ c₁) c₂ - c₂ := sub_nonneg.mpr (le_max_right _ _)
  have a := mul_nonneg h₂ hr₁
  have b := mul_nonneg h₃ hr₂
  have c := mul_nonneg hc₀ (sub_nonneg.mpr he₀)
  have d := mul_nonneg h₀ (sub_nonneg.mpr he₁)
  have e := mul_nonneg h₁ (sub_nonneg.mpr he₂)
  nlinarith

/-- If the first unit price dominates, all removals share a single allowance.
This is the important special case in the eighth-rate application. -/
theorem dominating_first_price
    (c₀ c₁ c₂ r₀ r₁ r₂ e s : ℚ)
    (hc₀ : 0 ≤ c₀) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (h₁ : c₁ ≤ c₀) (h₂ : c₂ ≤ c₀)
    (he : r₀ + r₁ + r₂ + s ≤ e) :
    c₀ * r₀ + c₁ * r₁ + c₂ * r₂ ≤ c₀ * (e - s) := by
  have a := mul_nonneg (sub_nonneg.mpr h₁) hr₁
  have b := mul_nonneg (sub_nonneg.mpr h₂) hr₂
  have c := mul_nonneg hc₀ (sub_nonneg.mpr he)
  nlinarith

/-- Exact affine-comparison numerators at the two adjacent agreement counts.
Their geometric interpretation is supplied by the written determinant proof. -/
theorem adjacent_numerator_signs :
    (0 : ℤ) < 1923119686400017426032872920271969 ∧
    (-527479851277910684445360841060831 : ℤ) < 0 := by norm_num

#print axioms three_round_partial_summation
#print axioms dominating_first_price
#print axioms adjacent_numerator_signs

end ProximityGap.PrizeEighth
