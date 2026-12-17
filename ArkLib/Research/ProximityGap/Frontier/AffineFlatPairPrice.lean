/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Integer accounting for the five-agreement plane bound

The geometric partition prices and incidence estimates are proved in
`docs/research/proximity-gap/affine-flat-pair-prices.md`. This file verifies
only their final numerical implication; it does not assume or claim a new
formal geometric theorem.
-/

set_option autoImplicit false

namespace ProximityGap.AffineFlatPairPrice

/-- Final summation, with the two integer tangent bounds for line degrees. -/
theorem five_hits (M L H E : ℕ)
    (cover : 4 * L ≤ H + 32)
    (degree_two : 8 * L ≤ E + 96)
    (degree_three : 12 * L ≤ E + 192)
    (charge : 39648 * M + 64981 * H + 1218 * E ≤
      24165120 + 272160 * L) :
    M ≤ 666 := by
  by_cases h : L ≤ 24 <;> omega

/-- The rigid component cases after the geometric near-equality argument.
For a positive number of twelve-site components the ordinary-line pencils
pay 87696 each. With no such component, every non-core plane pays 9072. -/
theorem rigid_five_hits (M A : ℕ) (components : A ≤ 2)
    (charge : 39648 * M + (if A = 0 then 9072 * (M - 224) else 87696 * A) ≤
      26342400 + 29568 * A) :
    M ≤ 662 := by
  by_cases h : A = 0
  · simp only [h, if_true] at charge
    omega
  · simp only [h, if_false] at charge
    omega

#print axioms five_hits
#print axioms rigid_five_hits

end ProximityGap.AffineFlatPairPrice
