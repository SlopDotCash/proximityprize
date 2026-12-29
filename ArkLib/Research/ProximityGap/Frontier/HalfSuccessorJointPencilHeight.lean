/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/

import Mathlib.Tactic

set_option autoImplicit false

/-!
# Indecomposability of Paired Half-Successor Pencils

Exact genus, height-contradiction, and quotient-degree-gap arithmetic from
`half-successor-joint-pencil-height.md` at `D = 2^28 - 1 = 268435455`.
-/

namespace ArkLib.Research.ProximityGap.Frontier.HalfSuccessorJointPencilHeight

/-- Maximum fiber genus, singular-fiber count, excluded-point count, and
source cover genus for outer degrees `a, b ∈ {3, 5}`. -/
theorem genus_and_singular_bounds :
    (5 - 1) * (5 - 1) = (16 : ℕ) ∧
      2 + (2 * 5 - 2) * (2 * 5 - 2) = (66 : ℕ) ∧
      2 * 66 + 1 = (133 : ℕ) ∧
      6 * 16 - 3 = (93 : ℕ) := by
  norm_num

/-- Szpiro upper bound on `H / d`: `(16 / 3) * H <= 4 * 93 * 92 * 131 * d`
forces `H / d <= 840627`. -/
theorem szpiro_height_upper_bound :
    (3 * (4 * 93 * 92 * 131) : ℕ) / 16 = 840627 := by
  norm_num

/-- Adjunction lower bound on `H / d`: at `D = 2^28 - 1`,
`2 * (D / 3) - 133 = 178956837`, which strictly exceeds `840627`. -/
theorem adjunction_contradiction :
    let D : ℕ := 2 ^ 28 - 1
    2 * (D / 3) - 133 = 178956837 ∧ 840627 < 178956837 := by
  norm_num

/-- Quantitative quotient-degree gap inequality for all three outer-degree
pairs `(3, 3)`, `(3, 5)`, and `(5, 5)`: checking exact lower bounds
`31457`, `4959`, and `761` at `D = 2^28 - 1`. -/
theorem quotient_degree_gaps :
    let D : ℕ := 2 ^ 28 - 1
    let g33 := 6 * ((3 - 1) * (3 - 1)) - 3
    let c33 := 3 * g33 * (g33 - 1) / 4
    let L33 := 2 + (2 * 3 - 2) * (2 * 3 - 2)
    let g35 := 6 * ((3 - 1) * (5 - 1)) - 3
    let c35 := 3 * g35 * (g35 - 1) / 4
    let L35 := 2 + (2 * 3 - 2) * (2 * 5 - 2)
    let g55 := 6 * ((5 - 1) * (5 - 1)) - 3
    let c55 := 3 * g55 * (g55 - 1) / 4
    let L55 := 2 + (2 * 5 - 2) * (2 * 5 - 2)
    ((1 * (D / 3) + 3 * (D / 5) + c35 + 1) > ((c35 + 1) * L35 + 1) * 4958 ∧
      (1 * (D / 3) + 1 * (D / 3) + c33 + 1) > ((c33 + 1) * L33 + 1) * 31456) ∧
      (3 * (D / 5) + 3 * (D / 5) + c55 + 1) > ((c55 + 1) * L55 + 1) * 760 := by
  norm_num

/-- For `a ∈ {3, 5}`, `(a - 2) / a >= 1 / 3`. -/
theorem outer_degree_factor_ge_third {a : ℚ} (ha : a = 3 ∨ a = 5) :
    (1 : ℚ) / 3 ≤ (a - 2) / a := by
  rcases ha with rfl | rfl <;> norm_num

end ArkLib.Research.ProximityGap.Frontier.HalfSuccessorJointPencilHeight
