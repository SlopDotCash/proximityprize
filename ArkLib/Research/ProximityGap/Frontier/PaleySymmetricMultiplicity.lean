/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/

import Mathlib.Tactic

set_option autoImplicit false

/-!
# A Limitation of Symmetric Multiplicity Tests

Core algebraic and determinant-budget inequalities from
`paley-symmetric-multiplicity.md`.
-/

namespace ArkLib.Research.ProximityGap.Frontier.PaleySymmetricMultiplicity

/-- Degree-level bound: for `c >= 0`, `j >= 1`, and `2 * c < j`, we have
`c <= (j - 1) / 2`, so `c < j / 2`. -/
theorem low_order_level_lt_half_j {c j : ℕ} (h : 2 * c < j) :
    c ≤ (j - 1) / 2 := by
  omega

/-- Zero-row multiplicity check for `2 * c = j`: if `sum_h >= c`, then
`p * c - sum_h <= p * c - c = j * ((p - 1) / 2)` for odd `p >= 1`. -/
theorem homogeneous_zero_row_budget {p c j sum_h : ℕ}
    (hp : p % 2 = 1) (hj : 2 * c = j) (hsum : c ≤ sum_h) :
    p * c - sum_h ≤ j * ((p - 1) / 2) := by
  have h1 : (p - 1) / 2 * 2 = p - 1 := by omega
  have h2 : j * ((p - 1) / 2) = c * (p - 1) := by
    calc
      j * ((p - 1) / 2) = 2 * c * ((p - 1) / 2) := by rw [← hj]
      _ = c * ((p - 1) / 2 * 2) := by ring
      _ = c * (p - 1) := by rw [h1]
  rw [h2]
  calc
    p * c - sum_h ≤ p * c - c := Nat.sub_le_sub_left hsum _
    _ = c * p - c * 1 := by ring
    _ = c * (p - 1) := (Nat.mul_sub_left_distrib c p 1).symm

/-- Total count of excluded layers: for `s + j - 2 * c` with `2 * c <= j`
and `s <= 2 * c`, we have `s + (j - 2 * c) <= j`. -/
theorem excluded_layers_at_most_j {s j c : ℕ}
    (h2c : 2 * c ≤ j) (hs : s ≤ 2 * c) :
    s + (j - 2 * c) ≤ j := by
  omega

/-- Case 1 determinant budget check: for `2 <= r <= alpha * sqrt a`,
`(3 / 4) * r^2 >= r + 1` holds whenever `r >= 2`. -/
theorem determinant_case_small_r {r : ℚ} (hr : 2 ≤ r) :
    r + 1 ≤ (3 / 4) * r ^ 2 := by
  nlinarith [sq_nonneg (r - 2)]

/-- Determinant budget comparison with `a - r = 2 * x >= 2`: for `r >= 2`,
`a - r >= 2` implies `r + 1 < a`. -/
theorem budget_slack_two_x {a r x : ℕ} (hx : 1 ≤ x) (heq : a - r = 2 * x) (hra : r ≤ a) :
    r + 1 < a := by
  omega

end ArkLib.Research.ProximityGap.Frontier.PaleySymmetricMultiplicity
