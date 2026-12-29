/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/

import Mathlib.Tactic

set_option autoImplicit false

/-!
# Four-Coordinate Ternary Rank Test Equivalent to Paley Discrepancy

Exact determinant, modulo-3 singularity, and normalization identities from
`paley-four-site-rank.md`.
-/

namespace ArkLib.Research.ProximityGap.Frontier.PaleyFourSiteRank

/-- For `e ∈ {1, -1}` and `r, s ∈ {1, -1}`, the four-site integral determinant
`3 - 2 * (r + s + e * r * s)` equals `3 - 6 * e` when `r = s = e`, and
`3 + 2 * e` otherwise. -/
theorem four_site_det_cases {e r s : ℤ}
    (he : e = 1 ∨ e = -1) (hr : r = 1 ∨ r = -1) (hs : s = 1 ∨ s = -1) :
    3 - 2 * (r + s + e * r * s) = if r = e ∧ s = e then 3 - 6 * e else 3 + 2 * e := by
  rcases he with rfl | rfl <;> rcases hr with rfl | rfl <;> rcases hs with rfl | rfl <;> norm_num

/-- Modulo-3 singularity characterization: for `e, r, s ∈ {1, -1}`,
`3 ∣ (3 - 2 * (r + s + e * r * s))` iff `r = e ∧ s = e`. -/
theorem four_site_singular_mod_three_iff {e r s : ℤ}
    (he : e = 1 ∨ e = -1) (hr : r = 1 ∨ r = -1) (hs : s = 1 ∨ s = -1) :
    (3 : ℤ) ∣ (3 - 2 * (r + s + e * r * s)) ↔ r = e ∧ s = e := by
  rcases he with rfl | rfl <;> rcases hr with rfl | rfl <;> rcases hs with rfl | rfl <;> norm_num

/-- Repeated-vertex energy contribution identity for `A = B` (`a = b0 = c = n`):
`a * b0^2 + b0 * a^2 - a * b0 - 2 * c * (a + b0) + 3 * c = n * (n - 1) * (2 * n - 3)`. -/
theorem diagonal_energy_principal (n : ℤ) :
    n * n ^ 2 + n * n ^ 2 - n * n - 2 * n * (n + n) + 3 * n =
      n * (n - 1) * (2 * n - 3) := by
  ring

/-- The two determinant values at `p ≡ 1 (mod 4)` (`e = 1`) are `-3` and `5`;
at `p ≡ 3 (mod 4)` (`e = -1`) they are `9` and `1`. -/
theorem det_values_by_prime_mod_four :
    (3 : ℤ) - 6 * 1 = -3 ∧ (3 : ℤ) + 2 * 1 = 5 ∧
      (3 : ℤ) - 6 * (-1) = 9 ∧ (3 : ℤ) + 2 * (-1) = 1 := by
  norm_num

/-- Exact sum of the 24 cross-ratio transform character values:
`8 * (r + s + e * r * s)` equals `24 * e` when `r = s = e`, and `-8 * e`
otherwise. -/
theorem twenty_four_cross_ratio_sum {e r s : ℤ}
    (he : e = 1 ∨ e = -1) (hr : r = 1 ∨ r = -1) (hs : s = 1 ∨ s = -1) :
    8 * (r + s + e * r * s) = if r = e ∧ s = e then 24 * e else -8 * e := by
  rcases he with rfl | rfl <;> rcases hr with rfl | rfl <;> rcases hs with rfl | rfl <;> norm_num

end ArkLib.Research.ProximityGap.Frontier.PaleyFourSiteRank
