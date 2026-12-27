/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# RateHalfEightFiberCeiling

Standalone arithmetic and exact-allocation checks from `rate-half-eight-fiber-ceiling.md`.
All statements are proved directly over `Nat` and `Rat` without extra imports.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.RateHalfEightFiberCeiling

/-- Production length check: `335,544,321 / 2^30 = 5 / 16 + 1 / 2^30`. -/
theorem delta_star_fraction :
    (335544321 : ℚ) / 2 ^ 30 = 5 / 16 + 1 / 2 ^ 30 := by
  norm_num

/-- Improvement over the three-polynomial construction: `22,369,620` Hamming steps. -/
theorem improvement_over_three_poly :
    335544321 + 22369620 = 357913941 := by
  norm_num

/-- Degree bound for the four codeword pairs: `1 + (s - 2) + 3 * s = 4 * s - 1 = k - 1`
for every `s >= 2`. -/
theorem codeword_degree_bound (s : ℕ) (hs : 2 ≤ s) :
    1 + (s - 2) + 3 * s = 4 * s - 1 := by
  omega

/-- Distinct bad-scalar count for `n = 8 * s` with even `s >= 4`:
`n - (s - 2) - s / 2 + 3 * (s / 2) = n + 2`. -/
theorem bad_scalar_count (s : ℕ) (hs : 4 ≤ s) (heven : s % 2 = 0) :
    8 * s - (s - 2) - s / 2 + 3 * (s / 2) = 8 * s + 2 := by
  omega

/-- Error count identity: `n - (11 * s / 2 - 1) = 5 * s / 2 + 1` for even `s >= 4`. -/
theorem error_count_identity (s : ℕ) (hs : 4 ≤ s) (heven : s % 2 = 0) :
    8 * s - (11 * s / 2 - 1) = 5 * s / 2 + 1 := by
  omega

/-- Integer bound for the eight-fiber allocation table:
fiber contributions sum to `3 + 3 + 5 + 7 + 3 + 5 + 5 + 7 = 38`. -/
theorem fiber_weight_sum :
    3 + 3 + 5 + 7 + 3 + 5 + 5 + 7 = 38 := by
  norm_num

/-- Contradiction step in the allocation bound: if `2 * E + L - 3 * R <= 38 * s`,
`L >= 8 * s + 1`, and `R <= s - 2` (with `s >= 2`), then `3 * (11 * s / 2 - 1) > E`. -/
theorem allocation_bound_contradiction (s E L R : ℕ) (hs : 2 ≤ s) (heven : s % 2 = 0)
    (h1 : 2 * E + L ≤ 38 * s + 3 * R) (hL : 8 * s + 1 ≤ L) (hR : R ≤ s - 2) :
    E < 3 * (11 * s / 2 - 1) := by
  omega

end ArkLib.Research.ProximityGap.Frontier.RateHalfEightFiberCeiling
