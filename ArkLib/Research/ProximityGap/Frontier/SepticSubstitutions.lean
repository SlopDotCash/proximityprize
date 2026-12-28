/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# SepticSubstitutions

Standalone arithmetic and degree-obstruction bounds from `septic-substitutions.md`.
All statements are proved directly over `Nat` without extra imports.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.SepticSubstitutions

/-- Production parameter `s = 2^26`, `n = 16 * s = 2^30`, `k = 8 * s = 2^29`,
and error count `e = 11 * s / 2 - 1 = 369,098,751`. -/
def s : ℕ := 2 ^ 26
def n : ℕ := 16 * s

theorem error_count_value :
    11 * s / 2 - 1 = 369098751 ∧ 11 * s / 2 = 369098752 := by
  decide

/-- First price inequality forces `d < s` whenever
`126 * s <= 6 * (16 * s) + 6 * f + 3 * (16 * s - 2 - 8 * d)` with `f <= d`
and `8 * d <= 16 * s - 2`. -/
theorem first_price_degree_cap (s d f : ℕ) (hs : 1 ≤ s) (hf : f ≤ d)
    (h1 : 126 * s ≤ 6 * (16 * s) + 6 * f + 3 * (16 * s - 2 - 8 * d))
    (h2 : 8 * d ≤ 16 * s - 2) : d < s := by
  omega

/-- Second price inequality forces `14 * s + 10 <= 18 * f` (and in particular `s < 2 * f`)
whenever `126 * s <= 2 * n + 58 * f + 5 * (16 * s - 2 - 8 * d)` with `f <= d`. -/
theorem second_price_fiber_lower (s d f : ℕ) (hs : 1 ≤ s) (hf : f ≤ d)
    (h1 : 126 * s ≤ 2 * (16 * s) + 58 * f + 5 * (16 * s - 2 - 8 * d))
    (h2 : 8 * d ≤ 16 * s - 2) :
    14 * s + 10 ≤ 18 * f ∧ s < 2 * f := by
  omega

/-- Exact lower bound on the substitution degree `f` at `s = 2^26`:
`ceil((14 * s + 10) / 18) = 52,195,784`, and `s - 1 = 67,108,863`. -/
theorem degree_interval_values :
    (14 * s + 10 + 17) / 18 = 52195784 ∧ s - 1 = 67108863 := by
  decide

/-- Collinearity quadratic lower bound: `4 * l - 10 <= l * (l - 1) / 2` for every `l : Nat`. -/
theorem choose_two_ge_linear (l : ℕ) :
    4 * l ≤ l * (l - 1) / 2 + 10 := by
  have hd : 2 ∣ l * (l - 1) := Nat.even_mul_pred_self l |>.two_dvd
  have hmul : 2 * (l * (l - 1) / 2) = l * (l - 1) := Nat.mul_div_cancel' hd
  have hsq : 8 * l ≤ l * (l - 1) + 20 := by
    by_cases hl : l ≤ 5
    · interval_cases l <;> norm_num
    · have : 6 ≤ l := by omega
      have h1 : 1 ≤ l := by omega
      zify [h1]
      nlinarith
  omega

end ArkLib.Research.ProximityGap.Frontier.SepticSubstitutions
