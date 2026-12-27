/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# CubicGraphs

Standalone arithmetic and extremal bounds from `cubic-graphs.md`.
All statements are proved directly over `Nat` and `Int` without extra imports.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.CubicGraphs

/-- Population pair-count floor `15 * C(4, 2) + C(3, 2) = 93` and total `15 * 4 + 3 = 63`. -/
theorem population_floor_counts :
    15 * 4 + 3 = 63 ∧ 15 * Nat.choose 4 2 + Nat.choose 3 2 = 93 := by
  decide

/-- Nonedge base pair count `2 * C(9, 2) = 72`, so `93 <= 72 + e` gives `21 <= e`. -/
theorem edge_lower_bound (e : ℕ) (h : 93 ≤ 2 * Nat.choose 9 2 + e) : 21 ≤ e := by
  have hbase : 2 * Nat.choose 9 2 = 72 := by decide
  omega

/-- Cauchy-Schwarz edge upper bound: `4 * e ^ 2 <= 99 * e` and `0 < e` imply `e <= 24`. -/
theorem edge_upper_bound (e : ℕ) (he : 0 < e) (h : 4 * e ^ 2 ≤ 99 * e) : e ≤ 24 := by
  have h1 : 4 * e ≤ 99 := by
    nlinarith
  omega

/-- Combining the lower and upper edge bounds gives `21 <= e <= 24`. -/
theorem edge_range (e : ℕ) (hlo : 93 ≤ 2 * Nat.choose 9 2 + e)
    (hhi : 4 * e ^ 2 ≤ 99 * e) : 21 ≤ e ∧ e ≤ 24 := by
  have h1 : 21 ≤ e := edge_lower_bound e hlo
  have h2 : e ≤ 24 := edge_upper_bound e (by omega) hhi
  exact ⟨h1, h2⟩

/-- Degree sum at `e = 21`: `2 * e = 42 = 3 * 4 + 6 * 5` for three degree-4 and six degree-5
vertices. -/
theorem degree_sum_at_21 : 3 * 4 + 6 * 5 = 2 * 21 ∧ 3 + 6 = 9 := by
  norm_num

/-- Moving one unit from population `a` to `b` with `b + 2 <= a` strictly lowers
`C(a, 2) + C(b, 2)` by `a - b - 1 >= 1`. -/
theorem pair_count_smoothing (a b : ℕ) (h : b + 2 ≤ a) :
    (a - 1) * (a - 2) / 2 + (b + 1) * b / 2 < a * (a - 1) / 2 + b * (b - 1) / 2 := by
  have ha : 2 ≤ a := by omega
  have hstep : 2 * ((a - 1) * (a - 2) / 2 + (b + 1) * b / 2)
      = (a - 1) * (a - 2) + (b + 1) * b := by
    have h1 : 2 ∣ (a - 1) * (a - 2) := Nat.even_mul_pred_self (a - 1) |>.two_dvd
    have h2 : 2 ∣ (b + 1) * b := Nat.even_mul_pred_self (b + 1) |>.two_dvd
    omega
  have hstep2 : 2 * (a * (a - 1) / 2 + b * (b - 1) / 2)
      = a * (a - 1) + b * (b - 1) := by
    have h1 : 2 ∣ a * (a - 1) := Nat.even_mul_pred_self a |>.two_dvd
    have h2 : 2 ∣ b * (b - 1) := Nat.even_mul_pred_self b |>.two_dvd
    omega
  have hlt : (a - 1) * (a - 2) + (b + 1) * b < a * (a - 1) + b * (b - 1) := by
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · zify [ha, (by omega : 1 ≤ a)]
      nlinarith
    · zify [ha, (by omega : 1 ≤ a), hb]
      nlinarith
  omega

/-- For a diamond with `hC + hD <= 3` and `hC <= hD`, if `hD <= 2` then `hC <= 1`. -/
theorem diamond_core_hits (hC hD : ℕ) (hsum : hC + hD ≤ 3) (hord : hC ≤ hD) :
    hC ≤ 1 ∧ hD ≤ 3 := by
  omega

/-- Pigeonhole step in the `K_{4,4}` exclusion: partitioning 5 neighbors into two parts puts
at least 3 neighbors in one part. -/
theorem five_neighbors_pigeonhole (p q : ℕ) (hpq : p + q = 5) : 3 ≤ p ∨ 3 ≤ q := by
  omega

end ArkLib.Research.ProximityGap.Frontier.CubicGraphs
