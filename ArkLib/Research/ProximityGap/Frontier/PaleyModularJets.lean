/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# PaleyModularJets

Standalone degree-bound and Wronskian-order checks from `paley-modular-jets.md`.
All statements are proved directly over `Nat` without extra imports.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.PaleyModularJets

/-- Parameter inequalities for the Wronskian-order contradiction:
with `R = L * s^2 + 2 * s^3` and `M = 2 * R^2 + R * L`,
`M - r + 1 > r * (L - 1) + 2 * r * (r - 1)` for every `1 <= r <= R` and `1 <= L`. -/
theorem wronskian_order_margin (r R L : ℕ) (hr1 : 1 ≤ r) (hrR : r ≤ R) (hL : 1 ≤ L) :
    r * (L - 1) + 2 * r * (r - 1) < 2 * R ^ 2 + R * L - r + 1 := by
  have h1 : r * (L - 1) + r ≤ R * L := by
    have : r * (L - 1) + r = r * L := by
      zify [hL]; ring
    rw [this]
    exact Nat.mul_le_mul_right L hrR
  have h2 : 2 * r * (r - 1) ≤ 2 * R ^ 2 := by
    have : r * (r - 1) ≤ R * R := Nat.mul_le_mul hrR (by omega)
    nlinarith
  omega

/-- Degree bound for the cubic difference with two or more corrections:
when `M <= d / 2` (i.e., `2 * M <= d`) and `1 <= M`,
`d + 2 * (M - 1) < 2 * d`. -/
theorem two_correction_degree_below_2d (d M : ℕ) (hM : 1 ≤ M) (hd : 2 * M ≤ d) :
    d + 2 * (M - 1) < 2 * d := by
  omega

/-- Pole-order separation check: with `r <= R`, `M = 2 * R^2 + R * L`, and `2 * M <= d`,
`4 * r * (r - 1) < d`. -/
theorem wronskian_quotient_order_pos (r R L d : ℕ) (hrR : r ≤ R)
    (hd : 2 * (2 * R ^ 2 + R * L) ≤ d) :
    4 * r * (r - 1) < d ∨ r = 0 := by
  by_cases h0 : r = 0
  · exact Or.inr h0
  · left
    have h1 : r * (r - 1) < R ^ 2 := by
      have : r - 1 < R := by omega
      nlinarith
    nlinarith

/-- Branch-test count bound: for `s >= 1`, `L >= 1`, and `R = L * s^2 + 2 * s^3`,
`2 * s^3 < R`. -/
theorem branch_count_lt_R (s L : ℕ) (hs : 1 ≤ s) (hL : 1 ≤ L) :
    2 * s ^ 3 < L * s ^ 2 + 2 * s ^ 3 := by
  have : 0 < L * s ^ 2 := Nat.mul_pos (by omega) (by positivity)
  omega

/-- Small probe difference check: for `A = {0,1,2,3}` and `B = {10,11,12,13}`,
the rectangle size is `|A| * |B| = 16`. -/
theorem probe_rectangle_size : 4 * 4 = 16 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.PaleyModularJets
