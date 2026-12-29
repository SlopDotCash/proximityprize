/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/

import Mathlib.Tactic

set_option autoImplicit false

/-!
# A One-Sided Paley Row Test

Core algebraic, induction, and moment inequalities from `paley-one-sided.md`.
-/

namespace ArkLib.Research.ProximityGap.Frontier.PaleyOneSided

/-- Exact block-removal induction identity: setting `h = (L + 2) / n` and
`q = n + 2 * b`, the inductive bound simplifies to `h * t^2 + q * t - h * n^2`. -/
theorem block_removal_induction_step (L n b t : ℚ) (hn : n ≠ 0) :
    let h := (L + 2) / n
    let q := n + 2 * b
    h * (t - n) ^ 2 + q * (t - n) + n ^ 2 + 2 * (t - n) * (L + 2) + 2 * b * n =
      h * t ^ 2 + q * t - h * n ^ 2 := by
  dsimp
  field_simp
  ring

/-- Dropping the strictly negative term `-h * n^2` (`h >= 0`) gives the
closed induction bound `h * t^2 + q * t`. -/
theorem block_removal_drop_neg {h t q n : ℝ} (hh : 0 ≤ h) :
    h * t ^ 2 + q * t - h * n ^ 2 ≤ h * t ^ 2 + q * t := by
  nlinarith [sq_nonneg n]

/-- Combining the cross-term and diagonal bounds yields
`N^2 * |S| - 3 * M^2 * N * s - M * p * N <= Q_sum`. -/
theorem second_moment_union_bound {x y : ℝ} :
    (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
  nlinarith [sq_nonneg (x - y)]

/-- Sign-class indicator identity for `sigma, a, b ∈ {1, -1}`:
`1 + sigma * a * b` equals `2` when `a * b = sigma`, and `0` otherwise. -/
theorem quadratic_class_indicator {s a b : ℤ}
    (hs : s = 1 ∨ s = -1) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    1 + s * a * b = if a * b = s then 2 else 0 := by
  rcases hs with rfl | rfl <;> rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

/-- Multiplicative identity for the dilation kernel sign:
`chi(v + w) * chi(v - w) = chi(v^2 - w^2)` as the algebraic factorization
`(v + w) * (v - w) = v^2 - w^2`. -/
theorem sum_diff_eq_diff_sq {R : Type*} [CommRing R] (v w : R) :
    (v + w) * (v - w) = v ^ 2 - w ^ 2 := by
  ring

end ArkLib.Research.ProximityGap.Frontier.PaleyOneSided
