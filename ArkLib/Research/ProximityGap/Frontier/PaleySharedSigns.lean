/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Shared-row signs rule out independently chosen plants (`paley-shared-signs.md`)

Standalone Mathlib-only formalization of the shared-row factorization `W(x, y) = f(x) f(y)`, the
shift-smoothing perturbation bound `2 * H / N`, the bounded-differences sensitivity `2 / M`, and
the exponent inequalities from `docs/research/proximity-gap/paley-shared-signs.md`:

1. **`shared_row_factorization`:** for any type `α`, subset `U : Set α`, reference
   `v ∈ U`, and matrix `W : α → α → ℝ` satisfying `W x y * W y w = W x w` and `W x y = W y x`
   on `U`, proves `W x y = W x v * W y v` for all `x y ∈ U`.
2. **`shift_smoothing_perturbation`:** for `1 ≤ N`, `H : ℕ`, `mu : ℝ`, and `0 ≤ a, b ≤ 1`,
   proves `|(((N - H : ℕ) : ℝ) * mu + H * a) / N - (((N - H : ℕ) : ℝ) * mu + H * b) / N| ≤ 2*H/N`.
3. **`bounded_diff_sensitivity`:** for `1 ≤ M`, proves `(2 * (M : ℚ)) / (M : ℚ) ^ 2 = 2 / M`.
4. **`shared_signs_exponent_checks`:** for `0 < β ≤ 1 / 8`, verifies:
   - `-1 / 2 + β / 2 < -β / 4`,
   - `β / 8 < β / 6`,
   - `(1 - β / 4) + β - 2 * (β / 8) = 1 + β / 2` and `1 < 1 + β / 2`.

This file does NOT formalize McDiarmid's bounded-differences inequality itself, the fourth-trace
operator-norm inequality, the local conditioning probability `1 - o(1)`, or
`scripts/probes/probe_paley_shared_signs.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.PaleySharedSigns

/-! ### 1. Shared-row factorization `W(x, y) = f(x) * f(y)` -/

theorem shared_row_factorization {α : Type*} (U : Set α) (v : α) (hv : v ∈ U)
    (W : α → α → ℝ)
    (hcocycle : ∀ x ∈ U, ∀ y ∈ U, ∀ w ∈ U, W x y * W y w = W x w)
    (hsym : ∀ x ∈ U, ∀ y ∈ U, W x y = W y x) :
    ∀ x ∈ U, ∀ y ∈ U, W x y = W x v * W y v := by
  intro x hx y hy
  rw [hsym y hy v hv]
  exact (hcocycle x hx v hv y hy).symm

/-! ### 2. Shift-smoothing boundary perturbation and bounded-difference sensitivity -/

theorem shift_smoothing_perturbation (H N : ℕ) (hN : 1 ≤ N)
    (mu a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    |(((N - H : ℕ) : ℝ) * mu + (H : ℝ) * a) / (N : ℝ) -
      (((N - H : ℕ) : ℝ) * mu + (H : ℝ) * b) / (N : ℝ)| ≤ 2 * (H : ℝ) / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hdiff : (((N - H : ℕ) : ℝ) * mu + (H : ℝ) * a) / (N : ℝ) -
      (((N - H : ℕ) : ℝ) * mu + (H : ℝ) * b) / (N : ℝ) = (H : ℝ) * (a - b) / (N : ℝ) := by
    ring
  rw [hdiff, abs_div, abs_of_pos hNpos, abs_mul, abs_of_nonneg (Nat.cast_nonneg H)]
  have hab : |a - b| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hmul := mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg H)
  exact div_le_div_of_nonneg_right (by linarith) hNpos.le

theorem bounded_diff_sensitivity (M : ℕ) (hM : 1 ≤ M) :
    (2 * (M : ℚ)) / (M : ℚ) ^ 2 = 2 / (M : ℚ) := by
  have hpos : (M : ℚ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  field_simp [hpos]

/-! ### 3. Exponent comparison checks for `0 < β ≤ 1 / 8` -/

theorem shared_signs_exponent_checks (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 8) :
    (-1 / 2 + β / 2 < -β / 4) ∧
    (β / 8 < β / 6) ∧
    ((1 - β / 4) + β - 2 * (β / 8) = 1 + β / 2) ∧
    (1 < 1 + β / 2) := by
  refine ⟨by linarith, by linarith, by ring, by linarith⟩

end ArkLib.Research.ProximityGap.Frontier.PaleySharedSigns
