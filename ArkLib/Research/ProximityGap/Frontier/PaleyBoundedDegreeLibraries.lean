/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Uniformity over all number fields of bounded degree (`paley-bounded-degree-libraries.md`)

Standalone Mathlib-only formalization of the coefficient-grid collision bound for separating
embeddings, the uniform grid exponent cap `h / (2 * (h - 2)) ≤ 3 / 4`, the discriminant
log-envelope linearity, and the exceptional-bound parameter window from
`docs/research/proximity-gap/paley-bounded-degree-libraries.md`:

1. **`embedding_grid_has_avoiding_point`:** for `d : ℕ` with `2 ≤ d`, setting
   `M = Nat.choose d 2`, proves `M * (M + 1) ^ (M - 1) < (M + 1) ^ M` (so `M` proper hyperplanes,
   each covering at most a `1 / (M + 1)` fraction of `{0, ..., M} ^ M`, cannot cover the grid).
2. **`sextic_grid_exponent_cap`:** for `h : ℕ` with `6 ≤ h`, proves
   `(h : ℚ) / (2 * ((h : ℚ) - 2)) ≤ 3 / 4` (with equality at `h = 6`).
3. **`bounded_degree_L_constants`:** for `k : ℕ` with `2 ≤ k`, checks `12 * k < 24 * k - 20`
   (comparing the twist exponent `L_k = 12 * k` against the older `24 * k - 20`), and `12 * 1 = 12`.
4. **`bounded_degree_param_window`:** for `δ ε α : ℝ` and `k : ℕ` with `1 ≤ k`,
   `4 * δ < ε`, `ε ≤ 1 / 2`, and `α < 1 / 2`, proves `δ < 1 / 8`, `1 / 2 + α < 1`, and
   `12 * (k : ℝ) * δ < 3 * (k : ℝ) * ε`.

This file does NOT formalize Viehweg's addition theorem, Weil restrictions, the weak
Bombieri-Lang / Abramovich fibered power cut, discriminant bounds via Hadamard's inequality, or the
Dedekind zero prime ideal estimate.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.PaleyBoundedDegreeLibraries

/-! ### 1. Hyperplane avoidance on the coefficient grid `{0, ..., M}^M` -/

theorem embedding_grid_has_avoiding_point (d : ℕ) (hd : 2 ≤ d) :
    let M : ℕ := Nat.choose d 2
    1 ≤ M ∧ M * (M + 1) ^ (M - 1) < (M + 1) ^ M := by
  dsimp only
  set M : ℕ := Nat.choose d 2
  have hM1 : 1 ≤ M := by
    have : 2 * M = d * (d - 1) := by
      rw [show M = d.choose 2 from rfl, Nat.choose_two_right]
      have hev : Even (d * (d - 1)) := Nat.even_mul_pred_self d
      rcases hev with ⟨t, ht⟩
      omega
    have hge2 : 2 ≤ d * (d - 1) := by
      have : 1 ≤ d - 1 := by omega
      nlinarith
    omega
  refine ⟨hM1, ?_⟩
  have hpow : (M + 1) ^ M = (M + 1) * (M + 1) ^ (M - 1) := by
    conv_lhs => rw [show (M + 1) ^ M = (M + 1) ^ ((M - 1) + 1) by congr 1; omega, pow_succ']
  rw [hpow]
  exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))

/-! ### 2. Grid exponent ratio cap for even degrees `h ≥ 6` -/

theorem sextic_grid_exponent_cap (h : ℕ) (hh : 6 ≤ h) :
    (h : ℚ) / (2 * ((h : ℚ) - 2)) ≤ 3 / 4 ∧
    ((6 : ℚ) / (2 * (6 - 2)) = 3 / 4) := by
  constructor
  · have hq : (6 : ℚ) ≤ (h : ℚ) := by exact_mod_cast hh
    have hpos : (0 : ℚ) < 2 * ((h : ℚ) - 2) := by linarith
    rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℚ) < 4)]
    linarith
  · norm_num

/-! ### 3. Comparison of `L_k = 12k` with `24k - 20` -/

theorem bounded_degree_L_constants (k : ℕ) (hk : 2 ≤ k) :
    12 * 1 = 12 ∧ 12 * k < 24 * k - 20 := by
  omega

/-! ### 4. Parameter window for the exceptional bound -/

theorem bounded_degree_param_window (δ ε α : ℝ) (k : ℕ)
    (hk : 1 ≤ k) (hδε : 4 * δ < ε) (hε : ε ≤ 1 / 2) (hα1 : α < 1 / 2) :
    δ < 1 / 8 ∧ 1 / 2 + α < 1 ∧ 12 * (k : ℝ) * δ < 3 * (k : ℝ) * ε := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  refine ⟨by linarith, by linarith, ?_⟩
  nlinarith

end ArkLib.Research.ProximityGap.Frontier.PaleyBoundedDegreeLibraries
