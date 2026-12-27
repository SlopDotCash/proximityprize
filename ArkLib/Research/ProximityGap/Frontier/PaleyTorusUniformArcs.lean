/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Uniform Paley discrepancy on arcs of a typical torus generator (`paley-torus-uniform-arcs.md`)

Standalone Mathlib-only formalization of the parameter-exponent inequalities, the sliding-window
length bound `s = H + L - 1 < 2 * H`, the moment-average exponent bounds, and the Euler
characteristic simplification `2 * (4 + B) - 2 * R = 8 + 2 * B - 2 * R` from
`docs/research/proximity-gap/paley-torus-uniform-arcs.md`:

1. **`torus_arc_param_exponents`:** for `ε δ : ℝ` and `r : ℕ` with `1 ≤ r` and
   `δ < ε / (4 * (r : ℝ))`, proves `-ε / 2 + 2 * (r : ℝ) * δ < 0` and
   `0 < ε / 2 - 2 * (r : ℝ) * δ`.
2. **`torus_avg_exponent`:** for `ε h : ℝ` and `r : ℕ` with `2 ≤ (r : ℝ) * ε` and `ε ≤ h`,
   proves `1 - ((r : ℝ) + 1) * h / 2 ≤ -ε / 2` and `-h / 2 ≤ -ε / 2`.
3. **`torus_window_count_bound`:** for `H L m : ℕ` with `1 ≤ L`, `L ≤ H`, `H ≤ m`, setting
   `s = H + L - 1`, proves `s < 2 * H`, `s < 2 * m`, and `2 * L ≤ 2 * H`.
4. **`torus_cover_euler_char`:** for `B R : ℤ` and `r : ℕ` with `2 ≤ r`, proves:
   - `2 * (4 + B) - 2 * R = 8 + 2 * B - 2 * R`,
   - `(r : ℤ) + 1 ≤ 2 * (r : ℤ)`,
   - `1 - (r : ℤ) < 0`.

This file does NOT formalize the double-cover resolution on `P(V) × P(V)`, Albanese triviality,
Deligne's Weil bounds, the sliding-window matrix compression, or
`scripts/probes/probe_paley_torus_uniform_arcs.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.PaleyTorusUniformArcs

/-! ### 1. Discrepancy exceptional-fraction exponent is strictly negative -/

theorem torus_arc_param_exponents (ε δ : ℝ) (r : ℕ)
    (hr : 1 ≤ r) (hδ : δ < ε / (4 * (r : ℝ))) :
    -ε / 2 + 2 * (r : ℝ) * δ < 0 ∧
    0 < ε / 2 - 2 * (r : ℝ) * δ := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hmul : 4 * (r : ℝ) * δ < ε := by
    have := (lt_div_iff₀ (by linarith : (0 : ℝ) < 4 * (r : ℝ))).mp hδ
    linarith
  exact ⟨by linarith, by linarith⟩

/-! ### 2. Averaged moment exponents when `r * ε ≥ 2` and `h ≥ ε` -/

theorem torus_avg_exponent (ε h : ℝ) (r : ℕ)
    (hrε : 2 ≤ (r : ℝ) * ε) (hh : ε ≤ h) :
    1 - ((r : ℝ) + 1) * h / 2 ≤ -ε / 2 ∧
    -h / 2 ≤ -ε / 2 := by
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hmul : (r : ℝ) * ε ≤ (r : ℝ) * h := mul_le_mul_of_nonneg_left hh hr0
  exact ⟨by linarith, by linarith⟩

/-! ### 3. Sliding-window start count bound `s = H + L - 1 < 2 * H` -/

theorem torus_window_count_bound (H L m : ℕ)
    (hL1 : 1 ≤ L) (hLH : L ≤ H) (hHm : H ≤ m) :
    let s : ℕ := H + L - 1
    s < 2 * H ∧ s < 2 * m ∧ 2 * L ≤ 2 * H := by
  dsimp only
  omega

/-! ### 4. Double-cover Euler characteristic and paired-walk exponent -/

theorem torus_cover_euler_char (B R : ℤ) (r : ℕ) (hr : 2 ≤ r) :
    2 * (4 + B) - 2 * R = 8 + 2 * B - 2 * R ∧
    (r : ℤ) + 1 ≤ 2 * (r : ℤ) ∧
    1 - (r : ℤ) < 0 := by
  refine ⟨by ring, by omega, by omega⟩

end ArkLib.Research.ProximityGap.Frontier.PaleyTorusUniformArcs
