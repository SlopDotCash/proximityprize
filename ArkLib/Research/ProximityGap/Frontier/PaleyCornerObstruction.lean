/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# A rational obstruction to iterating the corner estimate (`paley-corner-obstruction.md`)

Standalone Mathlib-only formalization of the exact alternating edge-weight characterization for
the `2`-colored rational character obstruction, the valid-quadruple mean density
`N ^ 2 / (8 * (N - 1) ^ 2)`, and the modulus size check from
`docs/research/proximity-gap/paley-corner-obstruction.md`:

1. **`corner_alt_sum_iff_clean`:** for `N M a r b s : ℤ` with `1 ≤ N`, `8 * N ^ 2 < M`,
   `a r b s` in `[1, 2 * N]` with `a ≠ s`, `r ≠ b`, `r ≠ s`, `b ≠ s`, and any two-coloring
   `c : ℤ → Bool`, setting
   `w x y := if c x = c y then x * y else 0` and `alt := w a r + w b s - w a b - w r s`, proves:
   - `-M < alt ∧ alt < M`,
   - `alt = 0 ↔ c a = c s ∧ c r = c b ∧ c a ≠ c r`.
2. **`corner_quadruple_mean_density`:** over `ℚ`, for `N : ℚ` with `2 ≤ N`, proves
   `2 * (N / 2) ^ 4 / (N ^ 2 * (N - 1) ^ 2) = N ^ 2 / (8 * (N - 1) ^ 2)`.
3. **`corner_modulus_range_check`:** for `N : ℝ` with `64 ≤ N`, proves `8 * N ^ 2 ≤ N ^ 3` and
   `(8 * N ^ 2) ^ 2 ≤ N ^ 5` (so `M > 8 * N ^ 2` fits inside `[N ^ (5 / 2), N ^ (8 / 3)]`).

This file does NOT formalize the Chinese remainder theorem valuation realization over `ℚ`, the
character projector `P(z)`, the clean-corner four-edge event property, or
`scripts/probes/probe_paley_corner_obstruction.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.PaleyCornerObstruction

/-! ### 1. Exact vanishing characterization of the alternating weight sum -/

theorem corner_alt_sum_iff_clean (N M a r b s : ℤ) (c : ℤ → Bool)
    (hN : 1 ≤ N) (hM : 8 * N ^ 2 < M)
    (ha1 : 1 ≤ a) (ha2 : a ≤ 2 * N) (hr1 : 1 ≤ r) (hr2 : r ≤ 2 * N)
    (hb1 : 1 ≤ b) (hb2 : b ≤ 2 * N) (hs1 : 1 ≤ s) (hs2 : s ≤ 2 * N)
    (has : a ≠ s)
    (hrb : r ≠ b) (hrs : r ≠ s) (hbs : b ≠ s) :
    let w : ℤ → ℤ → ℤ := fun x y => if c x = c y then x * y else 0
    let alt : ℤ := w a r + w b s - w a b - w r s
    (-M < alt ∧ alt < M) ∧ (alt = 0 ↔ c a = c s ∧ c r = c b ∧ c a ≠ c r) := by
  dsimp only
  have har_ub : a * r ≤ 4 * N ^ 2 := by nlinarith
  have hbs_ub : b * s ≤ 4 * N ^ 2 := by nlinarith
  have hab_ub : a * b ≤ 4 * N ^ 2 := by nlinarith
  have hrs_ub : r * s ≤ 4 * N ^ 2 := by nlinarith
  have har_lb : 1 ≤ a * r := by nlinarith
  have hbs_lb : 1 ≤ b * s := by nlinarith
  have hab_lb : 1 ≤ a * b := by nlinarith
  have hrs_lb : 1 ≤ r * s := by nlinarith
  cases hca : c a <;> cases hcr : c r <;> cases hcb : c b <;> cases hcs : c s
  all_goals
    simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
      and_false, and_true, iff_false, not_true_eq_false,
      not_false_eq_true, ne_eq, add_zero, zero_add, sub_zero, zero_sub]
  -- f,f,f,f
  · refine ⟨⟨by nlinarith, by nlinarith⟩, fun hz => ?_⟩
    rcases mul_eq_zero.mp (show (a - s) * (r - b) = 0 by linarith) with h | h <;> omega
  -- f,f,f,t
  · refine ⟨⟨by nlinarith, by nlinarith⟩, fun hz => ?_⟩
    rcases mul_eq_zero.mp (show a * (r - b) = 0 by linarith) with h | h <;> omega
  -- f,f,t,f
  · refine ⟨⟨by nlinarith, by nlinarith⟩, fun hz => ?_⟩
    rcases mul_eq_zero.mp (show r * (a - s) = 0 by linarith) with h | h <;> omega
  -- f,f,t,t
  · exact ⟨⟨by nlinarith, by nlinarith⟩, fun hz => by nlinarith⟩
  -- f,t,f,f
  · refine ⟨⟨by nlinarith, by nlinarith⟩, fun hz => ?_⟩
    rcases mul_eq_zero.mp (show b * (s - a) = 0 by linarith) with h | h <;> omega
  -- f,t,f,t
  · exact ⟨⟨by nlinarith, by nlinarith⟩, fun hz => by nlinarith⟩
  -- f,t,t,f: CLEAN
  · exact ⟨by nlinarith, by nlinarith⟩
  -- f,t,t,t
  · refine ⟨⟨by nlinarith, by nlinarith⟩, fun hz => ?_⟩
    rcases mul_eq_zero.mp (show s * (b - r) = 0 by linarith) with h | h <;> omega
  -- t,f,f,f
  · refine ⟨⟨by nlinarith, by nlinarith⟩, fun hz => ?_⟩
    rcases mul_eq_zero.mp (show s * (b - r) = 0 by linarith) with h | h <;> omega
  -- t,f,f,t: CLEAN
  · exact ⟨by nlinarith, by nlinarith⟩
  -- t,f,t,f
  · exact ⟨⟨by nlinarith, by nlinarith⟩, fun hz => by nlinarith⟩
  -- t,f,t,t
  · refine ⟨⟨by nlinarith, by nlinarith⟩, fun hz => ?_⟩
    rcases mul_eq_zero.mp (show b * (s - a) = 0 by linarith) with h | h <;> omega
  -- t,t,f,f
  · exact ⟨⟨by nlinarith, by nlinarith⟩, fun hz => by nlinarith⟩
  -- t,t,f,t
  · refine ⟨⟨by nlinarith, by nlinarith⟩, fun hz => ?_⟩
    rcases mul_eq_zero.mp (show r * (a - s) = 0 by linarith) with h | h <;> omega
  -- t,t,t,f
  · refine ⟨⟨by nlinarith, by nlinarith⟩, fun hz => ?_⟩
    rcases mul_eq_zero.mp (show a * (r - b) = 0 by linarith) with h | h <;> omega
  -- t,t,t,t
  · refine ⟨⟨by nlinarith, by nlinarith⟩, fun hz => ?_⟩
    rcases mul_eq_zero.mp (show (a - s) * (r - b) = 0 by linarith) with h | h <;> omega

/-! ### 2. Valid-quadruple mean density -/

theorem corner_quadruple_mean_density (N : ℚ) (hN : 2 ≤ N) :
    2 * (N / 2) ^ 4 / (N ^ 2 * (N - 1) ^ 2) = N ^ 2 / (8 * (N - 1) ^ 2) := by
  have hN0 : N ≠ 0 := by linarith
  have hN1 : N - 1 ≠ 0 := by linarith
  field_simp [hN0, hN1]
  ring

/-! ### 3. Modulus range comparison -/

theorem corner_modulus_range_check (N : ℝ) (hN : 64 ≤ N) :
    8 * N ^ 2 ≤ N ^ 3 ∧ (8 * N ^ 2) ^ 2 ≤ N ^ 5 := by
  constructor
  · nlinarith
  · have h64 : (64 : ℝ) * N ^ 4 ≤ N * N ^ 4 :=
      mul_le_mul_of_nonneg_right hN (by positivity)
    linarith [show (8 * N ^ 2) ^ 2 = 64 * N ^ 4 by ring, show N * N ^ 4 = N ^ 5 by ring]

end ArkLib.Research.ProximityGap.Frontier.PaleyCornerObstruction
