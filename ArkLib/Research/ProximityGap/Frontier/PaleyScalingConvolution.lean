/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# PaleyScalingConvolution

Standalone exponent and recurrence checks from `paley-scaling-convolution.md`.
All statements are proved directly over `Nat` and `Rat` without extra imports.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.PaleyScalingConvolution

/-- Convolution-order recurrence `k_0 = 1`, `k_{j+1} = 6 * (k_j + 1)` gives
`k_1 = 12`, `k_2 = 78`, `k_3 = 474`. -/
def kSeq : ℕ → ℕ
  | 0 => 1
  | j + 1 => 6 * (kSeq j + 1)

theorem kSeq_initial_values :
    kSeq 0 = 1 ∧ kSeq 1 = 12 ∧ kSeq 2 = 78 ∧ kSeq 3 = 474 := by
  decide

/-- Strictly positive growth of `kSeq`: `1 <= kSeq j` and `kSeq j < kSeq (j + 1)`. -/
theorem kSeq_strict_mono (j : ℕ) : kSeq j < kSeq (j + 1) := by
  simp only [kSeq]
  omega

/-- Threshold exponent check: for `i >= sqrt(p)` (exponent `e_i >= 1/2`),
`h = p / i` has exponent `1 - e_i <= 1/2`, so `h^6 / p <= h^4`. -/
theorem h_sixth_le_h_fourth (ei : ℚ) (h : 1 / 2 ≤ ei) :
    6 * (1 - ei) - 1 ≤ 4 * (1 - ei) := by
  linarith

/-- Second-term exponent in (2) at `i_0 = ceil(p^(1/2 - gamma/8))`:
`-5 * gamma + 2 * gamma + 6 * gamma / 8 = -(9 / 4) * gamma < 0` for `gamma > 0`. -/
theorem iteration_exponent_negative (gamma : ℚ) (h : 0 < gamma) :
    -5 * gamma + 2 * gamma + 6 * gamma / 8 = -(9 / 4) * gamma ∧
    -5 * gamma + 2 * gamma + 6 * gamma / 8 < 0 := by
  exact ⟨by ring, by linarith⟩

/-- Final saving exponent: with `sigma = gamma / (48 * (k + 1))` and `d_{i_0}` exponent
`-gamma / (6 * (k + 1))`, we have `sigma - gamma / (6 * (k + 1)) = -7 * sigma`. -/
theorem final_sigma_margin (gamma k : ℚ) (hk : 0 < k + 1) :
    let sigma := gamma / (48 * (k + 1))
    sigma - gamma / (6 * (k + 1)) = -7 * sigma := by
  dsimp only
  field_simp [ne_of_gt hk]
  ring

/-- Valid parameter range check: `0 < gamma < 3/10` implies `1/5 < 1/5 + gamma < 1/2`. -/
theorem size_exponent_window (gamma : ℚ) (hlo : 0 < gamma) (hhi : gamma < 3 / 10) :
    1 / 5 < 1 / 5 + gamma ∧ 1 / 5 + gamma < 1 / 2 := by
  exact ⟨by linarith, by linarith⟩

end ArkLib.Research.ProximityGap.Frontier.PaleyScalingConvolution
