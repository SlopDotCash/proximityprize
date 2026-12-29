/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Degree Prices Half

Exact half-rate degree-price constants, error-count gains, and stopped-chain
order inequalities from `docs/research/proximity-gap/degree-prices-half.md`.

Main results:
- `dph_params`: exact constants `n = 2^30`, `k = 2^29`, `D = k - 1`,
  `A = 723173039`, `gamma = A - D + 4 = 186302132`, safe error count
  `n - A = 350568785`, and first-failure lower bound `350568786`.
- `dph_bonus_range`: the bonus parameter satisfies `0 <= r <= b` and `r <= b + j`.
- `dph_next_order_step`: exact telescoping step `((I - (b + j) * g) - g) = I - (b + j + 1) * g`
  for `Nat` truncated subtraction.
- `dph_excess_identity`: `e = Delta + w - d_min * D` implies `d_min * D + e = Delta + w`
  whenever `d_min * D <= Delta + w`.
- `dph_gain_pos`: reported gain `24950` errors is positive and `eta_F < gamma`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Exact half-rate degree-price parameters and safe error count `n - A`. -/
theorem dph_params :
    let n : ℕ := 2 ^ 30
    let k : ℕ := 2 ^ 29
    let D : ℕ := k - 1
    let A : ℕ := 723173039
    let gamma : ℕ := A - D + 4
    n = 2 * k ∧ D = 536870911 ∧ gamma = 186302132 ∧
      n - A = 350568785 ∧ n - A + 1 = 350568786 := by
  norm_num

/-- Valid bonus `r <= b` remains bounded by `b + j` for every step `j`. -/
theorem dph_bonus_range (r b j : ℕ) (hr : r ≤ b) :
    r ≤ b + j := by
  omega

/-- Exact truncated-subtraction step for the stopped-chain order sequence. -/
theorem dph_next_order_step (I b j g : ℕ) :
    (I - (b + j) * g) - g = I - (b + j + 1) * g := by
  rw [Nat.sub_sub]
  congr 1
  ring

/-- Excess identity `d_min * D + (Delta + w - d_min * D) = Delta + w`. -/
theorem dph_excess_identity (Delta w dmin D : ℕ) (h : dmin * D ≤ Delta + w) :
    dmin * D + (Delta + w - dmin * D) = Delta + w := by
  omega

/-- Positive error-count gain and comparison `eta_F < gamma`. -/
theorem dph_gain_pos :
    (0 : ℕ) < 24950 ∧ (132701345 : ℕ) < 186302132 := by
  decide

end ArkLib.Research.ProximityGap.Frontier
