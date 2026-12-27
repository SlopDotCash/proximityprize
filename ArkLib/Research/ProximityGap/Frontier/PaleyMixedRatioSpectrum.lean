/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# A sufficient test on the original mixed-ratio histogram (`paley-mixed-ratio-spectrum.md`)

Standalone Mathlib-only formalization of the strong-character cardinality bound
`|H| ≤ 4 * q * c / δ ^ 8`, the Jacobi-deletion exponent identities, the random-set collision
fraction identity `(p - 1) / (p - 7) = 1 + 6 / (p - 7)`, and the obstruction inequality
`L < √p` for `L ^ 2 < p` from `docs/research/proximity-gap/paley-mixed-ratio-spectrum.md`:

1. **`mixed_ratio_H_card_bound`:** for `δ c q Hcard : ℝ` with `0 < δ` and
   `Hcard * (δ ^ 4 / 2) ^ 2 ≤ q * c`, proves `Hcard ≤ 4 * q * c / δ ^ 8`.
2. **`mixed_ratio_parseval_exp`:** for `r : ℕ` and `β γ : ℝ`:
   - `(1 / 2 : ℝ) + ((r : ℝ) - 1) / 2 = (r : ℝ) / 2`,
   - `-(min β γ / 8) * (4 * (r : ℝ)) = -(min β γ) * (r : ℝ) / 2`,
   - `(1 : ℝ) / 2 - 1 / 2 = 0`.
3. **`mixed_ratio_random_collision`:** for `p : ℚ` with `p ≠ 7`, proves
   `(p - 1) / (p - 7) = 1 + 6 / (p - 7)`, and for `m n : ℕ` with `2 ≤ m` and `2 ≤ n`, proves
   `4 ≤ m * (m - 1) * (n * (n - 1))`.
4. **`mixed_ratio_obstruct_lower`:** for `p L : ℝ` with `0 < L` and `L ^ 2 < p`, proves
   `1 < p / L ^ 2` and `1 < Real.sqrt p / L`.

This file does NOT formalize multiplicative Fourier/Jacobi inversion, Parseval's identity,
the random-rectangle injection expectation, or
`scripts/probes/probe_paley_mixed_ratio_spectrum.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.PaleyMixedRatioSpectrum

/-! ### 1. Cardinality bound `|H| ≤ 4 * q * c / δ^8` -/

theorem mixed_ratio_H_card_bound (δ c q Hcard : ℝ)
    (hδ : 0 < δ) (hH : Hcard * (δ ^ 4 / 2) ^ 2 ≤ q * c) :
    Hcard ≤ 4 * q * c / δ ^ 8 := by
  have h8 : 0 < δ ^ 8 := pow_pos hδ 8
  rw [le_div_iff₀ h8]
  have heq : Hcard * δ ^ 8 = 4 * (Hcard * (δ ^ 4 / 2) ^ 2) := by ring
  linarith

/-! ### 2. Exponent arithmetic for `H^r` deletion -/

theorem mixed_ratio_parseval_exp (r : ℕ) (β γ : ℝ) :
    (1 / 2 : ℝ) + ((r : ℝ) - 1) / 2 = (r : ℝ) / 2 ∧
    -(min β γ / 8) * (4 * (r : ℝ)) = -(min β γ) * (r : ℝ) / 2 ∧
    (1 : ℝ) / 2 - 1 / 2 = 0 := by
  exact ⟨by ring, by ring, by ring⟩

/-! ### 3. Random-set collision term identity -/

theorem mixed_ratio_random_collision (p : ℚ) (hp : p ≠ 7) (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (p - 1) / (p - 7) = 1 + 6 / (p - 7) ∧
    4 ≤ m * (m - 1) * (n * (n - 1)) := by
  constructor
  · have hne : p - 7 ≠ 0 := sub_ne_zero.mpr hp
    field_simp [hne]
    ring
  · have h1 : 2 ≤ m * (m - 1) := by
      have := Nat.mul_le_mul hm (show 1 ≤ m - 1 by omega)
      omega
    have h2 : 2 ≤ n * (n - 1) := by
      have := Nat.mul_le_mul hn (show 1 ≤ n - 1 by omega)
      omega
    exact Nat.mul_le_mul h1 h2

/-! ### 4. Lower obstruction ratio `1 < √p / L` when `L^2 < p` -/

theorem mixed_ratio_obstruct_lower (p L : ℝ) (hL : 0 < L) (hLp : L ^ 2 < p) :
    1 < p / L ^ 2 ∧ 1 < Real.sqrt p / L := by
  have hL2 : 0 < L ^ 2 := pow_pos hL 2
  refine ⟨(one_lt_div hL2).mpr hLp, (one_lt_div hL).mpr ((Real.lt_sqrt hL.le).mpr hLp)⟩

end ArkLib.Research.ProximityGap.Frontier.PaleyMixedRatioSpectrum
