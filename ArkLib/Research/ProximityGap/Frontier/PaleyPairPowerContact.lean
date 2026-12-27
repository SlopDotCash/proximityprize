/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Sharp simultaneous contact for arbitrary sums of pair powers (`paley-pair-power-contact.md`)

Standalone Mathlib-only formalization of the even-moment recurrence `M_0 = 1`,
`M_{j+2} = (j + 1)^2 / ((j + 2) * (j + 4)) * M_j` and its positivity on all even indices, the
next-jet ratio `(h + 3) / (2 * (h + 2))`, the degree bounds on `R(t, t)`, and the sharpness
quotient check from `docs/research/proximity-gap/paley-pair-power-contact.md`:

1. **`pair_power_moment_rec`:** defines `momentSeq : ℕ → ℚ` recursively by `momentSeq 0 = 1`,
   `momentSeq 1 = 0`, `momentSeq (j + 2) = (j + 1 : ℚ) ^ 2 / ((j + 2) * (j + 4)) * momentSeq j`;
   proves `momentSeq 2 = 1 / 8`, `momentSeq 4 = 3 / 64`, and `∀ k : ℕ, 0 < momentSeq (2 * k)`.
2. **`pair_power_jet_coeff_ratio`:** for `h : ℚ` with `h ≠ -2`, proves
   `2 * ((h + 3) / (2 * (h + 2))) = (h + 3) / (h + 2)`, plus `(0 + 3 : ℚ) / (2 * (0 + 2)) = 3 / 4`
   and `(2 + 3 : ℚ) / (2 * (2 + 2)) = 5 / 8`.
3. **`pair_power_degree_bounds`:** for `m h : ℕ` with `4 ≤ m`, `h % 2 = 0`:
   - `h + 2 < 2 * (m / 2) → 2 * (m - 2 - h) < 2 * (m - 1)`,
   - `h + 2 = 2 * (m / 2) → 2 * (m - 2 - h) ≤ 2`.
4. **`pair_power_even_sharpness`:** for `p m : ℕ`, proves
   `m * ((p - 1 - m) / m) ≤ p - 1 - m` and `p - 1 - m ≤ p - 1`.

This file does NOT formalize the partial-fraction expansion `(1)`, the binomial sum identities for
`C_{s,l}`, the differential relation `(3)`, or `scripts/probes/probe_paley_pair_power_contact.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.PaleyPairPowerContact

/-! ### 1. Moment recurrence `M_0 = 1`, `M_{j+2} = (j+1)^2 / ((j+2)(j+4)) * M_j` -/

def momentSeq : ℕ → ℚ
  | 0 => 1
  | 1 => 0
  | j + 2 => (j + 1 : ℚ) ^ 2 / (((j + 2 : ℚ) * (j + 4 : ℚ))) * momentSeq j

theorem pair_power_moment_rec :
    momentSeq 2 = 1 / 8 ∧
    momentSeq 4 = 3 / 64 ∧
    (∀ k : ℕ, 0 < momentSeq (2 * k)) := by
  refine ⟨by norm_num [momentSeq], by norm_num [momentSeq], ?_⟩
  intro k
  induction k with
  | zero => norm_num [momentSeq]
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, momentSeq]
    positivity

/-! ### 2. Next-jet proportionality scalar `(h + 3) / (2 * (h + 2))` -/

theorem pair_power_jet_coeff_ratio (h : ℚ) (hh : h ≠ -2) :
    2 * ((h + 3) / (2 * (h + 2))) = (h + 3) / (h + 2) ∧
    ((0 + 3 : ℚ) / (2 * (0 + 2)) = 3 / 4) ∧
    ((2 + 3 : ℚ) / (2 * (2 + 2)) = 5 / 8) := by
  have hne : h + 2 ≠ 0 := by intro heq; exact hh (by linarith)
  refine ⟨by field_simp [hne], by norm_num, by norm_num⟩

/-! ### 3. Diagonal degree caps for `R(t, t)` -/

theorem pair_power_degree_bounds (m h : ℕ) (hm : 4 ≤ m) (hhe : h % 2 = 0) :
    (h + 2 < 2 * (m / 2) → 2 * (m - 2 - h) < 2 * (m - 1)) ∧
    (h + 2 = 2 * (m / 2) → 2 * (m - 2 - h) ≤ 2) := by
  omega

/-! ### 4. Extremizer matching-shift quotient bound -/

theorem pair_power_even_sharpness (p m : ℕ) :
    m * ((p - 1 - m) / m) ≤ p - 1 - m ∧ p - 1 - m ≤ p - 1 := by
  exact ⟨Nat.mul_div_le (p - 1 - m) m, Nat.sub_le (p - 1) m⟩

end ArkLib.Research.ProximityGap.Frontier.PaleyPairPowerContact
