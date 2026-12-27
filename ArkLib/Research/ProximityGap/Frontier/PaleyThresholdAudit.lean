/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Audit of the random threshold arguments (`paley-threshold-audit.md`)

Standalone Mathlib-only formalization of the parameter-exponent inequalities, the explicit two-row
sublattice indicator identity `2 * 1_{even} = 1 + (-1)^k`, the relation-graph fraction exponent
`(-tau + 6 * nu) < -tau / 2`, and the signed-moment exponent `1 + 2 * r * tau - r * eta <= -2`
from `docs/research/proximity-gap/paley-threshold-audit.md`:

1. **`threshold_audit_exponents`:** for `η β : ℝ` with `0 < η`, `0 < β`:
   - setting `τ = min η β / 8`, `ν = τ / 32`, proves:
     `τ ≤ η / 8`, `τ ≤ β / 8`, `6 * ν = 3 * τ / 16`, `-τ + 6 * ν = -13 * τ / 16`,
     `-τ + 6 * ν < -3 * τ / 4`, `-3 * τ / 4 + 6 * ν = -9 * τ / 16`, and
     `-9 * τ / 16 < -τ / 2`.
2. **`signed_moment_exponent_bound`:** for `η β : ℝ` with `0 < η`,
   setting `τ = min η β / 8` and `r : ℝ` with `4 / η ≤ r`, proves:
   `1 + 2 * r * τ - r * η ≤ 1 - 3 * r * η / 4` and `1 - 3 * r * η / 4 ≤ -2`.
3. **`sublattice_parity_indicator`:** for `k : ℤ`, proves:
   - `Even k → 1 + (-1 : ℤ) ^ k.natAbs = 2`,
   - `Odd k → 1 + (-1 : ℤ) ^ k.natAbs = 0`.
4. **`truncation_exponent_check`:** for `ν : ℝ` with `0 < ν` and `ν ≤ 1 / 256`,
   setting `A = 16 / ν ^ 2`, proves `8 / (A * ν) = ν / 2`, `ν / 2 < ν`, `A * ν / 2 = 8 / ν`,
   and `1 < A * ν / 2`.

This file does NOT formalize the binomial/Stirling tail comparisons, the Weil estimate, the
Fourier peak-ball integral bounds, the hypergeometric expansion, or
`scripts/probes/probe_paley_signed_threshold.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.PaleyThresholdAudit

/-! ### 1. Relation-graph pruning exponent inequalities -/

theorem threshold_audit_exponents (η β : ℝ) (hη : 0 < η) (hβ : 0 < β) :
    let τ : ℝ := min η β / 8
    let ν : ℝ := τ / 32
    0 < τ ∧
    τ ≤ η / 8 ∧
    τ ≤ β / 8 ∧
    6 * ν = 3 * τ / 16 ∧
    -τ + 6 * ν = -13 * τ / 16 ∧
    -τ + 6 * ν < -3 * τ / 4 ∧
    -3 * τ / 4 + 6 * ν = -9 * τ / 16 ∧
    -9 * τ / 16 < -τ / 2 := by
  dsimp only
  have hτ : 0 < min η β / 8 := by positivity
  have h1 : min η β / 8 ≤ η / 8 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have h2 : min η β / 8 ≤ β / 8 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  refine ⟨hτ, h1, h2, by ring, by ring, by linarith, by ring, by linarith⟩

/-! ### 2. Signed-moment tail exponent bound -/

theorem signed_moment_exponent_bound (η β r : ℝ) (hη : 0 < η) (hr : 4 / η ≤ r) :
    let τ : ℝ := min η β / 8
    1 + 2 * r * τ - r * η ≤ 1 - 3 * r * η / 4 ∧
    1 - 3 * r * η / 4 ≤ -2 := by
  dsimp only
  have hτ : min η β / 8 ≤ η / 8 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hrη : 4 ≤ r * η := by
    have := (div_le_iff₀ hη).mp hr
    linarith
  have hr_pos : 0 < r := by nlinarith
  have h2rτ : 2 * r * (min η β / 8) ≤ r * η / 4 := by nlinarith
  exact ⟨by linarith, by linarith⟩

/-! ### 3. Two-row parity sublattice indicator -/

theorem sublattice_parity_indicator (k : ℤ) :
    (Even k → 1 + (-1 : ℤ) ^ k.natAbs = 2) ∧
    (Odd k → 1 + (-1 : ℤ) ^ k.natAbs = 0) := by
  constructor
  · rintro ⟨m, hm⟩
    have hev : Even k.natAbs := ⟨m.natAbs, by omega⟩
    rw [hev.neg_one_pow]
    norm_num
  · rintro ⟨m, hm⟩
    have hodd : Odd k.natAbs := by
      rcases Nat.even_or_odd k.natAbs with ⟨t, ht⟩ | h
      · omega
      · exact h
    rw [hodd.neg_one_pow]
    norm_num

/-! ### 4. Truncation exponent check `8 / (A * ν) = ν / 2` -/

theorem truncation_exponent_check (ν : ℝ) (hν0 : 0 < ν) (hν1 : ν ≤ 1 / 256) :
    let A : ℝ := 16 / ν ^ 2
    8 / (A * ν) = ν / 2 ∧
    ν / 2 < ν ∧
    A * ν / 2 = 8 / ν ∧
    1 < A * ν / 2 := by
  dsimp only
  have hne : ν ≠ 0 := ne_of_gt hν0
  refine ⟨by field_simp [hne]; ring, by linarith, by field_simp [hne]; ring, ?_⟩
  rw [show 16 / ν ^ 2 * ν / 2 = 8 / ν by field_simp [hne]; ring, lt_div_iff₀ hν0]
  linarith

end ArkLib.Research.ProximityGap.Frontier.PaleyThresholdAudit
