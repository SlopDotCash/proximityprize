/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# The saturated step at every even dyadic exponent (`saturated-dyadic-supplement.md`)

Standalone Mathlib-only formalization of the double-vertical-factor discriminant degree bounds,
the even-exponent exceptional-pair classification `(s, nu)`, and the explicit Fermat/Mersenne
composite factors from `docs/research/proximity-gap/saturated-dyadic-supplement.md`:

1. **`double_vertical_degree_bounds`:** for `n = 3 * m + 1`, `3 ≤ m`, `d, Δ, C : ℕ`:
   - `b = 3, 4` (`3 ≤ b ≤ 4`): `12 * m - (2 * b - 2) * Δ - 2 * (n - Δ) ≤ 2 * n - 4` (for `Δ ≤ n`);
   - `b = 3` linear cofactor (`C ≤ 2 * m + Δ`, `1 ≤ d`):
     `8 * m - 2 * d - 4 * Δ - 2 * (n - C) ≤ 6 * m - 2 * d - 2 - 2 * Δ` (for `C ≤ n`) and
     `6 * m - 2 * d - 2 - 2 * Δ < 2 * n - 1`;
   - label-avoidance budget: `n + 2 * (m + 1) < 2 * n - 1`.
2. **`even_exponent_exceptional_pairs`:** for `s, ν : ℕ` with `2 ≤ s ≤ 5`, `30 ≤ ν`, `2 ∣ ν`,
   and `128 - (s - 1) * ν ≤ s` (and `(s - 1) * ν ≤ 128`), proves that `(s, ν)` is one of the
   exact five pairs `(2, 126), (2, 128), (3, 64), (4, 42), (5, 32)`.
3. **`exceptional_power_factors_and_ratios`:**
   - proves `274177 ∣ 2 ^ 64 + 1` and `274177 < 2 ^ 64 + 1` (composite `2^64 + 1`),
   - proves `641 ∣ 2 ^ 32 + 1` and `641 < 2 ^ 32 + 1` (composite `2^32 + 1`),
   - proves `59649589127497217 ∣ 2 ^ 128 + 1` and `59649589127497217 < 2 ^ 128 + 1`,
   - proves `3 ∣ 2 ^ 128 - 1` and `3 < 2 ^ 128 - 1`,
   - proves `(3 / 2 + (1 / 2 : ℚ) ^ 126) ^ 2 < 8 / 3`,
   - proves `(5 / 4 : ℚ) < (3 / 2 - (1 / 2 : ℚ) ^ 42) ^ 4 / 4`,
   - proves `(11 / 8 : ℚ) * 2 ^ 158 < (2 ^ 30 - 1 : ℚ) ^ 6`,
   - proves `8 / 11 * (1 - (1 / 2 : ℚ) ^ 30) ^ 5 > 1 / 2`.

This file does NOT formalize the translation-invariant discriminant ideal proof, the logarithmic
section argument, the uniform characteristic lemma `p ≥ n - 1`, or
`scripts/probes/probe_saturated_dyadic.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.SaturatedDyadicSupplement

/-! ### 1. Double-vertical-factor degree bounds -/

theorem double_vertical_degree_bounds (m b d Δ C : ℕ)
    (hm : 3 ≤ m) (hb1 : 3 ≤ b) (hb2 : b ≤ 4) (hd : 1 ≤ d)
    (hΔn : Δ ≤ 3 * m + 1) (hC : C ≤ 2 * m + Δ) (hCn : C ≤ 3 * m + 1) :
    let n : ℕ := 3 * m + 1
    12 * m - (2 * b - 2) * Δ - 2 * (n - Δ) ≤ 2 * n - 4 ∧
    8 * m - 2 * d - 4 * Δ - 2 * (n - C) ≤ 6 * m - 2 * d - 2 - 2 * Δ ∧
    6 * m - 2 * d - 2 - 2 * Δ < 2 * n - 1 ∧
    n + 2 * (m + 1) < 2 * n - 1 := by
  dsimp only
  have h1 : 4 * Δ ≤ (2 * b - 2) * Δ := Nat.mul_le_mul_right Δ (by omega)
  refine ⟨?_, ?_, by omega, by omega⟩
  · have h2 : 12 * m - (2 * b - 2) * Δ ≤ 12 * m - 4 * Δ := Nat.sub_le_sub_left h1 (12 * m)
    omega
  · omega

/-! ### 2. Classification of even-exponent exceptional pairs -/

theorem even_exponent_exceptional_pairs (s ν : ℕ)
    (hs1 : 2 ≤ s) (hs2 : s ≤ 5) (hν30 : 30 ≤ ν) (hνeven : 2 ∣ ν)
    (hlo : (s - 1) * ν ≤ 128) (hhi : 128 ≤ (s - 1) * ν + s) :
    (s = 2 ∧ ν = 126) ∨ (s = 2 ∧ ν = 128) ∨ (s = 3 ∧ ν = 64) ∨
    (s = 4 ∧ ν = 42) ∨ (s = 5 ∧ ν = 32) := by
  rcases hνeven with ⟨k, rfl⟩
  interval_cases s <;> omega

/-! ### 3. Composite Fermat/Mersenne divisors and ratio inequalities -/

theorem exceptional_power_factors_and_ratios :
    (274177 ∣ 2 ^ 64 + 1 ∧ 274177 < 2 ^ 64 + 1) ∧
    (641 ∣ 2 ^ 32 + 1 ∧ 641 < 2 ^ 32 + 1) ∧
    (59649589127497217 ∣ 2 ^ 128 + 1 ∧ 59649589127497217 < 2 ^ 128 + 1) ∧
    (3 ∣ 2 ^ 128 - 1 ∧ 3 < 2 ^ 128 - 1) ∧
    (3 / 2 + (1 / 2 : ℚ) ^ 126) ^ 2 < 8 / 3 ∧
    (5 / 4 : ℚ) < (3 / 2 - (1 / 2 : ℚ) ^ 42) ^ 4 / 4 ∧
    (11 / 8 : ℚ) * 2 ^ 158 < (2 ^ 30 - 1 : ℚ) ^ 6 ∧
    (1 / 2 : ℚ) < (8 / 11 : ℚ) * (1 - (1 / 2 : ℚ) ^ 30) ^ 5 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.SaturatedDyadicSupplement
