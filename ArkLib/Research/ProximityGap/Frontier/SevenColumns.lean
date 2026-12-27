/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Seven consecutive coefficients in the six-overlap profile (`seven-columns.md`)

Standalone Mathlib-only formalization of the bad-start density bound `|B| ≤ M / 8`, the weighted
window inequality `544 * s^2 + 1250 * s ≥ 625 * (15 * n / 28 - 112)` giving `s ≥ 25707` at
`n = 2 ^ 30`, the even-parity mass/difference rigidity bounds (`w > 0.895`, `A > 0.566`,
`x > 1/2`), the exact residue-4 probability identity `(1 + A^2 + 2AB - B^2)/2`, and the
half-circle cosine inequality `2 * cos θ - cos(2θ) ≥ 1` from
`docs/research/proximity-gap/seven-columns.md`:

1. **`bad_starts_density_bound`:** for `M B : ℕ`:
   - if `M = 16` and `B * (B - 1) ≤ M / 2 - 3`, proves `B ≤ 2`;
   - if `32 ≤ M` and `B * (B - 1) ≤ M / 2 - 3`, proves `8 * B ≤ M`;
   - verifies `32768 * 32767 < 2 ^ 30`.
2. **`seven_column_window_threshold`:** verifies at `n = 2 ^ 30`:
   - `625 * (15 * n / 28 - 112) ≤ 544 * 25707 ^ 2 + 1250 * 25707`,
   - `544 * 25706 ^ 2 + 1250 * 25706 < 625 * (15 * n / 28 - 112)`,
   - `66 * 25706 < 1000 * 1697`.
3. **`residue_four_probability_identity`:** for `a b c d w A B : ℝ`:
   - if `a + b + c + d = 1`, proves
     `a^2 + c^2 + 2*b*d + 2*a*b + 2*c*d = (1 + (a-c)^2 + 2*(a-c)*(b-d) - (b-d)^2) / 2`;
   - if `1 / 2 ≤ w` and `8122 / 10000 < w^2 + (1 - w)^2`, proves `895 / 1000 < w`;
   - if `0 ≤ A ≤ 1`, `0 ≤ B ≤ 1 - A`, and `8122 / 10000 ≤ (1 + A^2 + 2*A*B - B^2) / 2`,
     proves `566 / 1000 < A`;
   - verifies `1 / 2 < (895 / 1000) * (566 / 1000)`.
4. **`half_circle_cos_identity`:** for `x u v : ℝ` with `u ≠ 1` and `u ≠ 1 / 2`, proves:
   - `2 * x - (2 * x ^ 2 - 1) - 1 = 2 * x * (1 - x)`,
   - `0 ≤ x → x ≤ 1 → 1 ≤ 2 * x - (2 * x ^ 2 - 1)`,
   - `4 * v / (1 - u) + v / (1 - 2 * u) = v * (5 - 9 * u) / ((1 - u) * (1 - 2 * u))`.

This file does NOT formalize the Vandermonde rank argument, the Fourier sliding-window bound
`(4 * n / 7) * (48 * pi / n) = 192 * pi / 7 < 87`, the thousandth-box scan (`< 0.77`), or
`scripts/probes/probe_seven_columns.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.SevenColumns

/-! ### 1. Bad-start density bound `|B| ≤ M / 8` -/

theorem bad_starts_density_bound (M B : ℕ) :
    (M = 16 → B * (B - 1) ≤ M / 2 - 3 → B ≤ 2) ∧
    (32 ≤ M → B * (B - 1) ≤ M / 2 - 3 → 8 * B ≤ M) ∧
    32768 * 32767 < 2 ^ 30 := by
  refine ⟨fun hM hB => ?_, fun hM hB => ?_, by norm_num⟩
  · subst hM; norm_num at hB
    by_contra hgt
    have h3 : 3 ≤ B := by omega
    have h2 : 2 ≤ B - 1 := by omega
    nlinarith
  · by_contra hgt
    have h1 : M + 1 ≤ 8 * B := by omega
    have h2 : M / 2 - 3 < (M / 8 + 1) * (M / 8) := by
      set k : ℕ := M / 8
      have hk4 : 4 ≤ k := by omega
      have hM2 : M / 2 ≤ 4 * k + 3 := by omega
      have hmul : 4 * k + 3 ≤ (k + 1) * k := by nlinarith
      omega
    have h3 : M / 8 + 1 ≤ B := by omega
    have h4 : M / 8 ≤ B - 1 := by omega
    have h5 : (M / 8 + 1) * (M / 8) ≤ B * (B - 1) := Nat.mul_le_mul h3 h4
    omega

/-! ### 2. Exact least-integer threshold `s ≥ 25707` at `n = 2 ^ 30` -/

theorem seven_column_window_threshold :
    let n : ℕ := 2 ^ 30
    625 * (15 * n / 28 - 112) ≤ 544 * 25707 ^ 2 + 1250 * 25707 ∧
    544 * 25706 ^ 2 + 1250 * 25706 < 625 * (15 * n / 28 - 112) ∧
    66 * 25706 < 1000 * 1697 := by
  norm_num

/-! ### 3. Residue-4 probability identity and rigidity lower bounds -/

theorem residue_four_probability_identity (a b c d w A B : ℝ) :
    (a + b + c + d = 1 →
      a ^ 2 + c ^ 2 + 2 * b * d + 2 * a * b + 2 * c * d =
        (1 + (a - c) ^ 2 + 2 * (a - c) * (b - d) - (b - d) ^ 2) / 2) ∧
    (1 / 2 ≤ w → 8122 / 10000 < w ^ 2 + (1 - w) ^ 2 → 895 / 1000 < w) ∧
    (0 ≤ A → A ≤ 1 → B ≤ 1 - A → 0 ≤ B →
      8122 / 10000 ≤ (1 + A ^ 2 + 2 * A * B - B ^ 2) / 2 → 566 / 1000 < A) ∧
    (1 / 2 < (895 / 1000 : ℝ) * (566 / 1000)) := by
  refine ⟨fun hsum => ?_, fun hw hq => ?_, fun hA0 hA1 hB1 hB0 hp => ?_, by norm_num⟩
  · have : 1 = (a + b + c + d) ^ 2 := by rw [hsum]; ring
    linarith [this, show (a + b + c + d) ^ 2 + (a - c) ^ 2 + 2 * (a - c) * (b - d) - (b - d) ^ 2 =
      2 * (a ^ 2 + c ^ 2 + 2 * b * d + 2 * a * b + 2 * c * d) by ring]
  · nlinarith
  · have hbound : (1 + A ^ 2 + 2 * A * B - B ^ 2) / 2 ≤ 1 - (1 - A) ^ 2 := by
      have hdiff : 1 - (1 - A) ^ 2 - (1 + A ^ 2 + 2 * A * B - B ^ 2) / 2 =
          ((1 - A) - B) * (3 * A - 1 - B) / 2 := by ring
      have h1 : (1 + A ^ 2 + 2 * A * B - B ^ 2) / 2 ≤ 1 / 2 + A ^ 2 := by
        have hsq : 0 ≤ (A - B) ^ 2 := sq_nonneg (A - B)
        linarith
      have hA_half : (1 / 2 : ℝ) < A := by nlinarith
      have hfac : 0 ≤ ((1 - A) - B) * (3 * A - 1 - B) := mul_nonneg (by linarith) (by linarith)
      linarith
    nlinarith

/-! ### 4. Half-circle cosine inequality -/

theorem half_circle_cos_identity (x u v : ℝ) (hu1 : u ≠ 1) (hu2 : u ≠ 1 / 2) :
    (2 * x - (2 * x ^ 2 - 1) - 1 = 2 * x * (1 - x)) ∧
    (0 ≤ x → x ≤ 1 → 1 ≤ 2 * x - (2 * x ^ 2 - 1)) ∧
    (4 * v / (1 - u) + v / (1 - 2 * u) = v * (5 - 9 * u) / ((1 - u) * (1 - 2 * u))) := by
  have hd1 : 1 - u ≠ 0 := sub_ne_zero.mpr hu1.symm
  have hd2 : 1 - 2 * u ≠ 0 := by intro h; exact hu2 (by linarith)
  refine ⟨by ring, fun hx0 hx1 => by nlinarith, ?_⟩
  rw [div_add_div _ _ hd1 hd2]
  congr 1
  ring

end ArkLib.Research.ProximityGap.Frontier.SevenColumns
