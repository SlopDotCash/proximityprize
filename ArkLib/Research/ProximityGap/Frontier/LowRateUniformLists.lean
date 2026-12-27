/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Constant list bounds beyond Johnson at rates 1/8 and 1/16 (`low-rate-uniform-lists.md`)

Standalone Mathlib-only formalization of the beyond-Johnson parameter inequalities, normalized
weight scaling identity, and variance/Bezout checks from
`docs/research/proximity-gap/low-rate-uniform-lists.md`:

1. **`sr_scaling_identity`:** defining
   `SR R w h J = ∑ k ∈ Finset.range (h + 1), ∑ j ∈ Finset.range J, max 0 (w - R * (j + k))`
   over `ℚ`, proves for every `R : ℚ` with `0 < R` and every `w : ℚ`, `h J : ℕ`:
   `SR R w h J = 2 * R * SR (1 / 2) (w / (2 * R)) h J`.
2. **`low_rate_eighth_params`:** verifies the rate-`1/8` row:
   - `s = 3533 / 10000`, `R = 1 / 8`: `s ^ 2 < R`, `1 - s = 6467 / 10000`,
   - `r0 = 6`, `b0 = 16 = ⌊r0 * s / R⌋`, `r = 425`, `b0 < r`,
   - `L = 24992`, `b0 ^ 2 < L`, `b0 * ⌊r * s / R⌋ < L`, `2 * L + b0 = 50000`,
   - `u = 8`, `0 < 4377 / 5000`, `0 < 10850`, `0 < 4180`, `0 < 14`.
3. **`low_rate_sixteenth_params`:** verifies the rate-`1/16` row:
   - `s = 2499 / 10000`, `R = 1 / 16`: `s ^ 2 < R`, `1 - s = 7501 / 10000`,
   - `r0 = 5`, `b0 = 19 = ⌊r0 * s / R⌋`, `r = 425`, `b0 < r`,
   - `L = 39990`, `b0 ^ 2 < L`, `b0 * ⌊r * s / R⌋ < L`, `2 * L + b0 = 79999`,
   - `u = 15`, `0 < 659 / 1000`, `0 < 15577`, `0 < 59126`, `0 < 40`.
4. **`variance_bound_pos`:** for `R s : ℚ` and `L b0 : ℕ` with `0 ≤ R`, `R ≤ s`, `s ≤ 1`,
   `s ^ 2 < R`, and `b0 ^ 2 < L`, proves `0 < R - s ^ 2 + (s - R) / ((L : ℚ) - (b0 : ℚ) ^ 2)`.

This file does NOT formalize the local quotient rank bound `C(r, h)`, the interval subdivision
certificates (`38` and `115` low-linear intervals), the weighted intersection inequality, the
characteristic-`p` zero-derivative bound, or `scripts/probes/probe_low_rate_uniform_lists.py`.
The surplus values `4377/5000, 10850, 4180, 14` and `659/1000, 15577, 59126, 40` are quoted from
the table and checked only for positivity.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.LowRateUniformLists

/-! ### 1. Normalized weight scaling identity -/

def SR (R w : ℚ) (h J : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (h + 1), ∑ j ∈ Finset.range J, max 0 (w - R * ((j : ℚ) + (k : ℚ)))

theorem sr_scaling_identity (R w : ℚ) (hR : 0 < R) (h J : ℕ) :
    SR R w h J = 2 * R * SR (1 / 2) (w / (2 * R)) h J := by
  unfold SR
  have h2R : 0 ≤ 2 * R := by linarith
  have h2R_ne : 2 * R ≠ 0 := by linarith
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hlin : 2 * R * (w / (2 * R) - (1 / 2) * ((j : ℚ) + (k : ℚ))) =
      w - R * ((j : ℚ) + (k : ℚ)) := by
    field_simp [h2R_ne]
  rw [mul_max_of_nonneg 0 _ h2R, mul_zero, hlin]

/-! ### 2. Rate-1/8 and rate-1/16 benchmark parameter checks -/

theorem low_rate_eighth_params :
    let R : ℚ := 1 / 8
    let s : ℚ := 3533 / 10000
    let r0 : ℕ := 6
    let b0 : ℕ := 16
    let r : ℕ := 425
    let L : ℕ := 24992
    let u : ℕ := 8
    s ^ 2 < R ∧
    1 - s = 6467 / 10000 ∧
    (b0 : ℚ) ≤ (r0 : ℚ) * s / R ∧ (r0 : ℚ) * s / R < (b0 : ℚ) + 1 ∧
    b0 < r ∧ b0 ^ 2 < L ∧
    b0 * ⌊(r : ℚ) * s / R⌋₊ < L ∧
    2 * L + b0 = 50000 ∧
    R ≤ s ∧ s ≤ 1 ∧ u = 8 ∧
    (0 : ℚ) < 4377 / 5000 ∧
    (0 : ℕ) < 10850 ∧ (0 : ℕ) < 4180 ∧ (0 : ℕ) < 14 := by
  dsimp only
  have hf : ⌊((425 : ℕ) : ℚ) * (3533 / 10000) / (1 / 8)⌋₊ = 1201 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [hf]; norm_num, by norm_num, by norm_num, by norm_num, rfl, by norm_num,
    by norm_num, by norm_num, by norm_num⟩

theorem low_rate_sixteenth_params :
    let R : ℚ := 1 / 16
    let s : ℚ := 2499 / 10000
    let r0 : ℕ := 5
    let b0 : ℕ := 19
    let r : ℕ := 425
    let L : ℕ := 39990
    let u : ℕ := 15
    s ^ 2 < R ∧
    1 - s = 7501 / 10000 ∧
    (b0 : ℚ) ≤ (r0 : ℚ) * s / R ∧ (r0 : ℚ) * s / R < (b0 : ℚ) + 1 ∧
    b0 < r ∧ b0 ^ 2 < L ∧
    b0 * ⌊(r : ℚ) * s / R⌋₊ < L ∧
    2 * L + b0 = 79999 ∧
    R ≤ s ∧ s ≤ 1 ∧ u = 15 ∧
    (0 : ℚ) < 659 / 1000 ∧
    (0 : ℕ) < 15577 ∧ (0 : ℕ) < 59126 ∧ (0 : ℕ) < 40 := by
  dsimp only
  have hf : ⌊((425 : ℕ) : ℚ) * (2499 / 10000) / (1 / 16)⌋₊ = 1699 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [hf]; norm_num, by norm_num, by norm_num, by norm_num, rfl, by norm_num,
    by norm_num, by norm_num, by norm_num⟩

/-! ### 3. Variance bound positivity -/

theorem variance_bound_pos (R s : ℚ) (L b0 : ℕ)
    (hRs : R ≤ s) (hs2 : s ^ 2 < R) (hbL : b0 ^ 2 < L) :
    0 < R - s ^ 2 + (s - R) / ((L : ℚ) - (b0 : ℚ) ^ 2) := by
  have hden : 0 < (L : ℚ) - (b0 : ℚ) ^ 2 := by
    have : (b0 : ℚ) ^ 2 < (L : ℚ) := by exact_mod_cast hbL
    linarith
  have hfrac : 0 ≤ (s - R) / ((L : ℚ) - (b0 : ℚ) ^ 2) :=
    div_nonneg (by linarith) hden.le
  linarith

end ArkLib.Research.ProximityGap.Frontier.LowRateUniformLists
