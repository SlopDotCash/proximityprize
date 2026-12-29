/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Moderate-Quotient Monomial Target Bounds

Formalizes the arithmetic cutoffs for the three-head score bound
`2 * r - 3 * m ≤ 9 * N / 16` on dyadic quotients from `512` to `2^30`.

Main results:
- `qmm_power_match_bound`: `b * (b - 1) ≤ 2 * (M - 1)` implies
  `b ^ 2 + 2 ≤ 2 * M + b`.
- `qmm_compress_8192`: at `N = 8192`,
  `(N / 4 + 4) + (3 * N / 4 - 4) * 6 / 15 < 9 * N / 16` and `2 * 15 ^ 3 < N`.
- `qmm_large_coset_2048`: for `M ≥ 2048`, `2 * M + 6 < 9 * (4 * M) / 16`.
- `qmm_512_special_cases`: checks `32 + 6 * (512 / 16) < 9 * 512 / 16` and
  `3 * (512 / 64) * 12 = 9 * 512 / 16`.
- `qmm_five_zero_span`: `4 * 64 / 13 = 19` and `C(19, 4) = 3876`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Algebraic rewrite of the power-projectivity match bound
`b * (b - 1) ≤ 2 * (M - 1)`. -/
theorem qmm_power_match_bound (b M : ℤ) (h : b * (b - 1) ≤ 2 * (M - 1)) :
    b ^ 2 + 2 ≤ 2 * M + b := by
  linarith

/-- Simultaneous three-frequency compression bound at `N = 8192` with
`K = 15`. -/
theorem qmm_compress_8192 :
    let N : ℕ := 8192
    let K : ℕ := 15
    2 * K ^ 3 < N ∧
    (N / 4 + 4) + (3 * N / 4 - 4) * 6 / 15 < 9 * N / 16 := by
  norm_num

/-- Large-coset bound `2 * M + 6 < 9 * (4 * M) / 16` for every `M ≥ 2048`. -/
theorem qmm_large_coset_2048 (M : ℕ) (hM : 2048 ≤ M) :
    2 * M + 6 < 9 * (4 * M) / 16 := by
  omega

/-- The two exceptional tuple families at `N = 512` both stay within the
`9 * N / 16 = 288` target cap. -/
theorem qmm_512_special_cases :
    32 + 6 * (512 / 16) < 9 * 512 / 16 ∧
    3 * (512 / 64) * 12 = 9 * 512 / 16 := by
  norm_num

/-- Five-zero cyclic block span `floor(4 * 64 / 13) = 19` and matrix test
count `C(19, 4) = 3876`. -/
theorem qmm_five_zero_span :
    4 * 64 / 13 = 19 ∧ Nat.choose 19 4 = 3876 := by
  refine ⟨by norm_num, ?_⟩
  rw [Nat.choose_eq_descFactorial_div_factorial]
  norm_num [Nat.descFactorial, Nat.factorial]

end ArkLib.Research.ProximityGap.Frontier
