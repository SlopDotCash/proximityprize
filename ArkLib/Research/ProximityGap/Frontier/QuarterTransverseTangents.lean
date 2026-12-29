/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Quarter-Rate Transverse Tangent Safety Arithmetic

Formalizes the collinear core-union inequality, exact transverse gaps
`g_3, g_4, g_5`, three-head collinearity condition, residual surface cutoff
check, and final budget margin at rate `1/4`, `n = 2^30`, `d = 268435455`,
and `t = 543801824`.

Main results:
- `quarter_transverse_union_ineq`: from `a*(a+1)*U ≥ 2*a*j*C - j*(j-1)*(d-h)`
  and `a*(a+1) ≤ j*(j-1)` with `0 ≤ h`, deduce
  `a*(a+1)*U ≥ (2*a*j*C - j*(j-1)*d) + a*(a+1)*h`.
- `quarter_transverse_three_gaps`: verifies exact integer gaps
  `g_3 = 27722887`, `g_4 = 114891153`, `g_5 = 119511592`.
- `quarter_transverse_collinearity`: `n + 2*d < 3*C` at `C = t - 255`.
- `quarter_transverse_cutoff`: `37338 * 70 + 38 * 909 < 2802951`.
- `quarter_transverse_budget`: `2146244663 + 1238985 = 2*n` and
  `2146244663 < 2*n`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Since `a*(a+1) ≤ j*(j-1)` and `0 ≤ h`, the polynomial-direction degree `h`
adds at least `h` to the rounded core-union lower bound. -/
theorem quarter_transverse_union_ineq (a j C d h U : ℤ)
    (hh : 0 ≤ h) (haj : a * (a + 1) ≤ j * (j - 1))
    (hU : 2 * a * j * C - j * (j - 1) * (d - h) ≤ a * (a + 1) * U) :
    (2 * a * j * C - j * (j - 1) * d) + a * (a + 1) * h ≤ a * (a + 1) * U := by
  have hmul : a * (a + 1) * h ≤ j * (j - 1) * h :=
    mul_le_mul_of_nonneg_right haj hh
  linarith

/-- Exact transverse tangent gaps `g_3, g_4, g_5` at `n = 2^30`,
`d = 268435455`, `t = 543801824`, and `C = t - 255`. -/
theorem quarter_transverse_three_gaps :
    let n : ℕ := 2 ^ 30
    let d : ℕ := 268435455
    let t : ℕ := 543801824
    let C : ℕ := t - 255
    let u (j : ℕ) : ℕ :=
      let a : ℕ := j / 2
      let num : ℕ := 2 * a * j * C - j * (j - 1) * d
      let den : ℕ := a * (a + 1)
      (num + den - 1) / den
    t + u 3 - n - d = 27722887 ∧
    t + u 4 - n - d = 114891153 ∧
    t + u 5 - n - d = 119511592 := by
  norm_num

/-- All triples of rich heads at `C = t - 255` are collinear because
`3 * C > n + 2 * d`. -/
theorem quarter_transverse_collinearity :
    let n : ℕ := 2 ^ 30
    let d : ℕ := 268435455
    let t : ℕ := 543801824
    let C : ℕ := t - 255
    n + 2 * d < 3 * C := by
  norm_num

/-- Any surviving factor above the cutoff `2,802,951` exceeds
`37338 * 70 + 38 * 909` and therefore divides the residual surface. -/
theorem quarter_transverse_cutoff :
    37338 * 70 + 38 * 909 < 2802951 := by
  norm_num

/-- Final worst-case allocation bound `2,146,244,663` leaves `1,238,985`
labels below the budget `2 * n = 2^31`. -/
theorem quarter_transverse_budget :
    let n : ℕ := 2 ^ 30
    2146244663 + 1238985 = 2 * n ∧
    2146244663 < 2 * n := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier
