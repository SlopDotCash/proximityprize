/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# First-Prime Quarter-Rate Safety at 447,392,427 Errors

Formalizes the exact double-interpolation surplus, residual component caps,
secant overlap contradiction, and characteristic/range checks for the
first-prime quarter-rate theorem at `n = 2^30`, `k = 2^28`, `d = k - 1`,
`e = 447,392,427`, and `t = 626,349,397`.

Main results:
- `quarter_two_rich_params`: verifies `Delta = 2`, `h = 268435458`, and
  `h * Delta - (n - 2 * d) = 2`.
- `quarter_two_rich_Q2_coeffs`: verifies
  `∑ j ∈ Finset.range 4, (17 - j) * (2 * t - j * d) = 50 * n + 357913988`.
- `quarter_two_rich_residual_caps`: verifies `805314678 < n + 1`,
  `984271648 < n + 1`, and `357913923 > e / 2 + 1`.
- `quarter_two_rich_overlap_excl`: verifies `2 * (e + 1) = 894784856 < n + 1`,
  `n - 2 * (t - 1) + 3 * d = t`, and `89478488 < 357913923`.
- `quarter_two_rich_range_counts`: verifies the error count (`44,739,244`),
  budget count (`89,478,488`), and discriminant degree (`1,968,526,676 <
  2,013,265,921`).
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Exact `Delta = 2`, `h = 268435458`, and `Q_1` surplus `2`. -/
theorem quarter_two_rich_params :
    let n : ℕ := 2 ^ 30
    let k : ℕ := 2 ^ 28
    let d : ℕ := k - 1
    let e : ℕ := 447392427
    let t : ℕ := n - e
    let h : ℕ := 1 + (n - 2 * d) / 2
    3 * t - 3 * d - n = 2 ∧
    h = 268435458 ∧
    h * 2 - (n - 2 * d) = 2 := by
  norm_num

/-- Exact coefficient count `50 * n + 357913988` for the value-cubic
interpolant `Q_2`. -/
theorem quarter_two_rich_Q2_coeffs :
    let n : ℕ := 2 ^ 30
    let d : ℕ := 2 ^ 28 - 1
    let t : ℕ := n - 447392427
    (∑ j ∈ Finset.range 4, (17 - j) * (2 * t - j * d)) = 50 * n + 357913988 := by
  norm_num [Finset.sum_range_succ]

/-- Residual component caps for `i = 0, 1` common secants and minimum
population `357,913,923 > e / 2 + 1` per secant when `i = 2`. -/
theorem quarter_two_rich_residual_caps :
    let n : ℕ := 2 ^ 30
    let e : ℕ := 447392427
    let h : ℕ := 268435458
    3 * h + 32 + 16 + 2 * 4128 = 805314678 ∧
    805314678 < n + 1 ∧
    (e + 1) + 2 * h + 32 + 16 + 2 * 4128 = 984271648 ∧
    984271648 < n + 1 ∧
    n + 1 - (e + 1) - (h + 16) = 357913923 ∧
    e / 2 + 1 < 357913923 := by
  norm_num

/-- Two-secant overlap equality and constant-direction label cap
`89,478,488 < 357,913,923`. -/
theorem quarter_two_rich_overlap_excl :
    let n : ℤ := 2 ^ 30
    let d : ℤ := 2 ^ 28 - 1
    let e : ℤ := 447392427
    let t : ℤ := n - e
    2 * (e + 1) = 894784856 ∧
    894784856 < n + 1 ∧
    n - 2 * (t - 1) + 3 * d = t ∧
    n - 2 * (t - 1) + d + 1 = 89478488 ∧
    89478488 < 357913923 := by
  norm_num

/-- Machine-checked error/budget counts and discriminant degree bound below
`2,013,265,921`. -/
theorem quarter_two_rich_range_counts :
    447392427 - 402653184 + 1 = 44739244 ∧
    894784857 - 805306370 + 1 = 89478488 ∧
    2 * (1252698793 - 268435455) = 1968526676 ∧
    1968526676 < 2013265921 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier
