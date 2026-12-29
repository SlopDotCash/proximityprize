/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/

import Mathlib.Tactic

set_option autoImplicit false

/-!
# Exceptional Site for Each Polynomial Head (Many-Head Seam Attack)

Exact parameter, table, and sharpness checks from `many-head-seam-attack.md`
at `n = 2^30`.
-/

namespace ArkLib.Research.ProximityGap.Frontier.ManyHeadSeamAttack

/-- All three second-prime seam-attack rows satisfy
`k + m * private + leftover = n`, `m * (e + 1) = bad_scalars`, and
`bad_scalars > 2 * n`. -/
theorem second_prime_seam_rows :
    let n : ℕ := 2 ^ 30
    (n / 2 + 5 * 107374182 + 2 = n ∧ 5 * (429496730 + 1) = 2147483655 ∧
        2 * n < 2147483655) ∧
      (n / 4 + 4 * 201326592 + 0 = n ∧ 4 * (603979776 + 1) = 2415919108 ∧
        2 * n < 2415919108) ∧
      (n / 8 + 4 * 234881024 + 0 = n ∧ 4 * (704643072 + 1) = 2818572292 ∧
        2 * n < 2818572292) := by
  norm_num

/-- Predecessor check for the sharpness theorem (`e = e_0 - 1`): if at most
two cores have size `>= t - 1`, then `2 * (e + 1) + 2 * (1 + e / 2) <= 3 * e + 4`,
which is strictly below `2 * n` at both rates `1/4` and `1/8`. -/
theorem two_large_cores_below_budget :
    let n : ℕ := 2 ^ 30
    let e4 := 603979775
    let e8 := 704643071
    2 * (e4 + 1) + 2 * (1 + e4 / 2) ≤ 3 * e4 + 4 ∧ 3 * e4 + 4 < 2 * n ∧
      2 * (e8 + 1) + 2 * (1 + e8 / 2) ≤ 3 * e8 + 4 ∧ 3 * e8 + 4 < 2 * n := by
  norm_num

/-- Three large cores plus at most seven exceptional labels stay strictly
below `2 * n` at both predecessor counts `e4 = 603979775` and
`e8 = 704643071`. -/
theorem three_large_cores_plus_seven :
    let n : ℕ := 2 ^ 30
    3 * (603979775 + 1) + 7 < 2 * n ∧ 3 * (704643071 + 1) + 7 < 2 * n := by
  norm_num

/-- When `b = k - s` and `e = 3 * (n - k) / 4 - 1`, the fourth-core deficit
expression satisfies `4 * (n - e) - n - 3 * b + 1 = 5 + 3 * s` at both
`k = n / 4` and `k = n / 8`. -/
theorem fourth_core_deficit_identity {s : ℤ} :
    let n : ℤ := 2 ^ 30
    let k4 := n / 4
    let e4 := 3 * (n - k4) / 4 - 1
    let k8 := n / 8
    let e8 := 3 * (n - k8) / 4 - 1
    4 * (n - e4) - n - 3 * (k4 - s) + 1 = 5 + 3 * s ∧
      4 * (n - e8) - n - 3 * (k8 - s) + 1 = 5 + 3 * s := by
  dsimp
  constructor <;> ring

/-- Allocation condition in the general construction: if `r = t - k` and
`m * r <= n - k`, then `k + m * r <= n`. -/
theorem site_allocation_fits {n k m t : ℕ} (hkt : k ≤ t)
    (h : m * (t - k) ≤ n - k) (hkn : k ≤ n) :
    k + m * (t - k) ≤ n := by
  omega

end ArkLib.Research.ProximityGap.Frontier.ManyHeadSeamAttack
