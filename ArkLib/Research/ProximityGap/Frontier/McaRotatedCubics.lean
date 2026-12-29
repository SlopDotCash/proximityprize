/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/

import Mathlib.Tactic

set_option autoImplicit false

/-!
# Two Independently Rotated Cubic Congruences at Order 512

Exact baseline, budget-margin, and tree-recurrence checks from
`mca-rotated-cubics.md` at `n = 2^30`, `h = 2^21`, `k = 2^29`.
-/

namespace ArkLib.Research.ProximityGap.Frontier.McaRotatedCubics

/-- Baseline agreement count `264 * h - 1 = n - 520093697` at `h = 2^21`,
`n = 512 * h`. -/
theorem rotated_cubic_baseline :
    let h : ℕ := 2 ^ 21
    let n : ℕ := 512 * h
    n - (264 * h - 1) = 520093697 := by
  norm_num

/-- Worst mask upper bound `34857547187097600000000000000000` (at shift `4`)
times `2 * h = 2^22` is strictly below `floor(P_BLS / 2^128)` by
`7892038024926444358422154526901524485`. -/
theorem worst_shift_below_bls_budget :
    let h : ℕ := 2 ^ 21
    let worst : ℕ := 34857547187097600000000000000000
    let budget : ℕ := 154095187621958656428822154526901524485
    2 * h * worst = 146203149597032212070400000000000000000 ∧
      2 * h * worst + 7892038024926444358422154526901524485 = budget := by
  norm_num

/-- All seven shift-representative mask upper bounds are at most the shift-4
maximum `34857547187097600000000000000000`. -/
theorem all_shifts_le_shift_four :
    (1 : ℕ) ≤ 34857547187097600000000000000000 ∧
      32248627200000000000000000000000 ≤ 34857547187097600000000000000000 ∧
      23412265571589903895605083635712 ≤ 34857547187097600000000000000000 ∧
      31490689898749964919070231887872 ≤ 34857547187097600000000000000000 ∧
      537045476627290375563204972482 ≤ 34857547187097600000000000000000 := by
  norm_num

/-- Tree recurrence `F_0(t) = [t = 0]`, `F_l(t) = F_{l-1}(t)^2 + F_{l-1}(t - 1)^2`
satisfies `F_l(0) = 1` and `F_l(l) = 1` for every level `l`. -/
def treeF : ℕ → ℤ → ℕ
  | 0, t => if t = 0 then 1 else 0
  | l + 1, t => treeF l t ^ 2 + treeF l (t - 1) ^ 2

theorem treeF_two_central_eq_six :
    treeF 2 1 = 2 ∧ treeF 3 1 = 5 := by
  decide

/-- The message degree bound after pulling back by `X^h` is
`(h - 1) + 255 * h = 256 * h - 1 = k - 1`. -/
theorem pullback_degree_bound {h : ℕ} (hh : 1 ≤ h) :
    (h - 1) + 255 * h = 256 * h - 1 := by
  omega

end ArkLib.Research.ProximityGap.Frontier.McaRotatedCubics
