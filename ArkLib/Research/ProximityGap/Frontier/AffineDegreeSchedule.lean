/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Affine Degree Schedule

Exact parameters, fixed-support margins, and signed-quotient degree-range
bounds from the high-degree weight-11 half-rate exclusion
(`docs/research/proximity-gap/affine-degree-schedule.md`).

Main results:
- `ads_params`: exact half-rate constants `n = 2^30`, `D = 2^29 - 1`,
  `A = 722298000`, `gamma = A - D + 4`, and residual requirement `R`.
- `ads_marking_margins`: for each jet degree `d in {25, 26, 27, 28}`, the least
  certified marking is strictly at most `A = 722298000`, with exact minimum
  margin `17` at `d = 25`.
- `ads_charge_ceiling`: each proper-section charge in the table is strictly
  positive and bounded above by `1630667688816609175110538803047301120`.
- `ads_nu_range`: for an actual degree-`d` monomial with positive-slot degree
  `x <= weight = 11`, the grade `nu = d + x` satisfies `d <= nu <= d + 11`.
- `ads_excess_identity`: `Delta = delta + e` with `delta = d * D - 11` and `e >= 0`
  satisfies `Delta + 11 = d * D + e` when `11 <= d * D`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Exact half-rate parameter identities for the weight-11 affine degree schedule. -/
theorem ads_params :
    let n : ℕ := 2 ^ 30
    let D : ℕ := 2 ^ 29 - 1
    let A : ℕ := 722298000
    let gamma : ℕ := A - D + 4
    let R : ℕ := 146759943553630590310599705471681762236
    n = 1073741824 ∧ D = 536870911 ∧ gamma = 185427093 ∧ 0 < R := by
  norm_num

/-- Certified markings at `d = 25..28` are all at most `722298000` with min margin `17`. -/
theorem ads_marking_margins :
    let A : ℕ := 722298000
    A - 722297983 = 17 ∧
    722282662 ≤ A ∧
    722217895 ≤ A ∧
    722196638 ≤ A ∧
    722196638 < 722217895 ∧ 722217895 < 722282662 ∧ 722282662 < 722297983 := by
  norm_num

/-- Largest proper-section charge table entries are positive and capped by the `d = 26` entry. -/
theorem ads_charge_ceiling :
    let c25 : ℕ := 1556767092019282089647514667045355520
    let c26 : ℕ := 1630667688816609175110538803047301120
    let c27 : ℕ := 341901533715752104504462945629241344
    let c28 : ℕ := 355326108126224397077297544994750464
    0 < c28 ∧ c27 < c28 ∧ c28 < c25 ∧ c25 < c26 := by
  norm_num

/-- Weight-11 grade bound: `d <= nu <= d + 11` when `nu = d + x` and `x <= 11`. -/
theorem ads_nu_range (d x : ℕ) (hx : x ≤ 11) :
    d ≤ d + x ∧ d + x ≤ d + 11 := by
  omega

/-- Discounted-degree decomposition `Delta = (d * D - 11) + e` yields `Delta + 11 = d * D + e`. -/
theorem ads_excess_identity (d D e Delta : ℕ) (h11 : 11 ≤ d * D)
    (hD : Delta = (d * D - 11) + e) :
    Delta + 11 = d * D + e := by
  omega

end ArkLib.Research.ProximityGap.Frontier
