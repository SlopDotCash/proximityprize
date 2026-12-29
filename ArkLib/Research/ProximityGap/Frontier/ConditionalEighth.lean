/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Conditional Eighth

Exact surplus, margin, and monotonicity checks from the eighth-rate
conditional interpolation analysis (`docs/research/proximity-gap/conditional-eighth.md`).

Main results:
- `ce_params`: exact eighth-rate parameters `n = 2^30`, `k = 2^27`, `D = k - 1`,
  primary cutoff `L4 = 1428486351420`, and contact margin `2243239 > 0`.
- `ce_aux_surplus`: exact verification that the reported auxiliary surplus
  `998783725455892186251920484986` is strictly positive and strictly dominates
  the minimum deletion-test margin `88776434684690304809488`.
- `ce_q1_degree_caps`: the eight allowed degree caps for `q = 1`
  `(34, 32, 30, 27, 24, 19, 14, 7)` are strictly decreasing.
- `ce_q2_degree_caps`: the four allowed degree caps for `q = 2`
  `(21, 16, 10, 3)` are strictly decreasing.
- `ce_higher_q_coverage`: for any `(d, w, q)` with `q >= 3`, `w >= 4 * q`, and
  `d >= q`, the triple dominates the final test `(3, 12, 2)` componentwise.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Exact eighth-rate parameters and primary contact margin. -/
theorem ce_params :
    let n : ℕ := 2 ^ 30
    let k : ℕ := 2 ^ 27
    let D : ℕ := k - 1
    let L4 : ℕ := 1428486351420
    n = 8 * k ∧ D = 134217727 ∧ D < L4 ∧ (0 : ℕ) < 2243239 := by
  norm_num

/-- Auxiliary surplus is strictly positive and strictly exceeds the minimum test margin. -/
theorem ce_aux_surplus :
    let surplus : ℕ := 998783725455892186251920484986
    let minMargin : ℕ := 88776434684690304809488
    0 < minMargin ∧ minMargin < surplus := by
  norm_num

/-- The eight `q = 1` degree caps are strictly decreasing. -/
theorem ce_q1_degree_caps :
    34 > 32 ∧ 32 > 30 ∧ 30 > 27 ∧ 27 > 24 ∧ 24 > 19 ∧ 19 > 14 ∧ 14 > 7 := by
  decide

/-- The four `q = 2` degree caps are strictly decreasing. -/
theorem ce_q2_degree_caps :
    21 > 16 ∧ 16 > 10 ∧ 10 > 3 := by
  decide

/-- Every triple `(d, w, q)` with `q >= 3`, `w >= 4*q`, `d >= q` dominates `(3, 12, 2)`. -/
theorem ce_higher_q_coverage (d w q : ℕ) (hq : 3 ≤ q) (hw : 4 * q ≤ w) (hd : q ≤ d) :
    3 ≤ d ∧ 12 ≤ w ∧ 2 ≤ q := by
  omega

end ArkLib.Research.ProximityGap.Frontier
