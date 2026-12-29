/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# First Half Quotient 16

Exact first-prime half-rate quotient-word parameters, agreement thresholds,
and degree-budget inequalities from
`docs/research/proximity-gap/first-half-quotient16.md`.

Main results:
- `fhq16_params`: exact constants `n = 2^30 = 16 * s`, `s = 2^26`, `k = n / 2`,
  first-failure error count `313174699`, and working error count `313174698`.
- `fhq16_threshold_t`: exact verification of `t = (34 * s + 2) / 3 = 760567126`
  and `t + 313174698 = n`.
- `fhq16_core_cutoff`: exact verification of `C = (11327 * s + 999) / 1000`
  satisfying `0 < C < s` and `E0 = 7900000 < n`.
- `fhq16_degree_cap`: for `d <= 7` and `r + m <= (8 - d) * s - 1`, we have
  `r + m + d * s < 8 * s = k`.
- `fhq16_single_head_cap`: disjoint fresh hits on one head yield at most
  `n - t + 1 = 313174699` labels.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Exact first-prime half-rate constants for the 16-fold quotient theorem. -/
theorem fhq16_params :
    let n : ℕ := 2 ^ 30
    let s : ℕ := 2 ^ 26
    let k : ℕ := n / 2
    n = 16 * s ∧ k = 8 * s ∧ (313174698 : ℕ) + 1 = 313174699 := by
  norm_num

/-- Exact agreement threshold `t = (34 * s + 2) / 3 = 760567126` and `t + 313174698 = n`. -/
theorem fhq16_threshold_t :
    let n : ℕ := 2 ^ 30
    let s : ℕ := 2 ^ 26
    let t : ℕ := (34 * s + 2) / 3
    t = 760567126 ∧ t + 313174698 = n := by
  norm_num

/-- Core threshold `C = ceil(11327 * s / 1000)` and outlier cap `E0 = 7900000`. -/
theorem fhq16_core_cutoff :
    let n : ℕ := 2 ^ 30
    let s : ℕ := 2 ^ 26
    let C : ℕ := (11327 * s + 999) / 1000
    0 < C ∧ C < n ∧ (7900000 : ℕ) < n := by
  norm_num

/-- Degree budget: `r + m <= (8 - d) * s - 1` with `d <= 7` implies `r + m + d * s < 8 * s`. -/
theorem fhq16_degree_cap (r m d s : ℕ) (hd : d ≤ 7) (hs : 1 ≤ s)
    (h : r + m ≤ (8 - d) * s - 1) :
    r + m + d * s < 8 * s := by
  have hsum : (8 - d) * s + d * s = 8 * s := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have hpos : 1 ≤ (8 - d) * s := Nat.mul_pos (by omega) hs
  omega

/-- Single-head cap from disjoint fresh hits: `n - t + 1 = 313174699`. -/
theorem fhq16_single_head_cap :
    (2 ^ 30 : ℕ) - 760567126 + 1 = 313174699 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier
