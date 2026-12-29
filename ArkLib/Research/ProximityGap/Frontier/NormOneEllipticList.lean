/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/

import Mathlib.Tactic

set_option autoImplicit false

/-!
# Exact Sixteenth-Rate List Threshold at Length 8,192

Exact threshold, field-budget, pair-bound, and MCA checks from
`norm-one-elliptic-list.md`.
-/

namespace ArkLib.Research.ProximityGap.Frontier.NormOneEllipticList

/-- Field budget check for `F_{8191^10}`: `8191 ≡ 3 (mod 4)`,
`8191 + 1 = 8192 = 2^13`, and `floor(8191^10 / 2^128) = 3`. -/
theorem field_order_and_budget :
    (8191 : ℕ) % 4 = 3 ∧
      8191 + 1 = (2 : ℕ) ^ 13 ∧
      (8191 : ℕ) ^ 10 / 2 ^ 128 = 3 := by
  norm_num

/-- Six disjoint 511-point fibers cover `3066` sites, leaving `5126` sites
which distribute as `(1282, 1282, 1281, 1281)`, giving exact hit counts
`(2815, 2815, 2814, 2814)`. -/
theorem fiber_and_agreement_counts :
    6 * (511 : ℕ) = 3066 ∧
      8192 - 6 * 511 = 5126 ∧
      3 * 511 + 1282 = 2815 ∧
      3 * 511 + 1281 = 2814 ∧
      8192 - 2814 = 5378 ∧
      8192 - 2815 = 5377 := by
  norm_num

/-- Safety at `5377` errors: four words of degree at most `511` can have at
most `8192 + 6 * 511 = 11258` total hits, strictly below `4 * 2815 = 11260`. -/
theorem safety_at_5377_errors {total : ℕ} (h : total ≤ 8192 + 6 * 511) :
    ¬ (4 * 2815 ≤ total) := by
  omega

/-- Operational list supremum simplifies to `5378 / 8192 = 2689 / 4096`. -/
theorem list_supremum_fraction :
    (5378 : ℚ) / 8192 = 2689 / 4096 := by
  norm_num

/-- All-domain MCA staircase and spike criterion at `n = 8192, k = 512, B = 3`:
`k + 3 * (B - 1) <= n` and `k + B + 1 <= n`. -/
theorem mca_criterion_holds :
    512 + 3 * (3 - 1) ≤ (8192 : ℕ) ∧ 512 + 3 + 1 ≤ (8192 : ℕ) := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.NormOneEllipticList
