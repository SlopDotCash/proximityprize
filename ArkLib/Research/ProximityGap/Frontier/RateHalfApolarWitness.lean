/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/

import Mathlib.Tactic

set_option autoImplicit false

/-!
# Polynomial Certificate for the Apolar Predecessor Argument

Core degree and count inequalities from `rate-half-apolar-witness.md` at
`n = 4 * h = 2^30`, `e = h - 1`, and `d = 2 * h - 1`.
-/

namespace ArkLib.Research.ProximityGap.Frontier.RateHalfApolarWitness

/-- In the determinant degree bound `(d - 2 * r + 2) * l <= r` with
`d = 2 * h - 1` and `r <= e = h - 1`, we have `d - 2 * r + 2 >= 3`, hence
`3 * l <= r <= e`. -/
theorem determinant_bound_implies_three_l {h r l : ℕ}
    (hr : r ≤ h - 1) (hh : 1 ≤ h)
    (hdet : (2 * h - 1 - 2 * r + 2) * l ≤ r) :
    3 * l ≤ h - 1 := by
  have hcoef : 3 ≤ 2 * h - 1 - 2 * r + 2 := by omega
  have hmul : 3 * l ≤ (2 * h - 1 - 2 * r + 2) * l := Nat.mul_le_mul_right l hcoef
  omega

/-- Global degree obstruction: from `3 * l <= h - 1`, the bound
`M <= 3 * l + 4` gives `M <= h + 3` for `h >= 1`. -/
theorem bad_scalars_at_most_h_plus_three {h l M : ℕ}
    (hh : 1 ≤ h) (h3l : 3 * l ≤ h - 1) (hM : M ≤ 3 * l + 4) :
    M ≤ h + 3 := by
  omega

/-- For `n = 4 * h`, `e = h - 1`, `d = 2 * h - 1`, and `r <= e`, the
coordinate degree of `U = W^4 * K / S` is `b = n + 4 * (r - 2 - d) <= -8`. -/
theorem section_coord_degree_le_neg_eight {h r : ℤ} (hr : r ≤ h - 1) :
    let n := 4 * h
    let d := 2 * h - 1
    n + 4 * (r - 2 - d) ≤ -8 := by
  dsimp
  linarith

/-- At the next radius `e + 1 = h`, the two-head construction takes disjoint
sets of `h + 1` coordinates, leaving complement vanisher degree
`n - 2 * (h + 1) = 2 * h - 2`, and producing `2 * (h + 1) = 2 * h + 2`
distinct bad scalars. -/
theorem two_head_complement_and_scalars {h : ℕ} (hh : 1 ≤ h) :
    4 * h - 2 * (h + 1) = 2 * h - 2 ∧ 2 * (h + 1) = 2 * h + 2 := by
  omega

/-- For `n = 2^30`, `h = n / 4 = 2^28`, the predecessor threshold is
`h + 3 = 268435459` and the next-radius count is `2 * h + 2 = 536870914`. -/
theorem production_thresholds_n30 :
    let h := (2 : ℕ) ^ 28
    h + 3 = 268435459 ∧ 2 * h + 2 = 536870914 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.RateHalfApolarWitness
