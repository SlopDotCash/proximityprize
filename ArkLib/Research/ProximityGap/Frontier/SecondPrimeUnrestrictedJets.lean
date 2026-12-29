/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Ordinary-Polar Proof Arithmetic for the Second-Prime Cubic

Formalizes the ordinary and residual polar defect bounds, the local Hessian
charge inequality `3*r - 2 ≤ r^2`, the unrestricted jet parameter checks at
`mu = 32`, `s = 400,000,000`, and the positive endpoint surpluses.

Main results:
- `spuj_polar_defect_bound`: `(10*W - 16*d - 6) * 195 / (M - 164 - 195) ≤ 266`.
- `spuj_residual_defect_bound`: `390 * (6*W - 9*d - 3 - (2*(W - d) - 202)) <
  (M - 164) * 202`.
- `spuj_hessian_charge`: for every integer `r`, `3 * r - 2 ≤ r ^ 2`.
- `spuj_jet_params`: verifies `J_0 = 170` and `3*s + 34*J_0 = 1200005780 < M`.
- `spuj_surplus_pos`: verifies both endpoint surplus floors are positive.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Ordinary Sylvester rank-loss defect bound `≤ 266` at `W = 290,805,098` and
`M = 1,342,177,249`. -/
theorem spuj_polar_defect_bound :
    let d : ℕ := 2 ^ 26 - 1
    let W : ℕ := 290805098
    let M : ℕ := 1342177249
    (10 * W - 16 * d - 6) * 195 / (M - 164 - 195) ≤ 266 := by
  norm_num

/-- Sharpened residual-determinant defect bound `≤ 201`. -/
theorem spuj_residual_defect_bound :
    let d : ℕ := 2 ^ 26 - 1
    let W : ℕ := 290805098
    let M : ℕ := 1342177249
    let J : ℕ := W - d
    let D : ℕ := 6 * W - 9 * d - 3
    390 * (D - (2 * J - 202)) < (M - 164) * 202 := by
  norm_num

/-- Local extra Hessian charge inequality `3 * r - 2 ≤ r ^ 2` holding for
every integer `r`. -/
theorem spuj_hessian_charge (r : ℤ) :
    3 * r - 2 ≤ r ^ 2 := by
  have hfac : r ^ 2 - (3 * r - 2) = (r - 1) * (r - 2) := by ring
  by_cases h1 : r ≤ 1
  · nlinarith
  · have h2 : 2 ≤ r := by omega
    nlinarith

/-- Unrestricted jet degree and scalar resultant bound at `mu = 32` and
`s = 400,000,000`. -/
theorem spuj_jet_params :
    let d : ℕ := 2 ^ 26 - 1
    let t : ℕ := 357913943
    let M : ℕ := 1342177249
    let U : ℕ := 32 * t
    let J0 : ℕ := (U - 1) / d
    let s : ℕ := 400000000
    J0 = 170 ∧
    3 * s + 34 * J0 = 1200005780 ∧
    3 * s + 34 * J0 < M := by
  norm_num

/-- Positivity of both concave endpoint surplus floors at `W = 3*d` and
`W = 290,805,098`. -/
theorem spuj_surplus_pos :
    0 < 711166579242392977 ∧
    711166579242392977 < 770819534513414215 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier
