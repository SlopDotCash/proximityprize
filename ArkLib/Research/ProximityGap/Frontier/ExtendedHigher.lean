/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# ExtendedHigher

Standalone arithmetic and exact-margin checks from `extended-higher.md`.
All statements are proved directly over `Nat` without extra imports.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.ExtendedHigher

/-- Half-rate parameters: `n = 2^30`, `D = 2^29 - 1`, `A = 722,382,500`,
`gamma = A - D + 4 = 185,511,593`. -/
def n : ℕ := 2 ^ 30
def D : ℕ := 2 ^ 29 - 1
def A : ℕ := 722382500
def gamma : ℕ := A - D + 4

theorem parameter_identities :
    gamma = 185511593 ∧ 3 * gamma > D ∧ n ≤ 6 * A ∧ n ≤ 10 * (A - D - 1) := by
  decide

/-- Cofactor charge in the quadratic degree-27 test is strictly below required population `R`. -/
theorem cofactor_charge_below_R :
    56150301429112978194354952270512128000 <
    146759943553630590310599705471681762236 := by
  norm_num

/-- Exact margin check for `mu >= 87`: `ceil(S / M) - gamma = 376,865 > 0`. -/
theorem mu_87_margin_exact :
    let S := 307359171494423235884074162377457194402847413050
    let M := 1653460228755413923583838839072089336418
    (S + M - 1) / M - gamma = 376865 := by
  dsimp only
  norm_num [gamma, A, D]

/-- Both population bounds in the opening table are strictly below the BLS scalar budget. -/
theorem table_populations_below_budget :
    let B := 154095187621958656428822154526901524485
    2757673701524337802215264121855672374 < B ∧
    2843267528633303010229784037129453612 < B := by
  norm_num

/-- Retained degree/grade check at `(w, d) = (11, 27)`:
with `mu <= 87` and `r >= 4`, `3 * d0 + 2 * r <= 87` forces `d0 <= 26`. -/
theorem retained_degree_cap_27 (d0 r : ℕ) (hr : 4 ≤ r) (hmu : 3 * d0 + 2 * r ≤ 87) :
    d0 ≤ 26 := by
  omega

/-- Cofactor level check: `v = 34,983,000 < D + 1 - 2600`. -/
theorem cofactor_level_below_cap :
    34983000 < D + 1 - 2600 := by
  decide

end ArkLib.Research.ProximityGap.Frontier.ExtendedHigher
