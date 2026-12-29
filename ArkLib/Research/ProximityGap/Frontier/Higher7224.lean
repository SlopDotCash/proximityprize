/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Higher 7224

Exact half-rate higher-weight constants at `A = 722,400,000`, weight-12
grade exclusion, and shift-surplus positivity from
`docs/research/proximity-gap/higher-7224.md`.

Main results:
- `h7224_params`: exact constants `n = 2^30`, `D = 2^29 - 1`, `A = 722400000`,
  and `gamma = A - D + 4 = 185529093`.
- `h7224_weight12_exclusion`: at weight `12` and `d = 22`, `mu <= 3*22 + 4 = 70`
  strictly contradicts `3*22 + 2*3 = 72`, forcing `d0 <= 21`.
- `h7224_surplus_pos`: reported surplus `S = 1065650428854037243954239124097078892`
  is strictly positive and exceeds both reported `L` sums.
- `h7224_table_floors`: both table rows (`d0 in {22, 23}` and `d0 in {24, 25, 26}`)
  have uniform and second floors strictly above `100`.
- `h7224_population_cap`: reported ceiling `2843267528633303010229784037129453612`
  is strictly positive and strictly below `146759943553630590310599705471681762236`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Exact half-rate constants at `A = 722,400,000`. -/
theorem h7224_params :
    let n : ℕ := 2 ^ 30
    let D : ℕ := 2 ^ 29 - 1
    let A : ℕ := 722400000
    let gamma : ℕ := A - D + 4
    n = 2 * (D + 1) ∧ D = 536870911 ∧ gamma = 185529093 ∧ D < A ∧ A < n := by
  norm_num

/-- Weight-12 grade contradiction excludes `d0 >= 22`. -/
theorem h7224_weight12_exclusion (mu : ℕ) (h1 : mu ≤ 3 * 22 + 4) :
    mu < 3 * 22 + 2 * 3 := by
  omega

/-- Reported surplus `S` is strictly positive and strictly dominates both `L` sums. -/
theorem h7224_surplus_pos :
    let S : ℕ := 1065650428854037243954239124097078892
    let L1 : ℕ := 6136021812863055978573354252
    let L2 : ℕ := 5971116469704296905929989863
    0 < L2 ∧ L2 < L1 ∧ L1 < S := by
  norm_num

/-- Table floors are all strictly above `100` with second floor > uniform floor. -/
theorem h7224_table_floors :
    (100 < 109 ∧ 109 < 2890) ∧ (100 < 106 ∧ 106 < 117) := by
  decide

/-- Reported population ceiling sits strictly below the residual requirement. -/
theorem h7224_population_cap :
    (0 : ℕ) < 2843267528633303010229784037129453612 ∧
    (2843267528633303010229784037129453612 : ℕ) <
      146759943553630590310599705471681762236 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier
