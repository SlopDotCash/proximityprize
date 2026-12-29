/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Half List Cubic Primary

Exact half-rate `88 / 125` agreement constants, error counts, and surplus
checks from `docs/research/proximity-gap/half-list-cubic-primary.md`.

Main results:
- `hlcp_params`: exact scaled comparison `R = 1/2 < s = 88/125 < 1411/2000 < 1`
  (`1000 < 1408 < 1411 < 2000`).
- `hlcp_error_count`: at length `n = 2^30`, `317827579` errors leaves
  `755914245` agreements, satisfying `125 * 755914245 >= 88 * 2^30`.
- `hlcp_list_caps`: `1800018 > 1200018 > 600000` and `1800018 = 3 * 600000 + 18`.
- `hlcp_surplus_pos`: both reported normalized surpluses `15557` and `103929`
  are strictly positive with `15557 < 103929`.
- `hlcp_quartic_split`: for `c + 2 * l + q <= e` with `l >= R` and `q >= 2 * R`,
  we have `4 * R <= e`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Exact ordering of rate and agreement thresholds scaled by `2000`. -/
theorem hlcp_params :
    1000 < 1408 ∧ 1408 < 1411 ∧ 1411 < 2000 ∧ 125 * 1408 = 88 * 2000 := by
  decide

/-- At `n = 2^30`, `317827579` safe errors satisfies the `88 / 125` agreement threshold. -/
theorem hlcp_error_count :
    let n : ℕ := 2 ^ 30
    let E : ℕ := 317827579
    let A : ℕ := n - E
    A = 755914245 ∧ 88 * n ≤ 125 * A := by
  norm_num

/-- Exact list-size bound identities. -/
theorem hlcp_list_caps :
    1800018 = 3 * 600000 + 18 ∧ 1200018 < 1800018 ∧ 600000 < 1200018 := by
  decide

/-- Both reported normalized surpluses are strictly positive and ordered. -/
theorem hlcp_surplus_pos :
    0 < 15557 ∧ 15557 < 103929 := by
  decide

/-- Quartic weight lower bound: `c + 2*l + q <= e` with `l >= R, q >= 2*R` gives `4*R <= e`. -/
theorem hlcp_quartic_split (c l q R e : ℕ)
    (hl : R ≤ l) (hq : 2 * R ≤ q) (hsum : c + 2 * l + q ≤ e) :
    4 * R ≤ e := by
  omega

end ArkLib.Research.ProximityGap.Frontier
