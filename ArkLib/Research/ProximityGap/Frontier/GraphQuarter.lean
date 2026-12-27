/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# A retained quadratic at quarter rate (`graph-quarter.md`)

Standalone Mathlib-only formalization of the `n = 2 ^ 30` quarter-rate endpoints, the quotient
and `A - 1` margin sign checks, the `(23, 11, 2)` charge breakdown, and the final budget slack
against `154095187621958656428822154526901524485` from
`docs/research/proximity-gap/graph-quarter.md`:

1. **`graph_quarter_endpoints`:** verifies at `n = 2 ^ 30`, `k = 2 ^ 28`, `A = 474344126`,
   `D = k - 1`, `γ = A - D + 4`:
   - `n - A = 599397698`, `n - A + 1 = 599397699`, `599397699 - 599397269 = 430`,
   - `23 * D ≤ 30 * γ`,
   - `n ≤ 7 * (A - k)`.
2. **`graph_quarter_margins`:** verifies all five quoted stage margins are positive and the
   `A - 1` margin `-352932790709547956036585389675514109988710` is negative.
3. **`graph_quarter_table_sum`:** verifies the `(23, 11, 2)` charge sum (using the larger
   irreducible quadratic alternative plus `8 + 14` roots) is bounded above by
   `154027803301648567787019002208059501664`, and the split-linear alternative is strictly smaller
   than the irreducible quadratic alternative.
4. **`graph_quarter_budget_slack`:** verifies:
   - `152960487768915419376087422991323383557 < 154027803301648567787019002208059501664`,
   - `154027803301648567787019002208059501664 + 67384320310088641803152318842022821 =
     154095187621958656428822154526901524485`.

This file does NOT formalize the graded quotient schedule, the 84,660 cofactor checks, the
four-cap Taylor graph bound, or `scripts/probes/fourth_order_lists/graph_quarter.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.GraphQuarter

/-! ### 1. Quarter-rate endpoints and slope/graph conditions -/

theorem graph_quarter_endpoints :
    let n : ℕ := 2 ^ 30
    let k : ℕ := 2 ^ 28
    let A : ℕ := 474344126
    let D : ℕ := k - 1
    let γ : ℕ := A - D + 4
    n - A = 599397698 ∧
    n - A + 1 = 599397699 ∧
    599397699 - 599397269 = 430 ∧
    23 * D ≤ 30 * γ ∧
    n ≤ 7 * (A - k) := by
  norm_num

/-! ### 2. Stage margins and negative `A - 1` boundary -/

theorem graph_quarter_margins :
    0 < 3576966465135005476094 ∧
    0 < 4469750169685099158 ∧
    0 < 174367828039701587501270 ∧
    0 < 4961069796933247119426810089389410189729123875 ∧
    0 < 42620455247188899659392471696542911276074 ∧
    (-352932790709547956036585389675514109988710 : ℤ) < 0 := by
  norm_num

/-! ### 3. `(23, 11, 2)` charge breakdown vs unrounded ceiling -/

theorem graph_quarter_table_sum :
    let c0 : ℕ := 723652123524047323240183128362712195
    let cE : ℕ := 159494249663130995441731805308922880
    let cM : ℕ := 2922685852162422980391691238203392
    let cL : ℕ := 760930711032754312538528227421644800
    let cLin : ℕ := 8554197985433182725425093077175640384
    let cQuad : ℕ := 152380803531576472732818167355728018375
    let ceil : ℕ := 154027803301648567787019002208059501664
    cLin < cQuad ∧ c0 + cE + cM + cL + cQuad + 8 + 14 ≤ ceil := by
  norm_num

/-! ### 4. Final ceiling ordering and slack below minimum budget -/

theorem graph_quarter_budget_slack :
    let oldMax : ℕ := 152960487768915419376087422991323383557
    let ceil : ℕ := 154027803301648567787019002208059501664
    let slack : ℕ := 67384320310088641803152318842022821
    oldMax < ceil ∧
    ceil + slack = 154095187621958656428822154526901524485 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.GraphQuarter
