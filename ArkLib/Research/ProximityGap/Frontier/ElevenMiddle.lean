/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Weight eleven at 722,500,000 agreements (`eleven-middle.md`)

Standalone Mathlib-only formalization of the `n = 2 ^ 30` parameter identities, the three exact
integer telescoping floors (`745410`, `228418`, `1142310`), the `4 * (v, W)` cap checks and
population bound `< 2 ^ 128`, and the reported floor/margin monotonicity from
`docs/research/proximity-gap/eleven-middle.md`:

1. **`eleven_middle_params`:** verifies at `n = 2 ^ 30`, `D = 2 ^ 29 - 1`, `A = 722500000`:
   - `A - D + 4 = 185629093`,
   - `3 * 22 + 2 * 8 = 82`, `3 * 23 + 2 * 3 = 75`, `3 * 22 = 66`.
2. **`eleven_middle_uniform_floors`:** with `m = 320000`, `Z = 1744965331320349848948844`,
   `S = 842294866445032463288787092097078892 + 500000 * m * Z`, `γ = 185629093`, `U = 4000000`:
   - `S / 6017396696086220635317864952 - γ = 745410`,
   - `S / 6034135038992032577595538610 - γ = 228418`,
   - `S / 6136021812863055978573354252 - (γ - U) = 1142310`.
3. **`eleven_middle_cap_check`:** verifies `4 * 429120 = 1716480`, `4 * 235968 = 943872`,
   `174 < 66398`, and `2337029014807832018086640180936048660 < 2 ^ 128`.
4. **`eleven_middle_deficit_slack`:** verifies `0 < 46564570`, `228418 < 745410`,
   `745410 < 1142310`, `1142310 < 1306002`, and `320000 * (2 ^ 30 - 722500000) < 320000 * 2 ^ 30`.

This file does NOT formalize the 174-partition / 66398-state Newton price check, the regular
differential charge, or `scripts/probes/fourth_order_lists/eleven_middle.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.ElevenMiddle

/-! ### 1. Exact parameters and grade lower bounds -/

theorem eleven_middle_params :
    let D : ℕ := 2 ^ 29 - 1
    let A : ℕ := 722500000
    A - D + 4 = 185629093 ∧
    3 * 22 + 2 * 8 = 82 ∧
    3 * 23 + 2 * 3 = 75 ∧
    3 * 22 = 66 := by
  norm_num

/-! ### 2. Exact telescoping floors `745410`, `228418`, and `1142310` -/

theorem eleven_middle_uniform_floors :
    let m : ℕ := 320000
    let Z : ℕ := 1744965331320349848948844
    let S : ℕ := 842294866445032463288787092097078892 + 500000 * m * Z
    let γ : ℕ := 185629093
    let U : ℕ := 4000000
    S / 6017396696086220635317864952 - γ = 745410 ∧
    S / 6034135038992032577595538610 - γ = 228418 ∧
    S / 6136021812863055978573354252 - (γ - U) = 1142310 := by
  norm_num

/-! ### 3. Section cap scaling and population sanity bound -/

theorem eleven_middle_cap_check :
    4 * 429120 = 1716480 ∧
    4 * 235968 = 943872 ∧
    174 < 66398 ∧
    2337029014807832018086640180936048660 < 2 ^ 128 := by
  norm_num

/-! ### 4. Margin positivity and floor monotonicity -/

theorem eleven_middle_deficit_slack :
    0 < 46564570 ∧
    228418 < 745410 ∧
    745410 < 1142310 ∧
    1142310 < 1306002 ∧
    320000 * (2 ^ 30 - 722500000) < 320000 * 2 ^ 30 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.ElevenMiddle
