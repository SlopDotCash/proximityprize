/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Half-rate safety at 722,500,000 agreements (`combined-7225.md`)

Standalone Mathlib-only formalization of the endpoint and gain checks, the 36-triple table count,
the three final affine weight-nine rows (`d ∈ {28, 29, 30}`), and the six quoted population
maxima against `R = 146759943553630590310599705471681762236` from
`docs/research/proximity-gap/combined-7225.md`:

1. **`combined_7225_endpoints`:** verifies at `n = 2 ^ 30`, `A = 722500000`:
   - `n - A = 351241824`,
   - `351241824 + 1 = 351241825`,
   - `351241825 - 350941825 = 300000`,
   - `A - 722000000 = 500000`.
2. **`combined_7225_triple_count`:** verifies the six table rows sum to `36` triples:
   `(33 - 21 + 1) + (27 - 24 + 1) + (30 - 28 + 1) + (27 - 22 + 1) + (27 - 22 + 1) +
   (23 - 22 + 1) * 2 = 36`.
3. **`combined_7225_affine_rows`:** verifies `(ρ + 1) * (d + 9) < 140000 + ρ * j` for
   `(d, j, ρ) ∈ {(28, 21, 1989), (29, 22, 1999), (30, 22, 1942)}` and floor monotonicity
   `675630 < 843354 < 1009940`.
4. **`combined_7225_table_vs_R`:** verifies all six quoted regular population ceilings are
   strictly below `R = 146759943553630590310599705471681762236`, and verifies the exact gap
   `R - 8753543108467532390229449244686745654 = 138006400445163057920370256226995016582`.

This file does NOT formalize the primary residual-synthesis reduction, the rank counts
`R_0`, `R_0'`, or `scripts/probes/fourth_order_lists/combined_7225.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.Combined7225

/-! ### 1. Agreement/error endpoints and gain at `n = 2 ^ 30` -/

theorem combined_7225_endpoints :
    let n : ℕ := 2 ^ 30
    let A : ℕ := 722500000
    n - A = 351241824 ∧
    351241824 + 1 = 351241825 ∧
    351241825 - 350941825 = 300000 ∧
    A - 722000000 = 500000 := by
  norm_num

/-! ### 2. Exact count of 36 `(q, w, d)` triples -/

theorem combined_7225_triple_count :
    (33 - 21 + 1) + (27 - 24 + 1) + (30 - 28 + 1) + (27 - 22 + 1) + (27 - 22 + 1) +
      (23 - 22 + 1) * 2 = 36 := by
  norm_num

/-! ### 3. Three final affine weight-nine rows -/

theorem combined_7225_affine_rows :
    let m : ℕ := 140000
    (1989 + 1) * (28 + 9) < m + 1989 * 21 ∧
    (1999 + 1) * (29 + 9) < m + 1999 * 22 ∧
    (1942 + 1) * (30 + 9) < m + 1942 * 22 ∧
    675630 < 843354 ∧
    843354 < 1009940 := by
  norm_num

/-! ### 4. Six table maxima vs `R` and exact gap -/

theorem combined_7225_table_vs_R :
    let R : ℕ := 146759943553630590310599705471681762236
    let r2 : ℕ := 8753543108467532390229449244686745654
    91284449783346545738035165805226683 < R ∧
    r2 < R ∧
    26144453923923397110647251048833024 < R ∧
    3770150273819465109511321220407956876 < R ∧
    7540300547638930219022642440815913697 < R ∧
    2337029014807832018086640180936048660 < R ∧
    R - r2 = 138006400445163057920370256226995016582 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.Combined7225
