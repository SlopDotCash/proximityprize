/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Fifty of the 68 cases at 722,350,000 agreements (`outer-722350.md`)

Standalone Mathlib-only formalization of the `n = 2 ^ 30` parameter identities, the exact
classification of `(d_0, r)` pairs under `3 * d_0 + 2 * r ≤ 78`, the degree/grade and affine
floor positivity checks, and the four population-charge comparisons against `R` from
`docs/research/proximity-gap/outer-722350.md`:

1. **`outer_722350_params`:** verifies at `D = 2 ^ 29 - 1`, `A = 722350000`:
   - `A - D + 4 = 185479093`,
   - `3 * 38 = 114`, `3 * 35 = 105`, `3 * 32 = 96`, `3 * 29 = 87`, `3 * 25 = 75`, `3 * 22 = 66`,
   - `3 * 24 + 2 * 3 + 1 = 79`.
2. **`outer_722350_case_counts`:** verifies `44 + 4 = 48`, `50 + 18 = 68`, `68 < 268`, and
   `∀ d0 ∈ Finset.Icc 22 24, ∀ r ∈ Finset.Icc 4 12,
     3 * d0 + 2 * r ≤ 78 ↔ (d0 = 22 ∧ (r = 4 ∨ r = 5 ∨ r = 6)) ∨ (d0 = 23 ∧ r = 4)`.
3. **`outer_722350_table_floors`:** verifies all 7 degree/grade margins positive, all 4 affine
   floors positive, and `(ρ + 1) * (d + w) < 140000 + ρ * j` for all 4 rows.
4. **`outer_722350_charges_vs_R`:** verifies all four quoted population charges are strictly below
   `R = 146759943553630590310599705471681762236`, plus `100 < 776` and `0 < 54150938`.

This file does NOT formalize the cofactor degree/grade comparisons, the 154-partition / 62,634-state
weight-12 certificate, or `scripts/probes/fourth_order_lists/outer_722350.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.Outer722350

/-! ### 1. Exact parameters and grade shifts -/

theorem outer_722350_params :
    let D : ℕ := 2 ^ 29 - 1
    let A : ℕ := 722350000
    A - D + 4 = 185479093 ∧
    3 * 38 = 114 ∧ 3 * 35 = 105 ∧ 3 * 32 = 96 ∧ 3 * 29 = 87 ∧ 3 * 25 = 75 ∧ 3 * 22 = 66 ∧
    3 * 24 + 2 * 3 + 1 = 79 := by
  norm_num

/-! ### 2. Case counts and exact `(d0, r)` classification for `μ ≤ 78` -/

theorem outer_722350_case_counts :
    44 + 4 = 48 ∧ 50 + 18 = 68 ∧ 68 < 268 ∧
    (∀ d0 ∈ Finset.Icc 22 24, ∀ r ∈ Finset.Icc 4 12,
      3 * d0 + 2 * r ≤ 78 ↔ (d0 = 22 ∧ (r = 4 ∨ r = 5 ∨ r = 6)) ∨ (d0 = 23 ∧ r = 4)) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by decide⟩

/-! ### 3. Reported margins and four affine row checks -/

theorem outer_722350_table_floors :
    let m : ℕ := 140000
    (0 < 3054098 ∧ 0 < 1201822 ∧ 0 < 572484 ∧ 0 < 1472105 ∧ 0 < 1645203 ∧ 0 < 5982912 ∧
      0 < 22224) ∧
    (0 < 2209727 ∧ (1842 + 1) * (37 + 8) < m + 1842 * 27) ∧
    (0 < 1416025 ∧ (1842 + 1) * (34 + 9) < m + 1842 * 25) ∧
    (0 < 685848 ∧ (1842 + 1) * (31 + 10) < m + 1842 * 24) ∧
    (0 < 686890 ∧ (1838 + 1) * (31 + 10) < m + 1838 * 24) := by
  norm_num

/-! ### 4. Four quoted charges strictly below `R` -/

theorem outer_722350_charges_vs_R :
    let R : ℕ := 146759943553630590310599705471681762236
    135716351763242027709850028243660800000 < R ∧
    228157263881155414054213846301708288 < R ∧
    7757159263955670273527207422825267248 < R ∧
    3112045202298378966894069133947000198 < R ∧
    100 < 776 ∧
    0 < 54150938 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.Outer722350
