/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# A weighted actual-degree schedule for degree 25 (`degree25-weighted.md`)

Standalone Mathlib-only formalization of the `rho` positivity/margin identity, the exact
endpoint and one-section charge comparisons, the limiting-row `0 < S < K` predecessor check,
and the `Hcap` schedule comparisons from `docs/research/proximity-gap/degree25-weighted.md`:

1. **`rho_margin_nonneg`:** for `Y Z rho : ℕ` with `Y < Z`, if `rho ≤ 99 * Y / (100 * (Z - Y))`,
   proves `rho * (Z - Y) ≤ Y` (so `sigma = Y - rho * (Z - Y) ≥ 0`) and in fact
   `Y ≤ 100 * (Y - rho * (Z - Y))`.
2. **`degree25_endpoint_and_charge`:** verifies at `n = 2 ^ 30`, `D = 2 ^ 29 - 1`,
   `A0 = 722281590`:
   - `722297983 - 722281590 = 16393`,
   - `722283000 - 722281590 = 1410`,
   - `1535722101943589745504963184677355520 < 146759943553630590310599705471681762236`,
   - `0 < 13003614485436353953151131188` and
     `13003614485436353953151131188 < 13100101650539934362532069516`,
   - `0 < 437296883088397095183338`,
   - `A0 < n` and `D = 536870911`.
3. **`degree25_schedule_counts`:** verifies the quoted counts and `Hcap` monotonicity:
   - `2 * (97 - 75 + 1) = 46` (all `(q, mu)` pairs with `q ∈ {1, 2}`, `75 ≤ mu ≤ 97`),
   - `3420000 < 3450000 ∧ 3450000 < 3480000`,
   - `3 * 97 ≤ 3420000`,
   - `25 * D - 11 + A0 - D + 4 = 24 * D + A0 - 7`.

This file does NOT formalize the residual-synthesis signed quotient / marked-hit proof, the
triangular rank calculations, the 146 direct / 438 chart-matrix controls, or
`scripts/probes/fourth_order_lists/degree25_weighted.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.Degree25Weighted

/-! ### 1. Positivity and 1% margin for `sigma = Y - rho * (Z - Y)` -/

theorem rho_margin_nonneg (Y Z rho : ℕ) (hYZ : Y < Z)
    (hrho : rho ≤ 99 * Y / (100 * (Z - Y))) :
    rho * (Z - Y) ≤ Y ∧ Y ≤ 100 * (Y - rho * (Z - Y)) := by
  have hmul : rho * (100 * (Z - Y)) ≤ 99 * Y :=
    Nat.le_div_iff_mul_le (by omega) |>.mp hrho
  have h100 : 100 * (rho * (Z - Y)) ≤ 99 * Y := by linarith
  have hle : rho * (Z - Y) ≤ Y := by omega
  exact ⟨hle, by omega⟩

/-! ### 2. Endpoint, one-section charge, and limiting-row `0 < S < K` -/

theorem degree25_endpoint_and_charge :
    let n : ℕ := 2 ^ 30
    let D : ℕ := 2 ^ 29 - 1
    let A0 : ℕ := 722281590
    let S : ℕ := 13003614485436353953151131188
    let K : ℕ := 13100101650539934362532069516
    let charge : ℕ := 1535722101943589745504963184677355520
    let R : ℕ := 146759943553630590310599705471681762236
    722297983 - A0 = 16393 ∧
    722283000 - A0 = 1410 ∧
    charge < R ∧
    0 < S ∧
    S < K ∧
    0 < 437296883088397095183338 ∧
    A0 < n ∧
    D = 536870911 := by
  norm_num

/-! ### 3. Schedule row count, `Hcap` monotonicity, and `B` identity -/

theorem degree25_schedule_counts (D A : ℕ) (hD : 1 ≤ D) (hA : 7 ≤ A) :
    2 * (97 - 75 + 1) = 46 ∧
    3420000 < 3450000 ∧
    3450000 < 3480000 ∧
    3 * 97 ≤ 3420000 ∧
    25 * D - 11 + A - D + 4 = 24 * D + A - 7 := by
  omega

end ArkLib.Research.ProximityGap.Frontier.Degree25Weighted
