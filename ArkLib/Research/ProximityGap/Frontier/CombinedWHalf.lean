/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Half-rate safety at 723,050,000 agreements (`combined-w-half.md`)

Standalone Mathlib-only formalization of the half-rate endpoint checks, the 32-triple table
count, the componentwise cap containment in `(6897440, 3748800)`, and the population ceiling and
budget-margin arithmetic at `n = 2 ^ 30` from `docs/research/proximity-gap/combined-w-half.md`:

1. **`combined_w_half_endpoints`:** verifies at `n = 2 ^ 30`, `A = 723050000`:
   - `n - A = 350691824`,
   - `350691824 + 1 = 350691825`,
   - `350691825 - 350681825 = 10000`,
   - `A - 1050000 = 722000000`.
2. **`combined_w_half_triple_count`:** verifies the five table rows cover `32` triples:
   `(20 - 17 + 1) + (16 - 11 + 1) + (10 - 8 + 1) + (20 - 12 + 1) + (16 - 7 + 1) = 32`.
3. **`combined_w_half_caps_fit`:** verifies all five aggregate pairs fit componentwise within
   `(6897440, 3748800)` and all quoted exception counts (`14, 14, 0, 19, 14`) are at most
   `(2 ^ 30) ^ 2`.
4. **`combined_w_half_budget_margin`:** verifies:
   - `4945361542534192217141688588391577859 < 148794354107775157437565247255553512301`,
   - `148794354107775157437565247255553512301 < 152824376255419120230302342673215566937`,
   - `148794354107775157437565247255553512301 + 5300833514183498991256907271348012184 =
     154095187621958656428822154526901524485`.

This file does NOT formalize the primary reduction, the linear/quadratic/weight-nine moment proofs,
or `scripts/probes/fourth_order_lists/combined_w_half.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.CombinedWHalf

/-! ### 1. Agreement/error endpoints and gain at `n = 2 ^ 30` -/

theorem combined_w_half_endpoints :
    let n : ℕ := 2 ^ 30
    let A : ℕ := 723050000
    n - A = 350691824 ∧
    350691824 + 1 = 350691825 ∧
    350691825 - 350681825 = 10000 ∧
    A - 1050000 = 722000000 := by
  norm_num

/-! ### 2. Exact count of 32 `(q, w, d)` triples -/

theorem combined_w_half_triple_count :
    (20 - 17 + 1) + (16 - 11 + 1) + (10 - 8 + 1) + (20 - 12 + 1) + (16 - 7 + 1) = 32 := by
  norm_num

/-! ### 3. Componentwise cap and exception containment -/

theorem combined_w_half_caps_fit :
    let maxDeg : ℕ := 6897440
    let maxWt : ℕ := 3748800
    let n2 : ℕ := (2 ^ 30) ^ 2
    (3400000 ≤ maxDeg ∧ 1965150 ≤ maxWt ∧ 14 ≤ n2) ∧
    (6897440 ≤ maxDeg ∧ 3748800 ≤ maxWt ∧ 14 ≤ n2) ∧
    (3400000 ≤ maxDeg ∧ 1965150 ≤ maxWt ∧ 0 ≤ n2) ∧
    (1035264 ≤ maxDeg ∧ 553728 ≤ maxWt ∧ 19 ≤ n2) ∧
    (690176 ≤ maxDeg ∧ 368640 ≤ maxWt ∧ 14 ≤ n2) := by
  norm_num

/-! ### 4. Ceilings vs required population and minimum budget -/

theorem combined_w_half_budget_margin :
    let tableMax : ℕ := 4945361542534192217141688588391577859
    let allMax : ℕ := 148794354107775157437565247255553512301
    let req : ℕ := 152824376255419120230302342673215566937
    let margin : ℕ := 5300833514183498991256907271348012184
    tableMax < allMax ∧
    allMax < req ∧
    allMax + margin = 154095187621958656428822154526901524485 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.CombinedWHalf
