/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Half-rate safety at 723 million agreements (`combined-below-half.md`)

Standalone Mathlib-only formalization of the half-rate endpoint checks, the 31-triple table
count, the componentwise cap containment in `(100000000, 60000000)`, and the population ceiling
comparisons at `n = 2 ^ 30` from `docs/research/proximity-gap/combined-below-half.md`:

1. **`combined_below_half_endpoints`:** verifies at `n = 2 ^ 30`, `A = 723000000`:
   - `n - A = 350741824`,
   - `350741824 + 1 = 350741825`,
   - `350741825 - 350691825 = 50000`.
2. **`combined_below_half_triple_count`:** verifies the five table rows cover `31` triples:
   `(21 - 17 + 1) + (17 - 11 + 1) + (11 - 8 + 1) + (20 - 12 + 1) + (16 - 11 + 1) = 31`.
3. **`combined_below_half_caps_fit`:** verifies all five aggregate pairs fit componentwise within
   `(100000000, 60000000)` and all quoted exception counts (`15, 14, 14, 18, 14`) are at most
   `(2 ^ 30) ^ 2`.
4. **`combined_below_half_budget`:** verifies:
   - `62985804167216346336665733242203749822 < 145359582759600281199703239634715861435`,
   - `145359582759600281199703239634715861435 < 152129538502644376565462292890637954974`,
   - `152129538502644376565462292890637954974 < 154095187621958656428822154526901524485`.

This file does NOT formalize the primary multiplicity-39 reduction, the linear/moment/four-interval
proofs, or `scripts/probes/fourth_order_lists/combined_below_half.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.CombinedBelowHalf

/-! ### 1. Agreement/error endpoints and gain at `n = 2 ^ 30` -/

theorem combined_below_half_endpoints :
    let n : ℕ := 2 ^ 30
    let A : ℕ := 723000000
    n - A = 350741824 ∧
    350741824 + 1 = 350741825 ∧
    350741825 - 350691825 = 50000 := by
  norm_num

/-! ### 2. Exact count of 31 `(q, w, d)` triples -/

theorem combined_below_half_triple_count :
    (21 - 17 + 1) + (17 - 11 + 1) + (11 - 8 + 1) + (20 - 12 + 1) + (16 - 11 + 1) = 31 := by
  norm_num

/-! ### 3. Componentwise cap and exception containment -/

theorem combined_below_half_caps_fit :
    let maxDeg : ℕ := 100000000
    let maxWt : ℕ := 60000000
    let n2 : ℕ := (2 ^ 30) ^ 2
    (3400000 ≤ maxDeg ∧ 1947150 ≤ maxWt ∧ 15 ≤ n2) ∧
    (6897440 ≤ maxDeg ∧ 3748800 ≤ maxWt ∧ 14 ≤ n2) ∧
    (6897440 ≤ maxDeg ∧ 3748800 ≤ maxWt ∧ 14 ≤ n2) ∧
    (107584 ≤ maxDeg ∧ 58496 ≤ maxWt ∧ 18 ≤ n2) ∧
    (690176 ≤ maxDeg ∧ 368640 ≤ maxWt ∧ 14 ≤ n2) := by
  norm_num

/-! ### 4. Ceiling chain below required population and minimum budget -/

theorem combined_below_half_budget :
    let tableMax : ℕ := 62985804167216346336665733242203749822
    let allMax : ℕ := 145359582759600281199703239634715861435
    let req : ℕ := 152129538502644376565462292890637954974
    let minBud : ℕ := 154095187621958656428822154526901524485
    tableMax < allMax ∧ allMax < req ∧ req < minBud := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.CombinedBelowHalf
