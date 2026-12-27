/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# A degree bound for every component of the production fiber correspondence
(`production-fiber-correspondence.md`)

Standalone Mathlib-only formalization of the Euler characteristic bound, the Corvaja-Zannier
Proposition 2 parameter arithmetic, the component degree lower bound, the three `n = 2 ^ 30`
production thresholds (`9085508`), the factorizations of `h - 1` and `h + 1`, and the prime-degree
Riemann-Hurwitz arithmetic from `docs/research/proximity-gap/production-fiber-correspondence.md`:

1. **`euler_char_bound`:** for `r : ℕ` with `1 ≤ r`, proves
   `2 * ((r - 1 : ℕ) : ℤ) ^ 2 - 2 + 4 * (r : ℤ) = 2 * (r : ℤ) ^ 2`.
2. **`corvaja_zannier_prop2_coeffs`:** verifies the parameter specialization `(8, 2)`:
   `(8 + 3 * 2) / (8 * 2 + 8 + 2) = 7 / 13` and `(8 * 2 + 8 + 2 - 1) / 2 = 25 / 2`, and
   `(7 / 13) * nr + (25 / 2) * (2 * r ^ 2) = (7 / 13) * nr + 25 * r ^ 2` over `ℚ`.
3. **`component_degree_lower_bound`:** for `P n r : ℕ` with `1 ≤ r`, if
   `13 * P * r ≤ 7 * n * r + 325 * r ^ 2`, proves `(13 * P - 7 * n + 324) / 325 ≤ r`.
4. **`production_correspondence_thresholds`:** verifies at `n = 2 ^ 30`, `h = n / 4`:
   - for `(d, t) ∈ {(h - 1, h - 1), (h + 1, h + 1), (h, h - 1)}`, putting `P = d + 2 * t`:
     `(13 * P - 7 * n + 324) / 325 = 9085508` and `8 * 108 * n ^ 2 < P ^ 3`,
   - `29 * 9085508 < h - 1` and `h + 1 < 30 * 9085508`,
   - `h - 1 = 3 * 5 * 29 * 43 * 113 * 127` and `h + 1 = 17 * 15790321`,
   - `15790321 - 1 < 2 * 9085508`.
5. **`prime_degree_rh_cases`:** verifies over `ℚ` the six genus-zero tame Riemann-Hurwitz
   branch-index sums `(∞,∞)`, `(2,2,∞)`, `(2,3,6)`, `(2,4,4)`, `(3,3,3)`, and `(2,2,2,2)` all
   equal `2`.

This file does NOT formalize the monodromy orbit graph, Corvaja-Zannier Theorem 2 or Proposition 2,
Lüroth's theorem, the classification of prime-degree transitive groups, or Neubauer's genus-zero
theorem.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.ProductionFiberCorrespondence

/-! ### 1. Normalization Euler characteristic bound -/

theorem euler_char_bound (r : ℕ) (hr : 1 ≤ r) :
    2 * ((r - 1 : ℕ) : ℤ) ^ 2 - 2 + 4 * (r : ℤ) = 2 * (r : ℤ) ^ 2 := by
  have hcast : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
  rw [hcast]
  ring

/-! ### 2. Corvaja-Zannier Proposition 2 specialization `(8, 2)` -/

theorem corvaja_zannier_prop2_coeffs (nr r : ℚ) :
    ((8 : ℚ) + 3 * 2) / (8 * 2 + 8 + 2) = 7 / 13 ∧
    ((8 : ℚ) * 2 + 8 + 2 - 1) / 2 = 25 / 2 ∧
    (7 / 13 : ℚ) * nr + (25 / 2) * (2 * r ^ 2) = (7 / 13) * nr + 25 * r ^ 2 := by
  refine ⟨by norm_num, by norm_num, by ring⟩

/-! ### 3. Component degree ceiling lower bound -/

theorem component_degree_lower_bound (P n r : ℕ) (hr : 1 ≤ r)
    (hineq : 13 * P * r ≤ 7 * n * r + 325 * r ^ 2) :
    (13 * P - 7 * n + 324) / 325 ≤ r := by
  have hlin : (13 * P - 7 * n) * r ≤ (325 * r) * r := by
    have hsub : (13 * P - 7 * n) * r = 13 * P * r - 7 * n * r := Nat.sub_mul _ _ _
    have hsq : 325 * r ^ 2 = (325 * r) * r := by ring
    omega
  have hle : 13 * P - 7 * n ≤ 325 * r := Nat.le_of_mul_le_mul_right hlin (by omega)
  have hlt : 13 * P - 7 * n + 324 < 325 * (r + 1) := by omega
  have hdiv : (13 * P - 7 * n + 324) / 325 < r + 1 := Nat.div_lt_of_lt_mul hlt
  omega

/-! ### 4. Production thresholds and factorizations at `n = 2 ^ 30` -/

theorem production_correspondence_thresholds :
    let n : ℕ := 2 ^ 30
    let h : ℕ := n / 4
    let P1 : ℕ := (h - 1) + 2 * (h - 1)
    let P2 : ℕ := (h + 1) + 2 * (h + 1)
    let P3 : ℕ := h + 2 * (h - 1)
    (13 * P1 - 7 * n + 324) / 325 = 9085508 ∧
    (13 * P2 - 7 * n + 324) / 325 = 9085508 ∧
    (13 * P3 - 7 * n + 324) / 325 = 9085508 ∧
    8 * 108 * n ^ 2 < P1 ^ 3 ∧
    8 * 108 * n ^ 2 < P2 ^ 3 ∧
    8 * 108 * n ^ 2 < P3 ^ 3 ∧
    29 * 9085508 < h - 1 ∧
    h + 1 < 30 * 9085508 ∧
    h - 1 = 3 * 5 * 29 * 43 * 113 * 127 ∧
    h + 1 = 17 * 15790321 ∧
    15790321 - 1 < 2 * 9085508 := by
  norm_num

/-! ### 5. Six tame genus-zero Riemann-Hurwitz branch signatures -/

theorem prime_degree_rh_cases :
    ((1 : ℚ) + 1 = 2) ∧
    ((1 - 1 / 2 : ℚ) + (1 - 1 / 2) + 1 = 2) ∧
    ((1 - 1 / 2 : ℚ) + (1 - 1 / 3) + (1 - 1 / 6) = 2) ∧
    ((1 - 1 / 2 : ℚ) + (1 - 1 / 4) + (1 - 1 / 4) = 2) ∧
    ((1 - 1 / 3 : ℚ) + (1 - 1 / 3) + (1 - 1 / 3) = 2) ∧
    ((1 - 1 / 2 : ℚ) + (1 - 1 / 2) + (1 - 1 / 2) + (1 - 1 / 2) = 2) := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.ProductionFiberCorrespondence
