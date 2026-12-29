/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Four Noncollinear Vector Cubics at Quarter Rate

Formalizes the exact production mass, edge/vertex counts, smooth-coset core
and label formulas, predecessor obstruction cap, and antipodal degree-seven
norm bound for the quarter-rate planar quartet attack.

Main results:
- `four_cubics_production_mass`: at `s = 2^26`, checks `C = 520093694`,
  `n - C - 1 = 553648129`, `33 * s + 6 = 2214592518`, and margin `67108870`
  over `2^31`.
- `four_cubics_edge_sums`: verifies `12` double sites and degree `6` at each
  of the four vertices.
- `four_cubics_coset_formulas`: checks `24*m + 3*m + 4*m - 2 = 31*m - 2` and
  `24*(4*m) + 9*(4*m) + 6 = 132*m + 6`.
- `four_cubics_predecessor_cap`: at `m = 2^24`, verifies
  `(231 * m + 8) / 2 = 1937768452` and deficit `209715196` below `2^31`.
- `four_cubics_antipodal_bounds`: `(2 ^ 9) ^ 16 = 2 ^ 144` and
  `C(15, 7) * 2 ^ 7 = 823680`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Exact production core size, error count, bad-scalar mass, and budget
margin at `s = 2^26` (`n = 16 * s = 2^30`). -/
theorem four_cubics_production_mass :
    let s : ℕ := 2 ^ 26
    let n : ℕ := 16 * s
    let C : ℕ := 31 * s / 4 - 2
    C = 520093694 ∧
    n - C - 1 = 553648129 ∧
    33 * s + 6 = 2214592518 ∧
    2 ^ 31 < 33 * s + 6 ∧
    33 * s + 6 - 2 ^ 31 = 67108870 := by
  norm_num

/-- Edge total (`12`) and uniform vertex degree (`6`) for the planar cubic
quartet equality table. -/
theorem four_cubics_edge_sums :
    3 + 2 + 1 + 1 + 2 + 3 = 12 ∧
    3 + 2 + 1 = 6 := by
  norm_num

/-- Smooth-coset core-size and fresh-label formulas for length `64 * m`. -/
theorem four_cubics_coset_formulas (m : ℕ) (hm : 1 ≤ m) :
    24 * m + (m - 1) + (m - 1) + m + m + 3 * m = 31 * m - 2 ∧
    24 * (4 * m) + 9 * (4 * m) + 6 = 132 * m + 6 := by
  omega

/-- Predecessor obstruction cap at `m = 2^24`, falling `209,715,196` short of
the second-prime budget `2^31`. -/
theorem four_cubics_predecessor_cap :
    let m : ℕ := 2 ^ 24
    (231 * m + 8) / 2 = 1937768452 ∧
    2 ^ 31 - 1937768452 = 209715196 := by
  norm_num

/-- Norm bound `2^144` and screening size `823,680` for the antipodal
degree-seven extension over `Z[zeta_32]`. -/
theorem four_cubics_antipodal_bounds :
    (2 ^ 9 : ℕ) ^ 16 = 2 ^ 144 ∧
    Nat.choose 15 7 * 2 ^ 7 = 823680 := by
  constructor
  · rw [← pow_mul]
  · have hc : Nat.choose 15 7 = 6435 := by
      rw [Nat.choose_eq_descFactorial_div_factorial]
      norm_num [Nat.descFactorial, Nat.factorial]
    rw [hc]
    norm_num

end ArkLib.Research.ProximityGap.Frontier
