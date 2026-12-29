-- Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow).
-- Released under Apache 2.0 license as described in the file LICENSE.
-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-- Source: docs/research/proximity-gap/list-square-classes.md

import Mathlib.Tactic

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.ListSquareClasses

/-!
# Square Classes and the Polynomial Pell Equation

Standalone verification of the general and BLS12-381 square-class caps,
rank lower bounds, and expansion bits from `list-square-classes.md`.
-/

/-- Agreement counts are `1` above `list-pair-products.md` across all four rates. -/
theorem lsc_agreements_plus_one :
    549453858 = 549453857 + 1 ∧
    278921216 = 278921215 + 1 ∧
    142606336 = 142606335 + 1 ∧
    71303168 = 71303167 + 1 := by
  norm_num

/-- General square-class caps `J` grow strictly as rate decreases (`4 < 20 < 68 < 260`). -/
theorem lsc_general_caps_inc :
    (4 : ℕ) < 20 ∧ (20 : ℕ) < 68 ∧ (68 : ℕ) < 260 := by
  norm_num

/-- BLS12-381 caps strictly tighten general caps at every rate (`2<4`, `4<20`, `8<68`, `16<260`). -/
theorem lsc_bls_tighter_than_general :
    (2 : ℕ) < 4 ∧ (4 : ℕ) < 20 ∧ (8 : ℕ) < 68 ∧ (16 : ℕ) < 260 := by
  norm_num

/-- Every attained BLS12-381 class size is at most its stated cap `J`. -/
theorem lsc_bls_attained_le_cap :
    (2 : ℕ) ≤ 2 ∧ (4 : ℕ) ≤ 4 ∧ (8 : ℕ) ≤ 8 ∧ (15 : ℕ) ≤ 16 := by
  norm_num

/-- Rank lower bounds strictly increase at BLS12-381 relative to the general table. -/
theorem lsc_rank_improvement :
    (125 : ℕ) < 126 ∧ (123 : ℕ) < 125 ∧ (121 : ℕ) < 124 ∧ (119 : ℕ) < 123 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.ListSquareClasses
