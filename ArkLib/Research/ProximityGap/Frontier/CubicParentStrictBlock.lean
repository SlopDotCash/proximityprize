/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.CubicTaylorParent

/-! # A fifteen-dimensional cubic rank loss at rate one sixteenth

For this explicit support, the exact replay gives a matching of size 182
and rank 167 over F_101. This module proves the rank ceiling over every
field, using the common parent `(u²w+uv²-v³)^5`.
-/
set_option autoImplicit false
namespace ProximityGap.CubicParentStrictBlock
open TaylorParentBlocks CubicTaylorParent SecondOrderBlockCounts
noncomputable section

/-- The shaped source used by the cubic construction. -/
def shape (b : ℕ) : ℕ := [37,36,35,33,31,29,27,24,21,18,15,12,9,6,3].getD b 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
-- The kernel evaluates all monomial counts in the production block.
/-- Exact source and residual dimensions. -/
theorem dimensions :
    PositiveJetRank.count (PositiveJetSlots.positiveSet 14 shape) 38 25 40 = 182 ∧
    (residualPairs 14 shape 38 25 39 0 0 0 5).card = 87 ∧ countBelow 23 16 = 72 := by
  rw [PositiveJetSlots.count_eq]
  decide +kernel

/-- The cubic identity saves fifteen ranks, independently of characteristic. -/
theorem rank_le_167 {F : Type*} [Field F] :
    (block (F := F) (PositiveJetSlots.positiveSet 14 shape) 38 25 40 0 26).rank ≤ 167 := by
  have h := CubicTaylorParent.rank_parent (F := F) 14 shape 38 25 39 0 26 0 0 0 5
  rw [residuals_card, dimensions.1, dimensions.2.1] at h
  norm_num at h ⊢
  exact h

#print axioms dimensions
#print axioms rank_le_167
end
end ProximityGap.CubicParentStrictBlock
