/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TaylorParentBlocks

/-! # A concrete coefficient-sensitive Taylor rank drop

This is the `(t,z)=(29,14)` block in the new quarter-rate profile.
Its 143 source columns have a support matching of size 143 in the
independent exact replay. The field-uniform rank ceiling is 135.
The matching and the sharpness calculation over `F_101` remain probe
results; this module proves the unconditional rank upper bound.
-/
set_option autoImplicit false
namespace ProximityGap.TaylorParentStrictBlock
open TaylorParentBlocks TaylorParentSupport SecondOrderBlockCounts
noncomputable section

/-- First-jet caps in the quarter-rate production support. -/
def shape (b : ℕ) : ℕ := [25,23,21,19,17,15,13,11,9,7,5,2].getD b 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
-- The kernel evaluates all monomial counts in the production block.
/-- Exact source, common-parent residual, and residual-output dimensions. -/
theorem dimensions :
    PositiveJetRank.count (PositiveJetSlots.positiveSet 11 shape) 29 11 26 = 143 ∧
    (residualPairs 11 shape 29 11 25 0 5).card = 57 ∧ countBelow 19 13 = 49 := by
  rw [PositiveJetSlots.count_eq]
  decide +kernel

/-- Eight dimensions are lost through the conic identity over every field. -/
theorem rank_le_135 {F : Type*} [Field F] :
    (block (F := F) (PositiveJetSlots.positiveSet 11 shape) 29 11 26 0 23).rank ≤ 135 := by
  have h := rank_parent (F := F) 11 shape 29 11 25 0 23 0 5
  rw [residuals_card, dimensions.1, dimensions.2.1] at h
  norm_num at h ⊢
  exact h

#print axioms dimensions
#print axioms rank_le_135
end
end ProximityGap.TaylorParentStrictBlock
