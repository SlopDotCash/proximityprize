/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.UnrestrictedResultantList

/-! Check both sides of the capped-source boundary at rate 1/16. -/
set_option autoImplicit false
namespace ProximityGap.WeightedProfileSixteenthSource
open UnrestrictedResultantLists
set_option maxRecDepth 1000000

set_option maxHeartbeats 20000000 in
-- Evaluate the full source count by kernel reduction.
/-- Source columns at the claimed number of agreements. -/
theorem cols :
    source (67108864 - 1) (521 * 210474786) 625 1631 208 = 422827547613926533680 := by
  decide +kernel

theorem surplus : 2 ^ 30 * 393788836846 < 422827547613926533680 := by decide +kernel

set_option maxHeartbeats 20000000 in
-- The adjacent threshold needs a second evaluation of the same sum.
/-- The fixed source has no strict surplus with one fewer agreement. -/
theorem boundary :
    source (67108864 - 1) (521 * 210474785) 625 1631 208 ≤ 2 ^ 30 * 393788836846 := by
  decide +kernel

#print axioms cols
#print axioms surplus
#print axioms boundary
end ProximityGap.WeightedProfileSixteenthSource
