/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.UnrestrictedResultantList

/-! Check both sides of the capped-source boundary at rate 1/2. -/
set_option autoImplicit false
namespace ProximityGap.WeightedProfileHalfSource
open UnrestrictedResultantLists
set_option maxRecDepth 1000000

set_option maxHeartbeats 20000000 in
-- Evaluate the full source count by kernel reduction.
/-- Source columns at the claimed number of agreements. -/
theorem cols :
    source (536870912 - 1) (592 * 725979861) 348 796 116 = 134263150544970837538 := by
  decide +kernel

theorem surplus : 2 ^ 30 * 125042302824 < 134263150544970837538 := by decide +kernel

set_option maxHeartbeats 20000000 in
-- The adjacent threshold needs a second evaluation of the same sum.
/-- The fixed source has no strict surplus with one fewer agreement. -/
theorem boundary :
    source (536870912 - 1) (592 * 725979860) 348 796 116 ≤ 2 ^ 30 * 125042302824 := by
  decide +kernel

#print axioms cols
#print axioms surplus
#print axioms boundary
end ProximityGap.WeightedProfileHalfSource
