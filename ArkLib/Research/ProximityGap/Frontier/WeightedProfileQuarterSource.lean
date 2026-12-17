/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.UnrestrictedResultantList

/-! Check both sides of the capped-source boundary at rate 1/4. -/
set_option autoImplicit false
namespace ProximityGap.WeightedProfileQuarterSource
open UnrestrictedResultantLists
set_option maxRecDepth 1000000

set_option maxHeartbeats 20000000 in
-- Evaluate the full source count by kernel reduction.
/-- Source columns at the claimed number of agreements. -/
theorem cols :
    source (268435456 - 1) (537 * 479082834) 433 958 144 = 180788911573378632234 := by
  decide +kernel

theorem surplus : 2 ^ 30 * 168372793871 < 180788911573378632234 := by decide +kernel

set_option maxHeartbeats 20000000 in
-- The adjacent threshold needs a second evaluation of the same sum.
/-- The fixed source has no strict surplus with one fewer agreement. -/
theorem boundary :
    source (268435456 - 1) (537 * 479082833) 433 958 144 ≤ 2 ^ 30 * 168372793871 := by
  decide +kernel

#print axioms cols
#print axioms surplus
#print axioms boundary
end ProximityGap.WeightedProfileQuarterSource
