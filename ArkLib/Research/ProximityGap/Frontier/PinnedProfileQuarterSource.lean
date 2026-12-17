/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.UnrestrictedResultantList

/-! Exact capped-source and strict surplus checks for the rate 1/4 profile.
-/
set_option autoImplicit false
namespace ProximityGap.PinnedProfileQuarterSource
open UnrestrictedResultantLists
set_option maxRecDepth 1000000

set_option maxHeartbeats 10000000 in
-- Evaluate the complete source sum by kernel reduction.
/-- Exact source-column budget at the proposed agreement. -/
theorem cols : source (268435456 - 1) (307 * 479665968) 248 546 82 = 11335348045235141508 := by
  decide +kernel

/-- The source exceeds the total local-rank budget. -/
theorem surplus : 2 ^ 30 * 10556865483 < 11335348045235141508 := by decide +kernel

set_option maxHeartbeats 10000000 in
-- The adjacent threshold requires a second evaluation.
/-- At one less agreement this fixed interpolation profile has no strict surplus. -/
theorem boundary : source (268435456 - 1) (307 * 479665967) 248 546 82 ≤ 2 ^ 30 * 10556865483 := by
  decide +kernel

#print axioms cols
#print axioms surplus
#print axioms boundary
end ProximityGap.PinnedProfileQuarterSource
