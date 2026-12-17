/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.UnrestrictedResultantList

/-! Exact capped-source and strict surplus checks for the rate 1/2 profile.
-/
set_option autoImplicit false
namespace ProximityGap.PinnedProfileHalfSource
open UnrestrictedResultantLists
set_option maxRecDepth 1000000

set_option maxHeartbeats 10000000 in
-- Evaluate the complete source sum by kernel reduction.
/-- Exact source-column budget at the proposed agreement. -/
theorem cols : source (536870912 - 1) (330 * 726479041) 194 443 64 = 7420356949760508215 := by
  decide +kernel

/-- The source exceeds the total local-rank budget. -/
theorem surplus : 2 ^ 30 * 6910745930 < 7420356949760508215 := by decide +kernel

set_option maxHeartbeats 10000000 in
-- The adjacent threshold requires a second evaluation.
/-- At one less agreement this fixed interpolation profile has no strict surplus. -/
theorem boundary : source (536870912 - 1) (330 * 726479040) 194 443 64 ≤ 2 ^ 30 * 6910745930 := by
  decide +kernel

#print axioms cols
#print axioms surplus
#print axioms boundary
end ProximityGap.PinnedProfileHalfSource
