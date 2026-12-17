/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointSourceCount
import ArkLib.Research.ProximityGap.Frontier.TaperedLayersSixteenth

/-! # Exact joint-support source at rate 1/16

Restrict the sum of exponents of the two highest jets to 271.
The derivative ceiling is the previously certified tapered schedule.
-/
set_option autoImplicit false
namespace ProximityGap.JointColumnsSixteenth
open ThirdJointSourceCount ThirdTaylorParentBand Finset
open TaperedLayersSixteenth (weight)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 12000000 in
-- The kernel evaluates one clipped triangular sum for each degree and joint exponent.
theorem columns :
    source (67108864 - 1) (526 * 210466114) 1649 weight (fun _ => 271) = 439758870765957577611 := by
  decide +kernel

theorem surplus :
    (2 ^ 30) * 409401473708 <
      ∑ t ∈ range (1649 + 1), (band t 0 (weight t) 271).card *
        (526 * 210466114 - (67108864 - 1) * t) := by
  rw [← source_eq (67108864 - 1) (526 * 210466114) 1649 weight (fun _ => 271), columns]
  decide +kernel

#print axioms columns
#print axioms surplus
end ProximityGap.JointColumnsSixteenth
