/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointSourceCount
import ArkLib.Research.ProximityGap.Frontier.TaperedLayersHalf

/-! # Exact joint-support source at rate 1/2

Restrict the sum of exponents of the two highest jets to 152.
The derivative ceiling is the previously certified tapered schedule.
-/
set_option autoImplicit false
namespace ProximityGap.JointColumnsHalf
open ThirdJointSourceCount ThirdTaylorParentBand Finset
open TaperedLayersHalf (weight)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 12000000 in
-- The kernel evaluates one clipped triangular sum for each degree and joint exponent.
theorem columns :
    source (536870912 - 1) (598 * 725954410) 808 weight (fun _ => 152) = 141506094590471344323 := by
  decide +kernel

theorem surplus :
    (2 ^ 30) * 131780834200 <
      ∑ t ∈ range (808 + 1), (band t 0 (weight t) 152).card *
        (598 * 725954410 - (536870912 - 1) * t) := by
  rw [← source_eq (536870912 - 1) (598 * 725954410) 808 weight (fun _ => 152), columns]
  decide +kernel

#print axioms columns
#print axioms surplus
end ProximityGap.JointColumnsHalf
