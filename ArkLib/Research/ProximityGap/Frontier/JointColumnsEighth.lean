/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointSourceCount
import ArkLib.Research.ProximityGap.Frontier.TaperedLayersEighth

/-! # Exact joint-support source at rate 1/8

Restrict the sum of exponents of the two highest jets to 231.
The derivative ceiling is the previously certified tapered schedule.
-/
set_option autoImplicit false
namespace ProximityGap.JointColumnsEighth
open ThirdJointSourceCount ThirdTaylorParentBand Finset
open TaperedLayersEighth (weight)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 12000000 in
-- The kernel evaluates one clipped triangular sum for each degree and joint exponent.
theorem columns :
    source (134217728 - 1) (530 * 316711252) 1250 weight (fun _ => 231) = 281505171295806932395 := by
  decide +kernel

theorem surplus :
    (2 ^ 30) * 262140585147 <
      ∑ t ∈ range (1250 + 1), (band t 0 (weight t) 231).card *
        (530 * 316711252 - (134217728 - 1) * t) := by
  rw [← source_eq (134217728 - 1) (530 * 316711252) 1250 weight (fun _ => 231), columns]
  decide +kernel

#print axioms columns
#print axioms surplus
end ProximityGap.JointColumnsEighth
