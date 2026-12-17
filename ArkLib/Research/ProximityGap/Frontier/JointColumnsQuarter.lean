/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointSourceCount
import ArkLib.Research.ProximityGap.Frontier.TaperedLayersQuarter

/-! # Exact joint-support source at rate 1/4

Restrict the sum of exponents of the two highest jets to 194.
The derivative ceiling is the previously certified tapered schedule.
-/
set_option autoImplicit false
namespace ProximityGap.JointColumnsQuarter
open ThirdJointSourceCount ThirdTaylorParentBand Finset
open TaperedLayersQuarter (weight)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 12000000 in
-- The kernel evaluates one clipped triangular sum for each degree and joint exponent.
theorem columns :
    source (268435456 - 1) (541 * 479063281) 965 weight (fun _ => 194) = 187622367552734299618 := by
  decide +kernel

theorem surplus :
    (2 ^ 30) * 174736946236 <
      ∑ t ∈ range (965 + 1), (band t 0 (weight t) 194).card *
        (541 * 479063281 - (268435456 - 1) * t) := by
  rw [← source_eq (268435456 - 1) (541 * 479063281) 965 weight (fun _ => 194), columns]
  decide +kernel

#print axioms columns
#print axioms surplus
end ProximityGap.JointColumnsQuarter
