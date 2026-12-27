/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointRateHalf

/-! # Exact joint-support source count for ThirdJointRateHalf (rate 1/2)

Evaluates `ThirdJointRateHalf.Counts.columns` via kernel reduction.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointHalfColumns
open ThirdJointSourceCount ThirdJointRateHalf

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 12000000 in
theorem columns :
    source (536870912 - 1) (598 * 725938806) 808 weight (fun _ => 152) = 141497236734795947609 := by
  decide +kernel

#print axioms columns
end ProximityGap.ThirdJointHalfColumns
