/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointRateQuarter

/-! # Exact joint-support source count for ThirdJointRateQuarter (rate 1/4)

Evaluates `ThirdJointRateQuarter.Counts.columns` via kernel reduction.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointQuarterColumns
open ThirdJointSourceCount ThirdJointRateQuarter

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 12000000 in
theorem columns :
    source (268435456 - 1) (541 * 479063281) 965 weight (fun _ => 194) = 187622367552734299618 := by
  decide +kernel

#print axioms columns
end ProximityGap.ThirdJointQuarterColumns
