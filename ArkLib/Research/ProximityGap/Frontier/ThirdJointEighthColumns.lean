/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointRateEighth

/-! # Exact joint-support source count for ThirdJointRateEighth (rate 1/8)

Evaluates `ThirdJointRateEighth.Counts.columns` via kernel reduction.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointEighthColumns
open ThirdJointSourceCount ThirdJointRateEighth

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 12000000 in
theorem columns :
    source (134217728 - 1) (530 * 316695773) 1250 weight (fun _ => 231) = 281471310353991264463 := by
  decide +kernel

#print axioms columns
end ProximityGap.ThirdJointEighthColumns
