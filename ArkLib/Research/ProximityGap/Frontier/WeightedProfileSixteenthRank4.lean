/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.WeightedProfileSixteenthRank3

/-! Kernel values of the local-rank slices 16 through 19 at rate 1/16.
The chain keeps the largest reductions in separate compilation units. -/
set_option autoImplicit false
namespace ProximityGap.WeightedProfileSixteenthRank4
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000
open WeightedProfileSixteenthRank0 (row)

private theorem advance {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a)
    (next : f i = b) : sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem row_16 : row 16 = 4232773570 := by decide +kernel
private theorem row_17 : row 17 = 4196467149 := by decide +kernel
private theorem row_18 : row 18 = 4160280397 := by decide +kernel
private theorem row_19 : row 19 = 4124281695 := by decide +kernel

set_option maxHeartbeats 5000000 in
-- Assemble the individual reductions using the recurrence for the finite sum.
/-- Sum over the indicated block of exponents. -/
theorem block : sumTo (fun a => row (16 + a)) 4 = 16713802811 := by
  have h0 : sumTo (fun a => row (16 + a)) 0 = 0 := rfl
  have h1 : sumTo (fun a => row (16 + a)) 1 = 4232773570 :=
    advance h0 row_16
  have h2 : sumTo (fun a => row (16 + a)) 2 = 8429240719 :=
    advance h1 row_17
  have h3 : sumTo (fun a => row (16 + a)) 3 = 12589521116 :=
    advance h2 row_18
  have h4 : sumTo (fun a => row (16 + a)) 4 = 16713802811 :=
    advance h3 row_19
  exact h4

#print axioms block
end ProximityGap.WeightedProfileSixteenthRank4
