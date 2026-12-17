/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.WeightedProfileSixteenthRank4

/-! Kernel values of the local-rank slices 20 through 23 at rate 1/16.
The chain keeps the largest reductions in separate compilation units. -/
set_option autoImplicit false
namespace ProximityGap.WeightedProfileSixteenthRank5
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000
open WeightedProfileSixteenthRank0 (row)

private theorem advance {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a)
    (next : f i = b) : sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem row_20 : row 20 = 4088402662 := by decide +kernel
private theorem row_21 : row 21 = 4052711679 := by decide +kernel
private theorem row_22 : row 22 = 4017140365 := by decide +kernel
private theorem row_23 : row 23 = 3981757101 := by decide +kernel

set_option maxHeartbeats 5000000 in
-- Assemble the individual reductions using the recurrence for the finite sum.
/-- Sum over the indicated block of exponents. -/
theorem block : sumTo (fun a => row (20 + a)) 4 = 16140011807 := by
  have h0 : sumTo (fun a => row (20 + a)) 0 = 0 := rfl
  have h1 : sumTo (fun a => row (20 + a)) 1 = 4088402662 :=
    advance h0 row_20
  have h2 : sumTo (fun a => row (20 + a)) 2 = 8141114341 :=
    advance h1 row_21
  have h3 : sumTo (fun a => row (20 + a)) 3 = 12158254706 :=
    advance h2 row_22
  have h4 : sumTo (fun a => row (20 + a)) 4 = 16140011807 :=
    advance h3 row_23
  exact h4

#print axioms block
end ProximityGap.WeightedProfileSixteenthRank5
