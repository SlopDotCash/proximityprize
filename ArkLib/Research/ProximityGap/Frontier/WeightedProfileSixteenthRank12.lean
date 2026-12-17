/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.WeightedProfileSixteenthRank11

/-! Kernel values of the local-rank slices 55 through 61 at rate 1/16.
The chain keeps the largest reductions in separate compilation units. -/
set_option autoImplicit false
namespace ProximityGap.WeightedProfileSixteenthRank12
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000
open WeightedProfileSixteenthRank0 (row)

private theorem advance {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a)
    (next : f i = b) : sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem row_55 : row 55 = 2930615871 := by decide +kernel
private theorem row_56 : row 56 = 2900367106 := by decide +kernel
private theorem row_57 : row 57 = 2870320731 := by decide +kernel
private theorem row_58 : row 58 = 2840408617 := by decide +kernel
private theorem row_59 : row 59 = 2810701707 := by decide +kernel
private theorem row_60 : row 60 = 2781131788 := by decide +kernel
private theorem row_61 : row 61 = 2751770139 := by decide +kernel

set_option maxHeartbeats 5000000 in
-- Assemble the individual reductions using the recurrence for the finite sum.
/-- Sum over the indicated block of exponents. -/
theorem block : sumTo (fun a => row (55 + a)) 7 = 19885315959 := by
  have h0 : sumTo (fun a => row (55 + a)) 0 = 0 := rfl
  have h1 : sumTo (fun a => row (55 + a)) 1 = 2930615871 :=
    advance h0 row_55
  have h2 : sumTo (fun a => row (55 + a)) 2 = 5830982977 :=
    advance h1 row_56
  have h3 : sumTo (fun a => row (55 + a)) 3 = 8701303708 :=
    advance h2 row_57
  have h4 : sumTo (fun a => row (55 + a)) 4 = 11541712325 :=
    advance h3 row_58
  have h5 : sumTo (fun a => row (55 + a)) 5 = 14352414032 :=
    advance h4 row_59
  have h6 : sumTo (fun a => row (55 + a)) 6 = 17133545820 :=
    advance h5 row_60
  have h7 : sumTo (fun a => row (55 + a)) 7 = 19885315959 :=
    advance h6 row_61
  exact h7

#print axioms block
end ProximityGap.WeightedProfileSixteenthRank12
