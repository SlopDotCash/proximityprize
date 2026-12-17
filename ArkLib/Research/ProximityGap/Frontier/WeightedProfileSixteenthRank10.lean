/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.WeightedProfileSixteenthRank9

/-! Kernel values of the local-rank slices 43 through 48 at rate 1/16.
The chain keeps the largest reductions in separate compilation units. -/
set_option autoImplicit false
namespace ProximityGap.WeightedProfileSixteenthRank10
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000
open WeightedProfileSixteenthRank0 (row)

private theorem advance {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a)
    (next : f i = b) : sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem row_43 : row 43 = 3306072579 := by decide +kernel
private theorem row_44 : row 44 = 3273893116 := by decide +kernel
private theorem row_45 : row 45 = 3241904451 := by decide +kernel
private theorem row_46 : row 46 = 3210038581 := by decide +kernel
private theorem row_47 : row 47 = 3178364811 := by decide +kernel
private theorem row_48 : row 48 = 3146815162 := by decide +kernel

set_option maxHeartbeats 5000000 in
-- Assemble the individual reductions using the recurrence for the finite sum.
/-- Sum over the indicated block of exponents. -/
theorem block : sumTo (fun a => row (43 + a)) 6 = 19357088700 := by
  have h0 : sumTo (fun a => row (43 + a)) 0 = 0 := rfl
  have h1 : sumTo (fun a => row (43 + a)) 1 = 3306072579 :=
    advance h0 row_43
  have h2 : sumTo (fun a => row (43 + a)) 2 = 6579965695 :=
    advance h1 row_44
  have h3 : sumTo (fun a => row (43 + a)) 3 = 9821870146 :=
    advance h2 row_45
  have h4 : sumTo (fun a => row (43 + a)) 4 = 13031908727 :=
    advance h3 row_46
  have h5 : sumTo (fun a => row (43 + a)) 5 = 16210273538 :=
    advance h4 row_47
  have h6 : sumTo (fun a => row (43 + a)) 6 = 19357088700 :=
    advance h5 row_48
  exact h6

#print axioms block
end ProximityGap.WeightedProfileSixteenthRank10
