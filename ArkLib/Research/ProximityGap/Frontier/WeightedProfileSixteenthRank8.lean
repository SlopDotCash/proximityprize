/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.WeightedProfileSixteenthRank7

/-! Kernel values of the local-rank slices 33 through 37 at rate 1/16.
The chain keeps the largest reductions in separate compilation units. -/
set_option autoImplicit false
namespace ProximityGap.WeightedProfileSixteenthRank8
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000
open WeightedProfileSixteenthRank0 (row)

private theorem advance {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a)
    (next : f i = b) : sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem row_33 : row 33 = 3636215781 := by decide +kernel
private theorem row_34 : row 34 = 3602490781 := by decide +kernel
private theorem row_35 : row 35 = 3568953831 := by decide +kernel
private theorem row_36 : row 36 = 3535536556 := by decide +kernel
private theorem row_37 : row 37 = 3502307391 := by decide +kernel

set_option maxHeartbeats 5000000 in
-- Assemble the individual reductions using the recurrence for the finite sum.
/-- Sum over the indicated block of exponents. -/
theorem block : sumTo (fun a => row (33 + a)) 5 = 17845504340 := by
  have h0 : sumTo (fun a => row (33 + a)) 0 = 0 := rfl
  have h1 : sumTo (fun a => row (33 + a)) 1 = 3636215781 :=
    advance h0 row_33
  have h2 : sumTo (fun a => row (33 + a)) 2 = 7238706562 :=
    advance h1 row_34
  have h3 : sumTo (fun a => row (33 + a)) 3 = 10807660393 :=
    advance h2 row_35
  have h4 : sumTo (fun a => row (33 + a)) 4 = 14343196949 :=
    advance h3 row_36
  have h5 : sumTo (fun a => row (33 + a)) 5 = 17845504340 :=
    advance h4 row_37
  exact h5

#print axioms block
end ProximityGap.WeightedProfileSixteenthRank8
