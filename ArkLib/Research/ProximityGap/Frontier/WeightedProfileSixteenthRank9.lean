/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.WeightedProfileSixteenthRank8

/-! Kernel values of the local-rank slices 38 through 42 at rate 1/16.
The chain keeps the largest reductions in separate compilation units. -/
set_option autoImplicit false
namespace ProximityGap.WeightedProfileSixteenthRank9
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000
open WeightedProfileSixteenthRank0 (row)

private theorem advance {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a)
    (next : f i = b) : sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem row_38 : row 38 = 3469198057 := by decide +kernel
private theorem row_39 : row 39 = 3436277127 := by decide +kernel
private theorem row_40 : row 40 = 3403476418 := by decide +kernel
private theorem row_41 : row 41 = 3370864659 := by decide +kernel
private theorem row_42 : row 42 = 3338373745 := by decide +kernel

set_option maxHeartbeats 5000000 in
-- Assemble the individual reductions using the recurrence for the finite sum.
/-- Sum over the indicated block of exponents. -/
theorem block : sumTo (fun a => row (38 + a)) 5 = 17018190006 := by
  have h0 : sumTo (fun a => row (38 + a)) 0 = 0 := rfl
  have h1 : sumTo (fun a => row (38 + a)) 1 = 3469198057 :=
    advance h0 row_38
  have h2 : sumTo (fun a => row (38 + a)) 2 = 6905475184 :=
    advance h1 row_39
  have h3 : sumTo (fun a => row (38 + a)) 3 = 10308951602 :=
    advance h2 row_40
  have h4 : sumTo (fun a => row (38 + a)) 4 = 13679816261 :=
    advance h3 row_41
  have h5 : sumTo (fun a => row (38 + a)) 5 = 17018190006 :=
    advance h4 row_42
  exact h5

#print axioms block
end ProximityGap.WeightedProfileSixteenthRank9
