/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.WeightedProfileSixteenthRank13

/-! Kernel values of the local-rank slices 69 through 76 at rate 1/16.
The chain keeps the largest reductions in separate compilation units. -/
set_option autoImplicit false
namespace ProximityGap.WeightedProfileSixteenthRank14
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000
open WeightedProfileSixteenthRank0 (row)

private theorem advance {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a)
    (next : f i = b) : sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem row_69 : row 69 = 2523179247 := by decide +kernel
private theorem row_70 : row 70 = 2495420473 := by decide +kernel
private theorem row_71 : row 71 = 2467889079 := by decide +kernel
private theorem row_72 : row 72 = 2440515970 := by decide +kernel
private theorem row_73 : row 73 = 2413374819 := by decide +kernel
private theorem row_74 : row 74 = 2386396321 := by decide +kernel
private theorem row_75 : row 75 = 2359654611 := by decide +kernel
private theorem row_76 : row 76 = 2333080156 := by decide +kernel

set_option maxHeartbeats 5000000 in
-- Assemble the individual reductions using the recurrence for the finite sum.
/-- Sum over the indicated block of exponents. -/
theorem block : sumTo (fun a => row (69 + a)) 8 = 19419510676 := by
  have h0 : sumTo (fun a => row (69 + a)) 0 = 0 := rfl
  have h1 : sumTo (fun a => row (69 + a)) 1 = 2523179247 :=
    advance h0 row_69
  have h2 : sumTo (fun a => row (69 + a)) 2 = 5018599720 :=
    advance h1 row_70
  have h3 : sumTo (fun a => row (69 + a)) 3 = 7486488799 :=
    advance h2 row_71
  have h4 : sumTo (fun a => row (69 + a)) 4 = 9927004769 :=
    advance h3 row_72
  have h5 : sumTo (fun a => row (69 + a)) 5 = 12340379588 :=
    advance h4 row_73
  have h6 : sumTo (fun a => row (69 + a)) 6 = 14726775909 :=
    advance h5 row_74
  have h7 : sumTo (fun a => row (69 + a)) 7 = 17086430520 :=
    advance h6 row_75
  have h8 : sumTo (fun a => row (69 + a)) 8 = 19419510676 :=
    advance h7 row_76
  exact h8

#print axioms block
end ProximityGap.WeightedProfileSixteenthRank14
