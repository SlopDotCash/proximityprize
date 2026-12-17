/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.WeightedProfileEighthRank6

/-! Kernel values of the local-rank slices 44 through 52 at rate 1/8.
The chain keeps the largest reductions in separate compilation units. -/
set_option autoImplicit false
namespace ProximityGap.WeightedProfileEighthRank7
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000
open WeightedProfileEighthRank0 (row)

private theorem advance {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a)
    (next : f i = b) : sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem row_44 : row 44 = 2307007820 := by decide +kernel
private theorem row_45 : row 45 = 2280840286 := by decide +kernel
private theorem row_46 : row 46 = 2254834400 := by decide +kernel
private theorem row_47 : row 47 = 2229058152 := by decide +kernel
private theorem row_48 : row 48 = 2203430733 := by decide +kernel
private theorem row_49 : row 49 = 2178020865 := by decide +kernel
private theorem row_50 : row 50 = 2152747601 := by decide +kernel
private theorem row_51 : row 51 = 2127680413 := by decide +kernel
private theorem row_52 : row 52 = 2102738198 := by decide +kernel

set_option maxHeartbeats 5000000 in
-- Assemble the individual reductions using the recurrence for the finite sum.
/-- Sum over the indicated block of exponents. -/
theorem block : sumTo (fun a => row (44 + a)) 9 = 19836358468 := by
  have h0 : sumTo (fun a => row (44 + a)) 0 = 0 := rfl
  have h1 : sumTo (fun a => row (44 + a)) 1 = 2307007820 :=
    advance h0 row_44
  have h2 : sumTo (fun a => row (44 + a)) 2 = 4587848106 :=
    advance h1 row_45
  have h3 : sumTo (fun a => row (44 + a)) 3 = 6842682506 :=
    advance h2 row_46
  have h4 : sumTo (fun a => row (44 + a)) 4 = 9071740658 :=
    advance h3 row_47
  have h5 : sumTo (fun a => row (44 + a)) 5 = 11275171391 :=
    advance h4 row_48
  have h6 : sumTo (fun a => row (44 + a)) 6 = 13453192256 :=
    advance h5 row_49
  have h7 : sumTo (fun a => row (44 + a)) 7 = 15605939857 :=
    advance h6 row_50
  have h8 : sumTo (fun a => row (44 + a)) 8 = 17733620270 :=
    advance h7 row_51
  have h9 : sumTo (fun a => row (44 + a)) 9 = 19836358468 :=
    advance h8 row_52
  exact h9

#print axioms block
end ProximityGap.WeightedProfileEighthRank7
