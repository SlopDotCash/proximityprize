/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.WeightedProfileEighthRank1

/-! Kernel values of the local-rank slices 10 through 15 at rate 1/8.
The chain keeps the largest reductions in separate compilation units. -/
set_option autoImplicit false
namespace ProximityGap.WeightedProfileEighthRank2
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000
open WeightedProfileEighthRank0 (row)

private theorem advance {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a)
    (next : f i = b) : sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem row_10 : row 10 = 3312193767 := by decide +kernel
private theorem row_11 : row 11 = 3279773019 := by decide +kernel
private theorem row_12 : row 12 = 3247478229 := by decide +kernel
private theorem row_13 : row 13 = 3215379981 := by decide +kernel
private theorem row_14 : row 14 = 3183409251 := by decide +kernel
private theorem row_15 : row 15 = 3151636869 := by decide +kernel

set_option maxHeartbeats 5000000 in
-- Assemble the individual reductions using the recurrence for the finite sum.
/-- Sum over the indicated block of exponents. -/
theorem block : sumTo (fun a => row (10 + a)) 6 = 19389871116 := by
  have h0 : sumTo (fun a => row (10 + a)) 0 = 0 := rfl
  have h1 : sumTo (fun a => row (10 + a)) 1 = 3312193767 :=
    advance h0 row_10
  have h2 : sumTo (fun a => row (10 + a)) 2 = 6591966786 :=
    advance h1 row_11
  have h3 : sumTo (fun a => row (10 + a)) 3 = 9839445015 :=
    advance h2 row_12
  have h4 : sumTo (fun a => row (10 + a)) 4 = 13054824996 :=
    advance h3 row_13
  have h5 : sumTo (fun a => row (10 + a)) 5 = 16238234247 :=
    advance h4 row_14
  have h6 : sumTo (fun a => row (10 + a)) 6 = 19389871116 :=
    advance h5 row_15
  exact h6

#print axioms block
end ProximityGap.WeightedProfileEighthRank2
