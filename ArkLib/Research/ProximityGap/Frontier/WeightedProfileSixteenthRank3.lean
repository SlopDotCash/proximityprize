/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.WeightedProfileSixteenthRank2

/-! Kernel values of the local-rank slices 12 through 15 at rate 1/16.
The chain keeps the largest reductions in separate compilation units. -/
set_option autoImplicit false
namespace ProximityGap.WeightedProfileSixteenthRank3
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000
open WeightedProfileSixteenthRank0 (row)

private theorem advance {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a)
    (next : f i = b) : sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem row_12 : row 12 = 4379606230 := by decide +kernel
private theorem row_13 : row 13 = 4342684371 := by decide +kernel
private theorem row_14 : row 14 = 4305882181 := by decide +kernel
private theorem row_15 : row 15 = 4269268041 := by decide +kernel

set_option maxHeartbeats 5000000 in
-- Assemble the individual reductions using the recurrence for the finite sum.
/-- Sum over the indicated block of exponents. -/
theorem block : sumTo (fun a => row (12 + a)) 4 = 17297440823 := by
  have h0 : sumTo (fun a => row (12 + a)) 0 = 0 := rfl
  have h1 : sumTo (fun a => row (12 + a)) 1 = 4379606230 :=
    advance h0 row_12
  have h2 : sumTo (fun a => row (12 + a)) 2 = 8722290601 :=
    advance h1 row_13
  have h3 : sumTo (fun a => row (12 + a)) 3 = 13028172782 :=
    advance h2 row_14
  have h4 : sumTo (fun a => row (12 + a)) 4 = 17297440823 :=
    advance h3 row_15
  exact h4

#print axioms block
end ProximityGap.WeightedProfileSixteenthRank3
