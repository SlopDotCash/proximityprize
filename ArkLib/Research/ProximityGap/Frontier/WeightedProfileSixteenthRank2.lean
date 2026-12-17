/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.WeightedProfileSixteenthRank1

/-! Kernel values of the local-rank slices 8 through 11 at rate 1/16.
The chain keeps the largest reductions in separate compilation units. -/
set_option autoImplicit false
namespace ProximityGap.WeightedProfileSixteenthRank2
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000
open WeightedProfileSixteenthRank0 (row)

private theorem advance {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a)
    (next : f i = b) : sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem row_8 : row 8 = 4528900642 := by decide +kernel
private theorem row_9 : row 9 = 4491363345 := by decide +kernel
private theorem row_10 : row 10 = 4453945717 := by decide +kernel
private theorem row_11 : row 11 = 4416716139 := by decide +kernel

set_option maxHeartbeats 5000000 in
-- Assemble the individual reductions using the recurrence for the finite sum.
/-- Sum over the indicated block of exponents. -/
theorem block : sumTo (fun a => row (8 + a)) 4 = 17890925843 := by
  have h0 : sumTo (fun a => row (8 + a)) 0 = 0 := rfl
  have h1 : sumTo (fun a => row (8 + a)) 1 = 4528900642 :=
    advance h0 row_8
  have h2 : sumTo (fun a => row (8 + a)) 2 = 9020263987 :=
    advance h1 row_9
  have h3 : sumTo (fun a => row (8 + a)) 3 = 13474209704 :=
    advance h2 row_10
  have h4 : sumTo (fun a => row (8 + a)) 4 = 17890925843 :=
    advance h3 row_11
  exact h4

#print axioms block
end ProximityGap.WeightedProfileSixteenthRank2
