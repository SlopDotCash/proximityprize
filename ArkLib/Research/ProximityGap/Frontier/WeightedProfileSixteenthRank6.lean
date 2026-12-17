/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.WeightedProfileSixteenthRank5

/-! Kernel values of the local-rank slices 24 through 27 at rate 1/16.
The chain keeps the largest reductions in separate compilation units. -/
set_option autoImplicit false
namespace ProximityGap.WeightedProfileSixteenthRank6
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000
open WeightedProfileSixteenthRank0 (row)

private theorem advance {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a)
    (next : f i = b) : sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem row_24 : row 24 = 3946493506 := by decide +kernel
private theorem row_25 : row 25 = 3911417961 := by decide +kernel
private theorem row_26 : row 26 = 3876462085 := by decide +kernel
private theorem row_27 : row 27 = 3841694259 := by decide +kernel

set_option maxHeartbeats 5000000 in
-- Assemble the individual reductions using the recurrence for the finite sum.
/-- Sum over the indicated block of exponents. -/
theorem block : sumTo (fun a => row (24 + a)) 4 = 15576067811 := by
  have h0 : sumTo (fun a => row (24 + a)) 0 = 0 := rfl
  have h1 : sumTo (fun a => row (24 + a)) 1 = 3946493506 :=
    advance h0 row_24
  have h2 : sumTo (fun a => row (24 + a)) 2 = 7857911467 :=
    advance h1 row_25
  have h3 : sumTo (fun a => row (24 + a)) 3 = 11734373552 :=
    advance h2 row_26
  have h4 : sumTo (fun a => row (24 + a)) 4 = 15576067811 :=
    advance h3 row_27
  exact h4

#print axioms block
end ProximityGap.WeightedProfileSixteenthRank6
