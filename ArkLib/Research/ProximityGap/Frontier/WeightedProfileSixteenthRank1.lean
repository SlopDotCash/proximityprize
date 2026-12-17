/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.WeightedProfileSixteenthRank0

/-! Kernel values of the local-rank slices 4 through 7 at rate 1/16.
The chain keeps the largest reductions in separate compilation units. -/
set_option autoImplicit false
namespace ProximityGap.WeightedProfileSixteenthRank1
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000
open WeightedProfileSixteenthRank0 (row)

private theorem advance {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a)
    (next : f i = b) : sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem row_4 : row 4 = 4680656806 := by decide +kernel
private theorem row_5 : row 5 = 4642504071 := by decide +kernel
private theorem row_6 : row 6 = 4604471005 := by decide +kernel
private theorem row_7 : row 7 = 4566625989 := by decide +kernel

set_option maxHeartbeats 5000000 in
-- Assemble the individual reductions using the recurrence for the finite sum.
/-- Sum over the indicated block of exponents. -/
theorem block : sumTo (fun a => row (4 + a)) 4 = 18494257871 := by
  have h0 : sumTo (fun a => row (4 + a)) 0 = 0 := rfl
  have h1 : sumTo (fun a => row (4 + a)) 1 = 4680656806 :=
    advance h0 row_4
  have h2 : sumTo (fun a => row (4 + a)) 2 = 9323160877 :=
    advance h1 row_5
  have h3 : sumTo (fun a => row (4 + a)) 3 = 13927631882 :=
    advance h2 row_6
  have h4 : sumTo (fun a => row (4 + a)) 4 = 18494257871 :=
    advance h3 row_7
  exact h4

#print axioms block
end ProximityGap.WeightedProfileSixteenthRank1
