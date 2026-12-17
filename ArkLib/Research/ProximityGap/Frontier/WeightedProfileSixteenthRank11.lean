/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.WeightedProfileSixteenthRank10

/-! Kernel values of the local-rank slices 49 through 54 at rate 1/16.
The chain keeps the largest reductions in separate compilation units. -/
set_option autoImplicit false
namespace ProximityGap.WeightedProfileSixteenthRank11
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000
open WeightedProfileSixteenthRank0 (row)

private theorem advance {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a)
    (next : f i = b) : sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem row_49 : row 49 = 3115459167 := by decide +kernel
private theorem row_50 : row 50 = 3084228853 := by decide +kernel
private theorem row_51 : row 51 = 3053193999 := by decide +kernel
private theorem row_52 : row 52 = 3022286620 := by decide +kernel
private theorem row_53 : row 53 = 2991576759 := by decide +kernel
private theorem row_54 : row 54 = 2960996401 := by decide +kernel

set_option maxHeartbeats 5000000 in
-- Assemble the individual reductions using the recurrence for the finite sum.
/-- Sum over the indicated block of exponents. -/
theorem block : sumTo (fun a => row (49 + a)) 6 = 18227741799 := by
  have h0 : sumTo (fun a => row (49 + a)) 0 = 0 := rfl
  have h1 : sumTo (fun a => row (49 + a)) 1 = 3115459167 :=
    advance h0 row_49
  have h2 : sumTo (fun a => row (49 + a)) 2 = 6199688020 :=
    advance h1 row_50
  have h3 : sumTo (fun a => row (49 + a)) 3 = 9252882019 :=
    advance h2 row_51
  have h4 : sumTo (fun a => row (49 + a)) 4 = 12275168639 :=
    advance h3 row_52
  have h5 : sumTo (fun a => row (49 + a)) 5 = 15266745398 :=
    advance h4 row_53
  have h6 : sumTo (fun a => row (49 + a)) 6 = 18227741799 :=
    advance h5 row_54
  exact h6

#print axioms block
end ProximityGap.WeightedProfileSixteenthRank11
