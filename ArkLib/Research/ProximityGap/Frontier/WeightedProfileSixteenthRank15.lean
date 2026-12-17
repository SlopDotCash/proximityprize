/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.WeightedProfileSixteenthRank14

/-! Kernel values of the local-rank slices 77 through 85 at rate 1/16.
The chain keeps the largest reductions in separate compilation units. -/
set_option autoImplicit false
namespace ProximityGap.WeightedProfileSixteenthRank15
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000
open WeightedProfileSixteenthRank0 (row)

private theorem advance {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a)
    (next : f i = b) : sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem row_77 : row 77 = 2306747571 := by decide +kernel
private theorem row_78 : row 78 = 2280587077 := by decide +kernel
private theorem row_79 : row 79 = 2254673265 := by decide +kernel
private theorem row_80 : row 80 = 2228929586 := by decide +kernel
private theorem row_81 : row 81 = 2203422368 := by decide +kernel
private theorem row_82 : row 82 = 2178072074 := by decide +kernel
private theorem row_83 : row 83 = 2152945746 := by decide +kernel
private theorem row_84 : row 84 = 2127963727 := by decide +kernel
private theorem row_85 : row 85 = 2103193791 := by decide +kernel

set_option maxHeartbeats 5000000 in
-- Assemble the individual reductions using the recurrence for the finite sum.
/-- Sum over the indicated block of exponents. -/
theorem block : sumTo (fun a => row (77 + a)) 9 = 19836535205 := by
  have h0 : sumTo (fun a => row (77 + a)) 0 = 0 := rfl
  have h1 : sumTo (fun a => row (77 + a)) 1 = 2306747571 :=
    advance h0 row_77
  have h2 : sumTo (fun a => row (77 + a)) 2 = 4587334648 :=
    advance h1 row_78
  have h3 : sumTo (fun a => row (77 + a)) 3 = 6842007913 :=
    advance h2 row_79
  have h4 : sumTo (fun a => row (77 + a)) 4 = 9070937499 :=
    advance h3 row_80
  have h5 : sumTo (fun a => row (77 + a)) 5 = 11274359867 :=
    advance h4 row_81
  have h6 : sumTo (fun a => row (77 + a)) 6 = 13452431941 :=
    advance h5 row_82
  have h7 : sumTo (fun a => row (77 + a)) 7 = 15605377687 :=
    advance h6 row_83
  have h8 : sumTo (fun a => row (77 + a)) 8 = 17733341414 :=
    advance h7 row_84
  have h9 : sumTo (fun a => row (77 + a)) 9 = 19836535205 :=
    advance h8 row_85
  exact h9

#print axioms block
end ProximityGap.WeightedProfileSixteenthRank15
