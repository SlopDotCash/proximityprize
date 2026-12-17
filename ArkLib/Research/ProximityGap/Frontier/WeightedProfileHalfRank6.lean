/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.WeightedProfileHalfRank5

/-! Kernel values of the local-rank slices 113 through 116 at rate 1/2.
The chain keeps the largest reductions in separate compilation units. -/
set_option autoImplicit false
namespace ProximityGap.WeightedProfileHalfRank6
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000
open WeightedProfileHalfRank0 (row)

private theorem advance {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a)
    (next : f i = b) : sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem row_113 : row 113 = 5173075 := by decide +kernel
private theorem row_114 : row 114 = 2776074 := by decide +kernel
private theorem row_115 : row 115 = 1047267 := by decide +kernel
private theorem row_116 : row 116 = 175528 := by decide +kernel

set_option maxHeartbeats 5000000 in
-- Assemble the individual reductions using the recurrence for the finite sum.
/-- Sum over the indicated block of exponents. -/
theorem block : sumTo (fun a => row (113 + a)) 4 = 9171944 := by
  have h0 : sumTo (fun a => row (113 + a)) 0 = 0 := rfl
  have h1 : sumTo (fun a => row (113 + a)) 1 = 5173075 :=
    advance h0 row_113
  have h2 : sumTo (fun a => row (113 + a)) 2 = 7949149 :=
    advance h1 row_114
  have h3 : sumTo (fun a => row (113 + a)) 3 = 8996416 :=
    advance h2 row_115
  have h4 : sumTo (fun a => row (113 + a)) 4 = 9171944 :=
    advance h3 row_116
  exact h4

#print axioms block
end ProximityGap.WeightedProfileHalfRank6
