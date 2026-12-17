/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.WeightedProfileEighthRank5

/-! Kernel values of the local-rank slices 36 through 43 at rate 1/8.
The chain keeps the largest reductions in separate compilation units. -/
set_option autoImplicit false
namespace ProximityGap.WeightedProfileEighthRank6
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000
open WeightedProfileEighthRank0 (row)

private theorem advance {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a)
    (next : f i = b) : sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem row_36 : row 36 = 2524010709 := by decide +kernel
private theorem row_37 : row 37 = 2496184005 := by decide +kernel
private theorem row_38 : row 38 = 2468521791 := by decide +kernel
private theorem row_39 : row 39 = 2441099253 := by decide +kernel
private theorem row_40 : row 40 = 2413845807 := by decide +kernel
private theorem row_41 : row 41 = 2386837119 := by decide +kernel
private theorem row_42 : row 42 = 2360002359 := by decide +kernel
private theorem row_43 : row 43 = 2333417691 := by decide +kernel

set_option maxHeartbeats 5000000 in
-- Assemble the individual reductions using the recurrence for the finite sum.
/-- Sum over the indicated block of exponents. -/
theorem block : sumTo (fun a => row (36 + a)) 8 = 19423918734 := by
  have h0 : sumTo (fun a => row (36 + a)) 0 = 0 := rfl
  have h1 : sumTo (fun a => row (36 + a)) 1 = 2524010709 :=
    advance h0 row_36
  have h2 : sumTo (fun a => row (36 + a)) 2 = 5020194714 :=
    advance h1 row_37
  have h3 : sumTo (fun a => row (36 + a)) 3 = 7488716505 :=
    advance h2 row_38
  have h4 : sumTo (fun a => row (36 + a)) 4 = 9929815758 :=
    advance h3 row_39
  have h5 : sumTo (fun a => row (36 + a)) 5 = 12343661565 :=
    advance h4 row_40
  have h6 : sumTo (fun a => row (36 + a)) 6 = 14730498684 :=
    advance h5 row_41
  have h7 : sumTo (fun a => row (36 + a)) 7 = 17090501043 :=
    advance h6 row_42
  have h8 : sumTo (fun a => row (36 + a)) 8 = 19423918734 :=
    advance h7 row_43
  exact h8

#print axioms block
end ProximityGap.WeightedProfileEighthRank6
