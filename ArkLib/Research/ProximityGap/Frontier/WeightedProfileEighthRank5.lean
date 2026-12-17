/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.WeightedProfileEighthRank4

/-! Kernel values of the local-rank slices 29 through 35 at rate 1/8.
The chain keeps the largest reductions in separate compilation units. -/
set_option autoImplicit false
namespace ProximityGap.WeightedProfileEighthRank5
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000
open WeightedProfileEighthRank0 (row)

private theorem advance {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a)
    (next : f i = b) : sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem row_29 : row 29 = 2724381453 := by decide +kernel
private theorem row_30 : row 30 = 2695173627 := by decide +kernel
private theorem row_31 : row 31 = 2666187669 := by decide +kernel
private theorem row_32 : row 32 = 2637353799 := by decide +kernel
private theorem row_33 : row 33 = 2608745871 := by decide +kernel
private theorem row_34 : row 34 = 2580293931 := by decide +kernel
private theorem row_35 : row 35 = 2552072259 := by decide +kernel

set_option maxHeartbeats 5000000 in
-- Assemble the individual reductions using the recurrence for the finite sum.
/-- Sum over the indicated block of exponents. -/
theorem block : sumTo (fun a => row (29 + a)) 7 = 18464208609 := by
  have h0 : sumTo (fun a => row (29 + a)) 0 = 0 := rfl
  have h1 : sumTo (fun a => row (29 + a)) 1 = 2724381453 :=
    advance h0 row_29
  have h2 : sumTo (fun a => row (29 + a)) 2 = 5419555080 :=
    advance h1 row_30
  have h3 : sumTo (fun a => row (29 + a)) 3 = 8085742749 :=
    advance h2 row_31
  have h4 : sumTo (fun a => row (29 + a)) 4 = 10723096548 :=
    advance h3 row_32
  have h5 : sumTo (fun a => row (29 + a)) 5 = 13331842419 :=
    advance h4 row_33
  have h6 : sumTo (fun a => row (29 + a)) 6 = 15912136350 :=
    advance h5 row_34
  have h7 : sumTo (fun a => row (29 + a)) 7 = 18464208609 :=
    advance h6 row_35
  exact h7

#print axioms block
end ProximityGap.WeightedProfileEighthRank5
