/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.WeightedProfileEighthRank3

/-! Kernel values of the local-rank slices 22 through 28 at rate 1/8.
The chain keeps the largest reductions in separate compilation units. -/
set_option autoImplicit false
namespace ProximityGap.WeightedProfileEighthRank4
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000
open WeightedProfileEighthRank0 (row)

private theorem advance {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a)
    (next : f i = b) : sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem row_22 : row 22 = 2933752839 := by decide +kernel
private theorem row_23 : row 23 = 2903327301 := by decide +kernel
private theorem row_24 : row 24 = 2873040591 := by decide +kernel
private theorem row_25 : row 25 = 2842965039 := by decide +kernel
private theorem row_26 : row 26 = 2813031279 := by decide +kernel
private theorem row_27 : row 27 = 2783311995 := by decide +kernel
private theorem row_28 : row 28 = 2753737701 := by decide +kernel

set_option maxHeartbeats 5000000 in
-- Assemble the individual reductions using the recurrence for the finite sum.
/-- Sum over the indicated block of exponents. -/
theorem block : sumTo (fun a => row (22 + a)) 7 = 19903166745 := by
  have h0 : sumTo (fun a => row (22 + a)) 0 = 0 := rfl
  have h1 : sumTo (fun a => row (22 + a)) 1 = 2933752839 :=
    advance h0 row_22
  have h2 : sumTo (fun a => row (22 + a)) 2 = 5837080140 :=
    advance h1 row_23
  have h3 : sumTo (fun a => row (22 + a)) 3 = 8710120731 :=
    advance h2 row_24
  have h4 : sumTo (fun a => row (22 + a)) 4 = 11553085770 :=
    advance h3 row_25
  have h5 : sumTo (fun a => row (22 + a)) 5 = 14366117049 :=
    advance h4 row_26
  have h6 : sumTo (fun a => row (22 + a)) 6 = 17149429044 :=
    advance h5 row_27
  have h7 : sumTo (fun a => row (22 + a)) 7 = 19903166745 :=
    advance h6 row_28
  exact h7

#print axioms block
end ProximityGap.WeightedProfileEighthRank4
