/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.WeightedProfileEighthRank0

/-! Kernel values of the local-rank slices 5 through 9 at rate 1/8.
The chain keeps the largest reductions in separate compilation units. -/
set_option autoImplicit false
namespace ProximityGap.WeightedProfileEighthRank1
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000
open WeightedProfileEighthRank0 (row)

private theorem advance {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a)
    (next : f i = b) : sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem row_5 : row 5 = 3476791749 := by decide +kernel
private theorem row_6 : row 6 = 3443541519 := by decide +kernel
private theorem row_7 : row 7 = 3410483925 := by decide +kernel
private theorem row_8 : row 8 = 3377549871 := by decide +kernel
private theorem row_9 : row 9 = 3344809503 := by decide +kernel

set_option maxHeartbeats 5000000 in
-- Assemble the individual reductions using the recurrence for the finite sum.
/-- Sum over the indicated block of exponents. -/
theorem block : sumTo (fun a => row (5 + a)) 5 = 17053176567 := by
  have h0 : sumTo (fun a => row (5 + a)) 0 = 0 := rfl
  have h1 : sumTo (fun a => row (5 + a)) 1 = 3476791749 :=
    advance h0 row_5
  have h2 : sumTo (fun a => row (5 + a)) 2 = 6920333268 :=
    advance h1 row_6
  have h3 : sumTo (fun a => row (5 + a)) 3 = 10330817193 :=
    advance h2 row_7
  have h4 : sumTo (fun a => row (5 + a)) 4 = 13708367064 :=
    advance h3 row_8
  have h5 : sumTo (fun a => row (5 + a)) 5 = 17053176567 :=
    advance h4 row_9
  exact h5

#print axioms block
end ProximityGap.WeightedProfileEighthRank1
