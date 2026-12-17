/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.WeightedProfileQuarterRank0

/-! Kernel values of the local-rank slices 7 through 14 at rate 1/4.
The chain keeps the largest reductions in separate compilation units. -/
set_option autoImplicit false
namespace ProximityGap.WeightedProfileQuarterRank1
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000
open WeightedProfileQuarterRank0 (row)

private theorem advance {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a)
    (next : f i = b) : sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem row_7 : row 7 = 2659032586 := by decide +kernel
private theorem row_8 : row 8 = 2629962647 := by decide +kernel
private theorem row_9 : row 9 = 2601149788 := by decide +kernel
private theorem row_10 : row 10 = 2572519808 := by decide +kernel
private theorem row_11 : row 11 = 2544151872 := by decide +kernel
private theorem row_12 : row 12 = 2515964797 := by decide +kernel
private theorem row_13 : row 13 = 2488029225 := by decide +kernel
private theorem row_14 : row 14 = 2460260885 := by decide +kernel

set_option maxHeartbeats 5000000 in
-- Assemble the individual reductions using the recurrence for the finite sum.
/-- Sum over the indicated block of exponents. -/
theorem block : sumTo (fun a => row (7 + a)) 8 = 20471071608 := by
  have h0 : sumTo (fun a => row (7 + a)) 0 = 0 := rfl
  have h1 : sumTo (fun a => row (7 + a)) 1 = 2659032586 :=
    advance h0 row_7
  have h2 : sumTo (fun a => row (7 + a)) 2 = 5288995233 :=
    advance h1 row_8
  have h3 : sumTo (fun a => row (7 + a)) 3 = 7890145021 :=
    advance h2 row_9
  have h4 : sumTo (fun a => row (7 + a)) 4 = 10462664829 :=
    advance h3 row_10
  have h5 : sumTo (fun a => row (7 + a)) 5 = 13006816701 :=
    advance h4 row_11
  have h6 : sumTo (fun a => row (7 + a)) 6 = 15522781498 :=
    advance h5 row_12
  have h7 : sumTo (fun a => row (7 + a)) 7 = 18010810723 :=
    advance h6 row_13
  have h8 : sumTo (fun a => row (7 + a)) 8 = 20471071608 :=
    advance h7 row_14
  exact h8

#print axioms block
end ProximityGap.WeightedProfileQuarterRank1
