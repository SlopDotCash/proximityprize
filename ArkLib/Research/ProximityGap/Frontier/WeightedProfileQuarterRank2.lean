/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.WeightedProfileQuarterRank1

/-! Kernel values of the local-rank slices 15 through 23 at rate 1/4.
The chain keeps the largest reductions in separate compilation units. -/
set_option autoImplicit false
namespace ProximityGap.WeightedProfileQuarterRank2
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000
open WeightedProfileQuarterRank0 (row)

private theorem advance {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a)
    (next : f i = b) : sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem row_15 : row 15 = 2432731145 := by decide +kernel
private theorem row_16 : row 16 = 2405355602 := by decide +kernel
private theorem row_17 : row 17 = 2378206368 := by decide +kernel
private theorem row_18 : row 18 = 2351198890 := by decide +kernel
private theorem row_19 : row 19 = 2324406042 := by decide +kernel
private theorem row_20 : row 20 = 2297743103 := by decide +kernel
private theorem row_21 : row 21 = 2271283727 := by decide +kernel
private theorem row_22 : row 22 = 2244943007 := by decide +kernel
private theorem row_23 : row 23 = 2218795395 := by decide +kernel

set_option maxHeartbeats 5000000 in
-- Assemble the individual reductions using the recurrence for the finite sum.
/-- Sum over the indicated block of exponents. -/
theorem block : sumTo (fun a => row (15 + a)) 9 = 20924663279 := by
  have h0 : sumTo (fun a => row (15 + a)) 0 = 0 := rfl
  have h1 : sumTo (fun a => row (15 + a)) 1 = 2432731145 :=
    advance h0 row_15
  have h2 : sumTo (fun a => row (15 + a)) 2 = 4838086747 :=
    advance h1 row_16
  have h3 : sumTo (fun a => row (15 + a)) 3 = 7216293115 :=
    advance h2 row_17
  have h4 : sumTo (fun a => row (15 + a)) 4 = 9567492005 :=
    advance h3 row_18
  have h5 : sumTo (fun a => row (15 + a)) 5 = 11891898047 :=
    advance h4 row_19
  have h6 : sumTo (fun a => row (15 + a)) 6 = 14189641150 :=
    advance h5 row_20
  have h7 : sumTo (fun a => row (15 + a)) 7 = 16460924877 :=
    advance h6 row_21
  have h8 : sumTo (fun a => row (15 + a)) 8 = 18705867884 :=
    advance h7 row_22
  have h9 : sumTo (fun a => row (15 + a)) 9 = 20924663279 :=
    advance h8 row_23
  exact h9

#print axioms block
end ProximityGap.WeightedProfileQuarterRank2
