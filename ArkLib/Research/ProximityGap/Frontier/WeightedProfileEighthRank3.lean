/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.WeightedProfileEighthRank2

/-! Kernel values of the local-rank slices 16 through 21 at rate 1/8.
The chain keeps the largest reductions in separate compilation units. -/
set_option autoImplicit false
namespace ProximityGap.WeightedProfileEighthRank3
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000
open WeightedProfileEighthRank0 (row)

private theorem advance {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a)
    (next : f i = b) : sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem row_16 : row 16 = 3119993799 := by decide +kernel
private theorem row_17 : row 17 = 3088551135 := by decide +kernel
private theorem row_18 : row 18 = 3057239811 := by decide +kernel
private theorem row_19 : row 19 = 3026131203 := by decide +kernel
private theorem row_20 : row 20 = 2995156197 := by decide +kernel
private theorem row_21 : row 21 = 2964386469 := by decide +kernel

set_option maxHeartbeats 5000000 in
-- Assemble the individual reductions using the recurrence for the finite sum.
/-- Sum over the indicated block of exponents. -/
theorem block : sumTo (fun a => row (16 + a)) 6 = 18251458614 := by
  have h0 : sumTo (fun a => row (16 + a)) 0 = 0 := rfl
  have h1 : sumTo (fun a => row (16 + a)) 1 = 3119993799 :=
    advance h0 row_16
  have h2 : sumTo (fun a => row (16 + a)) 2 = 6208544934 :=
    advance h1 row_17
  have h3 : sumTo (fun a => row (16 + a)) 3 = 9265784745 :=
    advance h2 row_18
  have h4 : sumTo (fun a => row (16 + a)) 4 = 12291915948 :=
    advance h3 row_19
  have h5 : sumTo (fun a => row (16 + a)) 5 = 15287072145 :=
    advance h4 row_20
  have h6 : sumTo (fun a => row (16 + a)) 6 = 18251458614 :=
    advance h5 row_21
  exact h6

#print axioms block
end ProximityGap.WeightedProfileEighthRank3
