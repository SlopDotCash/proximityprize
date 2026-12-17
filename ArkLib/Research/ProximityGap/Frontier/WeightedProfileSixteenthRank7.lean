/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.WeightedProfileSixteenthRank6

/-! Kernel values of the local-rank slices 28 through 32 at rate 1/16.
The chain keeps the largest reductions in separate compilation units. -/
set_option autoImplicit false
namespace ProximityGap.WeightedProfileSixteenthRank7
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000
open WeightedProfileSixteenthRank0 (row)

private theorem advance {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a)
    (next : f i = b) : sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem row_28 : row 28 = 3807046102 := by decide +kernel
private theorem row_29 : row 29 = 3772585995 := by decide +kernel
private theorem row_30 : row 30 = 3738245557 := by decide +kernel
private theorem row_31 : row 31 = 3704093169 := by decide +kernel
private theorem row_32 : row 32 = 3670060450 := by decide +kernel

set_option maxHeartbeats 5000000 in
-- Assemble the individual reductions using the recurrence for the finite sum.
/-- Sum over the indicated block of exponents. -/
theorem block : sumTo (fun a => row (28 + a)) 5 = 18692031273 := by
  have h0 : sumTo (fun a => row (28 + a)) 0 = 0 := rfl
  have h1 : sumTo (fun a => row (28 + a)) 1 = 3807046102 :=
    advance h0 row_28
  have h2 : sumTo (fun a => row (28 + a)) 2 = 7579632097 :=
    advance h1 row_29
  have h3 : sumTo (fun a => row (28 + a)) 3 = 11317877654 :=
    advance h2 row_30
  have h4 : sumTo (fun a => row (28 + a)) 4 = 15021970823 :=
    advance h3 row_31
  have h5 : sumTo (fun a => row (28 + a)) 5 = 18692031273 :=
    advance h4 row_32
  exact h5

#print axioms block
end ProximityGap.WeightedProfileSixteenthRank7
