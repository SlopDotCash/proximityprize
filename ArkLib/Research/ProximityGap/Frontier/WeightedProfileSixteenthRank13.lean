/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.WeightedProfileSixteenthRank12

/-! Kernel values of the local-rank slices 62 through 68 at rate 1/16.
The chain keeps the largest reductions in separate compilation units. -/
set_option autoImplicit false
namespace ProximityGap.WeightedProfileSixteenthRank13
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000
open WeightedProfileSixteenthRank0 (row)

private theorem advance {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a)
    (next : f i = b) : sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem row_62 : row 62 = 2722548445 := by decide +kernel
private theorem row_63 : row 63 = 2693538339 := by decide +kernel
private theorem row_64 : row 64 = 2664671386 := by decide +kernel
private theorem row_65 : row 65 = 2636019591 := by decide +kernel
private theorem row_66 : row 66 = 2607514381 := by decide +kernel
private theorem row_67 : row 67 = 2579228151 := by decide +kernel
private theorem row_68 : row 68 = 2551092172 := by decide +kernel

set_option maxHeartbeats 5000000 in
-- Assemble the individual reductions using the recurrence for the finite sum.
/-- Sum over the indicated block of exponents. -/
theorem block : sumTo (fun a => row (62 + a)) 7 = 18454612465 := by
  have h0 : sumTo (fun a => row (62 + a)) 0 = 0 := rfl
  have h1 : sumTo (fun a => row (62 + a)) 1 = 2722548445 :=
    advance h0 row_62
  have h2 : sumTo (fun a => row (62 + a)) 2 = 5416086784 :=
    advance h1 row_63
  have h3 : sumTo (fun a => row (62 + a)) 3 = 8080758170 :=
    advance h2 row_64
  have h4 : sumTo (fun a => row (62 + a)) 4 = 10716777761 :=
    advance h3 row_65
  have h5 : sumTo (fun a => row (62 + a)) 5 = 13324292142 :=
    advance h4 row_66
  have h6 : sumTo (fun a => row (62 + a)) 6 = 15903520293 :=
    advance h5 row_67
  have h7 : sumTo (fun a => row (62 + a)) 7 = 18454612465 :=
    advance h6 row_68
  exact h7

#print axioms block
end ProximityGap.WeightedProfileSixteenthRank13
