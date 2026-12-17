/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TaperedPrefixQuarterRank1

/-! Kernel values of the local-rank slices 15 through 23 at rate 1/4.
The chain keeps the largest reductions in separate compilation units. -/
set_option autoImplicit false
namespace ProximityGap.TaperedPrefixQuarterRank2
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000
open TaperedPrefixQuarterRank0 (row)

private theorem advance {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a)
    (next : f i = b) : sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem row_15 : row 15 = 2516112655 := by decide +kernel
private theorem row_16 : row 16 = 2488051010 := by decide +kernel
private theorem row_17 : row 17 = 2460221309 := by decide +kernel
private theorem row_18 : row 18 = 2432537824 := by decide +kernel
private theorem row_19 : row 19 = 2405074416 := by decide +kernel
private theorem row_20 : row 20 = 2377745181 := by decide +kernel
private theorem row_21 : row 21 = 2350624753 := by decide +kernel
private theorem row_22 : row 22 = 2323627041 := by decide +kernel
private theorem row_23 : row 23 = 2296827477 := by decide +kernel

set_option maxHeartbeats 5000000 in
-- Assemble the individual reductions using the recurrence for the finite sum.
/-- Sum over the indicated block of exponents. -/
theorem block : sumTo (fun a => row (15 + a)) 9 = 21650821666 := by
  have h0 : sumTo (fun a => row (15 + a)) 0 = 0 := rfl
  have h1 : sumTo (fun a => row (15 + a)) 1 = 2516112655 :=
    advance h0 row_15
  have h2 : sumTo (fun a => row (15 + a)) 2 = 5004163665 :=
    advance h1 row_16
  have h3 : sumTo (fun a => row (15 + a)) 3 = 7464384974 :=
    advance h2 row_17
  have h4 : sumTo (fun a => row (15 + a)) 4 = 9896922798 :=
    advance h3 row_18
  have h5 : sumTo (fun a => row (15 + a)) 5 = 12301997214 :=
    advance h4 row_19
  have h6 : sumTo (fun a => row (15 + a)) 6 = 14679742395 :=
    advance h5 row_20
  have h7 : sumTo (fun a => row (15 + a)) 7 = 17030367148 :=
    advance h6 row_21
  have h8 : sumTo (fun a => row (15 + a)) 8 = 19353994189 :=
    advance h7 row_22
  have h9 : sumTo (fun a => row (15 + a)) 9 = 21650821666 :=
    advance h8 row_23
  exact h9

#print axioms block
end ProximityGap.TaperedPrefixQuarterRank2
