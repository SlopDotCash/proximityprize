/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TaperedPrefixQuarterRank0

/-! Kernel values of the local-rank slices 7 through 14 at rate 1/4.
The chain keeps the largest reductions in separate compilation units. -/
set_option autoImplicit false
namespace ProximityGap.TaperedPrefixQuarterRank1
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000
open TaperedPrefixQuarterRank0 (row)

private theorem advance {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a)
    (next : f i = b) : sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem row_7 : row 7 = 2748074220 := by decide +kernel
private theorem row_8 : row 8 = 2718284504 := by decide +kernel
private theorem row_9 : row 9 = 2688754603 := by decide +kernel
private theorem row_10 : row 10 = 2659409274 := by decide +kernel
private theorem row_11 : row 11 = 2630329342 := by decide +kernel
private theorem row_12 : row 12 = 2601434951 := by decide +kernel
private theorem row_13 : row 13 = 2572798026 := by decide +kernel
private theorem row_14 : row 14 = 2544333137 := by decide +kernel

set_option maxHeartbeats 5000000 in
-- Assemble the individual reductions using the recurrence for the finite sum.
/-- Sum over the indicated block of exponents. -/
theorem block : sumTo (fun a => row (7 + a)) 8 = 21163418057 := by
  have h0 : sumTo (fun a => row (7 + a)) 0 = 0 := rfl
  have h1 : sumTo (fun a => row (7 + a)) 1 = 2748074220 :=
    advance h0 row_7
  have h2 : sumTo (fun a => row (7 + a)) 2 = 5466358724 :=
    advance h1 row_8
  have h3 : sumTo (fun a => row (7 + a)) 3 = 8155113327 :=
    advance h2 row_9
  have h4 : sumTo (fun a => row (7 + a)) 4 = 10814522601 :=
    advance h3 row_10
  have h5 : sumTo (fun a => row (7 + a)) 5 = 13444851943 :=
    advance h4 row_11
  have h6 : sumTo (fun a => row (7 + a)) 6 = 16046286894 :=
    advance h5 row_12
  have h7 : sumTo (fun a => row (7 + a)) 7 = 18619084920 :=
    advance h6 row_13
  have h8 : sumTo (fun a => row (7 + a)) 8 = 21163418057 :=
    advance h7 row_14
  exact h8

#print axioms block
end ProximityGap.TaperedPrefixQuarterRank1
