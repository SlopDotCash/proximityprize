/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TriangularThreeRank

/-! Kernel values of the local-rank slices 0 through 6 at rate 1/4.
The chain keeps the largest reductions in separate compilation units. -/
set_option autoImplicit false
namespace ProximityGap.WeightedProfileQuarterRank0
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000

def row (a : ℕ) : ℕ :=
  sumTo (fun j => sumTo (fun i =>
    TriangularThree.slice 537 (958 + 1 - a - j - i) (TriangularThree.allowance 433 i j a))
    (433 + 1 - 3 * a - 2 * j)) ((433 - 3 * a) / 2 + 1)

private theorem advance {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a)
    (next : f i = b) : sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem row_0 : row 0 = 2868285243 := by decide +kernel
private theorem row_1 : row 1 = 2837790799 := by decide +kernel
private theorem row_2 : row 2 = 2807460598 := by decide +kernel
private theorem row_3 : row 3 = 2777372434 := by decide +kernel
private theorem row_4 : row 4 = 2747452843 := by decide +kernel
private theorem row_5 : row 5 = 2717780067 := by decide +kernel
private theorem row_6 : row 6 = 2688280412 := by decide +kernel

set_option maxHeartbeats 5000000 in
-- Assemble the individual reductions using the recurrence for the finite sum.
/-- Sum over the indicated block of exponents. -/
theorem block : sumTo (fun a => row (0 + a)) 7 = 19444422396 := by
  have h0 : sumTo (fun a => row (0 + a)) 0 = 0 := rfl
  have h1 : sumTo (fun a => row (0 + a)) 1 = 2868285243 :=
    advance h0 row_0
  have h2 : sumTo (fun a => row (0 + a)) 2 = 5706076042 :=
    advance h1 row_1
  have h3 : sumTo (fun a => row (0 + a)) 3 = 8513536640 :=
    advance h2 row_2
  have h4 : sumTo (fun a => row (0 + a)) 4 = 11290909074 :=
    advance h3 row_3
  have h5 : sumTo (fun a => row (0 + a)) 5 = 14038361917 :=
    advance h4 row_4
  have h6 : sumTo (fun a => row (0 + a)) 6 = 16756141984 :=
    advance h5 row_5
  have h7 : sumTo (fun a => row (0 + a)) 7 = 19444422396 :=
    advance h6 row_6
  exact h7

#print axioms block
end ProximityGap.WeightedProfileQuarterRank0
