/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TriangularThreeRank

/-! Kernel values of the local-rank slices 0 through 11 at rate 1/2.
The chain keeps the largest reductions in separate compilation units. -/
set_option autoImplicit false
namespace ProximityGap.WeightedProfileHalfRank0
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000

def row (a : ℕ) : ℕ :=
  sumTo (fun j => sumTo (fun i =>
    TriangularThree.slice 592 (796 + 1 - a - j - i) (TriangularThree.allowance 348 i j a))
    (348 + 1 - 3 * a - 2 * j)) ((348 - 3 * a) / 2 + 1)

private theorem advance {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a)
    (next : f i = b) : sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem row_0 : row 0 = 2670814014 := by decide +kernel
private theorem row_1 : row 1 = 2638629207 := by decide +kernel
private theorem row_2 : row 2 = 2606587606 := by decide +kernel
private theorem row_3 : row 3 = 2574583190 := by decide +kernel
private theorem row_4 : row 4 = 2542717754 := by decide +kernel
private theorem row_5 : row 5 = 2510884816 := by decide +kernel
private theorem row_6 : row 6 = 2479187228 := by decide +kernel
private theorem row_7 : row 7 = 2447518029 := by decide +kernel
private theorem row_8 : row 8 = 2415981146 := by decide +kernel
private theorem row_9 : row 9 = 2384469121 := by decide +kernel
private theorem row_10 : row 10 = 2353086974 := by decide +kernel
private theorem row_11 : row 11 = 2321726732 := by decide +kernel

set_option maxHeartbeats 5000000 in
-- Assemble the individual reductions using the recurrence for the finite sum.
/-- Sum over the indicated block of exponents. -/
theorem block : sumTo (fun a => row (0 + a)) 12 = 29946185817 := by
  have h0 : sumTo (fun a => row (0 + a)) 0 = 0 := rfl
  have h1 : sumTo (fun a => row (0 + a)) 1 = 2670814014 :=
    advance h0 row_0
  have h2 : sumTo (fun a => row (0 + a)) 2 = 5309443221 :=
    advance h1 row_1
  have h3 : sumTo (fun a => row (0 + a)) 3 = 7916030827 :=
    advance h2 row_2
  have h4 : sumTo (fun a => row (0 + a)) 4 = 10490614017 :=
    advance h3 row_3
  have h5 : sumTo (fun a => row (0 + a)) 5 = 13033331771 :=
    advance h4 row_4
  have h6 : sumTo (fun a => row (0 + a)) 6 = 15544216587 :=
    advance h5 row_5
  have h7 : sumTo (fun a => row (0 + a)) 7 = 18023403815 :=
    advance h6 row_6
  have h8 : sumTo (fun a => row (0 + a)) 8 = 20470921844 :=
    advance h7 row_7
  have h9 : sumTo (fun a => row (0 + a)) 9 = 22886902990 :=
    advance h8 row_8
  have h10 : sumTo (fun a => row (0 + a)) 10 = 25271372111 :=
    advance h9 row_9
  have h11 : sumTo (fun a => row (0 + a)) 11 = 27624459085 :=
    advance h10 row_10
  have h12 : sumTo (fun a => row (0 + a)) 12 = 29946185817 :=
    advance h11 row_11
  exact h12

#print axioms block
end ProximityGap.WeightedProfileHalfRank0
