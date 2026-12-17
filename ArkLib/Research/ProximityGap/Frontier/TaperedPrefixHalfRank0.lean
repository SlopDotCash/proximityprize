/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TriangularThreeRank

/-! Kernel values of the local-rank slices 0 through 10 at rate 1/2.
The chain keeps the largest reductions in separate compilation units. -/
set_option autoImplicit false
namespace ProximityGap.TaperedPrefixHalfRank0
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000

def row (a : ℕ) : ℕ :=
  sumTo (fun j => sumTo (fun i =>
    TriangularThree.slice 598 (774 + 1 - a - j - i) (TriangularThree.allowance 353 i j a))
    (353 + 1 - 3 * a - 2 * j)) ((353 - 3 * a) / 2 + 1)

private theorem advance {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a)
    (next : f i = b) : sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem row_0 : row 0 = 2790928155 := by decide +kernel
private theorem row_1 : row 1 = 2757966912 := by decide +kernel
private theorem row_2 : row 2 = 2725042623 := by decide +kernel
private theorem row_3 : row 3 = 2692258441 := by decide +kernel
private theorem row_4 : row 4 = 2659506162 := by decide +kernel
private theorem row_5 : row 5 = 2626889990 := by decide +kernel
private theorem row_6 : row 6 = 2594301248 := by decide +kernel
private theorem row_7 : row 7 = 2561845209 := by decide +kernel
private theorem row_8 : row 8 = 2529412705 := by decide +kernel
private theorem row_9 : row 9 = 2497110096 := by decide +kernel
private theorem row_10 : row 10 = 2464827705 := by decide +kernel

set_option maxHeartbeats 5000000 in
-- Assemble the individual reductions using the recurrence for the finite sum.
/-- Sum over the indicated block of exponents. -/
theorem block : sumTo (fun a => row (0 + a)) 11 = 28900089246 := by
  have h0 : sumTo (fun a => row (0 + a)) 0 = 0 := rfl
  have h1 : sumTo (fun a => row (0 + a)) 1 = 2790928155 :=
    advance h0 row_0
  have h2 : sumTo (fun a => row (0 + a)) 2 = 5548895067 :=
    advance h1 row_1
  have h3 : sumTo (fun a => row (0 + a)) 3 = 8273937690 :=
    advance h2 row_2
  have h4 : sumTo (fun a => row (0 + a)) 4 = 10966196131 :=
    advance h3 row_3
  have h5 : sumTo (fun a => row (0 + a)) 5 = 13625702293 :=
    advance h4 row_4
  have h6 : sumTo (fun a => row (0 + a)) 6 = 16252592283 :=
    advance h5 row_5
  have h7 : sumTo (fun a => row (0 + a)) 7 = 18846893531 :=
    advance h6 row_6
  have h8 : sumTo (fun a => row (0 + a)) 8 = 21408738740 :=
    advance h7 row_7
  have h9 : sumTo (fun a => row (0 + a)) 9 = 23938151445 :=
    advance h8 row_8
  have h10 : sumTo (fun a => row (0 + a)) 10 = 26435261541 :=
    advance h9 row_9
  have h11 : sumTo (fun a => row (0 + a)) 11 = 28900089246 :=
    advance h10 row_10
  exact h11

#print axioms block
end ProximityGap.TaperedPrefixHalfRank0
