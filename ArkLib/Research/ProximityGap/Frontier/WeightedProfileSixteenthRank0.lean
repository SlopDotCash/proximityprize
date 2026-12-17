/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TriangularThreeRank

/-! Kernel values of the local-rank slices 0 through 3 at rate 1/16.
The chain keeps the largest reductions in separate compilation units. -/
set_option autoImplicit false
namespace ProximityGap.WeightedProfileSixteenthRank0
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000

def row (a : ℕ) : ℕ :=
  sumTo (fun j => sumTo (fun i =>
    TriangularThree.slice 521 (1631 + 1 - a - j - i) (TriangularThree.allowance 625 i j a))
    (625 + 1 - 3 * a - 2 * j)) ((625 - 3 * a) / 2 + 1)

private theorem advance {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a)
    (next : f i = b) : sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem row_0 : row 0 = 4834874722 := by decide +kernel
private theorem row_1 : row 1 = 4796106549 := by decide +kernel
private theorem row_2 : row 2 = 4757458045 := by decide +kernel
private theorem row_3 : row 3 = 4718997591 := by decide +kernel

set_option maxHeartbeats 5000000 in
-- Assemble the individual reductions using the recurrence for the finite sum.
/-- Sum over the indicated block of exponents. -/
theorem block : sumTo (fun a => row (0 + a)) 4 = 19107436907 := by
  have h0 : sumTo (fun a => row (0 + a)) 0 = 0 := rfl
  have h1 : sumTo (fun a => row (0 + a)) 1 = 4834874722 :=
    advance h0 row_0
  have h2 : sumTo (fun a => row (0 + a)) 2 = 9630981271 :=
    advance h1 row_1
  have h3 : sumTo (fun a => row (0 + a)) 3 = 14388439316 :=
    advance h2 row_2
  have h4 : sumTo (fun a => row (0 + a)) 4 = 19107436907 :=
    advance h3 row_3
  exact h4

#print axioms block
end ProximityGap.WeightedProfileSixteenthRank0
