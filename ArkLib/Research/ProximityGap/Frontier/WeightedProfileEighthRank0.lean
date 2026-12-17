/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TriangularThreeRank

/-! Kernel values of the local-rank slices 0 through 4 at rate 1/8.
The chain keeps the largest reductions in separate compilation units. -/
set_option autoImplicit false
namespace ProximityGap.WeightedProfileEighthRank0
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000

def row (a : ℕ) : ℕ :=
  sumTo (fun j => sumTo (fun i =>
    TriangularThree.slice 525 (1238 + 1 - a - j - i) (TriangularThree.allowance 521 i j a))
    (521 + 1 - 3 * a - 2 * j)) ((521 - 3 * a) / 2 + 1)

private theorem advance {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a)
    (next : f i = b) : sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem row_0 : row 0 = 3645294087 := by decide +kernel
private theorem row_1 : row 1 = 3611294319 := by decide +kernel
private theorem row_2 : row 2 = 3577416219 := by decide +kernel
private theorem row_3 : row 3 = 3543729411 := by decide +kernel
private theorem row_4 : row 4 = 3510164661 := by decide +kernel

set_option maxHeartbeats 5000000 in
-- Assemble the individual reductions using the recurrence for the finite sum.
/-- Sum over the indicated block of exponents. -/
theorem block : sumTo (fun a => row (0 + a)) 5 = 17887898697 := by
  have h0 : sumTo (fun a => row (0 + a)) 0 = 0 := rfl
  have h1 : sumTo (fun a => row (0 + a)) 1 = 3645294087 :=
    advance h0 row_0
  have h2 : sumTo (fun a => row (0 + a)) 2 = 7256588406 :=
    advance h1 row_1
  have h3 : sumTo (fun a => row (0 + a)) 3 = 10834004625 :=
    advance h2 row_2
  have h4 : sumTo (fun a => row (0 + a)) 4 = 14377734036 :=
    advance h3 row_3
  have h5 : sumTo (fun a => row (0 + a)) 5 = 17887898697 :=
    advance h4 row_4
  exact h5

#print axioms block
end ProximityGap.WeightedProfileEighthRank0
