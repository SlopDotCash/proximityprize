/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Init

/-! # Quarter-rate MCA with split anchor targets

The mask and intersection count is an external finite computation.
This file checks its arithmetic consequences.
-/
set_option autoImplicit false
namespace ProximityGap.QuarterSplitAnchor

def masks : Nat := 197131389387876984345359697300566650937
def cutoff : Nat :=
  67080335775319950793255579884657789532758641070433297760349027955616528728064

/-- A common product class large enough for the collision argument exists
if all masks are partitioned among at most 128 classes and the union reaches
the calculated lower bound. -/
theorem product_floor (largest : Nat)
    (h : 4 * 6309934253224361658223011729530711778316 ≤
      128 * largest + 2 * 2365296922433722208049853726412111692 +
        4 * 547144351081298067476489049372892492) :
    masks ≤ largest := by
  unfold masks
  omega

/-- Keep nineteen labels beyond budget, then lose at most eighteen to collisions. -/
theorem interval (q : Nat) (lo : 2^255 ≤ q) (hi : q < cutoff) :
    let B := q / 2^128
    B + 19 ≤ masks ∧ 32 * masks * (B + 18) < 19 * (q - 256) := by
  dsimp [masks]
  unfold cutoff at hi
  constructor <;> omega
#print axioms product_floor
#print axioms interval
end ProximityGap.QuarterSplitAnchor
