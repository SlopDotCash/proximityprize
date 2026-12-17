/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.LayerBounds

/-! # The terminal layers and source count at rate 1/16

The schedule is constant through degree 1599. Pairs below specify
the first degree at which a new cap applies. The prefix rank is a
separate calculation, so this file can be checked independently.
-/
set_option autoImplicit false
namespace ProximityGap.TaperedLayersSixteenth
open ThirdOrderAllWidthLists LayerBounds
set_option maxRecDepth 1000000

def weight : ℕ → ℕ :=
  schedule 631
    [(1600, 630), (1605, 629), (1611, 628), (1616, 627), (1621, 626), (1627, 625), (1632,
      624), (1637, 623), (1643, 622), (1648, 621)]

theorem decreasing : Antitone weight := antitone _ _

theorem grade_bound : ∀ t ≤ 1649, 3 * t + 16 * weight t ≤ 14894 := by
  apply grade
  decide +kernel

private theorem first : ∀ t ≤ 1599, weight t = 631 := by
  intro t ht
  have h : t < 1600 := by omega
  simp only [weight, schedule, ite_eq_left h]

set_option maxHeartbeats 20000000 in
-- Evaluate the terminal two-index sums in the kernel.
theorem tail : tailSum 526 1599 50 weight = 0 := by
  decide +kernel

theorem block (base : TriangularThree.fast 526 631 1599 = 412961758187) :
    LayeredTriangularThree.fast 526 weight 1649 = 412961758187 := by
  have sp := split_rank 526 631 1599 50 weight first (by decide +kernel)
  rw [base, tail] at sp
  exact sp

set_option maxHeartbeats 20000000 in
-- The saturated column count still ranges over every selected degree.
theorem cols : PinnedLayeredLists.source (67108864 - 1) (526 * 210471382) 1649
    weight (fun _ => 210) = 443414312329493651100 := by
  rw [LayeredSourceSaturation.source_eq]
  decide +kernel

theorem surplus : 2 ^ 30 * 412961758187 < 443414312329493651100 := by decide +kernel

set_option maxHeartbeats 20000000 in
-- With one fewer agreement this particular support loses its strict surplus.
theorem boundary : PinnedLayeredLists.source (67108864 - 1) (526 * 210471381) 1649
    weight (fun _ => 210) ≤ 2 ^ 30 * 412961758187 := by
  rw [LayeredSourceSaturation.source_eq]
  decide +kernel

#print axioms decreasing
#print axioms grade_bound
#print axioms tail
#print axioms block
#print axioms cols
#print axioms boundary
end ProximityGap.TaperedLayersSixteenth
