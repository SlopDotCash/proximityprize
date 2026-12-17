/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.LayerBounds

/-! # The terminal layers and source count at rate 1/2

The schedule is constant through degree 774. Pairs below specify
the first degree at which a new cap applies. The prefix rank is a
separate calculation, so this file can be checked independently.
-/
set_option autoImplicit false
namespace ProximityGap.TaperedLayersHalf
open ThirdOrderAllWidthLists LayerBounds
set_option maxRecDepth 1000000

def weight : ℕ → ℕ :=
  schedule 353
    [(775, 352), (780, 351), (784, 350), (788, 349), (793, 348), (794, 345), (795, 342),
      (796, 338), (797, 334), (798, 330), (799, 325), (800, 320), (801, 315), (802, 310),
      (803, 303), (804, 297), (805, 289), (806, 279), (807, 267), (808, 249)]

theorem decreasing : Antitone weight := antitone _ _

theorem grade_bound : ∀ t ≤ 808, 3 * t + 13 * weight t ≤ 6913 := by
  apply grade
  decide +kernel

private theorem first : ∀ t ≤ 774, weight t = 353 := by
  intro t ht
  have h : t < 775 := by omega
  simp only [weight, schedule, ite_eq_left h]

set_option maxHeartbeats 20000000 in
-- Evaluate the terminal two-index sums in the kernel.
theorem tail : tailSum 598 774 34 weight = 96107836 := by
  decide +kernel

theorem block (base : TriangularThree.fast 598 353 774 = 132722749695) :
    LayeredTriangularThree.fast 598 weight 808 = 132818857531 := by
  have sp := split_rank 598 353 774 34 weight first (by decide +kernel)
  rw [base, tail] at sp
  exact sp

set_option maxHeartbeats 20000000 in
-- The saturated column count still ranges over every selected degree.
theorem cols : PinnedLayeredLists.source (536870912 - 1) (598 * 725958943) 808
    weight (fun _ => 117) = 142613162550357006890 := by
  rw [LayeredSourceSaturation.source_eq]
  decide +kernel

theorem surplus : 2 ^ 30 * 132818857531 < 142613162550357006890 := by decide +kernel

set_option maxHeartbeats 20000000 in
-- With one fewer agreement this particular support loses its strict surplus.
theorem boundary : PinnedLayeredLists.source (536870912 - 1) (598 * 725958942) 808
    weight (fun _ => 117) ≤ 2 ^ 30 * 132818857531 := by
  rw [LayeredSourceSaturation.source_eq]
  decide +kernel

#print axioms decreasing
#print axioms grade_bound
#print axioms tail
#print axioms block
#print axioms cols
#print axioms boundary
end ProximityGap.TaperedLayersHalf
